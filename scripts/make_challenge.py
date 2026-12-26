#!/usr/bin/env python3
"""Write the Challenge from its template and the library's definitions.

The Challenge may not import the library, so it repeats every definition that its statements use.
This script copies them word for word from the library and from the packages that it requires, in
dependency order, into the template `Challenge.lean.in`, at the line `-- DEFINITIONS`. At the line
`-- THEOREMS` it puts the theorems of the Solution, with `sorry` in place of their proofs. The list
of definitions is `.lake/challenge_defs.tsv`, which `scripts/ChallengeDefs.lean` writes.

    python3 scripts/make_challenge.py           # write the Challenge
    python3 scripts/make_challenge.py --check   # exit 1 if the Challenge is not up to date
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ENTRY = ROOT / 'palomar/NonstationarySupport'
TEMPLATE = ENTRY / 'Challenge.lean.in'
CHALLENGE = ENTRY / 'Challenge.lean'
SOLUTION = ENTRY / 'Solution.lean'
LIST = ROOT / '.lake/challenge_defs.tsv'

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(def|structure|class|inductive|instance)\s+(\S+)')
NOTATION = re.compile(r'^@\[inherit_doc\] scoped (?:infix|prefix|notation)\S* ".*" => (\S+)$')
# The directory of the modules of each root.
ROOTS = {'PrikryForcing': ROOT, 'SetModel': ROOT / '.lake/packages/SetModel'}

SCOPE = re.compile(r'^(?:noncomputable )?(namespace|section)\b\s*(\S*)')


def path_of(module: str) -> Path:
    return ROOTS[module.split('.')[0]] / (module.replace('.', '/') + '.lean')


def module_order(modules: set[str]) -> list[str]:
    """The modules, each after the modules that it imports."""
    order, state = [], {}

    def visit(m: str) -> None:
        if m in state:
            return
        state[m] = True
        for line in path_of(m).read_text().splitlines():
            hit = re.match(r'^(?:public )?(?:meta )?import ((?:PrikryForcing|SetModel)\.\S+)', line)
            if hit:
                visit(hit.group(1))
        order.append(m)

    for m in sorted(modules):
        visit(m)
    return [m for m in order if m in modules]


def declarations(module: str, wanted: set[str]):
    """The wanted definitions of a module, in order, each with the context in which it is stated."""
    lines = path_of(module).read_text().splitlines()
    stack = [{'ns': '', 'name': '', 'ctx': []}]
    out, i = [], 0
    while i < len(lines):
        line = lines[i]
        # A docstring or a comment: its lines may begin like commands.
        if line.startswith('/-'):
            while '-/' not in lines[i]:
                i += 1
            i += 1
            continue
        scope = SCOPE.match(line)
        if scope:
            stack.append({'ns': scope.group(2) if scope.group(1) == 'namespace' else '', 'name': scope.group(2), 'ctx': []})
        elif re.match(r'^end\b', line) and len(stack) > 1:
            stack.pop()
        elif re.match(r'^(variable|open|universe)\b', line) and not line.rstrip().endswith(' in'):
            j = i + 1
            while j < len(lines) and lines[j].startswith('  '):
                j += 1
            stack[-1]['ctx'].append('\n'.join(lines[i:j]))
            i = j
            continue
        hit = DECL.match(line)
        if hit:
            ns = '.'.join(s['ns'] for s in stack if s['ns'])
            name = hit.group(2)
            full = name.removeprefix('_root_.') if name.startswith('_root_.') else (f'{ns}.{name}' if ns else name)
            if full in wanted:
                a = i
                while a > 0 and lines[a - 1].strip():
                    a -= 1
                    if lines[a].rstrip().endswith('-/'):
                        while not lines[a].startswith('/--'):
                            a -= 1
                b = i + 1
                while b < len(lines) and lines[b].strip():
                    b += 1
                ctx = [c for s in stack for c in s['ctx'] if not c.startswith('universe')]
                out.append((full, ns, ctx, '\n'.join(lines[a:b])))
        i += 1
    return out


def notations() -> dict[str, str]:
    """The notations of the library, by the name of the definition that they abbreviate."""
    out = {}
    for name, base in ROOTS.items():
        for path in sorted((base / name).rglob('*.lean')):
            for line in path.read_text().splitlines():
                hit = NOTATION.match(line)
                if hit:
                    out[hit.group(1)] = line
    return out


def definitions() -> str:
    rows = [r.split('\t') for r in LIST.read_text().splitlines() if r]
    wanted: dict[str, set[str]] = {}
    for kind, name, module in rows:
        if kind in ('def', 'inductive'):
            wanted.setdefault(module, set()).add(name)
        elif kind not in ('generated', 'constructor', 'recursor'):
            sys.exit(f'{name} ({module}) is a {kind}: the Challenge cannot repeat it')
    out, last, symbols = [], None, notations()
    for module in module_order(set(wanted)):
        found = declarations(module, wanted[module])
        missing = wanted[module] - {f[0] for f in found}
        if missing:
            sys.exit(f'{module}: no source found for {sorted(missing)}')
        for full, ns, ctx, text in found:
            head = (ns, tuple(ctx))
            if head != last:
                if last is not None:
                    out += ['end', ''] if last[0] == ns else ['end', '', f'end {last[0]}', '']
                out += ([] if last is not None and last[0] == ns else [f'namespace {ns}', '']) + ['section', '', *ctx, '']
                last = head
            out += [text, '']
            symbol = symbols.get(full.removeprefix(f'{ns}.'))
            if symbol:
                out += [symbol, '']
    out += ['end', f'end {last[0]}']
    return '\n'.join(out)


def theorems() -> str:
    """The theorems of the Solution, with `sorry` in place of their proofs."""
    lines, out, i = SOLUTION.read_text().splitlines(), [], 0
    while i < len(lines):
        if not lines[i].startswith('/-- '):
            i += 1
            continue
        a = i
        while not lines[i].endswith((' :=', ' := by')):
            i += 1
        out += [*lines[a:i], lines[i].removesuffix(' by') + ' by', '  sorry', '']
        i += 1
    return '\n'.join(out[:-1])


def main() -> None:
    text = TEMPLATE.read_text()
    for mark, content in (('-- DEFINITIONS\n', definitions), ('-- THEOREMS\n', theorems)):
        if text.count(mark) != 1:
            sys.exit(f'the template needs exactly one line `{mark.strip()}`')
        text = text.replace(mark, content() + '\n')
    if '--check' in sys.argv[1:]:
        if CHALLENGE.read_text() != text:
            sys.exit('the Challenge is not up to date: run python3 scripts/make_challenge.py')
        print('the Challenge is up to date')
        return
    CHALLENGE.write_text(text)
    print(f'{CHALLENGE.relative_to(ROOT)}: {len(text.splitlines())} lines')


if __name__ == '__main__':
    main()
