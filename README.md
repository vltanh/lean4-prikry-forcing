# Prikry-type forcing

[![Lean Action CI](https://github.com/formal-set-theory/lean4-prikry-forcing/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-set-theory/lean4-prikry-forcing/actions/workflows/lean_action_ci.yml)

A Lean 4 library on Prikry-type forcing inside first-order models of ZFC, on Mathlib and [lean4-set-model](https://github.com/formal-set-theory/lean4-set-model):

- iterations of Prikry-type forcings with nonstationary support, as defined by Ben-Neria and Unger: the Prikry property, fusion, covering, and preservation of cardinals and of stationary sets;
- ultrapowers of the universe by normal measures on `P_κ(X)`: the transitive collapse, Łoś's theorem, projections of measures and factor maps.

**Status.** Every result below is proved. The library builds with no `sorry` and no axiom beyond Lean's standard [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound); [`scripts/Audit.lean`](scripts/Audit.lean) checks this for every declaration and fails otherwise. AI agents wrote the definitions and the proofs. No person has reviewed them.

**Not formalized.** Iterands at stages that are not inaccessible; iterations with Easton or full support; the quotient of an iteration by an initial segment as a forcing notion of the extension; concrete Prikry-type forcings such as Prikry, Magidor or Radin forcing.

## Setting

A universe is a type `V` with a binary relation that satisfies the axioms of ZFC (`IsZFC V`). It need not be well-founded. Generic filters are taken over countable models, or are arguments of the theorems.

The data of an iteration is a function `D` of `V` whose domain is the set of the active stages. The iterand at `β` is given by its two forcing relations, the triples `(p, (x, y))` for which `p` forces `x ≤ y` or `x ≤* y`.

| Lean | Meaning |
| --- | --- |
| `NSData D` | the active stages are inaccessible, and the values of `D` are the forcing relations of names of preorders with a direct extension order, with few names of conditions |
| `nsP D α`, `nsR D α`, `nsS D α` | the conditions of the iteration `P_α`, its order, and its direct extension order |
| `PrikryProp P R S` | the Prikry property |
| `IterandPrikry P R L S` | the iterand is forced to have the Prikry property |
| `NSClosed D E` | each iterand `β` has a dense set for the direct extension order in which decreasing sequences of length less than `β` have lower bounds |

Iterands given by names of posets satisfy these conditions ([`IsStarName.isIterand`](PrikryForcing/Nonstationary/OfNames.lean#L121), [`IsStarName.iterandPrikry`](PrikryForcing/Nonstationary/OfNames.lean#L176), [`IsStarName.isClosedIterand`](PrikryForcing/Nonstationary/OfNames.lean#L237)), and [`exists_nsData`](PrikryForcing/Nonstationary/Construction.lean#L113) constructs an iteration by recursion on its stages.

## Results

Names are in the namespace `SetModel`. The theorems marked ★ are in the Challenge, [`palomar/NonstationarySupport/Challenge.lean`](palomar/NonstationarySupport/Challenge.lean), which states them with every definition written out.

### Iterations with nonstationary support

| Lean | Statement |
| --- | --- |
| [`NSData.prikryProp`](PrikryForcing/Nonstationary/PrikryProperty.lean#L325) ★ | if the iterands are forced to have the Prikry property, then so does the iteration |
| [`NSClosed.exists_fusion`](PrikryForcing/Nonstationary/Fusion.lean#L200) ★ | the Fusion Lemma: at an inaccessible length `α`, a condition has a direct extension whose tails after `β` meet given dense open sets, for all `β` in a club of `α` |
| [`NSData.exists_small_cover`](PrikryForcing/Nonstationary/Evaluation.lean#L66) ★ | every condition has a direct extension that forces a name of an element of `V` into a small set of `V` |
| [`NSClosed.exists_lower`](PrikryForcing/Nonstationary/Closure.lean#L185) | closure of the tails of the iteration for the direct extension order |
| [`NSClosed.isInacc_ext`](PrikryForcing/Nonstationary/Extension.lean#L241) ★ | an inaccessible `α` stays inaccessible in the extension by `P_α` |
| [`NSClosed.exists_club_subset`](PrikryForcing/Nonstationary/Extension.lean#L215) ★, [`NSClosed.statO_ext`](PrikryForcing/Nonstationary/Extension.lean#L229) ★ | every club of `α` in the extension by `P_α` contains a club of `V`; stationary subsets of `α` stay stationary |
| [`NSClosed.exists_cover_succ_ext`](PrikryForcing/Nonstationary/Extension.lean#L174) | the values of a function of the extension from `α` to a set of `V` are in a set of `V` of size at most `α` |
| [`NSClosed.preservesCards`](PrikryForcing/Nonstationary/PreservesCards.lean#L297) | if the iterands are forced to preserve cardinals, and `2^μ = μ⁺` at the limits `μ ≤ α` of active stages, then `P_α` preserves cardinals |
| [`NSData.restrict`](PrikryForcing/Nonstationary/Restriction.lean#L52), [`NSData.stageGeneric`](PrikryForcing/Nonstationary/Restriction.lean#L178) | the generic filters that a generic filter induces on initial segments and on single stages |

None of these theorems assumes GCH; [`NSClosed.preservesCards`](PrikryForcing/Nonstationary/PreservesCards.lean#L297) assumes the instances that it names.

### Ultrapowers by normal measures

| Lean | Statement |
| --- | --- |
| [`IsNormalMeasure.los`](PrikryForcing/Ultrapower/NormalMeasure.lean#L174) | Łoś's theorem, for the ultrapower as a model of ZFC |
| [`IsNormalMeasure.ucl_id_mem_jm`](PrikryForcing/Ultrapower/NormalMeasure.lean#L364) | the measure is derived from its embedding: `A ∈ U` if and only if the class of the identity is in `j(A)` |
| [`IsNormalMeasure.inUlt_of_leC`](PrikryForcing/Ultrapower/NormalMeasure.lean#L414) | the ultrapower contains its subsets of size at most that of `X` |
| [`IsNormalMeasure.covers`](PrikryForcing/Ultrapower/Covers.lean#L301) | it contains `V_l` if `X = l` is a fixed point of the beth function |
| [`IsNormalMeasure.traceM`](PrikryForcing/Ultrapower/Factor.lean#L80), [`IsNormalMeasure.uval_pull`](PrikryForcing/Ultrapower/Factor.lean#L105) | the projection of a normal measure to `P_κ(X)`, and the factor map, which is the identity on the sets of hereditary size at most that of `X` |

## Method and sources

The source for iterations is Section 2 of O. Ben-Neria and S. Unger, *Homogeneous changes in cofinalities with applications to HOD*, Journal of Mathematical Logic 17 (2017), 1750007, [doi:10.1142/S0219061317500076](https://doi.org/10.1142/S0219061317500076), read in the authors' version of 24 September 2017.

| Result | Source | How the proof relates to it |
| --- | --- | --- |
| [`NSData.prikryProp`](PrikryForcing/Nonstationary/PrikryProperty.lean#L325) | Lemma 2.2 | another argument: a recursion on the support of a condition chooses direct extensions that avoid an open set, and no closure of the direct extension orders is used |
| [`NSClosed.exists_fusion`](PrikryForcing/Nonstationary/Fusion.lean#L200) | Lemma 2.3 | the construction of the source, for inaccessible lengths and sets that are open and dense |
| [`NSClosed.exists_club_subset`](PrikryForcing/Nonstationary/Extension.lean#L215) | Corollary 3.7 | the source's argument, for any iterands that satisfy the hypotheses |
| [`NSClosed.preservesCards`](PrikryForcing/Nonstationary/PreservesCards.lean#L297) | Corollary 2.6 | by induction on the length of the iteration; the source argues by induction on the cardinals |

The source allows iterands at every stage. The other results on iterations are used in the source without a separate statement, or are proved here for the general setting. The facts on ultrapowers are standard, and their proofs are written out from the definitions.

## Literature

| Work | Content |
| --- | --- |
| M. Gitik, *Prikry-type forcings*, Handbook of Set Theory, Springer (2010), 1351–1447, [doi:10.1007/978-1-4020-5764-9_17](https://doi.org/10.1007/978-1-4020-5764-9_17) | the survey of the subject, with iterations of Prikry-type forcings (not read) |
| Ben-Neria and Unger (2017), above | iterations with nonstationary support |

**Related formalizations.** A search of GitHub on 2026-12-26 found no formalization of iterations of Prikry-type forcings. [xccElephant/zfc-forcing-lean](https://github.com/xccElephant/zfc-forcing-lean) (Lean 4) has Prikry forcing for a measurable cardinal, and lean4-set-model has two-step iterations and a Prikry forcing with degrees.

## Using the library

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, the module system. In a [`lakefile.toml`](lakefile.toml), with `<commit>` replaced by the full hash of the commit to use:

```toml
[[require]]
name = "PrikryForcing"
git = "https://github.com/formal-set-theory/lean4-prikry-forcing"
rev = "<commit>"
```

Then `import PrikryForcing`, or one of its modules. Build with `lake build`, and audit the axioms with `lake env lean scripts/Audit.lean`.

| Directory | Contents |
| --- | --- |
| [`PrikryForcing/Basic/`](PrikryForcing/Basic) | functions and cardinals, names of elements of the ground model, mixing of names, the Prikry property |
| [`PrikryForcing/Nonstationary/`](PrikryForcing/Nonstationary) | iterations with nonstationary support |
| [`PrikryForcing/Ultrapower/`](PrikryForcing/Ultrapower) | ultrapowers by normal measures |
| [`palomar/NonstationarySupport/`](palomar/NonstationarySupport) | the statements of the main results with all definitions, their proofs, and the metadata for the [Palomar](https://palomar-registry.org) registry |
| [`scripts/`](scripts) | the audit, the generator of the Challenge, and the tools for this document |

## Credits

- Maintained by The-Anh Vu-Le.
- Written by Claude (Opus 5.6, model `claude-opus-5-6`) in Claude Code. A separate agent of the same model compared the definitions and the main statements on iterations with the source; the modules on preservation of cardinals, on iterands given by names and on ultrapowers have had no such check.
- No person has reviewed the statements or the proofs; Lean has checked the proofs.

## Licence

Apache 2.0 ([`LICENSE`](LICENSE)).
