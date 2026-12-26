module

public meta import Lean.Elab.Command
-- One `import all` line per module of the library and for the Solution, so that the proofs are
-- visible (the module system hides them from a plain `import`), but none for the Challenge, which
-- holds a copy of the definitions. Generate the lines with
--   { find PrikryForcing -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | LC_ALL=C sort
import all NonstationarySupport.Solution
import all PrikryForcing.Basic.Cardinals
import all PrikryForcing.Basic.Functions
import all PrikryForcing.Basic.GroundNames
import all PrikryForcing.Basic.PosetNames
import all PrikryForcing.Basic.PrikryType
import all PrikryForcing.Nonstationary.Closure
import all PrikryForcing.Nonstationary.Construction
import all PrikryForcing.Nonstationary.Cover
import all PrikryForcing.Nonstationary.Defs
import all PrikryForcing.Nonstationary.Evaluation
import all PrikryForcing.Nonstationary.Extension
import all PrikryForcing.Nonstationary.Fusion
import all PrikryForcing.Nonstationary.Mixing
import all PrikryForcing.Nonstationary.OfNames
import all PrikryForcing.Nonstationary.PreservesCards
import all PrikryForcing.Nonstationary.PrikryProperty
import all PrikryForcing.Nonstationary.Restriction
import all PrikryForcing.Nonstationary.TwoStep
import all PrikryForcing.Ultrapower.Collapse
import all PrikryForcing.Ultrapower.Covers
import all PrikryForcing.Ultrapower.Factor
import all PrikryForcing.Ultrapower.NormalMeasure

/-!
# Axiom audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

Checks every declaration of the library and of the Solution, including private and auxiliary ones: the run fails if one
depends on an axiom other than Lean's standard `propext`, `Classical.choice` and `Quot.sound`. A
`sorry` shows up as the axiom `sorryAx`, and fails the run too.
-/

open Lean Elab Command

namespace Audit

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : Array Name := Id.run do
  let mut s : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`PrikryForcing).isPrefixOf m || m == `NonstationarySupport.Solution then
      for c in d.constNames do
        s := s.push c
  return s

elab "#audit" : command => do
  let env ← getEnv
  let library := libraryConstants env
  let mut bad : Array Name := #[]
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"
  logInfo s!"Checked {library.size} declarations of the library: all use only the standard axioms."

end Audit

#audit
