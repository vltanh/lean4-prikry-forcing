module

public import SetModel.UniversallyBaire.OfTrees
public import PrikryForcing.Basic.Functions

/-!
# Posets with a direct extension order

A Prikry-type forcing is a poset `(P, R)` with a second order `S ⊆ R`, the direct extension order,
such that every condition has a direct extension that decides a given sentence. The property is
stated here for dense open sets (`PrikryProp`): for an open set `D`, every condition has a direct
extension `q` such that either no extension of `q` is in `D`, or `D` is dense below `q`.

* `exists_antichain`: every set of conditions has a maximal antichain.
* `PrikryProp.exists_decides`: a poset with the Prikry property decides each formula of the forcing
  language by direct extensions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {P R S D p q r : V}

/-- `D` is an open set of conditions: it contains the extensions of its elements. -/
def IsOpen (P R D : V) : Prop := ∀ p q, p ∈ D → Le P R q p → q ∈ D

@[defn] protected theorem DP.isOpen {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsOpen (f c) (g c) (h c) := by unfold SetModel.IsOpen; prove_def

/-- `D` is dense below `p`. -/
def DenseBelow (P R D p : V) : Prop := ∀ q, Le P R q p → ∃ r, Le P R r q ∧ r ∈ D

@[defn] protected theorem DP.denseBelow {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => DenseBelow (f c) (g c) (h c) (k c) := by
  unfold SetModel.DenseBelow; prove_def

/-- The **Prikry property** of the poset `(P, R)` with the direct extension order `S`. -/
def PrikryProp (P R S : V) : Prop := ∀ D, IsOpen P R D → ∀ p, p ∈ P →
  ∃ q, Le P S q p ∧ ((∀ r, Le P R r q → r ∉ D) ∨ DenseBelow P R D q)

@[defn] protected theorem DP.prikryProp {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => PrikryProp (f c) (g c) (h c) := by
  unfold SetModel.PrikryProp; prove_def

/-- A poset with the Prikry property has, below each condition, a direct extension that decides a
given formula. -/
theorem PrikryProp.exists_decides (hP : IsPoset P R) (h : PrikryProp P R S)
    (φ : L.BoundedFormula Empty n) (v : Fin n → V) (hp : p ∈ P) :
    ∃ q, Le P S q p ∧ (Forces P R φ q v ∨ Forces P R ∼φ q v) := by
  have hm : ∀ q, q ∈ sep P (fun q => Forces P R φ q v) ↔ q ∈ P ∧ Forces P R φ q v := fun q =>
    mem_sep (P := fun q => Forces P R φ q v)
      (DP.forces φ (.const P) (.const R) (.var 0) fun i => .const (v i))
  obtain ⟨q, hq, h1⟩ := h (sep P fun q => Forces P R φ q v)
    (fun p q hp hq => (hm q).2 ⟨hq.1, ((hm p).1 hp).2.mono hP hq⟩) p hp
  refine ⟨q, hq, h1.symm.imp (fun h1 => Forces.of_dense hP hq.1 fun r hr => ?_) fun h1 =>
    forces_not.2 ⟨hq.1, fun r hr h2 => h1 r hr ((hm r).2 ⟨hr.1, h2⟩)⟩⟩
  obtain ⟨s, hs, h2⟩ := h1 r hr
  exact ⟨s, hs, ((hm s).1 h2).2⟩

end ZF

section ZFC

variable [IsZFC V] {P R D : V}

/-- `A` is an antichain: compatible elements of `A` are equal. -/
def IsAntichain (P R A : V) : Prop :=
  A ⊆ P ∧ ∀ a b r, a ∈ A → b ∈ A → Le P R r a → Le P R r b → a = b

/-- Every set of conditions has a maximal antichain. -/
theorem exists_antichain (hP : IsPoset P R) (hD : D ⊆ P) : ∃ A, A ⊆ D ∧ IsAntichain P R A ∧
    ∀ p, p ∈ D → ∃ a r, a ∈ A ∧ Le P R r p ∧ Le P R r a := by
  let C : V → V := fun p => sep P fun q => Le P R q p
  have hC : ∀ p q, q ∈ C p ↔ Le P R q p := fun p q => by
    rw [mem_sep]; exact and_iff_right_of_imp fun h => h.1
  obtain ⟨A, h1, h2, h3⟩ := exists_max_disjoint (repl D C) fun U hU => by
    obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hU
    exact ⟨p, (hC p p).2 (hP.refl (hD p hp))⟩
  obtain ⟨g, hg, h4⟩ := exists_fn (R := fun U p => p ∈ D ∧ U = C p) A fun U hU => by
    obtain ⟨p, hp, h⟩ := (mem_repl).1 (h1 U hU)
    exact ⟨p, hp, h⟩
  have hm : ∀ a, a ∈ repl A (app g) ↔ ∃ U, U ∈ A ∧ a = app g U := fun a => mem_repl
  refine ⟨repl A (app g), fun a ha => ?_, ⟨fun a ha => ?_, fun a b r ha hb hra hrb => ?_⟩,
    fun p hp => ?_⟩
  · obtain ⟨U, hU, rfl⟩ := (hm a).1 ha; exact (h4 U hU).1
  · obtain ⟨U, hU, rfl⟩ := (hm a).1 ha; exact hD _ (h4 U hU).1
  · obtain ⟨U, hU, rfl⟩ := (hm a).1 ha
    obtain ⟨W, hW, rfl⟩ := (hm b).1 hb
    rw [h2 U W r hU hW ((h4 U hU).2 ▸ (hC _ r).2 hra) ((h4 W hW).2 ▸ (hC _ r).2 hrb)]
  · obtain ⟨W, hW, r, h5, h6⟩ := h3 (C p) (mem_repl_of_mem hp)
    exact ⟨_, r, (hm _).2 ⟨W, hW, rfl⟩, (hC p r).1 h5, (hC _ r).1 ((h4 W hW).2 ▸ h6)⟩

end ZFC

end SetModel
