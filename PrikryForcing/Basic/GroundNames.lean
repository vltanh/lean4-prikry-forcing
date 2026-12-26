module

public import SetModel.Forcing.Ordinals
public import PrikryForcing.Basic.PrikryType

/-!
# Names of elements of the ground model

A name of an element of the ground model is given by the set `F` of the pairs `(r, ξ)` such that `r`
forces `ξ` to be a value of the name (`IsEval`); `EvalIn P R F X q` says that `q` forces some element
of `X` to be a value.

* `Generic.exists_eval`: a function of the generic extension between sets of the ground model is
  given by a function `F` of the ground model whose values are such names.
* `Generic.exists_of_evalIn`: if a condition in the generic filter forces the name into `X`, then a
  condition in the filter forces an element of `X` to be a value.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} {F I P R X Y p q r ξ : V}

section ZF

variable [IsZF V]

/-- The set `F` of pairs is a name of an element of the ground model: `(r, ξ) ∈ F` means that `r`
forces `ξ` to be a value of the name. Each condition has an extension that forces some `ξ` to be a
value. Several values are allowed. -/
def IsEval (P R F : V) : Prop :=
  (∀ r s ξ, opair r ξ ∈ F → Le P R s r → opair s ξ ∈ F) ∧
    ∀ r, r ∈ P → ∃ s ξ, Le P R s r ∧ opair s ξ ∈ F

@[defn] protected theorem DP.isEval {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsEval (f c) (g c) (h c) := by unfold SetModel.IsEval; prove_def

/-- The condition `q` forces that the name `F` has a value in the set `X`. -/
def EvalIn (P R F X q : V) : Prop :=
  ∀ r, Le P R r q → ∃ s ξ, Le P R s r ∧ ξ ∈ X ∧ opair s ξ ∈ F

@[defn] protected theorem DP.evalIn {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) : DP fun c => EvalIn (f c) (g c) (h c) (k c) (l c) := by
  unfold SetModel.EvalIn; prove_def

theorem EvalIn.mono (hP : IsPoset P R) (h : EvalIn P R F X q) (hr : Le P R r q) (hX : X ⊆ Y) :
    EvalIn P R F Y r := fun s hs => by
  obtain ⟨t, ξ, h1, h2, h3⟩ := h s (hP.trans hs hr)
  exact ⟨t, ξ, h1, hX ξ h2, h3⟩

end ZF

section Extension

variable [IsZFC V] {ℙ : ForcingNotion V} (G : Generic ℙ)

namespace Generic

/-- If a condition `q` in the generic filter forces that the name `F` has a value in `X`, then a
condition in the filter forces an element of `X` to be a value. -/
theorem exists_of_evalIn (h : EvalIn ℙ.P ℙ.R F X q) (hq : q ∈ G) :
    ∃ s ξ, s ∈ G ∧ ξ ∈ X ∧ opair s ξ ∈ F := by
  obtain ⟨s, hs, -, ξ, h1⟩ := G.meets_below (D := fun s => ∃ ξ, ξ ∈ X ∧ opair s ξ ∈ F)
    (by prove_def) hq fun r hr => by
      obtain ⟨s, ξ, h1, h2⟩ := h r hr
      exact ⟨s, h1, ξ, h2⟩
  exact ⟨s, ξ, hs, h1⟩

/-- For an element `f` of the generic extension, the relation `(i, y) ∈ f` between elements `i`, `y` of
the ground model is given by a definable relation between `i`, `y` and the conditions in the generic
filter. -/
theorem exists_forces_opair (f : G.Ext) : ∃ F : V → V → V → Prop,
    (DP fun c : Fin 3 → V => F (c 0) (c 1) (c 2)) ∧
    (∀ q i y, F q i y → q ∈ ℙ.P) ∧ (∀ q r i y, F q i y → Le ℙ.P ℙ.R r q → F r i y) ∧
    ∀ i y, opair (G.val (chk i)) (G.val (chk y)) ∈ f ↔ ∃ q, q ∈ G ∧ F q i y := by
  obtain ⟨τ, rfl⟩ := G.val_surjective f
  obtain ⟨φ, hφ, -⟩ :=
    (by unfold opair; prove_same :
      DP2 (fun c : Fin 3 → G.Ext => opair (c 0) (c 1) ∈ c 2) fun c : Fin 3 → G.Ext =>
        opair (c 0) (c 1) ∈ c 2)
  refine ⟨fun q i y => Forces ℙ.P ℙ.R φ q ![chk i, chk y, τ], ?_, fun q i y h => h.mem,
    fun q r i y h hr => h.mono ℙ.isPoset hr, fun i y => ?_⟩
  · refine (DP.forces φ (v := ![fun c => chk (c 1), fun c => chk (c 2), fun _ => τ]) (.const _)
      (.const _) (.var 0) ?_).congr fun c => iff_of_eq (congrArg (Forces ℙ.P ℙ.R φ (c 0)) ?_)
    · intro i; fin_cases i
      · exact (by prove_def : DT fun c : Fin 3 → V => chk (c 1))
      · exact (by prove_def : DT fun c : Fin 3 → V => chk (c 2))
      · exact .const _
    · ext i; fin_cases i <;> rfl
  · have h1 := G.realize_iff φ ![chk i, chk y, τ]
    rw [show (fun j => G.val (![chk i, chk y, τ] j)) = ![G.val (chk i), G.val (chk y), G.val τ]
        from by ext j; fin_cases j <;> rfl, ← hφ] at h1
    exact h1

/-- A subclass of the ground model that is given by an element of the generic extension is given by
the forcing relation. -/
theorem exists_forces_mem (a : G.Ext) : ∃ F : V → V → Prop,
    (DP fun c : Fin 2 → V => F (c 0) (c 1)) ∧
    (∀ q i, F q i → q ∈ ℙ.P) ∧ (∀ q r i, F q i → Le ℙ.P ℙ.R r q → F r i) ∧
    ∀ i, G.val (chk i) ∈ a ↔ ∃ q, q ∈ G ∧ F q i := by
  obtain ⟨τ, rfl⟩ := G.val_surjective a
  refine ⟨fun q i => FMem ℙ.P ℙ.R q (chk i) τ, by prove_def, fun q i h => ?_, fun q r i h hr =>
    h.mono ℙ.isPoset hr, fun i => G.val_mem_val⟩
  exact h.1

/-- A function of the generic extension from a set `I` to a set `Y` of the ground model is given by
a function `F` of the ground model: `F i` is a name of an element of the ground model, for all
`i ∈ I`, and the conditions in the generic filter force it to be the value at `i`. -/
theorem exists_eval {f : G.Ext} (hf : IsFunc f (G.val (chk I)) (G.val (chk Y))) :
    ∃ F, (∀ i, i ∈ I → IsEval ℙ.P ℙ.R (app F i)) ∧
      ∀ i q y, i ∈ I → q ∈ G → opair q y ∈ app F i →
        y ∈ Y ∧ app f (G.val (chk i)) = G.val (chk y) := by
  have hP := ℙ.isPoset
  obtain ⟨T, hTd, hTP, hTm, hT⟩ := G.exists_forces_opair f
  have hT' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => T (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hTd hf hg hh
  have hval : ∀ i, i ∈ I → ∃ y, y ∈ Y ∧ ∃ q, q ∈ G ∧ T q i y := fun i hi => by
    have hi' : G.val (chk i) ∈ G.val (chk I) := by simpa
    obtain ⟨y, hy, h⟩ := G.mem_val_chk.1 (hf.app_mem hi')
    exact ⟨y, hy, (hT i y).1 (h ▸ hf.opair_app_mem hi')⟩
  -- a condition that forces the values to be in `Y`
  obtain ⟨p, hp, hp1⟩ := G.meets' (D := fun p =>
      (∀ i, i ∈ I → ∀ r, Le ℙ.P ℙ.R r p → ∃ s y, Le ℙ.P ℙ.R s r ∧ y ∈ Y ∧ T s i y) ∨
        ∃ i, i ∈ I ∧ ∀ r, Le ℙ.P ℙ.R r p → ∀ y, y ∈ Y → ¬ T r i y) (by prove_def) fun q hq => by
    by_cases h : ∀ i, i ∈ I → ∀ r, Le ℙ.P ℙ.R r q → ∃ s y, Le ℙ.P ℙ.R s r ∧ y ∈ Y ∧ T s i y
    · exact ⟨q, hP.refl hq, .inl h⟩
    · push Not at h
      obtain ⟨i, hi, r, hr, h1⟩ := h
      exact ⟨r, hr, .inr ⟨i, hi, fun s hs y hy => h1 s y hs hy⟩⟩
  have hp2 := hp1.resolve_right fun ⟨i, hi, h⟩ => by
    obtain ⟨y, hy, q, hq, h1⟩ := hval i hi
    obtain ⟨r, -, h2, h3⟩ := G.dir hp hq
    exact h r h2 y hy (hTm q r i y h1 h3)
  let A : V → V := fun i => sep (prod ℙ.P (Y ∪ upair ∅ ∅)) fun z =>
    (Le ℙ.P ℙ.R (pfst z) p ∧ psnd z ∈ Y ∧ T (pfst z) i (psnd z)) ∨
      ((∀ r, Le ℙ.P ℙ.R r (pfst z) → ¬ Le ℙ.P ℙ.R r p) ∧ psnd z = ∅)
  have hA : ∀ i r y, opair r y ∈ A i ↔ r ∈ ℙ.P ∧ ((Le ℙ.P ℙ.R r p ∧ y ∈ Y ∧ T r i y) ∨
      ((∀ s, Le ℙ.P ℙ.R s r → ¬ Le ℙ.P ℙ.R s p) ∧ y = ∅)) := fun i r y => by
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair, mem_union, mem_upair, or_self]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    exact h.2.imp (fun h => h.2.1) fun h => h.2
  refine ⟨lam I A, fun i hi => ?_, fun i q y hi hq h => ?_⟩
  · rw [app_lam hi]
    refine ⟨fun r s ξ h hs => (hA i s ξ).2 ⟨hs.1, ?_⟩, fun r hr => ?_⟩
    · exact ((hA i r ξ).1 h).2.imp (fun h => ⟨hP.trans hs h.1, h.2.1, hTm r s i ξ h.2.2 hs⟩)
        fun h => ⟨fun t ht => h.1 t (hP.trans ht hs), h.2⟩
    · by_cases h : ∃ s, Le ℙ.P ℙ.R s r ∧ Le ℙ.P ℙ.R s p
      · obtain ⟨s, h1, h2⟩ := h
        obtain ⟨t, y, h3, h4, h5⟩ := hp2 i hi s h2
        exact ⟨t, y, hP.trans h3 h1, (hA i t y).2 ⟨h3.1, .inl ⟨hP.trans h3 h2, h4, h5⟩⟩⟩
      · push Not at h
        exact ⟨r, ∅, hP.refl hr, (hA i r ∅).2 ⟨hr, .inr ⟨h, rfl⟩⟩⟩
  · rw [app_lam hi] at h
    have hi' : G.val (chk i) ∈ G.val (chk I) := by simpa
    rcases ((hA i q y).1 h).2 with ⟨-, h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1, ((hf.opair_mem_iff hi').1 ((hT i y).2 ⟨q, hq, h2⟩)).symm⟩
    · obtain ⟨r, -, h2, h3⟩ := G.dir hq hp
      exact (h1 r h2 h3).elim

end Generic

end Extension

end SetModel
