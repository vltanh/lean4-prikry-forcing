module

public import SetModel.SetTheory.Measures
public import SetModel.SetTheory.Mostowski
public import SetModel.UniversallyBaire.Trees
public import PrikryForcing.Basic.Functions

/-!
# The transitive collapse of the ultrapower by a normal measure

Let `U` be a normal measure on `Pk κ X`. The ultrapower of the universe by `U` is well-founded, and
`uval U κ X f` is the element of its transitive collapse that the function `f` represents. It is
defined for every set `f`, through the values of `f` on `Pk κ X`, by a formula with parameters `U`,
`κ`, `X` and `f`.

* `IsNormalMeasure.mem_uval`: the elements of `uval f` are the sets `uval g` for the functions `g`
  with `g(s) ∈ f(s)` almost everywhere.
* `IsNormalMeasure.uval_mem_iff`, `IsNormalMeasure.uval_eq_iff`: membership and equality in the
  collapse are membership and equality almost everywhere.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### Definite descriptions -/

section The

variable [IsZF V] {P : V → Prop} {x y : V}

open Classical in
/-- The unique set with the property `P`, or `∅` if there is no such set. -/
noncomputable def the (P : V → Prop) : V :=
  if h : ∃ y, P y ∧ ∀ z, P z → z = y then h.choose else ∅

theorem the_eq (h : P y) (hu : ∀ z, P z → z = y) : the P = y := by
  have h' : ∃ y, P y ∧ ∀ z, P z → z = y := ⟨y, h, hu⟩
  rw [the, dite_eq_left h']
  exact hu _ h'.choose_spec.1

theorem eq_the_iff : x = the P ↔ (P x ∧ ∀ z, P z → z = x) ∨
    ((∀ y, ¬ (P y ∧ ∀ z, P z → z = y)) ∧ x = ∅) := by
  by_cases h : ∃ y, P y ∧ ∀ z, P z → z = y
  · obtain ⟨y, h1, h2⟩ := h
    rw [the_eq h1 h2]
    constructor
    · rintro rfl; exact .inl ⟨h1, h2⟩
    · rintro (h3 | h3)
      · exact h2 x h3.1
      · exact (h3.1 y ⟨h1, h2⟩).elim
  · have h' : the P = ∅ := by rw [the, dite_eq_right h]
    rw [h']
    exact ⟨fun hx => .inr ⟨fun y hy => h ⟨y, hy⟩, hx⟩,
      fun h1 => h1.elim (fun h2 => (h ⟨x, h2⟩).elim) fun h2 => h2.2⟩

@[defn] protected theorem DT.the {P : (Fin n → V) → V → Prop}
    (hP : DP fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n))) :
    DT fun c => the (P c) := by
  have hP' := @DP.closed₁ _ _ _ P hP
  exact DT.of_graph (DP.congr (by prove_def) fun c => eq_the_iff)

end The

/-! ### The collapse -/

section Defs

variable [IsZF V]

/-- `f(s) ∈ g(s)` for almost all `s`. -/
def AEmem (U κ X f g : V) : Prop := AEs U κ X fun s => app f s ∈ app g s

@[defn] protected theorem DP.aEmem {u k x f g : (Fin n → V) → V} (hu : DT u) (hk : DT k)
    (hx : DT x) (hf : DT f) (hg : DT g) : DP fun c => AEmem (u c) (k c) (x c) (f c) (g c) := by
  unfold AEmem; prove_def

/-- `c` is the Mostowski collapse of the relation `AEmem` on the functions from `Pk κ X` to `N`. -/
def IsUColl (U κ X N c : V) : Prop :=
  ∀ f, f ∈ funcs (Pk κ X) N → ∀ z, z ∈ app c f ↔
    ∃ g, g ∈ funcs (Pk κ X) N ∧ AEmem U κ X g f ∧ z = app c g

@[defn] protected theorem DP.isUColl {u k x f g : (Fin n → V) → V} (hu : DT u) (hk : DT k)
    (hx : DT x) (hf : DT f) (hg : DT g) : DP fun c => IsUColl (u c) (k c) (x c) (f c) (g c) := by
  unfold IsUColl; prove_def

/-- `z` is the value at `f` of the collapse for a transitive set that contains the values of `f`. -/
def IsUVal (U κ X f z : V) : Prop :=
  ∃ N c, IsTrans N ∧ ∅ ∈ N ∧ (∀ s, s ∈ Pk κ X → app f s ∈ N) ∧ IsUColl U κ X N c ∧
    z = app c (lam (Pk κ X) (app f))

@[defn] protected theorem DP.isUVal {u k x f g : (Fin n → V) → V} (hu : DT u) (hk : DT k)
    (hx : DT x) (hf : DT f) (hg : DT g) : DP fun c => IsUVal (u c) (k c) (x c) (f c) (g c) := by
  unfold IsUVal; prove_def

/-- The element of the transitive collapse of the ultrapower that `f` represents. -/
noncomputable def uval (U κ X f : V) : V := the (IsUVal U κ X f)

@[defn] protected theorem DT.uval {u k x f : (Fin n → V) → V} (hu : DT u) (hk : DT k)
    (hx : DT x) (hf : DT f) : DT fun c => uval (u c) (k c) (x c) (f c) := by
  unfold SetModel.uval; prove_def

theorem ae_congr_of {U κ X : V} {P Q : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0))
    (hQ : DP fun c : Fin 1 → V => Q (c 0)) (h : ∀ s, s ∈ Pk κ X → (P s ↔ Q s)) :
    AEs U κ X P ↔ AEs U κ X Q := by
  rw [AEs, AEs, show sep (Pk κ X) P = sep (Pk κ X) Q from ext fun s => by
    rw [mem_sep hP, mem_sep hQ]; exact and_congr_right (h s)]

theorem lam_mem_funcs {S N : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (h : ∀ s, s ∈ S → F s ∈ N) : lam S F ∈ funcs S N :=
  mem_funcs.2 ((isFn_lam S hF).isFunc fun s hs => by rw [app_lam hs hF]; exact h s hs)

theorem lam_app_of_mem_funcs {S N f : V} (h : f ∈ funcs S N) : lam S (app f) = f :=
  (isFn_lam S).ext (mem_funcs.1 h).isFn fun s hs => by rw [app_lam hs]

/-- A transitive set that contains the values of two functions. -/
theorem exists_trans_values (S f g : V) : ∃ N : V, IsTrans N ∧ ∅ ∈ N ∧
    (∀ s, s ∈ S → app f s ∈ N) ∧ ∀ s, s ∈ S → app g s ∈ N :=
  ⟨tc (succ ∅ ∪ (repl S (app f) ∪ repl S (app g))), isTrans_tc _,
    subset_tc _ _ (mem_union.2 (.inl (by simp))),
    fun s hs => subset_tc _ _ (mem_union.2 (.inr (mem_union.2 (.inl ((mem_repl).2 ⟨s, hs, rfl⟩))))),
    fun s hs => subset_tc _ _ (mem_union.2 (.inr (mem_union.2 (.inr ((mem_repl).2 ⟨s, hs, rfl⟩)))))⟩

end Defs

namespace IsNormalMeasure

variable [IsZFC V] {U κ X : V} (hU : IsNormalMeasure U κ X) (hω : omega ∈ κ) {f g N c z : V}

include hU hω

theorem ae_congr {P Q : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0))
    (hQ : DP fun c : Fin 1 → V => Q (c 0)) (h : AEs U κ X fun s => P s ↔ Q s) :
    AEs U κ X P ↔ AEs U κ X Q := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  have hQ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Q (f c) := fun hf => DP.comp₁ hQ hf
  exact ⟨fun h1 => hU.ae_mono (by prove_def) (by prove_def)
      (hU.ae_and hω (by prove_def) (by prove_def) h h1) fun s _ h2 => h2.1.1 h2.2,
    fun h1 => hU.ae_mono (by prove_def) (by prove_def)
      (hU.ae_and hω (by prove_def) (by prove_def) h h1) fun s _ h2 => h2.1.2 h2.2⟩

/-- The ultrapower is well-founded: every nonempty set of functions has a minimal element. -/
theorem exists_minimal {B : V} (h : ∃ x, x ∈ B) :
    ∃ x, x ∈ B ∧ ∀ y, y ∈ B → ¬ AEmem U κ X y x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb⟩ := h
  obtain ⟨f, hf, hf'⟩ := exists_rec (X := omega) (Y := B)
    (Φ := fun k g y => ∀ m, m ∈ k → k = succ m → AEmem U κ X y (app g m))
    (fun β hβ => isOrd_omega.mem hβ) (fun k g hk _ ih => by
      by_cases h : ∃ m, m ∈ k ∧ k = succ m
      · obtain ⟨m, hm, rfl⟩ := h
        obtain ⟨y, hy, h1⟩ := hcon (app g m) (ih m (isOrd_omega.1 _ hk _ hm) hm).1
        exact ⟨y, hy, fun m' _ h' => succ_inj h' ▸ h1⟩
      · exact ⟨b, hb, fun m hm h' => (h ⟨m, hm, h'⟩).elim⟩)
  have h1 : ∀ m, m ∈ (omega : V) → AEmem U κ X (app f (succ m)) (app f m) := fun m hm => by
    have h2 := (hf' (succ m) (succ_mem_omega hm)).2 m (by simp) rfl
    rwa [app_rst (by simp)] at h2
  obtain ⟨s, -, hs⟩ := hU.ae_exists (by prove_def) (hU.ae_ball (I := omega) ⟨omega, hω, .refl _⟩
    (R := fun m s => app (app f (succ m)) s ∈ app (app f m) s) (by prove_def) h1)
  obtain ⟨y, hy, hmin⟩ := exists_disjoint (x := repl omega fun m => app (app f m) s)
    (nonempty_iff.2 ⟨_, (mem_repl).2 ⟨∅, empty_mem_omega, rfl⟩⟩)
  obtain ⟨m, hm, rfl⟩ := (mem_repl).1 hy
  exact hmin _ (hs m hm) ((mem_repl).2 ⟨succ m, succ_mem_omega hm, rfl⟩)

theorem exists_isUColl (N : V) : ∃ c, IsUColl U κ X N c :=
  exists_collapse (S := funcs (Pk κ X) N) (R := AEmem U κ X) (by prove_def)
    fun _ _ h => hU.exists_minimal hω h

theorem app_isUColl_congr (hc : IsUColl U κ X N c) (hf : f ∈ funcs (Pk κ X) N)
    (hg : g ∈ funcs (Pk κ X) N) (h : AEs U κ X fun s => app f s = app g s) :
    app c f = app c g := ext fun z => by
  rw [hc f hf, hc g hg]
  refine exists_congr fun k => and_congr_right fun _ => and_congr_left' ?_
  exact hU.ae_congr hω (by prove_def) (by prove_def)
    (hU.ae_mono (by prove_def) (by prove_def) h fun s _ hs => by rw [hs])

omit hω in
/-- A function with values almost everywhere in those of `f` agrees almost everywhere with a
function whose values are in a given transitive set that contains those of `f`. -/
theorem exists_trim (hN : IsTrans N) (h0 : ∅ ∈ N) (hf : ∀ s, s ∈ Pk κ X → app f s ∈ N)
    (h : AEmem U κ X g f) :
    ∃ k, k ∈ funcs (Pk κ X) N ∧ AEs U κ X fun s => app k s = app g s := by
  classical
  refine ⟨lam (Pk κ X) fun s => if app g s ∈ N then app g s else ∅,
    lam_mem_funcs (by prove_def) fun s _ => ?_,
    hU.ae_mono (by prove_def) (by prove_def) h fun s hs h1 => ?_⟩
  · by_cases h1 : app g s ∈ N
    · rwa [ite_eq_left h1]
    · rwa [ite_eq_right h1]
  · rw [app_lam hs, ite_eq_left (hN _ (hf s hs) _ h1)]

theorem app_isUColl_eq {N' c' : V} (hN : IsTrans N) (h0 : ∅ ∈ N) (hNN : N ⊆ N')
    (hc : IsUColl U κ X N c) (hc' : IsUColl U κ X N' c') (hf : f ∈ funcs (Pk κ X) N) :
    app c f = app c' f := by
  have hsub : ∀ g, g ∈ funcs (Pk κ X) N → g ∈ funcs (Pk κ X) N' := fun g hg =>
    mem_funcs.2 ((mem_funcs.1 hg).isFn.isFunc fun s hs => hNN _ ((mem_funcs.1 hg).app_mem hs))
  by_contra hne
  obtain ⟨f, hfB, hmin⟩ := hU.exists_minimal hω
    (B := sep (funcs (Pk κ X) N) fun f => ¬ app c f = app c' f) ⟨f, (mem_sep).2 ⟨hf, hne⟩⟩
  obtain ⟨hf, hne⟩ := (mem_sep).1 hfB
  have hmin' : ∀ g, g ∈ funcs (Pk κ X) N → AEmem U κ X g f → app c g = app c' g :=
    fun g hg h => by_contra fun h1 => hmin g ((mem_sep).2 ⟨hg, h1⟩) h
  refine hne (ext fun z => ?_)
  rw [hc f hf, hc' f (hsub f hf)]
  constructor
  · rintro ⟨g, hg, h1, rfl⟩
    exact ⟨g, hsub g hg, h1, hmin' g hg h1⟩
  · rintro ⟨g, hg, h1, rfl⟩
    obtain ⟨k, hk, h2⟩ := hU.exists_trim hN h0 (fun s hs => (mem_funcs.1 hf).app_mem hs) h1
    have h3 : AEmem U κ X k f := (hU.ae_congr hω (by prove_def) (by prove_def)
      (hU.ae_mono (by prove_def) (by prove_def) h2 fun s _ hs => by rw [hs])).2 h1
    exact ⟨k, hk, h3, by rw [hmin' k hk h3, hU.app_isUColl_congr hω hc' (hsub k hk) hg h2]⟩

/-- The value of `f` is computed by the collapse for any transitive set with the values of `f`. -/
theorem uval_eq (hN : IsTrans N) (h0 : ∅ ∈ N) (hf : ∀ s, s ∈ Pk κ X → app f s ∈ N)
    (hc : IsUColl U κ X N c) : uval U κ X f = app c (lam (Pk κ X) (app f)) := by
  refine the_eq ⟨N, c, hN, h0, hf, hc, rfl⟩ ?_
  rintro z ⟨N', c', hN', h0', hf', hc', rfl⟩
  obtain ⟨d, hd⟩ := hU.exists_isUColl hω (N ∪ N')
  rw [hU.app_isUColl_eq hω hN h0 (fun z hz => mem_union.2 (.inl hz)) hc hd
      (lam_mem_funcs (by prove_def) hf),
    hU.app_isUColl_eq hω hN' h0' (fun z hz => mem_union.2 (.inr hz)) hc' hd
      (lam_mem_funcs (by prove_def) hf')]

theorem uval_congr (h : AEs U κ X fun s => app f s = app g s) : uval U κ X f = uval U κ X g := by
  obtain ⟨N, hN, h0, hf, hg⟩ := exists_trans_values (Pk κ X) f g
  obtain ⟨c, hc⟩ := hU.exists_isUColl hω N
  rw [hU.uval_eq hω hN h0 hf hc, hU.uval_eq hω hN h0 hg hc]
  refine hU.app_isUColl_congr hω hc (lam_mem_funcs (by prove_def) hf)
    (lam_mem_funcs (by prove_def) hg) (hU.ae_mono (by prove_def) (by prove_def) h fun s hs h1 => ?_)
  rw [app_lam hs, app_lam hs, h1]

theorem mem_uval : z ∈ uval U κ X f ↔ ∃ g, AEmem U κ X g f ∧ z = uval U κ X g := by
  obtain ⟨N, hN, h0, hf, -⟩ := exists_trans_values (Pk κ X) f f
  obtain ⟨c, hc⟩ := hU.exists_isUColl hω N
  have hv : ∀ g, g ∈ funcs (Pk κ X) N → uval U κ X g = app c g := fun g hg => by
    rw [hU.uval_eq hω hN h0 (fun s hs => (mem_funcs.1 hg).app_mem hs) hc, lam_app_of_mem_funcs hg]
  have hm : ∀ g, AEmem U κ X g (lam (Pk κ X) (app f)) ↔ AEmem U κ X g f := fun g =>
    ae_congr_of (by prove_def) (by prove_def) fun s hs => by rw [app_lam hs]
  rw [hU.uval_eq hω hN h0 hf hc, hc _ (lam_mem_funcs (by prove_def) hf)]
  constructor
  · rintro ⟨g, hg, h1, rfl⟩
    exact ⟨g, (hm g).1 h1, (hv g hg).symm⟩
  · rintro ⟨g, h1, rfl⟩
    obtain ⟨k, hk, h2⟩ := hU.exists_trim hN h0 hf h1
    refine ⟨k, hk, (hm k).2 ((hU.ae_congr hω (by prove_def) (by prove_def)
      (hU.ae_mono (by prove_def) (by prove_def) h2 fun s _ hs => by rw [hs])).2 h1), ?_⟩
    rw [← hv k hk, hU.uval_congr hω h2]

theorem uval_eq_iff : uval U κ X f = uval U κ X g ↔ AEs U κ X fun s => app f s = app g s := by
  refine ⟨fun h => ?_, hU.uval_congr hω⟩
  by_contra hne
  obtain ⟨N, hN, h0, hf, -⟩ := exists_trans_values (Pk κ X) f f
  have hcg : ∀ {a b d : V}, (AEs U κ X fun s => app a s = app b s) →
      (AEmem U κ X a d ↔ AEmem U κ X b d) := fun h => hU.ae_congr hω (by prove_def) (by prove_def)
    (hU.ae_mono (by prove_def) (by prove_def) h fun s _ hs => by rw [hs])
  have hsymm : ∀ {a b : V}, (AEs U κ X fun s => app a s = app b s) →
      AEs U κ X fun s => app b s = app a s := fun h =>
    hU.ae_mono (by prove_def) (by prove_def) h fun s _ hs => hs.symm
  -- a minimal counterexample
  obtain ⟨f, hfB, hmin⟩ := hU.exists_minimal hω (B := sep (funcs (Pk κ X) N) fun f =>
      ∃ g, uval U κ X f = uval U κ X g ∧ ¬ AEs U κ X fun s => app f s = app g s)
    ⟨lam (Pk κ X) (app f), (mem_sep).2 ⟨lam_mem_funcs (by prove_def) hf, g, by
      rw [← h]
      exact hU.uval_congr hω (hU.ae_of_forall (by prove_def) fun s hs => app_lam hs),
      fun h1 => hne ((ae_congr_of (by prove_def) (by prove_def) fun s hs => by
        rw [app_lam hs]).1 h1)⟩⟩
  obtain ⟨hf, g, h, hne⟩ := (mem_sep).1 hfB
  have hfN : ∀ s, s ∈ Pk κ X → app f s ∈ N := fun s hs => (mem_funcs.1 hf).app_mem hs
  have hmin' : ∀ k l, AEmem U κ X k f → uval U κ X k = uval U κ X l →
      AEs U κ X fun s => app k s = app l s := fun k l hk hkl => by
    obtain ⟨m, hm, h1⟩ := hU.exists_trim hN h0 hfN hk
    by_contra h2
    refine hmin m ((mem_sep).2 ⟨hm, l, (hU.uval_congr hω h1).trans hkl, fun h3 => h2 ?_⟩)
      ((hcg h1).2 hk)
    exact hU.ae_mono (by prove_def) (by prove_def)
      (hU.ae_and hω (by prove_def) (by prove_def) h1 h3) fun s _ h4 => h4.1.symm.trans h4.2
  have hsplit : ∀ a b : V, (AEs U κ X fun s => ∃ x, x ∈ app a s ∧ x ∉ app b s) →
      ∃ k, AEmem U κ X k a ∧ AEs U κ X fun s => app k s ∉ app b s := fun a b h1 => by
    obtain ⟨k, -, hk⟩ := exists_fn (R := fun s x => (∃ x, x ∈ app a s ∧ x ∉ app b s) →
      x ∈ app a s ∧ x ∉ app b s) (Pk κ X) fun s _ => by
        by_cases h2 : ∃ x, x ∈ app a s ∧ x ∉ app b s
        · obtain ⟨x, hx⟩ := h2; exact ⟨x, fun _ => hx⟩
        · exact ⟨∅, fun h3 => (h2 h3).elim⟩
    exact ⟨k, hU.ae_mono (by prove_def) (by prove_def) h1 fun s hs h2 => (hk s hs h2).1,
      hU.ae_mono (by prove_def) (by prove_def) h1 fun s hs h2 => (hk s hs h2).2⟩
  have hcontra : ∀ {a b d : V}, AEmem U κ X a d → (AEs U κ X fun s => app b s ∉ app d s) →
      (AEs U κ X fun s => app a s = app b s) → False := fun h1 h2 h3 => by
    obtain ⟨s, -, ⟨h4, h5⟩, h6⟩ := hU.ae_exists (by prove_def) (hU.ae_and hω (by prove_def)
      (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def) h1 h2) h3)
    exact h5 (h6 ▸ h4)
  by_cases h1 : AEs U κ X fun s => ∃ x, x ∈ app f s ∧ x ∉ app g s
  · obtain ⟨k, hk, hk'⟩ := hsplit f g h1
    obtain ⟨l, hl, hkl⟩ := (hU.mem_uval hω).1 (h ▸ (hU.mem_uval hω).2 ⟨k, hk, rfl⟩)
    exact hcontra hl hk' (hsymm (hmin' k l hk hkl))
  · have h2 : AEs U κ X fun s => ∃ x, x ∈ app g s ∧ x ∉ app f s :=
      hU.ae_mono (by prove_def) (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def)
        (hU.ae_not (by prove_def) hne) (hU.ae_not (by prove_def) h1)) fun s _ ⟨h3, h4⟩ => by
          by_contra h5
          push Not at h4 h5
          exact h3 (ext fun x => ⟨h4 x, h5 x⟩)
    obtain ⟨k, hk, hk'⟩ := hsplit g f h2
    obtain ⟨l, hl, hkl⟩ := (hU.mem_uval hω).1 (h ▸ (hU.mem_uval hω).2 ⟨k, hk, rfl⟩)
    exact hcontra hl hk' (hmin' l k hl hkl.symm)

theorem uval_mem_iff : uval U κ X f ∈ uval U κ X g ↔ AEmem U κ X f g := by
  rw [hU.mem_uval hω]
  refine ⟨fun ⟨k, hk, h⟩ => ?_, fun h => ⟨f, h, rfl⟩⟩
  exact (hU.ae_congr hω (by prove_def) (by prove_def) (hU.ae_mono (by prove_def) (by prove_def)
    ((hU.uval_eq_iff hω).1 h) fun s _ hs => by rw [hs])).2 hk

end IsNormalMeasure

end SetModel
