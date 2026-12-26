module

public import SetModel.Forcing.Iteration
public import SetModel.Forcing.NameRank
public import PrikryForcing.Basic.PrikryType

/-!
# Mixing names and the maximal principle

Let `N = nmL P θ` be the set of the canonical names for the sets of rank less than `θ`.

* `exists_mixed`: names in `N`, given on conditions such that compatible conditions have the same
  name, are mixed to one name in `N`.
* `UP.exists_full`: the maximal principle. If a condition forces that some set of rank less than `θ`
  has a property, then for some name in `N` the condition forces that its value has the property.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {P θ a c s : V}

/-- The possible elements of the names in `nmL P θ`. -/
theorem NE.mem_of_nmL (h : NE P a c s) (ha : a ∈ nmL P θ) : c ∈ bigU θ (nmL P) := by
  obtain ⟨τ, hτ, rfl⟩ := mem_nmL.1 ha
  exact (opair_mem_prod.1 (hτ _ (NE_nm.1 h).2)).1

theorem nm_empty_mem_nmL : nm ∅ ∈ nmL P θ :=
  mem_nmL.2 ⟨∅, fun z hz => (notMem_empty z hz).elim, rfl⟩

end ZF

/-! ### Forcing a uniformly definable predicate -/

/-- The condition `p` forces the uniformly definable predicate `Q` of the names `v`. -/
def UP.Forced {Q : ∀ M : ZModel.{u}, (Fin n → M) → Prop} (hQ : UP.{u} Q) [IsZF V] (P R p : V)
    (v : Fin n → V) : Prop := Forces P R hQ.choose p v

theorem UP.forced_iff {Q : ∀ M : ZModel.{u}, (Fin n → M) → Prop} (hQ : UP.{u} Q) [IsZF V]
    [Countable V] {ℚ : ForcingNotion V} {p : V} {v : Fin n → V} : hQ.Forced ℚ.P ℚ.R p v ↔
    p ∈ ℚ.P ∧ ∀ H : Generic ℚ, p ∈ H → Q ⟨H.Ext⟩ fun i => H.val (v i) :=
  forces_iff.trans (and_congr_right fun _ => forall_congr' fun H => imp_congr_right fun _ =>
    (hQ.choose_spec ⟨H.Ext⟩ _).symm)

theorem DP.forcedUP {Q : ∀ M : ZModel.{u}, (Fin n → M) → Prop} (hQ : UP.{u} Q) [IsZF V] {m : ℕ}
    {f g h : (Fin m → V) → V} {v : Fin n → (Fin m → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hv : ∀ i, DT (v i)) : DP fun c => hQ.Forced (f c) (g c) (h c) fun i => v i c :=
  DP.forces _ hf hg hh hv

/-! ### Mixing -/

variable [IsZFC V] {ℚ : ForcingNotion V} {θ B a₀ p : V}

/-- Mixing. Let the pairs `(p, x) ∈ B` consist of a condition and a name in `nmL P θ` such that
compatible conditions have the same name. There is a name `z` in `nmL P θ` whose value is the value
of `x` if `p` is in the generic filter, for `(p, x) ∈ B`, and the value of `a₀` if there is no such
pair. -/
theorem exists_mixed (hB : ∀ p x, opair p x ∈ B → p ∈ ℚ.P ∧ x ∈ nmL ℚ.P θ)
    (hc : ∀ p q r x y, opair p x ∈ B → opair q y ∈ B → Le ℚ.P ℚ.R r p → Le ℚ.P ℚ.R r q → x = y)
    (ha₀ : a₀ ∈ nmL ℚ.P θ) : ∃ z, z ∈ nmL ℚ.P θ ∧
      (∀ (H : Generic ℚ) p x, opair p x ∈ B → p ∈ H → H.val z = H.val x) ∧
      ∀ H : Generic ℚ, (∀ p x, opair p x ∈ B → p ∉ H) → H.val z = H.val a₀ := by
  have hP := ℚ.isPoset
  let τ : V := sep (prod (bigU θ (nmL ℚ.P)) ℚ.P) fun w =>
    (∃ p x s, opair p x ∈ B ∧ Le ℚ.P ℚ.R (psnd w) p ∧ NE ℚ.P x (pfst w) s ∧
      Le ℚ.P ℚ.R (psnd w) s) ∨
    ((∀ r p x, Le ℚ.P ℚ.R r (psnd w) → opair p x ∈ B → ¬ Le ℚ.P ℚ.R r p) ∧
      ∃ s, NE ℚ.P a₀ (pfst w) s ∧ Le ℚ.P ℚ.R (psnd w) s)
  have hτ : ∀ c r, opair c r ∈ τ ↔
      (∃ p x s, opair p x ∈ B ∧ Le ℚ.P ℚ.R r p ∧ NE ℚ.P x c s ∧ Le ℚ.P ℚ.R r s) ∨
      ((∀ r' p x, Le ℚ.P ℚ.R r' r → opair p x ∈ B → ¬ Le ℚ.P ℚ.R r' p) ∧
        ∃ s, NE ℚ.P a₀ c s ∧ Le ℚ.P ℚ.R r s) := fun c r => by
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
    refine and_iff_right_of_imp fun h => ?_
    rcases h with ⟨p, x, s, h1, h2, h3, -⟩ | ⟨-, s, h1, h2⟩
    · exact ⟨h3.mem_of_nmL (hB p x h1).2, h2.1⟩
    · exact ⟨h1.mem_of_nmL ha₀, h2.1⟩
  refine ⟨nm τ, mem_nmL.2 ⟨τ, fun w hw => ((mem_sep).1 hw).1, rfl⟩, fun H p x hpx hp => ?_,
    fun H hH => ?_⟩
  · refine ext fun u => ?_
    rw [H.mem_val, H.mem_val]
    constructor
    · rintro ⟨c, r, h1, hr, rfl⟩
      rcases (hτ c r).1 (NE_nm.1 h1).2 with ⟨p', x', s, h2, h3, h4, h5⟩ | ⟨h2, -⟩
      · obtain ⟨t, -, h6, h7⟩ := H.dir hr hp
        obtain rfl := hc p' p t x' x h2 hpx (hP.trans h6 h3) h7
        exact ⟨c, s, h4, H.up hr h5, rfl⟩
      · obtain ⟨t, -, h6, h7⟩ := H.dir hr hp
        exact (h2 t p x h6 hpx h7).elim
    · rintro ⟨c, s, h1, hs, rfl⟩
      obtain ⟨r, hr, h2, h3⟩ := H.dir hp hs
      exact ⟨c, r, NE_nm.2 ⟨h2.1, (hτ c r).2 (.inl ⟨p, x, s, hpx, h2, h1, h3⟩)⟩, hr, rfl⟩
  · refine ext fun u => ?_
    rw [H.mem_val, H.mem_val]
    constructor
    · rintro ⟨c, r, h1, hr, rfl⟩
      rcases (hτ c r).1 (NE_nm.1 h1).2 with ⟨p', x', s, h2, h3, -⟩ | ⟨-, s, h2, h3⟩
      · exact (hH p' x' h2 (H.up hr h3)).elim
      · exact ⟨c, s, h2, H.up hr h3, rfl⟩
    · rintro ⟨c, s, h1, hs, rfl⟩
      obtain ⟨r, hr, h2, h3⟩ := H.meets_below (D := fun r => (∃ p x, opair p x ∈ B ∧
          Le ℚ.P ℚ.R r p) ∨ ∀ r' p x, Le ℚ.P ℚ.R r' r → opair p x ∈ B → ¬ Le ℚ.P ℚ.R r' p)
          (by prove_def) hs fun q hq => by
        by_cases h : ∃ r p x, Le ℚ.P ℚ.R r q ∧ opair p x ∈ B ∧ Le ℚ.P ℚ.R r p
        · obtain ⟨r, p, x, h1, h2, h3⟩ := h; exact ⟨r, h1, .inl ⟨p, x, h2, h3⟩⟩
        · push Not at h; exact ⟨q, hP.refl hq.1, .inr h⟩
      rcases h3 with ⟨p, x, h4, h5⟩ | h3
      · exact (hH p x h4 (H.up hr h5)).elim
      · exact ⟨c, r, NE_nm.2 ⟨h2.1, (hτ c r).2 (.inr ⟨h3, s, h1, h2⟩)⟩, hr, rfl⟩

/-- **Maximal principle.** If each condition in `U` forces that a set of rank less than `θ`
satisfies `Q`, then there is a name in `nmL P θ` such that each condition in `U` forces that its
value satisfies `Q`. -/
theorem UP.exists_full_of [Countable V] {Q : ∀ M : ZModel.{u}, (Fin (n + 1) → M) → Prop}
    (hQ : UP.{u} Q) (hθ : IsOrd θ) (v : Fin n → V)
    {U : V} (h : ∀ H : Generic ℚ, (∃ p, p ∈ U ∧ p ∈ H) → ∃ y, y ∈ Vs (H.chkEmb θ) ∧
      Q ⟨H.Ext⟩ (Fin.cons y fun i => H.val (v i))) :
    ∃ z, z ∈ nmL ℚ.P θ ∧ ∀ H : Generic ℚ, (∃ p, p ∈ U ∧ p ∈ H) →
      Q ⟨H.Ext⟩ (Fin.cons (H.val z) fun i => H.val (v i)) := by
  have hP := ℚ.isPoset
  have hcons : ∀ (H : Generic ℚ) x, (fun i => H.val ((Fin.cons x v : Fin (n + 1) → V) i)) =
      Fin.cons (H.val x) fun i => H.val (v i) := fun H x => by
    ext i; refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  let F : V → V → Prop := fun q x => q ∈ ℚ.P ∧ ∀ H : Generic ℚ, q ∈ H →
    Q ⟨H.Ext⟩ fun i => H.val ((Fin.cons x v : Fin (n + 1) → V) i)
  have hF : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => F (f c) (g c) :=
    fun {m f g} hf hg => by
      refine ((hQ.forced ℚ).subst (t := Fin.cons f (Fin.cons g fun i _ => v i)) fun i => ?_).congr
        fun c => ?_
      · refine Fin.cases hf (fun i => ?_) i
        exact Fin.cases hg (fun i => .const _) i
      · refine and_congr_right fun _ => forall_congr' fun H => imp_congr_right fun _ =>
          iff_of_eq (congrArg _ (funext fun i => ?_))
        refine Fin.cases rfl (fun i => rfl) i
  -- the conditions below an element of `U` with a name
  let D : V := sep ℚ.P fun q => (∃ p, p ∈ U ∧ Le ℚ.P ℚ.R q p) ∧ ∃ x, x ∈ nmL ℚ.P θ ∧ F q x
  have hD : ∀ q, q ∈ D ↔ q ∈ ℚ.P ∧ (∃ p, p ∈ U ∧ Le ℚ.P ℚ.R q p) ∧
      ∃ x, x ∈ nmL ℚ.P θ ∧ F q x := fun q => mem_sep
  obtain ⟨W, hWD, hW, hWm⟩ := exists_antichain hP (D := D) fun q hq => ((hD q).1 hq).1
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun q x => x ∈ nmL ℚ.P θ ∧ F q x) W fun q hq =>
    ((hD q).1 (hWD q hq)).2.2
  let B : V := repl W fun q => opair q (app g q)
  have hB : ∀ q x, opair q x ∈ B ↔ q ∈ W ∧ x = app g q := fun q x => by
    rw [mem_repl]
    refine ⟨fun ⟨q', h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨q, h1, by rw [h2]⟩⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    exact ⟨h1, rfl⟩
  obtain ⟨z, hz, h1, -⟩ := exists_mixed (ℚ := ℚ) (θ := θ) (B := B) (a₀ := nm ∅)
    (fun q x hq => by
      obtain ⟨h1, rfl⟩ := (hB q x).1 hq
      exact ⟨((hD q).1 (hWD q h1)).1, (hg q h1).1⟩)
    (fun q q' r x y hq hq' hr hr' => by
      obtain ⟨h1, rfl⟩ := (hB q x).1 hq
      obtain ⟨h2, rfl⟩ := (hB q' y).1 hq'
      rw [hW.2 q q' r h1 h2 hr hr'])
    nm_empty_mem_nmL
  refine ⟨z, hz, fun H ⟨p, hpU, hH⟩ => ?_⟩
  obtain ⟨r, hr, -, q, hq, h2⟩ := H.meets_below (D := fun r => ∃ q, q ∈ W ∧ Le ℚ.P ℚ.R r q)
    (by prove_def) hH fun q hq => by
      obtain ⟨K, hK⟩ := exists_generic ℚ hq.1
      obtain ⟨y, hy, h2⟩ := h K ⟨p, hpU, K.up hK hq⟩
      obtain ⟨x, hx, rfl⟩ := K.exists_mem_nmL hθ hy
      rw [← hcons K x] at h2
      obtain ⟨q₁, hq₁, h3⟩ := hQ.exists_forced K _ h2
      obtain ⟨q₂, hq₂, h4, h5⟩ := K.dir hK hq₁
      obtain ⟨a, r, ha, h6, h7⟩ := hWm q₂ ((hD q₂).2 ⟨h4.1, ⟨p, hpU, hP.trans h4 hq⟩, x, hx, h4.1,
        fun H' hH' => h3 H' (H'.up hH' h5)⟩)
      exact ⟨r, hP.trans h6 h4, a, ha, h7⟩
  have hqH := H.up hr h2
  rw [h1 H q (app g q) ((hB _ _).2 ⟨hq, rfl⟩) hqH, ← hcons H]
  exact (hg q hq).2.2 H hqH

/-- The maximal principle for one condition. -/
theorem UP.exists_full [Countable V] {Q : ∀ M : ZModel.{u}, (Fin (n + 1) → M) → Prop}
    (hQ : UP.{u} Q) (hθ : IsOrd θ) (v : Fin n → V)
    (h : ∀ H : Generic ℚ, p ∈ H → ∃ y, y ∈ Vs (H.chkEmb θ) ∧
      Q ⟨H.Ext⟩ (Fin.cons y fun i => H.val (v i))) :
    ∃ z, z ∈ nmL ℚ.P θ ∧ ∀ H : Generic ℚ, p ∈ H →
      Q ⟨H.Ext⟩ (Fin.cons (H.val z) fun i => H.val (v i)) := by
  obtain ⟨z, hz, h1⟩ := hQ.exists_full_of (ℚ := ℚ) hθ v (U := upair p p) fun H ⟨q, hq, hqH⟩ => by
    obtain rfl : q = p := by simpa using hq
    exact h H hqH
  exact ⟨z, hz, fun H hH => h1 H ⟨p, by simp, hH⟩⟩

end SetModel
