module

public import PrikryForcing.Basic.PosetNames
public import PrikryForcing.Nonstationary.PrikryProperty
public import PrikryForcing.Nonstationary.Closure

/-!
# Iterands given by names

Let `A`, `R`, `S` be names, for a forcing notion `ℚ`, that are forced to be the set of conditions,
the order and the direct extension order of a forcing notion whose conditions have rank less than
`θ` (`IsStarName`). The relations "`p` forces `x ≤ y`" and "`p` forces `x ≤* y`" between the
conditions `p` of `ℚ` and the names `x`, `y` in `nmL P θ` are the data of an iterand:

* `IsStarName.isIterand`: they satisfy `IsIterand`;
* `IsStarName.iterandPrikry`: if the forcing notion is forced to have the Prikry property, they
  satisfy `IterandPrikry`;
* `IsStarName.isClosedIterand`: if `C` is a name that is forced to be a dense set for the direct
  extension order in which decreasing sequences of length less than `β` have lower bounds, then the
  relation "`p` forces `x ∈ C`" satisfies `IsClosedIterand β`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

theorem up_le : UP.{u} fun _ (c : Fin 4 → _) => Le (c 0) (c 1) (c 2) (c 3) := by prove_up

theorem up_mem : UP.{u} fun _ (c : Fin 2 → _) => c 0 ∈ c 1 := by prove_up

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {P Q A B C N p x y : V}

/-- The triples `(p, (x, y))` of a condition `p` and names `x`, `y` in `N` such that `p` forces
`x ≤ y` for the relation `B` on `A`. -/
noncomputable def leRel (P Q A B N : V) : V := sep (prod P (prod N N)) fun z =>
  up_le.{u}.Forced P Q (pfst z) ![A, B, pfst (psnd z), psnd (psnd z)]

/-- The pairs `(p, x)` of a condition `p` and a name `x` in `N` such that `p` forces `x ∈ C`. -/
noncomputable def memRel (P Q C N : V) : V := sep (prod P N) fun z =>
  up_mem.{u}.Forced P Q (pfst z) ![psnd z, C]

@[defn] protected theorem DP.forcedLe {f g h k l r s : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (hr : DT r) (hs : DT s) :
    DP fun c => up_le.{u}.Forced (f c) (g c) (h c) ![k c, l c, r c, s c] := by
  refine (DP.forcedUP up_le (v := ![k, l, r, s]) hf hg hh fun i => ?_).congr fun c =>
    iff_of_eq (congrArg _ (funext fun i => ?_))
  · fin_cases i <;> assumption
  · fin_cases i <;> rfl

@[defn] protected theorem DP.forcedMem {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => up_mem.{u}.Forced (f c) (g c) (h c) ![k c, l c] := by
  refine (DP.forcedUP up_mem (v := ![k, l]) hf hg hh fun i => ?_).congr fun c =>
    iff_of_eq (congrArg _ (funext fun i => ?_))
  · fin_cases i <;> assumption
  · fin_cases i <;> rfl

@[defn] protected theorem DT.leRel {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) :
    DT fun c => leRel (f c) (g c) (h c) (k c) (l c) := by unfold SetModel.leRel; prove_def

@[defn] protected theorem DT.memRel {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DT fun c => memRel (f c) (g c) (h c) (k c) := by
  unfold SetModel.memRel; prove_def

variable [Countable V] {ℚ : ForcingNotion V}

theorem mem_leRel : opair p (opair x y) ∈ leRel ℚ.P ℚ.R A B N ↔ x ∈ N ∧ y ∈ N ∧ p ∈ ℚ.P ∧
    ∀ H : Generic ℚ, p ∈ H → Le (H.val A) (H.val B) (H.val x) (H.val y) := by
  rw [leRel, mem_sep, opair_mem_prod, opair_mem_prod, pfst_opair, psnd_opair, pfst_opair,
    psnd_opair, up_le.forced_iff]
  exact ⟨fun h => ⟨h.1.2.1, h.1.2.2, h.2⟩, fun h => ⟨⟨h.2.2.1, h.1, h.2.1⟩, h.2.2⟩⟩

theorem mem_memRel : opair p x ∈ memRel ℚ.P ℚ.R C N ↔ x ∈ N ∧ p ∈ ℚ.P ∧
    ∀ H : Generic ℚ, p ∈ H → H.val x ∈ H.val C := by
  rw [memRel, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, up_mem.forced_iff]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2⟩⟩

/-- The names `A`, `R`, `S` are forced to be the set of conditions, the order and the direct
extension order of a forcing notion whose conditions have rank less than `θ`. -/
structure IsStarName (ℚ : ForcingNotion V) (A R S θ : V) : Prop where
  /-- The bound of the ranks is an ordinal. -/
  ord : IsOrd θ
  /-- The ranks of the conditions are less than `θ`. -/
  rank : ∀ H : Generic ℚ, H.val A ⊆ Vs (H.chkEmb θ)
  /-- The order is a poset. -/
  poset : ∀ H : Generic ℚ, IsPoset (H.val A) (H.val R)
  /-- The direct extension order is a poset. -/
  poset_star : ∀ H : Generic ℚ, IsPoset (H.val A) (H.val S)
  /-- Direct extensions are extensions. -/
  le_of_star : ∀ (H : Generic ℚ) x y, Le (H.val A) (H.val S) x y → Le (H.val A) (H.val R) x y

/-- The forcing notion of the extension `V[H]` that is the value of the names. -/
noncomputable def IsStarName.forcing {ℚ : ForcingNotion V} {A R S θ : V}
    (h : IsStarName ℚ A R S θ) (H : Generic ℚ) : ForcingNotion H.Ext where
  P := H.val A
  R := H.val R
  isPoset := h.poset H

end ZF

section ZFC

variable [IsZFC V] [Countable V] {ℚ : ForcingNotion V} {A R S C θ β : V}

namespace IsStarName

variable (h : IsStarName ℚ A R S θ)

include h

/-- The forcing relations of the names of the two orders are the data of an iterand. -/
theorem isIterand : IsIterand ℚ.P ℚ.R (leRel ℚ.P ℚ.R A R (nmL ℚ.P θ))
    (leRel ℚ.P ℚ.R A S (nmL ℚ.P θ)) := by
  have hP := ℚ.isPoset
  have hdense : ∀ B p x y, p ∈ ℚ.P → (∀ q, Le ℚ.P ℚ.R q p → ∃ r, Le ℚ.P ℚ.R r q ∧
      opair r (opair x y) ∈ leRel ℚ.P ℚ.R A B (nmL ℚ.P θ)) →
      opair p (opair x y) ∈ leRel ℚ.P ℚ.R A B (nmL ℚ.P θ) := fun B p x y hp h1 => by
    obtain ⟨r, -, h2⟩ := h1 p (hP.refl hp)
    obtain ⟨hx, hy, -⟩ := mem_leRel.1 h2
    refine mem_leRel.2 ⟨hx, hy, hp, fun H hH => ?_⟩
    obtain ⟨r, hr, -, h3⟩ := H.meets_below
      (D := fun r => opair r (opair x y) ∈ leRel ℚ.P ℚ.R A B (nmL ℚ.P θ)) (by prove_def) hH h1
    exact (mem_leRel.1 h3).2.2.2 H hr
  refine ⟨fun p x y h1 => ?_, fun p x y h1 => ?_, fun p q x y h1 hq => ?_, fun p q x y h1 hq => ?_,
    hdense R, hdense S, fun p x y z h1 h2 => ?_, fun p x y z h1 h2 => ?_, fun B hB hB' => ?_⟩
  · obtain ⟨hx, hy, hp, h2⟩ := mem_leRel.1 h1
    exact ⟨hp, mem_leRel.2 ⟨hx, hx, hp, fun H hH => (h.poset_star H).refl (h2 H hH).1⟩,
      mem_leRel.2 ⟨hy, hy, hp, fun H hH => (h.poset_star H).refl (h2 H hH).2.1⟩⟩
  · obtain ⟨hx, hy, hp, h2⟩ := mem_leRel.1 h1
    exact mem_leRel.2 ⟨hx, hy, hp, fun H hH => h.le_of_star H _ _ (h2 H hH)⟩
  · obtain ⟨hx, hy, -, h2⟩ := mem_leRel.1 h1
    exact mem_leRel.2 ⟨hx, hy, hq.1, fun H hH => h2 H (H.up hH hq)⟩
  · obtain ⟨hx, hy, -, h2⟩ := mem_leRel.1 h1
    exact mem_leRel.2 ⟨hx, hy, hq.1, fun H hH => h2 H (H.up hH hq)⟩
  · obtain ⟨hx, -, hp, h3⟩ := mem_leRel.1 h1
    obtain ⟨-, hz, -, h4⟩ := mem_leRel.1 h2
    exact mem_leRel.2 ⟨hx, hz, hp, fun H hH => (h.poset H).trans (h3 H hH) (h4 H hH)⟩
  · obtain ⟨hx, -, hp, h3⟩ := mem_leRel.1 h1
    obtain ⟨-, hz, -, h4⟩ := mem_leRel.1 h2
    exact mem_leRel.2 ⟨hx, hz, hp, fun H hH => (h.poset_star H).trans (h3 H hH) (h4 H hH)⟩
  · -- a name that is forced by all conditions to be a condition
    have ha : ∃ a, a ∈ nmL ℚ.P θ ∧ ∀ H : Generic ℚ, H.val a ∈ H.val A := by
      obtain ⟨a, ha, h1⟩ := up_mem.{u}.exists_full_of (ℚ := ℚ) h.ord ![A] (U := ℚ.P)
        fun H _ => by
          obtain ⟨y, hy⟩ := (h.poset H).1
          exact ⟨y, h.rank H y hy, hy⟩
      exact ⟨a, ha, fun H => h1 H (H.exists_mem.imp fun p hp => ⟨H.mem_P hp, hp⟩)⟩
    obtain ⟨a₀, ha₀, ha₁⟩ := ha
    obtain ⟨z, hz, h1, h2⟩ := exists_mixed (ℚ := ℚ) (θ := θ) (B := B) (a₀ := a₀)
      (fun p x hpx => ⟨(mem_leRel.1 (hB p x hpx)).2.2.1, (mem_leRel.1 (hB p x hpx)).1⟩) hB' ha₀
    have hzA : ∀ H : Generic ℚ, H.val z ∈ H.val A := fun H => by
      by_cases h3 : ∃ p x, opair p x ∈ B ∧ p ∈ H
      · obtain ⟨p, x, h4, h5⟩ := h3
        rw [h1 H p x h4 h5]; exact ((mem_leRel.1 (hB p x h4)).2.2.2 H h5).1
      · push Not at h3
        rw [h2 H h3]; exact ha₁ H
    refine ⟨z, fun p hp => mem_leRel.2 ⟨hz, hz, hp, fun H _ => (h.poset_star H).refl (hzA H)⟩,
      fun p x hpx => ?_⟩
    obtain ⟨hx, -, hp, -⟩ := mem_leRel.1 (hB p x hpx)
    exact ⟨mem_leRel.2 ⟨hz, hx, hp, fun H hH => by
        rw [← h1 H p x hpx hH]; exact (h.poset_star H).refl (hzA H)⟩,
      mem_leRel.2 ⟨hx, hz, hp, fun H hH => by
        rw [← h1 H p x hpx hH]; exact (h.poset_star H).refl (hzA H)⟩⟩

/-- If the forcing notion is forced to have the Prikry property, then its data have the Prikry
property. -/
theorem iterandPrikry (hS : ∀ H : Generic ℚ, PrikryProp (H.val A) (H.val R) (H.val S)) :
    IterandPrikry ℚ.P ℚ.R (leRel ℚ.P ℚ.R A R (nmL ℚ.P θ)) (leRel ℚ.P ℚ.R A S (nmL ℚ.P θ)) :=
  fun E hE p x hx => by
  have hP := ℚ.isPoset
  obtain ⟨hxN, -, hp, hx1⟩ := mem_leRel.1 hx
  -- the name of the open set
  let τ : V := nm (sep (prod (nmL ℚ.P θ) ℚ.P) fun w => opair (psnd w) (pfst w) ∈ E ∧
    opair (psnd w) (opair (pfst w) (pfst w)) ∈ leRel ℚ.P ℚ.R A R (nmL ℚ.P θ))
  have hτ : ∀ (H : Generic ℚ) u, u ∈ H.val τ ↔ ∃ q z, q ∈ H ∧ opair q z ∈ E ∧
      opair q (opair z z) ∈ leRel ℚ.P ℚ.R A R (nmL ℚ.P θ) ∧ u = H.val z := fun H u => by
    rw [H.mem_val]
    constructor
    · rintro ⟨z, q, h1, hq, rfl⟩
      have h2 := ((mem_sep).1 (NE_nm.1 h1).2).2
      rw [pfst_opair, psnd_opair] at h2
      exact ⟨q, z, hq, h2.1, h2.2, rfl⟩
    · rintro ⟨q, z, hq, h1, h2, rfl⟩
      refine ⟨z, q, NE_nm.2 ⟨H.mem_P hq, (mem_sep).2 ⟨opair_mem_prod.2
        ⟨(mem_leRel.1 h2).1, H.mem_P hq⟩, ?_⟩⟩, hq, rfl⟩
      rw [pfst_opair, psnd_opair]; exact ⟨h1, h2⟩
  -- a condition in the filter that forces an inequality between names
  have hle : ∀ (H : Generic ℚ) B a b q, a ∈ nmL ℚ.P θ → b ∈ nmL ℚ.P θ → q ∈ H →
      Le (H.val A) (H.val B) (H.val a) (H.val b) → ∃ r, r ∈ H ∧ Le ℚ.P ℚ.R r q ∧
        opair r (opair a b) ∈ leRel ℚ.P ℚ.R A B (nmL ℚ.P θ) := fun H B a b q ha hb hq h1 => by
    obtain ⟨r, hr, h2⟩ := up_le.{u}.exists_forced H ![A, B, a, b] h1
    obtain ⟨s, hs, h3, h4⟩ := H.dir hq hr
    exact ⟨s, hs, h3, mem_leRel.2 ⟨ha, hb, h3.1, fun K hK => h2 K (K.up hK h4)⟩⟩
  have hopen : ∀ H : Generic ℚ, IsOpen (H.val A) (H.val R) (H.val τ) := fun H a b ha hb => by
    obtain ⟨q, z, hq, h1, h2, rfl⟩ := (hτ H a).1 ha
    obtain ⟨y, hy, rfl⟩ := H.exists_mem_nmL h.ord (h.rank H b hb.1)
    obtain ⟨r, hr, h3, h4⟩ := hle H R y z q hy (mem_leRel.1 h2).1 hq hb
    exact (hτ H _).2 ⟨r, y, hr, hE q r z y h1 h3 h4, mem_leRel.2 ⟨hy, hy, h3.1, fun K hK =>
      (h.poset K).refl ((mem_leRel.1 h4).2.2.2 K hK).1⟩, rfl⟩
  have hQ : UP.{u} fun _ (c : Fin 6 → _) => Le (c 1) (c 3) (c 0) (c 4) ∧
      ((∀ r, Le (c 1) (c 2) r (c 0) → r ∉ c 5) ∨
        ∀ q, Le (c 1) (c 2) q (c 0) → ∃ r, Le (c 1) (c 2) r q ∧ r ∈ c 5) := by prove_up
  obtain ⟨y, hy, h1⟩ := hQ.exists_full (ℚ := ℚ) (p := p) h.ord ![A, R, S, x, τ] fun H hH => by
    obtain ⟨y, hy, h1⟩ := hS H (H.val τ) (hopen H) (H.val x) (hx1 H hH).1
    exact ⟨y, h.rank H y hy.1, hy, h1⟩
  refine ⟨y, mem_leRel.2 ⟨hy, hxN, hp, fun H hH => (h1 H hH).1⟩, fun q z hqz hq hzy q' z' hq' hz' =>
    ?_⟩
  obtain ⟨H, hH⟩ := exists_generic ℚ hq'.1
  have hqH := H.up hH hq'
  obtain ⟨hzN, -, -, h2⟩ := mem_leRel.1 hzy
  obtain ⟨hzN', -, -, h3⟩ := mem_leRel.1 hz'
  have h4 : H.val z ∈ H.val τ := (hτ H _).2 ⟨q, z, hqH, hqz, mem_leRel.2 ⟨hzN, hzN, hq.1,
      fun K hK =>
    (h.poset K).refl (h2 K hK).1⟩, rfl⟩
  have h5 := (h1 H (H.up hqH hq)).2.resolve_left fun h5 => h5 _ (h2 H hqH) h4
  obtain ⟨b, hb, h6⟩ := h5 _ (h3 H hH)
  obtain ⟨q₁, w, hq₁, h7, h8, rfl⟩ := (hτ H b).1 h6
  have hwN := (mem_leRel.1 h8).1
  obtain ⟨q₂, hq₂, h9, h10⟩ := H.dir hH hq₁
  obtain ⟨r, hr, h11, h12⟩ := hle H R w z' q₂ hwN hzN' hq₂ hb
  have h13 := hP.trans h11 h10
  refine ⟨r, w, hP.trans h11 h9, h12, hE q₁ r w w h7 h13 ?_⟩
  exact mem_leRel.2 ⟨hwN, hwN, h13.1, fun K hK => (mem_leRel.1 h8).2.2.2 K (K.up hK h13)⟩

/-- Let the name `C` be forced to be a set that is dense for the direct extension order and in which
decreasing sequences of length less than `β` have lower bounds. Then the relation "`p` forces
`x ∈ C`" is such a set for the data. -/
theorem isClosedIterand (hβ : IsOrd β) (hC : ∀ H : Generic ℚ, H.val C ⊆ H.val A)
    (hd : ∀ (H : Generic ℚ) x, x ∈ H.val A → ∃ y, y ∈ H.val C ∧ Le (H.val A) (H.val S) y x)
    (hcl : ∀ (H : Generic ℚ) μ f, μ ∈ H.chkEmb β → (∀ i, i ∈ μ → app f i ∈ H.val C) →
      (∀ i j, j ∈ μ → i ∈ j → Le (H.val A) (H.val S) (app f j) (app f i)) →
      ∃ y, y ∈ H.val C ∧ ∀ i, i ∈ μ → Le (H.val A) (H.val S) y (app f i)) :
    IsClosedIterand β ℚ.P ℚ.R (leRel ℚ.P ℚ.R A S (nmL ℚ.P θ)) (memRel ℚ.P ℚ.R C (nmL ℚ.P θ)) := by
  refine ⟨fun p x hx => ?_, fun p q x hx hq => ?_, fun p x hx => ?_, fun p μ f hp hμ hf hdec => ?_⟩
  · obtain ⟨hxN, hp, h1⟩ := mem_memRel.1 hx
    exact mem_leRel.2 ⟨hxN, hxN, hp, fun H hH => (h.poset_star H).refl (hC H _ (h1 H hH))⟩
  · obtain ⟨hxN, hp, h1⟩ := mem_memRel.1 hx
    exact mem_memRel.2 ⟨hxN, hq.1, fun H hH => h1 H (H.up hH hq)⟩
  · obtain ⟨hxN, -, hp, h1⟩ := mem_leRel.1 hx
    have hQ : UP.{u} fun _ (c : Fin 5 → _) => c 0 ∈ c 3 ∧ Le (c 1) (c 2) (c 0) (c 4) := by prove_up
    obtain ⟨y, hy, h2⟩ := hQ.exists_full (ℚ := ℚ) (p := p) h.ord ![A, S, C, x] fun H hH => by
      obtain ⟨y, hy, h2⟩ := hd H _ (h1 H hH).1
      exact ⟨y, h.rank H y h2.1, hy, h2⟩
    exact ⟨y, mem_memRel.2 ⟨hy, hp, fun H hH => (h2 H hH).1⟩,
      mem_leRel.2 ⟨hy, hxN, hp, fun H hH => (h2 H hH).2⟩⟩
  · have hμO := hβ.mem hμ
    -- the sequence of the values of the names
    have hval : ∀ H : Generic ℚ, ∃ g : H.Ext, ∀ i, i ∈ μ →
        app g (H.val (chk i)) = H.val (app f i) := fun H =>
      ⟨lam (H.val (chk μ)) fun i => ev H.gen (app (H.val (chk f)) i), fun i hi => by
        have h1 := H.chkEmb.map_app f i
        simp only [Generic.chkEmb_apply] at h1
        have h2 : H.val (chk i) ∈ H.val (chk μ) := H.chkEmb.mem_iff.2 hi
        rw [app_lam h2, ← h1]; exact H.ev_gen _⟩
    -- the name of the set of the values
    have hτ : ∀ (H : Generic ℚ) u, u ∈ H.val (nm (prod (repl μ (app f)) ℚ.P)) ↔
        ∃ i, i ∈ μ ∧ u = H.val (app f i) := fun H u => by
      rw [H.mem_val]
      constructor
      · rintro ⟨c, s, h1, -, rfl⟩
        obtain ⟨i, hi, rfl⟩ := (mem_repl).1 (opair_mem_prod.1 (NE_nm.1 h1).2).1
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨s, hs⟩ := H.exists_mem
        exact ⟨_, s, NE_nm.2 ⟨H.mem_P hs, opair_mem_prod.2 ⟨mem_repl_of_mem hi, H.mem_P hs⟩⟩, hs,
          rfl⟩
    have hQ : UP.{u} fun _ (c : Fin 5 → _) => c 0 ∈ c 3 ∧
        ∀ z, z ∈ c 4 → Le (c 1) (c 2) (c 0) z := by prove_up
    obtain ⟨y, hy, h2⟩ := hQ.exists_full (ℚ := ℚ) (p := p) h.ord
        ![A, S, C, nm (prod (repl μ (app f)) ℚ.P)] fun H hH => by
      obtain ⟨g, hg⟩ := hval H
      obtain ⟨y, hy, h2⟩ := hcl H (H.val (chk μ)) g (H.chkEmb.mem_iff.2 hμ) (fun i' hi' => by
          obtain ⟨i, hi, rfl⟩ := H.mem_val_chk.1 hi'
          rw [hg i hi]; exact (mem_memRel.1 (hf i hi)).2.2 H hH) (fun i' j' hj' hij' => by
          obtain ⟨j, hj, rfl⟩ := H.mem_val_chk.1 hj'
          obtain ⟨i, hi, rfl⟩ := H.mem_val_chk.1 hij'
          rw [hg i (hμO.trans hi hj), hg j hj]
          exact (mem_leRel.1 (hdec i j hj hi)).2.2.2 H hH)
      refine ⟨y, h.rank H y (hC H y hy), hy, fun z hz => ?_⟩
      obtain ⟨i, hi, rfl⟩ := (hτ H z).1 hz
      rw [← hg i hi]; exact h2 _ (H.chkEmb.mem_iff.2 hi)
    exact ⟨y, mem_memRel.2 ⟨hy, hp, fun H hH => (h2 H hH).1⟩, fun i hi =>
      mem_leRel.2 ⟨hy, (mem_memRel.1 (hf i hi)).1, hp, fun H hH =>
        (h2 H hH).2 _ ((hτ H _).2 ⟨i, hi, rfl⟩)⟩⟩

end IsStarName

end ZFC

end SetModel
