module

public import PrikryForcing.Nonstationary.Defs

/-!
# Mixing the tails of conditions

Let `P_α` be an iteration with nonstationary support and `β ≤ α`.

* `TailLe D β q p`: from the stage `β` on, `q` is a direct extension of `p`.
* `NSData.nsP_mem_Vs`: the iteration `P_β` is an element of `V_γ` for every inaccessible `γ` above
  `β`.
* `NSData.exists_mix`: let `t u ∈ P_α` be conditions with `t u ↾ β = u`, for `u` in an antichain `A`
  of `P_β`. For every `r ∈ P_β` there is a condition `q ∈ P_α` with `q ↾ β = r` such that every `u`
  in `A` forces the values of `q` and `t u` to be direct extensions of each other, on the part of the
  support of `t u` from `β` on.
* `NSData.exists_tail`: if densely many extensions of `r ∈ P_β` have a tail that is a direct
  extension of the tail of `p` and gives a condition in the open set `K`, then there is one such
  tail for `r`, when `K` is determined by dense subsets of `P_β`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} {D K α β γ δ p q r s u x y z a b : V}

section ZF

variable [IsZF V]

/-- From the stage `β` on, the condition `q` is a direct extension of `p`. -/
def TailLe (D β q p : V) : Prop :=
  ∀ γ, γ ∈ dom p → γ ∉ β → γ ∈ dom q ∧ FS D γ (rst q γ) (app q γ) (app p γ)

@[defn] protected theorem DP.tailLe {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => TailLe (f c) (g c) (h c) (k c) := by
  unfold SetModel.TailLe; prove_def

theorem SLe.tailLe (h : SLe D α q p) (β : V) : TailLe D β q p := fun γ hγ _ =>
  (sLe_iff.1 h).2.2 γ hγ

theorem TailLe.mono (h : TailLe D β q p) (hβ : β ⊆ γ) : TailLe D γ q p := fun δ hδ h1 =>
  h δ hδ fun h2 => h1 (hβ δ h2)

namespace NSData

variable (hD : NSData D)

include hD

/-- Two conditions are in the order if their restrictions to `β` are, and the tail of the first one
is a direct extension. -/
theorem nLe_of (hO : IsOrd β) (hp : IsCond D α p) (hq : IsCond D α q)
    (h : NLe D β (rst p β) (rst q β)) (ht : TailLe D β p q) : NLe D α p q := by
  obtain ⟨-, -, h3, b, hb, h4⟩ := nLe_iff.1 h
  have hr : ∀ γ, γ ∈ dom q → γ ∈ β → γ ∈ dom (rst q β) ∧ rst (rst p β) γ = rst p γ ∧
      app (rst p β) γ = app p γ ∧ app (rst q β) γ = app q γ := fun γ hγ h2 =>
    ⟨mem_dom_rst.2 ⟨hγ, h2⟩, rst_rst (hO.1 γ h2), app_rst h2, app_rst h2⟩
  refine nLe_iff.2 ⟨hp, hq, fun γ hγ => ?_, b, mem_fins_of_subset hb fun z hz =>
    (mem_dom_rst.1 (fins_subset hb z hz)).1, fun γ hγ hγb => ?_⟩
  · by_cases h2 : γ ∈ β
    · obtain ⟨e0, e1, e2, e3⟩ := hr γ hγ h2
      have := h3 γ e0
      rw [e1, e2, e3] at this
      exact ⟨(mem_dom_rst.1 this.1).1, this.2⟩
    · exact ⟨(ht γ hγ h2).1, hD.fL (hq.2.1 γ hγ).2 (ht γ hγ h2).2⟩
  · by_cases h2 : γ ∈ β
    · obtain ⟨e0, e1, e2, e3⟩ := hr γ hγ h2
      have := h4 γ e0 hγb
      rwa [e1, e2, e3] at this
    · exact (ht γ hγ h2).2

/-- The relation of tails is transitive. -/
theorem tailLe_trans (hα : IsOrd α) (h : TailLe D β p q) (h' : TailLe D β q r) (hpq : NLe D α p q)
    (hr : IsCond D α r) : TailLe D β p r := fun γ hγ hγβ => by
  obtain ⟨h1, h2⟩ := h' γ hγ hγβ
  obtain ⟨h3, h4⟩ := h γ h1 hγβ
  have hI := hD.iterand γ (hr.2.1 γ hγ).2
  exact ⟨h3, hI.trans_S _ _ _ _ h4 (hI.mono_S _ _ _ _ h2
    (hpq.rst (hα.1 γ (hr.2.1 γ hγ).1) (hα.mem (hr.2.1 γ hγ).1)))⟩

omit hD in
/-- Two conditions are in the direct extension order if their restrictions to `β` are, and the tail
of the first one is a direct extension. -/
theorem sLe_of (hO : IsOrd β) (hp : IsCond D α p) (hq : IsCond D α q)
    (h : SLe D β (rst p β) (rst q β)) (ht : TailLe D β p q) : SLe D α p q := by
  obtain ⟨-, -, h3⟩ := sLe_iff.1 h
  refine sLe_iff.2 ⟨hp, hq, fun γ hγ => ?_⟩
  by_cases h2 : γ ∈ β
  · have := h3 γ (mem_dom_rst.2 ⟨hγ, h2⟩)
    rw [rst_rst (hO.1 γ h2), app_rst h2, app_rst h2] at this
    exact ⟨(mem_dom_rst.1 this.1).1, this.2⟩
  · exact ht γ hγ h2

omit hD in
theorem rst_splice_self (hu : IsCond D β u) (hp : IsPFn p) : rst (splice β u p) β = u := by
  rw [hu.1.rst_splice_of_subset hp (Subset.refl β), hu.rst_self]

theorem tailLe_splice (hα : IsOrd α) (hβ : IsOrd β) (hβα : β ⊆ α) (hp : IsCond D α p)
    (hu : NLe D β u (rst p β)) : TailLe D β (splice β u p) p := fun γ hγ h => by
  have h1 : γ ∈ dom (splice β u p) := mem_dom_splice.2 (.inr ⟨h, hγ⟩)
  have h2 := (hD.splice_mem hα hβ hβα hp hu).2.2.2 γ h1
  refine ⟨h1, ?_⟩
  rw [app_splice_of_notMem h] at h2 ⊢
  exact h2

/-- The splice of `u ≤ p ↾ β` and `p` extends `p`. -/
theorem splice_nLe (hα : IsOrd α) (hβ : IsOrd β) (hβα : β ⊆ α) (hp : IsCond D α p)
    (hu : NLe D β u (rst p β)) : NLe D α (splice β u p) p :=
  hD.nLe_of hβ (hD.splice_mem hα hβ hβα hp hu) hp
    (by rwa [rst_splice_self hu.left hp.1]) (hD.tailLe_splice hα hβ hβα hp hu)

/-- The splice of `u ≤* p ↾ β` and `p` is a direct extension of `p`. -/
theorem splice_sLe (hα : IsOrd α) (hβ : IsOrd β) (hβα : β ⊆ α) (hp : IsCond D α p)
    (hu : SLe D β u (rst p β)) : SLe D α (splice β u p) p :=
  sLe_of hβ (hD.splice_mem hα hβ hβα hp (hD.sLe_nLe hu)) hp
    (by rwa [rst_splice_self hu.left hp.1]) (hD.tailLe_splice hα hβ hβα hp (hD.sLe_nLe hu))

/-- If `p` extends `q` and the restriction of `p` to `β` extends `u ≤ q ↾ β`, then `p` extends the
splice of `u` and `q`. -/
theorem nLe_splice (hα : IsOrd α) (hβ : IsOrd β) (hβα : β ⊆ α) (h : NLe D α p q)
    (hu : NLe D β u (rst q β)) (h' : NLe D β (rst p β) u) : NLe D α p (splice β u q) := by
  obtain ⟨h1, h2, h3, b, hb, h4⟩ := nLe_iff.1 h
  obtain ⟨-, h6, h7, c, hc, h8⟩ := nLe_iff.1 h'
  have hs := hD.splice_mem hα hβ hβα h2 hu
  have hcase : ∀ γ, γ ∈ dom (splice β u q) → (γ ∈ β ∧ γ ∈ dom u) ∨ (γ ∉ β ∧ γ ∈ dom q) :=
    fun γ hγ => mem_dom_splice.1 hγ
  refine nLe_iff.2 ⟨h1, hs, fun γ hγ => ?_, sep (b ∪ c) fun γ => γ ∈ dom (splice β u q), ?_,
    fun γ hγ hγb => ?_⟩
  · rcases hcase γ hγ with ⟨h9, h10⟩ | ⟨h9, h10⟩
    · have := h7 γ h10
      rw [rst_rst (hβ.1 γ h9), app_rst h9] at this
      rw [app_splice_of_mem h9]
      exact ⟨(mem_dom_rst.1 this.1).1, this.2⟩
    · rw [app_splice_of_notMem h9]; exact h3 γ h10
  · have h9 : b ∪ c ∈ fins (dom q ∪ dom u) := union_mem_fins
      (fins_mono (fun z hz => mem_union.2 (.inl hz)) _ hb)
      (fins_mono (fun z hz => mem_union.2 (.inr hz)) _ hc)
    exact mem_fins_of_subset (fins_of_subset h9 fun z hz => ((mem_sep).1 hz).1) fun z hz =>
      ((mem_sep).1 hz).2
  · have h9 : γ ∉ b ∪ c := fun h => hγb ((mem_sep).2 ⟨h, hγ⟩)
    rcases hcase γ hγ with ⟨h10, h11⟩ | ⟨h10, h11⟩
    · have := h8 γ h11 fun h => h9 (mem_union.2 (.inr h))
      rw [rst_rst (hβ.1 γ h10), app_rst h10] at this
      rwa [app_splice_of_mem h10]
    · rw [app_splice_of_notMem h10]
      exact h4 γ h11 fun h => h9 (mem_union.2 (.inl h))

end NSData

end ZF

section ZFC

variable [IsZFC V]

namespace NSData

variable (hD : NSData D)

include hD

/-- If `q` extends `s`, then the splice of `u ≤ q ↾ β` and `q` extends the splice of `u` and `s`. -/
theorem splice_mono (hα : IsOrd α) (hβ : IsOrd β) (hβα : β ⊆ α) (h : NLe D α q s)
    (hu : NLe D β u (rst q β)) : NLe D α (splice β u q) (splice β u s) := by
  refine hD.nLe_splice hα hβ hβα (hD.nLe_trans hα (hD.splice_nLe hα hβ hβα h.left hu) h)
    (hD.nLe_trans hβ hu (h.rst hβα hβ)) ?_
  rw [rst_splice_self hu.left h.left.1]; exact hD.nLe_refl hu.left

/-- The iteration `P_β` is an element of `V_γ` for every inaccessible cardinal `γ` above `β`. -/
theorem nsP_mem_Vs (hγ : IsInacc γ) (hβ : β ∈ γ) : nsP D β ∈ Vs γ := by
  classical
  have hl : IsLim γ := hγ.1.1
  have hO : IsOrd γ := hl.1
  have hs : ∀ x y, x ∈ Vs γ → y ⊆ x → y ∈ Vs γ := fun x y hx h =>
    (mem_Vs hO).2 ((isOrd_rk y).mem_of_subset_of_mem hO (rk_mono h) ((mem_Vs hO).1 hx))
  have h1 : repl β (fun δ => nam D δ) ∈ Vs γ := by
    refine hγ.smallCard.mem_Vs (SizeLt.repl hO ⟨β, hβ, .refl β⟩) fun z hz => ?_
    obtain ⟨δ, hδ, rfl⟩ := (mem_repl).1 hz
    by_cases h : δ ∈ dom D
    · exact hD.small δ h γ hγ (hO.trans hδ hβ)
    · have : nam D δ = ∅ := eq_empty_iff.2 fun x hx => by
        obtain ⟨p, y, h1⟩ := mem_nam.1 hx
        rw [FS, app_eq_empty h, psnd] at h1
        obtain ⟨z, hz, -⟩ := mem_sUnion.1 h1
        obtain ⟨w, hw, -⟩ := mem_sUnion.1 ((mem_sep).1 hz).1
        exact notMem_empty w hw
      rw [this]
      exact ord_mem_Vs hl (hO.trans empty_mem_omega hγ.2.1)
  exact hs _ _ (power_mem_Vs hl (prod_mem_Vs hl (ord_mem_Vs hl hβ) (sUnion_mem_Vs hl h1)))
    fun p hp => ((mem_sep).1 hp).1

/-- If `γ` is inaccessible and `β < γ`, then the iteration `P_β` has fewer than `γ` elements. -/
theorem sizeLt_nsP (hγ : IsInacc γ) (hβ : β ∈ γ) : SizeLt (nsP D β) γ :=
  hγ.sizeLt_of_mem (hD.nsP_mem_Vs hγ hβ)

/-! ### Mixing tails -/

/-- Let `X` be a subset of the union of the supports of the conditions `t u`, for `u` in a subset `A` of
`P_β`, without elements in `β`. Then `X` is not stationary in any inaccessible `γ ⊆ α`. -/
theorem nonstatSupp_mix (hβ : IsOrd β) {A t X : V} (hA : A ⊆ nsP D β)
    (ht : ∀ u, u ∈ A → IsCond D α (app t u))
    (hX : ∀ ξ, ξ ∈ X → ξ ∉ β ∧ ∃ u, u ∈ A ∧ ξ ∈ dom (app t u)) : NonstatSupp α X :=
  fun γ hγ hγα => by
    have hγO : IsOrd γ := hγ.1.1.1
    rcases hβ.mem_or_subset hγO with h | h
    · obtain ⟨C, hC, h1⟩ := exists_fn (R := fun u C => IsClub γ C ∧ ∀ ξ, ξ ∈ C → ξ ∉ dom (app t u)) A
        fun u hu => (ht u hu).2.2.1 γ hγ hγα
      have h2 : SizeLt A γ := SmallCard.subset hA (hγ.sizeLt_of_mem (hD.nsP_mem_Vs hγ h))
      refine ⟨_, isClub_family hγ.smallCard h2 (C := app C) (by prove_def) fun u hu => (h1 u hu).1,
        fun ξ hξ hξX => ?_⟩
      obtain ⟨-, u, hu, h3⟩ := hX ξ hξX
      exact (h1 u hu).2 ξ (((mem_sep).1 hξ).2 u hu) h3
    · exact ⟨γ, isClub_self hγ.smallCard, fun ξ hξ hξX => (hX ξ hξX).1 (h ξ hξ)⟩

/-- **Mixing of tails.** Let `t u ∈ P_α` be conditions with `t u ↾ β = u`, for the elements `u` of an
antichain `A` of `P_β`, and `r ∈ P_β`. There is a condition `q` with `q ↾ β = r` such that every
condition that extends an initial segment of `q` and an element `u` of `A` forces that the values of
`q` and `t u` are equivalent, at the stages of the support of `t u`. -/
theorem exists_mix (hα : IsOrd α) (hβ : IsOrd β) (hβα : β ⊆ α) (hr : IsCond D β r) {A t : V}
    (hA : IsAntichain (nsP D β) (nsR D β) A)
    (ht : ∀ u, u ∈ A → IsCond D α (app t u) ∧ rst (app t u) β = u) :
    ∃ q, IsCond D α q ∧ rst q β = r ∧
      (∀ δ, δ ∈ dom q → δ ∉ β → ∃ u, u ∈ A ∧ δ ∈ dom (app t u)) ∧
      ∀ u δ, u ∈ A → δ ∈ dom (app t u) → δ ∉ β → δ ∈ dom q ∧
        ∀ q', NLe D δ q' (rst q δ) → NLe D β (rst q' β) u →
          FS D δ q' (app q δ) (app (app t u) δ) ∧ FS D δ q' (app (app t u) δ) (app q δ) := by
  let X : V := sep α fun δ => δ ∉ β ∧ ∃ u, u ∈ A ∧ δ ∈ dom (app t u)
  have hX : ∀ δ, δ ∈ X ↔ δ ∈ α ∧ δ ∉ β ∧ ∃ u, u ∈ A ∧ δ ∈ dom (app t u) := fun δ => mem_sep
  have hX' : ∀ δ, δ ∈ X → IsOrd δ ∧ β ⊆ δ ∧ δ ∈ dom D := fun δ hδ => by
    obtain ⟨h1, h2, u, hu, h3⟩ := (hX δ).1 hδ
    exact ⟨hα.mem h1, ((hα.mem h1).mem_or_subset hβ).resolve_left h2, ((ht u hu).1.2.1 δ h3).2⟩
  let Φ : V → V → V → Prop := fun δ g y => (∀ p, p ∈ nsP D δ → FS D δ p y y) ∧
    ∀ u, u ∈ A → δ ∈ dom (app t u) → ∀ q', NLe D δ q' (splice β r g) → NLe D β (rst q' β) u →
      FS D δ q' y (app (app t u) δ) ∧ FS D δ q' (app (app t u) δ) y
  -- one step of the recursion
  have step : ∀ δ g, δ ∈ X → IsFn g (X ∩ δ) → (∀ γ, γ ∈ X → γ ∈ δ →
      app g γ ∈ bigU α (fun δ => nam D δ) ∧ Φ γ (rst g γ) (app g γ)) →
      ∃ y, y ∈ bigU α (fun δ => nam D δ) ∧ Φ δ g y := fun δ g hδ hg ih => by
    obtain ⟨hδO, hβδ, hδD⟩ := hX' δ hδ
    have hδα := ((hX δ).1 hδ).1
    have hI := hD.iterand δ hδD
    have hgd : ∀ ε, ε ∈ dom g ↔ ε ∈ X ∧ ε ∈ δ := fun ε => by rw [hg.dom_eq, mem_inter]
    -- a condition that extends the mixture and `u` extends `t u`
    have key : ∀ u, u ∈ A → ∀ q', NLe D δ q' (splice β r g) → NLe D β (rst q' β) u →
        NLe D δ q' (rst (app t u) δ) := fun u hu q' hq' hu' => by
      obtain ⟨h2, h3⟩ := ht u hu
      obtain ⟨h4, -, h5, b, hb, h6⟩ := nLe_iff.1 hq'
      obtain ⟨-, -, h7, c, hc, h8⟩ := nLe_iff.1 hu'
      have hmem : ∀ ε, ε ∈ dom (app t u) → ε ∈ β → ε ∈ dom u ∧ app u ε = app (app t u) ε :=
        fun ε hε hεβ => by
          have := (mem_dom_rst (a := β)).2 ⟨hε, hεβ⟩
          rw [h3] at this
          refine ⟨this, ?_⟩
          conv_lhs => rw [← h3]
          exact app_rst hεβ
      have hmem' : ∀ ε, ε ∈ dom (app t u) → ε ∈ δ → ε ∉ β → ε ∈ dom (splice β r g) ∧
          app (splice β r g) ε = app g ε ∧ FS D ε (rst q' ε) (app g ε) (app (app t u) ε) :=
        fun ε hε hεδ hεβ => by
          have h9 : ε ∈ X := (hX ε).2 ⟨hα.trans hεδ hδα, hεβ, u, hu, hε⟩
          have hεO := hδO.mem hεδ
          have hβε := (hX' ε h9).2.1
          refine ⟨mem_dom_splice.2 (.inr ⟨hεβ, (hgd ε).2 ⟨h9, hεδ⟩⟩), app_splice_of_notMem hεβ, ?_⟩
          refine ((ih ε h9 hεδ).2.2 u hu hε (rst q' ε) ?_ ?_).1
          · have := hq'.rst (hδO.1 ε hεδ) hεO
            rwa [hr.1.rst_splice hg.isPFn, hr.1.rst_eq fun ξ hξ => hβε ξ (hr.dom_subset ξ hξ)]
              at this
          · rwa [rst_rst hβε]
      refine nLe_iff.2 ⟨h4, h2.rst (hα.1 δ hδα) hδO, fun ε hε => ?_,
        sep (b ∪ c) fun ε => ε ∈ dom (rst (app t u) δ), ?_, fun ε hε hεb => ?_⟩
      · obtain ⟨h9, h10⟩ := mem_dom_rst.1 hε
        rw [app_rst h10]
        by_cases h : ε ∈ β
        · obtain ⟨h11, h12⟩ := hmem ε h9 h
          have := h7 ε h11
          rw [rst_rst (hβ.1 ε h), app_rst h, h12] at this
          exact ⟨(mem_dom_rst.1 this.1).1, this.2⟩
        · obtain ⟨h11, h12, h13⟩ := hmem' ε h9 h10 h
          have hεD := (h2.2.1 ε h9).2
          obtain ⟨h14, h15⟩ := h5 ε h11
          rw [h12] at h15
          exact ⟨h14, (hD.iterand ε hεD).trans_L _ _ _ _ h15 (hD.fL hεD h13)⟩
      · have h9 : b ∪ c ∈ fins (dom (splice β r g) ∪ dom u) := union_mem_fins
          (fins_mono (fun z hz => mem_union.2 (.inl hz)) _ hb)
          (fins_mono (fun z hz => mem_union.2 (.inr hz)) _ hc)
        exact mem_fins_of_subset (fins_of_subset h9 fun z hz => ((mem_sep).1 hz).1) fun z hz =>
          ((mem_sep).1 hz).2
      · obtain ⟨h9, h10⟩ := mem_dom_rst.1 hε
        have h16 : ε ∉ b ∪ c := fun h => hεb ((mem_sep).2 ⟨h, hε⟩)
        rw [app_rst h10]
        by_cases h : ε ∈ β
        · obtain ⟨h11, h12⟩ := hmem ε h9 h
          have := h8 ε h11 fun h => h16 (mem_union.2 (.inr h))
          rwa [rst_rst (hβ.1 ε h), app_rst h, h12] at this
        · obtain ⟨h11, h12, h13⟩ := hmem' ε h9 h10 h
          have h15 := h6 ε h11 fun h => h16 (mem_union.2 (.inl h))
          rw [h12] at h15
          exact (hD.iterand ε (h2.2.1 ε h9).2).trans_S _ _ _ _ h15 h13
    -- the values that are mixed
    let B : V := sep (prod (nsP D δ) (nam D δ)) fun z => ∃ u, u ∈ A ∧ δ ∈ dom (app t u) ∧
      NLe D δ (pfst z) (splice β r g) ∧ NLe D β (rst (pfst z) β) u ∧ psnd z = app (app t u) δ
    have hval : ∀ u, u ∈ A → δ ∈ dom (app t u) → ∀ q', NLe D δ q' (splice β r g) →
        NLe D β (rst q' β) u → FS D δ q' (app (app t u) δ) (app (app t u) δ) :=
      fun u hu hδu q' h2 h3 => hI.mono_S _ _ _ _ ((ht u hu).1.2.2.2 δ hδu) (key u hu q' h2 h3)
    have hB : ∀ q' x, opair q' x ∈ B ↔ ∃ u, u ∈ A ∧ δ ∈ dom (app t u) ∧
        NLe D δ q' (splice β r g) ∧ NLe D β (rst q' β) u ∧ x = app (app t u) δ := fun q' x => by
      rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
      refine and_iff_right_of_imp ?_
      rintro ⟨u, hu, h2, h3, h4, rfl⟩
      exact ⟨mem_nsP.2 h3.left, mem_nam.2 ⟨_, _, hval u hu h2 q' h3 h4⟩⟩
    obtain ⟨y, h2, h3⟩ := hI.mix B (fun q' x h => by
      obtain ⟨u, hu, h2, h3, h4, rfl⟩ := (hB q' x).1 h
      exact hval u hu h2 q' h3 h4) fun p q s x z hp hq h2 h3 => by
      obtain ⟨u, hu, h4, h5, h6, rfl⟩ := (hB p x).1 hp
      obtain ⟨w, hw, h7, h8, h9, rfl⟩ := (hB q z).1 hq
      rw [hA.2 u w (rst s β) hu hw (hD.nLe_trans hβ (NLe.rst h2 hβδ hβ) h6)
        (hD.nLe_trans hβ (NLe.rst h3 hβδ hβ) h9)]
    refine ⟨y, (mem_bigU).2 ⟨δ, hδα, mem_nam.2 ⟨∅, y, h2 ∅ (mem_nsP.2 isCond_empty)⟩⟩, h2,
      fun u hu h4 q' h5 h6 => h3 q' _ ((hB q' _).2 ⟨u, hu, h4, h5, h6, rfl⟩)⟩
  -- the mixture is a condition
  obtain ⟨f, hf, h1⟩ := exists_rec (fun δ hδ => (hX' δ hδ).1) step (by prove_def)
  have hfX : dom f = X := hf.dom_eq
  have hd : ∀ δ, δ ∈ dom (splice β r f) ↔ δ ∈ dom r ∨ δ ∈ X := fun δ => by
    rw [mem_dom_splice, hfX]
    exact ⟨fun h => h.imp And.right And.right, fun h => h.imp (fun h => ⟨hr.dom_subset δ h, h⟩)
      fun h => ⟨((hX δ).1 h).2.1, h⟩⟩
  have hs : ∀ δ, δ ∈ X → rst (splice β r f) δ = splice β r (rst f δ) := fun δ hδ => by
    rw [hr.1.rst_splice hf.isPFn, hr.1.rst_eq fun ξ hξ => (hX' δ hδ).2.1 ξ (hr.dom_subset ξ hξ)]
  have hc : IsCond D α (splice β r f) := by
    refine isCond_of hα (hr.1.splice hf.isPFn β) (fun δ hδ => ?_)
      (hr.2.2.1.union hβ (hD.nonstatSupp_mix hβ hA.1 (X := X) (t := t)
        (fun u hu => (ht u hu).1) fun ξ hξ => ((hX ξ).1 hξ).2) fun ξ hξ => ?_) fun δ hδ hc => ?_
    · rcases (hd δ).1 hδ with h | h
      exacts [⟨hβα δ (hr.dom_subset δ h), (hr.2.1 δ h).2⟩, ⟨((hX δ).1 h).1, (hX' δ h).2.2⟩]
    · exact ((hd ξ).1 hξ).imp (fun h => ⟨hr.dom_subset ξ h, h⟩) fun h => ⟨((hX ξ).1 h).2.1, h⟩
    · rcases (hd δ).1 hδ with h | h
      · have h2 := hr.dom_subset δ h
        rw [hr.1.rst_splice_of_subset hf.isPFn (hβ.1 δ h2), app_splice_of_mem h2]
        exact hr.2.2.2 δ h
      · rw [app_splice_of_notMem ((hX δ).1 h).2.1]
        exact (h1 δ h).2.1 _ (mem_nsP.2 hc)
  refine ⟨splice β r f, hc, rst_splice_self hr hf.isPFn, fun δ hδ h => ?_, fun u δ hu hδ h => ?_⟩
  · exact ((hX δ).1 (((hd δ).1 hδ).resolve_left fun h' => h (hr.dom_subset δ h'))).2.2
  · have h2 : δ ∈ X := (hX δ).2 ⟨((ht u hu).1.2.1 δ hδ).1, h, u, hu, hδ⟩
    refine ⟨(hd δ).2 (.inr h2), fun q' hq' hu' => ?_⟩
    rw [hs δ h2] at hq'
    rw [app_splice_of_notMem h]
    exact (h1 δ h2).2.2 u hu hδ q' hq' hu'

/-- **A tail for a condition.** Let `K` be a set of conditions of `P_α` that contains, with `t`,
every condition `q` such that `q ↾ β` extends `t ↾ β` and the tail of `q` is a direct extension of the
tail of `t`, and that is determined by dense subsets of `P_β`. If below each extension of `r ∈ P_β`
some `u ∈ P_β` has a tail that is a direct extension of the tail of `p` and forms with `u` an element
of `K`, then `r` has such a tail. -/
theorem exists_tail (hα : IsOrd α) (hβ : IsOrd β) (hβα : β ⊆ α) (hp : IsCond D α p)
    (hr : IsCond D β r)
    (hK : ∀ t q, t ∈ K → IsCond D α q → NLe D β (rst q β) (rst t β) → TailLe D β q t → q ∈ K)
    (hK' : ∀ q, IsCond D α q →
      (∀ u, NLe D β u (rst q β) → ∃ u', NLe D β u' u ∧ splice β u' q ∈ K) → q ∈ K)
    (h : ∀ r', NLe D β r' r → ∃ t, t ∈ K ∧ IsCond D α t ∧ NLe D β (rst t β) r' ∧ TailLe D β t p) :
    ∃ q, q ∈ K ∧ IsCond D α q ∧ rst q β = r ∧ TailLe D β q p := by
  let E : V := sep (nsP D β) fun u => NLe D β u r ∧
    ∃ t, t ∈ K ∧ t ∈ nsP D α ∧ rst t β = u ∧ TailLe D β t p
  have hE : ∀ u, u ∈ E ↔ u ∈ nsP D β ∧ NLe D β u r ∧
      ∃ t, t ∈ K ∧ t ∈ nsP D α ∧ rst t β = u ∧ TailLe D β t p := fun u => mem_sep
  obtain ⟨A, hAE, hA, hA'⟩ := exists_antichain (hD.isPoset hβ) (D := E) fun u hu => ((hE u).1 hu).1
  obtain ⟨t, -, ht⟩ := exists_fn
    (R := fun u t => t ∈ K ∧ t ∈ nsP D α ∧ rst t β = u ∧ TailLe D β t p) A
    fun u hu => ((hE u).1 (hAE u hu)).2.2
  obtain ⟨q, hq, hqr, -, h1⟩ := hD.exists_mix hα hβ hβα hr hA (t := t) fun u hu =>
    ⟨mem_nsP.1 (ht u hu).2.1, (ht u hu).2.2.1⟩
  -- every extension of `r` is compatible with an element of `A`
  have hpre : ∀ r', NLe D β r' r → ∃ a s, a ∈ A ∧ NLe D β s r' ∧ NLe D β s a := fun r' hr' => by
    obtain ⟨t', h2, h3, h4, h5⟩ := h r' hr'
    obtain ⟨a, s, ha, h6, h7⟩ := hA' (rst t' β)
      ((hE _).2 ⟨mem_nsP.2 h4.left, hD.nLe_trans hβ h4 hr', t', h2, mem_nsP.2 h3, rfl, h5⟩)
    exact ⟨a, s, ha, hD.nLe_trans hβ h6 h4, h7⟩
  -- an extension of `q` and of `a ∈ A` extends `t a`
  have key : ∀ a, a ∈ A → ∀ γ, IsOrd γ → γ ⊆ α → β ⊆ γ → ∀ q', NLe D γ q' (rst q γ) →
      NLe D β (rst q' β) a → NLe D γ q' (rst (app t a) γ) := fun a ha γ hγ hγα hβγ q' h2 h3 => by
    have h4 : NLe D β (rst q' β) (rst (rst q γ) β) := h2.rst hβγ hβ
    have h5 := hD.nLe_splice hγ hβ hβγ h2 h4 (hD.nLe_refl h4.left)
    refine hD.nLe_trans hγ h5 (hD.nLe_of hβ h5.right
      ((mem_nsP.1 (ht a ha).2.1).rst hγα hγ) ?_ fun ε hε hεβ => ?_)
    · rw [rst_splice_self h4.left (hq.1.rst γ), rst_rst hβγ, (ht a ha).2.2.1]; exact h3
    · obtain ⟨h6, h7⟩ := mem_dom_rst.1 hε
      obtain ⟨h8, h9⟩ := h1 a ε ha h6 hεβ
      have hεO := hγ.mem h7
      have hβε := (hεO.mem_or_subset hβ).resolve_left hεβ
      refine ⟨mem_dom_splice.2 (.inr ⟨hεβ, mem_dom_rst.2 ⟨h8, h7⟩⟩), ?_⟩
      rw [app_splice_of_notMem hεβ, app_rst h7, app_rst h7]
      refine (h9 _ ?_ ?_).1
      · have := (hD.nLe_trans hγ (hD.splice_nLe hγ hβ hβγ (hq.rst hγα hγ) h4)
          (hD.nLe_refl (hq.rst hγα hγ))).rst (hγ.1 ε h7) hεO
        rwa [rst_rst (hγ.1 ε h7)] at this
      · rw [rst_rst hβε, rst_splice_self h4.left (hq.1.rst γ)]; exact h3
  refine ⟨q, hK' q hq fun u hu => ?_, hq, hqr, fun γ hγ hγβ => ?_⟩
  · obtain ⟨a, s, ha, h3, h4⟩ := hpre u (hqr ▸ hu)
    have h5 := hD.nLe_trans hβ h3 hu
    have h6 := hD.splice_mem hα hβ hβα hq h5
    refine ⟨s, h3, hK _ _ (ht a ha).1 h6 ?_ fun γ hγ hγβ => ?_⟩
    · rw [rst_splice_self h3.left hq.1, (ht a ha).2.2.1]; exact h4
    · obtain ⟨h7, h8⟩ := h1 a γ ha hγ hγβ
      have hγα := (hq.2.1 γ h7).1
      have hβγ := ((hα.mem hγα).mem_or_subset hβ).resolve_left hγβ
      refine ⟨mem_dom_splice.2 (.inr ⟨hγβ, h7⟩), ?_⟩
      rw [app_splice_of_notMem hγβ]
      refine (h8 _ ((hD.splice_nLe hα hβ hβα hq h5).rst (hα.1 γ hγα) (hα.mem hγα)) ?_).1
      rw [rst_rst hβγ, rst_splice_self h3.left hq.1]; exact h4
  · have hγα := (hp.2.1 γ hγ).1
    have hγO := hα.mem hγα
    have hβγ := (hγO.mem_or_subset hβ).resolve_left hγβ
    have hsub := hα.1 γ hγα
    have hI := hD.iterand γ (hp.2.1 γ hγ).2
    obtain ⟨a₀, -, ha₀, -⟩ := hpre r (hD.nLe_refl hr)
    refine ⟨(h1 a₀ γ ha₀ ((ht a₀ ha₀).2.2.2 γ hγ hγβ).1 hγβ).1, hI.dense_S _ _ _
      (mem_nsP.2 (hq.rst hsub hγO)) fun q' hq' => ?_⟩
    have h2 : NLe D β (rst q' β) r := by
      have := NLe.rst hq' hβγ hβ
      rwa [rst_rst hβγ, hqr] at this
    obtain ⟨a, s, ha, h3, h4⟩ := hpre _ h2
    have h5 := hD.splice_nLe hγO hβ hβγ (NLe.left hq') h3
    have h6 := hD.nLe_trans hγO h5 hq'
    have h7 : NLe D β (rst (splice β s q') β) a := by
      rw [rst_splice_self h3.left (NLe.left hq').1]; exact h4
    obtain ⟨h8, h9⟩ := (ht a ha).2.2.2 γ hγ hγβ
    exact ⟨_, h5, hI.trans_S _ _ _ _ ((h1 a γ ha h8 hγβ).2 _ h6 h7).1
      (hI.mono_S _ _ _ _ h9 (key a ha γ hγO hsub hβγ _ h6 h7))⟩

end NSData

end ZFC

end SetModel
