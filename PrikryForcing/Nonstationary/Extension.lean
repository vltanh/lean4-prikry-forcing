module

public import PrikryForcing.Nonstationary.Construction
public import PrikryForcing.Nonstationary.Cover

/-!
# Generic extensions by iterations with nonstationary support

Let `P_α` be an iteration with nonstationary support of forcings with the Prikry property and with
closed dense sets for the direct extension orders, and `G` a generic filter.

* `NSClosed.exists_cover_ext`: the values of a function of `V[G]` from an ordinal `μ < α` to a set
  of `V` are in a set of `V` with fewer than `κ` elements, if `α` is a limit ordinal and the
  iterations `P_β`, `β < α`, have fewer than `κ` elements.
* `NSClosed.exists_code_ext`: the trace of a set of `V[G]` on an ordinal `β < α` is in
  `V[G_{β + 1}]`.

If `α` is inaccessible:

* `NSClosed.exists_cover_seq_ext`: for a function `f` on `α` there are a club `C` and sets `X β`
  with fewer than `α` elements in `V` such that `f i ∈ X β` for `i < β`, `β ∈ C`.
* `NSClosed.exists_cover_succ_ext`: the values of a function of `V[G]` from `α` to a set of `V` are
  in a set of `V` with at most `α` elements.
* `NSClosed.exists_club_closed`, `NSClosed.exists_club_subset`: for a function of `V[G]` from `α` to
  `α`, the ordinals closed under the function contain a club of `V`; every club of `α` in `V[G]`
  contains a club of `V`.
* `NSClosed.statO_ext`: stationary subsets of `α` in `V` are stationary in `V[G]`.
* `NSClosed.isInacc_ext`: `α` is inaccessible in `V[G]`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {D E X Y α β κ μ p q : V} [IsZFC V]

namespace NSClosed

section Initial

variable (hD : NSData D) (hE : NSClosed D E) {hO : IsOrd α}
  (hQ : ∀ β, β ∈ α → β ∈ dom D →
    IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
  (G : Generic (nsForcing D α hD hO))

include hE hQ

/-- The values of a function of the generic extension from an ordinal `μ < α` to a set of the
ground model are in a set of the ground model with fewer than `κ` elements, if `α` is a limit
ordinal and the iterations `P_β`, `β < α`, have fewer than `κ` elements. -/
theorem exists_cover_ext (hκ : SmallCard κ) (hl : IsLim α) (hs : ∀ β, β ∈ α → SizeLt (nsP D β) κ)
    (hμκ : SizeLt μ κ) (hμ : μ ∈ α) {f : G.Ext}
    (hf : IsFunc f (G.val (chk μ)) (G.val (chk Y))) :
    ∃ X, SizeLt X κ ∧ X ⊆ Y ∧ ∀ i, i ∈ μ → app f (G.val (chk i)) ∈ G.val (chk X) := by
  obtain ⟨F, hF, hF'⟩ := G.exists_eval hf
  obtain ⟨q, hq, X, hX, h1⟩ := G.meets' (D := fun q => ∃ X, SizeLt X κ ∧ ∀ i, i ∈ μ →
    EvalIn (nsP D α) (nsR D α) (app F i) X q) (by prove_def) fun p hp => by
      obtain ⟨q, hq, -, h⟩ := exists_cover hD hE hκ hl hs hQ hμκ hμ (hO.mem hμ) (Subset.refl μ) hF
        (mem_nsP.1 hp)
      exact ⟨q, hD.sLe_nLe hq, h⟩
  refine ⟨X ∩ Y, SmallCard.subset (fun z hz => (mem_inter.1 hz).1) hX,
    fun z hz => (mem_inter.1 hz).2, fun i hi => ?_⟩
  obtain ⟨s, ξ, hs, hξ, h2⟩ := G.exists_of_evalIn (h1 i hi) hq
  obtain ⟨h3, h4⟩ := hF' i s ξ hi hs h2
  rw [h4, G.val_chk_mem]
  exact mem_inter.2 ⟨hξ, h3⟩

/-- Let `β < α`. For every set `A` of the generic extension, the elements of `β` in `A` are given by
a set `T ⊆ β × P_{β + 1}` of the ground model: `i ∈ A` if and only if `(i, u) ∈ T` for a condition
`u` in the generic filter. -/
theorem exists_code_ext (hβ : β ∈ α) (A : G.Ext) :
    ∃ T, T ⊆ prod β (nsP D (succ β)) ∧ ∀ i, i ∈ β →
      (G.val (chk i) ∈ A ↔ ∃ u, opair i u ∈ T ∧ u ∈ G) := by
  have hP := hD.isPoset hO
  have hβO := hO.mem hβ
  have hS := hβO.succ
  have hSs : succ β ⊆ α := hO.succ_subset hβ
  obtain ⟨T₀, hTd, hTP, hTm, hT⟩ := G.exists_forces_mem A
  have hT' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => T₀ (f c) (g c) :=
    fun hf hg => DP.comp₂ hTd hf hg
  -- the conditions that force `i` to be in the subset
  let K : V := lam β fun i => sep (nsP D α) fun q => T₀ q i
  have hK : ∀ i q, i ∈ β → (q ∈ app K i ↔ q ∈ nsP D α ∧ T₀ q i) := fun i q hi => by
    rw [app_lam hi, mem_sep]
  obtain ⟨q, hq, h1⟩ := G.meets' (D := fun q => q ∈ nsP D α ∧ ∀ i, i ∈ β →
      ∀ u, NLe D (succ β) u (rst q (succ β)) → ∃ u', NLe D (succ β) u' u ∧
        ((∀ r, NLe D α r (splice (succ β) u' q) → r ∉ app K i) ∨
          DenseBelow (nsP D α) (nsR D α) (app K i) (splice (succ β) u' q))) (by prove_def)
    fun p hp => by
      obtain ⟨q, hq, -, h⟩ := exists_decides_seq hD hE hO hQ hβ hβO (Subset.refl β) (K := K)
        (fun i hi q r h h' => (hK i r hi).2 ⟨h'.1, hTm q r i ((hK i q hi).1 h).2 h'⟩)
        (mem_nsP.1 hp)
      exact ⟨q, hD.sLe_nLe hq, hq.1, h⟩
  have hqc : IsCond D α q := mem_nsP.1 h1.1
  let T : V := sep (prod β (nsP D (succ β))) fun z => NLe D (succ β) (psnd z) (rst q (succ β)) ∧
    DenseBelow (nsP D α) (nsR D α) (app K (pfst z)) (splice (succ β) (psnd z) q)
  have hTT : ∀ i u, opair i u ∈ T ↔ i ∈ β ∧ NLe D (succ β) u (rst q (succ β)) ∧
      DenseBelow (nsP D α) (nsR D α) (app K i) (splice (succ β) u q) := fun i u => by
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1.1⟩, h.2⟩⟩
  -- a condition of `P_α` extends `u ∈ P_{β+1}` if its restriction does
  have hext : ∀ g u, IsCond D α g → IsCond D (succ β) u →
      (NLe D (succ β) (rst g (succ β)) u ↔ NLe D α g u) := fun g u hg hu => by
    have hu' := hu.of_subset hSs hS
    refine ⟨fun h => hD.nLe_of hS hg hu' (hu.rst_self.symm ▸ h) fun γ hγ h2 =>
      (h2 (hu.dom_subset γ hγ)).elim, fun h => ?_⟩
    have := h.rst hSs hS
    rwa [hu.rst_self] at this
  refine ⟨T, fun z hz => ((mem_sep).1 hz).1, fun i hi => ⟨fun h => ?_, fun ⟨u, hu, huG⟩ => ?_⟩⟩
  · obtain ⟨r, hr, h2⟩ := (hT i).1 h
    obtain ⟨g, hg, -, u, hu, hgu, h3⟩ := G.meets_below (D := fun g => ∃ u,
        NLe D (succ β) u (rst q (succ β)) ∧ NLe D α g (splice (succ β) u q) ∧
        ((∀ r, NLe D α r (splice (succ β) u q) → r ∉ app K i) ∨
          DenseBelow (nsP D α) (nsR D α) (app K i) (splice (succ β) u q))) (by prove_def) hq
      fun g hg => by
        have hg' : NLe D α g q := hg
        obtain ⟨u, hu, h3⟩ := h1.2 i hi _ (hg'.rst hSs hS)
        have hu' := hD.nLe_trans hS hu (hg'.rst hSs hS)
        exact ⟨splice (succ β) u g, hD.splice_nLe hO hS hSs hg'.left hu, u, hu',
          hD.splice_mono hO hS hSs hg' hu, h3⟩
    have hd := h3.resolve_left fun h3 => by
      obtain ⟨s, -, hs1, hs2⟩ := G.dir hg hr
      exact h3 s (hP.trans hs1 hgu) ((hK i s hi).2 ⟨hs1.1, hTm r s i h2 hs2⟩)
    refine ⟨u, (hTT i u).2 ⟨hi, hu, hd⟩, G.up hg ((hext g u hgu.left hu.left).1 ?_)⟩
    have := hgu.rst hSs hS
    rwa [NSData.rst_splice_self hu.left hqc.1] at this
  · obtain ⟨-, hu', hd⟩ := (hTT i u).1 hu
    obtain ⟨g, hg, h2, h3⟩ := G.dir hq huG
    have h2' : NLe D α g q := h2
    have h3' : NLe D α g u := h3
    have h4 := hD.nLe_splice hO hS hSs h2' hu' ((hext g u h2'.left hu'.left).2 h3')
    obtain ⟨s, hs, -, h5⟩ := G.meets_below (D := fun s => s ∈ app K i) (by prove_def) hg
      fun r hr => hd r (hP.trans hr h4)
    exact (hT i).2 ⟨s, hs, ((hK i s hi).1 h5).2⟩

end Initial

variable (hD : NSData D) (hE : NSClosed D E) (hα : IsInacc α)
  (hQ : ∀ β, β ∈ α → β ∈ dom D →
    IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
  (G : Generic (nsForcing D α hD hα.1.1.1))

include hE hQ

/-- For a function `f` of the generic extension from `α` to a set of the ground model there are, in
the ground model, a club `C` and sets `X β`, `β ∈ C`, with fewer than `α` elements such that
`f i ∈ X β` for `i < β`. -/
theorem exists_cover_seq_ext {f : G.Ext} (hf : IsFunc f (G.val (chk α)) (G.val (chk Y))) :
    ∃ C X, IsClub α C ∧ ∀ β, β ∈ C → SizeLt (app X β) α ∧ app X β ⊆ Y ∧
      ∀ i, i ∈ β → app f (G.val (chk i)) ∈ G.val (chk (app X β)) := by
  have hO : IsOrd α := hα.1.1.1
  obtain ⟨F, hF, hF'⟩ := G.exists_eval hf
  obtain ⟨q, hq, C, hC, h1⟩ := G.meets' (D := fun q => ∃ C, IsClub α C ∧ ∀ β, β ∈ C →
    ∃ X, SizeLt X α ∧ ∀ i, i ∈ β → EvalIn (nsP D α) (nsR D α) (app F i) X q) (by prove_def)
    fun p hp => by
      obtain ⟨q, C, hq, -, h⟩ := exists_cover_seq hD hE hα hQ hF (mem_nsP.1 hp)
        (hO.trans empty_mem_omega hα.2.1)
      exact ⟨q, hD.sLe_nLe hq, C, h⟩
  obtain ⟨X, -, hX⟩ := exists_fn (R := fun β X => SizeLt X α ∧ ∀ i, i ∈ β →
    EvalIn (nsP D α) (nsR D α) (app F i) X q) C h1
  refine ⟨C, lam C fun β => app X β ∩ Y, hC, fun β hβ => ?_⟩
  rw [app_lam hβ]
  refine ⟨SmallCard.subset (fun z hz => (mem_inter.1 hz).1) (hX β hβ).1,
    fun z hz => (mem_inter.1 hz).2, fun i hi => ?_⟩
  obtain ⟨s, ξ, hs, hξ, h2⟩ := G.exists_of_evalIn ((hX β hβ).2 i hi) hq
  obtain ⟨h3, h4⟩ := hF' i s ξ (hO.trans hi (hC.1 β hβ)) hs h2
  rw [h4, G.val_chk_mem]
  exact mem_inter.2 ⟨hξ, h3⟩

/-- The values of a function of the generic extension from `α` to a set of the ground model are in a
set of the ground model with at most `α` elements. -/
theorem exists_cover_succ_ext {f : G.Ext} (hf : IsFunc f (G.val (chk α)) (G.val (chk Y))) :
    ∃ X, X ≼ᶜ α ∧ X ⊆ Y ∧ ∀ i, i ∈ α → app f (G.val (chk i)) ∈ G.val (chk X) := by
  have hO : IsOrd α := hα.1.1.1
  obtain ⟨C, X, hC, h⟩ := exists_cover_seq_ext hD hE hα hQ G hf
  refine ⟨bigU C (app X), ?_, fun z hz => ?_, fun i hi => ?_⟩
  · refine (bigU_leC (l := α) (by prove_def) fun β hβ => ?_).trans
      ((prod_leC (leC_of_subset hC.1) (.refl α)).trans (square_leC_ord hO (hO.1 _ hα.2.1)))
    obtain ⟨γ, hγ, h1⟩ := (h β hβ).1
    exact h1.trans (leC_of_subset (hO.1 γ hγ))
  · obtain ⟨β, hβ, h1⟩ := (mem_bigU).1 hz
    exact (h β hβ).2.1 z h1
  · obtain ⟨β, hβ, h1⟩ := hC.2.1 i hi
    have h2 := (h β hβ).2.2 i h1
    obtain ⟨y, hy, h3⟩ := G.mem_val_chk.1 h2
    rw [h3, G.val_chk_mem]
    exact (mem_bigU).2 ⟨β, hβ, hy⟩

/-- For a function `f` of the generic extension from `α` to `α` there is a club of the ground model
whose elements are closed under `f`. -/
theorem exists_club_closed {f : G.Ext} (hf : IsFunc f (G.val (chk α)) (G.val (chk α))) :
    ∃ C, IsClub α C ∧ ∀ β, β ∈ C → (∃ i, i ∈ β) ∧
      ∀ i, i ∈ β → app f (G.val (chk i)) ∈ G.val (chk β) := by
  have hO : IsOrd α := hα.1.1.1
  have hs := hα.smallCard
  obtain ⟨C, X, hC, h⟩ := exists_cover_seq_ext hD hE hα hQ G hf
  -- the values at the ordinals up to `i` are less than `H i`
  obtain ⟨H, -, hH⟩ := exists_fn (R := fun i γ => γ ∈ α ∧ ∃ β, β ∈ C ∧ i ∈ β ∧
      ∀ ξ, ξ ∈ app X β → ξ ∈ γ) α fun i hi => by
    obtain ⟨β, hβ, h1⟩ := hC.2.1 i hi
    obtain ⟨γ, hγ, h2⟩ := hs.bounded (F := fun ξ => ξ) (h β hβ).1 (by prove_def) (h β hβ).2.1
    exact ⟨γ, hγ, β, hβ, h1, h2⟩
  refine ⟨_, isClub_closed hs (F := app H) (by prove_def) fun i hi => (hH i hi).1,
    fun β hβ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (mem_sep).1 hβ
  refine ⟨h2, fun i hi => ?_⟩
  obtain ⟨h4, δ, hδ, h5, h6⟩ := hH i (hO.trans hi h1)
  obtain ⟨y, hy, h7⟩ := G.mem_val_chk.1 ((h δ hδ).2.2 i h5)
  rw [h7]
  exact G.chkEmb.mem_iff.2 ((hO.mem h1).trans (h6 y hy) (h3 i hi))

/-- Every club of `α` in the generic extension contains a club of the ground model. -/
theorem exists_club_subset {C : G.Ext} (hC : IsClub (G.val (chk α)) C) :
    ∃ C₀, IsClub α C₀ ∧ G.val (chk C₀) ⊆ C := by
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun i β => β ∈ C ∧ i ∈ β) (G.val (chk α)) hC.2.1
  obtain ⟨C₀, hC₀, h2⟩ := exists_club_closed hD hE hα hQ G
    (hg.isFunc fun i hi => hC.1 _ (h1 i hi).1)
  refine ⟨C₀, hC₀, fun β' hβ' => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := G.mem_val_chk.1 hβ'
  obtain ⟨⟨i, hi⟩, h3⟩ := h2 β hβ
  refine hC.2.2 _ (G.chkEmb.mem_iff.2 (hC₀.1 β hβ)) ⟨_, G.chkEmb.mem_iff.2 hi⟩ fun j' hj' => ?_
  obtain ⟨j, hj, rfl⟩ := G.mem_val_chk.1 hj'
  have h4 := h1 _ (G.chkEmb.mem_iff.2 (hα.1.1.1.trans hj (hC₀.1 β hβ)))
  exact ⟨_, h4.1, h3 j hj, h4.2⟩

/-- A stationary subset of `α` in the ground model is stationary in the generic extension. -/
theorem statO_ext {T : V} (hT : StatO α T) : StatO (G.val (chk α)) (G.val (chk T)) := fun f hf => by
  obtain ⟨C, hC, h1⟩ := exists_club_closed hD hE hα hQ G hf
  obtain ⟨g, hg, h2⟩ := exists_fn (R := fun i β => β ∈ C ∧ i ∈ β) α hC.2.1
  obtain ⟨β, hβT, hβα, h0, h3⟩ := hT g (hg.isFunc fun i hi => hC.1 _ (h2 i hi).1)
  have hβC : β ∈ C := hC.2.2 β hβα h0 fun i hi =>
    ⟨_, (h2 i (hα.1.1.1.trans hi hβα)).1, h3 i hi, (h2 i (hα.1.1.1.trans hi hβα)).2⟩
  refine ⟨_, G.chkEmb.mem_iff.2 hβT, G.chkEmb.mem_iff.2 hβα,
    h0.imp' G.chkEmb fun i hi => G.chkEmb.mem_iff.2 hi, fun i' hi' => ?_⟩
  obtain ⟨i, hi, rfl⟩ := G.mem_val_chk.1 hi'
  exact (h1 β hβC).2 i hi

/-- The cardinal `α` is inaccessible in the generic extension. -/
theorem isInacc_ext : IsInacc (G.val (chk α)) := by
  have hO : IsOrd α := hα.1.1.1
  have hs := hα.smallCard
  refine ⟨⟨G.chkEmb.isLim_iff.2 hα.1.1, fun β' hβ' f hf => ?_⟩, ?_, fun β' hβ' => ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := G.mem_val_chk.1 hβ'
    obtain ⟨X, hX, h1, h2⟩ := exists_cover_ext hD hE hQ G hs hα.1.1
      (fun β hβ => hD.sizeLt_nsP hα hβ) ⟨β, hβ, .refl β⟩ hβ hf
    obtain ⟨γ, hγ, h3⟩ := hs.bounded (F := fun ξ => ξ) hX (by prove_def) h1
    refine ⟨_, G.chkEmb.mem_iff.2 hγ, fun i' hi' => ?_⟩
    obtain ⟨i, hi, rfl⟩ := G.mem_val_chk.1 hi'
    obtain ⟨y, hy, h4⟩ := G.mem_val_chk.1 (h2 i hi)
    rw [h4]; exact G.chkEmb.mem_iff.2 (h3 y hy)
  · rw [← G.chkEmb.map_omega]; exact G.chkEmb.mem_iff.2 hα.2.1
  · obtain ⟨β, hβ, rfl⟩ := G.mem_val_chk.1 hβ'
    have hβS : succ β ∈ α := hα.1.1.2.2 β hβ
    obtain ⟨γ, hγ, j, hj⟩ := hα.power (hs.prod ⟨β, hβ, .refl β⟩
      (hα.sizeLt_of_mem (hD.nsP_mem_Vs hα hβS)))
    -- a subset of `β` is determined by its code
    have h1 : ∀ A, A ∈ power (G.val (chk β)) → ∃ T,
        T ∈ G.val (chk (power (prod β (nsP D (succ β)))))
        ∧ ∀ i, i ∈ G.val (chk β) → (i ∈ A ↔ ∃ u, opair i u ∈ T ∧ u ∈ G.gen) := fun A hA => by
      obtain ⟨T, hT, h2⟩ := exists_code_ext hD hE hQ G hβ A
      refine ⟨G.val (chk T), G.chkEmb.mem_iff.2 (mem_power.2 hT), fun i' hi' => ?_⟩
      obtain ⟨i, hi, rfl⟩ := G.mem_val_chk.1 hi'
      refine (h2 i hi).trans ⟨fun ⟨u, h3, h4⟩ => ⟨G.val (chk u), ?_, G.chk_mem_gen.2 h4⟩,
        fun ⟨u', h3, h4⟩ => ?_⟩
      · have := G.chkEmb.mem_iff.2 h3
        rwa [G.chkEmb.map_opair] at this
      · obtain ⟨z, hz, h5⟩ := G.mem_val_chk.1 h3
        obtain ⟨a, b, rfl, ha, rfl⟩ := G.chkEmb.opair_eq h5.symm
        have ha' : i = a := G.chkEmb.inj ha
        exact ⟨b, ha'.symm ▸ hz, G.chk_mem_gen.1 h4⟩
    obtain ⟨g, hg, h2⟩ := exists_fn
        (R := fun A T => T ∈ G.val (chk (power (prod β (nsP D (succ β)))))
        ∧ ∀ i, i ∈ G.val (chk β) → (i ∈ A ↔ ∃ u, opair i u ∈ T ∧ u ∈ G.gen)) _ h1
    refine ⟨_, G.chkEmb.mem_iff.2 hγ, LeC.trans (leC_of (F := app g) (fun A hA => (h2 A hA).1)
      fun A B hA hB hAB => ?_) ⟨_, G.chkEmb.isInj_iff.2 hj⟩⟩
    refine ext fun i => ⟨fun hi => ?_, fun hi => ?_⟩
    · have hi' := mem_power.1 hA i hi
      exact ((h2 B hB).2 i hi').2 (hAB ▸ ((h2 A hA).2 i hi').1 hi)
    · have hi' := mem_power.1 hB i hi
      exact ((h2 A hA).2 i hi').2 (hAB ▸ ((h2 B hB).2 i hi').1 hi)

end NSClosed

end SetModel
