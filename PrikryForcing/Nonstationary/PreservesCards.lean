module

public import PrikryForcing.Basic.Cardinals
public import PrikryForcing.Nonstationary.Extension
public import PrikryForcing.Nonstationary.TwoStep

/-!
# Iterations with nonstationary support preserve cardinals

Let `P_α` be an iteration with nonstationary support of forcings with the Prikry property and with
closed dense sets for the direct extension orders.

* `NSClosed.exists_restrict_eq`: a subset of a set `X` of `V` with at most `β` elements that is in the
  extension by `P_α` is in the extension by `P_{β + 1}`, for `β < α`.
* `NSClosed.exists_bound_ext`: a function of the extension from an ordinal less than `α` to the
  cardinal successor of `α` is bounded, if `α` is a limit of active stages.
* `NSClosed.preservesCards`: if the iterands are forced to preserve cardinals, and `2^μ = μ⁺` for the
  limits `μ ≤ α` of active stages, then `P_α` preserves cardinals.

The theorem is Corollary 2.6 of Ben-Neria and Unger, who argue by induction on the cardinals. The
proof here is by induction on `α`. At a limit `α` of active stages, small subsets are added by proper
initial segments, the successor of `α` is preserved by the covering lemmas (which use fusion if `α` is
regular), and larger cardinals by the size of `P_α`.

## References

* O. Ben-Neria and S. Unger, *Homogeneous changes in cofinalities with applications to HOD*.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} {D E X α β γ δ μ ν p : V}

section ZF

variable [IsZF V]

/-- If there are no active stages in `α` above `β`, then `P_α = P_β`. -/
theorem nsP_eq_of (hβ : IsOrd β) (hs : β ⊆ α) (h : ∀ γ, γ ∈ dom D → γ ∈ α → γ ∈ β) :
    nsP D α = nsP D β := ext fun p => by
  rw [mem_nsP, mem_nsP]
  refine ⟨fun hp => ?_, fun hp => hp.of_subset hs hβ⟩
  have h1 := hp.rst hs hβ
  rwa [hp.1.rst_eq fun γ hγ => h γ (hp.2.1 γ hγ).2 (hp.2.1 γ hγ).1] at h1

/-- If there are no active stages in `α` above `β`, then the orders of `P_α` and `P_β` are equal. -/
theorem nsR_eq_of (hβ : IsOrd β) (hs : β ⊆ α) (h : ∀ γ, γ ∈ dom D → γ ∈ α → γ ∈ β) :
    nsR D α = nsR D β := by
  unfold nsR; rw [nsP_eq_of hβ hs h]

/-- If there are no active stages in `α` above `β`, then `P_α` and `P_β` are the same forcing notion. -/
theorem nsForcing_eq_of (hD : NSData D) (hα : IsOrd α) (hβ : IsOrd β) (hs : β ⊆ α)
    (h : ∀ γ, γ ∈ dom D → γ ∈ α → γ ∈ β) : nsForcing D α hD hα = nsForcing D β hD hβ := by
  have key : ∀ (P R P' R' : V) (h : IsPoset P R) (h' : IsPoset P' R'), P = P' → R = R' →
      (⟨P, R, h⟩ : ForcingNotion V) = ⟨P', R', h'⟩ := by
    rintro P R _ _ h h' rfl rfl; rfl
  exact key _ _ _ _ _ _ (nsP_eq_of hβ hs h) (nsR_eq_of hβ hs h)

/-- The ordinal `α` is a limit of active stages. -/
def IsLimStage (D α : V) : Prop :=
  IsLim α ∧ ∀ γ, γ ∈ α → ∃ β, β ∈ α ∧ β ∈ dom D ∧ γ ∈ β

end ZF

section ZFC

variable [IsZFC V]

namespace IsLimStage

variable (h : IsLimStage D α) (hD : NSData D)

include h hD

theorem omega_mem : omega ∈ α := by
  obtain ⟨γ, hγ⟩ := h.1.2.1
  obtain ⟨β, hβ, hβD, -⟩ := h.2 γ hγ
  exact h.1.1.trans (hD.inacc β hβD).2.1 hβ

/-- If `α` is a limit of active stages, then `P_α` has at most `2^α` elements. -/
theorem nsP_leC : nsP D α ≼ᶜ power α := by
  have hω := h.1.1.1 _ (h.omega_mem hD)
  have h1 : ∀ δ, δ ∈ α → nam D δ ≼ᶜ α := fun δ hδ => by
    by_cases h2 : δ ∈ dom D
    · obtain ⟨β, hβ, hβD, h3⟩ := h.2 δ hδ
      obtain ⟨γ, hγ, h4⟩ := (hD.inacc β hβD).sizeLt_of_mem (hD.small δ h2 β (hD.inacc β hβD) h3)
      exact h4.trans (leC_of_subset (h.1.1.1 γ (h.1.1.trans hγ hβ)))
    · rw [nam_eq_empty h2]; exact leC_of_subset fun z hz => (notMem_empty z hz).elim
  have h2 : bigU α (fun δ => nam D δ) ≼ᶜ α :=
    (bigU_leC (by prove_def) h1).trans (square_leC_ord h.1.1 hω)
  exact (leC_of_subset fun p hp => ((mem_sep).1 hp).1).trans
    (power_leC ((prod_leC (.refl α) h2).trans (square_leC_ord h.1.1 hω)))

/-- If `α` is a limit of active stages, then the iterations `P_β`, `β < α`, have fewer than `α`
elements. -/
theorem sizeLt_nsP (hβ : β ∈ α) : SizeLt (nsP D β) α := by
  obtain ⟨γ, hγ, hγD, h1⟩ := h.2 β hβ
  obtain ⟨ξ, hξ, h2⟩ := hD.sizeLt_nsP (hD.inacc γ hγD) h1
  exact ⟨ξ, h.1.1.trans hξ hγ, h2⟩

/-- A regular limit of active stages is inaccessible. -/
theorem isInacc (hr : IsReg α) : IsInacc α := by
  refine ⟨hr, h.omega_mem hD, fun γ hγ => ?_⟩
  obtain ⟨β, hβ, hβD, h1⟩ := h.2 γ hγ
  obtain ⟨ξ, hξ, h2⟩ := (hD.inacc β hβD).2.2 γ h1
  exact ⟨ξ, h.1.1.trans hξ hβ, h2⟩

end IsLimStage

namespace NSClosed

variable (hD : NSData D) (hE : NSClosed D E) {hO : IsOrd α}
  (hQ : ∀ β, β ∈ α → β ∈ dom D →
    IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
  (G : Generic (nsForcing D α hD hO))

include hE hQ

/-- Let `β < α` and let `X` be a set of the ground model with at most `β` elements. The subsets of `X`
in the extension by `P_α` are in the extension by `P_{β + 1}`. -/
theorem exists_restrict_eq (hβ : β ∈ α) {hS : IsOrd (succ β)} {hSs : succ β ⊆ α}
    (e : EndEmb (NSData.restrict G hS hSs).Ext G.Ext)
    (he : ∀ x, e ((NSData.restrict G hS hSs).chkEmb x) = G.chkEmb x) (hX : X ≼ᶜ β) {u : G.Ext}
    (hu : u ⊆ G.chkEmb X) : ∃ w, u = e w := by
  obtain ⟨j, hj, hinj⟩ := hX
  let K := NSData.restrict G hS hSs
  -- the image of `u` in `β`
  obtain ⟨T, hT, h1⟩ := exists_code_ext hD hE hQ G hβ
    (sep (G.chkEmb β) fun i => ∃ x, x ∈ u ∧ app (G.chkEmb j) x = i)
  have h2 : ∀ x, x ∈ X → (G.chkEmb x ∈ u ↔ ∃ v, opair (app j x) v ∈ T ∧ v ∈ K) := fun x hx => by
    refine Iff.trans ?_ ((h1 _ (hj.app_mem hx)).trans (exists_congr fun v => and_congr_right
      fun h3 => ⟨fun h4 => ⟨mem_nsP.1 (opair_mem_prod.1 (hT _ h3)).2, h4⟩, fun h4 => h4.2⟩))
    refine Iff.trans ⟨fun h3 => ⟨G.chkEmb.mem_iff.2 (hj.app_mem hx), _, h3,
      (G.chkEmb.map_app j x).symm⟩, fun ⟨_, y', hy', h3⟩ => ?_⟩ (mem_sep).symm
    obtain ⟨y, hy, rfl⟩ := G.chkEmb.mem_map.1 (hu y' hy')
    rw [← G.chkEmb.map_app] at h3
    exact hinj _ _ hy hx (G.chkEmb.inj h3) ▸ hy'
  refine ⟨sep (K.chkEmb X) fun x => ∃ v, opair (app (K.chkEmb j) x) v ∈ K.chkEmb T ∧ v ∈ K.gen,
    ext fun x' => ?_⟩
  have h3 : ∀ x, x ∈ X → ((∃ v, opair (app (K.chkEmb j) (K.chkEmb x)) v ∈ K.chkEmb T ∧ v ∈ K.gen) ↔
      G.chkEmb x ∈ u) := fun x hx => by
    rw [h2 x hx, ← K.chkEmb.map_app]
    constructor
    · rintro ⟨v', h4, h5⟩
      obtain ⟨a, v, h6, h7, rfl⟩ := K.chkEmb.opair_mem.1 h4
      exact ⟨v, K.chkEmb.inj h7 ▸ h6, K.chk_mem_gen.1 h5⟩
    · rintro ⟨v, h4, h5⟩
      exact ⟨K.chkEmb v, K.chkEmb.opair_mem.2 ⟨_, _, h4, rfl, rfl⟩, K.chk_mem_gen.2 h5⟩
  rw [e.mem_map]
  constructor
  · intro hx'
    obtain ⟨x, hx, rfl⟩ := G.chkEmb.mem_map.1 (hu x' hx')
    exact ⟨K.chkEmb x, (mem_sep).2 ⟨K.chkEmb.mem_iff.2 hx, (h3 x hx).2 hx'⟩, (he x).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h4, h5⟩ := (mem_sep).1 hw
    obtain ⟨x, hx, rfl⟩ := K.chkEmb.mem_map.1 h4
    exact (he x).symm ▸ (h3 x hx).1 h5

/-- Let `ν ≤ β < α`, where the active stage `β` is inaccessible. If `ν` is a cardinal in the extension
by `P_{β + 1}`, then it is a cardinal in the extension by `P_α`. -/
theorem isCard_of_restrict (hβ : β ∈ α) (hβI : IsInacc β) (hν : ν ⊆ β) {hS : IsOrd (succ β)}
    {hSs : succ β ⊆ α} (h : IsCard ((NSData.restrict G hS hSs).chkEmb ν)) :
    IsCard (G.chkEmb ν) := by
  obtain ⟨e, he, -⟩ := NSData.exists_restrict_emb G hS hSs
  have hνO : IsOrd ν := (NSData.restrict G hS hSs).chkEmb.isOrd_iff.1 h.1
  refine ⟨G.chkEmb.isOrd_iff.2 hνO, fun γ' hγ' ⟨f, hf⟩ => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := G.chkEmb.mem_map.1 hγ'
  have hβω : omega ⊆ β := hβI.1.1.1.1 _ hβI.2.1
  have h1 : prod ν γ ≼ᶜ β := (prod_leC (leC_of_subset hν)
    (leC_of_subset (hβI.1.1.1.1 γ (hν γ hγ)))).trans (square_leC_ord hβI.1.1.1 hβω)
  obtain ⟨w, rfl⟩ := exists_restrict_eq hD hE hQ G hβ e he h1 (u := f)
    (by rw [G.chkEmb.map_prod]; exact hf.1.1)
  rw [← he, ← he, e.isInj_iff] at hf
  exact h.2 _ ((NSData.restrict G hS hSs).chkEmb.mem_iff.2 hγ) ⟨w, hf⟩

section Bounded

variable (hl : IsLimStage D α) (hμ : SmallCard μ) (hαμ : α ∈ μ)

include hl hμ hαμ

/-- Let `α` be a limit of active stages and `μ > α` a regular cardinal. The functions of the generic
extension from an ordinal less than `α` to `μ` are bounded. -/
theorem exists_bound_ext (hγ : γ ∈ α) {f : G.Ext} (hf : IsFunc f (G.chkEmb γ) (G.chkEmb μ)) :
    ∃ δ, δ ∈ μ ∧ ∀ i, i ∈ γ → app f (G.chkEmb i) ∈ G.chkEmb δ := by
  have hs : ∀ β, β ∈ α → SizeLt (nsP D β) μ := fun β hβ => by
    obtain ⟨ξ, hξ, h1⟩ := hl.sizeLt_nsP hD hβ
    exact ⟨ξ, hμ.isOrd.trans hξ hαμ, h1⟩
  obtain ⟨X, hX, h1, h2⟩ := exists_cover_ext hD hE hQ G hμ hl.1 hs
    ⟨γ, hμ.isOrd.trans hγ hαμ, .refl γ⟩ hγ hf
  obtain ⟨δ, hδ, h3⟩ := hμ.bounded (F := fun ξ => ξ) hX (by prove_def) h1
  refine ⟨δ, hδ, fun i hi => ?_⟩
  obtain ⟨y, hy, h4⟩ := G.chkEmb.mem_map.1 (h2 i hi)
  exact h4 ▸ G.chkEmb.mem_iff.2 (h3 y hy)

/-- Let `α` be a limit of active stages and `μ > α` a regular cardinal. The functions of the generic
extension from `α` to `μ` are bounded. -/
theorem exists_bound_ext_self {f : G.Ext} (hf : IsFunc f (G.chkEmb α) (G.chkEmb μ)) :
    ∃ δ, δ ∈ μ ∧ ∀ i, i ∈ α → app f (G.chkEmb i) ∈ G.chkEmb δ := by
  by_cases hr : IsReg α
  · obtain ⟨X, hX, h1, h2⟩ := exists_cover_succ_ext hD hE (hl.isInacc hD hr) hQ G hf
    obtain ⟨δ, hδ, h3⟩ := hμ.bounded (F := fun ξ => ξ) ⟨α, hαμ, hX⟩ (by prove_def) h1
    refine ⟨δ, hδ, fun i hi => ?_⟩
    obtain ⟨y, hy, h4⟩ := G.chkEmb.mem_map.1 (h2 i hi)
    exact h4 ▸ G.chkEmb.mem_iff.2 (h3 y hy)
  · -- a function `c` from `ρ < α` that is unbounded in `α`
    obtain ⟨ρ, hρ, c, hc, h1⟩ : ∃ ρ, ρ ∈ α ∧ ∃ c, IsFunc c ρ α ∧
        ∀ β, β ∈ α → ∃ ξ, ξ ∈ ρ ∧ app c ξ ∉ β := by
      by_contra hcon
      push Not at hcon
      exact hr ⟨hl.1, hcon⟩
    -- bounds for the restrictions of `f` to the ordinals `c ξ`
    obtain ⟨d, hd, h2⟩ := exists_fn (R := fun ξ δ => δ ∈ G.chkEmb μ ∧
        ∀ i, i ∈ app (G.chkEmb c) ξ → app f i ∈ δ) (G.chkEmb ρ) fun ξ' hξ' => by
      obtain ⟨ξ, hξ, rfl⟩ := G.chkEmb.mem_map.1 hξ'
      have h3 := hc.app_mem hξ
      have h4 : ∀ i, i ∈ G.chkEmb (app c ξ) → i ∈ G.chkEmb α :=
        G.chkEmb.subset_iff.2 (hO.1 _ h3)
      obtain ⟨δ, hδ, h5⟩ := exists_bound_ext hD hE hQ G hl hμ hαμ h3
        (f := lam (G.chkEmb (app c ξ)) (app f)) ((isFn_lam _).isFunc fun i hi => by
          rw [app_lam hi]; exact hf.app_mem (h4 i hi))
      refine ⟨_, G.chkEmb.mem_iff.2 hδ, fun i' hi' => ?_⟩
      rw [← G.chkEmb.map_app] at hi'
      obtain ⟨i, hi, rfl⟩ := G.chkEmb.mem_map.1 hi'
      have := h5 i hi
      rwa [app_lam hi'] at this
    obtain ⟨δ, hδ, h3⟩ := exists_bound_ext hD hE hQ G hl hμ hαμ hρ
      (hd.isFunc fun ξ hξ => (h2 ξ hξ).1)
    refine ⟨δ, hδ, fun i hi => ?_⟩
    obtain ⟨ξ, hξ, h4⟩ := h1 _ (hl.1.2.2 i hi)
    have h5 : i ∈ app c ξ := ((hO.mem (hc.app_mem hξ)).not_mem_iff (hO.mem hi).succ).1 h4 i
      (mem_succ.2 (.inr rfl))
    refine (G.chkEmb.isOrd_iff.2 (hμ.isOrd.mem hδ)).trans
      ((h2 _ (G.chkEmb.mem_iff.2 hξ)).2 _ ?_) (h3 ξ hξ)
    rw [← G.chkEmb.map_app]; exact G.chkEmb.mem_iff.2 h5

end Bounded

/-- Let `α` be a limit of active stages with `2^α = α⁺`. If the extensions by `P_β`, `β < α`, preserve
cardinals, then the extension by `P_α` does. -/
theorem isCard_of_isLimStage (hl : IsLimStage D α) (hG : GCHAt α)
    (ih : ∀ β (hβ : β ∈ α) ν, IsCard ν →
      IsCard ((NSData.restrict G (hO.mem hβ) (hO.1 β hβ)).chkEmb ν)) (hν : IsCard ν) :
    IsCard (G.chkEmb ν) := by
  have hω := hl.omega_mem hD
  have h1 : ∀ ν, IsCard ν → ν ∈ α → IsCard (G.chkEmb ν) := fun ν hν h => by
    obtain ⟨β, hβ, hβD, h2⟩ := hl.2 ν h
    exact isCard_of_restrict hD hE hQ G hβ (hD.inacc β hβD) ((hO.mem hβ).1 ν h2)
      (ih _ (hl.1.2.2 β hβ) ν hν)
  rcases hν.1.trichotomy hO with h2 | rfl | h2
  · exact h1 ν hν h2
  · -- a limit of cardinals
    refine ⟨G.chkEmb.isOrd_iff.2 hO, fun γ' hγ' h => ?_⟩
    obtain ⟨γ, hγ, rfl⟩ := G.chkEmb.mem_map.1 hγ'
    obtain ⟨β, hβ, hβD, h3⟩ := hl.2 γ hγ
    exact (h1 β (hD.inacc β hβD).1.isCard hβ).2 _ (G.chkEmb.mem_iff.2 h3)
      ((leC_of_subset (G.chkEmb.subset_iff.2 (hO.1 β hβ))).trans h)
  · obtain ⟨μ, hμ, h3⟩ := exists_succCard (leC_of_subset (hO.1 _ hω))
    have hαμ : α ∈ μ := (h3 α).2 ⟨hO, .refl α⟩
    rcases hμ.isOrd.trichotomy hν.1 with h4 | rfl | h4
    · -- the iteration has fewer than `ν` elements
      exact G.isCard_chk hν (hν.1.trans hω h2)
        ⟨μ, h4, (hl.nsP_leC hD).trans (hG μ hμ.1.isCard hαμ)⟩
    · -- the successor of `α`
      refine ⟨G.chkEmb.isOrd_iff.2 hν.1, fun γ' hγ' h => ?_⟩
      obtain ⟨γ, hγ, rfl⟩ := G.chkEmb.mem_map.1 hγ'
      obtain ⟨j, hj⟩ := ((h3 γ).1 hγ).2
      obtain ⟨f, hf, h5⟩ := exists_surj_of_leC (h.trans ⟨_, G.chkEmb.isInj_iff.2 hj⟩)
        (G.chkEmb.mem_iff.2 hαμ)
      obtain ⟨δ, hδ, h6⟩ := exists_bound_ext_self hD hE hQ G hl hμ hαμ hf
      obtain ⟨i', hi', h7⟩ := h5 _ (G.chkEmb.mem_iff.2 hδ)
      obtain ⟨i, hi, rfl⟩ := G.chkEmb.mem_map.1 hi'
      exact mem_irrefl _ (h7 ▸ h6 i hi)
    · exact (hν.2 α h2 ((h3 ν).1 h4).2).elim

end NSClosed

/-! ### The induction -/

theorem up_isCard : UP.{u} fun _ (c : Fin 1 → _) => IsCard (c 0) := by unfold IsCard; prove_up

@[defn] protected theorem DP.forcedIsCard {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => up_isCard.{u}.Forced (f c) (g c) (h c) ![k c] :=
  (DP.forcedUP up_isCard (v := ![k]) hf hg hh fun i => by fin_cases i; exact hk).congr fun c => by
    refine iff_of_eq (congrArg _ ?_)
    ext i; fin_cases i; rfl

/-- **Preservation of cardinals.** Let `P_α` be an iteration with nonstationary support of forcings with
the Prikry property and with closed dense sets for the direct extension orders. If each iterand is
forced to preserve cardinals, and `2^μ = μ⁺` for the limits `μ ≤ α` of active stages, then `P_α`
preserves cardinals. -/
theorem NSClosed.preservesCards [Countable V] (hD : NSData D) (hE : NSClosed D E) (hα : IsOrd α)
    (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    (hN : ∀ β (hβ : β ∈ α), β ∈ dom D → ∃ A R S θ, ∃ h : IsStage hD (hα.mem hβ) A R S θ,
      ∀ H, PreservesCards (h.star.forcing H))
    (hG : ∀ μ, μ ⊆ α → IsLimStage D μ → GCHAt μ) : PreservesCards (nsForcing D α hD hα) := by
  -- the statement is forced, which makes it definable
  have key : ∀ γ, IsOrd γ → γ ⊆ α → ∀ ν, IsCard ν → ∀ p, p ∈ nsP D γ →
      up_isCard.{u}.Forced (nsP D γ) (nsR D γ) p ![chk ν] := fun γ hγ => by
    refine IsOrd.induction (P := fun γ => γ ⊆ α → ∀ ν, IsCard ν → ∀ p, p ∈ nsP D γ →
      up_isCard.{u}.Forced (nsP D γ) (nsR D γ) p ![chk ν]) (fun γ hγ ih hγα ν hν => ?_) hγ
    have ih' : ∀ β (hβ : β ∈ γ), PreservesCards (nsForcing D β hD (hγ.mem hβ)) :=
        fun β hβ H ν hν => by
      obtain ⟨p, hp⟩ := H.exists_mem
      exact (up_isCard.forced_iff (ℚ := nsForcing D β hD (hγ.mem hβ)) |>.1
        (ih β hβ (fun z hz => hγα z (hγ.1 β hβ z hz)) ν hν p (H.mem_P hp))).2 H hp
    suffices h : ∀ H : Generic (nsForcing D γ hD hγ), IsCard (H.chkEmb ν) from fun p hp =>
      up_isCard.forced_iff (ℚ := nsForcing D γ hD hγ) |>.2 ⟨hp, fun H _ => h H⟩
    intro H
    by_cases hb : ∃ β, β ∈ γ ∧ ∀ ξ, ξ ∈ dom D → ξ ∈ γ → ξ ∈ β
    · -- the active stages are bounded
      obtain ⟨β, hβ, h1⟩ := hb
      have h2 : PreservesCards (nsForcing D γ hD hγ) := by
        rw [nsForcing_eq_of hD hγ (hγ.mem hβ) (hγ.1 β hβ) h1]; exact ih' β hβ
      exact h2 H ν hν
    push Not at hb
    by_cases h0 : ∃ β, β ∈ γ
    · by_cases hl : ∀ β, β ∈ γ → succ β ∈ γ
      · -- a limit of active stages
        have hlim : IsLimStage D γ := ⟨⟨hγ, h0, hl⟩, fun δ hδ => by
          obtain ⟨ξ, hξD, hξ, h1⟩ := hb _ (hl δ hδ)
          exact ⟨ξ, hξ, hξD, ((hγ.mem hξ).not_mem_iff (hγ.mem hδ).succ).1 h1 δ
            (mem_succ.2 (.inr rfl))⟩⟩
        exact hE.isCard_of_isLimStage hD (fun β hβ => hQ β (hγα β hβ)) H hlim (hG γ hγα hlim)
          (fun β hβ ν hν => ih' β hβ _ ν hν) hν
      · -- the successor of an active stage
        push Not at hl
        obtain ⟨β, hβ, h1⟩ := hl
        have hβO := hγ.mem hβ
        obtain rfl : γ = succ β := Subset.antisymm ((hβO.succ.not_mem_iff hγ).1 h1)
          (hγ.succ_subset hβ)
        obtain ⟨ξ, hξD, hξ, h2⟩ := hb β hβ
        obtain rfl : ξ = β := (mem_succ.1 hξ).resolve_left h2
        obtain ⟨A, R, S, θ, h, h3⟩ := hN ξ (hγα ξ hβ) hξD
        obtain ⟨e, he⟩ := NSData.exists_twoStep_emb H hβ hξD h
        refine e.isCard_of ?_
        rw [he]
        exact h3 _ (NSData.stageGeneric H hβ hξD h) _ (ih' ξ hβ _ ν hν)
    · -- the trivial iteration
      push Not at h0
      rcases isOrd_omega.mem_or_subset hν.1 with hω | hω
      · refine H.isCard_chk hν hω ⟨omega, hω, leC_of (F := fun _ => ∅)
          (fun _ _ => empty_mem_omega) fun p q hp hq _ => ?_⟩
        have h1 : ∀ p, p ∈ nsP D γ → p = ∅ := fun p hp => by
          have hp' := mem_nsP.1 hp
          rw [← hp'.rst_self]
          exact eq_empty_iff.2 fun z hz => by
            obtain ⟨-, x, hx, -⟩ := mem_rst_iff.1 hz
            exact h0 x hx
        rw [h1 p hp, h1 q hq]
      · exact H.isCard_chk_of_subset hν hω
  intro G ν hν
  obtain ⟨p, hp⟩ := G.exists_mem
  exact (up_isCard.forced_iff (ℚ := nsForcing D α hD hα) |>.1
    (key α hα (Subset.refl α) ν hν p (G.mem_P hp))).2 G hp

end ZFC

end SetModel
