module

public import PrikryForcing.Nonstationary.Evaluation
public import PrikryForcing.Nonstationary.Fusion

/-!
# Covering sequences of names of elements of the ground model

Let `P_α` be an iteration with nonstationary support of forcings with the Prikry property and with
closed dense sets for the direct extension orders.

* `NSClosed.exists_inter`: few dense open sets of tails have a dense intersection.
* `NSClosed.exists_cover`: a sequence of names of elements of the ground model, of length `μ < α`,
  is forced by a direct extension of any given condition into a set with fewer than `κ` elements, if
  `α` is a limit ordinal and the iterations `P_β`, `β < α`, have fewer than `κ` elements.
* `NSClosed.exists_decides_seq`: a direct extension reduces a sequence of `μ ≤ β` sentences to the
  generic filter on `P_{β + 1}`.
* `NSClosed.exists_cover_seq`: for a sequence of length `α`, `α` inaccessible, a direct extension
  forces, for all `β` in a club, the names before `β` into a set `X β` with fewer than `α` elements.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} {D E F X α β κ μ ν i p q : V} [IsZFC V]

namespace NSClosed

variable (hD : NSData D) (hE : NSClosed D E)

include hD hE

/-- **Intersections of dense sets of tails.** Let `μ ≤ β < α`, and let `W i`, for `i < μ`, be a set
of conditions such that the tails after `β` that form an element of `W i` are open and dense for the
direct extension order. Every condition `p` has a direct extension `q` with
`q ↾ (β + 1) = p ↾ (β + 1)` that is in `W i` for all `i < μ`. -/
theorem exists_inter (hO : IsOrd α) (hβ : β ∈ α) (hμO : IsOrd μ) (hμ : μ ⊆ β) {W : V → V → Prop}
    (hWo : ∀ i s q, i ∈ μ → W i s → SLe D α q s → rst q (succ β) = rst s (succ β) → W i q)
    (hWd : ∀ i s, i ∈ μ → IsCond D α s → ∃ q, SLe D α q s ∧ rst q (succ β) = rst s (succ β) ∧ W i q)
    (hp : IsCond D α p) (hW : DP fun c : Fin 2 → V => W (c 0) (c 1) := by prove_def) :
    ∃ q, SLe D α q p ∧ rst q (succ β) = rst p (succ β) ∧ ∀ i, i ∈ μ → W i q := by
  have hW' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => W (f c) (g c) :=
    fun hf hg => DP.comp₂ hW hf hg
  have hβO := hO.mem hβ
  have hS := hβO.succ
  have hSs : succ β ⊆ α := hO.succ_subset hβ
  have hr := hp.rst hSs hS
  have hlow : ∀ ν, IsOrd ν → ν ⊆ β → ∀ γ, γ ∈ dom D → γ ∈ α → γ ∉ succ β → ν ∈ γ :=
    fun ν hν h γ _ hγ h1 => by
      have hγO := hO.mem hγ
      have h2 : β ∈ γ := by
        rcases hβO.trichotomy hγO with h | h | h
        exacts [h, (h1 (mem_succ.2 (.inr h.symm))).elim, (h1 (mem_succ.2 (.inl h))).elim]
      exact hν.mem_of_subset_of_mem hγO h h2
  obtain ⟨p', hp', hpr, hpE, -⟩ := exists_tailIn hD hE hO hS hp
  let Φ : V → V → V → Prop := fun i g s =>
    SLe D α s p' ∧ rst s (succ β) = rst p (succ β) ∧ TailIn E (succ β) s ∧
      (∀ j, j ∈ i → SLe D α s (app g j)) ∧ W i s
  -- a lower bound of the conditions constructed before the stage `i`
  have hlb : ∀ i g, IsOrd i → i ⊆ β → (∀ j, j ∈ i → Φ j (rst g j) (app g j)) →
      ∃ s, SLe D α s p' ∧ rst s (succ β) = rst p (succ β) ∧ ∀ j, j ∈ i → SLe D α s (app g j) :=
    fun i g hiO hi hg => by
      by_cases h0 : ∃ j, j ∈ i
      · obtain ⟨j₀, hj₀⟩ := h0
        obtain ⟨s, h1, h2, -, h3, -⟩ := exists_lower hD hE (f := g) hO hS hSs hr hiO
          (fun j hj => ⟨(hg j hj).1.left, (hg j hj).2.1, (hg j hj).2.2.1⟩)
          (fun j k hk hjk => by
            have := (hg k hk).2.2.2.1 j hjk
            rwa [app_rst hjk] at this)
          (hlow i hiO hi)
        exact ⟨s, hD.sLe_trans hO (h3 j₀ hj₀) (hg j₀ hj₀).1, h2, h3⟩
      · exact ⟨p', NSData.sLe_refl hp'.left, hpr, fun j hj => (h0 ⟨j, hj⟩).elim⟩
  have step : ∀ i g, i ∈ μ → IsFn g (μ ∩ i) → (∀ j, j ∈ μ → j ∈ i →
      app g j ∈ nsP D α ∧ Φ j (rst g j) (app g j)) → ∃ s, s ∈ nsP D α ∧ Φ i g s :=
    fun i g hi _ hg => by
      have hiμ := hμO.1 i hi
      obtain ⟨s, h1, h2, h3⟩ := hlb i g (hμO.mem hi) (Subset.trans hiμ hμ)
        fun j hj => (hg j (hiμ j hj) hj).2
      obtain ⟨t, ht, h4, h5⟩ := hWd i s hi h1.left
      obtain ⟨u, hu, h6, h7, -⟩ := exists_tailIn hD hE hO hS ht.left
      have hus := hD.sLe_trans hO hu ht
      exact ⟨u, mem_nsP.2 hu.left, hD.sLe_trans hO hus h1, h6.trans (h4.trans h2), h7,
        fun j hj => hD.sLe_trans hO hus (h3 j hj), hWo i t u hi h5 hu h6⟩
  obtain ⟨g, -, hg⟩ := exists_rec (fun i hi => hμO.mem hi) step (by prove_def)
  have hg' : ∀ j, j ∈ μ → Φ j (rst g j) (app g j) := fun j hj => (hg j hj).2
  obtain ⟨s, h1, h2, h3⟩ := hlb μ g hμO hμ hg'
  exact ⟨s, hD.sLe_trans hO h1 hp', h2, fun i hi =>
    hWo i _ s hi (hg' i hi).2.2.2.2 (h3 i hi) (h2.trans (hg' i hi).2.1.symm)⟩

/-- Let `F i`, `i < μ`, be names of elements of the ground model, `μ ≤ β < α`. Every condition `p`
has a direct extension `q` with `q ↾ (β + 1) = p ↾ (β + 1)` that forces all of them into a set with
fewer than `κ` elements, if `α` is a limit ordinal and the iterations `P_β`, `β < α`, have fewer
than `κ` elements. -/
theorem exists_cover (hκ : SmallCard κ) (hl : IsLim α) (hs' : ∀ β, β ∈ α → SizeLt (nsP D β) κ)
    (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    (hμκ : SizeLt μ κ) (hβ : β ∈ α) (hμO : IsOrd μ) (hμ : μ ⊆ β)
    (hF : ∀ i, i ∈ μ → IsEval (nsP D α) (nsR D α) (app F i)) (hp : IsCond D α p) :
    ∃ q, SLe D α q p ∧ rst q (succ β) = rst p (succ β) ∧
      ∃ X, SizeLt X κ ∧ ∀ i, i ∈ μ → EvalIn (nsP D α) (nsR D α) (app F i) X q := by
  have hO : IsOrd α := hl.1
  have hP := hD.isPoset hO
  obtain ⟨q, hq, h1, h2⟩ := exists_inter hD hE hO hβ hμO hμ (W := fun i s =>
    ∃ X, SizeLt X κ ∧ EvalIn (nsP D α) (nsR D α) (app F i) X s)
    (fun i s q _ ⟨X, hX, h⟩ hq _ => ⟨X, hX, h.mono hP (hD.sLe_nLe hq) (Subset.refl X)⟩)
    (fun i s hi hs => hD.exists_small_cover hκ hl hs' hQ (hF i hi) (hl.2.2 β hβ) hs) hp
    (by prove_def)
  obtain ⟨c, -, hc⟩ := exists_fn (R := fun i X => SizeLt X κ ∧
    EvalIn (nsP D α) (nsR D α) (app F i) X q) μ h2
  exact ⟨q, hq, h1, bigU μ (app c), hκ.bigU hμκ (by prove_def) fun i hi => (hc i hi).1,
    fun i hi => (hc i hi).2.mono hP (hP.refl (mem_nsP.2 hq.left))
      fun x hx => (mem_bigU).2 ⟨i, hi, hx⟩⟩

/-- Let `K i`, `i < μ`, be open sets of conditions, `μ ≤ β < α`. Every condition `p` has a direct
extension `q` with `q ↾ (β + 1) = p ↾ (β + 1)` such that, for all `i < μ`, the conditions `u` of
`P_{β + 1}` that form with the tail of `q` a condition that decides whether the generic filter meets
`K i` are dense below `q ↾ (β + 1)`. -/
theorem exists_decides_seq (hO : IsOrd α) (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    (hβ : β ∈ α) (hμO : IsOrd μ) (hμ : μ ⊆ β) {K : V}
    (hK : ∀ i, i ∈ μ → IsOpen (nsP D α) (nsR D α) (app K i)) (hp : IsCond D α p) :
    ∃ q, SLe D α q p ∧ rst q (succ β) = rst p (succ β) ∧ ∀ i, i ∈ μ →
      ∀ u, NLe D (succ β) u (rst q (succ β)) → ∃ u', NLe D (succ β) u' u ∧
        ((∀ r, NLe D α r (splice (succ β) u' q) → r ∉ app K i) ∨
          DenseBelow (nsP D α) (nsR D α) (app K i) (splice (succ β) u' q)) := by
  have hP := hD.isPoset hO
  have hS := (hO.mem hβ).succ
  have hSs : succ β ⊆ α := hO.succ_subset hβ
  let Dc : V → V → Prop := fun i s => (∀ r, NLe D α r s → r ∉ app K i) ∨
    DenseBelow (nsP D α) (nsR D α) (app K i) s
  have hDc : ∀ i s q, Dc i s → NLe D α q s → Dc i q := fun i s q h hq =>
    h.imp (fun h r hr => h r (hP.trans hr hq)) fun h r hr => h r (hP.trans hr hq)
  refine exists_inter hD hE hO hβ hμO hμ (W := fun i s =>
    ∀ u, NLe D (succ β) u (rst s (succ β)) →
        ∃ u', NLe D (succ β) u' u ∧ Dc i (splice (succ β) u' s))
    (fun i s q _ h hq h1 u hu => ?_) (fun i s hi hs => ?_) hp (by prove_def)
  · obtain ⟨u', h2, h3⟩ := h u (h1 ▸ hu)
    exact ⟨u', h2, hDc i _ _ h3 (hD.splice_mono hO hS hSs (hD.sLe_nLe hq) (hD.nLe_trans hS h2 hu))⟩
  let K₀ : V := sep (nsP D α) fun s => ∀ u, NLe D (succ β) u (rst s (succ β)) →
    ∃ u', NLe D (succ β) u' u ∧ Dc i (splice (succ β) u' s)
  have hK₀ : ∀ s, s ∈ K₀ ↔ s ∈ nsP D α ∧ ∀ u, NLe D (succ β) u (rst s (succ β)) →
    ∃ u', NLe D (succ β) u' u ∧ Dc i (splice (succ β) u' s) := fun s => mem_sep
  obtain ⟨q, hq, hq1, hq2, hq3⟩ := hD.exists_tail (K := K₀) hO hS hSs hs (hs.rst hSs hS)
    (fun t q ht hq h1 h2 => (hK₀ q).2 ⟨mem_nsP.2 hq, fun u hu => by
      obtain ⟨h3, h4⟩ := (hK₀ t).1 ht
      obtain ⟨u', h5, h6⟩ := h4 u (hD.nLe_trans hS hu h1)
      exact ⟨u', h5, hDc i _ _ h6 (hD.splice_mono hO hS hSs (hD.nLe_of hS hq (mem_nsP.1 h3) h1 h2)
        (hD.nLe_trans hS h5 hu))⟩⟩)
    (fun q hq h => (hK₀ q).2 ⟨mem_nsP.2 hq, fun u hu => by
      obtain ⟨u', h1, h2⟩ := h u hu
      have h3 := hD.nLe_trans hS h1 hu
      have h4 : rst (splice (succ β) u' q) (succ β) = u' := NSData.rst_splice_self h1.left hq.1
      obtain ⟨u₂, h5, h6⟩ := ((hK₀ _).1 h2).2 u' (h4.symm ▸ hD.nLe_refl h1.left)
      have h7 := hD.nLe_trans hS h5 h3
      refine ⟨u₂, hD.nLe_trans hS h5 h1, hDc i _ _ h6 ?_⟩
      have h8 : rst (splice (succ β) u₂ q) (succ β) = u₂ := NSData.rst_splice_self h5.left hq.1
      exact hD.nLe_splice hO hS hSs (hD.nLe_splice hO hS hSs (hD.splice_nLe hO hS hSs hq h7) h3
        (h8.symm ▸ h5)) (h4.symm ▸ h5) (h8.symm ▸ hD.nLe_refl h5.left)⟩)
    fun r hr => by
      have h1 := hD.splice_mem hO hS hSs hs hr
      obtain ⟨t, ht', h2⟩ := hD.prikryProp hO hQ (app K i) (hK i hi) _ (mem_nsP.2 h1)
      have ht : SLe D α t (splice (succ β) r s) := ht'
      refine ⟨t, (hK₀ t).2 ⟨ht'.1, fun u hu => ⟨u, hD.nLe_refl hu.left, hDc i t _ h2
        (hD.splice_nLe hO hS hSs ht.left hu)⟩⟩, ht.left, ?_, hD.tailLe_trans hO (ht.tailLe _)
        (hD.tailLe_splice hO hS hSs hs hr) (hD.sLe_nLe ht) hs⟩
      have := (hD.sLe_nLe ht).rst hSs hS
      rwa [NSData.rst_splice_self hr.left hs.1] at this
  refine ⟨q, NSData.sLe_of hS hq1 hs ?_ hq3, hq2, ((hK₀ q).1 hq).2⟩
  rw [hq2]; exact NSData.sLe_refl (hs.rst hSs hS)

/-- Let `F i`, `i < α`, be names of elements of the ground model. Every condition `p` has a direct
extension `q` with `q ↾ ν = p ↾ ν` such that, for all `β` in a club, `q` forces the names `F i`,
`i < β`, into a set with fewer than `α` elements. -/
theorem exists_cover_seq (hα : IsInacc α) (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    (hF : ∀ i, i ∈ α → IsEval (nsP D α) (nsR D α) (app F i)) (hp : IsCond D α p) (hν : ν ∈ α) :
    ∃ q C, SLe D α q p ∧ rst q ν = rst p ν ∧ IsClub α C ∧ ∀ β, β ∈ C →
      ∃ X, SizeLt X α ∧ ∀ i, i ∈ β → EvalIn (nsP D α) (nsR D α) (app F i) X q := by
  have hO : IsOrd α := hα.1.1.1
  have hP := hD.isPoset hO
  obtain ⟨q, C, h1, h2, h3, h4⟩ := exists_fusion hD hE hα (W := fun β s => IsCond D α s ∧
    ∃ X, SizeLt X α ∧ ∀ i, i ∈ β → EvalIn (nsP D α) (nsR D α) (app F i) X s)
    (fun β s q hβ hs hq h1 h2 => by
      obtain ⟨hsP, X, hX, h3⟩ := hs
      exact ⟨hq, X, hX, fun i hi => (h3 i hi).mono hP
        (hD.nLe_of (hO.mem hβ).succ hq hsP h1 h2) (Subset.refl X)⟩)
    (fun β s hβ hs => by
      obtain ⟨q, hq, h1, X, hX, h2⟩ := exists_cover hD hE hα.smallCard hα.1.1
        (fun β hβ => hD.sizeLt_nsP hα hβ) hQ ⟨β, hβ, .refl β⟩ hβ (hO.mem hβ) (Subset.refl β)
        (fun i hi => hF i (hO.trans hi hβ)) hs
      exact ⟨q, hq.left, ⟨hq.left, X, hX, h2⟩, h1, hq.tailLe _⟩) hp hν (by prove_def)
  exact ⟨q, C, h1, h2, h3, fun β hβ => (h4 β hβ).2⟩

end NSClosed

end SetModel
