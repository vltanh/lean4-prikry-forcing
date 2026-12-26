module

public import PrikryForcing.Nonstationary.PreservesCards

/-!
# Iterations of Prikry-type forcings with nonstationary support: proofs

The theorems of the Challenge, proved from the library.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace NonstationarySupportChallenge

open SetModel

/-- Over a countable model every condition `p` of a poset belongs to a generic filter `G`, and the
extension `V[G]` exists. -/
theorem exists_genExt {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R p : V}
    (hP : IsPoset P R) (hp : p ∈ P) : ∃ G : Set V, IsGen P R G ∧ p ∈ G ∧
      ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (i : V → W), IsGenExt G W i :=
  exists_isGenExt hP hp

/-- Two generic extensions by the same filter are isomorphic over the ground model. -/
theorem genExt_unique {V : Type u} [L.Structure V] [IsZFC V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W]
    [IsZFC U] {i : V → W} {k : V → U} (hi : IsGenExt G W i) (hk : IsGenExt G U k) :
    ∃ e : W ≃[L] U, ∀ x, e (i x) = k x :=
  hi.exists_equiv_of hP hG hk

/-- The conditions of the iteration, with the order, are a poset. -/
theorem isPoset {V : Type u} [L.Structure V] [IsZFC V] {D α : V} (hD : NSData D) (hα : IsOrd α) :
    IsPoset (nsP D α) (nsR D α) :=
  hD.isPoset hα

/-- **The Prikry property.** If the iterands are forced to have the Prikry property, then so does
the iteration with nonstationary support. -/
theorem prikryProp {V : Type u} [L.Structure V] [IsZFC V] {D α : V} (hD : NSData D) (hα : IsOrd α)
    (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β))) :
    PrikryProp (nsP D α) (nsR D α) (nsS D α) :=
  hD.prikryProp hα hQ

/-- **Fusion Lemma.** Let `α` be inaccessible and `W β`, for `β < α`, a definable class of
conditions such that the tails after `β` that form an element of `W β` are open and dense for the
direct extension order. Every condition `p` has a direct extension `q` with `q ↾ ν = p ↾ ν` that is
in `W β` for all `β` in a club of `α`. -/
theorem exists_fusion {V : Type u} [L.Structure V] [IsZFC V] {D E α ν p : V} (hD : NSData D)
    (hE : NSClosed D E) (hα : IsInacc α) {W : V → V → Prop}
    (hW : DP fun c : Fin 2 → V => W (c 0) (c 1))
    (hWo : ∀ β s q, β ∈ α → W β s → IsCond D α q →
      NLe D (succ β) (rst q (succ β)) (rst s (succ β)) → TailLe D (succ β) q s → W β q)
    (hWd : ∀ β s, β ∈ α → IsCond D α s → ∃ q, IsCond D α q ∧ W β q ∧
      rst q (succ β) = rst s (succ β) ∧ TailLe D (succ β) q s)
    (hp : IsCond D α p) (hν : ν ∈ α) :
    ∃ q C, SLe D α q p ∧ rst q ν = rst p ν ∧ IsClub α C ∧ ∀ β, β ∈ C → W β q :=
  hE.exists_fusion hD hα hWo hWd hp hν hW

/-- **Small covers.** Let `α` be a limit ordinal, and `κ` a regular uncountable cardinal, closed
under products, such that the iterations `P_β`, `β < α`, have fewer than `κ` elements. Let `F` be a
name of an element of the ground model, given by the pairs of a condition and the value that it
forces, and `β < α`. Every condition `p` has a direct extension `q` with `q ↾ β = p ↾ β` that forces
`F` into a set of the ground model with fewer than `κ` elements. -/
theorem exists_small_cover {V : Type u} [L.Structure V] [IsZFC V] {D F α β κ p : V} (hD : NSData D)
    (hκ : SmallCard κ) (hα : IsLim α) (hs : ∀ β, β ∈ α → SizeLt (nsP D β) κ)
    (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    (hF : IsEval (nsP D α) (nsR D α) F) (hβ : β ∈ α) (hp : IsCond D α p) :
    ∃ q, SLe D α q p ∧ rst q β = rst p β ∧
      ∃ X, SizeLt X κ ∧ EvalIn (nsP D α) (nsR D α) F X q :=
  hD.exists_small_cover hκ hα hs hQ hF hβ hp

/-- An inaccessible cardinal `α` remains inaccessible in the extension by the iteration of length
`α`. -/
theorem isInacc_ext {V : Type u} [L.Structure V] [IsZFC V] {D E α : V} (hD : NSData D)
    (hE : NSClosed D E) (hα : IsInacc α) (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    {G : Set V} (hG : IsGen (nsP D α) (nsR D α) G) {W : Type u} [L.Structure W] [IsZFC W]
    {i : V → W} (hW : IsGenExt G W i) : IsInacc (i α) := by
  have hG1 : IsGen (nsForcing D α hD hα.1.1.1).P (nsForcing D α hD hα.1.1.1).R G := hG
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hG1.generic) hW
  have h1 := NSClosed.isInacc_ext hD hE hα hQ hG1.generic
  have h2 := (by unfold IsInacc; prove_up :
    UP.{u} fun _ (c : Fin 1 → _) => IsInacc (c 0)).map_iff e.toElementaryEmbedding
      ![hG1.generic.chkEmb α]
  have h3 := h2.2 h1
  rw [← he]; exact h3

/-- Every club of an inaccessible `α` in the extension by the iteration of length `α` contains a
club of the ground model. -/
theorem exists_club_subset {V : Type u} [L.Structure V] [IsZFC V] {D E α : V} (hD : NSData D)
    (hE : NSClosed D E) (hα : IsInacc α) (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    {G : Set V} (hG : IsGen (nsP D α) (nsR D α) G) {W : Type u} [L.Structure W] [IsZFC W]
    {i : V → W} (hW : IsGenExt G W i) {C : W} (hC : IsClub (i α) C) :
    ∃ K, IsClub α K ∧ i K ⊆ C := by
  have hG1 : IsGen (nsForcing D α hD hα.1.1.1).P (nsForcing D α hD hα.1.1.1).R G := hG
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hG1.generic) hW
  obtain ⟨C, rfl⟩ := e.surjective C
  have h2 := (by unfold IsClub; prove_up :
    UP.{u} fun _ (c : Fin 2 → _) => IsClub (c 0) (c 1)).map_iff e.toElementaryEmbedding
      ![hG1.generic.chkEmb α, C]
  obtain ⟨K, hK, h3⟩ := NSClosed.exists_club_subset hD hE hα hQ hG1.generic
    (h2.1 (by rw [← he] at hC; exact hC))
  refine ⟨K, hK, fun w hw => ?_⟩
  obtain ⟨w, rfl⟩ := e.surjective w
  rw [← he] at hw
  exact (mem_equiv e).2 (h3 w ((mem_equiv e).1 hw))

/-- Stationary subsets of an inaccessible `α` remain stationary in the extension by the iteration of
length `α`. -/
theorem statO_ext {V : Type u} [L.Structure V] [IsZFC V] {D E α T : V} (hD : NSData D)
    (hE : NSClosed D E) (hα : IsInacc α) (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    {G : Set V} (hG : IsGen (nsP D α) (nsR D α) G) {W : Type u} [L.Structure W] [IsZFC W]
    {i : V → W} (hW : IsGenExt G W i) (hT : StatO α T) : StatO (i α) (i T) := by
  have hG1 : IsGen (nsForcing D α hD hα.1.1.1).P (nsForcing D α hD hα.1.1.1).R G := hG
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hG1.generic) hW
  have h1 := NSClosed.statO_ext hD hE hα hQ hG1.generic hT
  have h2 := (by unfold StatO; prove_up :
    UP.{u} fun _ (c : Fin 2 → _) => StatO (c 0) (c 1)).map_iff e.toElementaryEmbedding
      ![hG1.generic.chkEmb α, hG1.generic.chkEmb T]
  have h3 := h2.2 h1
  rw [← he, ← he]; exact h3

end NonstationarySupportChallenge
