module

public import PrikryForcing.Nonstationary.PrikryProperty

/-!
# Names of elements of the ground model

Let `P_α` be an iteration with nonstationary support of forcings with the Prikry property, where `α`
is inaccessible. A name of an element of the ground model is given by the set `F` of the pairs
`(r, ξ)` such that `r` forces the name to be equal to `ξ` (`IsEval`).

* `NSData.exists_small_cover`: every condition `p` has a direct extension `q` that forces such a
  name into a set `X` of the ground model with fewer than `α` elements, and `q ↾ β = p ↾ β` for a
  given `β < α`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} {D F P R X Y α β γ p q r u ξ : V}

section ZF

variable [IsZF V]

/-- The set `F` of pairs is a name of an element of the ground model: `(r, ξ) ∈ F` means that `r`
forces it to be `ξ`. -/
def IsEval (P R F : V) : Prop :=
  (∀ r s ξ, opair r ξ ∈ F → Le P R s r → opair s ξ ∈ F) ∧
    ∀ r, r ∈ P → ∃ s ξ, Le P R s r ∧ opair s ξ ∈ F

@[defn] protected theorem DP.isEval {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsEval (f c) (g c) (h c) := by unfold SetModel.IsEval; prove_def

/-- The condition `q` forces the name `F` to be an element of the set `X`. -/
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

section ZFC

variable [IsZFC V]

namespace NSData

variable (hD : NSData D)

include hD

/-- If `u` ranges over a dense set of extensions of `q ↾ β` in `P_β`, where `β < α`, and each of the
conditions formed by `u` and the tail of `q` forces the name `F` into a small set, then so does
`q`. -/
theorem evalIn_local (hα : IsInacc α) (hβ : β ∈ α)
    (h : ∀ u, NLe D β u (rst q β) → ∃ u', NLe D β u' u ∧
      ∃ X, SizeLt X α ∧ EvalIn (nsP D α) (nsR D α) F X (splice β u' q)) :
    ∃ X, SizeLt X α ∧ EvalIn (nsP D α) (nsR D α) F X q := by
  have hO : IsOrd α := hα.1.1.1
  have hβO := hO.mem hβ
  have hβs := hO.1 β hβ
  have hP := hD.isPoset hO
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun u X => SizeLt X α ∧
    ((∃ X, SizeLt X α ∧ EvalIn (nsP D α) (nsR D α) F X (splice β u q)) →
      EvalIn (nsP D α) (nsR D α) F X (splice β u q))) (nsP D β) fun u _ => by
    by_cases h1 : ∃ X, SizeLt X α ∧ EvalIn (nsP D α) (nsR D α) F X (splice β u q)
    · obtain ⟨X, h2, h3⟩ := h1
      exact ⟨X, h2, fun _ => h3⟩
    · exact ⟨∅, ⟨∅, hO.trans empty_mem_omega hα.2.1, .refl ∅⟩, fun h => (h1 h).elim⟩
  refine ⟨bigU (nsP D β) (app g), hα.smallCard.bigU (hα.sizeLt_of_mem (hD.nsP_mem_Vs hα hβ))
    (by prove_def) fun u hu => (hg u hu).1, fun r hr => ?_⟩
  obtain ⟨u, hu, h1⟩ := h _ (NLe.rst hr hβs hβO)
  have h2 := hD.splice_nLe hO hβO hβs (NLe.left hr) hu
  have h3 := hD.nLe_splice hO hβO hβs (hD.nLe_trans hO h2 hr)
    (hD.nLe_trans hβO hu (NLe.rst hr hβs hβO)) (by
      rw [rst_splice_self hu.left (NLe.left hr).1]; exact hD.nLe_refl hu.left)
  obtain ⟨s, ξ, h4, h5, h6⟩ := (hg u (mem_nsP.2 hu.left)).2 h1 _ h3
  exact ⟨s, ξ, hP.trans h4 h2, (mem_bigU).2 ⟨u, mem_nsP.2 hu.left, h5⟩, h6⟩

/-- **Small covers.** Let `α` be inaccessible, `β < α`, and `F` a name of an element of the ground
model. Every condition `p` has a direct extension `q` with `q ↾ β = p ↾ β` that forces `F` into a
set with fewer than `α` elements. -/
theorem exists_small_cover (hα : IsInacc α) (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    (hF : IsEval (nsP D α) (nsR D α) F) (hβ : β ∈ α) (hp : IsCond D α p) :
    ∃ q, SLe D α q p ∧ rst q β = rst p β ∧
      ∃ X, SizeLt X α ∧ EvalIn (nsP D α) (nsR D α) F X q := by
  have hO : IsOrd α := hα.1.1.1
  have hP := hD.isPoset hO
  let K : V := sep (nsP D α) fun q => ∃ X, SizeLt X α ∧ EvalIn (nsP D α) (nsR D α) F X q
  have hK : ∀ q, q ∈ K ↔ q ∈ nsP D α ∧ ∃ X, SizeLt X α ∧ EvalIn (nsP D α) (nsR D α) F X q :=
    fun q => mem_sep
  have hKo : ∀ q r, q ∈ K → NLe D α r q → r ∈ K := fun q r hq hr => by
    obtain ⟨-, X, h1, h2⟩ := (hK q).1 hq
    exact (hK r).2 ⟨hr.1, X, h1, h2.mono hP hr (Subset.refl X)⟩
  have hKl : ∀ β q, β ∈ α → IsCond D α q → (∀ u, NLe D β u (rst q β) →
      ∃ u', NLe D β u' u ∧ splice β u' q ∈ K) → q ∈ K := fun β q hβ hq h =>
    (hK q).2 ⟨mem_nsP.2 hq, hD.evalIn_local hα hβ fun u hu => by
      obtain ⟨u', h1, h2⟩ := h u hu; exact ⟨u', h1, ((hK _).1 h2).2⟩⟩
  -- every condition has a direct extension in `K`
  have key : ∀ p, IsCond D α p → ∃ q, SLe D α q p ∧ q ∈ K := fun p hp => by
    by_contra h
    push Not at h
    obtain ⟨q, hq, h1⟩ := hD.exists_avoid hO hQ (K := K) hKo (fun q hq => ((hK q).1 hq).1)
      (fun β q hβ => hKl (succ β) q (hα.1.1.2.2 β (hp.2.1 β hβ).1)) hp h
    obtain ⟨s, ξ, h2, h3⟩ := hF.2 q (mem_nsP.2 hq.left)
    refine h1 s h2 ((hK s).2 ⟨h2.1, upair ξ ξ, hα.smallCard.singleton ξ, fun r hr => ?_⟩)
    exact ⟨r, ξ, hP.refl hr.1, by simp, hF.1 s r ξ h3 hr⟩
  have hβO := hO.mem hβ
  have hβs := hO.1 β hβ
  obtain ⟨q, hq, hq1, hq2, hq3⟩ := hD.exists_tail (K := K) hO hβO hβs hp (hp.rst hβs hβO)
    (fun t q ht hq h1 h2 => hKo t q ht (hD.nLe_of hβO hq (mem_nsP.1 ((hK t).1 ht).1) h1 h2))
    (hKl β · hβ) fun r hr => by
      have h1 := hD.splice_mem hO hβO hβs hp hr
      obtain ⟨t, ht, h2⟩ := key _ h1
      refine ⟨t, h2, ht.left, ?_, hD.tailLe_trans hO (ht.tailLe β)
        (hD.tailLe_splice hO hβO hβs hp hr) (hD.sLe_nLe ht) hp⟩
      have := (hD.sLe_nLe ht).rst hβs hβO
      rwa [rst_splice_self hr.left hp.1] at this
  refine ⟨q, sLe_of hβO hq1 hp ?_ hq3, hq2, ((hK q).1 hq).2⟩
  rw [hq2]; exact sLe_refl (hp.rst hβs hβO)

end NSData

end ZFC

end SetModel
