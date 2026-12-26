module

public import PrikryForcing.Basic.GroundNames
public import SetModel.SetTheory.Hessenberg

/-!
# Preservation of cardinals

* `isCard_of_mem_omega`: the natural numbers are cardinals.
* `EndEmb.isCard_of`: a cardinal of a larger model is a cardinal in the smaller model.
* `PreservesCards`: a forcing notion preserves cardinals if every cardinal of the ground model is a
  cardinal in all generic extensions.
* `exists_surj_of_leC`: a nonempty set that injects into `y` is the image of `y` under a function.
* `Generic.isCard_chk`: a forcing notion with fewer than `ν` elements preserves the uncountable
  cardinal `ν`.
* `GCHAt μ`: the power set of `μ` has at most `ν` elements for every cardinal `ν > μ`.
-/

@[expose] public section

namespace SetModel

universe u v

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {k μ ν : V}

/-- The pigeonhole principle. -/
theorem not_succ_leC_of_mem_omega (hk : k ∈ (omega : V)) : ¬ succ k ≼ᶜ k := by
  classical
  refine omega_induction (P := fun k => ¬ succ k ≼ᶜ k) (by prove_def)
    (fun ⟨f, hf, _⟩ => notMem_empty _ (hf.app_mem (mem_succ.2 (.inr rfl)))) (fun k _ ih h => ih ?_)
        hk
  obtain ⟨f, hf, hi⟩ := h
  have hs : ∀ i, i ∈ succ k → i ∈ succ (succ k) := fun i hi => mem_succ.2 (.inl hi)
  have hl : succ k ∈ succ (succ k) := mem_succ.2 (.inr rfl)
  have hne : ∀ i, i ∈ succ k → app f i ≠ app f (succ k) := fun i h1 h2 =>
    mem_irrefl _ (hi i _ (hs i h1) hl h2 ▸ h1 : succ k ∈ succ k)
  refine leC_of (F := fun i => if app f i = k then app f (succ k) else app f i) (fun i h1 => ?_)
    fun i j h1 h2 h => ?_
  · split_ifs with h3
    · exact (mem_succ.1 (hf.app_mem hl)).resolve_right fun h4 => hne i h1 (h3.trans h4.symm)
    · exact (mem_succ.1 (hf.app_mem (hs i h1))).resolve_right h3
  · split_ifs at h with h3 h4 h4
    · exact hi i j (hs i h1) (hs j h2) (h3.trans h4.symm)
    · exact (hne j h2 h.symm).elim
    · exact (hne i h1 h).elim
    · exact hi i j (hs i h1) (hs j h2) h

/-- The natural numbers are cardinals. -/
theorem isCard_of_mem_omega (hk : k ∈ (omega : V)) : IsCard k := by
  have hkO := isOrd_of_mem_omega hk
  refine ⟨hkO, fun j hj h => not_succ_leC_of_mem_omega (isOrd_omega.trans hj hk)
    ((leC_of_subset fun i hi => ?_).trans h)⟩
  rcases mem_succ.1 hi with h1 | rfl
  · exact hkO.trans h1 hj
  · exact hj

/-- An ordinal `ν ≤ ω` is a cardinal. -/
theorem IsOrd.isCard_of_subset_omega (hν : IsOrd ν) (h : ν ⊆ omega) : IsCard ν := by
  rcases (hν.subset_iff isOrd_omega).1 h with h1 | rfl
  · exact isCard_of_mem_omega h1
  · exact isCard_omega

/-- A cardinal of a larger model is a cardinal in the smaller model. -/
theorem EndEmb.isCard_of {U : Type v} [L.Structure U] [IsZF U] (e : EndEmb V U)
    (h : IsCard (e ν)) : IsCard ν :=
  ⟨e.isOrd_iff.1 h.1, fun _ hα ⟨f, hf⟩ => h.2 _ (e.mem_iff.2 hα) ⟨e f, e.isInj_iff.2 hf⟩⟩

/-- The power set of `μ` has at most `ν` elements for every cardinal `ν > μ`. For an infinite
cardinal `μ` this says `2^μ = μ⁺`. -/
def GCHAt (μ : V) : Prop := ∀ ν, IsCard ν → μ ∈ ν → power μ ≼ᶜ ν

@[defn] protected theorem DP.gCHAt {f : (Fin n → V) → V} (hf : DT f) : DP fun c => GCHAt (f c) := by
  unfold SetModel.GCHAt; prove_def

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V} {a ν x y : V}

/-- If the nonempty set `x` injects into `y`, then there is a function from `y` onto `x`. -/
theorem exists_surj_of_leC (h : x ≼ᶜ y) (ha : a ∈ x) :
    ∃ g, IsFunc g y x ∧ ∀ i, i ∈ x → ∃ j, j ∈ y ∧ app g j = i := by
  obtain ⟨f, hf, hinj⟩ := h
  obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun j i => i ∈ x ∧ ((∃ i, i ∈ x ∧ app f i = j) →
      app f i = j)) y fun j _ => by
    by_cases h : ∃ i, i ∈ x ∧ app f i = j
    · obtain ⟨i, h1, h2⟩ := h; exact ⟨i, h1, fun _ => h2⟩
    · exact ⟨a, ha, fun h1 => (h h1).elim⟩
  refine ⟨g, hg.isFunc fun j hj => (hg' j hj).1, fun i hi => ⟨_, hf.app_mem hi, ?_⟩⟩
  obtain ⟨h1, h2⟩ := hg' _ (hf.app_mem hi)
  exact hinj _ _ h1 hi (h2 ⟨i, hi, rfl⟩)

/-- The forcing notion `ℙ` preserves cardinals: every cardinal of the ground model is a cardinal in
all generic extensions. -/
def PreservesCards (ℙ : ForcingNotion V) : Prop :=
  ∀ (G : Generic ℙ) (ν : V), IsCard ν → IsCard (G.chkEmb ν)

/-- A forcing notion with fewer than `ν` elements preserves the uncountable cardinal `ν`. -/
theorem Generic.isCard_chk (G : Generic ℙ) (hν : IsCard ν) (hω : omega ∈ ν) (hP : SizeLt ℙ.P ν) :
    IsCard (G.chkEmb ν) := by
  refine ⟨G.chkEmb.isOrd_iff.2 hν.1, fun α' hα' h => ?_⟩
  obtain ⟨α, hα, rfl⟩ := G.chkEmb.mem_map.1 hα'
  -- a function from `α` onto `ν`
  obtain ⟨g, hg, hg'⟩ := exists_surj_of_leC h
    (G.chkEmb.mem_iff.2 (hν.1.trans empty_mem_omega hω))
  obtain ⟨F, hF, hF'⟩ := G.exists_eval hg
  obtain ⟨c, -, hc⟩ := exists_fn (R := fun z i => (∃ i, opair (psnd z) i ∈ app F (pfst z)) →
      opair (psnd z) i ∈ app F (pfst z)) (prod α ℙ.P) fun z _ => by
    by_cases h : ∃ i, opair (psnd z) i ∈ app F (pfst z)
    · obtain ⟨i, h1⟩ := h; exact ⟨i, fun _ => h1⟩
    · exact ⟨∅, fun h1 => (h h1).elim⟩
  have h1 : ν ≼ᶜ prod α ℙ.P := leC_of_surj (F := app c) fun i hi => by
    obtain ⟨y', hy', h5⟩ := hg' _ (G.chkEmb.mem_iff.2 hi)
    obtain ⟨y, hy, rfl⟩ := G.chkEmb.mem_map.1 hy'
    obtain ⟨q, hq, j, h6⟩ := G.meets' (D := fun q => ∃ j, opair q j ∈ app F y) (by prove_def)
      fun p hp => by
        obtain ⟨s, ξ, h7, h8⟩ := (hF y hy).2 p hp
        exact ⟨s, h7, ξ, h8⟩
    have h7 := hc (opair y q) (opair_mem_prod.2 ⟨hy, G.mem_P hq⟩)
    rw [pfst_opair, psnd_opair] at h7
    have h8 := (hF' y q _ hy hq (h7 ⟨j, h6⟩)).2
    exact ⟨_, opair_mem_prod.2 ⟨hy, G.mem_P hq⟩, G.chkEmb.inj (h8.symm.trans h5)⟩
  obtain ⟨β, hβ, h2⟩ := hP
  have h3 := hν.1.union_mem (hν.1.union_mem hα hβ) hω
  exact hν.2 _ h3 ((h1.trans (prod_leC (leC_of_subset fun z hz =>
    mem_union.2 (.inl (mem_union.2 (.inl hz)))) (h2.trans (leC_of_subset fun z hz =>
    mem_union.2 (.inl (mem_union.2 (.inr hz))))))).trans
    (square_leC_ord (hν.1.mem h3) fun z hz => mem_union.2 (.inr hz)))

/-- Cardinals `ν ≤ ω` are cardinals in every generic extension. -/
theorem Generic.isCard_chk_of_subset (G : Generic ℙ) (hν : IsCard ν) (h : ν ⊆ omega) :
    IsCard (G.chkEmb ν) := by
  refine (G.chkEmb.isOrd_iff.2 hν.1).isCard_of_subset_omega ?_
  rw [← G.chkEmb.map_omega]; exact G.chkEmb.subset_iff.2 h

end ZFC

end SetModel
