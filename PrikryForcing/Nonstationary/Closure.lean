module

public import PrikryForcing.Nonstationary.Mixing

/-!
# Closure of the tails of an iteration

Each iterand `β` of the iterations considered here has a dense set for the direct extension order
such that decreasing sequences of length less than `β` in this set have lower bounds in it
(`IsClosedIterand`; the set is given by a relation between conditions `p` and names `x`, such as
"`p` forces `x` to be in the set").

* `NSClosed D E`: the sets `E β` are such sets for the iterands of `D`.
* `TailIn E β p`: from the stage `β` on, the values of `p` are in these sets.
* `NSClosed.exists_tailIn`: every condition has a direct extension with this property and with the
  same restriction to `β`.
* `NSClosed.exists_lower`: a decreasing sequence of such conditions with the same restriction to
  `β`, whose length is less than every active stage from `β` on, has a lower bound of the same kind.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} {D E P R S X α β γ δ μ f p q r s u x y a b : V}

section ZF

variable [IsZF V]

/-- A relation `E` between conditions `p` and names `x` that is preserved by extensions of `p`,
dense for the direct extension order of the iterand, and such that decreasing sequences of names in
the relation with `p`, of length less than `β`, have lower bounds in the relation with `p`. An
example is the relation "`p` forces `x ∈ C`" for a name `C` of a dense set with this closure
property. -/
structure IsClosedIterand (β P R S E : V) : Prop where
  /-- The names denote conditions of the iterand. -/
  refl : ∀ p x : V, opair p x ∈ E → opair p (opair x x) ∈ S
  /-- The relation is preserved by extensions. -/
  mono : ∀ p q x : V, opair p x ∈ E → Le P R q p → opair q x ∈ E
  /-- The set is dense. -/
  dense : ∀ p x : V, opair p (opair x x) ∈ S → ∃ y, opair p y ∈ E ∧ opair p (opair y x) ∈ S
  /-- The set is closed. -/
  closed : ∀ p μ f : V, p ∈ P → μ ∈ β → (∀ i, i ∈ μ → opair p (app f i) ∈ E) →
    (∀ i j, j ∈ μ → i ∈ j → opair p (opair (app f j) (app f i)) ∈ S) →
    ∃ y, opair p y ∈ E ∧ ∀ i, i ∈ μ → opair p (opair y (app f i)) ∈ S

/-- The function `E` gives for each active stage of the iteration a dense closed set of the iterand.
-/
def NSClosed (D E : V) : Prop := ∀ β, β ∈ dom D →
  IsClosedIterand β (nsP D β) (nsR D β) (psnd (app D β)) (app E β)

/-- From the stage `β` on, the values of `p` are in the closed sets given by `E`. -/
def TailIn (E β p : V) : Prop :=
  ∀ γ, γ ∈ dom p → γ ∉ β → opair (rst p γ) (app p γ) ∈ app E γ

@[defn] protected theorem DP.tailIn {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => TailIn (f c) (g c) (h c) := by unfold SetModel.TailIn; prove_def

theorem TailIn.mono (h : TailIn E β p) (hβ : β ⊆ γ) : TailIn E γ p := fun δ hδ h1 =>
  h δ hδ fun h2 => h1 (hβ δ h2)

/-- The names that occur in `E` at the stages below `α`. -/
noncomputable def namE (E α : V) : V := bigU α fun β => ran (app E β)

theorem mem_namE : x ∈ namE E α ↔ ∃ β, β ∈ α ∧ ∃ p, opair p x ∈ app E β := by
  rw [namE, mem_bigU]; simp only [mem_ran]

end ZF

section ZFC

variable [IsZFC V]

/-- Let `X` be a subset of the union of the supports of the conditions `t i`, `i ∈ I`, without
elements in `β`. Then `X` is not stationary in any inaccessible `γ ⊆ α`, if for each inaccessible
`γ ⊆ α` above `β` the index set `I` has fewer than `γ` elements or `X` has no element in `γ`. -/
theorem nonstatSupp_iUnion (hβ : IsOrd β) {I t : V}
    (ht : ∀ i, i ∈ I → NonstatSupp α (dom (app t i)))
    (hI : ∀ γ, IsInacc γ → γ ⊆ α → β ∈ γ → SizeLt I γ ∨ ∀ ξ, ξ ∈ X → ξ ∉ γ)
    (hX : ∀ ξ, ξ ∈ X → ξ ∉ β ∧ ∃ i, i ∈ I ∧ ξ ∈ dom (app t i)) : NonstatSupp α X :=
  fun γ hγ hγα => by
    have hγO : IsOrd γ := hγ.1.1.1
    rcases hβ.mem_or_subset hγO with h | h
    · rcases hI γ hγ hγα h with h2 | h2
      · obtain ⟨C, -, h1⟩ := exists_fn
          (R := fun i C => IsClub γ C ∧ ∀ ξ, ξ ∈ C → ξ ∉ dom (app t i)) I
          fun i hi => ht i hi γ hγ hγα
        refine ⟨_, isClub_family hγ.smallCard h2 (C := app C) (by prove_def)
            fun i hi => (h1 i hi).1,
          fun ξ hξ hξX => ?_⟩
        obtain ⟨-, i, hi, h3⟩ := hX ξ hξX
        exact (h1 i hi).2 ξ (((mem_sep).1 hξ).2 i hi) h3
      · exact ⟨γ, isClub_self hγ.smallCard, fun ξ hξ hξX => h2 ξ hξX hξ⟩
    · exact ⟨γ, isClub_self hγ.smallCard, fun ξ hξ hξX => (hX ξ hξX).1 (h ξ hξ)⟩

namespace NSClosed

variable (hD : NSData D) (hE : NSClosed D E)

include hD hE

/-- Every condition `p` has a direct extension with the same restriction to `β` and the same support
whose values from `β` on are in the closed sets. -/
theorem exists_tailIn (hα : IsOrd α) (hβ : IsOrd β) (hp : IsCond D α p) :
    ∃ q, SLe D α q p ∧ rst q β = rst p β ∧ TailIn E β q ∧ dom q = dom p := by
  let X : V := sep (dom p) fun γ => γ ∉ β
  have hX : ∀ γ, γ ∈ X ↔ γ ∈ dom p ∧ γ ∉ β := fun γ => mem_sep
  have hsub : ∀ γ, γ ∈ X → IsOrd γ ∧ β ⊆ γ ∧ γ ⊆ α ∧ γ ∈ dom D ∧ γ ∈ α := fun γ hγ => by
    obtain ⟨h1, h2⟩ := (hX γ).1 hγ
    have h3 := (hp.2.1 γ h1).1
    exact ⟨hα.mem h3, ((hα.mem h3).mem_or_subset hβ).resolve_left h2, hα.1 γ h3,
        (hp.2.1 γ h1).2, h3⟩
  let Φ : V → V → V → Prop := fun γ g y => NLe D γ (splice β p g) (rst p γ) →
    opair (splice β p g) y ∈ app E γ ∧ FS D γ (splice β p g) y (app p γ)
  have step : ∀ γ g, γ ∈ X → IsFn g (X ∩ γ) → (∀ δ, δ ∈ X → δ ∈ γ →
      app g δ ∈ namE E α ∪ upair ∅ ∅ ∧ Φ δ (rst g δ) (app g δ)) →
      ∃ y, y ∈ namE E α ∪ upair ∅ ∅ ∧ Φ γ g y := fun γ g hγ _ _ => by
    by_cases h : NLe D γ (splice β p g) (rst p γ)
    · have hI := hD.iterand γ (hsub γ hγ).2.2.2.1
      obtain ⟨y, h1, h2⟩ := (hE γ (hsub γ hγ).2.2.2.1).dense _ _
        (hI.mono_S _ _ _ _ (hp.2.2.2 γ ((hX γ).1 hγ).1) h)
      exact ⟨y, mem_union.2 (.inl (mem_namE.2 ⟨γ, (hsub γ hγ).2.2.2.2, _, h1⟩)), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, mem_union.2 (.inr (by simp)), fun h' => (h h').elim⟩
  obtain ⟨f, hf, h1⟩ := exists_rec (fun γ hγ => (hsub γ hγ).1) step (by prove_def)
  have hfd : dom f = X := hf.dom_eq
  have hs := hp.1.splice hf.isPFn β
  have hd : dom (splice β p f) = dom p := SetModel.ext fun γ => by
    rw [mem_dom_splice, hfd, hX]; tauto
  have hr : ∀ γ, γ ∈ X → rst (splice β p f) γ = splice β p (rst f γ) := fun γ hγ => by
    refine (hs.rst γ).ext (hp.1.splice (hf.isPFn.rst γ) β) (SetModel.ext fun x => ?_) fun x hx => ?_
    · rw [mem_dom_rst, mem_dom_splice, mem_dom_splice, mem_dom_rst]
      constructor
      · rintro ⟨h | h, h'⟩
        exacts [.inl h, .inr ⟨h.1, h.2, h'⟩]
      · rintro (h | h)
        exacts [⟨.inl h, (hsub γ hγ).2.1 x h.1⟩, ⟨.inr ⟨h.1, h.2.1⟩, h.2.2⟩]
    · have h2 := (mem_dom_rst.1 hx).2
      rw [app_rst h2]
      by_cases h3 : x ∈ β
      · rw [app_splice_of_mem h3, app_splice_of_mem h3]
      · rw [app_splice_of_notMem h3, app_splice_of_notMem h3, app_rst h2]
  have key : ∀ γ, IsOrd γ → γ ⊆ α → SLe D γ (rst (splice β p f) γ) (rst p γ) := fun γ hO => by
    refine IsOrd.induction (P := fun γ => γ ⊆ α → SLe D γ (rst (splice β p f) γ) (rst p γ))
      (fun γ hO ih hγα => ?_) hO
    have h2 : ∀ δ, δ ∈ dom p → δ ∈ γ →
        FS D δ (rst (splice β p f) δ) (app (splice β p f) δ) (app p δ) := fun δ hδ hδγ => by
      by_cases h3 : δ ∈ β
      · rw [app_splice_of_mem h3, hp.1.rst_splice_of_subset hf.isPFn (hβ.1 δ h3)]
        exact hp.2.2.2 δ hδ
      · have h4 : δ ∈ X := (hX δ).2 ⟨hδ, h3⟩
        have h5 := ih δ hδγ (hsub δ h4).2.2.1
        rw [hr δ h4] at h5 ⊢
        rw [app_splice_of_notMem h3]
        exact ((h1 δ h4).2 (hD.sLe_nLe h5)).2
    have h3 : IsCond D γ (rst (splice β p f) γ) := by
      refine isCond_of hO (hs.rst γ) (fun δ hδ => ?_) (hp.2.2.1.mono hγα fun δ hδ => ?_)
        fun δ hδ _ => ?_
      · obtain ⟨h4, h5⟩ := mem_dom_rst.1 hδ
        exact ⟨h5, (hp.2.1 δ (hd ▸ h4)).2⟩
      · exact hd ▸ (mem_dom_rst.1 hδ).1
      · obtain ⟨h4, h5⟩ := mem_dom_rst.1 hδ
        have hI := hD.iterand δ (hp.2.1 δ (hd ▸ h4)).2
        rw [rst_rst (hO.1 δ h5), app_rst h5]
        exact (hI.refl_of_L _ _ _ (hI.L_of_S _ _ _ (h2 δ (hd ▸ h4) h5))).2.1
    refine sLe_iff.2 ⟨h3, hp.rst hγα hO, fun δ hδ => ?_⟩
    obtain ⟨h4, h5⟩ := mem_dom_rst.1 hδ
    rw [rst_rst (hO.1 δ h5), app_rst h5, app_rst h5]
    exact ⟨mem_dom_rst.2 ⟨hd ▸ h4, h5⟩, h2 δ h4 h5⟩
  have h2 := key α hα (Subset.refl α)
  rw [hp.rst_self, hs.rst_eq fun ξ hξ => hp.dom_subset ξ (hd ▸ hξ)] at h2
  refine ⟨_, h2, hp.1.rst_splice_of_subset hf.isPFn (Subset.refl β), fun γ hγ hγβ => ?_, hd⟩
  have h3 : γ ∈ X := (hX γ).2 ⟨hd ▸ hγ, hγβ⟩
  have h4 := key γ (hsub γ h3).1 (hsub γ h3).2.2.1
  rw [hr γ h3] at h4 ⊢
  rw [app_splice_of_notMem hγβ]
  exact ((h1 γ h3).2 (hD.sLe_nLe h4)).1

/-- **Closure of tails.** Let `f i`, `i < μ`, be a decreasing sequence for the direct extension
order of conditions with the same restriction `r` to `β`, whose values from `β` on are in the closed
sets. If `μ` is less than every active stage from `β` on, then the sequence has a lower bound of the
same kind. -/
theorem exists_lower (hα : IsOrd α) (hβ : IsOrd β) (hβα : β ⊆ α) (hr : IsCond D β r) (hμ : IsOrd μ)
    (hf : ∀ i, i ∈ μ → IsCond D α (app f i) ∧ rst (app f i) β = r ∧ TailIn E β (app f i))
    (hdec : ∀ i j, j ∈ μ → i ∈ j → SLe D α (app f j) (app f i))
    (hμD : ∀ γ, γ ∈ dom D → γ ∈ α → γ ∉ β → μ ∈ γ) :
    ∃ q, IsCond D α q ∧ rst q β = r ∧ TailIn E β q ∧ (∀ i, i ∈ μ → SLe D α q (app f i)) ∧
      ∀ γ, γ ∈ dom q → γ ∈ β ∨ ∃ i, i ∈ μ ∧ γ ∈ dom (app f i) := by
  let X : V := sep α fun γ => γ ∉ β ∧ ∃ i, i ∈ μ ∧ γ ∈ dom (app f i)
  have hX : ∀ γ, γ ∈ X ↔ γ ∈ α ∧ γ ∉ β ∧ ∃ i, i ∈ μ ∧ γ ∈ dom (app f i) := fun γ => mem_sep
  have hsub : ∀ γ, γ ∈ X → IsOrd γ ∧ β ⊆ γ ∧ γ ⊆ α ∧ γ ∈ dom D ∧ μ ∈ γ := fun γ hγ => by
    obtain ⟨h1, h2, i, hi, h3⟩ := (hX γ).1 hγ
    have h4 := ((hf i hi).1.2.1 γ h3).2
    exact ⟨hα.mem h1, ((hα.mem h1).mem_or_subset hβ).resolve_left h2, hα.1 γ h1, h4,
      hμD γ h4 h1 h2⟩
  let Φ : V → V → V → Prop := fun γ g y =>
    IsCond D γ (splice β r g) → (∀ i, i ∈ μ → SLe D γ (splice β r g) (rst (app f i) γ)) →
    opair (splice β r g) y ∈ app E γ ∧
      ∀ i, i ∈ μ → γ ∈ dom (app f i) → FS D γ (splice β r g) y (app (app f i) γ)
  have step : ∀ γ g, γ ∈ X → IsFn g (X ∩ γ) → (∀ δ, δ ∈ X → δ ∈ γ →
      app g δ ∈ namE E α ∪ upair ∅ ∅ ∧ Φ δ (rst g δ) (app g δ)) →
      ∃ y, y ∈ namE E α ∪ upair ∅ ∅ ∧ Φ γ g y := fun γ g hγ _ _ => by
    classical
    by_cases h : IsCond D γ (splice β r g) ∧
      ∀ i, i ∈ μ → SLe D γ (splice β r g) (rst (app f i) γ)
    swap
    · exact ⟨∅, mem_union.2 (.inr (by simp)), fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
    obtain ⟨h0, h⟩ := h
    obtain ⟨hγO, hβγ, hγα, hγD, hμγ⟩ := hsub γ hγ
    obtain ⟨hγα', hγβ, i₀, hi₀, hγi⟩ := (hX γ).1 hγ
    have hI := hD.iterand γ hγD
    have hC := hE γ hγD
    -- from `i₀` on, `γ` is in the support
    have h1 : ∀ i, i ∈ μ → i ∉ i₀ → γ ∈ dom (app f i) := fun i hi h2 => by
      rcases (hμ.mem hi).trichotomy (hμ.mem hi₀) with h3 | rfl | h3
      · exact (h2 h3).elim
      · exact hγi
      · exact ((sLe_iff.1 (hdec i₀ i hi h3)).2.2 γ hγi).1
    let F : V → V := fun i => if i ∈ i₀ then app (app f i₀) γ else app (app f i) γ
    have hFd : DT fun c : Fin 1 → V => F (c 0) := by simp only [F]; prove_def
    have hF : ∀ i, i ∈ μ → ∃ k, k ∈ μ ∧ γ ∈ dom (app f k) ∧ F i = app (app f k) γ ∧
        (i ∈ i₀ → k = i₀) ∧ (i ∉ i₀ → k = i) := fun i hi => by
      by_cases h2 : i ∈ i₀
      · exact ⟨i₀, hi₀, hγi, ite_eq_left h2, fun _ => rfl, fun h => (h h2).elim⟩
      · exact ⟨i, hi, h1 i hi h2, ite_eq_right h2, fun h => (h2 h).elim, fun _ => rfl⟩
    have hFS : ∀ i j, i ∈ μ → j ∈ μ → i ∈ j → γ ∈ dom (app f i) →
        FS D γ (splice β r g) (app (app f j) γ) (app (app f i) γ) := fun i j _ hj hij hγ' =>
      hI.mono_S _ _ _ _ ((sLe_iff.1 (hdec i j hj hij)).2.2 γ hγ').2 (hD.sLe_nLe (h j hj))
    have hrefl : ∀ i, i ∈ μ → γ ∈ dom (app f i) →
        FS D γ (splice β r g) (app (app f i) γ) (app (app f i) γ) := fun i hi hγ' =>
      hI.mono_S _ _ _ _ ((hf i hi).1.2.2.2 γ hγ') (hD.sLe_nLe (h i hi))
    obtain ⟨y, h3, h4⟩ := hC.closed (splice β r g) μ (lam μ F) (mem_nsP.2 h0) hμγ (fun i hi => by
        rw [app_lam hi hFd]
        obtain ⟨k, hk, hγk, e, -⟩ := hF i hi
        rw [e]
        exact hC.mono _ _ _ ((hf k hk).2.2 γ hγk hγβ) (hD.sLe_nLe (h k hk)))
      fun i j hj hij => by
        have hi := hμ.trans hij hj
        rw [app_lam hi hFd, app_lam hj hFd]
        obtain ⟨k, hk, hγk, e, h5, h6⟩ := hF i hi
        obtain ⟨l, hl, hγl, e', h7, h8⟩ := hF j hj
        rw [e, e']
        by_cases h9 : j ∈ i₀
        · rw [h7 h9, h5 ((hμ.mem hi₀).trans hij h9)]
          exact hrefl i₀ hi₀ hγi
        · rw [h8 h9]
          by_cases h10 : i ∈ i₀
          · rw [h5 h10]
            rcases (hμ.mem hj).trichotomy (hμ.mem hi₀) with h11 | rfl | h11
            exacts [(h9 h11).elim, hrefl j hj hγi, hFS i₀ j hi₀ hj h11 hγi]
          · rw [h6 h10]
            exact hFS i j hi hj hij (h1 i hi h10)
    refine ⟨y, mem_union.2 (.inl (mem_namE.2 ⟨γ, hγα', _, h3⟩)),
        fun _ _ => ⟨h3, fun i hi hγ' => ?_⟩⟩
    have h5 := h4 i hi
    rw [app_lam hi hFd] at h5
    by_cases h6 : i ∈ i₀
    · have h7 : F i = app (app f i₀) γ := ite_eq_left h6
      rw [h7] at h5
      exact hI.trans_S _ _ _ _ h5 (hFS i i₀ hi hi₀ h6 hγ')
    · have h7 : F i = app (app f i) γ := ite_eq_right h6
      rwa [h7] at h5
  obtain ⟨g, hg, h1⟩ := exists_rec (fun γ hγ => (hsub γ hγ).1) step (by prove_def)
  have hgd : dom g = X := hg.dom_eq
  have hs := hr.1.splice hg.isPFn β
  have hd : ∀ γ, γ ∈ dom (splice β r g) ↔ γ ∈ dom r ∨ γ ∈ X := fun γ => by
    rw [mem_dom_splice, hgd]
    exact ⟨fun h => h.imp And.right And.right, fun h => h.imp (fun h => ⟨hr.dom_subset γ h, h⟩)
      fun h => ⟨((hX γ).1 h).2.1, h⟩⟩
  have hrs : ∀ γ, γ ∈ X → rst (splice β r g) γ = splice β r (rst g γ) := fun γ hγ => by
    rw [hr.1.rst_splice hg.isPFn, hr.1.rst_eq fun ξ hξ => (hsub γ hγ).2.1 ξ (hr.dom_subset ξ hξ)]
  have hns : NonstatSupp α (dom (splice β r g)) := by
    refine hr.2.2.1.union hβ (nonstatSupp_iUnion (X := X) (I := μ) (t := f) hβ
      (fun i hi => (hf i hi).1.2.2.1) (fun γ hγ _ _ => ?_) fun ξ hξ => ((hX ξ).1 hξ).2)
          fun ξ hξ => ?_
    · by_cases h : μ ∈ γ
      · exact .inl ⟨μ, h, .refl μ⟩
      · exact .inr fun ξ hξ hξγ => h (hγ.1.1.1.trans (hsub ξ hξ).2.2.2.2 hξγ)
    · exact ((hd ξ).1 hξ).imp (fun h => ⟨hr.dom_subset ξ h, h⟩) fun h => ⟨((hX ξ).1 h).2.1, h⟩
  have hdD : ∀ γ, γ ∈ dom (splice β r g) → γ ∈ α ∧ γ ∈ dom D := fun γ hγ => by
    rcases (hd γ).1 hγ with h | h
    exacts [⟨hβα γ (hr.dom_subset γ h), (hr.2.1 γ h).2⟩, ⟨((hX γ).1 h).1, (hsub γ h).2.2.2.1⟩]
  have hri : ∀ i γ, i ∈ μ → γ ∈ β → (γ ∈ dom (app f i) ↔ γ ∈ dom r) ∧
      app (app f i) γ = app r γ := fun i γ hi hγ => by
    have h2 := (hf i hi).2.1
    exact ⟨by rw [← h2, mem_dom_rst]; exact (and_iff_left hγ).symm, by rw [← h2, app_rst hγ]⟩
  have key : ∀ γ, IsOrd γ → γ ⊆ α → IsCond D γ (rst (splice β r g) γ) ∧
      ∀ i, i ∈ μ → SLe D γ (rst (splice β r g) γ) (rst (app f i) γ) := fun γ hO => by
    refine IsOrd.induction (P := fun γ => γ ⊆ α → IsCond D γ (rst (splice β r g) γ) ∧
      ∀ i, i ∈ μ → SLe D γ (rst (splice β r g) γ) (rst (app f i) γ)) (fun γ hO ih hγα => ?_) hO
    have h2 : ∀ δ, δ ∈ X → δ ∈ γ → opair (rst (splice β r g) δ) (app (splice β r g) δ) ∈ app E δ ∧
        ∀ i, i ∈ μ → δ ∈ dom (app f i) →
          FS D δ (rst (splice β r g) δ) (app (splice β r g) δ) (app (app f i) δ) :=
      fun δ hδ hδγ => by
        have h5 := ih δ hδγ (hsub δ hδ).2.2.1
        rw [hrs δ hδ] at h5 ⊢
        rw [app_splice_of_notMem ((hX δ).1 hδ).2.1]
        exact (h1 δ hδ).2 h5.1 h5.2
    have h3 : IsCond D γ (rst (splice β r g) γ) := by
      refine isCond_of hO (hs.rst γ) (fun δ hδ => ?_) (hns.mono hγα fun δ hδ =>
        (mem_dom_rst.1 hδ).1) fun δ hδ _ => ?_
      · obtain ⟨h4, h5⟩ := mem_dom_rst.1 hδ
        exact ⟨h5, (hdD δ h4).2⟩
      · obtain ⟨h4, h5⟩ := mem_dom_rst.1 hδ
        rw [rst_rst (hO.1 δ h5), app_rst h5]
        rcases (hd δ).1 h4 with h | h
        · have h6 := hr.dom_subset δ h
          rw [app_splice_of_mem h6, hr.1.rst_splice_of_subset hg.isPFn (hβ.1 δ h6)]
          exact hr.2.2.2 δ h
        · exact (hE δ (hsub δ h).2.2.2.1).refl _ _ (h2 δ h h5).1
    refine ⟨h3, fun i hi => sLe_iff.2 ⟨h3, (hf i hi).1.rst hγα hO, fun δ hδ => ?_⟩⟩
    obtain ⟨h4, h5⟩ := mem_dom_rst.1 hδ
    rw [rst_rst (hO.1 δ h5), app_rst h5, app_rst h5, mem_dom_rst, hd]
    by_cases h6 : δ ∈ β
    · obtain ⟨h7, h8⟩ := hri i δ hi h6
      refine ⟨⟨.inl (h7.1 h4), h5⟩, ?_⟩
      rw [app_splice_of_mem h6, hr.1.rst_splice_of_subset hg.isPFn (hβ.1 δ h6), h8]
      exact hr.2.2.2 δ (h7.1 h4)
    · have h7 : δ ∈ X := (hX δ).2 ⟨((hf i hi).1.2.1 δ h4).1, h6, i, hi, h4⟩
      exact ⟨⟨.inr h7, h5⟩, (h2 δ h7 h5).2 i hi h4⟩
  have h2 := key α hα (Subset.refl α)
  rw [hs.rst_eq fun ξ hξ => (hdD ξ hξ).1] at h2
  refine ⟨_, h2.1, NSData.rst_splice_self hr hg.isPFn, fun γ hγ hγβ => ?_,
      fun i hi => ?_, fun γ hγ => ?_⟩
  · have h3 : γ ∈ X := ((hd γ).1 hγ).resolve_left fun h => hγβ (hr.dom_subset γ h)
    have h4 := key γ (hsub γ h3).1 (hsub γ h3).2.2.1
    rw [hrs γ h3] at h4 ⊢
    rw [app_splice_of_notMem hγβ]
    exact ((h1 γ h3).2 h4.1 h4.2).1
  · have := h2.2 i hi
    rwa [(hf i hi).1.rst_self] at this
  · exact ((hd γ).1 hγ).imp (hr.dom_subset γ) fun h => ((hX γ).1 h).2.2

end NSClosed

end ZFC

end SetModel
