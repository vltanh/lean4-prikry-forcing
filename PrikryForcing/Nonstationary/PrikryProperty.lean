module

public import PrikryForcing.Nonstationary.Mixing

/-!
# The Prikry property of iterations with nonstationary support

If the iterands of an iteration with nonstationary support are forced to have the Prikry property,
then so does the iteration (`NSData.prikryProp`). In terms of the forcing language: every condition
has a direct extension that decides a given sentence (`NSData.exists_decides`).

Let `K` be an open set of conditions of `P_α` that is determined by dense subsets of the iterations
`P_{β + 1}`, and `p` a condition without a direct extension in `K`. By recursion on the support of `p` one chooses direct extensions
`p* β ≤* p β` such that no extension of `p* ↾ β` has a tail that is a direct extension of the tail of
`p` and leads into `K`. At `β + 1` the Prikry property of the iterand at `β` applies. At a limit
stage `β` an extension of `p* ↾ β` is a direct extension from some stage below `β` on. For `β = α` no
extension of `p*` is in `K` (`NSData.exists_avoid`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} {D K α β γ δ p q r s u w x y z a b : V}

section ZF

variable [IsZF V]

/-! ### The Prikry property of an iterand -/

/-- The iterand with the forcing relations `L` and `S` has the Prikry property: for a name `E` of an
open set, each name `x` of a condition has a direct extension `y` such that `E` is dense below `y`,
whenever some element of `E` extends `y`. -/
def IterandPrikry (P R L S : V) : Prop :=
  ∀ E : V, (∀ q q' x y : V, opair q x ∈ E → Le P R q' q → opair q' (opair y x) ∈ L → opair q' y ∈ E) →
    ∀ p x : V, opair p (opair x x) ∈ S → ∃ y : V, opair p (opair y x) ∈ S ∧
      ∀ q z : V, opair q z ∈ E → Le P R q p → opair q (opair z y) ∈ L →
        ∀ q' z' : V, Le P R q' q → opair q' (opair z' y) ∈ L →
          ∃ r w : V, Le P R r q' ∧ opair r (opair w z') ∈ L ∧ opair r w ∈ E

@[defn] protected theorem DP.iterandPrikry {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => IterandPrikry (f c) (g c) (h c) (k c) := by
  unfold SetModel.IterandPrikry; prove_def

/-! ### Conditions with one more value -/

theorem app_ext1_mem (hp : IsCond D β p) : app (ext1 p β y) β = y ∧
    rst (ext1 p β y) β = p := by
  have h : β ∉ dom p := fun h => mem_irrefl β (hp.2.1 β h).1
  exact ⟨hp.1.app_ext1_self h, by rw [hp.1.rst_ext1 h (mem_irrefl β), hp.rst_self]⟩

theorem isCond_ext1 (hβ : IsOrd β) (hp : IsCond D β p) (hd : β ∈ dom D) (hy : FS D β p y y) :
    IsCond D (succ β) (ext1 p β y) := by
  have h : β ∉ dom p := fun h => mem_irrefl β (hp.2.1 β h).1
  refine isCond_of hβ.succ (hp.1.ext1 h) (fun γ hγ => ?_) (fun γ hγ hγβ => ?_) fun γ hγ _ => ?_
  · rcases mem_dom_ext1.1 hγ with h1 | rfl
    exacts [⟨mem_succ.2 (.inl (hp.2.1 γ h1).1), (hp.2.1 γ h1).2⟩, ⟨mem_succ.2 (.inr rfl), hd⟩]
  · have h1 : γ ⊆ β := fun ξ hξ => (mem_succ.1 (hγβ ξ hξ)).resolve_right fun h2 => by
      have := hγβ _ (hγ.1.1.2.2 ξ hξ)
      rw [h2] at this
      exact mem_irrefl _ this
    obtain ⟨C, hC, h2⟩ := hp.2.2.1 γ hγ h1
    refine ⟨C, hC, fun ξ hξ h3 => ?_⟩
    rcases mem_dom_ext1.1 h3 with h4 | rfl
    exacts [h2 ξ hξ h4, mem_irrefl ξ (h1 ξ (hC.1 ξ hξ))]
  · rcases mem_dom_ext1.1 hγ with h1 | rfl
    · have h2 : γ ∈ β := (hp.2.1 γ h1).1
      rw [hp.1.rst_ext1 h fun h3 => mem_asymm h3 h2, hp.1.app_ext1 h h1]
      exact hp.2.2.2 γ h1
    · rw [(app_ext1_mem hp).1, (app_ext1_mem hp).2]; exact hy

theorem eq_ext1 (hw : IsCond D (succ β) w) (h : β ∈ dom w) : w = ext1 (rst w β) β (app w β) := by
  have h1 : β ∉ dom (rst w β) := fun h => mem_irrefl β (mem_dom_rst.1 h).2
  refine hw.1.ext ((hw.1.rst β).ext1 h1) (SetModel.ext fun x => ?_) fun x hx => ?_
  · rw [mem_dom_ext1, mem_dom_rst]
    refine ⟨fun hx => ?_, fun hx => hx.elim And.left fun h2 => h2 ▸ h⟩
    exact (mem_succ.1 (hw.2.1 x hx).1).imp (fun h2 => ⟨hx, h2⟩) id
  · rcases mem_succ.1 (hw.2.1 x hx).1 with h2 | rfl
    · rw [(hw.1.rst β).app_ext1 h1 (mem_dom_rst.2 ⟨hx, h2⟩), app_rst h2]
    · rw [(hw.1.rst x).app_ext1_self h1]

namespace NSData

variable (hD : NSData D)

include hD

theorem nLe_ext1 (hβ : IsOrd β) (hd : β ∈ dom D) (h : NLe D β p q) (hy : FL D β p x y)
    (hq : FS D β q y y) : NLe D (succ β) (ext1 p β x) (ext1 q β y) := by
  have hI := hD.iterand β hd
  have h1 : β ∉ dom p := fun h' => mem_irrefl β (h.left.2.1 β h').1
  have h2 : β ∉ dom q := fun h' => mem_irrefl β (h.right.2.1 β h').1
  obtain ⟨h3, h4, h5, b, hb, h6⟩ := nLe_iff.1 h
  have h7 : ∀ γ, γ ∈ dom q → rst (ext1 p β x) γ = rst p γ ∧ app (ext1 p β x) γ = app p γ ∧
      app (ext1 q β y) γ = app q γ := fun γ hγ =>
    ⟨h3.1.rst_ext1 h1 fun h' => mem_asymm h' (h4.2.1 γ hγ).1, h3.1.app_ext1 h1 (h5 γ hγ).1,
      h4.1.app_ext1 h2 hγ⟩
  refine nLe_iff.2 ⟨isCond_ext1 hβ h3 hd (hI.refl_of_L _ _ _ hy).2.1, isCond_ext1 hβ h4 hd hq,
    fun γ hγ => ?_, b ∪ upair β β, insert_mem_fins (fins_mono (fun z hz =>
      mem_dom_ext1.2 (.inl hz)) _ hb) (mem_dom_ext1.2 (.inr rfl)), fun γ hγ hγb => ?_⟩
  · rcases mem_dom_ext1.1 hγ with h8 | rfl
    · obtain ⟨e1, e2, e3⟩ := h7 γ h8
      rw [e1, e2, e3]
      exact ⟨mem_dom_ext1.2 (.inl (h5 γ h8).1), (h5 γ h8).2⟩
    · rw [(app_ext1_mem h3).1, (app_ext1_mem h3).2, (app_ext1_mem h4).1]
      exact ⟨mem_dom_ext1.2 (.inr rfl), hy⟩
  · rcases mem_dom_ext1.1 hγ with h8 | rfl
    · obtain ⟨e1, e2, e3⟩ := h7 γ h8
      rw [e1, e2, e3]
      exact h6 γ h8 fun h => hγb (mem_union.2 (.inl h))
    · exact (hγb (mem_union.2 (.inr (by simp)))).elim

/-- The relation of tails is transitive. -/
theorem tailLe_trans (hα : IsOrd α) (h : TailLe D β p q) (h' : TailLe D β q r) (hpq : NLe D α p q)
    (hr : IsCond D α r) : TailLe D β p r := fun γ hγ hγβ => by
  obtain ⟨h1, h2⟩ := h' γ hγ hγβ
  obtain ⟨h3, h4⟩ := h γ h1 hγβ
  have hI := hD.iterand γ (hr.2.1 γ hγ).2
  exact ⟨h3, hI.trans_S _ _ _ _ h4 (hI.mono_S _ _ _ _ h2
    (hpq.rst (hα.1 γ (hr.2.1 γ hγ).1) (hα.mem (hr.2.1 γ hγ).1)))⟩

end NSData

/-- Some tail that is a direct extension of the tail of `p` leads from `w ∈ P_β` into `K`. -/
def Leads (D α K p β w : V) : Prop :=
  ∃ q, q ∈ K ∧ IsCond D α q ∧ rst q β = w ∧ TailLe D β q p

@[defn] protected theorem DP.leads {f g h k l m : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) (hm : DT m) :
    DP fun c => Leads (f c) (g c) (h c) (k c) (l c) (m c) := by
  unfold SetModel.Leads; prove_def

/-- A finite subset of a limit ordinal is bounded. -/
theorem IsLim.exists_bound_fins (hβ : IsLim β) (hb : b ∈ fins β) :
    ∃ γ, γ ∈ β ∧ ∀ ξ, ξ ∈ b → ξ ∈ γ := by
  refine fins_induction (X := β) (P := fun b => ∃ γ, γ ∈ β ∧ ∀ ξ, ξ ∈ b → ξ ∈ γ) ?_
    (fun s x _ hx ⟨γ, hγ, h⟩ => ?_) hb
  · obtain ⟨γ, hγ⟩ := hβ.2.1
    exact ⟨γ, hγ, fun ξ hξ => (notMem_empty ξ hξ).elim⟩
  · have h1 := hβ.1.union_mem hγ (hβ.2.2 x hx)
    refine ⟨γ ∪ succ x, h1, fun ξ hξ => ?_⟩
    rcases mem_union.1 hξ with h2 | h2
    · exact mem_union.2 (.inl (h ξ h2))
    · rw [mem_upair, or_self] at h2
      exact mem_union.2 (.inr (mem_succ.2 (.inr h2)))

end ZF

section ZFC

variable [IsZFC V]

namespace NSData

variable (hD : NSData D)

include hD

/-- Let `K` be an open set of conditions that is determined by dense subsets of `P_{β + 1}`, for all
`β` in the support of the condition `p`, and assume that `p` has no direct extension in `K`. Then `p`
has a direct extension without extensions in `K`. -/
theorem exists_avoid (hα : IsOrd α)
    (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    (hK : IsOpen (nsP D α) (nsR D α) K) (hKs : K ⊆ nsP D α)
    (hK' : ∀ β q, β ∈ dom p → IsCond D α q → (∀ u, NLe D (succ β) u (rst q (succ β)) →
      ∃ u', NLe D (succ β) u' u ∧ splice (succ β) u' q ∈ K) → q ∈ K)
    (hp : IsCond D α p) (h : ∀ q, SLe D α q p → q ∉ K) :
    ∃ q, SLe D α q p ∧ ∀ r, NLe D α r q → r ∉ K := by
  let Inv : V → V → Prop := fun β g => SLe D β g (rst p β) ∧ ∀ w, NLe D β w g → ¬ Leads D α K p β w
  let Φ : V → V → V → Prop := fun β g y => Inv β g → FS D β g y (app p β) ∧
    ∀ w, NLe D (succ β) w (ext1 g β y) → ¬ Leads D α K p (succ β) w
  have hsub : ∀ {β}, β ∈ dom p → β ∈ α ∧ IsOrd β ∧ β ⊆ α ∧ succ β ⊆ α ∧ β ∈ dom D := fun {β} hβ =>
    have h1 := (hp.2.1 β hβ).1
    ⟨h1, hα.mem h1, hα.1 β h1, fun ξ hξ => (mem_succ.1 hξ).elim (fun h => hα.trans h h1)
      fun h => h ▸ h1, (hp.2.1 β hβ).2⟩
  have step : ∀ β g, β ∈ dom p → IsFn g (dom p ∩ β) → (∀ γ, γ ∈ dom p → γ ∈ β →
      app g γ ∈ bigU α (fun δ => nam D δ) ∧ Φ γ (rst g γ) (app g γ)) →
      ∃ y, y ∈ bigU α (fun δ => nam D δ) ∧ Φ β g y := fun β g hβ _ _ => by
    obtain ⟨hβα, hβO, hβs, hβs', hβD⟩ := hsub hβ
    have hI := hD.iterand β hβD
    have hpβ := hp.2.2.2 β hβ
    by_cases hInv : Inv β g
    swap
    · exact ⟨app p β, (mem_bigU).2 ⟨β, hβα, mem_nam.2 ⟨_, _, hpβ⟩⟩, fun h => (hInv h).elim⟩
    obtain ⟨h1, h2⟩ := hInv
    have hg := h1.left
    -- extensions of a condition that leads into `K` lead into `K`
    have hop : ∀ w w', Leads D α K p (succ β) w → NLe D (succ β) w' w →
        Leads D α K p (succ β) w' := by
      rintro w w' ⟨q, hq, hq', rfl, h3⟩ h4
      have h5 := hD.splice_nLe hα hβO.succ hβs' hq' h4
      exact ⟨splice (succ β) w' q, hK _ _ hq h5, NLe.left h5, rst_splice_self h4.left hq'.1,
        hD.tailLe_trans hα (hD.tailLe_splice hα hβO.succ hβs' hq' h4) h3 h5 hp⟩
    let E : V := sep (prod (nsP D β) (nam D β)) fun z =>
      FS D β (pfst z) (psnd z) (psnd z) ∧ Leads D α K p (succ β) (ext1 (pfst z) β (psnd z))
    have hE : ∀ q x, opair q x ∈ E ↔ FS D β q x x ∧ Leads D α K p (succ β) (ext1 q β x) :=
      fun q x => by
        rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
        exact and_iff_right_of_imp fun h => ⟨(hI.refl_of_L _ _ _ (hI.L_of_S _ _ _ h.1)).1,
          mem_nam.2 ⟨_, _, h.1⟩⟩
    obtain ⟨y, h3, h4⟩ := hQ β hβα hβD E (fun q q' x y hx hq hy => by
      obtain ⟨h5, h6⟩ := (hE q x).1 hx
      exact (hE q' y).2 ⟨(hI.refl_of_L _ _ _ hy).2.1, hop _ _ h6 (hD.nLe_ext1 hβO hβD hq hy h5)⟩)
      g (app p β) (hI.mono_S _ _ _ _ hpβ (hD.sLe_nLe h1))
    have hyy : FS D β g y y := (hI.refl_of_L _ _ _ (hI.L_of_S _ _ _ h3)).2.1
    refine ⟨y, (mem_bigU).2 ⟨β, hβα, mem_nam.2 ⟨_, _, h3⟩⟩, fun _ => ⟨h3, fun w hw hl => ?_⟩⟩
    -- the condition `w` with the value `y` at `β` leads into `K`
    obtain ⟨hw1, hw2, hw3, -⟩ := nLe_iff.1 hw
    have h5 := hw3 β (mem_dom_ext1.2 (.inr rfl))
    rw [(app_ext1_mem hg).1] at h5
    have h6 : NLe D β (rst w β) g := by
      have := hw.rst (fun ξ hξ => mem_succ.2 (.inl hξ)) hβO
      rwa [(app_ext1_mem hg).2] at this
    have hwE : opair (rst w β) (app w β) ∈ E := by
      refine (hE _ _).2 ⟨hw1.2.2.2 β h5.1, ?_⟩
      rwa [← eq_ext1 hw1 h5.1]
    have h7 := h4 _ _ hwE h6 h5.2
    have hyw : FS D β (rst w β) y y := hI.mono_S _ _ _ _ hyy h6
    have hr := isCond_ext1 hβO h6.left hβD hyw
    have hKt : ∀ t q, t ∈ K → IsCond D α q → NLe D (succ β) (rst q (succ β)) (rst t (succ β)) →
        TailLe D (succ β) q t → q ∈ K := fun t q ht hq h8 h9 =>
      hK t q ht (hD.nLe_of hβO.succ hq (mem_nsP.1 (hKs t ht)) h8 h9)
    obtain ⟨q, hq, hq1, hq2, hq3⟩ := hD.exists_tail hα hβO.succ hβs' hp hr hKt (hK' β · hβ)
        fun r' hr' => by
      obtain ⟨h8, -, h9, -⟩ := nLe_iff.1 hr'
      have h10 := h9 β (mem_dom_ext1.2 (.inr rfl))
      rw [(app_ext1_mem h6.left).1] at h10
      have h11 : NLe D β (rst r' β) (rst w β) := by
        have := hr'.rst (fun ξ hξ => mem_succ.2 (.inl hξ)) hβO
        rwa [(app_ext1_mem h6.left).2] at this
      obtain ⟨s, z, h12, h13, h14⟩ := h7 _ _ h11 h10.2
      obtain ⟨t, ht, ht1, ht2, ht3⟩ := ((hE s z).1 h14).2
      refine ⟨t, ht, ht1, ?_, ht3⟩
      rw [ht2, eq_ext1 h8 h10.1]
      exact hD.nLe_ext1 hβO hβD h12 h13 (h8.2.2.2 β h10.1)
    refine h2 (rst w β) h6 ⟨q, hq, hq1, ?_, fun γ hγ hγβ => ?_⟩
    · have := congrArg (fun z => rst z β) hq2
      simp only [(app_ext1_mem h6.left).2] at this
      rwa [rst_rst fun ξ hξ => mem_succ.2 (.inl hξ)] at this
    · by_cases h8 : γ = β
      · subst h8
        have h9 : rst q γ = rst w γ := by
          have := congrArg (fun z => rst z γ) hq2
          simp only [(app_ext1_mem h6.left).2] at this
          rwa [rst_rst fun ξ hξ => mem_succ.2 (.inl hξ)] at this
        have h10 : γ ∈ succ γ := mem_succ.2 (.inr rfl)
        have h11 : app q γ = y := by
          have := congrArg (fun z => app z γ) hq2
          simp only [(app_ext1_mem h6.left).1] at this
          rwa [app_rst h10] at this
        have h12 : γ ∈ dom q := by
          have : γ ∈ dom (rst q (succ γ)) := by rw [hq2]; exact mem_dom_ext1.2 (.inr rfl)
          exact (mem_dom_rst.1 this).1
        exact ⟨h12, by rw [h9, h11]; exact hI.mono_S _ _ _ _ h3 h6⟩
      · exact hq3 γ hγ fun h9 => (mem_succ.1 h9).elim hγβ h8
  obtain ⟨f, hf, h1⟩ := exists_rec (fun β hβ => (hsub hβ).2.1) step (by prove_def)
  have hfd : dom f = dom p := hf.dom_eq
  have hfp := hf.isPFn
  have key : ∀ β, IsOrd β → β ⊆ α → Inv β (rst f β) := fun β hO => by
    refine IsOrd.induction (P := fun β => β ⊆ α → Inv β (rst f β)) (fun β hO ih hβα => ?_) hO
    have h2 : ∀ γ, γ ∈ dom p → γ ∈ β → FS D γ (rst f γ) (app f γ) (app p γ) := fun γ hγ hγβ =>
      ((h1 γ hγ).2 (ih γ hγβ (hsub hγ).2.2.1)).1
    have h3 : IsCond D β (rst f β) := by
      refine isCond_of hO (hfp.rst β) (fun γ hγ => ?_) ((hp.2.2.1).mono hβα fun γ hγ => ?_)
        fun γ hγ _ => ?_
      · obtain ⟨h4, h5⟩ := mem_dom_rst.1 hγ
        exact ⟨h5, (hp.2.1 γ (hfd ▸ h4)).2⟩
      · exact hfd ▸ (mem_dom_rst.1 hγ).1
      · obtain ⟨h4, h5⟩ := mem_dom_rst.1 hγ
        have hI := hD.iterand γ (hp.2.1 γ (hfd ▸ h4)).2
        rw [rst_rst (hO.1 γ h5), app_rst h5]
        exact (hI.refl_of_L _ _ _ (hI.L_of_S _ _ _ (h2 γ (hfd ▸ h4) h5))).2.1
    refine ⟨sLe_iff.2 ⟨h3, hp.rst hβα hO, fun γ hγ => ?_⟩, fun w hw => ?_⟩
    · obtain ⟨h4, h5⟩ := mem_dom_rst.1 hγ
      rw [rst_rst (hO.1 γ h5), app_rst h5, app_rst h5]
      exact ⟨mem_dom_rst.2 ⟨hfd ▸ h4, h5⟩, h2 γ h4 h5⟩
    rintro ⟨q, hq, hq1, hq2, hq3⟩
    rcases IsOrd.cases hO with rfl | ⟨γ, hγ, rfl⟩ | hl
    · refine h q (NSData.sLe_of hO hq1 hp ?_ hq3) hq
      rw [rst_empty, rst_empty]; exact sLe_refl isCond_empty
    · have hγs : γ ∈ succ γ := mem_succ.2 (.inr rfl)
      have hγs' : γ ⊆ succ γ := fun ξ hξ => mem_succ.2 (.inl hξ)
      have hγα : γ ⊆ α := Subset.trans hγs' hβα
      have h4 := ih γ hγs hγα
      by_cases hγp : γ ∈ dom p
      · refine ((h1 γ hγp).2 h4).2 w ?_ ⟨q, hq, hq1, hq2, hq3⟩
        have h5 := eq_ext1 h3 (mem_dom_rst.2 ⟨hfd ▸ hγp, hγs⟩)
        rw [rst_rst hγs', app_rst hγs] at h5
        rwa [← h5]
      · refine h4.2 (rst w γ) ?_ ⟨q, hq, hq1, ?_, fun δ hδ hδγ => hq3 δ hδ fun h5 => ?_⟩
        · have := hw.rst hγs' hγ
          rwa [rst_rst hγs'] at this
        · rw [← hq2, rst_rst hγs']
        · rcases mem_succ.1 h5 with h6 | rfl
          exacts [hδγ h6, hγp hδ]
    · obtain ⟨-, -, h4, b, hb, h5⟩ := nLe_iff.1 hw
      obtain ⟨γ, hγ, h6⟩ := hl.exists_bound_fins (mem_fins_of_subset hb fun z hz =>
        (mem_dom_rst.1 (fins_subset hb z hz)).2)
      have hγs := hO.1 γ hγ
      refine (ih γ hγ (Subset.trans hγs hβα)).2 (rst w γ) ?_ ⟨q, hq, hq1, ?_, fun δ hδ hδγ => ?_⟩
      · have := hw.rst hγs (hO.mem hγ)
        rwa [rst_rst hγs] at this
      · rw [← hq2, rst_rst hγs]
      · by_cases hδβ : δ ∈ β
        · have h7 : δ ∈ dom (rst f β) := mem_dom_rst.2 ⟨hfd ▸ hδ, hδβ⟩
          have h8 := h5 δ h7 fun h => hδγ (h6 δ h)
          have hI := hD.iterand δ (hp.2.1 δ hδ).2
          have h9 : rst q δ = rst w δ := by rw [← hq2, rst_rst (hO.1 δ hδβ)]
          have h10 : app q δ = app w δ := by rw [← hq2, app_rst hδβ]
          have h11 : NLe D δ (rst w δ) (rst f δ) := by
            have := hw.rst (hO.1 δ hδβ) (hO.mem hδβ)
            rwa [rst_rst (hO.1 δ hδβ)] at this
          have h12 := (h4 δ h7).1
          rw [← hq2] at h12
          refine ⟨(mem_dom_rst.1 h12).1, ?_⟩
          rw [h9, h10]
          rw [app_rst hδβ] at h8
          exact hI.trans_S _ _ _ _ h8 (hI.mono_S _ _ _ _ (h2 δ hδ hδβ) h11)
        · exact hq3 δ hδ hδβ
  have h2 := key α hα (Subset.refl α)
  have h3 : rst f α = f := hfp.rst_eq fun ξ hξ => hp.dom_subset ξ (hfd ▸ hξ)
  rw [h3] at h2
  refine ⟨f, by have := h2.1; rwa [hp.rst_self] at this, fun r hr hrK => h2.2 r hr
    ⟨r, hrK, NLe.left hr, (NLe.left hr).rst_self, fun γ hγ h4 => (h4 (hp.dom_subset γ hγ)).elim⟩⟩

/-- **The Prikry property of iterations with nonstationary support.** -/
theorem prikryProp (hα : IsOrd α) (hQ : ∀ β, β ∈ α → β ∈ dom D →
    IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β))) :
    PrikryProp (nsP D α) (nsR D α) (nsS D α) := fun W hW p hp => by
  have hP := hD.isPoset hα
  let K : V := sep (nsP D α) fun q => DenseBelow (nsP D α) (nsR D α) W q
  have hK : ∀ q, q ∈ K ↔ q ∈ nsP D α ∧ DenseBelow (nsP D α) (nsR D α) W q := fun q => mem_sep
  by_cases h : ∃ q, SLe D α q p ∧ q ∈ K
  · obtain ⟨q, hq, h1⟩ := h
    exact ⟨q, hq, .inr ((hK q).1 h1).2⟩
  · push Not at h
    have hKo : ∀ q r, q ∈ K → NLe D α r q → r ∈ K := fun q r hq hr =>
      (hK r).2 ⟨hr.1, fun s hs => ((hK q).1 hq).2 s (hP.trans hs hr)⟩
    obtain ⟨q, hq, h1⟩ := hD.exists_avoid hα hQ (K := K) hKo (fun q hq => ((hK q).1 hq).1)
      (fun β q hβ hq h1 => (hK q).2 ⟨mem_nsP.2 hq, fun r hr => by
        have hβα := ((mem_nsP.1 hp).2.1 β hβ).1
        have hβO := (hα.mem hβα).succ
        have hβs : succ β ⊆ α := fun ξ hξ => (mem_succ.1 hξ).elim (fun h => hα.trans h hβα)
          fun h => h ▸ hβα
        obtain ⟨u, hu, h2⟩ := h1 _ (NLe.rst hr hβs hβO)
        have h3 := hD.splice_nLe hα hβO hβs (NLe.left hr) hu
        have h4 := hKo _ _ h2 (hD.nLe_splice hα hβO hβs (hD.nLe_trans hα h3 hr)
          (hD.nLe_trans hβO hu (NLe.rst hr hβs hβO)) (by
            rw [rst_splice_self hu.left (NLe.left hr).1]; exact hD.nLe_refl hu.left))
        obtain ⟨s, hs, h5⟩ := ((hK _).1 h4).2 _ (hP.refl (mem_nsP.2 h3.left))
        exact ⟨s, hP.trans hs h3, h5⟩⟩) (mem_nsP.1 hp) h
    exact ⟨q, hq, .inl fun r hr hrW => h1 r hr ((hK r).2 ⟨hr.1, fun s hs =>
      ⟨s, hP.refl hs.1, hW r s hrW hs⟩⟩)⟩

/-- Every condition has a direct extension that decides a given sentence of the forcing language. -/
theorem exists_decides (hα : IsOrd α) (hQ : ∀ β, β ∈ α → β ∈ dom D →
    IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    (φ : L.BoundedFormula Empty n) (v : Fin n → V) (hp : IsCond D α p) :
    ∃ q, SLe D α q p ∧ (Forces (nsP D α) (nsR D α) φ q v ∨ Forces (nsP D α) (nsR D α) ∼φ q v) :=
  (hD.prikryProp hα hQ).exists_decides (hD.isPoset hα) φ v (mem_nsP.2 hp)

end NSData

end ZFC

end SetModel
