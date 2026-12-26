module

public import SetModel.Forcing.ExtensionZFC
public import PrikryForcing.Nonstationary.Mixing

/-!
# Construction of iterations

* `nsP_rst`, `nsR_rst`, `nsS_rst`: the iteration of length `β` depends only on the data at the stages
  below `β`.
* `exists_nsData`: the data of an iteration can be constructed by recursion on the stages. At each
  stage one chooses the data of an iterand for the iteration constructed so far.
* `nsForcing D α`: the iteration of length `α` as a forcing notion.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} {D I Y α β γ p q g w : V}

section ZF

variable [IsZF V]

theorem isCond_rst (hβ : β ⊆ γ) : IsCond (rst D γ) β p ↔ IsCond D β p := by
  have h : ∀ δ, δ ∈ β → (δ ∈ dom (rst D γ) ↔ δ ∈ dom D) ∧ app (rst D γ) δ = app D δ := fun δ hδ =>
    ⟨mem_dom_rst.trans (and_iff_left (hβ δ hδ)), app_rst (hβ δ hδ)⟩
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun δ hδ => ⟨(h1 δ hδ).1, (h δ (h1 δ hδ).1).1.1 (h1 δ hδ).2⟩, h2, fun δ hδ => ?_⟩
    have := h3 δ hδ
    rwa [FS, (h δ (h1 δ hδ).1).2] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun δ hδ => ⟨(h1 δ hδ).1, (h δ (h1 δ hδ).1).1.2 (h1 δ hδ).2⟩, h2, fun δ hδ => ?_⟩
    rw [FS, (h δ (h1 δ hδ).1).2]; exact h3 δ hδ

theorem nsP_rst (hβ : β ⊆ γ) : nsP (rst D γ) β = nsP D β :=
  ext fun p => by rw [mem_nsP, mem_nsP, isCond_rst hβ]

theorem nLe_rst (hβ : β ⊆ γ) : NLe (rst D γ) β p q ↔ NLe D β p q := by
  rw [nLe_iff, nLe_iff, isCond_rst hβ, isCond_rst hβ]
  refine and_congr_right fun _ => and_congr_right fun hq => ?_
  have h : ∀ δ, δ ∈ dom q → app (rst D γ) δ = app D δ := fun δ hδ =>
    app_rst (hβ δ (hq.2.1 δ hδ).1)
  refine and_congr (forall_congr' fun δ => imp_congr_right fun hδ => ?_)
    (exists_congr fun b => and_congr_right fun _ => forall_congr' fun δ => imp_congr_right fun hδ =>
      ?_)
  · rw [FL, FL, h δ hδ]
  · rw [FS, FS, h δ hδ]

theorem sLe_rst (hβ : β ⊆ γ) : SLe (rst D γ) β p q ↔ SLe D β p q := by
  rw [sLe_iff, sLe_iff, isCond_rst hβ, isCond_rst hβ]
  refine and_congr_right fun _ => and_congr_right fun hq => forall_congr' fun δ =>
    imp_congr_right fun hδ => ?_
  rw [FS, FS, app_rst (hβ δ (hq.2.1 δ hδ).1)]

theorem nsR_rst (hβ : β ⊆ γ) : nsR (rst D γ) β = nsR D β := by
  refine ext fun z => ?_
  have h : ∀ D : V, z ∈ nsR D β ↔ ∃ p q, z = opair p q ∧ NLe D β p q := fun D => by
    constructor
    · intro hz
      obtain ⟨p, q, hp, hq, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
      exact ⟨p, q, rfl, hp, hq, hz⟩
    · rintro ⟨p, q, rfl, h⟩; exact h.2.2
  rw [h, h]; simp only [nLe_rst hβ]

theorem nsS_rst (hβ : β ⊆ γ) : nsS (rst D γ) β = nsS D β := by
  refine ext fun z => ?_
  have h : ∀ D : V, z ∈ nsS D β ↔ ∃ p q, z = opair p q ∧ SLe D β p q := fun D => by
    constructor
    · intro hz
      obtain ⟨p, q, hp, hq, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
      exact ⟨p, q, rfl, hp, hq, hz⟩
    · rintro ⟨p, q, rfl, h⟩; exact h.2.2
  rw [h, h]; simp only [sLe_rst hβ]

/-- The data are those of an iteration if this holds at each stage for the data below the stage. -/
theorem nsData_of (hD : ∀ β : V, β ∈ dom D → IsInacc β ∧
    IsIterand (nsP (rst D β) β) (nsR (rst D β) β) (pfst (app D β)) (psnd (app D β)) ∧
    ∀ γ : V, IsInacc γ → β ∈ γ → dom (ran (psnd (app D β))) ∈ Vs γ) : NSData D :=
  ⟨fun β hβ => (hD β hβ).1, fun β hβ => by
    have := (hD β hβ).2.1
    rwa [nsP_rst (Subset.refl β), nsR_rst (Subset.refl β)] at this, fun β hβ => (hD β hβ).2.2⟩

/-- The data below `γ` are those of an iteration. -/
theorem NSData.below (hD : NSData D) (hγ : IsOrd γ) : NSData (rst D γ) := nsData_of fun β hβ => by
  obtain ⟨h1, h2⟩ := mem_dom_rst.1 hβ
  rw [rst_rst (hγ.1 β h2), nsP_rst (Subset.refl β), nsR_rst (Subset.refl β), app_rst h2]
  exact ⟨hD.inacc β h1, hD.iterand β h1, hD.small β h1⟩

variable (D α) in
/-- The iteration of length `α` as a forcing notion. -/
noncomputable def nsForcing (hD : NSData D) (hα : IsOrd α) : ForcingNotion V where
  P := nsP D α
  R := nsR D α
  isPoset := hD.isPoset hα

end ZF

section ZFC

variable [IsZFC V]

/-- **Construction of iterations.** Let `I` be a set of inaccessible cardinals, and suppose that for
`β ∈ I` and data `g` of an iteration with the active stages in `I` below `β`, all chosen as required
by `Ψ`, there are data `w ∈ Y` of an iterand for the iteration of length `β` given by `g` such that
`Ψ β g w`. Then there are data `D` of an iteration with the active stages in `I` such that
`Ψ β (D ↾ β) (D β)` for all `β ∈ I`. -/
theorem exists_nsData (hI : ∀ β, β ∈ I → IsInacc β) {Ψ : V → V → V → Prop}
    (h : ∀ β g : V, β ∈ I → IsFn g (I ∩ β) → NSData g →
      (∀ γ, γ ∈ I → γ ∈ β → Ψ γ (rst g γ) (app g γ)) → ∃ w : V, w ∈ Y ∧
        IsIterand (nsP g β) (nsR g β) (pfst w) (psnd w) ∧
        (∀ γ : V, IsInacc γ → β ∈ γ → dom (ran (psnd w)) ∈ Vs γ) ∧ Ψ β g w)
    (hΨ : DP fun c : Fin 3 → V => Ψ (c 0) (c 1) (c 2) := by prove_def) :
    ∃ D, IsFn D I ∧ NSData D ∧ ∀ β, β ∈ I → app D β ∈ Y ∧ Ψ β (rst D β) (app D β) := by
  have hΨ' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => Ψ (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hΨ hf hg hh
  have hO : ∀ β, β ∈ I → IsOrd β := fun β hβ => (hI β hβ).1.1.1
  obtain ⟨D, hD, h1⟩ := exists_rec (X := I) (Y := Y) hO (Φ := fun β g w =>
      IsIterand (nsP g β) (nsR g β) (pfst w) (psnd w) ∧
        (∀ γ : V, IsInacc γ → β ∈ γ → dom (ran (psnd w)) ∈ Vs γ) ∧ Ψ β g w)
    (fun β g hβ hg h1 => h β g hβ hg (nsData_of fun γ hγ => by
      obtain ⟨h2, h3⟩ := mem_inter.1 (hg.dom_eq ▸ hγ)
      exact ⟨hI γ h2, (h1 γ h2 h3).2.1, (h1 γ h2 h3).2.2.1⟩) fun γ h2 h3 => (h1 γ h2 h3).2.2.2)
    (by prove_def)
  exact ⟨D, hD, nsData_of fun β hβ => by
    have hβI := hD.dom_eq ▸ hβ
    exact ⟨hI β hβI, (h1 β hβI).2.1, (h1 β hβI).2.2.1⟩, fun β hβ => ⟨(h1 β hβ).1, (h1 β hβ).2.2.2⟩⟩

end ZFC

end SetModel
