module

public import SetModel.SetTheory.BethFixed
public import SetModel.SetTheory.Magidor
public import SetModel.SetTheory.RankAlgebra
public import SetModel.SetTheory.Skolem
public import PrikryForcing.Ultrapower.NormalMeasure

/-!
# End embeddings that cover a level of the cumulative hierarchy

`e.Covers l` says that the range of the end embedding `e` contains `V_l`. For a limit ordinal `l`,
the notions that quantify only over subsets of given elements of `V_l` are then the same in both
models: power sets, sizes, regular and inaccessible cardinals, normal measures, and the elements of
the collapsed ultrapower that a function in `V_l` represents (`EndEmb.Covers.map_uval`).

`IsNormalMeasure.covers`: the ultrapower by a normal measure on `Pk κ l` covers `V_l` when `l` is a
fixed point of the beth function.
-/

@[expose] public section

namespace SetModel

universe u v

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]

/-- The range of the embedding contains `V_l`. -/
def Covers (e : EndEmb W U) (l : U) : Prop := ∀ x, x ∈ Vs l → ∃ w, x = e w

namespace Covers

variable {e : EndEmb W U} {l : U} (he : e.Covers l) (hl : IsLim l)

include he hl

omit [IsZF W] in
theorem exists_subset {x : W} (hx : e x ∈ Vs l) {u : U} (hu : u ⊆ e x) : ∃ w, u = e w :=
  he u (isTrans_mem_Vs hl hu hx)

theorem map_power {x : W} (hx : e x ∈ Vs l) : e (power x) = power (e x) := e.eq_of fun u => by
  rw [mem_power]
  constructor
  · intro h
    obtain ⟨w, rfl⟩ := he.exists_subset hl hx h
    exact ⟨w, by simpa using h, rfl⟩
  · rintro ⟨w, hw, rfl⟩; simpa using hw

theorem map_Vs {α : W} (hα : e α ∈ l) : e (Vs α) = Vs (e α) := by
  have hO : IsOrd α := e.isOrd_iff.1 (hl.1.mem hα)
  refine e.eq_of fun u => ⟨fun hu => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := he u (Vs_mono (hl.1.mem hα) hl.1 (hl.1.1 _ hα) u hu)
    exact ⟨w, (e.mem_Vs_iff hO).1 hu, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact (e.mem_Vs_iff hO).2 hw

theorem exists_func {f : U} {x y : W} (hx : e x ∈ Vs l) (hy : e y ∈ Vs l)
    (h : IsFunc f (e x) (e y)) : ∃ w, IsFunc w x y ∧ f = e w := by
  obtain ⟨w, rfl⟩ := he.exists_subset hl (x := prod x y)
    (by rw [e.map_prod]; exact prod_mem_Vs hl hx hy) (by simpa using h.1)
  exact ⟨w, by simpa using h, rfl⟩

theorem map_funcs {x y : W} (hx : e x ∈ Vs l) (hy : e y ∈ Vs l) :
    e (funcs x y) = funcs (e x) (e y) := e.eq_of fun u => by
  rw [mem_funcs]
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := he.exists_func hl hx hy h
    exact ⟨w, mem_funcs.2 hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact e.isFunc_iff.2 (mem_funcs.1 hw)

theorem leC_iff {x y : W} (hx : e x ∈ Vs l) (hy : e y ∈ Vs l) : e x ≼ᶜ e y ↔ x ≼ᶜ y := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨w, -, rfl⟩ := he.exists_func hl hx hy hf.1
    exact ⟨w, by simpa using hf⟩
  · rintro ⟨f, hf⟩; exact ⟨e f, by simpa⟩

omit [IsZF W] he in
theorem mem_Vs_of_mem {x y : W} (hy : e y ∈ Vs l) (hx : x ∈ y) : e x ∈ Vs l :=
  isTrans_Vs hl.1 _ hy _ (e.mem_iff.2 hx)

theorem sizeLt_iff {x y : W} (hx : e x ∈ Vs l) (hy : e y ∈ Vs l) :
    SizeLt (e x) (e y) ↔ SizeLt x y := by
  unfold SizeLt
  rw [e.exists_mem]
  exact exists_congr fun α => and_congr_right fun hα =>
    he.leC_iff hl hx (mem_Vs_of_mem hl hy hα)

theorem isReg_iff {κ : W} (hκ : e κ ∈ Vs l) : IsReg (e κ) ↔ IsReg κ := by
  unfold IsReg
  rw [isLim_iff, e.forall_mem]
  refine and_congr_right fun _ => forall_congr' fun α => imp_congr_right fun hα => ?_
  constructor
  · intro h f hf
    obtain ⟨β, hβ, h1⟩ := h (e f) (by simpa)
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    exact ⟨β, hβ', fun ξ hξ => by simpa [← map_app] using h1 (e ξ) (by simpa)⟩
  · intro h f hf
    obtain ⟨f, hf', rfl⟩ := he.exists_func hl (mem_Vs_of_mem hl hκ hα) hκ hf
    obtain ⟨β, hβ, h1⟩ := h f hf'
    exact ⟨e β, by simpa, e.forall_mem.2 fun ξ hξ => by simpa [← map_app] using h1 ξ hξ⟩

theorem isInacc_iff {κ : W} (hκ : e κ ∈ Vs l) : IsInacc (e κ) ↔ IsInacc κ := by
  unfold IsInacc
  rw [he.isReg_iff hl hκ, ← e.map_omega, e.mem_iff, e.forall_mem]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun α =>
    imp_congr_right fun hα => ?_
  have h1 := mem_Vs_of_mem hl hκ hα
  rw [← he.map_power hl h1, he.sizeLt_iff hl (by rw [he.map_power hl h1]; exact power_mem_Vs hl h1)
    hκ]

theorem map_Pk {δ X : W} (hδ : e δ ∈ Vs l) (hX : e X ∈ Vs l) : e (Pk δ X) = Pk (e δ) (e X) := by
  rw [Pk, e.map_sep (P := fun s => SizeLt s δ) (P' := fun s => SizeLt s (e δ)) fun w hw =>
    he.sizeLt_iff hl (isTrans_mem_Vs hl (e.subset_iff.2 (mem_power.1 hw)) hX) hδ,
    he.map_power hl hX, Pk]

omit he in
theorem Pk_mem_Vs {δ X : U} (hX : X ∈ Vs l) : Pk δ X ∈ Vs l :=
  isTrans_mem_Vs hl (fun _ hs => mem_power.2 (mem_Pk.1 hs).1) (power_mem_Vs hl hX)

/-- Being a normal measure is absolute for sets in the covered level. -/
theorem isNormalMeasure_iff {N δ X : W} (hN : e N ∈ Vs l) (hδ : e δ ∈ Vs l) (hX : e X ∈ Vs l) :
    IsNormalMeasure (e N) (e δ) (e X) ↔ IsNormalMeasure N δ X := by
  have hPk := he.map_Pk hl hδ hX
  have hPkl : e (Pk δ X) ∈ Vs l := by rw [hPk]; exact Pk_mem_Vs hl hX
  have hsep : ∀ {P : W → Prop} {P' : U → Prop}, (DP fun c : Fin 1 → W => P (c 0)) →
      (DP fun c : Fin 1 → U => P' (c 0)) → (∀ s, s ∈ Pk δ X → (P' (e s) ↔ P s)) →
      (sep (Pk (e δ) (e X)) P' ∈ e N ↔ sep (Pk δ X) P ∈ N) := fun hP hP' h => by
    rw [← hPk, ← e.map_sep h hP hP', e.mem_iff]
  rw [SetModel.isNormalMeasure_iff, SetModel.isNormalMeasure_iff, ← e.map_empty, e.mem_iff,
    e.forall_mem]
  refine and_congr ?_ (and_congr_right fun _ =>
    and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · simp [← hPk]
  · constructor
    · intro h A B h1 h2 h3
      exact e.mem_iff.1 (h (e A) (e B) (by simpa) (by simpa) (by simpa [← hPk]))
    · intro h A B h1 h2 h3
      rw [← hPk] at h3
      obtain ⟨B, rfl⟩ := he.exists_subset hl hPkl h3
      obtain ⟨A, h1', rfl⟩ := e.mem_map.1 h1
      exact e.mem_iff.2 (h A B h1' (by simpa using h2) (by simpa using h3))
  · constructor
    · intro h A h1
      simpa [← hPk, ← map_sdiff] using h (e A) (by simpa [← hPk])
    · intro h A h1
      rw [← hPk] at h1
      obtain ⟨A, rfl⟩ := he.exists_subset hl hPkl h1
      simpa [← hPk, ← map_sdiff] using h A (by simpa using h1)
  · have key : ∀ {α f : W},
        IsFunc f α N → (sep (Pk (e δ) (e X)) (fun s => ∀ ξ, ξ ∈ e α → s ∈ app (e f) ξ) ∈ e N ↔
          sep (Pk δ X) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∈ N) := fun _ =>
      hsep (by prove_def) (by prove_def) fun s _ => by rw [e.forall_mem]; simp [← map_app]
    constructor
    · intro h α f h1 h2
      exact (key h2).1 (h (e α) (e f) (by simpa) (by simpa))
    · intro h α f h1 h2
      obtain ⟨α, h1', rfl⟩ := e.mem_map.1 h1
      obtain ⟨f, h2', rfl⟩ := he.exists_func hl (mem_Vs_of_mem hl hδ h1') hN h2
      exact (key h2').2 (h α f h1' h2')
  · rw [e.forall_mem]
    exact forall_congr' fun x =>
      imp_congr_right fun _ => hsep (by prove_def) (by prove_def) fun s _ => by simp
  · have key : ∀ {f : W}, (sep (Pk (e δ) (e X)) (fun s => app (e f) s ∈ s) ∈ e N ↔
        sep (Pk δ X) (fun s => app f s ∈ s) ∈ N) := hsep (by prove_def) (by prove_def) fun s _ => by
      simp [← map_app]
    have key' : ∀ {f x : W}, (sep (Pk (e δ) (e X)) (fun s => app (e f) s = e x) ∈ e N ↔
        sep (Pk δ X) (fun s => app f s = x) ∈ N) := hsep (by prove_def) (by prove_def) fun s _ => by
      simp [← map_app]
    constructor
    · intro h f h1 h2
      obtain ⟨x, hx⟩ := h (e f) (by rw [← hPk]; simpa) (key.2 h2)
      by_cases hs : ∃ s, s ∈ Pk δ X ∧ app (e f) (e s) = x
      · obtain ⟨s, -, rfl⟩ := hs
        exact ⟨app f s, key'.1 (by rwa [map_app])⟩
      · refine ⟨N, key'.1 ?_⟩
        have h3 : sep (Pk (e δ) (e X)) (fun s => app (e f) s = x) = ∅ :=
          eq_empty_iff.2 fun s hs' => by
            obtain ⟨h4, h5⟩ := (mem_sep (P := fun s => app (e f) s = x)).1 hs'
            rw [← hPk] at h4
            obtain ⟨s, h4', rfl⟩ := e.mem_map.1 h4
            exact hs ⟨s, h4', h5⟩
        rw [h3, ← e.map_empty, e.mem_iff] at hx
        exact absurd hx ‹_›
    · intro h f h1 h2
      rw [← hPk] at h1
      obtain ⟨f, h1', rfl⟩ := he.exists_func hl hPkl hX h1
      obtain ⟨x, hx⟩ := h f h1' (key.1 h2)
      exact ⟨e x, key'.2 hx⟩

theorem isMeas_iff {μ : W} (hμ : e μ ∈ Vs l) : IsMeas (e μ) ↔ IsMeas μ := by
  unfold IsMeas
  rw [he.isInacc_iff hl hμ]
  refine and_congr_right fun _ => ⟨fun ⟨N, hN⟩ => ?_, fun ⟨N, hN⟩ => ?_⟩
  · have h1 : N ∈ Vs l := isTrans_mem_Vs hl (fun A hA => mem_power.2 (hN.subset A hA))
      (power_mem_Vs hl (Pk_mem_Vs hl hμ))
    obtain ⟨N, rfl⟩ := he N h1
    exact ⟨N, (he.isNormalMeasure_iff hl h1 hμ hμ).1 hN⟩
  · refine ⟨e N, (he.isNormalMeasure_iff hl (isTrans_mem_Vs hl (fun A hA => ?_)
      (power_mem_Vs hl (Pk_mem_Vs (δ := e μ) hl hμ))) hμ hμ).2 hN⟩
    obtain ⟨A, hA', rfl⟩ := e.mem_map.1 hA
    rw [mem_power, ← he.map_Pk hl hμ hμ]
    exact e.subset_iff.2 (hN.subset A hA')

/-- Being a fixed point of the beth function is absolute below `l`. -/
theorem isBeth_iff {θ : W} (hθ : e θ ∈ l) : IsBeth (e θ) ↔ IsBeth θ := by
  have hθ' := ord_mem_Vs hl hθ
  have h1 : e (Vs θ) ∈ Vs l := by rw [he.map_Vs hl hθ]; exact Vs_mem_Vs hl hθ
  unfold IsBeth
  rw [isLim_iff, ← e.map_omega, e.mem_iff, ← he.map_Vs hl hθ, e.forall_mem]
  exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a =>
    imp_congr_right fun ha => not_congr (he.leC_iff hl hθ' (mem_Vs_of_mem hl h1 ha))

end Covers

end EndEmb

/-! ### Ultrapowers in both models -/

section Uval

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] {e : EndEmb W U}
  {l : U}

/-- Properties that correspond on the elements of `Pk κ X` hold almost everywhere in both models
or in neither. -/
theorem EndEmb.Covers.aEs_iff (he : e.Covers l) (hl : IsLim l) {D κ X : W} (hκ : e κ ∈ Vs l)
    (hX : e X ∈ Vs l) {P : W → Prop} {P' : U → Prop} (hP : DP fun c : Fin 1 → W => P (c 0))
    (hP' : DP fun c : Fin 1 → U => P' (c 0)) (h : ∀ s, s ∈ Pk κ X → (P' (e s) ↔ P s)) :
    AEs (e D) (e κ) (e X) P' ↔ AEs D κ X P := by
  rw [AEs, ← he.map_Pk hl hκ hX, ← e.map_sep h hP hP', e.mem_iff, AEs]

omit [IsZFC U] in
/-- The values of `f` are subsets of the third union of `f`. -/
theorem app_mem_power [IsZF U] (f s : U) : app f s ∈ power (sUnion (sUnion (sUnion f))) :=
  mem_power.2 fun z hz => by
    obtain ⟨y, hy, hz⟩ := mem_app.1 hz
    exact mem_sUnion.2 ⟨y, mem_sUnion_sUnion_right hy, hz⟩

/-- **Ultrapowers are absolute below `l`.** A function in `V_l` represents the same element of the
collapsed ultrapower in both models. -/
theorem EndEmb.Covers.map_uval (he : e.Covers l) (hl : IsLim l) {D κ X f : W}
    (hD : IsNormalMeasure D κ X) (hD' : IsNormalMeasure (e D) (e κ) (e X)) (hω : omega ∈ κ)
    (hκ : e κ ∈ Vs l) (hX : e X ∈ Vs l) (hf : e f ∈ Vs l) :
    e (uval D κ X f) = uval (e D) (e κ) (e X) (e f) := by
  have hω' : omega ∈ e κ := by rw [← e.map_omega]; exact e.mem_iff.2 hω
  have hPk := he.map_Pk hl hκ hX
  have hPkl : e (Pk κ X) ∈ Vs l := by rw [hPk]; exact EndEmb.Covers.Pk_mem_Vs hl hX
  let Y : W := power (sUnion (sUnion (sUnion f)))
  let N : W := Vs (rk Y)
  have hYN : ∀ y, y ∈ Y → y ∈ N := fun y hy => (mem_Vs (isOrd_rk Y)).2 (rk_mem hy)
  have hN : IsTrans N := isTrans_Vs (isOrd_rk Y)
  have h0 : ∅ ∈ N := hYN _ (mem_power.2 fun z hz => (notMem_empty z hz).elim)
  have hfN : ∀ s, s ∈ Pk κ X → app f s ∈ N := fun s _ => hYN _ (app_mem_power f s)
  have h1 : e (sUnion (sUnion (sUnion f))) ∈ Vs l := by
    simp only [e.map_sUnion]
    exact sUnion_mem_Vs hl (sUnion_mem_Vs hl (sUnion_mem_Vs hl hf))
  have hrk : e (rk Y) ∈ l := by
    rw [e.map_rk, ← mem_Vs hl.1, he.map_power hl h1]
    exact power_mem_Vs hl h1
  have hNl : e N ∈ Vs l := by rw [he.map_Vs hl hrk]; exact Vs_mem_Vs hl hrk
  have hlam : ∀ g : W, e (lam (Pk κ X) (app g)) = lam (Pk (e κ) (e X)) (app (e g)) := fun g => by
    rw [← hPk]; exact e.map_lam (fun w _ => e.map_app g w) (by prove_def) (by prove_def)
  obtain ⟨c, hc⟩ := hD.exists_isUColl hω N
  have hc' : IsUColl (e D) (e κ) (e X) (e N) (e c) := fun g hg z => by
    rw [← hPk, ← he.map_funcs hl hPkl hNl] at hg ⊢
    obtain ⟨g, hg', rfl⟩ := e.mem_map.1 hg
    rw [← e.map_app, e.mem_map, e.exists_mem]
    have hae : ∀ k, AEmem (e D) (e κ) (e X) (e k) (e g) ↔ AEmem D κ X k g := fun k =>
      he.aEs_iff hl hκ hX (by prove_def) (by prove_def) fun s _ => by
        rw [← e.map_app, ← e.map_app, e.mem_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨k, hk, h2, rfl⟩ := (hc g hg' w).1 hw
      exact ⟨k, hk, (hae k).2 h2, e.map_app c k⟩
    · rintro ⟨k, hk, h2, rfl⟩
      exact ⟨app c k, (hc g hg' _).2 ⟨k, hk, (hae k).1 h2, rfl⟩, (e.map_app c k).symm⟩
  rw [hD.uval_eq hω hN h0 hfN hc, hD'.uval_eq hω' (e.isTrans_iff.2 hN)
    (by rw [← e.map_empty]; exact e.mem_iff.2 h0) (fun s hs => ?_) hc', e.map_app, hlam]
  rw [← hPk] at hs
  obtain ⟨s, hs', rfl⟩ := e.mem_map.1 hs
  rw [← e.map_app]
  exact e.mem_iff.2 (hfN s hs')

/-- For a fixed point `l` of the beth function, `V_l` has the size of `l`. -/
theorem IsBeth.Vs_leC {l : U} (hl : IsBeth l) : Vs l ≼ᶜ l := by
  have hωl : omega ⊆ l := hl.1.1.1 _ hl.2.1
  have h1 : Vs l ⊆ bigU l Vs := fun x hx => by
    obtain ⟨β, hβ, h⟩ := mem_Vs'.1 hx
    exact (mem_bigU).2 ⟨succ β, hl.1.2.2 _ hβ, by
      rw [Vs_succ (hl.1.1.mem hβ)]; exact mem_power.2 h⟩
  refine (leC_of_subset h1).trans ((bigU_leC (by prove_def) fun β hβ => ?_).trans
    (square_leC_ord hl.1.1 hωl))
  exact (leC_total _ _).resolve_right (hl.2.2 _ (Vs_mem_Vs hl.1 hβ))

/-- The ultrapower by a normal measure on `Pk κ l` covers `V_l`, for a fixed point `l` of the beth
function. -/
theorem IsNormalMeasure.covers {D κ l : U} (hD : IsNormalMeasure D κ l) (hω : omega ∈ κ)
    (hl : IsBeth l) : (hD.emb hω).Covers l := fun _ hx =>
  let ⟨q, hq⟩ := (hD.inUlt_iff hω).1 (hD.inUlt_of_mem hω
    (hD.inUlt_of_isTrans hω (isTrans_Vs hl.1.1) hl.Vs_leC) hx)
  ⟨q, hq.symm⟩

end Uval

end SetModel
