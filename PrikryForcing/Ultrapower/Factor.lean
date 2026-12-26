module

public import PrikryForcing.Ultrapower.NormalMeasure

/-!
# Projections of normal measures and factor maps

Let `D` be a normal measure on `Pk κ Y`, and let `X ⊆ Y`. The projection `traceM D κ Y X` is the
measure on `Pk κ X` that contains `A` if and only if `s ∩ X ∈ A` for `D`-almost all `s`. For
`X = κ` it is the measure on `κ` derived from the ultrapower embedding of `D`.

The factor map from the ultrapower by the projection to the ultrapower by `D` sends the class of `f`
to the class of `pull κ Y X f`, the function `s ↦ f(s ∩ X)`. By Łoś's theorem and
`IsNormalMeasure.aEs_traceM` it is elementary, and it is the identity on the sets whose transitive
closure has size at most that of `X` (`IsNormalMeasure.uval_pull`).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-- The projection to `Pk κ X` of a measure on `Pk κ Y`. -/
noncomputable def traceM (D κ Y X : V) : V :=
  sep (power (Pk κ X)) fun A => AEs D κ Y fun s => s ∩ X ∈ A

@[defn] protected theorem DT.traceM {d k y x : (Fin n → V) → V} (hd : DT d) (hk : DT k) (hy : DT y)
    (hx : DT x) : DT fun c => traceM (d c) (k c) (y c) (x c) := by
  unfold SetModel.traceM; prove_def

/-- The function `s ↦ f(s ∩ X)` on `Pk κ Y`. -/
noncomputable def pull (κ Y X f : V) : V := lam (Pk κ Y) fun s => app f (s ∩ X)

@[defn] protected theorem DT.pull {k y x f : (Fin n → V) → V} (hk : DT k) (hy : DT y) (hx : DT x)
    (hf : DT f) : DT fun c => pull (k c) (y c) (x c) (f c) := by
  unfold SetModel.pull; prove_def

theorem app_pull {κ Y X f s : V} (hs : s ∈ Pk κ Y) : app (pull κ Y X f) s = app f (s ∩ X) :=
  app_lam hs

theorem inter_mem_Pk {κ X Y s : V} (hs : s ∈ Pk κ Y) : s ∩ X ∈ Pk κ X :=
  mem_Pk.2 ⟨fun _ hz => (mem_inter.1 hz).2,
    SmallCard.subset (fun _ hz => (mem_inter.1 hz).1) (mem_Pk.1 hs).2⟩

theorem mem_traceM {D κ Y X A : V} :
    A ∈ traceM D κ Y X ↔ A ⊆ Pk κ X ∧ AEs D κ Y fun s => s ∩ X ∈ A := by
  rw [traceM, mem_sep, mem_power]

end Defs

namespace IsNormalMeasure

variable [IsZFC V] {D κ X Y f : V} (hD : IsNormalMeasure D κ Y)

include hD

/-- A property holds almost everywhere for the projection if and only if it holds of the traces
almost everywhere. -/
theorem aEs_traceM {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0)) :
    AEs (traceM D κ Y X) κ X P ↔ AEs D κ Y fun s => P (s ∩ X) := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  rw [AEs, mem_traceM]
  refine ⟨fun h => ?_, fun h => ⟨fun s hs => ((mem_sep hP).1 hs).1, ?_⟩⟩
  · exact hD.ae_mono (by prove_def) (by prove_def) h.2 fun s _ h' => ((mem_sep hP).1 h').2
  · exact hD.ae_mono (by prove_def) (by prove_def) h fun s hs h' =>
      (mem_sep hP).2 ⟨inter_mem_Pk hs, h'⟩

variable (hω : omega ∈ κ) (hX : X ⊆ Y)

include hω hX

/-- The projection of a normal measure is a normal measure. -/
protected theorem traceM : IsNormalMeasure (traceM D κ Y X) κ X := by
  have hW : ∀ {P : V → Prop}, (DP fun c : Fin 1 → V => P (c 0)) →
      (sep (Pk κ X) P ∈ SetModel.traceM D κ Y X ↔ AEs D κ Y fun s => P (s ∩ X)) :=
    fun hP => hD.aEs_traceM hP
  refine ⟨fun A hA => (mem_traceM.1 hA).1, fun h => ?_, fun A B hA hAB hB => ?_, fun A hA => ?_,
    fun α k hα hk => ?_, fun x hx => ?_, fun k hk h => ?_⟩
  · obtain ⟨s, -, hs⟩ := hD.ae_exists (by prove_def) (mem_traceM.1 h).2
    exact notMem_empty _ hs
  · exact mem_traceM.2 ⟨hB, hD.ae_mono (by prove_def) (by prove_def) (mem_traceM.1 hA).2
      fun s _ hs => hAB _ hs⟩
  · by_cases h : AEs D κ Y fun s => s ∩ X ∈ A
    · exact .inl (mem_traceM.2 ⟨hA, h⟩)
    · exact .inr (mem_traceM.2 ⟨fun z hz => (mem_sdiff.1 hz).1, hD.ae_mono (by prove_def)
        (by prove_def) (hD.ae_not (by prove_def) h) fun s hs h' =>
          mem_sdiff.2 ⟨inter_mem_Pk hs, h'⟩⟩)
  · exact (hW (by prove_def)).2 (hD.ae_ball ⟨α, hα, .refl _⟩ (R := fun ξ s => s ∩ X ∈ app k ξ)
      (by prove_def) fun ξ hξ => (mem_traceM.1 (hk.app_mem hξ)).2)
  · exact (hW (by prove_def)).2 (hD.ae_mono (by prove_def) (by prove_def) (hD.ae_fine (hX x hx))
      fun s _ h => mem_inter.2 ⟨h, hx⟩)
  · obtain ⟨ξ, -, h1⟩ := hD.ae_eq_of_mem hω (F := fun s => app k (s ∩ X)) (by prove_def)
      (hD.ae_mono (by prove_def) (by prove_def) ((hW (by prove_def)).1 h) fun s _ hs =>
        (mem_inter.1 hs).1)
    exact ⟨ξ, (hW (by prove_def)).2 h1⟩

/-- **The factor map is the identity on the sets of hereditary size at most that of `X`.** -/
theorem uval_pull (h : tc (uval (SetModel.traceM D κ Y X) κ X f) ≼ᶜ X) :
    uval D κ Y (pull κ Y X f) = uval (SetModel.traceM D κ Y X) κ X f := by
  have hW := hD.traceM hω hX
  have key : ∀ z, tc z ≼ᶜ X → ∀ f, z = uval (SetModel.traceM D κ Y X) κ X f →
      uval D κ Y (pull κ Y X f) = z := fun z => by
    refine mem_induction (P := fun z => tc z ≼ᶜ X → ∀ f,
      z = uval (SetModel.traceM D κ Y X) κ X f → uval D κ Y (pull κ Y X f) = z) (by prove_def)
      (fun z ih hz f hf => ?_) z
    have ih' : ∀ f, uval (SetModel.traceM D κ Y X) κ X f ∈ z →
        uval D κ Y (pull κ Y X f) = uval (SetModel.traceM D κ Y X) κ X f := fun g hg =>
      ih _ hg ((leC_of_subset (tc_mono (subset_tc z _ hg))).trans hz) g rfl
    by_cases h0 : ∃ a, a ∈ z
    · -- `z` is a family of sets represented by the functions `g(x)`
      obtain ⟨g, -, hg⟩ := exists_family (U := SetModel.traceM D κ Y X) (κ := κ) (y := z)
        (Q := fun _ => True) (by prove_def) (fun w hw => by
          rw [hf] at hw
          obtain ⟨k, hk⟩ := hW.inUlt_of_mem hω ⟨f, rfl⟩ hw
          exact ⟨k, trivial, hk⟩)
        ((leC_of_subset (subset_tc z)).trans hz) h0
      have h1 : AEs D κ Y fun s => app f (s ∩ X) =
          repl (s ∩ X) fun x => app (app g x) (s ∩ X) := by
        refine (hD.aEs_traceM (P := fun s => app f s = repl s fun x => app (app g x) s)
          (by prove_def)).1 ?_
        refine (ucl_eq_iff hW hω (by prove_def) (by prove_def)).1 ?_
        rw [← hW.uval_eq_ucl hω, ← hf, hg, hW.repl_uval_eq hω g]
      refine ext fun w => ?_
      rw [hD.mem_uval hω]
      constructor
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨x, -, h2⟩ := hD.ae_normal hω
          (R := fun x s => x ∈ X ∧ app k s = app (app g x) (s ∩ X)) (by prove_def)
          (hD.ae_mono (by prove_def) (by prove_def) (hD.ae_and hω (by prove_def) (by prove_def)
            hk h1) fun s hs ⟨h3, h4⟩ => by
              rw [app_pull hs, h4] at h3
              obtain ⟨x, hx, h5⟩ := (mem_repl).1 h3
              exact ⟨x, (mem_inter.1 hx).1, (mem_inter.1 hx).2, h5⟩)
        obtain ⟨-, -, hx, -⟩ := hD.ae_exists (by prove_def) h2
        have h3 : uval (SetModel.traceM D κ Y X) κ X (app g x) ∈ z := by
          rw [hg]; exact (mem_repl).2 ⟨x, hx, rfl⟩
        rw [show uval D κ Y k = uval D κ Y (pull κ Y X (app g x)) from
          (hD.uval_eq_iff hω).2 (hD.ae_mono (by prove_def) (by prove_def) h2 fun s hs h4 => by
            rw [app_pull hs]; exact h4.2), ih' _ h3]
        exact h3
      · intro hw
        have hw' := hw
        rw [hg] at hw'
        obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hw'
        refine ⟨pull κ Y X (app g x), hD.ae_mono (by prove_def) (by prove_def)
          (hD.ae_and hω (by prove_def) (by prove_def) h1 (hD.ae_fine (hX x hx)))
          fun s hs ⟨h3, h4⟩ => ?_, (ih' _ hw).symm⟩
        rw [app_pull hs, app_pull hs, h3]
        exact (mem_repl).2 ⟨x, mem_inter.2 ⟨h4, hx⟩, rfl⟩
    · have hz0 : z = ∅ := eq_empty_iff.2 fun w hw => h0 ⟨w, hw⟩
      refine ext fun w => ⟨fun hw => ?_, fun hw => (h0 ⟨w, hw⟩).elim⟩
      obtain ⟨k, hk, -⟩ := (hD.mem_uval hω).1 hw
      -- some value of `f` is not empty almost everywhere, so `z` is not empty
      have h1 : AEs (SetModel.traceM D κ Y X) κ X fun s => ∃ y, y ∈ app f s :=
        (hD.aEs_traceM (by prove_def)).2 (hD.ae_mono (by prove_def) (by prove_def) hk
          fun s hs h2 => ⟨app k s, by rwa [app_pull hs] at h2⟩)
      obtain ⟨k', -, hk'⟩ := exists_fn (R := fun s y => (∃ y, y ∈ app f s) → y ∈ app f s) (Pk κ X)
        fun s _ => by
          by_cases h2 : ∃ y, y ∈ app f s
          · obtain ⟨y, hy⟩ := h2; exact ⟨y, fun _ => hy⟩
          · exact ⟨∅, fun h3 => (h2 h3).elim⟩
      exact (h0 ⟨uval (SetModel.traceM D κ Y X) κ X k', by
        rw [hf]
        exact (hW.mem_uval hω).2 ⟨k', hW.ae_mono (by prove_def) (by prove_def) h1
          fun s hs h2 => hk' s hs h2, rfl⟩⟩).elim
  exact key _ h f rfl

end IsNormalMeasure

end SetModel
