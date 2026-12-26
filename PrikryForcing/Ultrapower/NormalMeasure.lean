module

public import SetModel.Ultrapower.Los
public import SetModel.SetTheory.EndEmbedding
public import SetModel.SetTheory.Submodel
public import SetModel.SetTheory.Uniform
public import PrikryForcing.Basic.Cardinals
public import PrikryForcing.Ultrapower.Collapse

/-!
# The ultrapower by a normal measure

Let `U` be a normal measure on `Pk κ X`, for an inaccessible cardinal `κ` with `κ ⊆ X`.

* `ucl U κ X F` is the element of the collapsed ultrapower represented by the operation `F`, and
  `jm U κ X x` the one represented by the constant `x`. The map `jm` is the ultrapower embedding.
* `IsNormalMeasure.Ult` is the ultrapower as a model of ZFC, `IsNormalMeasure.emb` its embedding
  onto a transitive class of `V`, and `IsNormalMeasure.los` is Łoś's theorem: a property holds in
  the ultrapower of the elements represented by some functions if and only if it holds of their
  values almost everywhere.
* `IsNormalMeasure.mem_ucl_id`: the identity represents the set of all `jm x` for `x ∈ X`, and
  `IsNormalMeasure.ucl_id_mem_jm`: it is an element of `jm A` if and only if `A ∈ U`.
* `IsNormalMeasure.jm_eq_self`: `jm` is the identity on `Vs κ`, and `κ ∈ jm κ`
  (`IsNormalMeasure.mem_jm_self`).
* `IsNormalMeasure.inUlt_of_leC`: the collapsed ultrapower contains each of its subsets of size at
  most that of `X`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-- The element of the collapsed ultrapower represented by the operation `F`. -/
noncomputable def ucl (U κ X : V) (F : V → V) : V := uval U κ X (lam (Pk κ X) F)

@[defn] protected theorem DT.ucl {u k x : (Fin n → V) → V} {F : (Fin n → V) → V → V} (hu : DT u)
    (hk : DT k) (hx : DT x)
    (hF : DT fun c : Fin (n + 1) → V => F (Fin.init c) (c (Fin.last n))) :
    DT fun c => ucl (u c) (k c) (x c) (F c) := by
  have hF' := @DT.closed₁ _ _ _ F hF
  unfold SetModel.ucl; prove_def

/-- The ultrapower embedding, into the collapsed ultrapower. -/
noncomputable def jm (U κ X x : V) : V := ucl U κ X fun _ => x

@[defn] protected theorem DT.jm {u k x f : (Fin n → V) → V} (hu : DT u) (hk : DT k) (hx : DT x)
    (hf : DT f) : DT fun c => jm (u c) (k c) (x c) (f c) := by
  unfold SetModel.jm; prove_def

/-- `y` is an element of the collapsed ultrapower. -/
def InUlt (U κ X y : V) : Prop := ∃ f, y = uval U κ X f

@[defn] protected theorem DP.inUlt {u k x f : (Fin n → V) → V} (hu : DT u) (hk : DT k) (hx : DT x)
    (hf : DT f) : DP fun c => InUlt (u c) (k c) (x c) (f c) := by
  unfold InUlt; prove_def

end Defs

namespace IsNormalMeasure

variable [IsZFC V] {U κ X : V} (hU : IsNormalMeasure U κ X)

include hU

theorem ae_const_iff {p : Prop} (hp : DP fun _ : Fin 1 → V => p) : AEs U κ X (fun _ => p) ↔ p :=
  ⟨fun h => let ⟨_, _, h1⟩ := hU.ae_exists hp h; h1, fun h => hU.ae_of_forall hp fun _ _ => h⟩

omit hU in
theorem ae_mem_iff {a : V} (ha : a ⊆ Pk κ X) : (AEs U κ X fun s => s ∈ a) ↔ a ∈ U := by
  rw [AEs, show sep (Pk κ X) (fun s => s ∈ a) = a from ext fun s => by
    rw [mem_sep]; exact ⟨fun h => h.2, fun h => ⟨ha s h, h⟩⟩]

theorem Pk_mem : Pk κ X ∈ U :=
  (ae_mem_iff fun _ h => h).1 (hU.ae_of_forall (by prove_def) fun _ h => h)

variable (hω : omega ∈ κ)

include hω

theorem inter_mem {a b : V} (ha : a ∈ U) (hb : b ∈ U) : a ∩ b ∈ U := by
  refine (ae_mem_iff fun s hs => hU.subset a ha s (mem_inter.1 hs).1).1 ?_
  exact hU.ae_mono (by prove_def) (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def)
    ((ae_mem_iff (hU.subset a ha)).2 ha) ((ae_mem_iff (hU.subset b hb)).2 hb))
    fun s _ hs => mem_inter.2 hs

theorem sUnion_eq {a : V} (ha : a ∈ U) : sUnion a = X := by
  refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨s, hs, hxs⟩ := mem_sUnion.1 hx
    exact (mem_Pk.1 (hU.subset a ha s hs)).1 x hxs
  · obtain ⟨s, -, hs, hxs⟩ := hU.ae_exists (by prove_def) (hU.ae_and hω (by prove_def)
      (by prove_def) ((ae_mem_iff (hU.subset a ha)).2 ha) (hU.ae_fine hx))
    exact mem_sUnion.2 ⟨s, hs, hxs⟩

theorem pr_iff {a c : V} (ha : a ∈ U) (hc : c ∈ U) : Pr c a ↔ c ⊆ a := by
  have h1 : ∀ x, x ∈ c → x ∩ X = x := fun x hx =>
    inter_eq_left_of (mem_Pk.1 (hU.subset c hc x hx)).1
  rw [Pr, hU.sUnion_eq hω ha, hU.sUnion_eq hω hc]
  exact ⟨fun h x hx => h1 x hx ▸ h.2 x hx, fun h => ⟨Subset.refl _, fun x hx => by
    rw [h1 x hx]; exact h x hx⟩⟩

/-- The measure, as a directed family that decides every subset of its members. -/
def uf : TowerUF V where
  J := {a | a ∈ U}
  exists_mem := ⟨_, hU.Pk_mem⟩
  empty_notMem := hU.empty_notMem
  dir a b ha hb := ⟨a ∩ b, hU.inter_mem hω ha hb,
    (hU.pr_iff hω ha (hU.inter_mem hω ha hb)).2 fun _ h => (mem_inter.1 h).1,
    (hU.pr_iff hω hb (hU.inter_mem hω ha hb)).2 fun _ h => (mem_inter.1 h).2⟩
  ultra a ha D := by
    have hx : ∀ x, x ∈ a → x ∩ sUnion a = x := fun x hx =>
      inter_eq_left_of (subset_sUnion hx)
    rcases hU.ultra (Pk κ X ∩ D) fun s hs => (mem_inter.1 hs).1 with h | h
    · have h1 := hU.inter_mem hω ha h
      refine ⟨_, h1, (hU.pr_iff hω ha h1).2 fun _ h => (mem_inter.1 h).1, .inl fun x hxb => ?_⟩
      obtain ⟨h2, h3⟩ := mem_inter.1 hxb
      rw [hx x h2]; exact (mem_inter.1 h3).2
    · have h1 := hU.inter_mem hω ha h
      refine ⟨_, h1, (hU.pr_iff hω ha h1).2 fun _ h => (mem_inter.1 h).1, .inr fun x hxb h4 => ?_⟩
      obtain ⟨h2, h3⟩ := mem_inter.1 hxb
      rw [hx x h2] at h4
      exact (mem_sdiff.1 h3).2 (mem_inter.2 ⟨(mem_sdiff.1 h3).1, h4⟩)

/-- The ultrapower of the universe by the measure. -/
abbrev Ult : Type u := (hU.uf hω).Ult

/-- The class of the function `f`. -/
noncomputable def cl (f : V) : hU.Ult hω :=
  (hU.uf hω).cls ((hU.uf hω).fnOf (Pk κ X) hU.Pk_mem (app f))

theorem aE_iff {P : (Fin n → V) → Prop} (hP : DP P) (f : Fin n → V) :
    (hU.uf hω).AE P (fun i => (hU.uf hω).fnOf (Pk κ X) hU.Pk_mem (app (f i))) ↔
      AEs U κ X fun s => P fun i => app (f i) s := by
  have hd : DP fun d : Fin 1 → V => P fun i => app (f i) (d 0) :=
    hP.subst (t := fun i d => app (f i) (d 0)) fun i => by prove_def
  have hv : ∀ i s, s ∈ Pk κ X →
      ((hU.uf hω).fnOf (Pk κ X) hU.Pk_mem (app (f i))).ev s = app (f i) s := fun i s hs => by
    rw [TowerUF.fnOf_ev _ hU.Pk_mem (by prove_def) (.refl _) hs,
      inter_eq_left_of (subset_sUnion hs)]
  constructor
  · rintro ⟨c, hc, -, h⟩
    refine hU.ae_mono (by prove_def) hd ((ae_mem_iff (hU.subset c hc)).2 hc) fun s hs h1 => ?_
    have h2 := h s h1
    simpa only [hv _ s hs] using h2
  · intro h
    refine ⟨_, h, fun i => ?_, fun s hs => ?_⟩
    · beta_reduce
      rw [TowerUF.fnOf_dm _ hU.Pk_mem (by prove_def)]
      exact (hU.pr_iff hω hU.Pk_mem h).2 fun s hs => ((mem_sep hd).1 hs).1
    · obtain ⟨h1, h2⟩ := (mem_sep hd).1 hs
      simpa only [hv _ s h1] using h2

/-- Every element of the ultrapower is the class of a function of `V`. -/
theorem exists_cl (q : hU.Ult hω) : ∃ f, q = hU.cl hω f := by
  obtain ⟨f, rfl⟩ := (hU.uf hω).cls_surjective q
  have hd := f.dm_mem
  refine ⟨f.val, TowerUF.cls_eq.2 ⟨f.dm, hd, .refl _, ?_, fun x hx => ?_⟩⟩
  · rw [TowerUF.fnOf_dm _ hU.Pk_mem (by prove_def)]
    exact (hU.pr_iff hω hU.Pk_mem hd).2 (hU.subset _ hd)
  · have hx' := hU.subset _ hd x hx
    rw [f.ev_eq hx, TowerUF.fnOf_ev _ hU.Pk_mem (by prove_def) (.refl _) hx',
      inter_eq_left_of (subset_sUnion hx')]

/-- **Łoś's theorem**, for a property that one formula expresses in all models. -/
theorem los {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP P) (f : Fin n → V) :
    P ⟨hU.Ult hω⟩ (fun i => hU.cl hω (f i)) ↔ AEs U κ X fun s => P ⟨V⟩ fun i => app (f i) s := by
  obtain ⟨φ, hφ⟩ := hP
  rw [hφ, show (fun i => hU.cl hω (f i)) = fun i => (hU.uf hω).cls
    ((hU.uf hω).fnOf (Pk κ X) hU.Pk_mem (app (f i))) from rfl]
  refine ((hU.uf hω).los φ _).trans ((hU.aE_iff hω (DP.of_formula φ) f).trans ?_)
  simp only [hφ]

theorem cl_mem_iff {f g : V} : hU.cl hω f ∈ hU.cl hω g ↔ AEmem U κ X f g :=
  hU.los hω (P := fun _ c => c 0 ∈ c 1) (UP.var_mem 0 1) ![f, g]

theorem cl_eq_iff {f g : V} :
    hU.cl hω f = hU.cl hω g ↔ AEs U κ X fun s => app f s = app g s :=
  hU.los hω (P := fun _ c => c 0 = c 1) (UP.var_eq 0 1) ![f, g]

/-- The embedding of the ultrapower onto a transitive class. -/
noncomputable def emb : EndEmb (hU.Ult hω) V where
  toFun q := uval U κ X (hU.exists_cl hω q).choose
  mem_iff' p q := by
    rw [hU.uval_mem_iff hω, ← hU.cl_mem_iff hω, ← (hU.exists_cl hω p).choose_spec,
      ← (hU.exists_cl hω q).choose_spec]
  inj p q h := by
    rw [(hU.exists_cl hω p).choose_spec, (hU.exists_cl hω q).choose_spec]
    exact (hU.cl_eq_iff hω).2 ((hU.uval_eq_iff hω).1 h)
  exists_eq' q z hz := by
    obtain ⟨g, -, rfl⟩ := (hU.mem_uval hω).1 hz
    exact ⟨hU.cl hω g, (hU.uval_eq_iff hω).2
      ((hU.cl_eq_iff hω).1 (hU.exists_cl hω (hU.cl hω g)).choose_spec)⟩

@[simp] theorem emb_cl (f : V) : hU.emb hω (hU.cl hω f) = uval U κ X f :=
  (hU.uval_eq_iff hω).2 ((hU.cl_eq_iff hω).1 (hU.exists_cl hω (hU.cl hω f)).choose_spec.symm)

theorem inUlt_iff {y : V} : InUlt U κ X y ↔ ∃ q, hU.emb hω q = y := by
  constructor
  · rintro ⟨f, rfl⟩; exact ⟨hU.cl hω f, hU.emb_cl hω f⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨f, rfl⟩ := hU.exists_cl hω q
    exact ⟨f, hU.emb_cl hω f⟩

theorem inUlt_of_mem {x y : V} (hy : InUlt U κ X y) (hx : x ∈ y) : InUlt U κ X x := by
  obtain ⟨f, rfl⟩ := hy
  obtain ⟨g, -, rfl⟩ := (hU.mem_uval hω).1 hx
  exact ⟨g, rfl⟩

/-! ### Elements given by operations -/

theorem mem_ucl {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) {z : V} :
    z ∈ ucl U κ X F ↔ ∃ g, (AEs U κ X fun s => app g s ∈ F s) ∧ z = uval U κ X g := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  rw [ucl, hU.mem_uval hω]
  exact exists_congr fun g => and_congr_left' (ae_congr_of (by prove_def) (by prove_def)
    fun s hs => by rw [app_lam hs hF])

theorem ucl_mem_iff {F G : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (hG : DT fun c : Fin 1 → V => G (c 0)) :
    ucl U κ X F ∈ ucl U κ X G ↔ AEs U κ X fun s => F s ∈ G s := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hG.subst (t := fun _ => _) fun _ => hf
  rw [ucl, ucl, hU.uval_mem_iff hω]
  exact ae_congr_of (by prove_def) (by prove_def) fun s hs => by rw [app_lam hs hF, app_lam hs hG]

theorem ucl_eq_iff {F G : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (hG : DT fun c : Fin 1 → V => G (c 0)) :
    ucl U κ X F = ucl U κ X G ↔ AEs U κ X fun s => F s = G s := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hG.subst (t := fun _ => _) fun _ => hf
  rw [ucl, ucl, hU.uval_eq_iff hω]
  exact ae_congr_of (by prove_def) (by prove_def) fun s hs => by rw [app_lam hs hF, app_lam hs hG]

theorem uval_eq_ucl (f : V) : uval U κ X f = ucl U κ X (app f) :=
  (hU.uval_eq_iff hω).2 (hU.ae_of_forall (by prove_def) fun s hs => (app_lam hs).symm)

omit hU hω in
theorem inUlt_ucl (F : V → V) : InUlt U κ X (ucl U κ X F) := ⟨_, rfl⟩

/-! ### The embedding -/

/-- The embedding of `V` in the ultrapower, as a model. -/
noncomputable def j (x : V) : hU.Ult hω := hU.cl hω (lam (Pk κ X) fun _ => x)

@[simp] theorem emb_j (x : V) : hU.emb hω (hU.j hω x) = jm U κ X x := hU.emb_cl hω _

/-- The embedding of `V` in the ultrapower is elementary. -/
theorem j_iff {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP P) (v : Fin n → V) :
    P ⟨hU.Ult hω⟩ (fun i => hU.j hω (v i)) ↔ P ⟨V⟩ v := by
  refine (hU.los hω hP fun i => lam (Pk κ X) fun _ => v i).trans ?_
  have hd : DP fun d : Fin 1 → V => P ⟨V⟩ fun i => app (lam (Pk κ X) fun _ => v i) (d 0) :=
    (hP.dp ⟨V⟩).subst (t := fun i d => app (lam (Pk κ X) fun _ => v i) (d 0)) fun i => by prove_def
  have hd' : DP fun _ : Fin 1 → V => P ⟨V⟩ v :=
    (hP.dp ⟨V⟩).subst (t := fun i _ => v i) fun i => by prove_def
  refine (ae_congr_of hd hd' fun s hs => ?_).trans (hU.ae_const_iff hd')
  rw [show (fun i => app (lam (Pk κ X) fun _ => v i) s) = v from funext fun i => app_lam hs]

@[simp] theorem jm_mem_iff {x y : V} : jm U κ X x ∈ jm U κ X y ↔ x ∈ y :=
  (hU.ucl_mem_iff hω (by prove_def) (by prove_def)).trans (hU.ae_const_iff (by prove_def))

@[simp] theorem jm_eq_iff {x y : V} : jm U κ X x = jm U κ X y ↔ x = y :=
  (hU.ucl_eq_iff hω (by prove_def) (by prove_def)).trans (hU.ae_const_iff (by prove_def))

theorem mem_jm {x z : V} :
    z ∈ jm U κ X x ↔ ∃ g, (AEs U κ X fun s => app g s ∈ x) ∧ z = uval U κ X g :=
  hU.mem_ucl hω (by prove_def)

/-- The value of a uniformly definable operation in the ultrapower. -/
theorem cl_op {F : ∀ A : ZModel.{u}, (Fin n → A) → A} (hF : UT F) (f : Fin n → V)
    (hd : DT fun c : Fin 1 → V => F ⟨V⟩ fun i => app (f i) (c 0) := by prove_def) :
    F ⟨hU.Ult hω⟩ (fun i => hU.cl hω (f i)) =
      hU.cl hω (lam (Pk κ X) fun s => F ⟨V⟩ fun i => app (f i) s) := by
  have h := (hU.los hω hF (Fin.snoc f (lam (Pk κ X) fun s => F ⟨V⟩ fun i => app (f i) s))).2 (by
    have hd' : ∀ {m : ℕ} {g : (Fin m → V) → V}, DT g →
        DT fun c => F ⟨V⟩ fun i => app (f i) (g c) := fun hg =>
      hd.subst (t := fun _ => _) fun _ => hg
    have h1 : AEs U κ X fun s => app (lam (Pk κ X) fun s => F ⟨V⟩ fun i => app (f i) s) s =
        F ⟨V⟩ fun i => app (f i) s :=
      hU.ae_of_forall (by prove_def) fun s hs => app_lam hs hd
    refine (congrArg (AEs U κ X) (funext fun s => ?_)).mp h1
    simp [Fin.init_def])
  simpa [Fin.init_def] using h.symm

/-- The embedding commutes with uniformly definable operations. -/
theorem j_op {F : ∀ A : ZModel.{u}, (Fin n → A) → A} (hF : UT F) (v : Fin n → V) :
    F ⟨hU.Ult hω⟩ (fun i => hU.j hω (v i)) = hU.j hω (F ⟨V⟩ v) := by
  have h := (hU.j_iff hω hF (Fin.snoc v (F ⟨V⟩ v))).2 (by simp [Fin.init_def])
  simpa [Fin.init_def] using h.symm

theorem jm_app (f x : V) : jm U κ X (app f x) = app (jm U κ X f) (jm U κ X x) := by
  rw [← hU.emb_j hω, ← hU.emb_j hω, ← hU.emb_j hω, ← EndEmb.map_app]
  exact congrArg _ (hU.j_op hω (F := fun _ c => app (c 0) (c 1)) (by prove_up) ![f, x]).symm

theorem jm_rst (f x : V) : jm U κ X (rst f x) = rst (jm U κ X f) (jm U κ X x) := by
  rw [← hU.emb_j hω, ← hU.emb_j hω, ← hU.emb_j hω, ← EndEmb.map_rst]
  exact congrArg _ (hU.j_op hω (F := fun _ c => rst (c 0) (c 1)) (by prove_up) ![f, x]).symm

theorem jm_succ (x : V) : jm U κ X (succ x) = succ (jm U κ X x) := by
  rw [← hU.emb_j hω, ← hU.emb_j hω, ← EndEmb.map_succ]
  exact congrArg _ (hU.j_op hω (F := fun _ c => succ (c 0)) (by prove_up) ![x]).symm

theorem isFn_jm {f x : V} (h : IsFn f x) : IsFn (jm U κ X f) (jm U κ X x) := by
  rw [← hU.emb_j hω, ← hU.emb_j hω]
  have h1 := (hU.j_iff hω (P := fun _ c => IsFn (c 0) (c 1)) (by prove_up) ![f, x]).2 h
  exact ((hU.emb hω).isFunc_iff.2 (h1.isFunc fun a ha =>
    mem_ran.2 ⟨a, IsFunc.opair_app_mem h1 ha⟩)).isFn

/-- The value of a function of the ultrapower at one of its elements. -/
theorem app_uval (f g : V) :
    app (uval U κ X f) (uval U κ X g) = ucl U κ X fun s => app (app f s) (app g s) := by
  rw [← hU.emb_cl hω, ← hU.emb_cl hω, ← EndEmb.map_app, ucl, ← hU.emb_cl hω]
  exact congrArg _ (hU.cl_op hω (F := fun _ c => app (c 0) (c 1)) (by prove_up) ![f, g])

theorem dom_uval (f : V) : dom (uval U κ X f) = ucl U κ X fun s => dom (app f s) := by
  rw [← hU.emb_cl hω, ← EndEmb.map_dom, ucl, ← hU.emb_cl hω]
  exact congrArg _ (hU.cl_op hω (F := fun _ c => dom (c 0)) (by prove_up) ![f])

theorem isOrd_jm {α : V} (hα : IsOrd α) : IsOrd (jm U κ X α) := by
  rw [← hU.emb_j hω, EndEmb.isOrd_iff]
  exact (hU.j_iff hω (P := fun _ c => IsOrd (c 0)) (by prove_up) ![α]).2 hα

/-- An ordinal is at most its image. -/
theorem subset_jm {α : V} (hα : IsOrd α) : α ⊆ jm U κ X α := by
  have h : ¬ jm U κ X α ∈ α := by
    refine IsOrd.induction (P := fun α => ¬ jm U κ X α ∈ α) (fun β _ ih h => ?_) hα (by prove_def)
    exact ih _ h ((hU.jm_mem_iff hω).2 h)
  exact ((hU.isOrd_jm hω hα).mem_or_subset hα).resolve_left h

/-- Every ordinal is an element of the collapsed ultrapower. -/
theorem inUlt_of_isOrd {α : V} (hα : IsOrd α) : InUlt U κ X α := by
  rcases hα.mem_or_subset (hU.isOrd_jm hω hα) with h | h
  · exact hU.inUlt_of_mem hω (inUlt_ucl _) h
  · rw [show α = jm U κ X α from ext fun z => ⟨hU.subset_jm hω hα z, h z⟩]
    exact inUlt_ucl _

/-- The identity represents the pointwise image of `X`. -/
theorem mem_ucl_id {z : V} : z ∈ ucl U κ X (fun s => s) ↔ ∃ x, x ∈ X ∧ z = jm U κ X x := by
  rw [hU.mem_ucl hω (by prove_def)]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, hx, h⟩ := hU.ae_eq_of_mem hω (F := app g) (by prove_def) hg
    refine ⟨x, hx, ?_⟩
    rw [hU.uval_eq_ucl hω]
    exact (hU.ucl_eq_iff hω (by prove_def) (by prove_def)).2 h
  · rintro ⟨x, hx, rfl⟩
    exact ⟨lam (Pk κ X) fun _ => x, hU.ae_mono (by prove_def) (by prove_def) (hU.ae_fine hx)
      fun s hs h => by rwa [app_lam hs], rfl⟩

/-- The measure is recovered from the embedding. -/
theorem ucl_id_mem_jm {A : V} (hA : A ⊆ Pk κ X) : ucl U κ X (fun s => s) ∈ jm U κ X A ↔ A ∈ U :=
  (hU.ucl_mem_iff hω (by prove_def) (by prove_def)).trans (ae_mem_iff hA)

/-- The images of the elements of a set of size less than `κ` are all the elements of its image. -/
theorem mem_jm_of_sizeLt {x z : V} (hx : SizeLt x κ) :
    z ∈ jm U κ X x ↔ ∃ y, y ∈ x ∧ z = jm U κ X y := by
  rw [hU.mem_jm hω]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨y, hy, h⟩ := hU.ae_const hω hx (F := app g) (by prove_def) hg
    refine ⟨y, hy, ?_⟩
    rw [hU.uval_eq_ucl hω]
    exact (hU.ucl_eq_iff hω (by prove_def) (by prove_def)).2 h
  · rintro ⟨y, hy, rfl⟩
    exact (hU.mem_jm hω).1 ((hU.jm_mem_iff hω).2 hy)

/-- The collapsed ultrapower contains the families indexed by `X` of its elements. -/
theorem repl_uval_eq (f : V) : repl X (fun x => uval U κ X (app f x)) =
    ucl U κ X fun s => repl s fun x => app (app f x) s := ext fun z => by
  rw [mem_repl, hU.mem_ucl hω (by prove_def)]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨app f x, hU.ae_mono (by prove_def) (by prove_def) (hU.ae_fine hx) fun s _ hs =>
      (mem_repl).2 ⟨x, hs, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, hx, h⟩ := hU.ae_normal hω (R := fun x s => app g s = app (app f x) s) (by prove_def)
      (hU.ae_mono (by prove_def) (by prove_def) hg fun s _ hs => (mem_repl).1 hs)
    exact ⟨x, hx, (hU.uval_eq_iff hω).2 h⟩

omit hU hω in
/-- A nonempty set of size at most that of `X`, whose elements are represented by functions with the
property `Q`, is a family indexed by `X` of such elements. -/
theorem exists_family {Q : V → Prop} (hQ : DP fun c : Fin 1 → V => Q (c 0)) {y : V}
    (hy : ∀ z, z ∈ y → ∃ f, Q f ∧ z = uval U κ X f) (h : y ≼ᶜ X) (h0 : ∃ a, a ∈ y) :
    ∃ f, (∀ x, x ∈ X → Q (app f x)) ∧ y = repl X fun x => uval U κ X (app f x) := by
  have hQ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Q (f c) := fun hf => DP.comp₁ hQ hf
  obtain ⟨a, ha⟩ := h0
  obtain ⟨e, he, he'⟩ := exists_surj_of_leC h ha
  obtain ⟨f, -, hf⟩ := exists_fn (R := fun x f => Q f ∧ app e x = uval U κ X f) X fun x hx =>
    hy _ (he.app_mem hx)
  refine ⟨f, fun x hx => (hf x hx).1, ext fun z => ?_⟩
  rw [mem_repl]
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := he' z hz
    exact ⟨x, hx, (hf x hx).2⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← (hf x hx).2]; exact he.app_mem hx

/-- The collapsed ultrapower contains each of its subsets of size at most that of `X`. -/
theorem inUlt_of_leC {y : V} (hy : ∀ z, z ∈ y → InUlt U κ X z) (h : y ≼ᶜ X) : InUlt U κ X y := by
  by_cases h0 : ∃ a, a ∈ y
  · obtain ⟨f, -, hf⟩ := exists_family (Q := fun _ => True) (by prove_def)
      (fun z hz => let ⟨f, hf⟩ := hy z hz; ⟨f, trivial, hf⟩) h h0
    rw [hf, hU.repl_uval_eq hω f]
    exact inUlt_ucl _
  · rw [show y = ∅ from eq_empty_iff.2 fun z hz => h0 ⟨z, hz⟩]
    exact hU.inUlt_of_isOrd hω isOrd_empty

/-- The collapsed ultrapower contains the transitive sets of size at most that of `X`. -/
theorem inUlt_of_isTrans {t : V} (ht : IsTrans t) (h : t ≼ᶜ X) : InUlt U κ X t := by
  refine hU.inUlt_of_leC hω (fun z hz => ?_) h
  refine mem_induction (P := fun z => z ∈ t → InUlt U κ X z) (by prove_def) (fun z ih hz => ?_) z hz
  exact hU.inUlt_of_leC hω (fun w hw => ih w hw (ht z hz w hw)) ((leC_of_subset (ht z hz)).trans h)

/-- The collapsed ultrapower contains the sets whose transitive closure has size at most that of
`X`. -/
theorem inUlt_of_tc {y : V} (h : tc y ≼ᶜ X) : InUlt U κ X y :=
  hU.inUlt_of_leC hω (fun _ hz => hU.inUlt_of_mem hω (hU.inUlt_of_isTrans hω (isTrans_tc y) h)
    (subset_tc y _ hz)) ((leC_of_subset (subset_tc y)).trans h)

/-! ### The critical point -/

variable (hκ : IsInacc κ)

include hκ

/-- The embedding is the identity on `Vs κ`. -/
theorem jm_eq_self {x : V} (hx : x ∈ Vs κ) : jm U κ X x = x := by
  refine mem_induction (P := fun x => x ∈ Vs κ → jm U κ X x = x) (by prove_def)
    (fun x ih hx => ?_) x hx
  have h1 : ∀ y, y ∈ x → jm U κ X y = y := fun y hy => ih y hy (isTrans_Vs hκ.1.1.1 x hx y hy)
  refine ext fun z => ?_
  rw [hU.mem_jm_of_sizeLt hω (hκ.sizeLt_of_mem hx)]
  exact ⟨fun ⟨y, hy, h⟩ => by rw [h, h1 y hy]; exact hy, fun hz => ⟨z, hz, (h1 z hz).symm⟩⟩

theorem jm_eq_self_of_mem {α : V} (hα : α ∈ κ) : jm U κ X α = α :=
  hU.jm_eq_self hω hκ ((mem_Vs hκ.1.1.1).2 (by rwa [rk_ord (hκ.1.1.1.mem hα)]))

/-- The sets of hereditary size at most that of `X` are represented by functions into `Vs κ`. -/
theorem exists_uval_Vs {y : V} (h : tc y ≼ᶜ X) :
    ∃ f, (∀ s, s ∈ Pk κ X → app f s ∈ Vs κ) ∧ y = uval U κ X f := by
  refine mem_induction (P := fun y => tc y ≼ᶜ X →
    ∃ f, (∀ s, s ∈ Pk κ X → app f s ∈ Vs κ) ∧ y = uval U κ X f) (by prove_def)
    (fun y ih h => ?_) y h
  have h0V : ∅ ∈ Vs κ := ord_mem_Vs hκ.1.1 (empty_mem_lim hκ.1.1)
  by_cases h0 : ∃ a, a ∈ y
  · obtain ⟨f, hf, hy⟩ := exists_family (U := U) (κ := κ)
      (Q := fun f => ∀ s, s ∈ Pk κ X → app f s ∈ Vs κ) (by prove_def)
      (fun z hz => ih z hz ((leC_of_subset (tc_mono (subset_tc y _ hz))).trans h))
      ((leC_of_subset (subset_tc y)).trans h) h0
    refine ⟨lam (Pk κ X) fun s => repl s fun x => app (app f x) s, fun s hs => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := mem_Pk.1 hs
      rw [app_lam hs]
      refine hκ.smallCard.mem_Vs (SmallCard.repl (by prove_def) h2) fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hz
      exact hf x (h1 x hx) s hs
    · rw [hy]; exact hU.repl_uval_eq hω f
  · have hy : y = ∅ := eq_empty_iff.2 fun z hz => h0 ⟨z, hz⟩
    refine ⟨lam (Pk κ X) fun _ => ∅, fun s hs => by rwa [app_lam hs], ?_⟩
    rw [hy]; exact (hU.jm_eq_self hω hκ h0V).symm

variable (hX : κ ⊆ X)

include hX

/-- The trace on `κ` represents `κ`. -/
theorem ucl_inter_eq : ucl U κ X (fun s => s ∩ κ) = κ := ext fun z => by
  rw [hU.mem_ucl hω (by prove_def)]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, -, h⟩ := hU.ae_eq_of_mem hω (F := app g) (by prove_def)
      (hU.ae_mono (by prove_def) (by prove_def) hg fun s _ hs => (mem_inter.1 hs).1)
    obtain ⟨s, -, h1, h2⟩ := hU.ae_exists (by prove_def)
      (hU.ae_and hω (by prove_def) (by prove_def) hg h)
    have hx : x ∈ κ := h2 ▸ (mem_inter.1 h1).2
    have h3 : uval U κ X g = jm U κ X x := by
      rw [hU.uval_eq_ucl hω]
      exact (hU.ucl_eq_iff hω (by prove_def) (by prove_def)).2 h
    rw [h3, hU.jm_eq_self_of_mem hω hκ hx]
    exact hx
  · intro hz
    refine ⟨lam (Pk κ X) fun _ => z, hU.ae_mono (by prove_def) (by prove_def)
      (hU.ae_fine (hX z hz)) fun s hs h => ?_, (hU.jm_eq_self_of_mem hω hκ hz).symm⟩
    rw [app_lam hs]; exact mem_inter.2 ⟨h, hz⟩

/-- The trace on `κ` is almost everywhere an element of `κ`. -/
theorem ae_inter_mem : AEs U κ X fun s => s ∩ κ ∈ κ := by
  refine hU.ae_mono (by prove_def) (by prove_def) (hU.ae_isOrd_inter hω hκ.1.1.1 hX fun β hβ =>
    ⟨β, hβ, .refl _⟩) fun s hs h => ?_
  refine h.mem_of_subset hκ.1.1.1 (fun z hz => (mem_inter.1 hz).2) fun he => ?_
  obtain ⟨γ, hγ, h1⟩ := (mem_Pk.1 hs).2
  exact hκ.1.isCard.2 γ hγ
    ((leC_of_subset fun z hz => (mem_inter.1 (by rw [he]; exact hz : z ∈ s ∩ κ)).1).trans h1)

/-- The critical point of the embedding is `κ`. -/
theorem mem_jm_self : κ ∈ jm U κ X κ := by
  have h := (hU.ucl_mem_iff hω (F := fun s => s ∩ κ) (G := fun _ => κ) (by prove_def)
    (by prove_def)).2 (hU.ae_inter_mem hω hκ hX)
  rwa [hU.ucl_inter_eq hω hκ hX] at h

end IsNormalMeasure

end SetModel
