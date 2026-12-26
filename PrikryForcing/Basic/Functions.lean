module

public import SetModel.SetTheory.Club
public import SetModel.Forcing.Prikry

/-!
# Partial functions and recursion with choices

Partial functions are the functions `p` of the model with an arbitrary domain, `IsPFn p`.

* `splice β u p` is the partial function that agrees with `u` below `β` and with `p` elsewhere.
* `exists_rec`: a function on a set of ordinals can be constructed by recursion, with a choice at
  each step, when each partial construction has an extension.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V] {p q u X a b β γ x y : V}

/-! ### Partial functions -/

/-- `p` is a function. -/
def IsPFn (p : V) : Prop := IsFn p (dom p)

@[defn] protected theorem DP.isPFn {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsPFn (f c) := by
  unfold SetModel.IsPFn; prove_def

theorem IsFn.dom_eq (h : IsFn p X) : dom p = X := IsFunc.dom_eq h

theorem IsFn.isPFn (h : IsFn p X) : IsPFn p := by rw [IsPFn, h.dom_eq]; exact h

theorem IsPFn.ext (hp : IsPFn p) (hq : IsPFn q) (hd : dom p = dom q)
    (h : ∀ x, x ∈ dom p → app p x = app q x) : p = q :=
  IsFn.ext (x := dom p) hp (by rw [hd]; exact hq) h

theorem app_eq_empty (h : x ∉ dom p) : app p x = ∅ := eq_empty_iff.2 fun z hz => by
  obtain ⟨y, hy, -⟩ := mem_sUnion.1 hz
  exact h (mem_dom.2 ⟨y, ((mem_sep).1 hy).2⟩)

@[simp] theorem mem_dom_rst : x ∈ dom (rst p a) ↔ x ∈ dom p ∧ x ∈ a := by
  simp only [mem_dom, opair_mem_rst, exists_and_right]

theorem app_rst (hx : x ∈ a) : app (rst p a) x = app p x := by
  unfold SetModel.app
  congr 1
  refine SetModel.ext fun y => ?_
  rw [mem_sep, mem_sep, mem_ran, mem_ran]
  simp only [opair_mem_rst, hx, and_true]
  exact ⟨fun h => ⟨⟨x, h.2⟩, h.2⟩, fun h => ⟨⟨x, h.2, hx⟩, h.2⟩⟩

theorem IsPFn.rst (hp : IsPFn p) (a : V) : IsPFn (rst p a) := by
  refine isFn_of (fun z hz => ?_) fun x hx => ?_
  · obtain ⟨h1, x, hx, y, rfl⟩ := mem_rst_iff.1 hz
    exact ⟨x, y, mem_dom_rst.2 ⟨mem_dom.2 ⟨y, h1⟩, hx⟩, rfl⟩
  · obtain ⟨h1, h2⟩ := mem_dom_rst.1 hx
    exact ⟨app p x, opair_mem_rst.2 ⟨IsFunc.opair_app_mem hp h1, h2⟩, fun y hy =>
      (IsFunc.opair_mem_iff hp h1).1 (opair_mem_rst.1 hy).1⟩

theorem IsPFn.rst_eq (hp : IsPFn p) (h : dom p ⊆ a) : SetModel.rst p a = p :=
  (hp.rst a).ext hp (SetModel.ext fun x => by
    rw [mem_dom_rst]; exact ⟨fun h => h.1, fun h1 => ⟨h1, h x h1⟩⟩) fun x hx =>
      app_rst (mem_dom_rst.1 hx).2

/-- A restriction of `p` to `a` is determined by the domain and the values on `a`. -/
theorem IsPFn.rst_congr (hp : IsPFn p) (hq : IsPFn q) (hd : ∀ x, x ∈ a → (x ∈ dom p ↔ x ∈ dom q))
    (h : ∀ x, x ∈ a → x ∈ dom p → app p x = app q x) : SetModel.rst p a = SetModel.rst q a :=
  (hp.rst a).ext (hq.rst a) (SetModel.ext fun x => by
    rw [mem_dom_rst, mem_dom_rst]; exact and_congr_left (hd x)) fun x hx => by
      obtain ⟨h1, h2⟩ := mem_dom_rst.1 hx
      rw [app_rst h2, app_rst h2, h x h2 h1]

theorem isPFn_empty : IsPFn (∅ : V) :=
  isFn_of (fun p hp => (notMem_empty p hp).elim) fun x hx => by
    obtain ⟨y, hy⟩ := mem_dom.1 hx; exact (notMem_empty _ hy).elim

theorem notMem_dom_empty : x ∉ dom (∅ : V) := fun h => by
  obtain ⟨y, hy⟩ := mem_dom.1 h; exact notMem_empty _ hy

/-! ### Splicing -/

/-- The function that agrees with `u` below `β`, and with `p` from `β` on. -/
noncomputable def splice (β u p : V) : V := rst u β ∪ rst p (dom p \ β)

@[defn] protected theorem DT.splice {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => splice (f c) (g c) (h c) := by unfold SetModel.splice; prove_def

theorem opair_mem_splice : opair x y ∈ splice β u p ↔
    (x ∈ β ∧ opair x y ∈ u) ∨ (x ∉ β ∧ opair x y ∈ p) := by
  rw [splice, mem_union, opair_mem_rst, opair_mem_rst, mem_sdiff, mem_dom]
  constructor
  · rintro (h | h)
    exacts [.inl h.symm, .inr ⟨h.2.2, h.1⟩]
  · rintro (h | h)
    exacts [.inl h.symm, .inr ⟨h.2, ⟨y, h.2⟩, h.1⟩]

theorem mem_dom_splice : x ∈ dom (splice β u p) ↔ (x ∈ β ∧ x ∈ dom u) ∨ (x ∉ β ∧ x ∈ dom p) := by
  simp only [mem_dom, opair_mem_splice]
  constructor
  · rintro ⟨y, h | h⟩
    exacts [.inl ⟨h.1, y, h.2⟩, .inr ⟨h.1, y, h.2⟩]
  · rintro (⟨h, y, h'⟩ | ⟨h, y, h'⟩)
    exacts [⟨y, .inl ⟨h, h'⟩⟩, ⟨y, .inr ⟨h, h'⟩⟩]

theorem app_splice_of_mem (h : x ∈ β) : app (splice β u p) x = app u x := by
  unfold SetModel.app; congr 1; refine SetModel.ext fun y => ?_
  rw [mem_sep, mem_sep, mem_ran, mem_ran]
  simp only [opair_mem_splice, h, true_and, not_true_eq_false, false_and, or_false]
  exact ⟨fun h => ⟨⟨x, h.2⟩, h.2⟩, fun h' => ⟨⟨x, .inl ⟨h, h'.2⟩⟩, h'.2⟩⟩

theorem app_splice_of_notMem (h : x ∉ β) : app (splice β u p) x = app p x := by
  unfold SetModel.app; congr 1; refine SetModel.ext fun y => ?_
  rw [mem_sep, mem_sep, mem_ran, mem_ran]
  simp only [opair_mem_splice, h, false_and, not_false_eq_true, true_and, false_or]
  exact ⟨fun h => ⟨⟨x, h.2⟩, h.2⟩, fun h' => ⟨⟨x, .inr ⟨h, h'.2⟩⟩, h'.2⟩⟩

theorem IsPFn.splice (hu : IsPFn u) (hp : IsPFn p) (β : V) : IsPFn (splice β u p) := by
  refine isFn_of (fun z hz => ?_) fun x hx => ?_
  · have : ∃ x y, z = opair x y := by
      rcases mem_union.1 hz with h | h <;> obtain ⟨-, x, -, y, rfl⟩ := mem_rst_iff.1 h <;>
        exact ⟨x, y, rfl⟩
    obtain ⟨x, y, rfl⟩ := this
    exact ⟨x, y, mem_dom.2 ⟨y, hz⟩, rfl⟩
  · by_cases h : x ∈ β
    · have h1 := (mem_dom_splice.1 hx).resolve_right fun h' => h'.1 h
      refine ⟨app u x, opair_mem_splice.2 (.inl ⟨h, IsFunc.opair_app_mem hu h1.2⟩), fun y hy => ?_⟩
      exact (IsFunc.opair_mem_iff hu h1.2).1
        ((opair_mem_splice.1 hy).resolve_right fun h' => h'.1 h).2
    · have h1 := (mem_dom_splice.1 hx).resolve_left fun h' => h h'.1
      refine ⟨app p x, opair_mem_splice.2 (.inr ⟨h, IsFunc.opair_app_mem hp h1.2⟩), fun y hy => ?_⟩
      exact (IsFunc.opair_mem_iff hp h1.2).1
        ((opair_mem_splice.1 hy).resolve_left fun h' => h h'.1).2

/-- Below `β` the splice is the restriction of `u`. -/
theorem IsPFn.rst_splice_of_subset (hu : IsPFn u) (hp : IsPFn p) (h : γ ⊆ β) :
    SetModel.rst (SetModel.splice β u p) γ = SetModel.rst u γ :=
  (hu.splice hp β).rst_congr hu (fun x hx => by
    rw [mem_dom_splice]
    exact ⟨fun h' => (h'.resolve_right fun h2 => h2.1 (h x hx)).2, fun h' => .inl ⟨h x hx, h'⟩⟩)
    fun x hx _ => app_splice_of_mem (h x hx)

/-- The splice commutes with restrictions. -/
theorem IsPFn.rst_splice (hu : IsPFn u) (hp : IsPFn p) :
    SetModel.rst (SetModel.splice β u p) γ =
      SetModel.splice β (SetModel.rst u γ) (SetModel.rst p γ) := by
  refine ((hu.splice hp β).rst γ).ext ((hu.rst γ).splice (hp.rst γ) β) (SetModel.ext fun x => ?_)
    fun x hx => ?_
  · rw [mem_dom_rst, mem_dom_splice, mem_dom_splice, mem_dom_rst, mem_dom_rst]; tauto
  · have hγ := (mem_dom_rst.1 hx).2
    rw [app_rst hγ]
    by_cases h : x ∈ β
    · rw [app_splice_of_mem h, app_splice_of_mem h, app_rst hγ]
    · rw [app_splice_of_notMem h, app_splice_of_notMem h, app_rst hγ]

theorem IsPFn.splice_self (hp : IsPFn p) : SetModel.splice β p p = p :=
  (hp.splice hp β).ext hp (SetModel.ext fun x => by rw [mem_dom_splice]; tauto) fun x _ => by
    by_cases h : x ∈ β
    exacts [app_splice_of_mem h, app_splice_of_notMem h]

/-! ### One more value -/

/-- The function `p` with the additional value `y` at `β`. -/
noncomputable def ext1 (p β y : V) : V := p ∪ upair (opair β y) (opair β y)

@[defn] protected theorem DT.ext1 {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => ext1 (f c) (g c) (h c) := by unfold SetModel.ext1; prove_def

theorem opair_mem_ext1 {z : V} : opair x z ∈ ext1 p β y ↔ opair x z ∈ p ∨ (x = β ∧ z = y) := by
  rw [ext1, mem_union, mem_upair, or_self, opair_inj]

theorem mem_dom_ext1 : x ∈ dom (ext1 p β y) ↔ x ∈ dom p ∨ x = β := by
  simp only [mem_dom, opair_mem_ext1]
  exact ⟨fun ⟨z, h⟩ => h.imp (fun h => ⟨z, h⟩) And.left, fun h => h.elim
    (fun ⟨z, h⟩ => ⟨z, .inl h⟩) fun h => ⟨y, .inr ⟨h, rfl⟩⟩⟩

theorem IsPFn.ext1 (hp : IsPFn p) (h : β ∉ dom p) : IsPFn (ext1 p β y) := by
  refine isFn_of (fun z hz => ?_) fun x hx => ?_
  · rcases mem_union.1 hz with h1 | h1
    · obtain ⟨x, hx, rfl⟩ := (IsFn.mem_iff hp).1 h1
      exact ⟨x, _, mem_dom_ext1.2 (.inl hx), rfl⟩
    · rw [mem_upair, or_self] at h1
      exact ⟨β, y, mem_dom_ext1.2 (.inr rfl), h1⟩
  · by_cases h1 : x ∈ dom p
    · refine ⟨app p x, opair_mem_ext1.2 (.inl (IsFunc.opair_app_mem hp h1)), fun z hz => ?_⟩
      rcases opair_mem_ext1.1 hz with h2 | ⟨rfl, -⟩
      exacts [(IsFunc.opair_mem_iff hp h1).1 h2, (h h1).elim]
    · obtain rfl := (mem_dom_ext1.1 hx).resolve_left h1
      refine ⟨y, opair_mem_ext1.2 (.inr ⟨rfl, rfl⟩), fun z hz => ?_⟩
      rcases opair_mem_ext1.1 hz with h2 | ⟨-, rfl⟩
      exacts [(h1 (mem_dom.2 ⟨z, h2⟩)).elim, rfl]

theorem IsPFn.app_ext1_self (hp : IsPFn p) (h : β ∉ dom p) : app (SetModel.ext1 p β y) β = y :=
  ((IsFunc.opair_mem_iff (hp.ext1 h) (mem_dom_ext1.2 (.inr rfl))).1
    (opair_mem_ext1.2 (.inr ⟨rfl, rfl⟩))).symm

theorem IsPFn.app_ext1 (hp : IsPFn p) (h : β ∉ dom p) (hx : x ∈ dom p) :
    app (SetModel.ext1 p β y) x = app p x :=
  ((IsFunc.opair_mem_iff (hp.ext1 h) (mem_dom_ext1.2 (.inl hx))).1
    (opair_mem_ext1.2 (.inl (IsFunc.opair_app_mem hp hx)))).symm

theorem IsPFn.rst_ext1 (hp : IsPFn p) (h : β ∉ dom p) (ha : β ∉ a) :
    SetModel.rst (SetModel.ext1 p β y) a = SetModel.rst p a :=
  (hp.ext1 h).rst_congr hp (fun x hx => by
    rw [mem_dom_ext1]; exact or_iff_left fun h1 => ha (h1 ▸ hx)) fun x hx hx' =>
      hp.app_ext1 h ((mem_dom_ext1.1 hx').resolve_right fun h1 => ha (h1 ▸ hx))

end ZF

/-! ### Recursion with choices -/

section ZFC

variable [IsZFC V] {X Y : V}

/-- A function on a set `X` of ordinals can be constructed by recursion: at each step, the function
constructed so far has a value `y ∈ Y` that satisfies `Φ`. -/
theorem exists_rec (hX : ∀ β, β ∈ X → IsOrd β) {Φ : V → V → V → Prop}
    (h : ∀ β g, β ∈ X → IsFn g (X ∩ β) →
      (∀ γ, γ ∈ X → γ ∈ β → app g γ ∈ Y ∧ Φ γ (rst g γ) (app g γ)) → ∃ y, y ∈ Y ∧ Φ β g y)
    (hΦ : DP fun c : Fin 3 → V => Φ (c 0) (c 1) (c 2) := by prove_def) :
    ∃ f, IsFn f X ∧ ∀ β, β ∈ X → app f β ∈ Y ∧ Φ β (rst f β) (app f β) := by
  have hΦ' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => Φ (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hΦ hf hg hh
  obtain ⟨c, hc⟩ := exists_choice Y
  let H : V → V → V := fun β g => app c (sep Y fun y => Φ β g y)
  have hH : ∀ β g, (∃ y, y ∈ Y ∧ Φ β g y) → H β g ∈ Y ∧ Φ β g (H β g) := fun β g ⟨y, hy, h1⟩ => by
    have hm : ∀ z, z ∈ sep Y (fun y => Φ β g y) ↔ z ∈ Y ∧ Φ β g z := fun z => mem_sep
    exact (hm _).1 (hc _ (fun z hz => ((hm z).1 hz).1) (nonempty_iff.2 ⟨y, (hm y).2 ⟨hy, h1⟩⟩))
  let F : V → V := recV fun β g => H β (rst g X)
  have hF : ∀ β, F β = H β (rst (lam β F) X) := fun β => recV_eq β
  have hf : IsFn (lam X F) X := isFn_lam X
  have hr : ∀ β, β ∈ X → rst (lam β F) X = rst (lam X F) β := fun β _ => by
    have h1 : IsFn (lam β F) β := isFn_lam β
    refine (h1.isPFn.rst X).ext (hf.isPFn.rst β) (SetModel.ext fun x => ?_) fun x hx => ?_
    · rw [mem_dom_rst, mem_dom_rst, h1.dom_eq, hf.dom_eq, and_comm]
    · rw [mem_dom_rst, h1.dom_eq] at hx
      rw [app_rst hx.2, app_rst hx.1, app_lam hx.1, app_lam hx.2]
  refine ⟨lam X F, hf, fun β hβ => ?_⟩
  refine IsOrd.induction (P := fun β => β ∈ X →
    app (lam X F) β ∈ Y ∧ Φ β (rst (lam X F) β) (app (lam X F) β)) (fun β hO ih hβ => ?_)
    (hX β hβ) (by prove_def) hβ
  have h1 : IsFn (rst (lam X F) β) (X ∩ β) := by
    have := hf.isPFn.rst β
    rwa [IsPFn, show dom (rst (lam X F) β) = X ∩ β from SetModel.ext fun x => by
      rw [mem_dom_rst, hf.dom_eq, mem_inter]] at this
  rw [app_lam (F := F) hβ, hF, hr β hβ]
  refine hH _ _ (h β _ hβ h1 fun γ hγ hγβ => ?_)
  rw [app_rst hγβ, rst_rst (hO.1 γ hγβ)]
  exact ih γ hγβ hγ

end ZFC

end SetModel
