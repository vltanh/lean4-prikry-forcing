module

public import SetModel.Determinacy.PartitionMeasures
public import PrikryForcing.Basic.PrikryType

/-!
# Iterations with nonstationary support

The iteration of Prikry-type forcings with nonstationary support of Ben-Neria and Unger. The
iterand at a stage `β` is given by its two forcing relations: the set `L` of the triples
`(p, (x, y))` such that the condition `p` of the iteration up to `β` forces `x ≤ y`, and the set `S`
of the triples such that `p` forces `x ≤* y`. Then `p` forces that `x` is a condition if and only
if it forces `x ≤* x`. The data of an iteration is a function `D` with the values `D β = (L, S)`,
whose domain is the set of the active stages; the iterands at the other stages are trivial.

* `IsCond D α p`: the condition `p` of the iteration `P_α` is a partial function on `α` with
  nonstationary support (`NonstatSupp`), such that `p ↾ β` forces that `p β` is a condition of the
  iterand at `β`, for every `β` in the support.
* `nsP D α`, `nsR D α`, `nsS D α`: the set of conditions, the order and the direct extension order.
  If `p ≤ q`, then `p ↾ β` forces `p β ≤ q β` for all `β` in the support of `q`, and `p β ≤* q β`
  for all but finitely many of them.
* `IsIterand P R L S`: the relations `L` and `S` are those of a name of a preorder with a direct
  extension order, with sufficiently many names of conditions.
* `NSData D`: the data of an iteration whose active stages are inaccessible.
* `NSData.splice_mem`: an extension of the initial segment `p ↾ β` of a condition `p` and the rest
  of `p` form a condition.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {D P R L S α β γ δ p q r s u x y z a b : V}

/-! ### The data of an iteration -/

/-- The condition `p` forces `x ≤ y` for the iterand at `β`. -/
def FL (D β p x y : V) : Prop := opair p (opair x y) ∈ pfst (app D β)

/-- The condition `p` forces `x ≤* y` for the iterand at `β`. -/
def FS (D β p x y : V) : Prop := opair p (opair x y) ∈ psnd (app D β)

@[defn] protected theorem DP.fL {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) (hl : DT l) : DP fun c => FL (f c) (g c) (h c) (k c) (l c) := by
  unfold SetModel.FL; prove_def

@[defn] protected theorem DP.fS {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) (hl : DT l) : DP fun c => FS (f c) (g c) (h c) (k c) (l c) := by
  unfold SetModel.FS; prove_def

/-- The names of conditions of the iterand at `β`. -/
noncomputable def nam (D β : V) : V := dom (ran (psnd (app D β)))

@[defn] protected theorem DT.nam {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => nam (f c) (g c) := by unfold SetModel.nam; prove_def

theorem mem_nam : x ∈ nam D β ↔ ∃ p y, FS D β p x y := by
  simp only [nam, mem_dom, mem_ran, FS]
  exact exists_comm

/-- There are no names of conditions at a stage that is not active. -/
theorem nam_eq_empty (h : β ∉ dom D) : nam D β = ∅ := eq_empty_iff.2 fun x hx => by
  obtain ⟨p, y, h1⟩ := mem_nam.1 hx
  rw [FS, app_eq_empty h, psnd] at h1
  obtain ⟨z, hz, -⟩ := mem_sUnion.1 h1
  obtain ⟨w, hw, -⟩ := mem_sUnion.1 ((mem_sep).1 hz).1
  exact notMem_empty w hw

/-- The set `s` is not stationary in any inaccessible cardinal `β ⊆ α`. -/
def NonstatSupp (α s : V) : Prop :=
  ∀ β, IsInacc β → β ⊆ α → ∃ C, IsClub β C ∧ ∀ ξ, ξ ∈ C → ξ ∉ s

@[defn] protected theorem DP.nonstatSupp {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => NonstatSupp (f c) (g c) := by unfold SetModel.NonstatSupp; prove_def

/-- `p` is a condition of the iteration of length `α`. -/
def IsCond (D α p : V) : Prop :=
  IsPFn p ∧ (∀ β, β ∈ dom p → β ∈ α ∧ β ∈ dom D) ∧ NonstatSupp α (dom p) ∧
    ∀ β, β ∈ dom p → FS D β (rst p β) (app p β) (app p β)

@[defn] protected theorem DP.isCond {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsCond (f c) (g c) (h c) := by unfold SetModel.IsCond; prove_def

/-- The conditions of the iteration of length `α`. -/
noncomputable def nsP (D α : V) : V :=
  sep (power (prod α (bigU α fun β => nam D β))) fun p => IsCond D α p

@[defn] protected theorem DT.nsP {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => nsP (f c) (g c) := by unfold SetModel.nsP; prove_def

theorem mem_nsP : p ∈ nsP D α ↔ IsCond D α p := by
  rw [nsP, mem_sep, mem_power]
  refine and_iff_right_of_imp fun h z hz => ?_
  obtain ⟨β, hβ, rfl⟩ := (IsFn.mem_iff h.1).1 hz
  exact opair_mem_prod.2 ⟨(h.2.1 β hβ).1,
    (mem_bigU).2 ⟨β, (h.2.1 β hβ).1, mem_nam.2 ⟨_, _, h.2.2.2 β hβ⟩⟩⟩

/-- The order of the iteration of length `α`. -/
noncomputable def nsR (D α : V) : V := sep (prod (nsP D α) (nsP D α)) fun z =>
  (∀ β, β ∈ dom (psnd z) → β ∈ dom (pfst z) ∧
    FL D β (rst (pfst z) β) (app (pfst z) β) (app (psnd z) β)) ∧
  ∃ b, b ∈ fins (dom (psnd z)) ∧ ∀ β, β ∈ dom (psnd z) → β ∉ b →
    FS D β (rst (pfst z) β) (app (pfst z) β) (app (psnd z) β)

/-- The direct extension order of the iteration of length `α`. -/
noncomputable def nsS (D α : V) : V := sep (prod (nsP D α) (nsP D α)) fun z =>
  ∀ β, β ∈ dom (psnd z) → β ∈ dom (pfst z) ∧
    FS D β (rst (pfst z) β) (app (pfst z) β) (app (psnd z) β)

@[defn] protected theorem DT.nsR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => nsR (f c) (g c) := by unfold SetModel.nsR; prove_def

@[defn] protected theorem DT.nsS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => nsS (f c) (g c) := by unfold SetModel.nsS; prove_def

/-- `p ≤ q` in the iteration of length `α`. -/
def NLe (D α p q : V) : Prop := Le (nsP D α) (nsR D α) p q

/-- `p ≤* q` in the iteration of length `α`. -/
def SLe (D α p q : V) : Prop := Le (nsP D α) (nsS D α) p q

@[defn] protected theorem DP.nLe {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => NLe (f c) (g c) (h c) (k c) := by unfold SetModel.NLe; prove_def

@[defn] protected theorem DP.sLe {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => SLe (f c) (g c) (h c) (k c) := by unfold SetModel.SLe; prove_def

theorem nLe_iff : NLe D α p q ↔ IsCond D α p ∧ IsCond D α q ∧
    (∀ β, β ∈ dom q → β ∈ dom p ∧ FL D β (rst p β) (app p β) (app q β)) ∧
    ∃ b, b ∈ fins (dom q) ∧ ∀ β, β ∈ dom q → β ∉ b → FS D β (rst p β) (app p β) (app q β) := by
  rw [NLe, Le, nsR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, mem_nsP, mem_nsP]
  tauto

theorem sLe_iff : SLe D α p q ↔ IsCond D α p ∧ IsCond D α q ∧
    ∀ β, β ∈ dom q → β ∈ dom p ∧ FS D β (rst p β) (app p β) (app q β) := by
  rw [SLe, Le, nsS, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, mem_nsP, mem_nsP]
  tauto

/-- The sets `L` and `S` are the forcing relations of the two orders of a `(P, R)`-name of a
preorder with a direct extension order: they are preserved by extensions and determined by dense
sets, and a family of names of conditions, on compatible parts of an open set equal, can be mixed.
-/
structure IsIterand (P R L S : V) : Prop where
  /-- The relation `L` relates conditions of the iterand. -/
  refl_of_L : ∀ p x y : V, opair p (opair x y) ∈ L →
    p ∈ P ∧ opair p (opair x x) ∈ S ∧ opair p (opair y y) ∈ S
  /-- Direct extensions are extensions. -/
  L_of_S : ∀ p x y : V, opair p (opair x y) ∈ S → opair p (opair x y) ∈ L
  /-- The relation `L` is preserved by extensions. -/
  mono_L : ∀ p q x y : V, opair p (opair x y) ∈ L → Le P R q p → opair q (opair x y) ∈ L
  /-- The relation `S` is preserved by extensions. -/
  mono_S : ∀ p q x y : V, opair p (opair x y) ∈ S → Le P R q p → opair q (opair x y) ∈ S
  /-- The relation `L` is determined by dense sets. -/
  dense_L : ∀ p x y : V, p ∈ P → (∀ q, Le P R q p → ∃ r, Le P R r q ∧ opair r (opair x y) ∈ L) →
    opair p (opair x y) ∈ L
  /-- The relation `S` is determined by dense sets. -/
  dense_S : ∀ p x y : V, p ∈ P → (∀ q, Le P R q p → ∃ r, Le P R r q ∧ opair r (opair x y) ∈ S) →
    opair p (opair x y) ∈ S
  /-- The order is transitive. -/
  trans_L : ∀ p x y z : V, opair p (opair x y) ∈ L → opair p (opair y z) ∈ L →
    opair p (opair x z) ∈ L
  /-- The direct extension order is transitive. -/
  trans_S : ∀ p x y z : V, opair p (opair x y) ∈ S → opair p (opair y z) ∈ S →
    opair p (opair x z) ∈ S
  /-- Names of conditions can be mixed. -/
  mix : ∀ B : V, (∀ p x, opair p x ∈ B → opair p (opair x x) ∈ S) →
    (∀ p q r x y, opair p x ∈ B → opair q y ∈ B → Le P R r p → Le P R r q → x = y) →
    ∃ z, (∀ p, p ∈ P → opair p (opair z z) ∈ S) ∧
      ∀ p x, opair p x ∈ B → opair p (opair z x) ∈ S ∧ opair p (opair x z) ∈ S

@[defn] protected theorem DP.isIterand {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => IsIterand (f c) (g c) (h c) (k c) := by
  refine (by prove_def : DP fun c =>
    (∀ p x y : V, opair p (opair x y) ∈ h c →
      p ∈ f c ∧ opair p (opair x x) ∈ k c ∧ opair p (opair y y) ∈ k c) ∧
    (∀ p x y : V, opair p (opair x y) ∈ k c → opair p (opair x y) ∈ h c) ∧
    (∀ p q x y : V, opair p (opair x y) ∈ h c → Le (f c) (g c) q p → opair q (opair x y) ∈ h c) ∧
    (∀ p q x y : V, opair p (opair x y) ∈ k c → Le (f c) (g c) q p → opair q (opair x y) ∈ k c) ∧
    (∀ p x y : V, p ∈ f c → (∀ q, Le (f c) (g c) q p → ∃ r, Le (f c) (g c) r q ∧
      opair r (opair x y) ∈ h c) → opair p (opair x y) ∈ h c) ∧
    (∀ p x y : V, p ∈ f c → (∀ q, Le (f c) (g c) q p → ∃ r, Le (f c) (g c) r q ∧
      opair r (opair x y) ∈ k c) → opair p (opair x y) ∈ k c) ∧
    (∀ p x y z : V, opair p (opair x y) ∈ h c → opair p (opair y z) ∈ h c →
      opair p (opair x z) ∈ h c) ∧
    (∀ p x y z : V, opair p (opair x y) ∈ k c → opair p (opair y z) ∈ k c →
      opair p (opair x z) ∈ k c) ∧
    ∀ B : V, (∀ p x, opair p x ∈ B → opair p (opair x x) ∈ k c) →
      (∀ p q r x y, opair p x ∈ B → opair q y ∈ B → Le (f c) (g c) r p → Le (f c) (g c) r q →
        x = y) →
      ∃ z, (∀ p, p ∈ f c → opair p (opair z z) ∈ k c) ∧
        ∀ p x, opair p x ∈ B → opair p (opair z x) ∈ k c ∧ opair p (opair x z) ∈ k c).congr
    fun c => ⟨fun h => ?_, fun h => ?_⟩
  · exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The data of an iteration with nonstationary support: the active stages are inaccessible, and the
names of the conditions of the iterand at `β` are in `V_γ` for all inaccessible `γ` above `β`. -/
structure NSData (D : V) : Prop where
  /-- The active stages are inaccessible. -/
  inacc : ∀ β : V, β ∈ dom D → IsInacc β
  /-- The data at an active stage are the forcing relations of a name. -/
  iterand : ∀ β : V, β ∈ dom D → IsIterand (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β))
  /-- There are few names of conditions. -/
  small : ∀ β : V, β ∈ dom D → ∀ γ : V, IsInacc γ → β ∈ γ → nam D β ∈ Vs γ

/-! ### Supports -/

theorem NonstatSupp.mono (h : NonstatSupp α s) (hβ : β ⊆ α) (ha : a ⊆ s) : NonstatSupp β a :=
  fun γ hγ hγβ => let ⟨C, hC, h1⟩ := h γ hγ (Subset.trans hγβ hβ)
    ⟨C, hC, fun ξ hξ h2 => h1 ξ hξ (ha ξ h2)⟩

/-- The elements of `γ` above `β ∈ γ` form a club. -/
theorem isClub_above (hγ : IsInacc γ) (hβ : β ∈ γ) : IsClub γ (sep γ fun ξ => β ∈ ξ) := by
  have hO : IsOrd γ := hγ.1.1.1
  have hm : ∀ ξ, ξ ∈ sep γ (fun ξ => β ∈ ξ) ↔ ξ ∈ γ ∧ β ∈ ξ := fun ξ => mem_sep
  refine ⟨fun ξ hξ => ((hm ξ).1 hξ).1, fun ξ hξ => ?_, fun ξ hξ h0 h => (hm ξ).2 ⟨hξ, ?_⟩⟩
  · have h1 := hO.union_mem hξ hβ
    have h2 := hγ.1.1.2.2 _ h1
    have h3 : ∀ {ζ}, ζ ∈ γ → ζ ⊆ ξ ∪ β → ζ ∈ succ (ξ ∪ β) := fun hζ h =>
      ((hO.mem hζ).mem_succ_iff (hO.mem h1)).2 h
    exact ⟨_, (hm _).2 ⟨h2, h3 hβ fun z hz => mem_union.2 (.inr hz)⟩,
      h3 hξ fun z hz => mem_union.2 (.inl hz)⟩
  · obtain ⟨ζ, hζ⟩ := h0
    obtain ⟨η, hη, hηξ, -⟩ := h ζ hζ
    exact (hO.mem hξ).trans ((hm η).1 hη).2 hηξ

/-- Two sets with nonstationary support, the first one below `β` and the second one above. -/
theorem NonstatSupp.union (hβ : IsOrd β) (ha : NonstatSupp β a)
    (hb : NonstatSupp α b) (hs : ∀ ξ, ξ ∈ s → (ξ ∈ β ∧ ξ ∈ a) ∨ (ξ ∉ β ∧ ξ ∈ b)) :
    NonstatSupp α s := fun γ hγ hγα => by
  have hγO : IsOrd γ := hγ.1.1.1
  rcases hβ.mem_or_subset hγO with h | h
  · obtain ⟨C, hC, h1⟩ := hb γ hγ hγα
    refine ⟨_, hC.inter hγ.smallCard (isClub_above hγ h), fun ξ hξ hξs => ?_⟩
    obtain ⟨h2, h3⟩ := mem_inter.1 hξ
    rcases hs ξ hξs with h4 | h4
    · exact mem_asymm ((mem_sep).1 h3).2 h4.1
    · exact h1 ξ h2 h4.2
  · obtain ⟨C, hC, h1⟩ := ha γ hγ h
    refine ⟨C, hC, fun ξ hξ hξs => ?_⟩
    rcases hs ξ hξs with h4 | h4
    · exact h1 ξ hξ h4.2
    · exact h4.1 (h ξ (hC.1 ξ hξ))

/-! ### Conditions -/

theorem isCond_empty : IsCond D α ∅ :=
  ⟨isPFn_empty, fun _ h => (notMem_dom_empty h).elim, fun β hβ _ =>
    ⟨β, isClub_self hβ.smallCard, fun _ _ h => notMem_dom_empty h⟩,
    fun _ h => (notMem_dom_empty h).elim⟩

theorem IsCond.rst (h : IsCond D α p) (hβ : β ⊆ α) (hO : IsOrd β) :
    IsCond D β (SetModel.rst p β) := by
  refine ⟨h.1.rst β, fun γ hγ => ?_, h.2.2.1.mono hβ fun γ hγ => (mem_dom_rst.1 hγ).1,
    fun γ hγ => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_dom_rst.1 hγ
    exact ⟨h2, (h.2.1 γ h1).2⟩
  · obtain ⟨h1, h2⟩ := mem_dom_rst.1 hγ
    rw [rst_rst (hO.1 γ h2), app_rst h2]
    exact h.2.2.2 γ h1

/-- A condition of an initial segment is a condition. -/
theorem IsCond.of_subset (h : IsCond D β p) (hβ : β ⊆ α) (hO : IsOrd β) :
    IsCond D α p := by
  refine ⟨h.1, fun γ hγ => ⟨hβ γ (h.2.1 γ hγ).1, (h.2.1 γ hγ).2⟩, ?_, h.2.2.2⟩
  exact h.2.2.1.union hO (isCond_empty (D := D)).2.2.1 fun ξ hξ => .inl ⟨(h.2.1 ξ hξ).1, hξ⟩

theorem IsCond.dom_subset (h : IsCond D α p) : dom p ⊆ α := fun β hβ => (h.2.1 β hβ).1

theorem IsCond.rst_self (h : IsCond D α p) : SetModel.rst p α = p := h.1.rst_eq h.dom_subset

/-- To prove that a partial function `p` is a condition, one may assume at a stage `β` of the
support that `p ↾ β` is one. -/
theorem isCond_of (hα : IsOrd α) (hp : IsPFn p) (hd : ∀ β, β ∈ dom p → β ∈ α ∧ β ∈ dom D)
    (hs : NonstatSupp α (dom p)) (h : ∀ β, β ∈ dom p → IsCond D β (rst p β) →
      FS D β (rst p β) (app p β) (app p β)) : IsCond D α p := by
  have key : ∀ β, IsOrd β → β ⊆ α → IsCond D β (rst p β) := fun β hO => by
    refine IsOrd.induction (P := fun β => β ⊆ α → IsCond D β (rst p β)) (fun β hO ih hβ => ?_) hO
    refine ⟨hp.rst β, fun γ hγ => ?_, hs.mono hβ fun γ hγ => (mem_dom_rst.1 hγ).1, fun γ hγ => ?_⟩
    · obtain ⟨h1, h2⟩ := mem_dom_rst.1 hγ
      exact ⟨h2, (hd γ h1).2⟩
    · obtain ⟨h1, h2⟩ := mem_dom_rst.1 hγ
      rw [rst_rst (hO.1 γ h2), app_rst h2]
      exact h γ h1 (ih γ h2 (hα.1 γ (hβ γ h2)))
  exact ⟨hp, hd, hs, fun β hβ => h β hβ (key β (hα.mem (hd β hβ).1) (hα.1 β (hd β hβ).1))⟩

/-! ### The orders -/

theorem NLe.left (h : NLe D α p q) : IsCond D α p := (nLe_iff.1 h).1

theorem NLe.right (h : NLe D α p q) : IsCond D α q := (nLe_iff.1 h).2.1

theorem SLe.left (h : SLe D α p q) : IsCond D α p := (sLe_iff.1 h).1

theorem SLe.right (h : SLe D α p q) : IsCond D α q := (sLe_iff.1 h).2.1

theorem NLe.rst (h : NLe D α p q) (hβ : β ⊆ α) (hO : IsOrd β) :
    NLe D β (rst p β) (rst q β) := by
  obtain ⟨h1, h2, h3, b, hb, h4⟩ := nLe_iff.1 h
  have hr : ∀ γ, γ ∈ dom (SetModel.rst q β) → SetModel.rst (SetModel.rst p β) γ = SetModel.rst p γ ∧
      app (SetModel.rst p β) γ = app p γ ∧ app (SetModel.rst q β) γ = app q γ := fun γ hγ => by
    have h2 := (mem_dom_rst.1 hγ).2
    exact ⟨rst_rst (hO.1 γ h2), app_rst h2, app_rst h2⟩
  refine nLe_iff.2 ⟨h1.rst hβ hO, h2.rst hβ hO, fun γ hγ => ?_, b ∩ β, ?_, fun γ hγ hγb => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := hr γ hγ
    obtain ⟨h5, h6⟩ := mem_dom_rst.1 hγ
    rw [e1, e2, e3, mem_dom_rst]
    exact ⟨⟨(h3 γ h5).1, h6⟩, (h3 γ h5).2⟩
  · refine mem_fins_of_subset (fins_of_subset hb fun z hz => (mem_inter.1 hz).1) fun z hz => ?_
    obtain ⟨h5, h6⟩ := mem_inter.1 hz
    exact mem_dom_rst.2 ⟨fins_subset hb z h5, h6⟩
  · obtain ⟨e1, e2, e3⟩ := hr γ hγ
    obtain ⟨h5, h6⟩ := mem_dom_rst.1 hγ
    rw [e1, e2, e3]
    exact h4 γ h5 fun h7 => hγb (mem_inter.2 ⟨h7, h6⟩)

theorem SLe.rst (h : SLe D α p q) (hβ : β ⊆ α) (hO : IsOrd β) :
    SLe D β (rst p β) (rst q β) := by
  obtain ⟨h1, h2, h3⟩ := sLe_iff.1 h
  refine sLe_iff.2 ⟨h1.rst hβ hO, h2.rst hβ hO, fun γ hγ => ?_⟩
  obtain ⟨h5, h6⟩ := mem_dom_rst.1 hγ
  rw [rst_rst (hO.1 γ h6), app_rst h6, app_rst h6, mem_dom_rst]
  exact ⟨⟨(h3 γ h5).1, h6⟩, (h3 γ h5).2⟩

namespace NSData

variable (hD : NSData D)

include hD

theorem fL (hβ : β ∈ dom D) (h : FS D β p x y) : FL D β p x y := (hD.iterand β hβ).L_of_S p x y h

theorem isOrd_stage (hβ : β ∈ dom D) : IsOrd β := (hD.inacc β hβ).1.1.1

theorem sLe_nLe (h : SLe D α p q) : NLe D α p q := by
  obtain ⟨h1, h2, h3⟩ := sLe_iff.1 h
  exact nLe_iff.2 ⟨h1, h2, fun β hβ => ⟨(h3 β hβ).1, hD.fL (h2.2.1 β hβ).2 (h3 β hβ).2⟩, ∅,
    empty_mem_fins _, fun β hβ _ => (h3 β hβ).2⟩

omit hD in
theorem sLe_refl (h : IsCond D α p) : SLe D α p p :=
  sLe_iff.2 ⟨h, h, fun β hβ => ⟨hβ, h.2.2.2 β hβ⟩⟩

theorem nLe_refl (h : IsCond D α p) : NLe D α p p := hD.sLe_nLe (sLe_refl h)

theorem nLe_trans (hα : IsOrd α) (h : NLe D α p q) (h' : NLe D α q r) : NLe D α p r := by
  obtain ⟨h1, h2, h3, b, hb, h4⟩ := nLe_iff.1 h
  obtain ⟨-, h6, h7, c, hc, h8⟩ := nLe_iff.1 h'
  have hr : ∀ β, β ∈ dom r → NLe D β (SetModel.rst p β) (SetModel.rst q β) := fun β hβ =>
    h.rst (hα.1 β (h6.2.1 β hβ).1) (hα.mem (h6.2.1 β hβ).1)
  refine nLe_iff.2 ⟨h1, h6, fun β hβ => ?_, (b ∩ dom r) ∪ c, ?_, fun β hβ hβb => ?_⟩
  · have hI := hD.iterand β (h6.2.1 β hβ).2
    obtain ⟨h9, h10⟩ := h7 β hβ
    exact ⟨(h3 β h9).1, hI.trans_L _ _ _ _ (h3 β h9).2 (hI.mono_L _ _ _ _ h10 (hr β hβ))⟩
  · refine union_mem_fins (mem_fins_of_subset (fins_of_subset hb fun z hz => (mem_inter.1 hz).1)
      fun z hz => (mem_inter.1 hz).2) hc
  · have hI := hD.iterand β (h6.2.1 β hβ).2
    obtain ⟨h9, h10⟩ := h7 β hβ
    have h11 : β ∉ b := fun h => hβb (mem_union.2 (.inl (mem_inter.2 ⟨h, hβ⟩)))
    have h12 : β ∉ c := fun h => hβb (mem_union.2 (.inr h))
    exact hI.trans_S _ _ _ _ (h4 β h9 h11) (hI.mono_S _ _ _ _ (h8 β hβ h12) (hr β hβ))

theorem sLe_trans (hα : IsOrd α) (h : SLe D α p q) (h' : SLe D α q r) : SLe D α p r := by
  obtain ⟨h1, h2, h3⟩ := sLe_iff.1 h
  obtain ⟨-, h6, h7⟩ := sLe_iff.1 h'
  refine sLe_iff.2 ⟨h1, h6, fun β hβ => ?_⟩
  have hI := hD.iterand β (h6.2.1 β hβ).2
  obtain ⟨h9, h10⟩ := h7 β hβ
  exact ⟨(h3 β h9).1, hI.trans_S _ _ _ _ (h3 β h9).2 (hI.mono_S _ _ _ _ h10
    ((hD.sLe_nLe h).rst (hα.1 β (h6.2.1 β hβ).1) (hα.mem (h6.2.1 β hβ).1)))⟩

/-- The iteration is a poset. -/
theorem isPoset (hα : IsOrd α) : IsPoset (nsP D α) (nsR D α) :=
  ⟨⟨∅, mem_nsP.2 isCond_empty⟩, fun _ hp => hD.nLe_refl (mem_nsP.1 hp),
    fun _ _ _ h h' => hD.nLe_trans hα h h'⟩

/-- The direct extension order is a poset. -/
theorem isPoset_star (hα : IsOrd α) : IsPoset (nsP D α) (nsS D α) :=
  ⟨⟨∅, mem_nsP.2 isCond_empty⟩, fun _ hp => sLe_refl (mem_nsP.1 hp),
    fun _ _ _ h h' => hD.sLe_trans hα h h'⟩

/-! ### Splicing conditions -/

/-- If `u` extends `p ↾ β`, then `u` and the rest of `p` form a condition. -/
theorem splice_mem (hα : IsOrd α) (hβ : IsOrd β) (hβα : β ⊆ α) (hp : IsCond D α p)
    (hu : NLe D β u (rst p β)) : IsCond D α (splice β u p) := by
  obtain ⟨h1, h2, h3, b, hb, h4⟩ := nLe_iff.1 hu
  have hs := h1.1.splice hp.1 β
  refine isCond_of hα hs (fun γ hγ => ?_) (h1.2.2.1.union hβ hp.2.2.1 fun ξ hξ =>
    mem_dom_splice.1 hξ) fun γ hγ hc => ?_
  · rcases mem_dom_splice.1 hγ with ⟨h5, h6⟩ | ⟨-, h6⟩
    exacts [⟨hβα γ h5, (h1.2.1 γ h6).2⟩, hp.2.1 γ h6]
  · rcases mem_dom_splice.1 hγ with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [h1.1.rst_splice_of_subset hp.1 (hβ.1 γ h5), app_splice_of_mem h5]
      exact h1.2.2.2 γ h6
    · have hγα := (hp.2.1 γ h6).1
      have hγO := hα.mem hγα
      have hβγ : β ⊆ γ := (hγO.mem_or_subset hβ).resolve_left h5
      rw [app_splice_of_notMem h5]
      refine (hD.iterand γ (hp.2.1 γ h6).2).mono_S _ _ _ _ (hp.2.2.2 γ h6) (nLe_iff.2 ⟨hc,
        hp.rst (hα.1 γ hγα) hγO, fun δ hδ => ?_, b, ?_, fun δ hδ hδb => ?_⟩)
      · obtain ⟨h7, h8⟩ := mem_dom_rst.1 hδ
        have h9 : SetModel.rst (SetModel.rst (splice β u p) γ) δ = SetModel.rst (splice β u p) δ :=
          rst_rst (hγO.1 δ h8)
        have h10 : δ ∈ dom (SetModel.rst (splice β u p) γ) := by
          rw [mem_dom_rst, mem_dom_splice]
          by_cases h : δ ∈ β
          · exact ⟨.inl ⟨h, (h3 δ (mem_dom_rst.2 ⟨h7, h⟩)).1⟩, h8⟩
          · exact ⟨.inr ⟨h, h7⟩, h8⟩
        refine ⟨h10, ?_⟩
        rw [app_rst h8, app_rst h8]
        by_cases h : δ ∈ β
        · have := (h3 δ (mem_dom_rst.2 ⟨h7, h⟩)).2
          rw [app_rst h] at this
          rwa [h9, h1.1.rst_splice_of_subset hp.1 (hβ.1 δ h), app_splice_of_mem h]
        · have := hc.2.2.2 δ h10
          rw [app_rst h8, app_splice_of_notMem h] at this
          rw [app_splice_of_notMem h]
          exact hD.fL (hp.2.1 δ h7).2 this
      · refine mem_fins_of_subset hb fun z hz => ?_
        obtain ⟨h7, h8⟩ := mem_dom_rst.1 (fins_subset hb z hz)
        exact mem_dom_rst.2 ⟨h7, hβγ z h8⟩
      · obtain ⟨h7, h8⟩ := mem_dom_rst.1 hδ
        have h9 : SetModel.rst (SetModel.rst (splice β u p) γ) δ = SetModel.rst (splice β u p) δ :=
          rst_rst (hγO.1 δ h8)
        rw [app_rst h8, app_rst h8]
        by_cases h : δ ∈ β
        · have := h4 δ (mem_dom_rst.2 ⟨h7, h⟩) hδb
          rw [app_rst h] at this
          rwa [h9, h1.1.rst_splice_of_subset hp.1 (hβ.1 δ h), app_splice_of_mem h]
        · have h10 : δ ∈ dom (SetModel.rst (splice β u p) γ) := by
            rw [mem_dom_rst, mem_dom_splice]; exact ⟨.inr ⟨h, h7⟩, h8⟩
          have := hc.2.2.2 δ h10
          rw [app_rst h8, app_splice_of_notMem h] at this
          rwa [app_splice_of_notMem h]

end NSData

end SetModel
