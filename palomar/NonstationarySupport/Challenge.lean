module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Satisfiability

/-!
# Iterations of Prikry-type forcings with nonstationary support: statements

**Setting.** `V` is an arbitrary model of ZFC: a structure for the language `L` with one binary
relation symbol `∈` that satisfies `IsZFC`, which lists the axioms of ZFC as statements about `V`.
Separation and replacement range over the predicates that first-order formulas with parameters in
`V` define (`DP`). Every notion of set theory is defined inside `V`: `x ⊆ y`, `opair x y`,
`power x`, `omega` and so on are the inclusion, the pair, the power set and the natural numbers of
`V`, not of Lean. The model need not be well-founded.

**The iteration.** The data of an iteration is a function `D` of `V` whose domain is the set of the
active stages. The value `D β = (L, S)` gives the iterand at `β` by its forcing relations: `L` is
the set of the triples `(p, (x, y))` such that the condition `p` of the iteration up to `β` forces
`x ≤ y`, and `S` is the same for the direct extension order `x ≤* y`. So `p` forces that `x` is a
condition when it forces `x ≤* x`.

* `IsIterand P R L S`: the relations `L` and `S` are those of a name of a preorder with a direct
  extension order. They are preserved by extensions and determined by dense sets, and names of
  conditions can be mixed.
* `NSData D`: the active stages are inaccessible, the values are such relations, and there are few
  names of conditions.
* `IsCond D α p`: `p` is a condition of the iteration `P_α`. It is a partial function on `α`,
  defined at active stages, whose domain is not stationary in any inaccessible `β ≤ α`, and `p ↾ β`
  forces that `p β` is a condition of the iterand, for `β` in the domain.
* `nsP D α`, `nsR D α`, `nsS D α`: the set of conditions, the order and the direct extension order.
  If `p ≤ q`, then `p ↾ β` forces `p β ≤ q β` at all stages `β` of the domain of `q`, and
  `p β ≤* q β` at all but finitely many of them; `p ≤* q` asks for `p β ≤* q β` at all of them. The
  notations `NLe D α` and `SLe D α` are used for the two orders.
* `PrikryProp P R S`: for every open set `W`, every condition has a direct extension `q` such that
  no extension of `q` is in `W`, or `W` is dense below `q`. `IterandPrikry P R L S` says that this
  property is forced for the iterand.
* `NSClosed D E`: for each active stage `β`, `E β` gives a dense set of the direct extension order
  of the iterand in which decreasing sequences of length less than `β` have lower bounds.

**Generic extensions.** `IsGen P R G`: `G` is a `V`-generic filter on the poset `(P, R)`.
`IsGenExt G W i`: the model `W`, with the embedding `i : V → W`, is the generic extension `V[G]`,
the least transitive model of ZFC that contains `V` and `G`. `exists_genExt` and `genExt_unique` say
that it exists, over a countable model, and is unique.

**Theorems.** `prikryProp` and `exists_small_cover` assume that the iterands below `α` are forced to
have the Prikry property (`IterandPrikry`), `exists_fusion` that the iterands have closed dense sets
(`NSClosed`), and the theorems on the extension both.

* `isPoset`: the conditions with the order are a poset.
* `prikryProp`: the iteration has the Prikry property.
* `exists_fusion`: the Fusion Lemma, at an inaccessible length.
* `exists_small_cover`: a direct extension forces a name of an element of `V` into a small set.
* `isInacc_ext`: an inaccessible `α` stays inaccessible in the extension by `P_α`.
* `exists_club_subset`, `statO_ext`: every club of `α` in the extension contains a club of `V`, and
  stationary subsets of `α` remain stationary.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

/-! ### Definitions -/

namespace SetModel

section

open FirstOrder FirstOrder.Language

/-- The only relation symbol of the language of set theory. -/
inductive Rel : ℕ → Type
  | mem : Rel 2

/-- The language of set theory. -/
def L : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- Membership in a structure for the language of set theory. -/
instance instMembership : Membership V V :=
  ⟨fun y x => Structure.RelMap (L := L) (M := V) Rel.mem ![x, y]⟩

/-- `P` is definable over `V`, with parameters. -/
def DP {n : ℕ} (P : (Fin n → V) → Prop) : Prop :=
  (Set.univ : Set V).Definable L {c | P c}

/-- The laws of Zermelo set theory with foundation, as statements about `V`. -/
class IsZ (V : Type u) [L.Structure V] : Prop where
  ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  pair : ∀ x y : V, ∃ p : V, ∀ z, z ∈ p ↔ z = x ∨ z = y
  union : ∀ x : V, ∃ u : V, ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y
  power : ∀ x : V, ∃ p : V, ∀ y, y ∈ p ↔ ∀ z, z ∈ y → z ∈ x
  infinity : ∃ w : V, (∃ e, e ∈ w ∧ ∀ z, z ∉ e) ∧
    ∀ x, x ∈ w → ∃ y, y ∈ w ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x
  foundation : ∀ x : V, (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x
  sep : ∀ P : V → Prop, DP (fun c : Fin 1 → V => P (c 0)) → ∀ a : V, ∃ b : V,
    ∀ x, x ∈ b ↔ x ∈ a ∧ P x

/-- The laws of Zermelo-Fraenkel set theory, as statements about `V`. -/
class IsZF (V : Type u) [L.Structure V] : Prop extends IsZ V where
  replacement : ∀ F : V → V → Prop, DP (fun c : Fin 2 → V => F (c 0) (c 1)) → ∀ a : V,
    (∀ x, x ∈ a → ∀ y z, F x y → F x z → y = z) → ∃ b : V, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ F x y

/-- The laws of Zermelo-Fraenkel set theory with choice, as statements about `V`. -/
class IsZFC (V : Type u) [L.Structure V] : Prop extends IsZF V where
  choice : ∀ a : V, (∀ x, x ∈ a → ∃ y, y ∈ x) →
    (∀ x y, x ∈ a → y ∈ a → (∃ z, z ∈ x ∧ z ∈ y) → x = y) →
    ∃ c : V, ∀ x, x ∈ a → ∃ y, ∀ z, z ∈ c ∧ z ∈ x ↔ z = y

instance instHasSubset : HasSubset V := ⟨fun x y => ∀ z, z ∈ x → z ∈ y⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]
variable [IsZ V]

open Classical in
/-- The set of the elements of `a` that satisfy `P`, when `P` is definable. -/
noncomputable def sep (a : V) (P : V → Prop) : V :=
  if h : DP fun c : Fin 1 → V => P (c 0) then (IsZ.sep P h a).choose else a

noncomputable instance instEmptyCollection : EmptyCollection V :=
  ⟨(IsZ.infinity (V := V)).choose_spec.1.choose⟩

/-- The unordered pair. -/
noncomputable def upair (x y : V) : V := (IsZ.pair x y).choose

/-- The union of the elements of `x`. -/
noncomputable def sUnion (x : V) : V := (IsZ.union x).choose

/-- The power set. -/
noncomputable def power (x : V) : V := (IsZ.power x).choose

noncomputable instance instUnion : Union V := ⟨fun x y => sUnion (upair x y)⟩

/-- A set is transitive when it contains the elements of its elements. -/
def IsTrans (t : V) : Prop := ∀ y, y ∈ t → y ⊆ t

/-- The ordered pair of Kuratowski. -/
noncomputable def opair (x y : V) : V := upair (upair x x) (upair x y)

/-- The product of two sets. -/
noncomputable def prod (x y : V) : V :=
  sep (power (power (x ∪ y))) fun p => ∃ a, ∃ b, a ∈ x ∧ b ∈ y ∧ p = opair a b

/-- The domain of a relation. -/
noncomputable def dom (r : V) : V := sep (sUnion (sUnion r)) fun a => ∃ b, opair a b ∈ r

/-- The range of a relation. -/
noncomputable def ran (r : V) : V := sep (sUnion (sUnion r)) fun b => ∃ a, opair a b ∈ r

/-- The value at `x` of the function `f`: the union of all `y` with `⟨x, y⟩ ∈ f`. -/
noncomputable def app (f x : V) : V := sUnion (sep (ran f) fun y => opair x y ∈ f)

/-- `f` is a function from `x` to `y`. -/
def IsFunc (f x y : V) : Prop :=
  f ⊆ prod x y ∧ ∀ a, a ∈ x → ∃ b, opair a b ∈ f ∧ ∀ b', opair a b' ∈ f → b' = b

end

section

variable {V : Type u} [L.Structure V]
variable [IsZ V]

/-- The successor `x ∪ {x}`. -/
noncomputable def succ (x : V) : V := x ∪ upair x x

/-- A set is inductive when it contains `∅` and is closed under successors. -/
def IsInductive (w : V) : Prop := ∅ ∈ w ∧ ∀ x, x ∈ w → succ x ∈ w

/-- The set of natural numbers. -/
noncomputable def omega : V :=
  sep (IsZ.infinity (V := V)).choose fun x => ∀ w : V, IsInductive w → x ∈ w

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- `g` is a function with domain `x`. -/
def IsFn (g x : V) : Prop := IsFunc g x (ran g)

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

open Classical in
/-- The set of the values `F y` for `y ∈ x`, when `F` is definable. -/
noncomputable def repl (x : V) (F : V → V) : V :=
  if h : ∃ b : V, ∀ z, z ∈ b ↔ ∃ y, y ∈ x ∧ z = F y then h.choose else ∅

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]
variable (H : V → V → V)

/-- `f` is a set of correct steps of the recursion given by `H`. -/
def IsAttempt (f : V) : Prop :=
  ∀ x v, opair x v ∈ f → ∃ g, IsFn g x ∧ g ⊆ f ∧ v = H x g

/-- `v` is the value at `x` of the recursion given by `H`. -/
def RecRel (x v : V) : Prop := ∃ f, IsAttempt H f ∧ opair x v ∈ f

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

open Classical in
/-- The operation defined by recursion on membership from `H`. -/
noncomputable def recV (H : V → V → V) (x : V) : V :=
  if h : ∃ v, RecRel H x v then h.choose else ∅

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- `x` is an ordinal: a transitive set of transitive sets. -/
def IsOrd (x : V) : Prop := IsTrans x ∧ ∀ y, y ∈ x → IsTrans y

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- A limit ordinal: nonempty and without a largest element. -/
def IsLim (α : V) : Prop := IsOrd α ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → SetModel.succ β ∈ α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The union of the `F y` for `y ∈ x`. -/
noncomputable def bigU (x : V) (F : V → V) : V := sUnion (repl x F)

/-- The level `V_α` of the cumulative hierarchy. -/
noncomputable def Vs (α : V) : V := recV (fun α g => bigU α fun β => power (app g β)) α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- `f` is an injection from `x` to `y`. -/
def IsInj (f x y : V) : Prop :=
  IsFunc f x y ∧ ∀ a b, a ∈ x → b ∈ x → app f a = app f b → a = b

/-- `x` injects into `y`. -/
def LeC (x y : V) : Prop := ∃ f, IsInj f x y

@[inherit_doc] scoped infix:50 " ≼ᶜ " => LeC

/-- `x` injects into an element of `κ`. -/
def SizeLt (x κ : V) : Prop := ∃ α, α ∈ κ ∧ x ≼ᶜ α

/-- `κ` is an infinite regular cardinal: a limit ordinal in which every function from a smaller
ordinal is bounded. -/
def IsReg (κ : V) : Prop :=
  IsLim κ ∧ ∀ α, α ∈ κ → ∀ f, IsFunc f α κ → ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ β

/-- `κ` is an uncountable strong limit regular cardinal. -/
def IsInacc (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∀ α, α ∈ κ → SizeLt (power α) κ

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- An uncountable regular cardinal such that sets of smaller size are closed under products. -/
def SmallCard (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∀ x y, SizeLt x κ → SizeLt y κ → SizeLt (prod x y) κ

end

section

variable {V : Type u} [L.Structure V] [IsZ V]

/-- `q ≤ p` for the relation `R` on `P`. -/
def Le (P R q p : V) : Prop := q ∈ P ∧ p ∈ P ∧ opair q p ∈ R

/-- `(P, R)` is a forcing notion: `R` is reflexive and transitive on the nonempty set `P`. -/
def IsPoset (P R : V) : Prop :=
  (∃ p, p ∈ P) ∧ (∀ p, p ∈ P → Le P R p p) ∧ ∀ p q r, Le P R p q → Le P R q r → Le P R p r

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The first component of a pair. -/
noncomputable def pfst (x : V) : V := sUnion (sep (sUnion x) fun a => ∃ b, x = opair a b)

/-- The second component of a pair. -/
noncomputable def psnd (x : V) : V := sUnion (sep (sUnion x) fun b => ∃ a, x = opair a b)

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- The set of finite subsets of `X`. -/
noncomputable def fins (X : V) : V := sep (power X) fun s =>
  ∀ C : V, ∅ ∈ C → (∀ t, t ∈ C → ∀ x, x ∈ X → t ∪ upair x x ∈ C) → s ∈ C

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- Every function `μ → μ` has a nonzero closure point in `S`. -/
def StatO (μ S : V) : Prop :=
  ∀ f, IsFunc f μ μ → ∃ α, α ∈ S ∧ α ∈ μ ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → app f β ∈ α

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- The structure whose elements are the elements of the class `N`. -/
def classSub (N : V → Prop) : L.Substructure V := ⟨{x | N x}, fun f => f.elim⟩

/-- `G` is a `V`-generic filter on the set `P` of conditions with the order `R`. -/
structure IsGen [IsZF V] (P R : V) (G : Set V) : Prop where
  subset : ∀ p, p ∈ G → p ∈ P
  up : ∀ p q, p ∈ G → Le P R p q → q ∈ G
  dir : ∀ p q, p ∈ G → q ∈ G → ∃ r, r ∈ G ∧ Le P R r p ∧ Le P R r q
  meets : ∀ D : V, (∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p) → ∃ d, d ∈ D ∧ d ∈ G

/-- The model `W`, with the embedding `i` of `V`, is the generic extension `V[G]`: `V` is a
transitive class of `W`, the image of `G` is a set `g` of `W`, and `W` is the only transitive class
of `W` that contains `V` and `g` and satisfies ZFC. -/
structure IsGenExt [IsZFC V] (G : Set V) (W : Type u) [L.Structure W] (i : V → W) : Prop where
  mem_iff : ∀ x y, i x ∈ i y ↔ x ∈ y
  trans : ∀ x w, w ∈ i x → ∃ y, w = i y
  minimal : ∃ g : W, (∀ w, w ∈ g ↔ ∃ p, p ∈ G ∧ w = i p) ∧
    ∀ N : W → Prop, (∀ x y, N x → y ∈ x → N y) → (∀ x, N (i x)) → N g →
      IsZFC (classSub N) → ∀ w, N w

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V]

/-- The restriction of the function `f` to `a`. -/
noncomputable def rst (f a : V) : V := sep f fun p => ∃ x, x ∈ a ∧ ∃ y, p = opair x y

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V] {p q u X a b β γ x y : V}

/-- `p` is a function. -/
def IsPFn (p : V) : Prop := IsFn p (dom p)

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZF V] {P R S D p q r : V}

/-- `D` is an open set of conditions: it contains the extensions of its elements. -/
def IsOpen (P R D : V) : Prop := ∀ p q, p ∈ D → Le P R q p → q ∈ D

/-- `D` is dense below `p`. -/
def DenseBelow (P R D p : V) : Prop := ∀ q, Le P R q p → ∃ r, Le P R r q ∧ r ∈ D

/-- The **Prikry property** of the poset `(P, R)` with the direct extension order `S`. -/
def PrikryProp (P R S : V) : Prop := ∀ D, IsOpen P R D → ∀ p, p ∈ P →
  ∃ q, Le P S q p ∧ ((∀ r, Le P R r q → r ∉ D) ∨ DenseBelow P R D q)

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {n : ℕ} {F I P R X Y p q r ξ : V}
variable [IsZF V]

/-- The set `F` of pairs is a name of an element of the ground model: `(r, ξ) ∈ F` means that `r`
forces `ξ` to be a value of the name. Each condition has an extension that forces some `ξ` to be a
value. Several values are allowed. -/
def IsEval (P R F : V) : Prop :=
  (∀ r s ξ, opair r ξ ∈ F → Le P R s r → opair s ξ ∈ F) ∧
    ∀ r, r ∈ P → ∃ s ξ, Le P R s r ∧ opair s ξ ∈ F

/-- The condition `q` forces that the name `F` has a value in the set `X`. -/
def EvalIn (P R F X q : V) : Prop :=
  ∀ r, Le P R r q → ∃ s ξ, Le P R s r ∧ ξ ∈ X ∧ opair s ξ ∈ F

end

section

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `C` is closed and unbounded in the limit ordinal `l`. -/
def IsClub (l C : V) : Prop := C ⊆ l ∧ (∀ α, α ∈ l → ∃ β, β ∈ C ∧ α ∈ β) ∧
  ∀ α, α ∈ l → (∃ β, β ∈ α) → (∀ β, β ∈ α → ∃ γ, γ ∈ C ∧ γ ∈ α ∧ β ∈ γ) → α ∈ C

end

section

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {D P R L S α β γ δ p q r s u x y z a b : V}

/-- The condition `p` forces `x ≤ y` for the iterand at `β`. -/
def FL (D β p x y : V) : Prop := opair p (opair x y) ∈ pfst (app D β)

/-- The condition `p` forces `x ≤* y` for the iterand at `β`. -/
def FS (D β p x y : V) : Prop := opair p (opair x y) ∈ psnd (app D β)

/-- The names of conditions of the iterand at `β`. -/
noncomputable def nam (D β : V) : V := dom (ran (psnd (app D β)))

/-- The set `s` is not stationary in any inaccessible cardinal `β ⊆ α`. -/
def NonstatSupp (α s : V) : Prop :=
  ∀ β, IsInacc β → β ⊆ α → ∃ C, IsClub β C ∧ ∀ ξ, ξ ∈ C → ξ ∉ s

/-- `p` is a condition of the iteration of length `α`. -/
def IsCond (D α p : V) : Prop :=
  IsPFn p ∧ (∀ β, β ∈ dom p → β ∈ α ∧ β ∈ dom D) ∧ NonstatSupp α (dom p) ∧
    ∀ β, β ∈ dom p → FS D β (rst p β) (app p β) (app p β)

/-- The conditions of the iteration of length `α`. -/
noncomputable def nsP (D α : V) : V :=
  sep (power (prod α (bigU α fun β => nam D β))) fun p => IsCond D α p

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

/-- `p ≤ q` in the iteration of length `α`. -/
def NLe (D α p q : V) : Prop := Le (nsP D α) (nsR D α) p q

/-- `p ≤* q` in the iteration of length `α`. -/
def SLe (D α p q : V) : Prop := Le (nsP D α) (nsS D α) p q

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

/-- The data of an iteration with nonstationary support: the active stages are inaccessible, and the
names of the conditions of the iterand at `β` are in `V_γ` for all inaccessible `γ` above `β`. -/
structure NSData (D : V) : Prop where
  /-- The active stages are inaccessible. -/
  inacc : ∀ β : V, β ∈ dom D → IsInacc β
  /-- The data at an active stage are the forcing relations of a name. -/
  iterand : ∀ β : V, β ∈ dom D → IsIterand (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β))
  /-- There are few names of conditions. -/
  small : ∀ β : V, β ∈ dom D → ∀ γ : V, IsInacc γ → β ∈ γ → nam D β ∈ Vs γ

end

section

variable {V : Type u} [L.Structure V] {n : ℕ} {D K α β γ δ p q r s u x y z a b : V}
variable [IsZF V]

/-- From the stage `β` on, the condition `q` is a direct extension of `p`. -/
def TailLe (D β q p : V) : Prop :=
  ∀ γ, γ ∈ dom p → γ ∉ β → γ ∈ dom q ∧ FS D γ (rst q γ) (app q γ) (app p γ)

end

section

variable {V : Type u} [L.Structure V] {n : ℕ} {D E P R S X α β γ δ μ f p q r s u x y a b : V}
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

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] {n : ℕ} {D K α β γ δ p q r s u w x y z a b : V}
variable [IsZF V]

/-- The iterand with the forcing relations `L` and `S` has the Prikry property: for a name `E` of an
open set, each name `x` of a condition has a direct extension `y` such that `E` is dense below `y`,
whenever some element of `E` extends `y`. -/
def IterandPrikry (P R L S : V) : Prop :=
  ∀ E : V, (∀ q q' x y : V, opair q x ∈ E → Le P R q' q → opair q' (opair y x) ∈ L →
      opair q' y ∈ E) →
    ∀ p x : V, opair p (opair x x) ∈ S → ∃ y : V, opair p (opair y x) ∈ S ∧
      ∀ q z : V, opair q z ∈ E → Le P R q p → opair q (opair z y) ∈ L →
        ∀ q' z' : V, Le P R q' q → opair q' (opair z' y) ∈ L →
          ∃ r w : V, Le P R r q' ∧ opair r (opair w z') ∈ L ∧ opair r w ∈ E

end
end SetModel

/-! ### Theorems -/

namespace NonstationarySupportChallenge

open SetModel

/-- Over a countable model every condition `p` of a poset belongs to a generic filter `G`, and the
extension `V[G]` exists. -/
theorem exists_genExt {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R p : V}
    (hP : IsPoset P R) (hp : p ∈ P) : ∃ G : Set V, IsGen P R G ∧ p ∈ G ∧
      ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (i : V → W), IsGenExt G W i := by
  sorry

/-- Two generic extensions by the same filter are isomorphic over the ground model. -/
theorem genExt_unique {V : Type u} [L.Structure V] [IsZFC V] {P R : V} {G : Set V}
    (hP : IsPoset P R) (hG : IsGen P R G) {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W]
    [IsZFC U] {i : V → W} {k : V → U} (hi : IsGenExt G W i) (hk : IsGenExt G U k) :
    ∃ e : W ≃[L] U, ∀ x, e (i x) = k x := by
  sorry

/-- The conditions of the iteration, with the order, are a poset. -/
theorem isPoset {V : Type u} [L.Structure V] [IsZFC V] {D α : V} (hD : NSData D) (hα : IsOrd α) :
    IsPoset (nsP D α) (nsR D α) := by
  sorry

/-- **The Prikry property.** If the iterands are forced to have the Prikry property, then so does
the iteration with nonstationary support. -/
theorem prikryProp {V : Type u} [L.Structure V] [IsZFC V] {D α : V} (hD : NSData D) (hα : IsOrd α)
    (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β))) :
    PrikryProp (nsP D α) (nsR D α) (nsS D α) := by
  sorry

/-- **Fusion Lemma.** Let `α` be inaccessible and `W β`, for `β < α`, a definable class of
conditions such that the tails after `β` that form an element of `W β` are open and dense for the
direct extension order. Every condition `p` has a direct extension `q` with `q ↾ ν = p ↾ ν` that is
in `W β` for all `β` in a club of `α`. -/
theorem exists_fusion {V : Type u} [L.Structure V] [IsZFC V] {D E α ν p : V} (hD : NSData D)
    (hE : NSClosed D E) (hα : IsInacc α) {W : V → V → Prop}
    (hW : DP fun c : Fin 2 → V => W (c 0) (c 1))
    (hWo : ∀ β s q, β ∈ α → W β s → IsCond D α q →
      NLe D (succ β) (rst q (succ β)) (rst s (succ β)) → TailLe D (succ β) q s → W β q)
    (hWd : ∀ β s, β ∈ α → IsCond D α s → ∃ q, IsCond D α q ∧ W β q ∧
      rst q (succ β) = rst s (succ β) ∧ TailLe D (succ β) q s)
    (hp : IsCond D α p) (hν : ν ∈ α) :
    ∃ q C, SLe D α q p ∧ rst q ν = rst p ν ∧ IsClub α C ∧ ∀ β, β ∈ C → W β q := by
  sorry

/-- **Small covers.** Let `α` be a limit ordinal, and `κ` a regular uncountable cardinal, closed
under products, such that the iterations `P_β`, `β < α`, have fewer than `κ` elements. Let `F` be a
name of an element of the ground model, given by the pairs of a condition and the value that it
forces, and `β < α`. Every condition `p` has a direct extension `q` with `q ↾ β = p ↾ β` that forces
`F` into a set of the ground model with fewer than `κ` elements. -/
theorem exists_small_cover {V : Type u} [L.Structure V] [IsZFC V] {D F α β κ p : V} (hD : NSData D)
    (hκ : SmallCard κ) (hα : IsLim α) (hs : ∀ β, β ∈ α → SizeLt (nsP D β) κ)
    (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    (hF : IsEval (nsP D α) (nsR D α) F) (hβ : β ∈ α) (hp : IsCond D α p) :
    ∃ q, SLe D α q p ∧ rst q β = rst p β ∧
      ∃ X, SizeLt X κ ∧ EvalIn (nsP D α) (nsR D α) F X q := by
  sorry

/-- An inaccessible cardinal `α` remains inaccessible in the extension by the iteration of length
`α`. -/
theorem isInacc_ext {V : Type u} [L.Structure V] [IsZFC V] {D E α : V} (hD : NSData D)
    (hE : NSClosed D E) (hα : IsInacc α) (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    {G : Set V} (hG : IsGen (nsP D α) (nsR D α) G) {W : Type u} [L.Structure W] [IsZFC W]
    {i : V → W} (hW : IsGenExt G W i) : IsInacc (i α) := by
  sorry

/-- Every club of an inaccessible `α` in the extension by the iteration of length `α` contains a
club of the ground model. -/
theorem exists_club_subset {V : Type u} [L.Structure V] [IsZFC V] {D E α : V} (hD : NSData D)
    (hE : NSClosed D E) (hα : IsInacc α) (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    {G : Set V} (hG : IsGen (nsP D α) (nsR D α) G) {W : Type u} [L.Structure W] [IsZFC W]
    {i : V → W} (hW : IsGenExt G W i) {C : W} (hC : IsClub (i α) C) :
    ∃ K, IsClub α K ∧ i K ⊆ C := by
  sorry

/-- Stationary subsets of an inaccessible `α` remain stationary in the extension by the iteration of
length `α`. -/
theorem statO_ext {V : Type u} [L.Structure V] [IsZFC V] {D E α T : V} (hD : NSData D)
    (hE : NSClosed D E) (hα : IsInacc α) (hQ : ∀ β, β ∈ α → β ∈ dom D →
      IterandPrikry (nsP D β) (nsR D β) (pfst (app D β)) (psnd (app D β)))
    {G : Set V} (hG : IsGen (nsP D α) (nsR D α) G) {W : Type u} [L.Structure W] [IsZFC W]
    {i : V → W} (hW : IsGenExt G W i) (hT : StatO α T) : StatO (i α) (i T) := by
  sorry

end NonstationarySupportChallenge
