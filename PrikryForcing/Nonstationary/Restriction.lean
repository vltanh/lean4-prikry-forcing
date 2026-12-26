module

public import PrikryForcing.Nonstationary.Construction
public import PrikryForcing.Nonstationary.Fusion
public import PrikryForcing.Nonstationary.OfNames

/-!
# Generic filters on the initial segments and on the iterands

Let `G` be a generic filter on the iteration `P_α` with nonstationary support.

* `NSData.restrict G`: the elements of `G` in `P_β` form a generic filter `G_β` on `P_β`, for
  `β ⊆ α`.
* `NSData.exists_restrict_emb`: the extension `V[G_β]` embeds in `V[G]`, over `V`.
* `NSData.stageGeneric`: if the iterand at `β` is given by names (`IsStage`), then the values of
  the names `p β`, `p ∈ G`, generate a generic filter on the value of `A` in `V[G_β]`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} {A D R S α β γ θ p q u x y : V}

section ZF

variable [IsZF V]

/-- A condition of `P_α` extends its initial segments. -/
theorem NSData.le_rst (hD : NSData D) (hp : IsCond D α p) (hβ : β ⊆ α) (hO : IsOrd β) :
    NLe D α p (rst p β) := by
  have h := (hp.rst hβ hO).of_subset hβ hO
  refine hD.nLe_of hO hp h ?_ fun γ hγ h2 => (h2 (mem_dom_rst.1 hγ).2).elim
  rw [(hp.rst hβ hO).rst_self]; exact hD.nLe_refl (hp.rst hβ hO)

/-- For a condition `u` of `P_β` and `p ∈ P_α`, `β ⊆ α`, `p` extends `u` if and only if `p ↾ β`
does. -/
theorem NSData.nLe_iff_rst (hD : NSData D) (hp : IsCond D α p) (hu : IsCond D β u) (hβ : β ⊆ α)
    (hO : IsOrd β) : NLe D α p u ↔ NLe D β (rst p β) u := by
  refine ⟨fun h => ?_, fun h => hD.nLe_of hO hp (hu.of_subset hβ hO) (hu.rst_self.symm ▸ h)
    fun γ hγ h2 => (h2 (hu.dom_subset γ hγ)).elim⟩
  have := h.rst hβ hO
  rwa [hu.rst_self] at this

namespace NSData

variable {hD : NSData D} {hα : IsOrd α} (G : Generic (nsForcing D α hD hα))

/-- The elements in `P_β` of a generic filter on `P_α`, where `β ⊆ α`, form a generic filter. -/
def restrict (hO : IsOrd β) (hβ : β ⊆ α) : Generic (nsForcing D β hD hO) where
  carrier := {u | IsCond D β u ∧ u ∈ G}
  mem_P h := mem_nsP.2 h.1
  up := fun {u v} ⟨h1, h2⟩ h => by
    have h3 : NLe D β u v := h
    refine ⟨h3.right, G.up h2 ((hD.nLe_iff_rst (h1.of_subset hβ hO) h3.right hβ hO).2 ?_)⟩
    rwa [h1.rst_self]
  dir := fun {u v} ⟨h1, h2⟩ ⟨h3, h4⟩ => by
    obtain ⟨p, hp, h5, h6⟩ := G.dir h2 h4
    have hpc : IsCond D α p := NLe.left h5
    exact ⟨rst p β, ⟨hpc.rst hβ hO, G.up hp (hD.le_rst hpc hβ hO)⟩,
      (hD.nLe_iff_rst hpc h1 hβ hO).1 h5, (hD.nLe_iff_rst hpc h3 hβ hO).1 h6⟩
  meets E hE := by
    obtain ⟨p, hp, h1, h2⟩ := G.meets' (D := fun p => IsCond D β (rst p β) ∧ rst p β ∈ E)
      (by prove_def) fun p hp => by
        have hpc : IsCond D α p := mem_nsP.1 hp
        obtain ⟨u, hu, h1⟩ := hE _ (mem_nsP.2 (hpc.rst hβ hO))
        have h1' : NLe D β u (rst p β) := h1
        refine ⟨splice β u p, hD.splice_nLe hα hO hβ hpc h1', ?_⟩
        rw [rst_splice_self h1'.left hpc.1]
        exact ⟨h1'.left, hu⟩
    exact ⟨_, h2, h1, G.up hp (hD.le_rst (mem_nsP.1 (G.mem_P hp)) hβ hO)⟩

theorem mem_restrict {hO : IsOrd β} {hβ : β ⊆ α} : u ∈ restrict G hO hβ ↔ IsCond D β u ∧ u ∈ G :=
  Iff.rfl

theorem rst_mem_restrict {hO : IsOrd β} {hβ : β ⊆ α} (hp : p ∈ G) :
    rst p β ∈ restrict G hO hβ := by
  have hpc : IsCond D α p := mem_nsP.1 (G.mem_P hp)
  exact ⟨hpc.rst hβ hO, G.up hp (hD.le_rst hpc hβ hO)⟩

/-- The extension by the restriction of a generic filter embeds in the extension by the filter. -/
theorem exists_restrict_emb (hO : IsOrd β) (hβ : β ⊆ α) :
    ∃ E : EndEmb (restrict G hO hβ).Ext G.Ext,
      (∀ x, E ((restrict G hO hβ).chkEmb x) = G.chkEmb x) ∧
      E (restrict G hO hβ).gen = G.gen ∩ G.chkEmb (nsP D β) := by
  have hg : ∀ q, G.chkEmb q ∈ G.gen ∩ G.chkEmb (nsP D β) ↔ q ∈ restrict G hO hβ := fun q => by
    rw [mem_inter, G.chkEmb.mem_iff, mem_nsP]
    exact and_comm.trans (and_congr_right fun _ => G.chk_mem_gen)
  refine ⟨Generic.evEmb G.chkEmb hg, fun x => Generic.evEmb_chk _ hg x, ext fun y => ?_⟩
  rw [EndEmb.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨q, hq, rfl⟩ := (restrict G hO hβ).mem_gen.1 hw
    rw [Generic.evEmb_chk]; exact (hg q).2 hq
  · intro hy
    obtain ⟨q, -, rfl⟩ := G.mem_val_chk.1 (mem_inter.1 hy).2
    exact ⟨_, (restrict G hO hβ).chk_mem_gen.2 ((hg q).1 hy), (Generic.evEmb_chk _ hg q).symm⟩

end NSData

end ZF

section ZFC

variable [IsZFC V]

namespace NSData

variable (hD : NSData D)

include hD

/-- Let `β < α` be an active stage, `p` a condition of `P_α` and `y` a name that `p ↾ β` forces to
be a condition of the iterand at `β` and to extend `p β`, if `β` is in the support of `p`. There is
an extension of `p` with the same restriction to `β` and the value `y` at `β`. -/
theorem exists_value (hα : IsOrd α) (hβ : β ∈ α) (hβD : β ∈ dom D) (hp : IsCond D α p)
    (hy : FS D β (rst p β) y y) (hy' : β ∈ dom p → FL D β (rst p β) y (app p β)) :
    ∃ q, NLe D α q p ∧ rst q β = rst p β ∧ β ∈ dom q ∧ app q β = y := by
  have hβO := hα.mem hβ
  have hβs := hα.1 β hβ
  have hS := hβO.succ
  have hSs : succ β ⊆ α := hα.succ_subset hβ
  have hββ : β ∈ succ β := mem_succ.2 (.inr rfl)
  have hsub : β ⊆ succ β := fun ξ h => mem_succ.2 (.inl h)
  have hr := hp.rst hβs hβO
  have hw := isCond_ext1 hβO hr hβD hy
  have hpS := hp.rst hSs hS
  have hle : NLe D (succ β) (ext1 (rst p β) β y) (rst p (succ β)) := by
    by_cases h : β ∈ dom p
    · have h1 := eq_ext1 hpS (mem_dom_rst.2 ⟨h, hββ⟩)
      rw [rst_rst hsub, app_rst hββ] at h1
      rw [h1]
      exact hD.nLe_ext1 hβO hβD (hD.nLe_refl hr) (hy' h) (hp.2.2.2 β h)
    · have h1 : rst p (succ β) = rst p β := by
        refine (hp.1.rst _).ext (hp.1.rst _) (ext fun ξ => ?_) fun ξ hξ => ?_
        · rw [mem_dom_rst, mem_dom_rst, mem_succ]
          exact ⟨fun ⟨h2, h3⟩ => ⟨h2, h3.resolve_right fun h4 => h (h4 ▸ h2)⟩,
            fun ⟨h2, h3⟩ => ⟨h2, .inl h3⟩⟩
        · obtain ⟨h2, h3⟩ := mem_dom_rst.1 hξ
          rw [app_rst h3, app_rst ((mem_succ.1 h3).resolve_right fun h4 => h (h4 ▸ h2))]
      rw [h1, hD.nLe_iff_rst hw hr hsub hβO, (app_ext1_mem hr).2]
      exact hD.nLe_refl hr
  have hq := hD.splice_nLe hα hS hSs hp hle
  have h1 : rst (splice (succ β) (ext1 (rst p β) β y) p) (succ β) = ext1 (rst p β) β y :=
    rst_splice_self hw hp.1
  refine ⟨_, hq, ?_, mem_dom_splice.2 (.inl ⟨hββ, mem_dom_ext1.2 (.inr rfl)⟩), ?_⟩
  · rw [← rst_rst hsub, h1, (app_ext1_mem hr).2]
  · rw [app_splice_of_mem hββ, (app_ext1_mem hr).1]

end NSData

/-- The iterand at the stage `β` is given by the names `A`, `R`, `S` of a set of conditions of rank
less than `θ`, its order and its direct extension order. -/
structure IsStage (hD : NSData D) (hβ : IsOrd β) (A R S θ : V) : Prop where
  /-- The names are forced to be a forcing notion with a direct extension order. -/
  star : IsStarName (nsForcing D β hD hβ) A R S θ
  /-- The first relation at `β` is the forcing relation of the order. -/
  le : pfst (app D β) = leRel (nsP D β) (nsR D β) A R (nmL (nsP D β) θ)
  /-- The second relation at `β` is the forcing relation of the direct extension order. -/
  star_le : psnd (app D β) = leRel (nsP D β) (nsR D β) A S (nmL (nsP D β) θ)

namespace NSData

variable [Countable V] {hD : NSData D} {hα : IsOrd α} (G : Generic (nsForcing D α hD hα))
  (hβ : β ∈ α) (hβD : β ∈ dom D)
  (hN : IsStage hD (hα.mem hβ) A R S θ)

/-- The forcing notion of `V[G_β]` given by the iterand at `β`. -/
noncomputable def stageForcing : ForcingNotion (restrict G (hα.mem hβ) (hα.1 β hβ)).Ext :=
  hN.star.forcing (restrict G (hα.mem hβ) (hα.1 β hβ))

include hβD

/-- The values of the names `p β`, for the elements `p` of a generic filter on `P_α`, generate a
generic filter on the iterand at `β`. -/
def stageGeneric : Generic (stageForcing G hβ hN) where
  carrier := {x | ∃ p, p ∈ G ∧ β ∈ dom p ∧ Le ((restrict G (hα.mem hβ) (hα.1 β hβ)).val A)
    ((restrict G (hα.mem hβ) (hα.1 β hβ)).val R)
    ((restrict G (hα.mem hβ) (hα.1 β hβ)).val (app p β)) x}
  mem_P := fun ⟨_, _, _, h⟩ => h.2.1
  up := fun ⟨p, hp, h1, h2⟩ h => ⟨p, hp, h1, (hN.star.poset _).trans h2 h⟩
  dir := fun {x y} ⟨p, hp, h1, h2⟩ ⟨q, hq, h3, h4⟩ => by
    obtain ⟨r, hr, h5, h6⟩ := G.dir hp hq
    have hle : ∀ p, NLe D α r p → β ∈ dom p → β ∈ dom r ∧
        Le ((restrict G (hα.mem hβ) (hα.1 β hβ)).val A)
          ((restrict G (hα.mem hβ) (hα.1 β hβ)).val R)
          ((restrict G (hα.mem hβ) (hα.1 β hβ)).val (app r β))
          ((restrict G (hα.mem hβ) (hα.1 β hβ)).val (app p β)) := fun p h hp => by
      obtain ⟨h7, h8⟩ := (nLe_iff.1 h).2.2.1 β hp
      rw [FL, hN.le] at h8
      exact ⟨h7, (mem_leRel (ℚ := nsForcing D β hD (hα.mem hβ)) |>.1 h8).2.2.2 _
        (rst_mem_restrict G hr)⟩
    obtain ⟨h7, h8⟩ := hle p h5 h1
    obtain ⟨-, h9⟩ := hle q h6 h3
    exact ⟨_, ⟨r, hr, h7, (hN.star.poset _).refl h8.1⟩, (hN.star.poset _).trans h8 h2,
      (hN.star.poset _).trans h9 h4⟩
  meets E hE := by
    obtain ⟨e, rfl⟩ := (restrict G (hα.mem hβ) (hα.1 β hβ)).val_surjective E
    have hQ : UP.{u} fun _ (c : Fin 3 → _) =>
        ∀ a, a ∈ c 0 → ∃ d, d ∈ c 2 ∧ Le (c 0) (c 1) d a := by prove_up
    obtain ⟨u₀, hu₀, h0⟩ := hQ.exists_forced (restrict G (hα.mem hβ) (hα.1 β hβ)) ![A, R, e] hE
    have hI := hD.iterand β hβD
    have hQ' : UP.{u} fun _ (c : Fin 5 → _) => c 0 ∈ c 3 ∧ Le (c 1) (c 2) (c 0) (c 4) := by
      prove_up
    -- the conditions whose value at `β` is forced to be in the dense set
    obtain ⟨p, hp, -, h1, h2⟩ := G.meets_below (D := fun p => β ∈ dom p ∧
        up_mem.{u}.Forced (nsP D β) (nsR D β) (rst p β) ![app p β, e]) (by prove_def) hu₀.2
      fun p hp => by
        have hp' : NLe D α p u₀ := hp
        have hpu := (hD.nLe_iff_rst hp'.left hu₀.1 (hα.1 β hβ) (hα.mem hβ)).1 hp'
        -- an extension with `β` in the support
        obtain ⟨p₁, hp₁, h1, h2⟩ : ∃ p₁, NLe D α p₁ p ∧ rst p₁ β = rst p β ∧ β ∈ dom p₁ := by
          by_cases h : β ∈ dom p
          · exact ⟨p, hD.nLe_refl hp'.left, rfl, h⟩
          · obtain ⟨z, hz, -⟩ := hI.mix ∅ (fun p x h => (notMem_empty _ h).elim)
              fun p q r x y h => (notMem_empty _ h).elim
            obtain ⟨q, h1, h2, h3, -⟩ := hD.exists_value hα hβ hβD hp'.left
              (hz _ (mem_nsP.2 hpu.left)) fun h' => (h h').elim
            exact ⟨q, h1, h2, h3⟩
        have h3 := hp₁.left.2.2.2 β h2
        rw [FS, hN.star_le] at h3
        obtain ⟨hxN, -, h4, h5⟩ := mem_leRel (ℚ := nsForcing D β hD (hα.mem hβ)) |>.1 h3
        obtain ⟨y, hyN, h6⟩ := hQ'.exists_full (ℚ := nsForcing D β hD (hα.mem hβ))
            (p := rst p₁ β) hN.star.ord ![A, R, e, app p₁ β] fun H hH => by
          have hu₀H : u₀ ∈ H := H.up hH (h1 ▸ hpu)
          obtain ⟨d, hd, h6⟩ := h0 H hu₀H _ (h5 H hH).1
          exact ⟨d, hN.star.rank H d h6.1, hd, h6⟩
        have hyL : FL D β (rst p₁ β) y (app p₁ β) := by
          rw [FL, hN.le]
          exact mem_leRel (ℚ := nsForcing D β hD (hα.mem hβ)) |>.2
            ⟨hyN, hxN, h4, fun H hH => (h6 H hH).2⟩
        obtain ⟨q, hq, h7, h8, h9⟩ := hD.exists_value hα hβ hβD hp₁.left
          (hI.refl_of_L _ _ _ hyL).2.1 fun _ => hyL
        refine ⟨q, hD.nLe_trans hα hq hp₁, h8, ?_⟩
        rw [h7, h9]
        exact up_mem.forced_iff (ℚ := nsForcing D β hD (hα.mem hβ)) |>.2
          ⟨h4, fun H hH => (h6 H hH).1⟩
    have h3 := (up_mem.forced_iff (ℚ := nsForcing D β hD (hα.mem hβ)) |>.1 h2).2
      (restrict G (hα.mem hβ) (hα.1 β hβ)) (rst_mem_restrict G hp)
    have h4 := (mem_nsP.1 (G.mem_P hp)).2.2.2 β h1
    rw [FS, hN.star_le] at h4
    have h5 := (mem_leRel (ℚ := nsForcing D β hD (hα.mem hβ)) |>.1 h4).2.2.2
      (restrict G (hα.mem hβ) (hα.1 β hβ)) (rst_mem_restrict G hp)
    exact ⟨_, h3, p, hp, h1, (hN.star.poset _).refl h5.1⟩

end NSData

end ZFC

end SetModel
