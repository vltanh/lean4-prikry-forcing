module

public import PrikryForcing.Nonstationary.Restriction

/-!
# Successor stages as two-step extensions

Let `β` be an active stage of an iteration with nonstationary support whose iterand is given by names,
let `G` be a generic filter on `P_{β + 1}`, `G_β` its restriction to `P_β`, and `g` the generic filter on
the iterand that `G` induces.

* `NSData.mem_iff_stage`: a condition `q` is in `G` if and only if `q ↾ β ∈ G_β` and, if `β` is in the
  support of `q`, the value of `q β` is in `g`.
* `NSData.exists_twoStep_emb`: the extension `V[G]` embeds in `V[G_β][g]`, over `V`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {A D R S β θ q : V}

namespace NSData

variable [IsZFC V] [Countable V] {hD : NSData D} {hα : IsOrd (succ β)}
  (G : Generic (nsForcing D (succ β) hD hα)) (hβ : β ∈ succ β) (hβD : β ∈ dom D)
  (hN : IsStage hD (hα.mem hβ) A R S θ)

/-- A condition of `P_{β + 1}` is in the generic filter if and only if its restriction to `β` is in the
filter on `P_β` and its value at `β` is in the filter on the iterand. -/
theorem mem_iff_stage (hq : IsCond D (succ β) q) : q ∈ G ↔
    rst q β ∈ restrict G (hα.mem hβ) (hα.1 β hβ) ∧ (β ∈ dom q →
      (restrict G (hα.mem hβ) (hα.1 β hβ)).val (app q β) ∈ stageGeneric G hβ hβD hN) := by
  have hO := hα.mem hβ
  have hs := hα.1 β hβ
  constructor
  · refine fun h => ⟨rst_mem_restrict G h, fun h1 => ⟨q, h, h1, ?_⟩⟩
    have h2 := hq.2.2.2 β h1
    rw [FS, hN.star_le] at h2
    exact (hN.star.poset _).refl ((mem_leRel (ℚ := nsForcing D β hD hO) |>.1 h2).2.2.2
      (restrict G hO hs) (rst_mem_restrict G h)).1
  · rintro ⟨h1, h2⟩
    by_cases h3 : β ∈ dom q
    · obtain ⟨p, hp, h4, h5⟩ := h2 h3
      have hpc : IsCond D (succ β) p := mem_nsP.1 (G.mem_P hp)
      have hx := hpc.2.2.2 β h4
      have hy₀ := hq.2.2.2 β h3
      have hy := hy₀
      rw [FS, hN.star_le] at hx hy
      obtain ⟨hxN, -, -, -⟩ := mem_leRel (ℚ := nsForcing D β hD hO) |>.1 hx
      obtain ⟨hyN, -, -, -⟩ := mem_leRel (ℚ := nsForcing D β hD hO) |>.1 hy
      -- a condition that forces `p β` to extend `q β`
      obtain ⟨u, hu, h6⟩ := up_le.exists_forced (restrict G hO hs) ![A, R, app p β, app q β] h5
      obtain ⟨r₀, hr₀, h7, h8⟩ := G.dir hp hu.2
      obtain ⟨r, hr, h9, h10⟩ := G.dir hr₀ h1.2
      have h9' : NLe D (succ β) r r₀ := h9
      have hrp : NLe D (succ β) r p := hD.nLe_trans hα h9' h7
      have hru : NLe D β (rst r β) u :=
        (hD.nLe_iff_rst h9'.left hu.1 hs hO).1 (hD.nLe_trans hα h9' h8)
      have hrq : NLe D β (rst r β) (rst q β) := (hD.nLe_iff_rst h9'.left h1.1 hs hO).1 h10
      have hrpβ := (nLe_iff.1 hrp).2.2.1 β h4
      have hx' := h9'.left.2.2.2 β hrpβ.1
      have h11 : FL D β (rst r β) (app r β) (app q β) := by
        have h12 := hrpβ.2
        rw [FL, hN.le] at h12 ⊢
        rw [FS, hN.star_le] at hx'
        obtain ⟨hrN, -, hrP, -⟩ := mem_leRel (ℚ := nsForcing D β hD hO) |>.1 hx'
        refine mem_leRel (ℚ := nsForcing D β hD hO) |>.2 ⟨hrN, hyN, hrP, fun H hH => ?_⟩
        exact (hN.star.poset H).trans ((mem_leRel (ℚ := nsForcing D β hD hO) |>.1 h12).2.2.2 H hH)
          (h6 H (H.up hH hru))
      refine G.up hr (?_ : NLe D (succ β) r q)
      rw [eq_ext1 h9'.left hrpβ.1, eq_ext1 hq h3]
      exact hD.nLe_ext1 hO hβD hrq h11 hy₀
    · have h4 : rst q β = q := hq.1.rst_eq fun γ hγ =>
        (mem_succ.1 (hq.2.1 γ hγ).1).resolve_right fun h5 => h3 (h5 ▸ hγ)
      exact h4 ▸ h1.2

/-- The extension by a generic filter `G` on `P_{β + 1}` embeds in the two-step extension by the
filter on `P_β` and the filter on the iterand at `β` that `G` induces. -/
theorem exists_twoStep_emb : ∃ E : EndEmb G.Ext (stageGeneric G hβ hβD hN).Ext, ∀ x,
    E (G.chkEmb x) = (stageGeneric G hβ hβD hN).chkEmb
      ((restrict G (hα.mem hβ) (hα.1 β hβ)).chkEmb x) := by
  let K := restrict G (hα.mem hβ) (hα.1 β hβ)
  let g := stageGeneric G hβ hβD hN
  let e : EndEmb V g.Ext := g.chkEmb.comp K.chkEmb
  have he : ∀ x, e x = g.chkEmb (K.chkEmb x) := fun x => rfl
  -- the filter, defined from the two filters
  let Γ : g.Ext := sep (e (nsP D (succ β))) fun z => rst z (e β) ∈ g.chkEmb K.gen ∧
    (e β ∈ dom z → ev (g.chkEmb K.gen) (app z (e β)) ∈ g.gen)
  have h3 : ∀ x, K.chkEmb x ∈ K.gen ↔ x ∈ K := fun x => K.chk_mem_gen
  have h4 : ∀ a, ev (g.chkEmb K.gen) (g.chkEmb (K.chkEmb a)) ∈ g.gen ↔ K.val a ∈ g := fun a => by
    rw [← g.chkEmb.map_ev, K.ev_gen]; exact g.chk_mem_gen
  have hΓ : ∀ q, e q ∈ Γ ↔ q ∈ G := fun q => by
    rw [mem_sep, e.mem_iff, ← e.map_rst, ← e.map_dom, e.mem_iff, ← e.map_app, he, he,
      g.chkEmb.mem_iff, h3, h4]
    refine ⟨fun ⟨h1, h2⟩ => (mem_iff_stage G hβ hβD hN (mem_nsP.1 h1)).2 h2, fun h => ?_⟩
    have h1 := G.mem_P h
    exact ⟨h1, (mem_iff_stage G hβ hβD hN (mem_nsP.1 h1)).1 h⟩
  exact ⟨Generic.evEmb e hΓ, fun x => Generic.evEmb_chk e hΓ x⟩

end NSData

end SetModel
