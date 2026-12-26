module

public import PrikryForcing.Nonstationary.Closure

/-!
# Fusion for iterations with nonstationary support

Let `α` be inaccessible and, for `β < α`, let `W β` be a set of conditions of `P_α` such that the
tails after `β` that form an element of `W β` are dense and open for the direct extension order.
Then every condition `p` has a direct extension `q`, equal to `p` below a given `ν < α`, that is in
`W β` for all `β` in a club of `α` (`NSClosed.exists_fusion`).

One constructs a decreasing sequence of conditions `t i` and a continuous increasing sequence of
ordinals `N i` that are not in any of the supports, such that `t k` and `t j` agree up to `N j` for
`j < k`. At a limit, and at the end of the construction, the initial segments of the conditions are
put together (`NSData.exists_glue`): the ordinals `N i` form a club disjoint from the support.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} {D E J N t α β γ δ η ν i j k p q x y ξ : V}

section ZF

variable [IsZF V]

/-- The successor of an element of an ordinal is a subset of the ordinal. -/
theorem IsOrd.succ_subset (hα : IsOrd α) (h : β ∈ α) : SetModel.succ β ⊆ α := fun _ hξ =>
  (mem_succ.1 hξ).elim (fun h' => hα.trans h' h) fun h' => h' ▸ h

/-- The function `N` on the ordinal `J` is increasing and continuous with the supremum `η`. -/
structure IsNormalSeq (J η N : V) : Prop where
  /-- The domain is an ordinal. -/
  ord : IsOrd J
  /-- The supremum is an ordinal. -/
  ordη : IsOrd η
  /-- The values are below the supremum. -/
  mem : ∀ j : V, j ∈ J → app N j ∈ η
  /-- The function is increasing. -/
  lt : ∀ j k : V, k ∈ J → j ∈ k → app N j ∈ app N k
  /-- The values are cofinal in `η`. -/
  cof : ∀ ξ : V, ξ ∈ η → ∃ j, j ∈ J ∧ ξ ∈ app N j
  /-- The function is continuous. -/
  cont : ∀ j : V, j ∈ J → IsLim j → ∀ ξ, ξ ∈ app N j → ∃ k, k ∈ j ∧ ξ ∈ app N k

/-- The values of an increasing continuous function form a club. -/
theorem IsNormalSeq.isClub (h : IsNormalSeq J η N) : IsClub η (repl J (app N)) := by
  have hm : ∀ ξ, ξ ∈ repl J (app N) ↔ ∃ j, j ∈ J ∧ ξ = app N j := fun ξ => mem_repl
  refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_, fun ξ hξ h0 h1 => (hm ξ).2 ?_⟩
  · obtain ⟨j, hj, rfl⟩ := (hm ξ).1 hξ; exact h.mem j hj
  · obtain ⟨j, hj, h2⟩ := h.cof ξ hξ
    exact ⟨_, (hm _).2 ⟨j, hj, rfl⟩, h2⟩
  · have hξO := h.ordη.mem hξ
    have hNO : ∀ j, j ∈ J → IsOrd (app N j) := fun j hj => h.ordη.mem (h.mem j hj)
    obtain ⟨j₁, hj₁, h2⟩ := h.cof ξ hξ
    obtain ⟨j, hj, ⟨hjJ, h3⟩, hmin⟩ := (h.ord.mem hj₁).exists_least
      (P := fun j => j ∈ J ∧ ξ ⊆ app N j) ⟨hj₁, (hNO j₁ hj₁).1 ξ h2⟩
    have hbelow : ∀ k, k ∈ J → app N k ∈ ξ → k ∈ j := fun k hk hkξ => by
      rcases (h.ord.mem hk).mem_or_subset hj with h4 | h4
      · exact h4
      · rcases (hj.subset_iff (h.ord.mem hk)).1 h4 with h5 | rfl
        · exact (mem_asymm (h3 _ hkξ) (h.lt j k hk h5)).elim
        · exact (mem_irrefl _ (h3 _ hkξ)).elim
    have habove : ∀ k, k ∈ j → app N k ∈ ξ := fun k hk => by
      have hkJ := h.ord.trans hk hjJ
      refine (hNO k hkJ |>.mem_or_subset hξO).resolve_right fun h4 => hmin k hk ⟨hkJ, h4⟩
    refine ⟨j, hjJ, Subset.antisymm h3 fun ζ hζ => ?_⟩
    obtain ⟨ζ₀, hζ₀⟩ := h0
    rcases hj.cases with rfl | ⟨k, hk, rfl⟩ | hl
    · obtain ⟨γ, hγ, hγξ, -⟩ := h1 ζ₀ hζ₀
      obtain ⟨k, hk, rfl⟩ := (hm γ).1 hγ
      exact (notMem_empty k (hbelow k hk hγξ)).elim
    · have hks : k ∈ succ k := mem_succ.2 (.inr rfl)
      obtain ⟨γ, hγ, hγξ, h5⟩ := h1 _ (habove k hks)
      obtain ⟨l, hl, rfl⟩ := (hm γ).1 hγ
      rcases mem_succ.1 (hbelow l hl hγξ) with h6 | rfl
      · exact (mem_asymm h5 (h.lt l k (h.ord.trans hks hjJ) h6)).elim
      · exact (mem_irrefl _ h5).elim
    · obtain ⟨k, hk, h5⟩ := h.cont j hjJ hl ζ hζ
      exact hξO.trans h5 (habove k hk)

namespace NSData

/-- **Gluing.** Let `t j`, `j < J`, be a decreasing sequence of conditions for the direct extension
order such that `t k` and `t j` agree up to `N j` for `j < k`, where `N` is an increasing continuous
sequence of ordinals, with the supremum `η`, that are not in the supports. The initial segments of
the conditions `t j` up to `N j` form a condition of `P_η`. -/
theorem exists_glue (hη : η ⊆ α) (hN : IsNormalSeq J η N)
    (ht : ∀ j, j ∈ J → IsCond D α (app t j))
    (hdec : ∀ j k, k ∈ J → j ∈ k → SLe D α (app t k) (app t j))
    (hag : ∀ j k, k ∈ J → j ∈ k →
      rst (app t k) (succ (app N j)) = rst (app t j) (succ (app N j)))
    (hdis : ∀ j k, j ∈ J → k ∈ J → app N j ∉ dom (app t k)) :
    ∃ u, IsCond D η u ∧ ∀ j, j ∈ J → rst u (succ (app N j)) = rst (app t j) (succ (app N j)) ∧
      SLe D η u (rst (app t j) η) := by
  have hηO := hN.ordη
  have hNO : ∀ j, j ∈ J → IsOrd (app N j) := fun j hj => hηO.mem (hN.mem j hj)
  have hNs : ∀ j, j ∈ J → succ (app N j) ⊆ η := fun j hj => IsOrd.succ_subset hηO (hN.mem j hj)
  let U : V := bigU J fun j => rst (app t j) (succ (app N j))
  have hU : ∀ z, z ∈ U ↔ ∃ j, j ∈ J ∧ z ∈ rst (app t j) (succ (app N j)) := fun z => mem_bigU
  -- two of the initial segments agree
  have hag' : ∀ j k x y, j ∈ J → k ∈ J → x ∈ succ (app N j) → x ∈ succ (app N k) →
      (opair x y ∈ app t j ↔ opair x y ∈ app t k) := fun j k x y hj hk hxj hxk => by
    have key : ∀ j k, k ∈ J → j ∈ k → x ∈ succ (app N j) →
        (opair x y ∈ app t j ↔ opair x y ∈ app t k) := fun j k hk hjk hx => by
      have := congrArg (opair x y ∈ ·) (hag j k hk hjk)
      simp only [opair_mem_rst, hx, and_true, eq_iff_iff] at this
      exact this.symm
    rcases (hN.ord.mem hj).trichotomy (hN.ord.mem hk) with h | rfl | h
    exacts [key j k hk h hxj, Iff.rfl, (key k j hj h hxk).symm]
  have hUj : ∀ j x y, j ∈ J → x ∈ succ (app N j) → (opair x y ∈ U ↔ opair x y ∈ app t j) :=
    fun j x y hj hx => by
      rw [hU]
      constructor
      · rintro ⟨k, hk, h⟩
        obtain ⟨h1, h2⟩ := opair_mem_rst.1 h
        exact (hag' j k x y hj hk hx h2).2 h1
      · exact fun h => ⟨j, hj, opair_mem_rst.2 ⟨h, hx⟩⟩
  have hdU : ∀ j x, j ∈ J → x ∈ succ (app N j) → (x ∈ dom U ↔ x ∈ dom (app t j)) :=
    fun j x hj hx => by simp only [mem_dom, hUj j x _ hj hx]
  have hdη : ∀ x, x ∈ dom U → ∃ j, j ∈ J ∧ x ∈ succ (app N j) := fun x hx => by
    obtain ⟨y, hy⟩ := mem_dom.1 hx
    obtain ⟨j, hj, h⟩ := (hU _).1 hy
    exact ⟨j, hj, (opair_mem_rst.1 h).2⟩
  have hUf : IsPFn U := by
    refine isFn_of (fun z hz => ?_) fun x hx => ?_
    · obtain ⟨j, hj, h⟩ := (hU z).1 hz
      obtain ⟨h1, x, hx, y, rfl⟩ := mem_rst_iff.1 h
      exact ⟨x, y, mem_dom.2 ⟨y, hz⟩, rfl⟩
    · obtain ⟨j, hj, h⟩ := hdη x hx
      have h1 := (hdU j x hj h).1 hx
      exact ⟨app (app t j) x, (hUj j x _ hj h).2 (IsFunc.opair_app_mem (ht j hj).1 h1),
        fun y hy => (IsFunc.opair_mem_iff (ht j hj).1 h1).1 ((hUj j x y hj h).1 hy)⟩
  have hrU : ∀ j, j ∈ J → rst U (succ (app N j)) = rst (app t j) (succ (app N j)) := fun j hj =>
    SetModel.ext fun z => by
      rw [mem_rst_iff, mem_rst_iff]
      constructor
      · rintro ⟨h1, x, hx, y, rfl⟩
        exact ⟨(hUj j x y hj hx).1 h1, x, hx, y, rfl⟩
      · rintro ⟨h1, x, hx, y, rfl⟩
        exact ⟨(hUj j x y hj hx).2 h1, x, hx, y, rfl⟩
  have hrU' : ∀ j x, j ∈ J → x ∈ succ (app N j) → rst U x = rst (app t j) x ∧
      app U x = app (app t j) x := fun j x hj hx => by
    have h1 : x ⊆ succ (app N j) := (hNO j hj).succ.1 x hx
    exact ⟨by rw [← rst_rst (f := U) h1, hrU j hj, rst_rst h1],
      by rw [← app_rst (p := U) hx, hrU j hj, app_rst hx]⟩
  have hUc : IsCond D η U := by
    refine isCond_of hηO hUf (fun x hx => ?_) (fun γ hγ hγη => ?_) fun x hx _ => ?_
    · obtain ⟨j, hj, h⟩ := hdη x hx
      exact ⟨hNs j hj x h, ((ht j hj).2.1 x ((hdU j x hj h).1 hx)).2⟩
    · rcases (IsOrd.subset_iff hγ.1.1.1 hηO).1 hγη with h | rfl
      · obtain ⟨j, hj, h1⟩ := hN.cof γ h
        obtain ⟨C, hC, h2⟩ := (ht j hj).2.2.1 γ hγ (Subset.trans hγη hη)
        refine ⟨C, hC, fun ξ hξ h3 => h2 ξ hξ ((hdU j ξ hj ?_).1 h3)⟩
        exact mem_succ.2 (.inl ((hNO j hj).trans (hC.1 ξ hξ) h1))
      · refine ⟨_, hN.isClub, fun ξ hξ h => ?_⟩
        obtain ⟨j, hj, rfl⟩ := (mem_repl).1 hξ
        exact hdis j j hj hj ((hdU j _ hj (mem_succ.2 (.inr rfl))).1 h)
    · obtain ⟨j, hj, h⟩ := hdη x hx
      obtain ⟨h1, h2⟩ := hrU' j x hj h
      rw [h1, h2]
      exact (ht j hj).2.2.2 x ((hdU j x hj h).1 hx)
  refine ⟨U, hUc, fun j hj => ⟨hrU j hj, sLe_iff.2 ⟨hUc, (ht j hj).rst hη hηO, fun x hx => ?_⟩⟩⟩
  obtain ⟨h1, h2⟩ := mem_dom_rst.1 hx
  rw [app_rst h2]
  -- a condition of the sequence that is defined after `j` and determines the values at `x`
  obtain ⟨k, hk, h3, h4⟩ : ∃ k, k ∈ J ∧ x ∈ succ (app N k) ∧ SLe D α (app t k) (app t j) := by
    obtain ⟨k, hk, h3⟩ := hN.cof x h2
    rcases (hN.ord.mem hk).trichotomy (hN.ord.mem hj) with h | rfl | h
    · exact ⟨j, hj, mem_succ.2 (.inl ((hNO j hj).trans h3 (hN.lt k j hj h))), sLe_refl (ht j hj)⟩
    · exact ⟨k, hk, mem_succ.2 (.inl h3), sLe_refl (ht k hk)⟩
    · exact ⟨k, hk, mem_succ.2 (.inl h3), hdec j k hk h⟩
  obtain ⟨h5, h6⟩ := hrU' k x hk h3
  obtain ⟨h7, h8⟩ := (sLe_iff.1 h4).2.2 x h1
  rw [h5, h6]
  exact ⟨(hdU k x hk h3).2 h7, h8⟩

end NSData

end ZF

section ZFC

variable [IsZFC V]

namespace NSClosed

variable (hD : NSData D) (hE : NSClosed D E)

include hD hE

/-- **Fusion Lemma.** Let `α` be inaccessible and `W β`, for `β < α`, a set of conditions such that
the tails after `β` that form an element of `W β` are open and dense for the direct extension order.
Every condition `p` has a direct extension `q` with `q ↾ ν = p ↾ ν` that is in `W β` for all `β` in
a club of `α`. -/
theorem exists_fusion (hα : IsInacc α) {W : V → V → Prop}
    (hWo : ∀ β s q, β ∈ α → W β s → IsCond D α q →
      NLe D (succ β) (rst q (succ β)) (rst s (succ β)) →
      TailLe D (succ β) q s → W β q)
    (hWd : ∀ β s, β ∈ α → IsCond D α s → ∃ q, IsCond D α q ∧ W β q ∧
      rst q (succ β) = rst s (succ β) ∧ TailLe D (succ β) q s)
    (hp : IsCond D α p) (hν : ν ∈ α)
    (hW : DP fun c : Fin 2 → V => W (c 0) (c 1) := by prove_def) :
    ∃ q C, SLe D α q p ∧ rst q ν = rst p ν ∧ IsClub α C ∧ ∀ β, β ∈ C → W β q := by
  have hW' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => W (f c) (g c) :=
    fun hf hg => DP.comp₂ hW hf hg
  have hO : IsOrd α := hα.1.1.1
  have hsm := hα.smallCard
  have hss : ∀ {ξ}, ξ ∈ α → succ ξ ⊆ α := fun h => IsOrd.succ_subset hO h
  -- clubs that are disjoint from the supports
  obtain ⟨c, -, hc⟩ := exists_fn
    (R := fun q C => IsClub α C ∧ ∀ ξ, ξ ∈ C → ξ ∉ dom q) (nsP D α) fun q hq =>
      (mem_nsP.1 hq).2.2.1 α hα (Subset.refl α)
  let Φ : V → V → V → Prop := fun i g z =>
    (SLe D α (pfst z) p ∧ ν ∈ psnd z ∧ rst (pfst z) ν = rst p ν) ∧
    (∀ j, j ∈ i → SLe D α (pfst z) (pfst (app g j)) ∧ psnd (app g j) ∈ psnd z ∧
      rst (pfst z) (succ (psnd (app g j))) = rst (pfst (app g j)) (succ (psnd (app g j))) ∧
      psnd z ∈ app c (pfst (app g j))) ∧
    psnd z ∉ dom (pfst z) ∧ TailIn E (succ (psnd z)) (pfst z) ∧ W (psnd z) (pfst z) ∧
    (IsLim i → ∀ ξ, ξ ∈ psnd z → ∃ j, j ∈ i ∧ ξ ∈ psnd (app g j)) ∧ i ⊆ psnd z
  let Y : V := prod (nsP D α) α
  -- it is enough to find a condition that satisfies the requirements up to the ordinal
  have hred : ∀ i g η s, η ∈ α → IsCond D α s → SLe D α s p → ν ∈ η → rst s ν = rst p ν →
      (∀ j, j ∈ i → SLe D α s (pfst (app g j)) ∧ psnd (app g j) ∈ η ∧
        rst s (succ (psnd (app g j))) = rst (pfst (app g j)) (succ (psnd (app g j))) ∧
        η ∈ app c (pfst (app g j))) → η ∉ dom s →
      (IsLim i → ∀ ξ, ξ ∈ η → ∃ j, j ∈ i ∧ ξ ∈ psnd (app g j)) → i ⊆ η →
      ∃ z, z ∈ Y ∧ Φ i g z := fun i g η s hη hs hsp hνη hsν hj hηs hlim hiη => by
    have hηO := hO.mem hη
    have hηS := hηO.succ
    obtain ⟨q₁, hq₁, h1, h2, h3⟩ := hWd η s hη hs
    obtain ⟨q, hq, h4, h5, -⟩ := exists_tailIn hD hE hO hηS hq₁
    have h6 : rst q (succ η) = rst s (succ η) := h4.trans h2
    have h7 : TailLe D (succ η) q s := hD.tailLe_trans hO (hq.tailLe _) h3 (hD.sLe_nLe hq) hs
    have h8 : SLe D α q s := NSData.sLe_of hηS hq.left hs
      (by rw [h6]; exact NSData.sLe_refl (hs.rst (hss hη) hηS)) h7
    have h9 : ∀ ξ, ξ ⊆ succ η → rst q ξ = rst s ξ := fun ξ hξ => by
      rw [← rst_rst (f := q) hξ, h6, rst_rst hξ]
    have h10 : W η q := hWo η q₁ q hη h1 hq.left
      (by rw [h4]; exact hD.nLe_refl (hq₁.rst (hss hη) hηS)) (hq.tailLe _)
    refine ⟨opair q η, opair_mem_prod.2 ⟨mem_nsP.2 hq.left, hη⟩, ?_⟩
    simp only [Φ, pfst_opair, psnd_opair]
    refine ⟨⟨hD.sLe_trans hO h8 hsp, hνη, ?_⟩, fun j hji => ?_, fun h => hηs ?_, h5, h10, hlim, hiη⟩
    · rw [h9 ν fun ξ hξ => mem_succ.2 (.inl (hηO.trans hξ hνη)), hsν]
    · obtain ⟨h11, h12, h13, h14⟩ := hj j hji
      refine ⟨hD.sLe_trans hO h8 h11, h12, ?_, h14⟩
      rw [h9 _ (hηS.1 _ ((hηO.mem h12).succ |>.mem_of_subset_of_mem hηS
        (IsOrd.succ_subset hηO h12) (mem_succ.2 (.inr rfl)))), h13]
    · have : η ∈ dom (rst q (succ η)) := mem_dom_rst.2 ⟨h, mem_succ.2 (.inr rfl)⟩
      rw [h6] at this
      exact (mem_dom_rst.1 this).1
  have step : ∀ i g, i ∈ α → IsFn g (α ∩ i) → (∀ j, j ∈ α → j ∈ i →
      app g j ∈ Y ∧ Φ j (rst g j) (app g j)) → ∃ z, z ∈ Y ∧ Φ i g z := fun i g hi _ ih => by
    have hiO := hO.mem hi
    -- the properties of the sequence constructed so far
    have h1 : ∀ j, j ∈ i → IsCond D α (pfst (app g j)) ∧ psnd (app g j) ∈ α := fun j hj => by
      obtain ⟨a, b, ha, hb, e⟩ := mem_prod.1 (ih j (hO.trans hj hi) hj).1
      rw [e, pfst_opair, psnd_opair]
      exact ⟨mem_nsP.1 ha, hb⟩
    have h2 : ∀ j, j ∈ i → Φ j (rst g j) (app g j) := fun j hj => (ih j (hO.trans hj hi) hj).2
    have h3 : ∀ j k, k ∈ i → j ∈ k → SLe D α (pfst (app g k)) (pfst (app g j)) ∧
        psnd (app g j) ∈ psnd (app g k) ∧ rst (pfst (app g k)) (succ (psnd (app g j))) =
          rst (pfst (app g j)) (succ (psnd (app g j))) ∧
        psnd (app g k) ∈ app c (pfst (app g j)) := fun j k hk hjk => by
      have := (h2 k hk).2.1 j hjk
      rwa [app_rst hjk] at this
    have hcj : ∀ j, j ∈ i → IsClub α (app c (pfst (app g j))) ∧
        ∀ ξ, ξ ∈ app c (pfst (app g j)) → ξ ∉ dom (pfst (app g j)) := fun j hj =>
      hc _ (mem_nsP.2 (h1 j hj).1)
    rcases hiO.cases with rfl | ⟨k, hk, rfl⟩ | hl
    · -- the first step
      obtain ⟨h4, h5⟩ := hc p (mem_nsP.2 hp)
      obtain ⟨η, hη, hνη⟩ := h4.2.1 ν hν
      exact hred ∅ g η p (h4.1 η hη) hp (NSData.sLe_refl hp) hνη rfl
        (fun j hj => (notMem_empty j hj).elim) (h5 η hη)
        (fun h => let ⟨j, hj⟩ := h.2.1; (notMem_empty j hj).elim)
        fun j hj => (notMem_empty j hj).elim
    · -- the successor step
      have hks : k ∈ succ k := mem_succ.2 (.inr rfl)
      have h4 := isClub_family hsm (I := succ k) ⟨succ k, hi, .refl _⟩
        (C := fun j => app c (pfst (app g j))) (by prove_def) fun j hj => (hcj j hj).1
      obtain ⟨η, hη, h5⟩ := h4.2.1 _ (h1 k hks).2
      obtain ⟨hηα, h6⟩ := (mem_sep).1 hη
      have hηO := hO.mem hηα
      have h7 := h2 k hks
      have h8 : ∀ j, j ∈ succ k → psnd (app g j) ∈ η := fun j hj => by
        rcases mem_succ.1 hj with h | rfl
        exacts [hηO.trans (h3 j k hks h).2.1 h5, h5]
      refine hred (succ k) g η (pfst (app g k)) hηα (h1 k hks).1 h7.1.1 (hηO.trans h7.1.2.1 h5)
        h7.1.2.2 (fun j hj => ⟨?_, h8 j hj, ?_, h6 j hj⟩) ((hcj k hks).2 η (h6 k hks))
        (fun h => (mem_irrefl _ (h.2.2 k hks)).elim) fun j hj => ?_
      · rcases mem_succ.1 hj with h | rfl
        exacts [(h3 j k hks h).1, NSData.sLe_refl (h1 j hks).1]
      · rcases mem_succ.1 hj with h | rfl
        exacts [(h3 j k hks h).2.2.1, rfl]
      · exact (hiO.mem hj).mem_of_subset_of_mem hηO (h2 j hj).2.2.2.2.2.2 (h8 j hj)
    · -- the limit step
      let N : V := lam i fun j => psnd (app g j)
      let t : V := lam i fun j => pfst (app g j)
      have hNa : ∀ {j}, j ∈ i → app N j = psnd (app g j) := fun hj => app_lam hj
      have hta : ∀ {j}, j ∈ i → app t j = pfst (app g j) := fun hj => app_lam hj
      let η : V := bigU i fun j => psnd (app g j)
      have hη : ∀ ξ, ξ ∈ η ↔ ∃ j, j ∈ i ∧ ξ ∈ psnd (app g j) := fun ξ => mem_bigU
      have hηO : IsOrd η := isOrd_sUnion fun x hx => by
        obtain ⟨j, hj, rfl⟩ := (mem_repl).1 hx; exact hO.mem (h1 j hj).2
      have hηα : η ∈ α := by
        obtain ⟨β, hβ, h4⟩ := hsm.bounded (a := i) ⟨i, hi, .refl i⟩
          (F := fun j => psnd (app g j)) (by prove_def) fun j hj => (h1 j hj).2
        refine hηO.mem_of_subset_of_mem hO (fun ξ hξ => ?_) hβ
        obtain ⟨j, hj, h5⟩ := (hη ξ).1 hξ
        exact (hO.mem hβ).trans h5 (h4 j hj)
      have hjs : ∀ j, j ∈ i → succ j ∈ i := hl.2.2
      have hNη : ∀ j, j ∈ i → psnd (app g j) ∈ η := fun j hj =>
        (hη _).2 ⟨succ j, hjs j hj, (h3 j (succ j) (hjs j hj) (mem_succ.2 (.inr rfl))).2.1⟩
      have hN : IsNormalSeq i η N := by
        refine ⟨hiO, hηO, fun j hj => ?_, fun j k hk hjk => ?_, fun ξ hξ => ?_,
          fun j hj hjl ξ hξ => ?_⟩
        · rw [hNa hj]; exact hNη j hj
        · rw [hNa hk, hNa (hiO.trans hjk hk)]; exact (h3 j k hk hjk).2.1
        · obtain ⟨j, hj, h4⟩ := (hη ξ).1 hξ
          exact ⟨j, hj, by rwa [hNa hj]⟩
        · rw [hNa hj] at hξ
          obtain ⟨k, hk, h4⟩ := (h2 j hj).2.2.2.2.2.1 hjl ξ hξ
          rw [app_rst hk] at h4
          exact ⟨k, hk, by rwa [hNa (hiO.trans hk hj)]⟩
      -- the ordinals are not in the supports
      have hdis : ∀ j k, j ∈ i → k ∈ i → psnd (app g j) ∉ dom (pfst (app g k)) :=
        fun j k hj hk h => by
          rcases (hiO.mem hj).trichotomy (hiO.mem hk) with h4 | rfl | h4
          · have h5 : psnd (app g j) ∈ dom (rst (pfst (app g k)) (succ (psnd (app g j)))) :=
              mem_dom_rst.2 ⟨h, mem_succ.2 (.inr rfl)⟩
            rw [(h3 j k hk h4).2.2.1] at h5
            exact (h2 j hj).2.2.1 (mem_dom_rst.1 h5).1
          · exact (h2 j hj).2.2.1 h
          · exact (hcj k hk).2 _ (h3 k j hj h4).2.2.2 h
      obtain ⟨u, hu, h4⟩ := NSData.exists_glue (t := t) (hO.1 η hηα) hN
        (fun j hj => by rw [hta hj]; exact (h1 j hj).1)
        (fun j k hk hjk => by
          rw [hta hk, hta (hiO.trans hjk hk)]; exact (h3 j k hk hjk).1)
        (fun j k hk hjk => by
          rw [hta hk, hta (hiO.trans hjk hk), hNa (hiO.trans hjk hk)]; exact (h3 j k hk hjk).2.2.1)
        fun j k hj hk => by rw [hta hk, hNa hj]; exact hdis j k hj hk
      have hηc : ∀ j, j ∈ i → η ∈ app c (pfst (app g j)) := fun j hj => by
        refine (hcj j hj).1.2.2 η hηα ⟨_, hNη j hj⟩ fun ξ hξ => ?_
        obtain ⟨k, hk, h5⟩ := (hη ξ).1 hξ
        obtain ⟨l, hl', hjl, hkl⟩ : ∃ l, l ∈ i ∧ j ∈ l ∧ k ∈ l := by
          rcases (hiO.mem hj).mem_or_subset (hiO.mem hk) with h | h
          · exact ⟨succ k, hjs k hk, mem_succ.2 (.inl h), mem_succ.2 (.inr rfl)⟩
          · exact ⟨succ j, hjs j hj, mem_succ.2 (.inr rfl),
              ((hiO.mem hk).mem_succ_iff (hiO.mem hj)).2 h⟩
        exact ⟨_, (h3 j l hl' hjl).2.2.2, hNη l hl',
          (hO.mem (h1 l hl').2).trans h5 (h3 k l hl' hkl).2.1⟩
      have hηS := hηO.succ
      have huS : IsCond D (succ η) u := hu.of_subset (fun ξ hξ => mem_succ.2 (.inl hξ)) hηO
      -- the conditions with the common initial segment `u`
      have hru : ∀ j, j ∈ i → rst (pfst (app g j)) (succ η) = rst (pfst (app g j)) η := fun j hj =>
        ((h1 j hj).1.1.rst _).ext ((h1 j hj).1.1.rst _) (SetModel.ext fun x => by
          rw [mem_dom_rst, mem_dom_rst]
          refine and_congr_right fun hx => ⟨fun h => (mem_succ.1 h).resolve_right fun h' => ?_,
            fun h => mem_succ.2 (.inl h)⟩
          exact (hcj j hj).2 η (hηc j hj) (h' ▸ hx)) fun x hx => by
            have h5 := (mem_dom_rst.1 hx).2
            rw [app_rst h5]
            by_cases h6 : x ∈ η
            · rw [app_rst h6]
            · have h7 := (mem_succ.1 h5).resolve_left h6
              exact ((hcj j hj).2 η (hηc j hj) (h7 ▸ (mem_dom_rst.1 hx).1)).elim
      have huj : ∀ j, j ∈ i → SLe D (succ η) u (rst (pfst (app g j)) (succ η)) := fun j hj => by
        have h5 := (h4 j hj).2
        rw [hta hj, ← hru j hj] at h5
        exact sLe_iff.2 ⟨huS, (h1 j hj).1.rst (hss hηα) hηS, (sLe_iff.1 h5).2.2⟩
      let f : V := lam i fun j => splice (succ η) u (pfst (app g j))
      have hfa : ∀ {j}, j ∈ i → app f j = splice (succ η) u (pfst (app g j)) := fun hj => app_lam hj
      have hfs : ∀ j, j ∈ i → SLe D α (app f j) (pfst (app g j)) := fun j hj => by
        rw [hfa hj]; exact hD.splice_sLe hO hηS (hss hηα) (h1 j hj).1 (huj j hj)
      have hfr : ∀ j, j ∈ i → rst (app f j) (succ η) = u := fun j hj => by
        rw [hfa hj]; exact NSData.rst_splice_self huS (h1 j hj).1.1
      have hft : ∀ j γ, j ∈ i → γ ∈ dom (app f j) → γ ∉ succ η → γ ∈ dom (pfst (app g j)) ∧
          app (app f j) γ = app (pfst (app g j)) γ ∧
          NLe D γ (rst (app f j) γ) (rst (pfst (app g j)) γ) := fun j γ hj hγ hγη => by
        have h5 := (hfs j hj).left.2.1 γ hγ
        have h6 := (hD.sLe_nLe (hfs j hj)).rst (hO.1 γ h5.1) (hO.mem h5.1)
        rw [hfa hj] at hγ h6 ⊢
        exact ⟨((mem_dom_splice.1 hγ).resolve_left fun h => hγη h.1).2, app_splice_of_notMem hγη,
          h6⟩
      obtain ⟨s, hs, h5, -, h6, -⟩ := exists_lower hD hE (f := f) hO hηS (hss hηα) huS hiO
        (fun j hj => ⟨(hfs j hj).left, hfr j hj, fun γ hγ hγη => by
          obtain ⟨h7, h8, h9⟩ := hft j γ hj hγ hγη
          rw [h8]
          refine (hE γ ((h1 j hj).1.2.1 γ h7).2).mono _ _ _
            ((h2 j hj).2.2.2.1 γ h7 fun h => hγη ?_) h9
          exact mem_succ.2 (.inl (IsOrd.succ_subset hηO (hNη j hj) γ h))⟩)
        (fun j k hk hjk => NSData.sLe_of hηS (hfs k hk).left (hfs j (hiO.trans hjk hk)).left
          (by rw [hfr k hk, hfr j (hiO.trans hjk hk)]; exact NSData.sLe_refl huS) fun γ hγ hγη => by
            have hj := hiO.trans hjk hk
            obtain ⟨h7, h8, -⟩ := hft j γ hj hγ hγη
            obtain ⟨h9, h10⟩ := (sLe_iff.1 (h3 j k hk hjk).1).2.2 γ h7
            have h11 : γ ∈ dom (app f k) := by
              rw [hfa hk]; exact mem_dom_splice.2 (.inr ⟨hγη, h9⟩)
            obtain ⟨-, h12, h13⟩ := hft k γ hk h11 hγη
            rw [h8, h12]
            exact ⟨h11, (hD.iterand γ ((h1 j hj).1.2.1 γ h7).2).mono_S _ _ _ _ h10 h13⟩)
        fun γ _ hγα hγη => by
          have hγO := hO.mem hγα
          have h7 : succ η ⊆ γ := (hγO.mem_or_subset hηS).resolve_left hγη
          refine hiO.mem_of_subset_of_mem hγO (fun j hj => ?_) (h7 η (mem_succ.2 (.inr rfl)))
          exact (hiO.mem hj).mem_of_subset_of_mem hηO (h2 j hj).2.2.2.2.2.2 (hNη j hj)
      obtain ⟨j₀, hj₀⟩ := hl.2.1
      have h7 : ∀ j, j ∈ i → SLe D α s (pfst (app g j)) := fun j hj =>
        hD.sLe_trans hO (h6 j hj) (hfs j hj)
      have h8 : ∀ ξ, ξ ⊆ succ η → rst s ξ = rst u ξ := fun ξ hξ => by
        rw [← h5, rst_rst hξ]
      have h9 : ∀ j, j ∈ i → rst s (succ (psnd (app g j))) =
          rst (pfst (app g j)) (succ (psnd (app g j))) := fun j hj => by
        have := (h4 j hj).1
        rw [hta hj, hNa hj] at this
        rw [h8 _ fun ξ hξ => mem_succ.2 (.inl (IsOrd.succ_subset hηO (hNη j hj) ξ hξ)), this]
      have h10 := (h2 j₀ hj₀).1
      refine hred i g η s hηα hs (hD.sLe_trans hO (h7 j₀ hj₀) h10.1)
        (hηO.trans h10.2.1 (hNη j₀ hj₀)) ?_
        (fun j hj => ⟨h7 j hj, hNη j hj, h9 j hj, hηc j hj⟩) (fun h => ?_)
        (fun _ ξ hξ => (hη ξ).1 hξ)
        fun j hj => (hiO.mem hj).mem_of_subset_of_mem hηO (h2 j hj).2.2.2.2.2.2 (hNη j hj)
      · have h11 : ν ⊆ succ (psnd (app g j₀)) := fun ξ hξ =>
          mem_succ.2 (.inl ((hO.mem (h1 j₀ hj₀).2).trans hξ h10.2.1))
        rw [← h10.2.2, ← rst_rst (f := s) h11, h9 j₀ hj₀, rst_rst h11]
      · have h11 : η ∈ dom (rst s (succ η)) := mem_dom_rst.2 ⟨h, mem_succ.2 (.inr rfl)⟩
        rw [h5] at h11
        exact mem_irrefl η (hu.2.1 η h11).1
  -- the sequence of length `α`
  obtain ⟨g, -, hg⟩ := exists_rec (fun i hi => hO.mem hi) step (by prove_def)
  have h1 : ∀ j, j ∈ α → IsCond D α (pfst (app g j)) ∧ psnd (app g j) ∈ α := fun j hj => by
    obtain ⟨a, b, ha, hb, e⟩ := mem_prod.1 (hg j hj).1
    rw [e, pfst_opair, psnd_opair]
    exact ⟨mem_nsP.1 ha, hb⟩
  have h2 : ∀ j, j ∈ α → Φ j (rst g j) (app g j) := fun j hj => (hg j hj).2
  have h3 : ∀ j k, k ∈ α → j ∈ k → SLe D α (pfst (app g k)) (pfst (app g j)) ∧
      psnd (app g j) ∈ psnd (app g k) ∧ rst (pfst (app g k)) (succ (psnd (app g j))) =
        rst (pfst (app g j)) (succ (psnd (app g j))) ∧
      psnd (app g k) ∈ app c (pfst (app g j)) := fun j k hk hjk => by
    have := (h2 k hk).2.1 j hjk
    rwa [app_rst hjk] at this
  let N : V := lam α fun j => psnd (app g j)
  let t : V := lam α fun j => pfst (app g j)
  have hNa : ∀ {j}, j ∈ α → app N j = psnd (app g j) := fun hj => app_lam hj
  have hta : ∀ {j}, j ∈ α → app t j = pfst (app g j) := fun hj => app_lam hj
  have hN : IsNormalSeq α α N := by
    refine ⟨hO, hO, fun j hj => ?_, fun j k hk hjk => ?_, fun ξ hξ => ?_, fun j hj hjl ξ hξ => ?_⟩
    · rw [hNa hj]; exact (h1 j hj).2
    · rw [hNa hk, hNa (hO.trans hjk hk)]; exact (h3 j k hk hjk).2.1
    · have h4 := hα.1.1.2.2 ξ hξ
      exact ⟨succ ξ, h4, by rw [hNa h4]; exact (h2 _ h4).2.2.2.2.2.2 ξ (mem_succ.2 (.inr rfl))⟩
    · rw [hNa hj] at hξ
      obtain ⟨k, hk, h4⟩ := (h2 j hj).2.2.2.2.2.1 hjl ξ hξ
      rw [app_rst hk] at h4
      exact ⟨k, hk, by rwa [hNa (hO.trans hk hj)]⟩
  have hdis : ∀ j k, j ∈ α → k ∈ α → psnd (app g j) ∉ dom (pfst (app g k)) := fun j k hj hk h => by
    rcases (hO.mem hj).trichotomy (hO.mem hk) with h4 | rfl | h4
    · have h5 : psnd (app g j) ∈ dom (rst (pfst (app g k)) (succ (psnd (app g j)))) :=
        mem_dom_rst.2 ⟨h, mem_succ.2 (.inr rfl)⟩
      rw [(h3 j k hk h4).2.2.1] at h5
      exact (h2 j hj).2.2.1 (mem_dom_rst.1 h5).1
    · exact (h2 j hj).2.2.1 h
    · exact (hc _ (mem_nsP.2 (h1 k hk).1)).2 _ (h3 k j hj h4).2.2.2 h
  obtain ⟨q, hq, h4⟩ := NSData.exists_glue (t := t) (Subset.refl α) hN
    (fun j hj => by rw [hta hj]; exact (h1 j hj).1)
    (fun j k hk hjk => by rw [hta hk, hta (hO.trans hjk hk)]; exact (h3 j k hk hjk).1)
    (fun j k hk hjk => by
      rw [hta hk, hta (hO.trans hjk hk), hNa (hO.trans hjk hk)]; exact (h3 j k hk hjk).2.2.1)
    fun j k hj hk => by rw [hta hk, hNa hj]; exact hdis j k hj hk
  have h5 : ∀ j, j ∈ α → SLe D α q (pfst (app g j)) ∧ rst q (succ (psnd (app g j))) =
      rst (pfst (app g j)) (succ (psnd (app g j))) := fun j hj => by
    have := h4 j hj
    rw [hta hj, hNa hj, (h1 j hj).1.rst_self] at this
    exact ⟨this.2, this.1⟩
  have h0 : ∅ ∈ α := hO.trans empty_mem_omega hα.2.1
  have h6 := (h2 ∅ h0).1
  refine ⟨q, _, hD.sLe_trans hO (h5 ∅ h0).1 h6.1, ?_, hN.isClub, fun β hβ => ?_⟩
  · have h7 : ν ⊆ succ (psnd (app g ∅)) := fun ξ hξ =>
      mem_succ.2 (.inl ((hO.mem (h1 ∅ h0).2).trans hξ h6.2.1))
    rw [← h6.2.2, ← rst_rst (f := q) h7, (h5 ∅ h0).2, rst_rst h7]
  · obtain ⟨j, hj, rfl⟩ := (mem_repl).1 hβ
    rw [hNa hj]
    have h7 := (h1 j hj).2
    refine hWo _ _ q h7 (h2 j hj).2.2.2.2.1 hq ?_ ((h5 j hj).1.tailLe _)
    rw [(h5 j hj).2]
    exact hD.nLe_refl ((h1 j hj).1.rst (hss h7) (hO.mem h7).succ)

end NSClosed

end ZFC

end SetModel
