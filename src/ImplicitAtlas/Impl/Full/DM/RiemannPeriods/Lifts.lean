import Mathlib

/-! Primitives of a locally constant real Čech `1`-cocycle along continuous maps
(Forster, *Lectures on Riemann Surfaces*, §10 and §15: integration along curves and monodromy). -/

open Set Filter
open scoped Topology unitInterval

namespace ImplicitAtlas.Full.DM.Impl.RiemannPeriods

/-- A locally constant real Čech `1`-cocycle on an open cover, with a chosen index at each point. -/
structure Cocycle (M : Type) [TopologicalSpace M] where
  ι : Type
  U : ι → Set M
  isOpen : ∀ i, IsOpen (U i)
  ix : M → ι
  mem_ix : ∀ x, x ∈ U (ix x)
  b : ι → ι → M → ℝ
  lc : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, b i j y = b i j x
  coc : ∀ i j l, ∀ x ∈ U i ∩ U j ∩ U l, b i j x + b j l x = b i l x

theorem isPreconnected_Icc_unit (a b : I) : IsPreconnected (Icc a b) := by
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.1
  have h : Subtype.val '' Icc a b = Icc (a : ℝ) b := by
    ext v
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨v, ⟨a.2.1.trans h1, h2.trans b.2.2⟩⟩, ⟨h1, h2⟩, rfl⟩
  rw [h]
  exact isPreconnected_Icc

theorem isPreconnected_univ_unit : IsPreconnected (univ : Set I) := by
  have h : Icc (0 : I) 1 = univ :=
    eq_univ_of_forall fun z => ⟨z.2.1, z.2.2⟩
  rw [← h]
  exact isPreconnected_Icc_unit _ _

theorem trans_left {M : Type} [TopologicalSpace M] {x y z : M} (γ : Path x y) (δ : Path y z)
    (t s : I) (h : (t : ℝ) = (s : ℝ) / 2) : (γ.trans δ) t = γ s := by
  have ht : (t : ℝ) ≤ 1 / 2 := by rw [h]; linarith [s.2.2]
  rw [Path.trans_apply, dif_pos ht]
  congr 1
  exact Subtype.ext (show 2 * (t : ℝ) = s by rw [h]; ring)

theorem trans_right {M : Type} [TopologicalSpace M] {x y z : M} (γ : Path x y) (δ : Path y z)
    (t s : I) (h : (t : ℝ) = ((s : ℝ) + 1) / 2) : (γ.trans δ) t = δ s := by
  rw [Path.trans_apply]
  split_ifs with h'
  · have s0 : (s : ℝ) = 0 := le_antisymm (by rw [h] at h'; linarith) s.2.1
    have hs : s = 0 := Subtype.ext s0
    rw [hs, δ.source]
    refine Eq.trans (congrArg γ ?_) γ.target
    exact Subtype.ext (show 2 * (t : ℝ) = 1 by rw [h, s0]; ring)
  · congr 1
    exact Subtype.ext (show 2 * (t : ℝ) - 1 = s by rw [h]; ring)

namespace Cocycle

variable {M : Type} [TopologicalSpace M] (K : Cocycle M)
variable {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]

theorem add_b {i j l : K.ι} {x : M} (hi : x ∈ K.U i) (hj : x ∈ K.U j) (hl : x ∈ K.U l) :
    K.b i j x + K.b j l x = K.b i l x := K.coc i j l x ⟨⟨hi, hj⟩, hl⟩

theorem b_self {i : K.ι} {x : M} (h : x ∈ K.U i) : K.b i i x = 0 := by
  have := K.add_b h h h
  linarith

/-- Value of a primitive along `σ₁`, read in the chart `i`. -/
def val (σ₁ : Z → M) (F : Z → ℝ) (i : K.ι) (z : Z) : ℝ := F z + K.b (K.ix (σ₁ z)) i (σ₁ z)

/-- `F` is a primitive of the cocycle along `σ₁` on `s`. -/
def IsLiftOn (σ₁ : Z → M) (F : Z → ℝ) (s : Set Z) : Prop :=
  ∀ z₀ ∈ s, ∀ i, σ₁ z₀ ∈ K.U i → ∀ᶠ z in 𝓝[s] z₀, K.val σ₁ F i z = K.val σ₁ F i z₀

variable {K}

theorem IsLiftOn.mono {σ₁ : Z → M} {F : Z → ℝ} {s t : Set Z} (h : K.IsLiftOn σ₁ F t)
    (hst : s ⊆ t) : K.IsLiftOn σ₁ F s :=
  fun z₀ hz i hi => (h z₀ (hst hz) i hi).filter_mono (nhdsWithin_mono _ hst)

theorem IsLiftOn.comp {σ₁ : Z → M} {F : Z → ℝ} (h : K.IsLiftOn σ₁ F univ) (g : C(Y, Z)) :
    K.IsLiftOn (σ₁ ∘ g) (F ∘ g) univ := by
  intro y₀ _ i hi
  have := h (g y₀) (mem_univ _) i hi
  rw [nhdsWithin_univ] at this ⊢
  exact (g.continuous.tendsto y₀).eventually this

theorem IsLiftOn.val_eq {σ₁ : Z → M} {F : Z → ℝ} {s : Set Z} (h : K.IsLiftOn σ₁ F s)
    (hs : IsPreconnected s) {i : K.ι} (hi : ∀ z ∈ s, σ₁ z ∈ K.U i) {x y : Z} (hx : x ∈ s)
    (hy : y ∈ s) : K.val σ₁ F i x = K.val σ₁ F i y := by
  haveI : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have hc : IsLocallyConstant (fun z : s => K.val σ₁ F i z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have := h z z.2 i (hi z z.2)
    rw [nhdsWithin_eq_map_subtype_coe z.2, eventually_map] at this
    exact this
  exact hc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

theorem IsLiftOn.sub_eq {σ₁ : Z → M} {F G : Z → ℝ} {s : Set Z} (hF : K.IsLiftOn σ₁ F s)
    (hG : K.IsLiftOn σ₁ G s) (hs : IsPreconnected s) {x y : Z} (hx : x ∈ s) (hy : y ∈ s) :
    F x - G x = F y - G y := by
  haveI : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have hc : IsLocallyConstant (fun z : s => F z - G z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have this := (hF z z.2 _ (K.mem_ix (σ₁ z))).and (hG z z.2 _ (K.mem_ix (σ₁ z)))
    rw [nhdsWithin_eq_map_subtype_coe z.2, eventually_map] at this
    refine this.mono fun w hw => ?_
    have e1 := hw.1
    have e2 := hw.2
    simp only [val] at e1 e2
    linarith
  exact hc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

theorem IsLiftOn.union {σ₁ : Z → M} {F : Z → ℝ} {s t : Set Z} (hs : IsClosed s) (ht : IsClosed t)
    (h1 : K.IsLiftOn σ₁ F s) (h2 : K.IsLiftOn σ₁ F t) : K.IsLiftOn σ₁ F (s ∪ t) := by
  have key : ∀ (u : Set Z), IsClosed u → K.IsLiftOn σ₁ F u → ∀ z₀ i, σ₁ z₀ ∈ K.U i →
      ∀ᶠ z in 𝓝[u] z₀, K.val σ₁ F i z = K.val σ₁ F i z₀ := by
    intro u hu h z₀ i hi
    by_cases hz : z₀ ∈ u
    · exact h z₀ hz i hi
    · have : ∀ᶠ z in 𝓝[u] z₀, False := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hu.isOpen_compl.mem_nhds hz)] with z h1 h2 using h2 h1
      exact this.mono fun _ h => h.elim
  intro z₀ _ i hi
  rw [nhdsWithin_union, eventually_sup]
  exact ⟨key s hs h1 z₀ i hi, key t ht h2 z₀ i hi⟩

theorem IsLiftOn.congr {σ₁ : Z → M} {F G : Z → ℝ} {s : Set Z} (h : K.IsLiftOn σ₁ F s)
    (he : EqOn G F s) : K.IsLiftOn σ₁ G s := by
  intro z₀ hz i hi
  filter_upwards [h z₀ hz i hi, self_mem_nhdsWithin] with z hz1 hz2
  simp only [val] at hz1 ⊢
  rw [he hz2, he hz]
  exact hz1

variable (K)

theorem isLiftOn_chart (σ₁ : C(Z, M)) (s : Set Z) (j : K.ι) (hj : ∀ z ∈ s, σ₁ z ∈ K.U j) (C : ℝ) :
    K.IsLiftOn σ₁ (fun z => C - K.b (K.ix (σ₁ z)) j (σ₁ z)) s := by
  intro z₀ hz i hi
  have h1 : ∀ᶠ z in 𝓝[s] z₀, σ₁ z ∈ K.U i :=
    nhdsWithin_le_nhds (σ₁.continuous.continuousAt.preimage_mem_nhds ((K.isOpen i).mem_nhds hi))
  have h2 : ∀ᶠ z in 𝓝[s] z₀, K.b j i (σ₁ z) = K.b j i (σ₁ z₀) :=
    nhdsWithin_le_nhds (σ₁.continuous.continuousAt.eventually (K.lc j i (σ₁ z₀) ⟨hj z₀ hz, hi⟩))
  have key : ∀ z ∈ s, σ₁ z ∈ K.U i →
      K.val σ₁ (fun z => C - K.b (K.ix (σ₁ z)) j (σ₁ z)) i z = C + K.b j i (σ₁ z) := by
    intro z hzs hzi
    have := K.add_b (K.mem_ix (σ₁ z)) (hj z hzs) hzi
    simp only [val]
    linarith
  filter_upwards [h1, h2, self_mem_nhdsWithin] with z a b c
  rw [key z c a, key z₀ hz hi, b]

theorem exists_lift_path (σ₁ : C(I, M)) : ∃ F : I → ℝ, K.IsLiftOn σ₁ F univ := by
  obtain ⟨t, t0, tm, ⟨N, tN⟩, hj⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => σ₁ ⁻¹' K.U i) (fun i => (K.isOpen i).preimage σ₁.continuous)
    (fun z _ => mem_iUnion.2 ⟨K.ix (σ₁ z), K.mem_ix _⟩)
  choose j hj using hj
  have key : ∀ n, ∃ F : I → ℝ, K.IsLiftOn σ₁ F (Icc 0 (t n)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨_, K.isLiftOn_chart σ₁ _ (K.ix (σ₁ 0)) (fun z hz => ?_) 0⟩
      rw [t0] at hz
      have h : z = 0 := le_antisymm hz.2 hz.1
      rw [h]
      exact K.mem_ix _
    | succ n ih =>
      obtain ⟨F, hF⟩ := ih
      let C : ℝ := F (t n) + K.b (K.ix (σ₁ (t n))) (j n) (σ₁ (t n))
      let G : I → ℝ := fun z => if z ≤ t n then F z else C - K.b (K.ix (σ₁ z)) (j n) (σ₁ z)
      refine ⟨G, ?_⟩
      have h1 : K.IsLiftOn σ₁ G (Icc 0 (t n)) := hF.congr fun z hz => if_pos hz.2
      have h2 : K.IsLiftOn σ₁ G (Icc (t n) (t (n + 1))) := by
        refine (K.isLiftOn_chart σ₁ _ (j n) (fun z hz => hj n hz) C).congr fun z hz => ?_
        by_cases h : z ≤ t n
        · have e : z = t n := le_antisymm h hz.1
          show (if z ≤ t n then F z else _) = _
          rw [if_pos h, e]
          show F (t n) = F (t n) + K.b (K.ix (σ₁ (t n))) (j n) (σ₁ (t n))
            - K.b (K.ix (σ₁ (t n))) (j n) (σ₁ (t n))
          ring
        · exact if_neg h
      have := IsLiftOn.union isClosed_Icc isClosed_Icc h1 h2
      rwa [Icc_union_Icc_eq_Icc (show (0 : I) ≤ t n from (t n).2.1) (tm n.le_succ)] at this
  obtain ⟨F, hF⟩ := key N
  refine ⟨F, ?_⟩
  have h : Icc (0 : I) (t N) = univ := by
    rw [tN N le_rfl]
    exact eq_univ_of_forall fun z => ⟨z.2.1, z.2.2⟩
  rwa [h] at hF

/-- Primitives exist on every space which contracts to a point. -/
theorem exists_lift_of_contraction (σ₁ : C(Z, M)) (H : C(I × Z, Z)) (z₀ : Z)
    (h0 : ∀ z, H (0, z) = z₀) (h1 : ∀ z, H (1, z) = z) : ∃ F : Z → ℝ, K.IsLiftOn σ₁ F univ := by
  have hcont : Continuous (fun q : Z × I => σ₁ (H (q.2, q.1))) :=
    σ₁.continuous.comp (H.continuous.comp (continuous_snd.prod_mk continuous_fst))
  have pc : ∀ s : I, Continuous (fun z => σ₁ (H (s, z))) := fun s =>
    hcont.comp (continuous_id.prod_mk continuous_const)
  let p (z : Z) : C(I, M) := ⟨fun s => σ₁ (H (s, z)),
    hcont.comp (continuous_const.prod_mk continuous_id)⟩
  choose G hG using fun z => K.exists_lift_path (p z)
  refine ⟨fun z => G z 1 - G z 0, fun z₁ _ i hi => ?_⟩
  rw [nhdsWithin_univ]
  obtain ⟨t, t0, tm, ⟨N, tN⟩, hj⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => (p z₁) ⁻¹' K.U i) (fun i => (K.isOpen i).preimage (p z₁).continuous)
    (fun s _ => mem_iUnion.2 ⟨K.ix (p z₁ s), K.mem_ix _⟩)
  choose j hj using hj
  have tube : ∀ᶠ z in 𝓝 z₁, ∀ k ∈ Finset.range N, ∀ s ∈ Icc (t k) (t (k + 1)),
      p z s ∈ K.U (j k) := by
    rw [eventually_all_finset]
    intro k _
    refine (isClosed_Icc.isCompact).eventually_forall_of_forall_eventually fun s hs => ?_
    exact hcont.continuousAt.preimage_mem_nhds ((K.isOpen _).mem_nhds (hj k hs))
  have near : ∀ᶠ z in 𝓝 z₁, ∀ k ∈ Finset.range (N + 1),
      p z (t k) ∈ K.U (K.ix (p z₁ (t k))) := by
    rw [eventually_all_finset]
    intro k _
    exact (pc (t k)).continuousAt.preimage_mem_nhds ((K.isOpen _).mem_nhds (K.mem_ix _))
  have const : ∀ᶠ z in 𝓝 z₁, ∀ k ∈ Finset.range N,
      K.b (K.ix (p z₁ (t k))) (j k) (p z (t k))
          = K.b (K.ix (p z₁ (t k))) (j k) (p z₁ (t k)) ∧
        K.b (K.ix (p z₁ (t (k + 1)))) (j k) (p z (t (k + 1)))
          = K.b (K.ix (p z₁ (t (k + 1)))) (j k) (p z₁ (t (k + 1))) := by
    rw [eventually_all_finset]
    intro k _
    refine ((pc (t k)).continuousAt.eventually
      (K.lc _ _ _ ⟨K.mem_ix _, hj k (left_mem_Icc.2 (tm k.le_succ))⟩)).and
      ((pc (t (k + 1))).continuousAt.eventually
        (K.lc _ _ _ ⟨K.mem_ix _, hj k (right_mem_Icc.2 (tm k.le_succ))⟩))
  have hend : ∀ z, p z (t N) = σ₁ z := fun z => by
    show σ₁ (H (t N, z)) = σ₁ z
    rw [tN N le_rfl, h1]
  have hstart : ∀ z, p z (t 0) = σ₁ z₀ := fun z => by
    show σ₁ (H (t 0, z)) = σ₁ z₀
    rw [t0, h0]
  have last : ∀ᶠ z in 𝓝 z₁, σ₁ z ∈ K.U i ∧
      K.b (K.ix (σ₁ z₁)) i (σ₁ z) = K.b (K.ix (σ₁ z₁)) i (σ₁ z₁) :=
    Filter.Eventually.and
      (σ₁.continuous.continuousAt.preimage_mem_nhds ((K.isOpen i).mem_nhds hi))
      (σ₁.continuous.continuousAt.eventually (K.lc _ _ _ ⟨K.mem_ix _, hi⟩))
  filter_upwards [tube, near, const, last] with z htube hnear hconst hlast
  let e (k : ℕ) : ℝ := K.b (K.ix (p z (t k))) (K.ix (p z₁ (t k))) (p z (t k))
  have step : ∀ k ≤ N, (G z (t k) - G z 0) - (G z₁ (t k) - G z₁ 0) + e k = 0 := by
    intro k hk
    induction k with
    | zero =>
      have e0 : e 0 = 0 := by
        simp only [e, hstart]
        exact K.b_self (K.mem_ix _)
      rw [e0, t0]
      ring
    | succ k ih =>
      have hk1 : k ∈ Finset.range N := Finset.mem_range.2 hk
      have hs : IsPreconnected (Icc (t k) (t (k + 1))) := isPreconnected_Icc_unit _ _
      have l : t k ∈ Icc (t k) (t (k + 1)) := left_mem_Icc.2 (tm k.le_succ)
      have r : t (k + 1) ∈ Icc (t k) (t (k + 1)) := right_mem_Icc.2 (tm k.le_succ)
      have A := ((hG z).mono (subset_univ _)).val_eq hs (i := j k)
        (fun s hs => htube k hk1 s hs) r l
      have B := ((hG z₁).mono (subset_univ _)).val_eq hs (i := j k) (fun s hs => hj k hs) r l
      have split : ∀ m ∈ Finset.range (N + 1), p z (t m) ∈ K.U (j k) →
          K.b (K.ix (p z (t m))) (j k) (p z (t m))
            = e m + K.b (K.ix (p z₁ (t m))) (j k) (p z (t m)) := fun m hm hmj =>
        (K.add_b (K.mem_ix _) (hnear m hm) hmj).symm
      have sk := split k (Finset.mem_range.2 (by omega)) (htube k hk1 _ l)
      have sk1 := split (k + 1) (Finset.mem_range.2 (by omega)) (htube k hk1 _ r)
      rw [(hconst k hk1).1] at sk
      rw [(hconst k hk1).2] at sk1
      simp only [val] at A B
      rw [sk, sk1] at A
      have ih' := ih (by omega)
      linarith
  have fin := step N le_rfl
  have eN : e N = K.b (K.ix (σ₁ z)) (K.ix (σ₁ z₁)) (σ₁ z) := by simp only [e, hend]
  rw [eN, tN N le_rfl] at fin
  have hz1 : σ₁ z ∈ K.U (K.ix (σ₁ z₁)) := by
    have := hnear N (Finset.mem_range.2 (by omega))
    rwa [hend, hend] at this
  have add := K.add_b (K.mem_ix (σ₁ z)) hz1 hlast.1
  show G z 1 - G z 0 + K.b (K.ix (σ₁ z)) i (σ₁ z)
    = G z₁ 1 - G z₁ 0 + K.b (K.ix (σ₁ z₁)) i (σ₁ z₁)
  rw [← add, hlast.2]
  linarith

/-- The integral of the cocycle along a path. -/
noncomputable def integral (γ : C(I, M)) : ℝ :=
  (K.exists_lift_path γ).choose 1 - (K.exists_lift_path γ).choose 0

theorem integral_eq {γ : C(I, M)} {F : I → ℝ} (hF : K.IsLiftOn γ F univ) :
    K.integral γ = F 1 - F 0 := by
  have := (K.exists_lift_path γ).choose_spec.sub_eq hF isPreconnected_univ_unit
    (x := 1) (y := 0) (mem_univ _) (mem_univ _)
  unfold integral
  linarith

theorem integral_trans {x y z : M} (γ : Path x y) (δ : Path y z) :
    K.integral (γ.trans δ).toContinuousMap
      = K.integral γ.toContinuousMap + K.integral δ.toContinuousMap := by
  obtain ⟨F, hF⟩ := K.exists_lift_path (γ.trans δ).toContinuousMap
  let g1 : C(I, I) := ⟨fun t => ⟨(t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩,
    Continuous.subtype_mk (continuous_subtype_val.div_const 2) _⟩
  let g2 : C(I, I) := ⟨fun t => ⟨((t : ℝ) + 1) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩,
    Continuous.subtype_mk ((continuous_subtype_val.add continuous_const).div_const 2) _⟩
  have e1 : ((γ.trans δ).toContinuousMap : I → M) ∘ g1 = γ.toContinuousMap :=
    funext fun t => trans_left γ δ (g1 t) t rfl
  have e2 : ((γ.trans δ).toContinuousMap : I → M) ∘ g2 = δ.toContinuousMap :=
    funext fun t => trans_right γ δ (g2 t) t rfl
  have h1 := hF.comp g1
  have h2 := hF.comp g2
  rw [e1] at h1
  rw [e2] at h2
  have a0 : g1 0 = 0 := Subtype.ext (show ((0 : I) : ℝ) / 2 = ((0 : I) : ℝ) by simp)
  have a1 : g1 1 = g2 0 := Subtype.ext (show ((1 : I) : ℝ) / 2 = (((0 : I) : ℝ) + 1) / 2 by simp)
  have a2 : g2 1 = 1 := Subtype.ext (show (((1 : I) : ℝ) + 1) / 2 = ((1 : I) : ℝ) by
    rw [Set.Icc.coe_one]; norm_num)
  rw [K.integral_eq hF, K.integral_eq h1, K.integral_eq h2]
  simp only [Function.comp_apply, a0, a1, a2]
  ring

end Cocycle

end ImplicitAtlas.Full.DM.Impl.RiemannPeriods
