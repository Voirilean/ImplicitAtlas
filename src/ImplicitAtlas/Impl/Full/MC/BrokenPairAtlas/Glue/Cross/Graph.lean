import ImplicitAtlas.Specs.Full.MC.MorseSmale
import ImplicitAtlas.Impl.Full.MC.StableManifold.Proof

/-!
# Local facts for the cross-sectional disks

The gradient flow increases `f`; a point of the stable set of `p` close enough to `p` never leaves
a prescribed neighbourhood of `p`; hence it lies on the local stable graph at `p`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Cross

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
open ImplicitAtlas.Impl.Full.MC.StableManifold

attribute [local instance 2000] GradientFlowExistence.t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}

/-! ### The flow -/

theorem flow_hasMFDerivAt (F : GradientFlow J f) (x : X) (s : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => F.act t x) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (MC.gradient J f (F.act s x))) :=
  (gradientLine_iff M J f _).mp (F.solves x) s

theorem flow_contMDiff (F : GradientFlow J f) (t : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F.act t) := by
  haveI := M.symp.manifold
  exact F.smooth.comp (contMDiff_const.prod_mk contMDiff_id)

theorem flow_continuous_time (F : GradientFlow J f) (x : X) : Continuous fun t => F.act t x :=
  continuous_iff_continuousAt.mpr fun t => (flow_hasMFDerivAt F x t).continuousAt

theorem flow_cancel (F : GradientFlow J f) (t : ℝ) (x : X) : F.act (-t) (F.act t x) = x := by
  rw [← F.compose, neg_add_cancel, F.initial]

theorem flow_mdifferentiableAt (F : GradientFlow J f) (t : ℝ) (x : X) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x := by
  haveI := M.symp.manifold
  exact (flow_contMDiff F t x).mdifferentiableAt (by exact_mod_cast le_top)

theorem flow_mfderiv_injective (F : GradientFlow J f) (t : ℝ) (z : X) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) z) := by
  have e : F.act (-t) ∘ F.act t = id := funext fun x => flow_cancel F t x
  have h1 := mfderiv_comp z (flow_mdifferentiableAt F (-t) _) (flow_mdifferentiableAt F t z)
  rw [e, mfderiv_id] at h1
  intro a b hab
  have ha := DFunLike.congr_fun h1 a
  have hb := DFunLike.congr_fun h1 b
  refine ha.trans (Eq.trans ?_ hb.symm)
  exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act (-t)) (F.act t z)) hab

theorem flow_mfderiv_gradient (F : GradientFlow J f) (τ : ℝ) (z : X) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act τ) z (MC.gradient J f z) =
      MC.gradient J f (F.act τ z) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (F.act τ ∘ fun t => F.act t z) 0
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act τ) (F.act 0 z)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (MC.gradient J f (F.act 0 z)))) :=
    HasMFDerivAt.comp 0 (flow_mdifferentiableAt F τ _).hasMFDerivAt (flow_hasMFDerivAt F z 0)
  have e : (F.act τ ∘ fun t => F.act t z) = fun t => F.act t (F.act τ z) := by
    funext t
    show F.act τ (F.act t z) = F.act t (F.act τ z)
    rw [← F.compose, ← F.compose, add_comm]
  rw [e] at h1
  have h3 := DFunLike.congr_fun
    (hasMFDerivAt_unique h1 (flow_hasMFDerivAt F (F.act τ z) 0)) (1 : ℝ)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act τ) (F.act 0 z)
      ((1 : ℝ) • (show E from MC.gradient J f (F.act 0 z))) =
    (1 : ℝ) • (show E from MC.gradient J f (F.act 0 (F.act τ z))) at h3
  rw [one_smul, one_smul, F.initial, F.initial] at h3
  exact h3

/-! ### The function along the flow -/

variable (J f) in
/-- The squared speed of the gradient. -/
def speed (y : X) : ℝ := metric J y (MC.gradient J f y) (MC.gradient J f y)

theorem speed_nonneg (y : X) : 0 ≤ speed J f y := by
  by_cases h : MC.gradient J f y = 0
  · have h0 : speed J f y = 0 := by
      unfold speed metric
      rw [h]
      exact LinearMap.BilinForm.zero_left _
    exact h0.ge
  · exact (metric_pos J y _ h).le

theorem gradient_of_speed (y : X) (h : speed J f y = 0) : MC.gradient J f y = 0 := by
  by_contra h'
  exact absurd h (metric_pos J y _ h').ne'

theorem hasDerivAt_value (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (F : GradientFlow J f) (x : X)
    (s : ℝ) : HasDerivAt (fun t => f (F.act t x)) (speed J f (F.act s x)) s := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ fun t => F.act t x) s
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (F.act s x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (MC.gradient J f (F.act s x)))) :=
    HasMFDerivAt.comp s ((hf _).mdifferentiableAt (by exact_mod_cast le_top)).hasMFDerivAt
      (flow_hasMFDerivAt F x s)
  refine (hasMFDerivAt_iff_hasFDerivAt.mp h1).hasDerivAt.congr_deriv ?_
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (F.act s x)
    ((1 : ℝ) • (show E from MC.gradient J f (F.act s x))) = _
  rw [one_smul]
  exact (gradient_spec J f _ _).symm

theorem value_monotone (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (F : GradientFlow J f) (x : X) :
    Monotone fun t => f (F.act t x) := by
  refine monotone_of_deriv_nonneg (fun s => (hasDerivAt_value hf F x s).differentiableAt)
    fun s => ?_
  rw [(hasDerivAt_value hf F x s).deriv]
  exact speed_nonneg _

theorem value_lt (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (F : GradientFlow J f) (z : X)
    (hz : MC.gradient J f z ≠ 0) : f z < f (F.act 1 z) := by
  by_contra hle
  push_neg at hle
  have hm := value_monotone hf F z
  have h0 : f (F.act 0 z) = f z := by rw [F.initial]
  have hconst : ∀ t ∈ Ioo (0 : ℝ) 1, f (F.act t z) = f z := fun t ht => by
    have a : f (F.act 0 z) ≤ f (F.act t z) := hm ht.1.le
    have b : f (F.act t z) ≤ f (F.act 1 z) := hm ht.2.le
    rw [h0] at a
    linarith
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : HasDerivAt (fun t => f (F.act t z)) 0 (1 / 2) := by
    refine (hasDerivAt_const (1 / 2 : ℝ) (f z)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hhalf.1 hhalf.2] with t ht using hconst t ht
  have h2 := gradient_of_speed (J := J) (f := f) _
    ((hasDerivAt_value hf F z (1 / 2)).unique h1)
  rw [← flow_mfderiv_gradient F] at h2
  apply hz
  refine flow_mfderiv_injective F (1 / 2) z (h2.trans ?_)
  exact (map_zero _).symm

/-- Points of the stable set close to `p` stay in a given neighbourhood of `p`. -/
theorem isolating [T2Space X] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (F : GradientFlow J f)
    (p : X) (N : Set X) (hN : IsOpen N) (hpN : p ∈ N) (hcpt : IsCompact (closure N))
    (honly : ∀ y ∈ closure N, MC.gradient J f y = 0 → y = p) :
    ∃ N' : Set X, IsOpen N' ∧ p ∈ N' ∧
      ∀ y ∈ N', y ∈ stable F p → ∀ t : ℝ, 0 ≤ t → F.act t y ∈ N := by
  have hfc : Continuous f := hf.continuous
  have hK : IsCompact (closure N \ N) := hcpt.diff hN
  obtain ⟨U, hUdef⟩ : ∃ U : ℕ → Set X, U = fun n : ℕ =>
      {z | f z < f p - 1 / ((n : ℝ) + 1)} ∪ {z | f p < f (F.act 1 z)} := ⟨_, rfl⟩
  have hUo : ∀ n, IsOpen (U n) := fun n => by
    rw [hUdef]
    exact (isOpen_lt hfc continuous_const).union
      (isOpen_lt continuous_const (hfc.comp (flow_contMDiff F 1).continuous))
  have hUm : Monotone U := fun a b hab => by
    rw [hUdef]
    refine union_subset_union_left _ fun z hz => ?_
    refine lt_of_lt_of_le (α := ℝ) hz (sub_le_sub_left ?_ _)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
  have hcover : closure N \ N ⊆ ⋃ n, U n := by
    rintro z ⟨hzc, hzN⟩
    have hV : MC.gradient J f z ≠ 0 := fun h => hzN (honly z hzc h ▸ hpN)
    rw [mem_iUnion, hUdef]
    by_cases hz : f p ≤ f z
    · exact ⟨0, Or.inr (hz.trans_lt (value_lt hf F z hV))⟩
    · push_neg at hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      exact ⟨n, Or.inl (show f z < f p - 1 / ((n : ℝ) + 1) by linarith)⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover U hUo hcover hUm.directed_le
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine ⟨N ∩ {z | f p - 1 / ((n : ℝ) + 1) < f z},
    hN.inter (isOpen_lt continuous_const hfc), ⟨hpN, show _ < f p by linarith⟩, ?_⟩
  rintro y ⟨hyN, hyf⟩ hys t ht
  by_contra hout
  have hc := flow_continuous_time F y
  set S : Set ℝ := Icc 0 t ∩ (fun s => F.act s y) ⁻¹' Nᶜ with hS
  have hScl : IsClosed S := isClosed_Icc.inter (hN.isClosed_compl.preimage hc)
  have hSne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hout⟩
  have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  have hs := hScl.csInf_mem hSne hSbdd
  set s0 := sInf S with hs0
  have hs0pos : 0 < s0 := by
    refine lt_of_le_of_ne hs.1.1 fun h => hs.2 ?_
    show F.act s0 y ∈ N
    rw [← h, F.initial]
    exact hyN
  have hbefore : ∀ s ∈ Ioo 0 s0, F.act s y ∈ N := by
    intro s hs'
    by_contra h
    have : s0 ≤ s := csInf_le hSbdd ⟨⟨hs'.1.le, hs'.2.le.trans hs.1.2⟩, h⟩
    exact absurd hs'.2 (not_lt.mpr this)
  have hcl : F.act s0 y ∈ closure N := by
    refine mem_closure_of_tendsto (b := 𝓝[<] s0) (f := fun s => F.act s y)
      ((hc.tendsto s0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT_of_mem ⟨hs0pos, le_rfl⟩] with s hs' using hbefore s hs'
  have hmem := hn ⟨hcl, hs.2⟩
  rw [hUdef] at hmem
  have hlim : Tendsto (fun s => f (F.act s y)) atTop (𝓝 (f p)) := (hfc.tendsto p).comp hys
  have hmono := value_monotone hf F y
  rcases hmem with h | h
  · have h1 : f (F.act 0 y) ≤ f (F.act s0 y) := hmono hs0pos.le
    rw [F.initial] at h1
    have h2 : f (F.act s0 y) < f p - 1 / ((n : ℝ) + 1) := h
    have h3 : f p - 1 / ((n : ℝ) + 1) < f y := hyf
    linarith
  · have h1 : f (F.act 1 (F.act s0 y)) ≤ f p := by
      rw [← F.compose]
      exact hmono.ge_of_tendsto hlim _
    exact absurd (show f p < f (F.act 1 (F.act s0 y)) from h) (not_lt.mpr h1)

/-! ### Decay of the metric -/

theorem chart_metric_tendsto [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] (x0 : X)
    (y ℓ : ℝ → E) (hy : Tendsto y atTop (𝓝 (extChartAt 𝓘(ℝ, E) x0 x0)))
    (hℓ : Tendsto ℓ atTop (𝓝 0)) :
    Tendsto (fun t => gChart M J x0 (y t) (ℓ t) (ℓ t)) atTop (𝓝 0) := by
  have hGex : ∀ z : E, ∃ G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∀ v w, G v w = gChart M J x0 z v w := by
    intro z
    refine ⟨LinearMap.mk₂ ℝ (fun v w => gChart M J x0 z v w) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
    · intro a b c
      unfold gChart metric
      change M.symp.omega _ ((show E →L[ℝ] E from psi x0 z) (a + b)) _ = _
      rw [map_add]
      exact LinearMap.BilinForm.add_left _ _ _
    · intro r a b
      unfold gChart metric
      change M.symp.omega _ ((show E →L[ℝ] E from psi x0 z) (r • a)) _ = _
      rw [map_smul]
      exact LinearMap.BilinForm.smul_left _ _ _
    · intro a b c
      unfold gChart metric
      change M.symp.omega _ _ ((show E →L[ℝ] E from J.val.ac.endo _)
        ((show E →L[ℝ] E from psi x0 z) (b + c))) = _
      rw [map_add, map_add]
      exact LinearMap.BilinForm.add_right _ _ _
    · intro r a b
      unfold gChart metric
      change M.symp.omega _ _ ((show E →L[ℝ] E from J.val.ac.endo _)
        ((show E →L[ℝ] E from psi x0 z) (r • b))) = _
      rw [map_smul, map_smul]
      exact LinearMap.BilinForm.smul_right _ _ _
  choose G hG using hGex
  have hy0 := mem_extChartAt_target (I := 𝓘(ℝ, E)) x0
  have hcont : ∀ v w : E, ContinuousAt (fun z => G z v w) (extChartAt 𝓘(ℝ, E) x0 x0) := by
    intro v w
    have e : (fun z => G z v w) = fun z => gChart M J x0 z v w := funext fun z => hG z v w
    rw [e]
    exact gChart_continuousAt M J x0 _ _ _ hy0
  have hpos : ∀ v : E, v ≠ 0 → 0 < G (extChartAt 𝓘(ℝ, E) x0 x0) v v := by
    intro v hv
    rw [hG]
    refine metric_pos J _ _ fun h => hv ?_
    refine psi_injective x0 _ hy0 (h.trans ?_)
    exact (map_zero _).symm
  refine Tendsto.congr (fun t => ?_) ((tendsto_quadratic G _ hcont hpos y ℓ hy).mpr hℓ)
  exact hG _ _ _

theorem speed_tendsto [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [CompactSpace X]
    [T2Space X] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (p : X) (hp : p ∈ criticalLocus E f)
    (u : ℝ → X) (hu : Tendsto u atTop (𝓝 p)) :
    Tendsto (fun t => speed J f (u t)) atTop (𝓝 0) := by
  obtain ⟨V, hVdef⟩ : ∃ V : ∀ x : X, TangentSpace 𝓘(ℝ, E) x, V = MC.gradient J f := ⟨_, rfl⟩
  have hVs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
    rw [hVdef]
    exact contMDiff_gradient M J f hf
  obtain ⟨y0, hy0def⟩ : ∃ y0, y0 = extChartAt 𝓘(ℝ, E) p p := ⟨_, rfl⟩
  have hy0 : y0 ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    rw [hy0def]
    exact mem_extChartAt_target p
  have hq0 : (extChartAt 𝓘(ℝ, E) p).symm y0 = p := by
    rw [hy0def]
    exact (extChartAt 𝓘(ℝ, E) p).left_inv (mem_extChartAt_source p)
  have h0 : chartField V p y0 = 0 := by
    rw [chartField_eq]
    have h1 : V ((extChartAt 𝓘(ℝ, E) p).symm y0) = 0 := by
      rw [hq0, hVdef]
      exact (mem_criticalLocus_iff M J f hf p).mp hp
    rw [h1]
    exact map_zero _
  have hy : Tendsto (fun t => extChartAt 𝓘(ℝ, E) p (u t)) atTop (𝓝 y0) := by
    rw [hy0def]
    exact (continuousAt_extChartAt p).tendsto.comp hu
  have hℓ : Tendsto (fun t => chartField V p (extChartAt 𝓘(ℝ, E) p (u t))) atTop (𝓝 0) := by
    have hc : ContinuousAt (chartField V p) y0 :=
      (contDiffOn_chartField V hVs p).continuousOn.continuousAt
        ((isOpen_extChartAt_target p).mem_nhds hy0)
    rw [← h0]
    exact hc.tendsto.comp hy
  have hy' := hy
  rw [hy0def] at hy'
  refine Tendsto.congr' ?_ (chart_metric_tendsto (M := M) (J := J) p _ _ hy' hℓ)
  have hsrc : ∀ᶠ t in atTop, u t ∈ (extChartAt 𝓘(ℝ, E) p).source :=
    hu.eventually (extChartAt_source_mem_nhds p)
  filter_upwards [hsrc] with t ht
  have hl : (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p (u t)) = u t :=
    (extChartAt 𝓘(ℝ, E) p).left_inv ht
  have hv : psi p (extChartAt 𝓘(ℝ, E) p (u t))
      (chartField V p (extChartAt 𝓘(ℝ, E) p (u t))) =
      V ((extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p (u t))) := by
    rw [chartField_eq]
    exact psi_coord p _ ((extChartAt 𝓘(ℝ, E) p).map_source ht) _
  have key : ∀ (z z' : X) (v : TangentSpace 𝓘(ℝ, E) z), z = z' → v = V z →
      metric J z v v = speed J f z' := by
    rintro z _ v rfl rfl
    unfold speed
    rw [hVdef]
  exact key _ _ _ hl hv

/-! ### The local stable graph at a critical point -/

theorem local_graph [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [CompactSpace X]
    [T2Space X] (hM : IsMorse E f) (F : GradientFlow J f) (p : X) (hp : p ∈ criticalLocus E f) :
    ∃ n1 n2 : ℕ, morseIndex E f p = n1 ∧
      ∃ (N : Set X) (κ : X → Ph n1 n2) (h : (Fin n1 → ℝ) → (Fin n2 → ℝ)),
        IsOpen N ∧ p ∈ N ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Ph n1 n2) ∞ κ N ∧
        (∀ x ∈ N, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph n1 n2) κ x)) ∧
        InjOn κ N ∧ Differentiable ℝ h ∧
        ∀ y ∈ N, y ∈ stable F p → (κ y).2 = h (κ y).1 := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf := hM.1
  have hinj := hM.2 p hp
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨y0, hy0def⟩ : ∃ y0, y0 = extChartAt 𝓘(ℝ, E) p p := ⟨_, rfl⟩
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hy0 : y0 ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    rw [hy0def]
    exact mem_extChartAt_target p
  have hq0 : (extChartAt 𝓘(ℝ, E) p).symm y0 = p := by
    rw [hy0def]
    exact (extChartAt 𝓘(ℝ, E) p).left_inv (mem_extChartAt_source p)
  have hgp : MC.gradient J f p = 0 := (mem_criticalLocus_iff M J f hf p).mp hp
  obtain ⟨g, hg⟩ : ∃ g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∀ v w, g v w = metric J p v w := by
    refine ⟨LinearMap.mk₂ ℝ (fun v w => metric J p v w) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
    · intro a b c
      exact LinearMap.BilinForm.add_left _ _ _
    · intro r a b
      exact LinearMap.BilinForm.smul_left _ _ _
    · intro a b c
      change M.symp.omega p a ((show E →L[ℝ] E from J.val.ac.endo p) (b + c)) = _
      rw [map_add]
      exact LinearMap.BilinForm.add_right _ _ _
    · intro r a b
      change M.symp.omega p a ((show E →L[ℝ] E from J.val.ac.endo p) (r • b)) = _
      rw [map_smul]
      exact LinearMap.BilinForm.smul_right _ _ _
  obtain ⟨V, hVdef⟩ : ∃ V : ∀ x : X, TangentSpace 𝓘(ℝ, E) x, V = MC.gradient J f := ⟨_, rfl⟩
  have hVs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
    rw [hVdef]
    exact contMDiff_gradient M J f hf
  obtain ⟨A, hAdef⟩ : ∃ A : E →L[ℝ] E, A = fderiv ℝ (chartField V p) y0 := ⟨_, rfl⟩
  have hgA : ∀ v w, g (A v) w = hessian E f p v w := by
    intro v w
    rw [hg, hAdef, hVdef, hy0def]
    exact metric_fderiv_gradient M J f hf p hp v w
  have hHsym : ∀ v w, hessian E f p v w = hessian E f p w v := by
    intro v w
    have hgs : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        (extChartAt 𝓘(ℝ, E) p).target :=
      contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
    have hg2 : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) y0 :=
      ((hgs.contDiffAt (hopen.mem_nhds hy0)).fderiv_right (m := ∞)
        (by exact_mod_cast le_refl _)).differentiableAt hd1
    have h1 : ∀ᶠ y in 𝓝 y0, HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) y) y := by
      filter_upwards [hopen.mem_nhds hy0] with y hy
      exact ((hgs.contDiffAt (hopen.mem_nhds hy)).differentiableAt hd1).hasFDerivAt
    have h2 := second_derivative_symmetric_of_eventually h1 hg2.hasFDerivAt v w
    rw [hy0def] at h2
    exact h2
  have hgsym : ∀ v w, g v w = g w v := fun v w => by
    rw [hg, hg]
    exact metric_symm J p v w
  have hgpos : ∀ v, v ≠ 0 → 0 < g v v := fun v hv => by
    rw [hg]
    exact metric_pos J p v hv
  obtain ⟨k, m, a, b, L, ha, hb, hAL, hgL⟩ := exists_eigenframe g hgsym hgpos A.toLinearMap
    (fun v w => by
      change g (A v) w = g v (A w)
      rw [hgA, hgsym v, hgA, hHsym])
    (fun v v' h => by
      have h1 : hessian E f p v = hessian E f p v' := by
        refine ContinuousLinearMap.ext fun w => ?_
        rw [← hgA, ← hgA]
        exact congrArg (fun z => g z w) h
      exact hinj h1)
  have hH : ∀ z z' : Ph k m, hessian E f p (L z) (L z') =
      -(∑ i, a i * z.1 i * z'.1 i) + ∑ j, b j * z.2 j * z'.2 j := by
    intro z z'
    rw [← hgA]
    change g (A.toLinearMap (L z)) (L z') = _
    rw [hAL, hgL, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hHd : ∀ z : Ph k m, hessian E f p (L z) (L z) =
      -(∑ i, a i * z.1 i ^ 2) + ∑ j, b j * z.2 j ^ 2 := by
    intro z
    rw [hH]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hkg : IsGreatest (negativeDimensions E f p) k :=
    isGreatest_negative (fun v w => hessian E f p v w) k m a b ha hb L hHd
  obtain ⟨vc, rc, hvc, hrc, hball, hvcV⟩ := exists_cutoff V hVs p
  rw [← hy0def] at hball hvcV
  obtain ⟨Lc, hLc⟩ : ∃ Lc : Ph k m ≃L[ℝ] E, ∀ z, Lc z = L z :=
    ⟨L.toContinuousLinearEquiv, fun _ => rfl⟩
  have haff : ContDiff ℝ ∞ fun u : Ph k m => y0 + Lc u := contDiff_const.add Lc.contDiff
  obtain ⟨U, hUdef⟩ : ∃ U : Set (Ph k m), U = {u | y0 + Lc u ∈ Metric.ball y0 rc} := ⟨_, rfl⟩
  have hUopen : IsOpen U := by
    rw [hUdef]
    exact Metric.isOpen_ball.preimage haff.continuous
  have hU0 : (0 : Ph k m) ∈ U := by
    rw [hUdef]
    show y0 + Lc 0 ∈ Metric.ball y0 rc
    rw [map_zero, add_zero]
    exact Metric.mem_ball_self hrc
  have hUb : ∀ u ∈ U, y0 + Lc u ∈ Metric.ball y0 rc := fun u hu => by
    rw [hUdef] at hu
    exact hu
  obtain ⟨O, hOdef⟩ : ∃ O : Set X,
      O = (chartAt E p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹' Metric.ball y0 rc := ⟨_, rfl⟩
  have hOopen : IsOpen O := by
    rw [hOdef]
    have h1 : ContinuousOn (extChartAt 𝓘(ℝ, E) p) (chartAt E p).source := by
      rw [← extChartAt_source 𝓘(ℝ, E)]
      exact continuousOn_extChartAt p
    exact h1.isOpen_inter_preimage (chartAt E p).open_source Metric.isOpen_ball
  obtain ⟨φ, hφdef⟩ : ∃ φ : Ph k m → X,
      φ = fun u => (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u) := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : X → Ph k m,
      κ = fun x => Lc.symm (extChartAt 𝓘(ℝ, E) p x - y0) := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : Ph k m → Ph k m, W = fun u => Lc.symm (vc (y0 + Lc u)) := ⟨_, rfl⟩
  have hφv : ∀ u, φ u = (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u) := fun u => by rw [hφdef]
  have hφ0 : φ 0 = p := by rw [hφv, map_zero, add_zero, hq0]
  have hφ : ContMDiffOn 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) ∞ φ U := by
    rw [hφdef]
    exact (contMDiffOn_extChartAt_symm (n := ∞) p).comp haff.contMDiff.contMDiffOn
      fun u hu => hball (hUb u hu)
  have hκ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) ∞ κ O := by
    rw [hκdef, hOdef]
    have h1 : ContDiff ℝ ∞ fun y : E => Lc.symm (y - y0) :=
      Lc.symm.contDiff.comp (contDiff_id.sub contDiff_const)
    exact h1.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (n := ∞) (x := p)).mono inter_subset_left)
  have hback : ∀ x ∈ O, y0 + Lc (κ x) = extChartAt 𝓘(ℝ, E) p x := fun x _ => by
    rw [hκdef]
    simp
  have hφκ : ∀ x ∈ O, φ (κ x) = x := by
    intro x hx
    rw [hφv, hback x hx]
    refine (extChartAt 𝓘(ℝ, E) p).left_inv ?_
    rw [extChartAt_source]
    rw [hOdef] at hx
    exact hx.1
  have hκφ : ∀ u ∈ U, κ (φ u) = u := by
    intro u hu
    rw [hκdef, hφv]
    show Lc.symm (extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u)) - y0) = u
    rw [(extChartAt 𝓘(ℝ, E) p).right_inv (hball (hUb u hu)), add_sub_cancel_left,
      Lc.symm_apply_apply]
  have hφO : MapsTo φ U O := by
    intro u hu
    have ht := hball (hUb u hu)
    rw [hφv, hOdef]
    constructor
    · rw [← extChartAt_source 𝓘(ℝ, E)]
      exact (extChartAt 𝓘(ℝ, E) p).map_target ht
    · show extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u)) ∈ Metric.ball y0 rc
      rw [(extChartAt 𝓘(ℝ, E) p).right_inv ht]
      exact hUb u hu
  have hW : ContDiff ℝ ∞ W := by
    rw [hWdef]
    exact Lc.symm.contDiff.comp (hvc.comp haff)
  have hfield0 : chartField V p y0 = 0 := by
    rw [chartField_eq]
    have h1 : V ((extChartAt 𝓘(ℝ, E) p).symm y0) = 0 := by
      rw [hq0, hVdef]
      exact hgp
    rw [h1]
    exact map_zero _
  have hW0 : W 0 = 0 := by
    rw [hWdef]
    show Lc.symm (vc (y0 + Lc 0)) = 0
    rw [map_zero, add_zero, hvcV y0 (Metric.mem_ball_self hrc), hfield0, map_zero]
  have hDW : ∀ z : Ph k m, fderiv ℝ W 0 z = (fun i => -(a i) * z.1 i, fun j => b j * z.2 j) := by
    intro z
    have hvA : fderiv ℝ vc y0 = A := by
      rw [hAdef]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [Metric.ball_mem_nhds y0 hrc] with y hy using hvcV y hy
    have h1 : HasFDerivAt (fun u : Ph k m => y0 + Lc u) (Lc : Ph k m →L[ℝ] E) 0 :=
      (Lc : Ph k m →L[ℝ] E).hasFDerivAt.const_add y0
    have h2 : HasFDerivAt vc (fderiv ℝ vc y0) ((fun u : Ph k m => y0 + Lc u) 0) := by
      have e : (fun u : Ph k m => y0 + Lc u) 0 = y0 := by simp
      rw [e]
      exact ((hvc.differentiable hd1) y0).hasFDerivAt
    have h3 : HasFDerivAt W ((Lc.symm : E →L[ℝ] Ph k m).comp
        ((fderiv ℝ vc y0).comp (Lc : Ph k m →L[ℝ] E))) 0 := by
      rw [hWdef]
      exact (Lc.symm : E →L[ℝ] Ph k m).hasFDerivAt.comp 0 (h2.comp 0 h1)
    rw [h3.fderiv]
    change Lc.symm (fderiv ℝ vc y0 (Lc z)) = _
    have h4 : A (L z) = L (fun i => -(a i) * z.1 i, fun j => b j * z.2 j) := hAL z
    rw [hvA, hLc, h4, ← hLc, Lc.symm_apply_apply]
  have hκF : ∀ z s, F.act s z ∈ O →
      HasDerivAt (fun t => κ (F.act t z)) (W (κ (F.act s z))) s := by
    intro z s hs
    have hsO := hs
    rw [hOdef] at hsO
    have hq : F.act s z ∈ (chartAt E p).source := hsO.1
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p ∘ fun t => F.act t z) s
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (F.act s z)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (MC.gradient J f (F.act s z)))) :=
      HasMFDerivAt.comp s ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞)
        hq).mdifferentiableAt hd1).hasMFDerivAt (flow_hasMFDerivAt F z s)
    have h2 : HasDerivAt (fun t => extChartAt 𝓘(ℝ, E) p (F.act t z))
        (chartField V p (extChartAt 𝓘(ℝ, E) p (F.act s z))) s := by
      refine (hasMFDerivAt_iff_hasFDerivAt.mp h1).hasDerivAt.congr_deriv ?_
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (F.act s z)
        ((1 : ℝ) • (show E from MC.gradient J f (F.act s z))) = _
      rw [one_smul, mfderiv_chart p _ hq, chartField_eq]
      have hl : (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p (F.act s z)) = F.act s z := by
        refine (extChartAt 𝓘(ℝ, E) p).left_inv ?_
        rw [extChartAt_source]
        exact hq
      have key : ∀ w w' : X, w' = w → (show E from tangentCoordChange 𝓘(ℝ, E) w p w
          (MC.gradient J f w)) = tangentCoordChange 𝓘(ℝ, E) w' p w' (V w') := by
        rintro w _ rfl
        rw [hVdef]
      exact key _ _ hl
    have h3 := (Lc.symm : E →L[ℝ] Ph k m).hasFDerivAt.comp_hasDerivAt s (h2.sub_const y0)
    have e : (fun t => κ (F.act t z)) =
        (Lc.symm : E →L[ℝ] Ph k m) ∘ fun t => extChartAt 𝓘(ℝ, E) p (F.act t z) - y0 := by
      rw [hκdef]
      rfl
    rw [e]
    refine h3.congr_deriv ?_
    rw [hWdef]
    show Lc.symm (chartField V p (extChartAt 𝓘(ℝ, E) p (F.act s z))) =
      Lc.symm (vc (y0 + Lc (κ (F.act s z))))
    rw [hback _ hs, hvcV _ hsO.2]
  -- the local stable manifold
  obtain ⟨Dl, hDl⟩ : ∃ Dl : Ph k m →L[ℝ] Ph k m, Dl = fderiv ℝ W 0 := ⟨_, rfl⟩
  have hDlz : ∀ z : Ph k m, Dl z = (fun i => -(a i) * z.1 i, fun j => b j * z.2 j) := fun z => by
    rw [hDl]
    exact hDW z
  have hR : ContDiff ℝ ∞ fun z => W z - Dl z := hW.sub Dl.contDiff
  have hR0 : (fun z => W z - Dl z) 0 = 0 := by simp [hW0]
  have hDR : fderiv ℝ (fun z => W z - Dl z) 0 = 0 := by
    have : HasFDerivAt (fun z => W z - Dl z) (Dl - Dl) 0 := by
      have h1 : HasFDerivAt W Dl 0 := by
        rw [hDl]
        exact ((hW.differentiable hd1) 0).hasFDerivAt
      exact h1.sub Dl.hasFDerivAt
    rw [this.fderiv, sub_self]
  obtain ⟨r, -, h, hh, -, -, -, ε, hε, hchar⟩ :=
    StableLocal.proved k m a b ha hb (fun z => W z - Dl z) hR hR0 hDR W (fun z => by
      rw [← hDlz z]
      simp)
  -- an isolating ball
  have hfin := finite_criticalLocus M f hM
  have hother : IsClosed (criticalLocus E f \ {p}) := (hfin.subset diff_subset).isClosed
  have hgood : ∀ᶠ u in 𝓝 (0 : Ph k m), u ∈ U ∧ φ u ∉ criticalLocus E f \ {p} ∧ ‖u‖ < ε := by
    have h1 : ∀ᶠ u in 𝓝 (0 : Ph k m), u ∈ U := hUopen.mem_nhds hU0
    have h2 : ∀ᶠ u in 𝓝 (0 : Ph k m), φ u ∉ criticalLocus E f \ {p} := by
      have hc : ContinuousAt φ 0 := (hφ.continuousOn).continuousAt h1
      refine hc.eventually (p := fun x => x ∉ criticalLocus E f \ {p}) ?_
      rw [hφ0]
      exact hother.isOpen_compl.mem_nhds fun h => h.2 rfl
    have h3 : ∀ᶠ u in 𝓝 (0 : Ph k m), ‖u‖ < ε := by
      filter_upwards [Metric.ball_mem_nhds (0 : Ph k m) hε] with u hu
      simpa using hu
    filter_upwards [h1, h2, h3] with u a1 a2 a3 using ⟨a1, a2, a3⟩
  obtain ⟨ρ0, hρ0, hsub⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ρ0 / 2 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  have hcl : ∀ u ∈ Metric.closedBall (0 : Ph k m) ρ,
      u ∈ U ∧ φ u ∉ criticalLocus E f \ {p} ∧ ‖u‖ < ε := by
    intro u hu
    refine hsub ?_
    rw [Metric.mem_closedBall] at hu
    linarith
  obtain ⟨N, hNdef⟩ : ∃ N : Set X, N = O ∩ κ ⁻¹' Metric.ball 0 ρ := ⟨_, rfl⟩
  have hNopen : IsOpen N := by
    rw [hNdef]
    exact hκ.continuousOn.isOpen_inter_preimage hOopen Metric.isOpen_ball
  have hpO : p ∈ O := hφ0 ▸ hφO hU0
  have hpN : p ∈ N := by
    rw [hNdef]
    refine ⟨hpO, ?_⟩
    show κ p ∈ Metric.ball 0 ρ
    rw [← hφ0, hκφ 0 hU0]
    exact Metric.mem_ball_self hρpos
  have hcompact : IsCompact (φ '' Metric.closedBall 0 ρ) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hφ.continuousOn.mono fun u hu => (hcl u hu).1)
  have hNsub : closure N ⊆ φ '' Metric.closedBall 0 ρ := by
    refine closure_minimal (fun x hx => ?_) hcompact.isClosed
    rw [hNdef] at hx
    exact ⟨κ x, Metric.ball_subset_closedBall hx.2, hφκ x hx.1⟩
  have honly : ∀ y ∈ closure N, MC.gradient J f y = 0 → y = p := by
    intro y hy h0
    obtain ⟨u, hu, rfl⟩ := hNsub hy
    by_contra hne
    exact (hcl u hu).2.1 ⟨(mem_criticalLocus_iff M J f hf _).mpr h0, hne⟩
  obtain ⟨N', hN'o, hpN', hstay⟩ := isolating hf F p N hNopen hpN
    (hcompact.of_isClosed_subset isClosed_closure hNsub) honly
  have hNO : N ⊆ O := by
    rw [hNdef]
    exact inter_subset_left
  refine ⟨k, m, hkg.csSup_eq, N' ∩ N, κ, h, hN'o.inter hNopen, ⟨hpN', hpN⟩,
    hκ.mono (inter_subset_right.trans hNO), ?_, ?_, hh.differentiable hd1, ?_⟩
  · intro x hx
    have hxO : x ∈ O := hNO hx.2
    have e : φ ∘ κ =ᶠ[𝓝 x] id := by
      filter_upwards [hOopen.mem_nhds hxO] with y hy using hφκ y hy
    have hκx : κ x ∈ U := by
      have h2 := hx.2
      rw [hNdef] at h2
      exact (hcl _ (Metric.ball_subset_closedBall h2.2)).1
    have h1 := mfderiv_comp x ((hφ.contMDiffAt (hUopen.mem_nhds hκx)).mdifferentiableAt hd1)
      ((hκ.contMDiffAt (hOopen.mem_nhds hxO)).mdifferentiableAt hd1)
    rw [e.mfderiv_eq, mfderiv_id] at h1
    intro v w hvw
    have hv := DFunLike.congr_fun h1 v
    have hw := DFunLike.congr_fun h1 w
    refine hv.trans (Eq.trans ?_ hw.symm)
    exact congrArg (mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (κ x)) hvw
  · intro x hx y hy hxy
    rw [← hφκ x (hNO hx.2), ← hφκ y (hNO hy.2), hxy]
  · intro y hy hys
    have hin : ∀ t : ℝ, 0 ≤ t → F.act t y ∈ N := hstay y hy.1 hys
    have h1 := (hchar (fun t => κ (F.act t y))
      (fun t ht => (hκF y t (hNO (hin t ht))).hasDerivWithinAt)
      (fun t ht => by
        have h2 := hin t ht
        rw [hNdef] at h2
        exact (hcl _ (Metric.ball_subset_closedBall h2.2)).2.2)).2
    rwa [F.initial] at h1

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Cross
