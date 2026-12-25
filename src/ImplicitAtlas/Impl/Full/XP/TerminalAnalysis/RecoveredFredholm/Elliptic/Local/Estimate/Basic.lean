import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Defect.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.AE

/-!
# Interior estimate for a smooth elliptic first-order system in one chart

`V ⋐ W ⋐ U`.  The interior estimate follows from interior regularity by the closed
graph theorem.  The pairs `(u, η)` of `W^{0,2}(W)` and `W^{k-1,2}(W)` classes solving
`D u = η` form a closed subspace of a Banach space; restriction of `u` to `V` takes
values in `W^{k,2}(V)` by regularity, and this linear map has a closed graph, hence
is bounded.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open scoped ENNReal Topology

namespace Estimate

theorem expTwo : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩

theorem zero_index_mem (k : ℕ) : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by
  simp [chartMultiIndices]

/-! ## The Banach space of `W^{k,2}(U)` classes -/

/-- `W^{k,2}(U)` classes as a submodule of the a.e. classes. -/
def sobSub (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) :
    Submodule ℝ (PlaneCoord →ₘ[volume.restrict U] ℝ) where
  carrier := ChartSobolevClasses U k 2
  add_mem' hf hg := ((chartClassBanach U hU k 2 expTwo).2.1 _ hf _ hg).1
  zero_mem' := (chartClassBanach U hU k 2 expTwo).1
  smul_mem' c f hf := ((chartClassBanach U hU k 2 expTwo).2.2.1 c f hf).1

/-- Type synonym carrying the chart norm. -/
def Sob (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) : Type := ↥(sobSub U hU k)

variable {U : Set PlaneCoord} {hU : IsOpen U} {k : ℕ}

instance : AddCommGroup (Sob U hU k) := inferInstanceAs (AddCommGroup ↥(sobSub U hU k))

instance : Module ℝ (Sob U hU k) := inferInstanceAs (Module ℝ ↥(sobSub U hU k))

/-- The underlying a.e. class. -/
def Sob.cls (f : Sob U hU k) : PlaneCoord →ₘ[volume.restrict U] ℝ := Subtype.val f

/-- Build an element from a class with a jet. -/
def Sob.ofCls (F : PlaneCoord →ₘ[volume.restrict U] ℝ) (h : IsChartSobolev U k 2 F) :
    Sob U hU k := ⟨F, h⟩

theorem Sob.ext' {f g : Sob U hU k} (h : f.cls = g.cls) : f = g := Subtype.ext h

theorem Sob.isSobolev (f : Sob U hU k) : IsChartSobolev U k 2 f.cls := Subtype.property f

@[simp] theorem Sob.cls_add (f g : Sob U hU k) : (f + g).cls = f.cls + g.cls := rfl
@[simp] theorem Sob.cls_smul (c : ℝ) (f : Sob U hU k) : (c • f).cls = c • f.cls := rfl
@[simp] theorem Sob.cls_zero : (0 : Sob U hU k).cls = 0 := rfl
@[simp] theorem Sob.cls_sub (f g : Sob U hU k) : (f - g).cls = f.cls - g.cls := rfl
@[simp] theorem Sob.cls_neg (f : Sob U hU k) : (-f).cls = -f.cls := rfl

def sobNorm (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) : AddGroupNorm (Sob U hU k) where
  toFun f := chartSobolevClassNorm U k 2 f.cls
  map_zero' := ((chartClassBanach U hU k 2 expTwo).2.2.2.1 0
    (chartClassBanach U hU k 2 expTwo).1).2.2 rfl
  add_le' f g := ((chartClassBanach U hU k 2 expTwo).2.1 _ f.isSobolev _ g.isSobolev).2
  neg' f := by
    have h := ((chartClassBanach U hU k 2 expTwo).2.2.1 (-1) _ f.isSobolev).2
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul, Sob.cls_neg] using h
  eq_zero_of_map_eq_zero' f hf := Sob.ext' (((chartClassBanach U hU k 2 expTwo).2.2.2.1 _
    f.isSobolev).2.1 hf)

instance : NormedAddCommGroup (Sob U hU k) := (sobNorm U hU k).toNormedAddCommGroup

theorem Sob.norm_def (f : Sob U hU k) : ‖f‖ = chartSobolevClassNorm U k 2 f.cls := rfl

instance : NormedSpace ℝ (Sob U hU k) where
  norm_smul_le c f := by
    refine le_of_eq ?_
    rw [Sob.norm_def, Sob.norm_def, Sob.cls_smul, Real.norm_eq_abs]
    exact ((chartClassBanach U hU k 2 expTwo).2.2.1 c _ f.isSobolev).2

instance : CompleteSpace (Sob U hU k) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨v, hv, hlim⟩ := (chartClassBanach U hU k 2 expTwo).2.2.2.2
    (fun n => (u n).cls) (fun n => (u n).isSobolev) (fun ε hε => by
      obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨m, fun i j hi hj => ?_⟩
      have := hm i hi j hj
      rwa [dist_eq_norm, Sob.norm_def, Sob.cls_sub] at this)
  refine ⟨Sob.ofCls v hv, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := hlim ε hε
  refine ⟨m, fun n hn => ?_⟩
  rw [dist_eq_norm, Sob.norm_def, Sob.cls_sub]
  exact hm n hn

/-- The chart norm controls the `L²` norm of the class. -/
theorem Sob.l2_le (f : Sob U hU k) :
    (eLpNorm (f.cls : PlaneCoord → ℝ) 2 (volume.restrict U)).toReal ≤ ‖f‖ := by
  obtain ⟨G, hG⟩ := f.isSobolev
  have hb := (jetNormBounds U hU k 2 expTwo G (fun ab hab => (hG ab hab).2)).1 (0, 0)
    (zero_index_mem k)
  have h0 : (f.cls : PlaneCoord → ℝ) =ᵐ[volume.restrict U] G (0, 0) := (hG _ (zero_index_mem k)).1
  have hn : ‖f‖ = (chartJetNormPow U k 2 G ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
    rw [Sob.norm_def]
    unfold chartSobolevClassNorm chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU k 2 f.cls G hG]
  rw [eLpNorm_congr_ae h0, hn]
  exact hb

theorem Sob.memL2 (f : Sob U hU k) : Memℒp (f.cls : PlaneCoord → ℝ) 2 (volume.restrict U) := by
  obtain ⟨G, hG⟩ := f.isSobolev
  have h0 : (f.cls : PlaneCoord → ℝ) =ᵐ[volume.restrict U] G (0, 0) := (hG _ (zero_index_mem k)).1
  exact (hG _ (zero_index_mem k)).2.ae_eq h0.symm

/-- Pairs `(u, η)` of `W^{0,2}(W)` and `W^{k-1,2}(W)` classes. -/
abbrev Pairs (ι : Type*) (W : Set PlaneCoord) (hW : IsOpen W) (k : ℕ) : Type _ :=
  (ι → Sob W hW 0) × (ι → Sob W hW (k - 1))

/-! ## Square integrable pairings -/

theorem abs_integral_mul_le {μ : Measure PlaneCoord} {f g : PlaneCoord → ℝ}
    (hf : Memℒp f 2 μ) (hg : Memℒp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm g 2 μ).toReal * (eLpNorm f 2 μ).toReal := by
  have e : ∫ x, f x * g x ∂μ = inner (𝕜 := ℝ) (hg.toLp g) (hf.toLp f) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp [RCLike.inner_apply, mul_comm]
  rw [e, ← Lp.norm_toLp g hg, ← Lp.norm_toLp f hf]
  exact abs_real_inner_le_norm _ _

theorem integrable_mul_of_memL2 {μ : Measure PlaneCoord} {f g : PlaneCoord → ℝ}
    (hf : Memℒp f 2 μ) (hg : Memℒp g 2 μ) : Integrable (fun x => f x * g x) μ := by
  have h := L2.integrable_inner (𝕜 := ℝ) (hg.toLp g) (hf.toLp f)
  refine h.congr ?_
  filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [RCLike.inner_apply, mul_comm]

end Estimate

open Estimate

set_option maxHeartbeats 2000000 in
theorem chartInteriorEstimate : ImplicitAtlas.Full.EL.ChartInteriorEstimate := by
  intro ι _ D U hUo hD k hk V W hVo hWo hVW hWU
  classical
  have hVsubW : V ⊆ W := subset_closure.trans hVW.2
  have hWsubU : W ⊆ U := subset_closure.trans hWU.2
  have hfinW : IsFiniteMeasure (volume.restrict W) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hWU.1.measure_lt_top
  have hDW : D.SmoothEllipticOn W :=
    ⟨fun d i j m => (hD.1 d i j m).mono hWsubU, fun i j m => (hD.2.1 i j m).mono hWsubU,
      fun x hx ξ hξ => hD.2.2 x (hWsubU hx) ξ hξ⟩
  -- the adjoint test functions are bounded and square integrable on `W`
  have hadv : ∀ (b : ι) (φ : PlaneCoord → ℝ), IsChartTestFunction W φ → ∀ a,
      Memℒp (fun x => D.adjointTest b φ x a) 2 (volume.restrict W) := by
    intro b φ hφ a
    have heq : ∀ x ∈ W, D.adjointTest b φ x a = D.B x b a * φ x -
        ∑ d : Fin 2, (D.A x d b a * dd φ d x + φ x * dd (fun y => D.A y d b a) d x) :=
      fun x hx => adjointTest_apply b hWo hDW hφ.1 hx a
    have hcont : ContinuousOn (fun x => D.adjointTest b φ x a) W := by
      refine ContinuousOn.congr ?_ heq
      refine ContinuousOn.sub ?_ (continuousOn_finset_sum _ fun d _ => ?_)
      · exact ((hDW.2.1 b a 0).continuousOn).mul (hφ.1 0).continuous.continuousOn
      · refine ContinuousOn.add ?_ ?_
        · exact ((hDW.1 d b a 0).continuousOn).mul ((isTest_dd hφ d).1 0).continuous.continuousOn
        · exact (hφ.1 0).continuous.continuousOn.mul
            (((hDW.1 d b a 2).continuousOn_fderiv_of_isOpen hWo (by norm_num)).clm_apply
              continuousOn_const)
    have hzero : ∀ x ∈ W, x ∉ tsupport φ → D.adjointTest b φ x a = 0 := by
      intro x hx hxs
      rw [heq x hx]
      have h1 : φ x = 0 := image_eq_zero_of_nmem_tsupport hxs
      simp [h1, dd_eq_zero hxs]
    obtain ⟨M, hM⟩ := (show IsCompact (tsupport φ) from hφ.2.1).exists_bound_of_continuousOn
      (hcont.mono hφ.2.2)
    refine Memℒp.of_bound (hcont.aestronglyMeasurable hWo.measurableSet) (max M 0)
      ((ae_restrict_iff' hWo.measurableSet).2 (Eventually.of_forall fun x hx => ?_))
    by_cases hxs : x ∈ tsupport φ
    · exact (hM x hxs).trans (le_max_left _ _)
    · rw [hzero x hx hxs, norm_zero]
      exact le_max_right _ _
  have htest2 : ∀ φ : PlaneCoord → ℝ, IsChartTestFunction W φ →
      Memℒp φ 2 (volume.restrict W) := fun φ hφ =>
    ((hφ.1 0).continuous.memℒp_of_hasCompactSupport hφ.2.1).restrict W
  -- the space of pairs and the defect functionals
  let fn : Pairs ι W hWo k → PlaneCoord → ι → ℝ := fun z x i => (z.1 i).cls x
  let gn : Pairs ι W hWo k → PlaneCoord → ι → ℝ := fun z x i => (z.2 i).cls x
  have hfn_add : ∀ (z z' : Pairs ι W hWo k) (i : ι), (fun x => fn (z + z') x i) =ᵐ[volume.restrict W]
      fun x => fn z x i + fn z' x i := fun z z' i =>
    AEEqFun.coeFn_add (z.1 i).cls (z'.1 i).cls
  have hgn_add : ∀ (z z' : Pairs ι W hWo k) (i : ι), (fun x => gn (z + z') x i) =ᵐ[volume.restrict W]
      fun x => gn z x i + gn z' x i := fun z z' i =>
    AEEqFun.coeFn_add (z.2 i).cls (z'.2 i).cls
  have hfn_smul : ∀ (c : ℝ) (z : Pairs ι W hWo k) (i : ι), (fun x => fn (c • z) x i) =ᵐ[volume.restrict W]
      fun x => c * fn z x i := fun c z i => AEEqFun.coeFn_smul c (z.1 i).cls
  have hgn_smul : ∀ (c : ℝ) (z : Pairs ι W hWo k) (i : ι), (fun x => gn (c • z) x i) =ᵐ[volume.restrict W]
      fun x => c * gn z x i := fun c z i => AEEqFun.coeFn_smul c (z.2 i).cls
  have hfn2 : ∀ (z : Pairs ι W hWo k) i, Memℒp (fun x => fn z x i) 2 (volume.restrict W) :=
    fun z i => (z.1 i).memL2
  have hgn2 : ∀ (z : Pairs ι W hWo k) i, Memℒp (fun x => gn z x i) 2 (volume.restrict W) :=
    fun z i => (z.2 i).memL2
  -- the defect as a sum of pairings
  have hdef : ∀ (z : Pairs ι W hWo k) (b : ι) (φ : PlaneCoord → ℝ), IsChartTestFunction W φ →
      D.defect W (fn z) (gn z) b φ =
        (∑ a, ∫ x in W, fn z x a * D.adjointTest b φ x a) - ∫ x in W, gn z x b * φ x := by
    intro z b φ hφ
    unfold ChartFirstOrder.defect nodeDefectPairing
    rw [integral_finset_sum _ fun a _ => integrable_mul_of_memL2 (hfn2 z a) (hadv b φ hφ a)]
  let T0 := {p : ι × (PlaneCoord → ℝ) // IsChartTestFunction W p.2}
  let ℓ : T0 → (Pairs ι W hWo k →ₗ[ℝ] ℝ) := fun p =>
    { toFun := fun z => D.defect W (fn z) (gn z) p.1.1 p.1.2
      map_add' := fun z z' => by
        show D.defect W (fn (z + z')) (gn (z + z')) p.1.1 p.1.2 =
          D.defect W (fn z) (gn z) p.1.1 p.1.2 + D.defect W (fn z') (gn z') p.1.1 p.1.2
        rw [hdef _ _ _ p.2, hdef _ _ _ p.2, hdef _ _ _ p.2]
        have h1 : ∀ a, ∫ x in W, fn (z + z') x a * D.adjointTest p.1.1 p.1.2 x a =
            (∫ x in W, fn z x a * D.adjointTest p.1.1 p.1.2 x a) +
              ∫ x in W, fn z' x a * D.adjointTest p.1.1 p.1.2 x a := by
          intro a
          rw [← integral_add (integrable_mul_of_memL2 (hfn2 z a) (hadv _ _ p.2 a))
            (integrable_mul_of_memL2 (hfn2 z' a) (hadv _ _ p.2 a))]
          refine integral_congr_ae ?_
          filter_upwards [hfn_add z z' a] with x hx
          rw [hx, add_mul]
        have h2 : ∫ x in W, gn (z + z') x p.1.1 * p.1.2 x =
            (∫ x in W, gn z x p.1.1 * p.1.2 x) + ∫ x in W, gn z' x p.1.1 * p.1.2 x := by
          rw [← integral_add (integrable_mul_of_memL2 (hgn2 z _) (htest2 _ p.2))
            (integrable_mul_of_memL2 (hgn2 z' _) (htest2 _ p.2))]
          refine integral_congr_ae ?_
          filter_upwards [hgn_add z z' p.1.1] with x hx
          rw [hx, add_mul]
        rw [h2, Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib]
        ring
      map_smul' := fun c z => by
        show D.defect W (fn (c • z)) (gn (c • z)) p.1.1 p.1.2 =
          c * D.defect W (fn z) (gn z) p.1.1 p.1.2
        rw [hdef _ _ _ p.2, hdef _ _ _ p.2]
        have h1 : ∀ a, ∫ x in W, fn (c • z) x a * D.adjointTest p.1.1 p.1.2 x a =
            c * ∫ x in W, fn z x a * D.adjointTest p.1.1 p.1.2 x a := by
          intro a
          rw [← integral_mul_left]
          refine integral_congr_ae ?_
          filter_upwards [hfn_smul c z a] with x hx
          rw [hx, mul_assoc]
        have h2 : ∫ x in W, gn (c • z) x p.1.1 * p.1.2 x =
            c * ∫ x in W, gn z x p.1.1 * p.1.2 x := by
          rw [← integral_mul_left]
          refine integral_congr_ae ?_
          filter_upwards [hgn_smul c z p.1.1] with x hx
          rw [hx, mul_assoc]
        rw [h2, Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum]
        ring }
  have hℓ : ∀ p : T0, ∀ z : Pairs ι W hWo k, ‖ℓ p z‖ ≤
      ((∑ a, (eLpNorm (fun x => D.adjointTest p.1.1 p.1.2 x a) 2 (volume.restrict W)).toReal) +
        (eLpNorm p.1.2 2 (volume.restrict W)).toReal) * ‖z‖ := by
    intro p z
    change ‖D.defect W (fn z) (gn z) p.1.1 p.1.2‖ ≤ _
    rw [hdef _ _ _ p.2, Real.norm_eq_abs, add_mul, Finset.sum_mul]
    refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => ?_)) ?_)
    · refine (abs_integral_mul_le (hfn2 z a) (hadv _ _ p.2 a)).trans
        (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
      exact ((z.1 a).l2_le).trans ((norm_le_pi_norm z.1 a).trans (norm_fst_le z))
    · refine (abs_integral_mul_le (hgn2 z p.1.1) (htest2 _ p.2)).trans
        (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
      exact ((z.2 p.1.1).l2_le).trans ((norm_le_pi_norm z.2 p.1.1).trans (norm_snd_le z))
  let ℓc : T0 → (Pairs ι W hWo k →L[ℝ] ℝ) := fun p => (ℓ p).mkContinuous _ (hℓ p)
  let E : Submodule ℝ (Pairs ι W hWo k) := ⨅ p : T0, LinearMap.ker (ℓc p)
  have hEclosed : IsClosed (E : Set (Pairs ι W hWo k)) := by
    have : (E : Set (Pairs ι W hWo k)) = ⋂ p : T0, {z | ℓc p z = 0} := by
      ext z
      simp [E, Submodule.mem_iInf]
    rw [this]
    exact isClosed_iInter fun p => isClosed_eq (ℓc p).continuous continuous_const
  haveI : CompleteSpace E := hEclosed.completeSpace_coe
  -- every element of `E` is a weak solution
  have hweak : ∀ z : E, D.WeakEquation W (fn z) (gn z) := by
    intro z
    have hint : ∀ g : PlaneCoord → ι → ℝ, (∀ i, Memℒp (fun x => g x i) 2 (volume.restrict W)) →
        LocallyIntegrableOn g W volume := by
      intro g hg
      have h : Integrable g (volume.restrict W) := by
        have e : g = fun x => ∑ i,
            LinearMap.toContinuousLinearMap (LinearMap.single ℝ (fun _ : ι => ℝ) i) (g x i) := by
          funext x
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_single]
          exact (Finset.univ_sum_single (g x)).symm
        rw [e]
        exact integrable_finset_sum _ fun i _ =>
          (LinearMap.toContinuousLinearMap
            (LinearMap.single ℝ (fun _ : ι => ℝ) i)).integrable_comp
            ((hg i).integrable one_le_two)
      exact IntegrableOn.locallyIntegrableOn h
    refine ⟨hint _ (hfn2 z.1), hint _ (hgn2 z.1), fun b φ hφ => ?_⟩
    have hz := z.2
    simp only [E, Submodule.mem_iInf, LinearMap.mem_ker] at hz
    exact hz ⟨(b, φ), hφ⟩
  have hreg : ∀ z : E, ∀ i, IsChartSobolev V k 2 (fun x => fn z.1 x i) := by
    intro z i
    have hloc0 : IsChartSobolevLocVec W 0 2 (fn z.1) := fun j V' _ hV' =>
      Regularity.Base.sobolev_mono (subset_closure.trans hV'.2) (z.1.1 j).isSobolev
    have hlocg : IsChartSobolevLocVec W (k - 1) 2 (gn z.1) := fun j V' _ hV' =>
      Regularity.Base.sobolev_mono (subset_closure.trans hV'.2) (z.1.2 j).isSobolev
    exact chartInteriorRegularity D W hWo hDW k hk (fn z.1) (gn z.1) (hweak z) (Or.inl hloc0)
      hlocg i V hVo hVW
  -- restriction to `V`
  have hrestr : ∀ f : PlaneCoord →ₘ[volume.restrict W] ℝ,
      AEStronglyMeasurable (f : PlaneCoord → ℝ) (volume.restrict V) := fun f =>
    f.aestronglyMeasurable.mono_measure (Measure.restrict_mono hVsubW le_rfl)
  let res : (PlaneCoord →ₘ[volume.restrict W] ℝ) → (PlaneCoord →ₘ[volume.restrict V] ℝ) :=
    fun f => AEEqFun.mk f (hrestr f)
  have hres : ∀ f, (res f : PlaneCoord → ℝ) =ᵐ[volume.restrict V] f := fun f =>
    AEEqFun.coeFn_mk _ _
  have hVae : ∀ {f g : PlaneCoord → ℝ}, f =ᵐ[volume.restrict W] g → f =ᵐ[volume.restrict V] g :=
    fun h => ae_restrict_of_ae_restrict_of_subset hVsubW h
  have hresmem : ∀ (z : E) (i : ι), IsChartSobolev V k 2 (res (z.1.1 i).cls) := fun z i =>
    (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant V hVo k 2 expTwo _ _
      (hres _).symm (hreg z i)).1
  let T : E →ₗ[ℝ] (ι → Sob V hVo k) :=
    { toFun := fun z i => Sob.ofCls (res (z.1.1 i).cls) (hresmem z i)
      map_add' := fun z z' => by
        funext i
        refine Sob.ext' (AEEqFun.ext ?_)
        have h1 := hres (((z + z' : E).1.1 i).cls)
        have h2 : ((((z + z' : E).1.1 i).cls) : PlaneCoord → ℝ) =ᵐ[volume.restrict V]
            fun x => (z.1.1 i).cls x + (z'.1.1 i).cls x :=
          hVae (AEEqFun.coeFn_add (z.1.1 i).cls (z'.1.1 i).cls)
        have h3 := AEEqFun.coeFn_add (res (z.1.1 i).cls) (res (z'.1.1 i).cls)
        change (res (((z + z' : E).1.1 i).cls) : PlaneCoord → ℝ) =ᵐ[volume.restrict V]
          (res (z.1.1 i).cls + res (z'.1.1 i).cls : PlaneCoord →ₘ[volume.restrict V] ℝ)
        filter_upwards [h1, h2, h3, hres (z.1.1 i).cls, hres (z'.1.1 i).cls] with x e1 e2 e3 e4 e5
        rw [e1, e2, e3, Pi.add_apply, e4, e5]
      map_smul' := fun c z => by
        funext i
        refine Sob.ext' (AEEqFun.ext ?_)
        have h1 := hres (((c • z : E).1.1 i).cls)
        have h2 : ((((c • z : E).1.1 i).cls) : PlaneCoord → ℝ) =ᵐ[volume.restrict V]
            fun x => c * (z.1.1 i).cls x :=
          hVae (AEEqFun.coeFn_smul c (z.1.1 i).cls)
        have h3 := AEEqFun.coeFn_smul c (res (z.1.1 i).cls)
        change (res (((c • z : E).1.1 i).cls) : PlaneCoord → ℝ) =ᵐ[volume.restrict V]
          (c • res (z.1.1 i).cls : PlaneCoord →ₘ[volume.restrict V] ℝ)
        filter_upwards [h1, h2, h3, hres (z.1.1 i).cls] with x e1 e2 e3 e4
        rw [e1, e2, e3, Pi.smul_apply, e4, smul_eq_mul] }
  have hTapp : ∀ (z : E) (i : ι), (T z i).cls = res (z.1.1 i).cls := fun z i => rfl
  have hTcont : Continuous T := by
    refine T.continuous_of_seq_closed_graph fun zs z y hz hy => ?_
    funext i
    refine Sob.ext' (AEEqFun.ext ?_)
    rw [hTapp]
    refine Filter.EventuallyEq.trans ?_ (hres _).symm
    have hzi : Tendsto (fun n => ‖(zs n).1.1 i - z.1.1 i‖) atTop (𝓝 0) := by
      have h : Tendsto (fun n => (zs n).1.1 i) atTop (𝓝 (z.1.1 i)) :=
        (((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)).tendsto
          z).comp hz
      exact tendsto_iff_norm_sub_tendsto_zero.1 h
    have hyi : Tendsto (fun n => ‖T (zs n) i - y i‖) atTop (𝓝 0) := by
      have h : Tendsto (fun n => T (zs n) i) atTop (𝓝 (y i)) :=
        ((continuous_apply i).tendsto y).comp hy
      exact tendsto_iff_norm_sub_tendsto_zero.1 h
    have hym : Memℒp ((y i).cls : PlaneCoord → ℝ) 2 (volume.restrict V) := (y i).memL2
    have hzm : Memℒp ((z.1.1 i).cls : PlaneCoord → ℝ) 2 (volume.restrict V) :=
      (z.1.1 i).memL2.mono_measure (Measure.restrict_mono hVsubW le_rfl)
    have hbound : ∀ n, (eLpNorm (((y i).cls : PlaneCoord → ℝ) - ((z.1.1 i).cls :
        PlaneCoord → ℝ)) 2 (volume.restrict V)).toReal ≤
        ‖T (zs n) i - y i‖ + ‖(zs n).1.1 i - z.1.1 i‖ := by
      intro n
      obtain ⟨a, ha⟩ : ∃ a : PlaneCoord → ℝ, a = ⇑((zs n).1.1 i).cls := ⟨_, rfl⟩
      have ham : Memℒp a 2 (volume.restrict V) :=
        ha ▸ ((zs n).1.1 i).memL2.mono_measure (Measure.restrict_mono hVsubW le_rfl)
      have e1 : (eLpNorm (((y i).cls : PlaneCoord → ℝ) - a) 2 (volume.restrict V)).toReal ≤
          ‖T (zs n) i - y i‖ := by
        rw [norm_sub_rev]
        refine le_trans (le_of_eq ?_) (y i - T (zs n) i).l2_le
        congr 1
        refine eLpNorm_congr_ae ?_
        have h1 := AEEqFun.coeFn_sub (y i).cls (T (zs n) i).cls
        have h2 := hres ((zs n).1.1 i).cls
        rw [Sob.cls_sub, ha]
        filter_upwards [h1, h2] with x e1 e2
        rw [e1, Pi.sub_apply, Pi.sub_apply, hTapp, e2]
      have e2 : (eLpNorm (a - ((z.1.1 i).cls : PlaneCoord → ℝ)) 2 (volume.restrict V)).toReal ≤
          ‖(zs n).1.1 i - z.1.1 i‖ := by
        refine le_trans ?_ ((zs n).1.1 i - z.1.1 i).l2_le
        have h1 := AEEqFun.coeFn_sub ((zs n).1.1 i).cls (z.1.1 i).cls
        rw [Sob.cls_sub, ha]
        refine ENNReal.toReal_mono ((zs n).1.1 i - z.1.1 i).memL2.eLpNorm_ne_top ?_ |>.trans
          (le_of_eq ?_)
        · refine (eLpNorm_mono_measure _ (Measure.restrict_mono hVsubW le_rfl)).trans' ?_
          exact le_of_eq (eLpNorm_congr_ae (hVae h1)).symm
        · rfl
      have htri : eLpNorm (((y i).cls : PlaneCoord → ℝ) - ((z.1.1 i).cls : PlaneCoord → ℝ)) 2
          (volume.restrict V) ≤ eLpNorm (((y i).cls : PlaneCoord → ℝ) - a) 2 (volume.restrict V) +
          eLpNorm (a - ((z.1.1 i).cls : PlaneCoord → ℝ)) 2 (volume.restrict V) := by
        have := eLpNorm_add_le (hym.sub ham).aestronglyMeasurable
          (ham.sub hzm).aestronglyMeasurable (p := 2) one_le_two
        simpa only [sub_add_sub_cancel] using this
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
        ⟨(hym.sub ham).eLpNorm_ne_top, (ham.sub hzm).eLpNorm_ne_top⟩) htri
      rw [ENNReal.toReal_add (hym.sub ham).eLpNorm_ne_top (ham.sub hzm).eLpNorm_ne_top] at h3
      exact h3.trans (add_le_add e1 e2)
    have hzero : (eLpNorm (((y i).cls : PlaneCoord → ℝ) - ((z.1.1 i).cls : PlaneCoord → ℝ)) 2
        (volume.restrict V)).toReal = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      have h := hyi.add hzi
      rw [add_zero] at h
      exact ge_of_tendsto' h hbound
    have hne : eLpNorm (((y i).cls : PlaneCoord → ℝ) - ((z.1.1 i).cls : PlaneCoord → ℝ)) 2
        (volume.restrict V) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 hzero with h | h
      · exact h
      · exact absurd h (hym.sub hzm).eLpNorm_ne_top
    have hae := (eLpNorm_eq_zero_iff (hym.sub hzm).aestronglyMeasurable two_ne_zero).1 hne
    filter_upwards [hae] with x hx
    exact sub_eq_zero.1 hx
  let Tc : E →L[ℝ] (ι → Sob V hVo k) := ⟨T, hTcont⟩
  refine ⟨(Fintype.card ι : ℝ) * ‖Tc‖ + 1, by positivity, fun u η heq hu hη => ?_⟩
  -- the classes of the given data
  have hasm : ∀ {m : ℕ} {g : PlaneCoord → ℝ}, IsChartSobolev W m 2 g →
      AEStronglyMeasurable g (volume.restrict W) := by
    intro m g ⟨G, hG⟩
    have h0 : g =ᵐ[volume.restrict W] G (0, 0) := (hG _ (zero_index_mem m)).1
    exact (hG _ (zero_index_mem m)).2.aestronglyMeasurable.congr h0.symm
  have hcl : ∀ {m : ℕ} {g : PlaneCoord → ℝ} (h : IsChartSobolev W m 2 g),
      ∃ f : Sob W hWo m, (f.cls : PlaneCoord → ℝ) =ᵐ[volume.restrict W] g ∧
        ‖f‖ = chartSobolevNorm W m 2 g := by
    intro m g h
    have hc := AEEqFun.coeFn_mk g (hasm h)
    have hi := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant W hWo m 2 expTwo g
      (AEEqFun.mk g (hasm h)) hc.symm h
    exact ⟨Sob.ofCls _ hi.1, hc, hi.2.2.symm⟩
  choose a ha han using fun i => hcl (hu i)
  choose b hb hbn using fun i => hcl (hη i)
  let z : Pairs ι W hWo k := (a, b)
  have hzE : z ∈ E := by
    simp only [E, Submodule.mem_iInf, LinearMap.mem_ker]
    intro p
    change D.defect W (fn z) (gn z) p.1.1 p.1.2 = 0
    rw [hdef _ _ _ p.2]
    have h0 := heq.2.2 p.1.1 p.1.2 p.2
    unfold ChartFirstOrder.defect nodeDefectPairing at h0
    have hui : ∀ a', Memℒp (fun x => u x a') 2 (volume.restrict W) := fun a' => by
      obtain ⟨G, hG⟩ := hu a'
      have h00 : (fun x => u x a') =ᵐ[volume.restrict W] G (0, 0) := (hG _ (zero_index_mem 0)).1
      exact (hG _ (zero_index_mem 0)).2.ae_eq h00.symm
    rw [integral_finset_sum _ fun a' _ => integrable_mul_of_memL2 (hui a') (hadv _ _ p.2 a')]
      at h0
    have e1 : ∀ a', ∫ x in W, fn z x a' * D.adjointTest p.1.1 p.1.2 x a' =
        ∫ x in W, u x a' * D.adjointTest p.1.1 p.1.2 x a' := fun a' => by
      refine integral_congr_ae ?_
      filter_upwards [ha a'] with x hx
      change (a a').cls x * _ = _
      rw [hx]
    have e2 : ∫ x in W, gn z x p.1.1 * p.1.2 x = ∫ x in W, η x p.1.1 * p.1.2 x := by
      refine integral_congr_ae ?_
      filter_upwards [hb p.1.1] with x hx
      change (b p.1.1).cls x * _ = _
      rw [hx]
    rw [e2, Finset.sum_congr rfl fun a' _ => e1 a']
    exact h0
  let zE : E := ⟨z, hzE⟩
  have hcalc : ∀ i, IsChartSobolev V k 2 (fun x => u x i) ∧
      chartSobolevNorm V k 2 (fun x => u x i) = ‖T zE i‖ := by
    intro i
    have h1 : (fun x => fn zE.1 x i) =ᵐ[volume.restrict V] fun x => u x i := hVae (ha i)
    have h2 := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant V hVo k 2 expTwo _ _
      h1 (hreg zE i)
    refine ⟨h2.1, ?_⟩
    rw [← h2.2.2]
    have h3 := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant V hVo k 2 expTwo _ _
      (hres (zE.1.1 i).cls).symm (hreg zE i)
    exact h3.2.2
  refine ⟨fun i => (hcalc i).1, ?_⟩
  have hsum : chartSobolevNormVec V k 2 u ≤ (Fintype.card ι : ℝ) * ‖T zE‖ := by
    unfold chartSobolevNormVec
    rw [Finset.sum_congr rfl fun i _ => (hcalc i).2]
    refine (Finset.sum_le_sum fun i _ => norm_le_pi_norm (T zE) i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hzn : ‖zE‖ ≤ chartSobolevNormVec W 0 2 u + chartSobolevNormVec W (k - 1) 2 η := by
    have hA : ‖a‖ ≤ chartSobolevNormVec W 0 2 u := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)).2
        fun i => ?_
      rw [han i]
      exact Finset.single_le_sum (f := fun i => chartSobolevNorm W 0 2 fun x => u x i)
        (fun j _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    have hB : ‖b‖ ≤ chartSobolevNormVec W (k - 1) 2 η := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)).2
        fun i => ?_
      rw [hbn i]
      exact Finset.single_le_sum (f := fun i => chartSobolevNorm W (k - 1) 2 fun x => η x i)
        (fun j _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    change max ‖a‖ ‖b‖ ≤ _
    refine max_le (hA.trans (le_add_of_nonneg_right ?_)) (hB.trans (le_add_of_nonneg_left ?_)) <;>
      exact Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  have hR : 0 ≤ chartSobolevNormVec W 0 2 u + chartSobolevNormVec W (k - 1) 2 η :=
    add_nonneg (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)
  calc chartSobolevNormVec V k 2 u ≤ (Fintype.card ι : ℝ) * ‖T zE‖ := hsum
    _ ≤ (Fintype.card ι : ℝ) * (‖Tc‖ * ‖zE‖) :=
        mul_le_mul_of_nonneg_left (Tc.le_opNorm zE) (Nat.cast_nonneg _)
    _ ≤ (Fintype.card ι : ℝ) * (‖Tc‖ *
        (chartSobolevNormVec W 0 2 u + chartSobolevNormVec W (k - 1) 2 η)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzn (norm_nonneg Tc))
          (Nat.cast_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖Tc‖ *
        (chartSobolevNormVec W 0 2 u + chartSobolevNormVec W (k - 1) 2 η) := by ring
    _ ≤ ((Fintype.card ι : ℝ) * ‖Tc‖ + 1) *
        (chartSobolevNormVec W 0 2 u + chartSobolevNormVec W (k - 1) 2 η) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hR

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local
