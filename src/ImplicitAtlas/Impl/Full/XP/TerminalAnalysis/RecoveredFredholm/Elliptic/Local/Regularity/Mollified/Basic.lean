import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Coefficient.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Commutator.Basic

/-!
# Uniform gradient bound for the mollified cut-off of a weak solution

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*, (B.5.8): the step "weak solution implies first weak derivatives" of
interior elliptic regularity, by Friedrichs mollification of the cut-off solution, the frozen
coefficient estimate and the commutator estimate (Evans, *PDE*, §5.3 and Appendix C; Folland,
*Introduction to PDE*, §6.3).

With `g = χ u` and `w = ρ_ε * g` one has, near the support of `g`,
`D w = ρ_ε * G + Σ_d [A_d, ρ_ε ∂_d] g + [B, ρ_ε] g`, where
`G = χ η + Σ_d ∂_d (χ A_d) u`; all terms are bounded in `L²` uniformly in `ε`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Mollified

open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Coefficient
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Commutator
open scoped Topology ContDiff ENNReal Convolution

variable {ι : Type} [Fintype ι]

/-! ## Convolution with a kernel -/

/-- The convolution of a function with a kernel on the plane. -/
def cv (h κ : PlaneCoord → ℝ) (x : PlaneCoord) : ℝ := ∫ y, h y * κ (x - y)

theorem cv_eq (h κ : PlaneCoord → ℝ) :
    cv h κ = h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] κ := by
  funext x
  rw [convolution_def]
  rfl

theorem cv_integrable {h κ : PlaneCoord → ℝ} (hh : Integrable h) (hκ : Continuous κ)
    (hκs : HasCompactSupport κ) (x : PlaneCoord) : Integrable (fun y => h y * κ (x - y)) := by
  obtain ⟨M, hM⟩ := hκs.exists_bound_of_continuous hκ
  have h1 := hh.bdd_mul' (c := M) (f := fun y => κ (x - y))
    (hκ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => hM _)
  refine h1.congr (Eventually.of_forall fun y => ?_)
  exact mul_comm _ _

theorem cv_continuous {h κ : PlaneCoord → ℝ} (hh : LocallyIntegrable h) (hκ : Continuous κ)
    (hκs : HasCompactSupport κ) : Continuous (cv h κ) := by
  rw [cv_eq]
  exact hκs.continuous_convolution_right _ hh hκ

theorem cv_compactSupport {h κ : PlaneCoord → ℝ} (hh : HasCompactSupport h)
    (hκs : HasCompactSupport κ) : HasCompactSupport (cv h κ) := by
  rw [cv_eq]
  exact hh.convolution _ hκs

theorem cv_fderiv {h κ : PlaneCoord → ℝ} (hh : LocallyIntegrable h) (hκ : ContDiff ℝ 1 κ)
    (hκs : HasCompactSupport κ) (x v : PlaneCoord) :
    fderiv ℝ (cv h κ) x v = cv h (fun z => fderiv ℝ κ z v) x := by
  have hd := hκs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hh hκ x
  rw [cv_eq, hd.fderiv, convolution_precompR_apply _ hh (hκs.fderiv ℝ)
    (hκ.continuous_fderiv le_rfl)]
  rw [cv_eq]

theorem mollify_eq_cv {h : PlaneCoord → ℝ} {ε : ℝ} (hh : ∀ y, y ∉ goodSet univ ε → h y = 0) :
    mollify univ ε h = cv h (mollKer ε) := by
  funext x
  rw [mollify, cv]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hh y hy, zero_mul]

/-- The commutator of multiplication by a matrix with convolution, written out. -/
theorem comm_eq {M : PlaneCoord → Matrix ι ι ℝ} {g : PlaneCoord → ι → ℝ} {κ : PlaneCoord → ℝ}
    (b : ι) (x : PlaneCoord) (h1 : ∀ j, Integrable (fun y => g y j * κ (x - y)))
    (h2 : ∀ j, Integrable (fun y => M y b j * g y j * κ (x - y))) :
    ∫ y, (κ (x - y) • (M x - M y).mulVec (g y)) b =
      ∑ j, M x b j * cv (fun y => g y j) κ x - cv (fun y => ∑ j, M y b j * g y j) κ x := by
  have e : (fun y => (κ (x - y) • (M x - M y).mulVec (g y)) b) =
      fun y => ∑ j, (M x b j * (g y j * κ (x - y)) - M y b j * g y j * κ (x - y)) := by
    funext y
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∀ j, Integrable (fun y => M x b j * (g y j * κ (x - y))) := fun j =>
    (h1 j).const_mul _
  have hs : ∀ j, Integrable (fun y => M x b j * (g y j * κ (x - y)) -
      M y b j * g y j * κ (x - y)) := fun j => (h3 j).sub (h2 j)
  rw [e, integral_finset_sum _ (fun j _ => hs j)]
  unfold cv
  have e2 : (fun y => (∑ j, M y b j * g y j) * κ (x - y)) =
      fun y => ∑ j, M y b j * g y j * κ (x - y) := by
    funext y
    rw [Finset.sum_mul]
  rw [e2, integral_finset_sum _ (fun j _ => h2 j), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (h3 j) (h2 j), integral_mul_left]

/-! ## Cut-offs -/

theorem cut_integrable {S : Set PlaneCoord} (hS : IsCompact S) {c f : PlaneCoord → ℝ}
    (hc : Continuous c) (hcS : ∀ y ∉ S, c y = 0) (hf : IntegrableOn f S) :
    Integrable (fun y => c y * f y) := by
  have hcs : HasCompactSupport c := HasCompactSupport.intro hS hcS
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hc
  have h1 := (hf.integrable_indicator hS.measurableSet).bdd_mul' (c := M) (f := c)
    hc.aestronglyMeasurable (Eventually.of_forall hM)
  refine h1.congr (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ S
  · simp only [indicator_of_mem hy]
  · simp only [hcS y hy, zero_mul]

theorem cut_memL2 {S V : Set PlaneCoord} (hSV : S ⊆ V) (hS : IsCompact S) (hVm : MeasurableSet V)
    {c f : PlaneCoord → ℝ} (hc : Continuous c) (hcS : ∀ y ∉ S, c y = 0)
    (hf : Memℒp f 2 (volume.restrict V)) : Memℒp (fun y => c y * f y) 2 volume := by
  have hcs : HasCompactSupport c := HasCompactSupport.intro hS hcS
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hc
  have hf' : Memℒp (V.indicator f) 2 volume := (memℒp_indicator_iff_restrict hVm).2 hf
  have e : (fun y => c y * f y) = fun y => c y * V.indicator f y := by
    funext y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem (hSV hy)]
    · rw [hcS y hy, zero_mul, zero_mul]
  rw [e]
  refine Memℒp.of_le_mul (c := M) hf' (hc.aestronglyMeasurable.mul hf'.1)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)

theorem sq_integral_le_of_eLpNorm_le {f g : PlaneCoord → ℝ} (hf : Memℒp f 2 volume)
    (hg : Memℒp g 2 volume) (h : eLpNorm f 2 volume ≤ eLpNorm g 2 volume) :
    ∫ x, f x ^ 2 ≤ ∫ x, g x ^ 2 := by
  have key : ∀ q : PlaneCoord → ℝ, (∫ a, ‖q a‖ ^ (2 : ℝ≥0∞).toReal) = ∫ a, q a ^ 2 := by
    intro q
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.two_ne_top,
    hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.two_ne_top, key, key,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h0 : ∀ q : PlaneCoord → ℝ, 0 ≤ ∫ a, q a ^ 2 := fun q =>
    integral_nonneg fun _ => sq_nonneg _
  exact (Real.rpow_le_rpow_iff (h0 f) (h0 g) (by norm_num)).1 h

/-- A coefficient, smooth on the chart, times a cut-off is smooth on the plane. -/
theorem contDiff_cut {U : Set PlaneCoord} (hU : IsOpen U) {θ a : PlaneCoord → ℝ}
    (hθ : ∀ m : ℕ, ContDiff ℝ m θ) (ha : ∀ m : ℕ, ContDiffOn ℝ m a U) (hθU : tsupport θ ⊆ U)
    (m : ℕ) : ContDiff ℝ m (fun y => θ y * a y) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact (hθ m).contDiffAt.mul ((ha m).contDiffAt (hU.mem_nhds hx))
  · have : (fun y => θ y * a y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds (fun h => hx (hθU h))]
        with y hy
      rw [image_eq_zero_of_nmem_tsupport hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem lipschitz_of_compact {f : PlaneCoord → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hf.lipschitzWith_of_hasCompactSupport hs le_rfl
  refine ⟨C, C.2, fun x y => ?_⟩
  have := hC.dist_le_mul x y
  rwa [Real.dist_eq, dist_eq_norm] at this

/-! ## The bound -/

set_option maxHeartbeats 1600000 in
/-- Pardon (B.5.8): the gradients of the mollifications of the cut-off weak solution are bounded
in `L²` uniformly in the mollification parameter. -/
theorem mollifiedCutoffBound (D : ChartFirstOrder ι)
    {U : Set PlaneCoord} (hU : IsOpen U) (hD : D.SmoothEllipticOn U) {u η : PlaneCoord → ι → ℝ}
    (heq : D.WeakEquation U u η) (hu : IsChartSobolevLocVec U 0 2 u)
    (hη : IsChartSobolevLocVec U 0 2 η) {χ : PlaneCoord → ℝ} (hχ : IsChartTestFunction U χ) :
    ∃ C : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      ∫ x, ∑ d : Fin 2, ∑ i,
        |fderiv ℝ (mollify Set.univ ε (fun y => χ y * u y i)) x (planeDir d)| ^ 2 ∂volume ≤ C := by
  classical
  -- the compact sets and the cut-off of the coefficients
  obtain ⟨S, hSdef⟩ : ∃ S : Set PlaneCoord, S = tsupport χ := ⟨_, rfl⟩
  have hS : IsCompact S := hSdef ▸ hχ.2.1
  have hSU : S ⊆ U := hSdef ▸ hχ.2.2
  have hχ0 : ∀ y ∉ S, χ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport (hSdef ▸ hy)
  have hχ'0 : ∀ y ∉ S, fderiv ℝ χ y = 0 := fun y hy =>
    image_eq_zero_of_nmem_tsupport (f := fderiv ℝ χ)
      (fun h => hy (hSdef ▸ tsupport_fderiv_subset ℝ h))
  have hχc : Continuous χ := (hχ.1 0).continuous
  have hχ'c : ∀ d : Fin 2, Continuous (fun y => fderiv ℝ χ y (planeDir d)) := fun d =>
    ((hχ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hU hSU
  obtain ⟨K, hKdef⟩ : ∃ K : Set PlaneCoord, K = cthickening (δ / 2) S := ⟨_, rfl⟩
  have hK : IsCompact K := hKdef ▸ hS.cthickening
  have hKV : K ⊆ thickening δ S := hKdef ▸
    cthickening_subset_thickening' hδ (half_lt_self hδ) S
  have hKU : K ⊆ U := hKV.trans ((thickening_subset_cthickening δ S).trans hδU)
  have hSK : S ⊆ K := hKdef ▸ self_subset_cthickening S
  have hSV : S ⊆ thickening δ S := self_subset_thickening hδ S
  obtain ⟨V, hVdef⟩ : ∃ V : Set PlaneCoord, V = thickening δ S := ⟨_, rfl⟩
  have hVo : IsOpen V := hVdef ▸ isOpen_thickening
  have hVcl : closure V ⊆ cthickening δ S := hVdef ▸ closure_thickening_subset_cthickening δ S
  have hVc : IsChartRelCompact V U :=
    ⟨(hS.cthickening (r := δ)).of_isClosed_subset isClosed_closure hVcl, hVcl.trans hδU⟩
  obtain ⟨θf, hθ0, hθ1, _⟩ := exists_smooth_zero_one_of_isClosed
    (modelWithCornersSelf ℝ PlaneCoord) (s := (thickening δ S)ᶜ) (t := K)
    isOpen_thickening.isClosed_compl hK.isClosed
    (Set.disjoint_left.2 fun x hx hxK => hx (hKV hxK))
  obtain ⟨θ, hθdef⟩ : ∃ θ : PlaneCoord → ℝ, θ = θf := ⟨_, rfl⟩
  have hθs : ∀ m : ℕ, ContDiff ℝ m θ := fun m => by
    rw [hθdef]
    exact (contMDiff_iff_contDiff.1 θf.contMDiff).of_le (by exact_mod_cast le_top)
  have hθK : ∀ y ∈ K, θ y = 1 := fun y hy => by rw [hθdef]; exact hθ1 hy
  have hθsupp : tsupport θ ⊆ cthickening δ S := by
    refine closure_minimal (fun y hy => ?_) isClosed_cthickening
    refine thickening_subset_cthickening δ S ?_
    by_contra h
    apply hy
    rw [hθdef]
    exact hθ0 h
  have hθU : tsupport θ ⊆ U := hθsupp.trans hδU
  have hθc : HasCompactSupport θ :=
    (hS.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport θ) hθsupp
  obtain ⟨M, hM⟩ : ∃ M : Fin 2 → PlaneCoord → Matrix ι ι ℝ,
      M = fun d y => Matrix.of fun i j => θ y * D.A y d i j := ⟨_, rfl⟩
  obtain ⟨MB, hMB⟩ : ∃ MB : PlaneCoord → Matrix ι ι ℝ,
      MB = fun y => Matrix.of fun i j => θ y * D.B y i j := ⟨_, rfl⟩
  have hMs : ∀ d i j (m : ℕ), ContDiff ℝ m (fun y => M d y i j) := fun d i j m => by
    have e : (fun y => M d y i j) = fun y => θ y * D.A y d i j := by rw [hM]; rfl
    rw [e]
    exact contDiff_cut hU hθs (hD.1 d i j) hθU m
  have hMBs : ∀ i j (m : ℕ), ContDiff ℝ m (fun y => MB y i j) := fun i j m => by
    have e : (fun y => MB y i j) = fun y => θ y * D.B y i j := by rw [hMB]; rfl
    rw [e]
    exact contDiff_cut hU hθs (hD.2.1 i j) hθU m
  have hMc : ∀ d i j, Continuous (fun y => M d y i j) := fun d i j => (hMs d i j 0).continuous
  have hMBc : ∀ i j, Continuous (fun y => MB y i j) := fun i j => (hMBs i j 0).continuous
  have hMsupp : ∀ d i j, HasCompactSupport (fun y => M d y i j) := fun d i j => by
    have e : (fun y => M d y i j) = fun y => θ y * D.A y d i j := by rw [hM]; rfl
    rw [e]
    exact hθc.mul_right
  have hMBsupp : ∀ i j, HasCompactSupport (fun y => MB y i j) := fun i j => by
    have e : (fun y => MB y i j) = fun y => θ y * D.B y i j := by rw [hMB]; rfl
    rw [e]
    exact hθc.mul_right
  have hMK : ∀ d, ∀ y ∈ K, M d y = D.A y d := fun d y hy => by
    ext i j
    rw [hM]
    show θ y * D.A y d i j = _
    rw [hθK y hy, one_mul]
  have hMBK : ∀ y ∈ K, MB y = D.B y := fun y hy => by
    ext i j
    rw [hMB]
    show θ y * D.B y i j = _
    rw [hθK y hy, one_mul]
  have hM'c : ∀ d e i j, Continuous (fun y => fderiv ℝ (fun z => M d z i j) y (planeDir e)) :=
    fun d e i j => ((hMs d i j 1).continuous_fderiv le_rfl).clm_apply continuous_const
  -- Lipschitz constants
  choose LA hLA0 hLA using fun d : Fin 2 => fun i j : ι =>
    lipschitz_of_compact (hMs d i j 1) (hMsupp d i j)
  choose LB hLB0 hLB using fun i j : ι => lipschitz_of_compact (hMBs i j 1) (hMBsupp i j)
  obtain ⟨La, hLa⟩ : ∃ La : Fin 2 → ℝ, La = fun d => ∑ i, ∑ j, LA d i j := ⟨_, rfl⟩
  obtain ⟨Lb, hLb⟩ : ∃ Lb : ℝ, Lb = ∑ i, ∑ j, LB i j := ⟨_, rfl⟩
  have hLa0 : ∀ d, 0 ≤ La d := fun d => by
    rw [hLa]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hLA0 d i j
  have hLb0 : 0 ≤ Lb := by
    rw [hLb]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hLB0 i j
  have hle : ∀ (F : ι → ι → ℝ), (∀ i j, 0 ≤ F i j) → ∀ i j, F i j ≤ ∑ i, ∑ j, F i j :=
    fun F hF i j => (Finset.single_le_sum (fun j _ => hF i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, F i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hF i j) (Finset.mem_univ i))
  have hLipA : ∀ d x y i j, |M d x i j - M d y i j| ≤ La d * ‖x - y‖ := fun d x y i j => by
    refine (hLA d i j x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hLa]
    exact hle (LA d) (hLA0 d) i j
  have hLipB : ∀ x y i j, |MB x i j - MB y i j| ≤ Lb * ‖x - y‖ := fun x y i j => by
    refine (hLB i j x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hLb]
    exact hle LB hLB0 i j
  -- the solution and the right-hand side
  have hmem : ∀ (w : PlaneCoord → ι → ℝ), IsChartSobolevLocVec U 0 2 w → ∀ a,
      Memℒp (fun y => w y a) 2 (volume.restrict V) := by
    intro w hw a
    obtain ⟨G, hG⟩ := hw a V hVo hVc
    have h00 := hG (0, 0) (by simp [chartMultiIndices])
    have he : (fun y => w y a) =ᵐ[volume.restrict V] G (0, 0) := h00.1
    exact h00.2.ae_eq he.symm
  have hint : ∀ (w : PlaneCoord → ι → ℝ), LocallyIntegrableOn w U → ∀ a,
      IntegrableOn (fun y => w y a) S := by
    intro w hw a
    have h1 : IntegrableOn w S := hw.integrableOn_compact_subset hSU hS
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).integrable_comp h1
  obtain ⟨g, hg⟩ : ∃ g : PlaneCoord → ι → ℝ, g = fun y a => χ y * u y a := ⟨_, rfl⟩
  have hg0 : ∀ a, ∀ y ∉ S, g y a = 0 := fun a y hy => by
    rw [hg]
    show χ y * u y a = 0
    rw [hχ0 y hy, zero_mul]
  have hgi : ∀ a, Integrable (fun y => g y a) := fun a => by
    rw [hg]
    exact cut_integrable hS hχc hχ0 (hint u heq.1 a)
  have hg2 : ∀ a, Memℒp (fun y => g y a) 2 volume := fun a => by
    rw [hg]
    exact cut_memL2 (hVdef ▸ hSV) hS hVo.measurableSet hχc hχ0 (hmem u hu a)
  have hgcs : ∀ a, HasCompactSupport (fun y => g y a) := fun a =>
    HasCompactSupport.intro hS (hg0 a)
  -- the effective right-hand side
  obtain ⟨P, hPdef⟩ : ∃ P : Fin 2 → ι → ι → PlaneCoord → ℝ, P = fun d b a y =>
      fderiv ℝ (fun z => M d z b a) y (planeDir d) * χ y +
        M d y b a * fderiv ℝ χ y (planeDir d) := ⟨_, rfl⟩
  have hPc : ∀ d b a, Continuous (P d b a) := fun d b a => by
    rw [hPdef]
    exact ((hM'c d d b a).mul hχc).add ((hMc d b a).mul (hχ'c d))
  have hP0 : ∀ d b a, ∀ y ∉ S, P d b a y = 0 := fun d b a y hy => by
    rw [hPdef]
    show _ * χ y + _ * fderiv ℝ χ y (planeDir d) = 0
    rw [hχ0 y hy, hχ'0 y hy, ContinuousLinearMap.zero_apply, mul_zero, mul_zero, add_zero]
  obtain ⟨G, hGdef⟩ : ∃ G : ι → PlaneCoord → ℝ, G = fun b y =>
      χ y * η y b + ∑ d : Fin 2, ∑ a, P d b a y * u y a := ⟨_, rfl⟩
  have hG0 : ∀ b, ∀ y ∉ S, G b y = 0 := fun b y hy => by
    rw [hGdef]
    show χ y * η y b + ∑ d : Fin 2, ∑ a, P d b a y * u y a = 0
    rw [hχ0 y hy, zero_mul, zero_add]
    exact Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun a _ => by
      rw [hP0 d b a y hy, zero_mul]
  have hGi : ∀ b, Integrable (G b) := fun b => by
    rw [hGdef]
    refine (cut_integrable hS hχc hχ0 (hint η heq.2.1 b)).add ?_
    exact integrable_finset_sum _ fun d _ => integrable_finset_sum _ fun a _ =>
      cut_integrable hS (hPc d b a) (hP0 d b a) (hint u heq.1 a)
  have hG2 : ∀ b, Memℒp (G b) 2 volume := fun b => by
    rw [hGdef]
    refine (cut_memL2 (hVdef ▸ hSV) hS hVo.measurableSet hχc hχ0 (hmem η hη b)).add ?_
    exact memℒp_finset_sum _ fun d _ => memℒp_finset_sum _ fun a _ =>
      cut_memL2 (hVdef ▸ hSV) hS hVo.measurableSet (hPc d b a) (hP0 d b a) (hmem u hu a)
  have hGcs : ∀ b, HasCompactSupport (G b) := fun b => HasCompactSupport.intro hS (hG0 b)
  -- products of the coefficients with the solution
  have hMg0 : ∀ (N : PlaneCoord → Matrix ι ι ℝ) b, ∀ y ∉ S, ∑ a, N y b a * g y a = 0 :=
    fun N b y hy => Finset.sum_eq_zero fun a _ => by rw [hg0 a y hy, mul_zero]
  have hMgi : ∀ (N : PlaneCoord → Matrix ι ι ℝ), (∀ i j, Continuous (fun y => N y i j)) →
      ∀ b a, Integrable (fun y => N y b a * g y a) := by
    intro N hN b a
    have h1 : IntegrableOn (fun y => g y a) S := (hgi a).integrableOn
    have e : (fun y => N y b a * g y a) = fun y => (N y b a * χ y) * u y a := by
      funext y
      rw [hg]
      ring
    rw [e]
    exact cut_integrable hS ((hN b a).mul hχc) (fun y hy => by rw [hχ0 y hy, mul_zero])
      (hint u heq.1 a)
  -- the mollifier
  obtain ⟨Cm, hCm, hm⟩ := kernelMoments
  obtain ⟨Cc, hCc0, hcomm⟩ := commutatorBound (ι := ι)
  obtain ⟨CF, hCF, hfr⟩ := frozenEstimate D hU hD hK hKU
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hRm := molRadius_pos
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ a, ∫ y, g y a ^ 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 4 * ((∑ b, ∫ y, G b y ^ 2) +
      (∑ d : Fin 2, (Cc * La d * Cm) ^ 2 * N) + (Cc * Lb * Cm) ^ 2 * N) := ⟨_, rfl⟩
  refine ⟨CF * (E + N), min (min 1 (δ / 2 / molRadius)) (1 / (|R| + 1)),
    lt_min (lt_min one_pos (div_pos (half_pos hδ) hRm)) (by positivity), fun ε hε => ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  have hε11 : ε ≤ 1 := hε1.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεδ : ε * molRadius ≤ δ / 2 := by
    have := hε1.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hRm] at this
  have hεR : |R| + 1 ≤ ε⁻¹ := by
    have h1 := hε1.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [inv_eq_one_div, le_div_iff₀ hε0, mul_comm]
    exact h1
  have hSgood : S ⊆ goodSet univ ε := fun y hy => by
    refine ⟨?_, fun z hz => absurd (mem_univ z) hz⟩
    exact (hR y (hSK hy)).trans ((le_abs_self R).trans (by linarith))
  obtain ⟨m, hmk⟩ : ∃ m : PlaneCoord → ℝ, m = mollKer ε := ⟨_, rfl⟩
  have hms : ∀ k : ℕ, ContDiff ℝ k m := fun k => hmk ▸ mollKer_contDiff ε k
  have hmc : Continuous m := (hms 0).continuous
  have hmcs : HasCompactSupport m := hmk ▸ mollKer_compactSupport hε0
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin 2 → PlaneCoord → ℝ, κ = fun d z => fderiv ℝ m z (planeDir d) :=
    ⟨_, rfl⟩
  have hκc : ∀ d, Continuous (κ d) := fun d => by
    rw [hκ]
    exact ((hms 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have hκcs : ∀ d, HasCompactSupport (κ d) := fun d => by
    rw [hκ]
    exact (hmcs.fderiv ℝ).comp_left (g := fun L => L (planeDir d)) (by simp)
  obtain ⟨v, hv⟩ : ∃ v : PlaneCoord → ι → ℝ, v = fun x i => cv (fun y => g y i) m x := ⟨_, rfl⟩
  have hmol : ∀ i, mollify Set.univ ε (fun y => χ y * u y i) = cv (fun y => g y i) m := by
    intro i
    have e : (fun y => χ y * u y i) = fun y => g y i := by rw [hg]
    rw [e, hmk]
    exact mollify_eq_cv fun y hy => hg0 i y fun h => hy (hSgood h)
  have hvs : ∀ k : ℕ, ContDiff ℝ k v := fun k => by
    rw [hv]
    refine contDiff_pi.2 fun i => ?_
    have e : (fun x => cv (fun y => g y i) m x) = mollify univ ε (fun y => g y i) := by
      rw [hmk]
      exact (mollify_eq_cv fun y hy => hg0 i y fun h => hy (hSgood h)).symm
    rw [e]
    exact mollify_contDiff univ isOpen_univ ε hε0 _
      ((hgi i).locallyIntegrable.locallyIntegrableOn univ) k
  have hvK : tsupport v ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    by_contra hxK
    apply hx
    funext i
    rw [hv]
    show ∫ y, g y i * m (x - y) = 0
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    show g y i * m (x - y) = 0
    by_cases hy : y ∈ S
    · have hd : ε * molRadius < ‖x - y‖ := by
        by_contra h
        apply hxK
        rw [hKdef]
        exact mem_cthickening_of_dist_le x y _ S hy
          (by rw [dist_eq_norm]; exact (not_lt.1 h).trans hεδ)
      rw [hmk, image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hε0 hd), mul_zero]
    · rw [hg0 i y hy, zero_mul]
  have hfro := hfr v hvs hvK
  have hdv : ∀ (x w : PlaneCoord) i, fderiv ℝ v x w i = fderiv ℝ (cv (fun y => g y i) m) x w := by
    intro x w i
    have hd : ∀ j, DifferentiableAt ℝ (fun x => v x j) x := fun j =>
      ((contDiff_pi.1 (hvs 1) j).differentiable le_rfl) x
    have e : v = fun x i => cv (fun y => g y i) m x := hv
    have h1 := fderiv_pi (𝕜 := ℝ) (φ := fun j x => cv (fun y => g y j) m x) (x := x)
      (fun j => by rw [e] at hd; exact hd j)
    rw [e, h1]
    rfl
  have hcvd : ∀ (x : PlaneCoord) (d : Fin 2) i,
      fderiv ℝ (cv (fun y => g y i) m) x (planeDir d) = cv (fun y => g y i) (κ d) x := by
    intro x d i
    rw [cv_fderiv (hgi i).locallyIntegrable (hms 1) hmcs, hκ]
  -- the commutators
  obtain ⟨cm, hcm⟩ : ∃ cm : Fin 2 → PlaneCoord → ι → ℝ, cm = fun d x b =>
      ∑ j, M d x b j * cv (fun y => g y j) (κ d) x -
        cv (fun y => ∑ j, M d y b j * g y j) (κ d) x := ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ cB : PlaneCoord → ι → ℝ, cB = fun x b =>
      ∑ j, MB x b j * cv (fun y => g y j) m x - cv (fun y => ∑ j, MB y b j * g y j) m x :=
    ⟨_, rfl⟩
  have hsum : ∀ (N' : PlaneCoord → Matrix ι ι ℝ), (∀ i j, Continuous (fun y => N' y i j)) →
      ∀ b, Integrable (fun y => ∑ j, N' y b j * g y j) := fun N' hN' b =>
    integrable_finset_sum _ fun j _ => hMgi N' hN' b j
  have hcomm2 : ∀ (N' : PlaneCoord → Matrix ι ι ℝ), (∀ i j, Continuous (fun y => N' y i j)) →
      ∀ (κ' : PlaneCoord → ℝ), Continuous κ' → HasCompactSupport κ' → ∀ b,
      Memℒp (fun x => ∑ j, N' x b j * cv (fun y => g y j) κ' x -
        cv (fun y => ∑ j, N' y b j * g y j) κ' x) 2 volume := by
    intro N' hN' κ' hκ' hκ's b
    have hc1 : ∀ j, Continuous (cv (fun y => g y j) κ') := fun j =>
      cv_continuous (hgi j).locallyIntegrable hκ' hκ's
    have hs1 : ∀ j, HasCompactSupport (cv (fun y => g y j) κ') := fun j =>
      cv_compactSupport (hgcs j) hκ's
    have hc2 : Continuous (cv (fun y => ∑ j, N' y b j * g y j) κ') :=
      cv_continuous (hsum N' hN' b).locallyIntegrable hκ' hκ's
    have hs2 : HasCompactSupport (cv (fun y => ∑ j, N' y b j * g y j) κ') :=
      cv_compactSupport (HasCompactSupport.intro hS (hMg0 N' b)) hκ's
    refine Memℒp.sub ?_ (hc2.memℒp_of_hasCompactSupport hs2)
    refine memℒp_finset_sum _ fun j _ => ?_
    exact ((hN' b j).mul (hc1 j)).memℒp_of_hasCompactSupport
      ((hs1 j).mul_left (f := fun x => N' x b j))
  have hcmL : ∀ d b, Memℒp (fun x => cm d x b) 2 volume := fun d b => by
    rw [hcm]
    exact hcomm2 (M d) (hMc d) (κ d) (hκc d) (hκcs d) b
  have hcBL : ∀ b, Memℒp (fun x => cB x b) 2 volume := fun b => by
    rw [hcB]
    exact hcomm2 MB hMBc m hmc hmcs b
  have hGm : ∀ b, Memℒp (cv (G b) m) 2 volume := fun b =>
    (cv_continuous (hGi b).locallyIntegrable hmc hmcs).memℒp_of_hasCompactSupport
      (cv_compactSupport (hGcs b) hmcs)
  have hvL : ∀ i, Memℒp (cv (fun y => g y i) m) 2 volume := fun i =>
    (cv_continuous (hgi i).locallyIntegrable hmc hmcs).memℒp_of_hasCompactSupport
      (cv_compactSupport (hgcs i) hmcs)
  -- mollification does not increase the `L²` norm
  have hmolle : ∀ q : PlaneCoord → ℝ, Memℒp q 2 volume → (∀ y ∉ S, q y = 0) →
      Memℒp (cv q m) 2 volume → ∫ x, cv q m x ^ 2 ≤ ∫ y, q y ^ 2 := by
    intro q hq hq0 hcq
    have e : mollify univ ε q = cv q m := by
      rw [hmk]
      exact mollify_eq_cv fun y hy => hq0 y fun h => hy (hSgood h)
    have h1 := mollify_eLpNorm_le univ isOpen_univ ε hε0 2 one_le_two q
      (by rw [Measure.restrict_univ]; exact hq)
    rw [e, Measure.restrict_univ] at h1
    exact sq_integral_le_of_eLpNorm_le hcq hq h1
  have hNg : ∫ y, ∑ a, g y a ^ 2 = N := by
    rw [hN]
    exact integral_finset_sum _ fun a _ => (hg2 a).integrable_sq
  -- the commutator estimate
  have hCB : ∀ (N' : PlaneCoord → Matrix ι ι ℝ), (∀ i j, Continuous (fun y => N' y i j)) →
      ∀ (L : ℝ), 0 ≤ L → (∀ x y i j, |N' x i j - N' y i j| ≤ L * ‖x - y‖) →
      ∀ (κ' : PlaneCoord → ℝ), Continuous κ' → HasCompactSupport κ' →
      (∫ z, ‖z‖ * |κ' z|) ≤ Cm →
      ∫ x, ∑ b, (∑ j, N' x b j * cv (fun y => g y j) κ' x -
        cv (fun y => ∑ j, N' y b j * g y j) κ' x) ^ 2 ≤ (Cc * L * Cm) ^ 2 * N := by
    intro N' hN' L hL hLip κ' hκ' hκ's hmom
    have hk1c : Continuous (fun z => ‖z‖ * |κ' z|) := continuous_norm.mul hκ'.abs
    have hk1s : HasCompactSupport (fun z => ‖z‖ * |κ' z|) := by
      refine HasCompactSupport.mul_left (f := fun z : PlaneCoord => ‖z‖) ?_
      exact hκ's.comp_left (g := fun t : ℝ => |t|) abs_zero
    have h1 := hcomm L hL κ' hκ'.measurable N' (fun i j => (hN' i j).measurable)
      (fun x y _ i j => hLip x y i j) g (fun i => (hgi i).aestronglyMeasurable)
      (integrable_finset_sum _ fun a _ => (hg2 a).integrable_sq)
      (hk1c.integrable_of_hasCompactSupport hk1s)
      ((hk1c.pow 2).integrable_of_hasCompactSupport
        (hk1s.comp_left (g := fun t : ℝ => t ^ 2) (by simp)))
    have e : (fun x => ∑ b, (∫ y, (κ' (x - y) • (N' x - N' y).mulVec (g y)) b) ^ 2) =
        fun x => ∑ b, (∑ j, N' x b j * cv (fun y => g y j) κ' x -
          cv (fun y => ∑ j, N' y b j * g y j) κ' x) ^ 2 := by
      funext x
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [comm_eq b x (fun j => cv_integrable (hgi j) hκ' hκ's x)
        (fun j => cv_integrable (hMgi N' hN' b j) hκ' hκ's x)]
    rw [e, hNg] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hN ▸ Finset.sum_nonneg fun a _ =>
      integral_nonneg fun _ => sq_nonneg _))
    have h0 : 0 ≤ ∫ z, ‖z‖ * |κ' z| := integral_nonneg fun z =>
      mul_nonneg (norm_nonneg _) (abs_nonneg _)
    exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hCc0 hL) h0)
      (mul_le_mul_of_nonneg_left hmom (mul_nonneg hCc0 hL)) 2
  have hmomm : (∫ z, ‖z‖ * |m z|) ≤ Cm := by
    rw [hmk]
    exact (hm (planeDir 0) ε hε0 hε11).1
  have hmomκ : ∀ d, (∫ z, ‖z‖ * |κ d z|) ≤ Cm := fun d => by
    have h := (hm (planeDir d) ε hε0 hε11).2.2.1
    have e : ‖planeDir d‖ = 1 := by simp [planeDir]
    rw [e, mul_one] at h
    rw [hκ, hmk]
    exact h
  -- the equation satisfied by the mollification
  have hweak : ∀ (x : PlaneCoord) (b : ι),
      (∑ d : Fin 2, cv (fun y => ∑ a, M d y b a * g y a) (κ d) x) =
        cv (G b) m x - cv (fun y => ∑ a, MB y b a * g y a) m x := by
    intro x b
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : PlaneCoord → ℝ, Ψ = fun y => m (x - y) := ⟨_, rfl⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : PlaneCoord → ℝ, φ = fun y => χ y * Ψ y := ⟨_, rfl⟩
    have hΨs : ∀ k : ℕ, ContDiff ℝ k Ψ := fun k => by
      rw [hΨ]
      exact (hms k).comp (contDiff_const.sub contDiff_id)
    have hφs : ∀ k : ℕ, ContDiff ℝ k φ := fun k => by
      rw [hφ]
      exact (hχ.1 k).mul (hΨs k)
    have hφt : IsChartTestFunction U φ := by
      refine ⟨hφs, ?_, ?_⟩
      · rw [hφ]
        exact hχ.2.1.mul_right
      · rw [hφ]
        exact tsupport_mul_subset_left.trans hχ.2.2
    have h0 := heq.2.2 b φ hφt
    unfold ChartFirstOrder.defect nodeDefectPairing at h0
    have hΨd : ∀ y (d : Fin 2), fderiv ℝ Ψ y (planeDir d) = -κ d (x - y) := by
      intro y d
      have h1 : HasFDerivAt (fun y : PlaneCoord => x - y)
          (-ContinuousLinearMap.id ℝ PlaneCoord) y := by
        simpa using (hasFDerivAt_id y).const_sub x
      have h2 : HasFDerivAt m (fderiv ℝ m (x - y)) (x - y) :=
        (((hms 1).differentiable le_rfl) (x - y)).hasFDerivAt
      have h3 : HasFDerivAt Ψ
          ((fderiv ℝ m (x - y)).comp (-ContinuousLinearMap.id ℝ PlaneCoord)) y := by
        rw [hΨ]
        exact h2.comp y h1
      rw [h3.fderiv, hκ]
      simp
    -- the adjoint test function
    have hadj : ∀ y a, D.adjointTest b φ y a = MB y b a * χ y * Ψ y -
        ∑ d : Fin 2, (-(M d y b a * χ y * κ d (x - y)) + Ψ y * P d b a y) := by
      intro y a
      have e1 : D.adjointTest b φ y a = D.B y b a * φ y -
          ∑ d : Fin 2, fderiv ℝ (fun z => D.A z d b a * φ z) y (planeDir d) := by
        simp only [ChartFirstOrder.adjointTest, ChartFirstOrder.formalAdjoint, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hχM : ∀ z, D.B z b a * φ z = MB z b a * χ z * Ψ z := by
        intro z
        by_cases hz : z ∈ S
        · rw [hMBK z (hSK hz), hφ]
          ring
        · rw [hφ]
          show D.B z b a * (χ z * Ψ z) = _
          rw [hχ0 z hz]
          ring
      have hχA : ∀ d, (fun z => D.A z d b a * φ z) = fun z => (M d z b a * χ z) * Ψ z := by
        intro d
        funext z
        by_cases hz : z ∈ S
        · rw [hMK d z (hSK hz), hφ]
          ring
        · rw [hφ]
          show D.A z d b a * (χ z * Ψ z) = _
          rw [hχ0 z hz]
          ring
      rw [e1, hχM]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      have d1 : DifferentiableAt ℝ (fun z => M d z b a) y :=
        ((hMs d b a 1).differentiable le_rfl) y
      have d2 : DifferentiableAt ℝ χ y := ((hχ.1 1).differentiable le_rfl) y
      have d3 : DifferentiableAt ℝ Ψ y := ((hΨs 1).differentiable le_rfl) y
      rw [hχA d, fderiv_mul (d1.mul d2) d3, fderiv_mul d1 d2, hPdef]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        hΨd]
      ring
    -- the integrand
    obtain ⟨Q, hQ⟩ : ∃ Q : PlaneCoord → ℝ, Q = fun y =>
        (∑ a, MB y b a * g y a) * m (x - y) +
          (∑ d : Fin 2, (∑ a, M d y b a * g y a) * κ d (x - y)) - G b y * m (x - y) := ⟨_, rfl⟩
    have hpt : ∀ y, (∑ a, u y a * D.adjointTest b φ y a) = Q y + η y b * φ y := by
      intro y
      have e1 : ∀ a, u y a * D.adjointTest b φ y a =
          MB y b a * g y a * Ψ y + M 0 y b a * g y a * κ 0 (x - y) +
            M 1 y b a * g y a * κ 1 (x - y) - (P 0 b a y * u y a) * Ψ y -
              (P 1 b a y * u y a) * Ψ y := by
        intro a
        rw [hadj, Fin.sum_univ_two, hg]
        ring
      rw [Finset.sum_congr rfl fun a _ => e1 a, hQ, hGdef, hφ, hΨ]
      simp only [Fin.sum_univ_two, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
      ring
    have i1 : Integrable (fun y => (∑ a, MB y b a * g y a) * m (x - y)) :=
      cv_integrable (hsum MB hMBc b) hmc hmcs x
    have i2 : ∀ d : Fin 2, Integrable (fun y => (∑ a, M d y b a * g y a) * κ d (x - y)) :=
      fun d => cv_integrable (hsum (M d) (hMc d) b) (hκc d) (hκcs d) x
    have i3 : Integrable (fun y => G b y * m (x - y)) := cv_integrable (hGi b) hmc hmcs x
    have i2' : Integrable (fun y => ∑ d : Fin 2, (∑ a, M d y b a * g y a) * κ d (x - y)) :=
      integrable_finset_sum _ fun d _ => i2 d
    have i12 : Integrable (fun y => (∑ a, MB y b a * g y a) * m (x - y) +
        ∑ d : Fin 2, (∑ a, M d y b a * g y a) * κ d (x - y)) := i1.add i2'
    have iQ : Integrable Q := by
      rw [hQ]
      exact i12.sub i3
    have iη : Integrable (fun y => η y b * φ y) := by
      have e : (fun y => η y b * φ y) = fun y => φ y * η y b := by
        funext y
        ring
      rw [e]
      exact cut_integrable hS (hφs 0).continuous
        (fun y hy => by rw [hφ]; show χ y * Ψ y = 0; rw [hχ0 y hy, zero_mul])
        (hint η heq.2.1 b)
    have h1 : ∫ y in U, ∑ a, u y a * D.adjointTest b φ y a =
        (∫ y in U, Q y) + ∫ y in U, η y b * φ y := by
      simp only [hpt]
      exact integral_add iQ.integrableOn iη.integrableOn
    rw [h1, add_sub_cancel_right] at h0
    have hQ0 : ∀ y ∉ U, Q y = 0 := by
      intro y hy
      have hyS : y ∉ S := fun h => hy (hSU h)
      rw [hQ]
      show (∑ a, MB y b a * g y a) * m (x - y) +
        (∑ d : Fin 2, (∑ a, M d y b a * g y a) * κ d (x - y)) - G b y * m (x - y) = 0
      rw [hMg0 MB b y hyS, hG0 b y hyS,
        Finset.sum_eq_zero (fun d _ => by rw [hMg0 (M d) b y hyS, zero_mul])]
      ring
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hQ0, hQ,
      integral_sub i12 i3, integral_add i1 i2', integral_finset_sum _ (fun d _ => i2 d)] at h0
    unfold cv
    linarith
  -- the pointwise identity and bound
  have hpw : ∀ x b, (D.applySmooth v x b) ^ 2 ≤
      4 * (cv (G b) m x ^ 2 + cm 0 x b ^ 2 + cm 1 x b ^ 2 + cB x b ^ 2) := by
    intro x b
    have h4 : ∀ p q r s : ℝ, (p + q + r + s) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
      intro p q r s
      nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s), sq_nonneg (q - r),
        sq_nonneg (q - s), sq_nonneg (r - s)]
    by_cases hx : x ∈ K
    · have e : D.applySmooth v x b = cv (G b) m x + cm 0 x b + cm 1 x b + cB x b := by
        have e1 : D.applySmooth v x b =
            (∑ d : Fin 2, ∑ j, M d x b j * cv (fun y => g y j) (κ d) x) +
              ∑ j, MB x b j * cv (fun y => g y j) m x := by
          simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Pi.add_apply,
            Finset.sum_apply, Matrix.mulVec, dotProduct]
          congr 1
          · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hMK d x hx, hdv, hcvd]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [hMBK x hx, hv]
        have h2 := hweak x b
        rw [e1, hcm, hcB]
        simp only [Fin.sum_univ_two] at h2 ⊢
        linarith
      rw [e]
      exact h4 _ _ _ _
    · have h0 : D.applySmooth v x = 0 :=
        applySmooth_eq_zero D (fun h => hx (hvK h))
      rw [h0, Pi.zero_apply, zero_pow two_ne_zero]
      positivity
  have hDv : ∫ x, ∑ i, (D.applySmooth v x i) ^ 2 ≤ E := by
    have i1 : Integrable (fun x => ∑ b, cv (G b) m x ^ 2) :=
      integrable_finset_sum _ fun b _ => (hGm b).integrable_sq
    have i2 : ∀ d, Integrable (fun x => ∑ b, cm d x b ^ 2) := fun d =>
      integrable_finset_sum _ fun b _ => (hcmL d b).integrable_sq
    have i3 : Integrable (fun x => ∑ b, cB x b ^ 2) :=
      integrable_finset_sum _ fun b _ => (hcBL b).integrable_sq
    have i12 : Integrable (fun x => (∑ b, cv (G b) m x ^ 2) + ∑ b, cm 0 x b ^ 2) := i1.add (i2 0)
    have i123 : Integrable (fun x => (∑ b, cv (G b) m x ^ 2) + (∑ b, cm 0 x b ^ 2) +
        ∑ b, cm 1 x b ^ 2) := i12.add (i2 1)
    have i1234 : Integrable (fun x => (∑ b, cv (G b) m x ^ 2) + (∑ b, cm 0 x b ^ 2) +
        (∑ b, cm 1 x b ^ 2) + ∑ b, cB x b ^ 2) := i123.add i3
    have hb : ∫ x, ∑ i, (D.applySmooth v x i) ^ 2 ≤
        ∫ x, 4 * ((∑ b, cv (G b) m x ^ 2) + (∑ b, cm 0 x b ^ 2) +
          (∑ b, cm 1 x b ^ 2) + ∑ b, cB x b ^ 2) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) (i1234.const_mul 4)
        (Eventually.of_forall fun x => ?_)
      show ∑ i, (D.applySmooth v x i) ^ 2 ≤ 4 * ((∑ b, cv (G b) m x ^ 2) +
        (∑ b, cm 0 x b ^ 2) + (∑ b, cm 1 x b ^ 2) + ∑ b, cB x b ^ 2)
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => hpw x b
    rw [integral_mul_left, integral_add i123 i3, integral_add i12 (i2 1),
      integral_add i1 (i2 0)] at hb
    refine hb.trans ?_
    rw [hE, Fin.sum_univ_two]
    have b1 : ∫ x, ∑ b, cv (G b) m x ^ 2 ≤ ∑ b, ∫ y, G b y ^ 2 := by
      rw [integral_finset_sum _ (fun b _ => (hGm b).integrable_sq)]
      exact Finset.sum_le_sum fun b _ => hmolle (G b) (hG2 b) (hG0 b) (hGm b)
    have b2 : ∀ d, ∫ x, ∑ b, cm d x b ^ 2 ≤ (Cc * La d * Cm) ^ 2 * N := fun d => by
      rw [hcm]
      exact hCB (M d) (hMc d) (La d) (hLa0 d) (hLipA d) (κ d) (hκc d) (hκcs d) (hmomκ d)
    have b3 : ∫ x, ∑ b, cB x b ^ 2 ≤ (Cc * Lb * Cm) ^ 2 * N := by
      rw [hcB]
      exact hCB MB hMBc Lb hLb0 hLipB m hmc hmcs hmomm
    have := b2 0
    have := b2 1
    linarith
  have hvv : ∫ x, ∑ i, v x i ^ 2 ≤ N := by
    have e : (fun x => ∑ i, v x i ^ 2) = fun x => ∑ i, cv (fun y => g y i) m x ^ 2 := by
      rw [hv]
    rw [e, integral_finset_sum _ (fun i _ => (hvL i).integrable_sq), hN]
    exact Finset.sum_le_sum fun i _ => hmolle _ (hg2 i) (hg0 i) (hvL i)
  have hfinal : (fun x => ∑ d : Fin 2, ∑ i,
      |fderiv ℝ (mollify Set.univ ε (fun y => χ y * u y i)) x (planeDir d)| ^ 2) =
      fun x => ∑ d : Fin 2, ∑ i, |fderiv ℝ v x (planeDir d) i| ^ 2 := by
    funext x
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hmol, hdv]
  rw [hfinal]
  exact hfro.trans (mul_le_mul_of_nonneg_left (add_le_add hDv hvv) hCF.le)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Mollified

end
