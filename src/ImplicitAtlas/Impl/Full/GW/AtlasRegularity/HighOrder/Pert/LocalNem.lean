import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.ChartSpace
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.FiniteComp
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Basic

/-!
# Local Nemytskii smoothness on chart Sobolev Banach spaces

For `V ⊂⊂ U₀ ⊂⊂ U` open in `PlaneCoord`, `k` and `p` satisfying `IsSobolevExponent p` and
`ChartSobolevPointwiseCondition k 0 p`, and a smooth function `Φ : (κ → ℝ) → ℝ` on an open set
`Ω ⊆ (κ → ℝ)`, the Nemytskii operator `x ↦ (y ↦ Φ (fun c => rep (x c) y))` is `C^r` (for every
`r : ℕ`) from the open set `valSet U U₀ Ω ⊆ (κ → ChartW U hU k p hp)` into `ChartW V hV k p hp`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ContDiff
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart (localChartAnalysis)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult (product_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Nem (sum_single rem)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.FiniteComp
  (comp_bound_finite exists_cutoff_finite contDiff_rem_finite taylor_finite)

set_option maxHeartbeats 1000000

/-! ### Relative compactness interpolation -/

theorem exists_relCompact_between {U V : Set PlaneCoord} (hU : IsOpen U)
    (hVU : IsChartRelCompact V U) :
    ∃ W : Set PlaneCoord, IsOpen W ∧ IsChartRelCompact V W ∧ IsChartRelCompact W U := by
  obtain ⟨r, hr, hsub⟩ := hVU.1.exists_cthickening_subset_open hU hVU.2
  refine ⟨thickening (r / 2) (closure V), isOpen_thickening,
    ⟨hVU.1, self_subset_thickening (half_pos hr) (closure V)⟩, ?_⟩
  have hcl : closure (thickening (r / 2) (closure V)) ⊆ cthickening r (closure V) :=
    (closure_thickening_subset_cthickening (r / 2) (closure V)).trans
      (cthickening_mono (half_le_self hr.le) (closure V))
  exact ⟨hVU.1.cthickening.of_isClosed_subset isClosed_closure hcl, hcl.trans hsub⟩

/-! ### Continuous representatives on `ChartW` -/

theorem eqOn_of_ae_eq_of_continuousOn {U : Set PlaneCoord} (hU : IsOpen U)
    {f g : PlaneCoord → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : f =ᵐ[volume.restrict U] g) : EqOn f g U := by
  intro y hy
  by_contra hne
  have hcont : ContinuousAt (fun x => f x - g x) y :=
    ((hf.sub hg).continuousWithinAt hy).continuousAt (hU.mem_nhds hy)
  have hnz : f y - g y ≠ 0 := sub_ne_zero.mpr hne
  have hev : ∀ᶠ x in 𝓝 y, f x - g x ≠ 0 := hcont.eventually_ne hnz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev.and (hU.mem_nhds hy))
  have hsubU : ball y r ⊆ U := fun x hx => (hball x hx).2
  have hpos : 0 < volume.restrict U (ball y r) := by
    rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hsubU]
    exact Metric.measure_ball_pos volume y hr
  have hzero : volume.restrict U (ball y r) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hfg
    exact sub_ne_zero.mp (hball x hx).1
  exact hpos.ne' hzero

section Rep

variable {U : Set PlaneCoord} {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞} {hp : IsSobolevExponent p}

/-- The unique continuous representative on `U` of `f : ChartW U hU k p hp` when `kp > 2`. -/
def rep (hk : ChartSobolevPointwiseCondition k 0 p) (f : ChartW U hU k p hp) : PlaneCoord → ℝ :=
  Classical.choose (localChartAnalysis.2.2.2.2 U hU k 0 p hp hk (f.val : PlaneCoord → ℝ) f.mem)

theorem rep_contDiffOn (hk : ChartSobolevPointwiseCondition k 0 p) (f : ChartW U hU k p hp) :
    ContDiffOn ℝ (0 : ℕ) (rep hk f) U :=
  (Classical.choose_spec
    (localChartAnalysis.2.2.2.2 U hU k 0 p hp hk (f.val : PlaneCoord → ℝ) f.mem)).1

theorem rep_continuousOn (hk : ChartSobolevPointwiseCondition k 0 p) (f : ChartW U hU k p hp) :
    ContinuousOn (rep hk f) U :=
  contDiffOn_zero.mp (rep_contDiffOn hk f)

theorem rep_ae (hk : ChartSobolevPointwiseCondition k 0 p) (f : ChartW U hU k p hp) :
    rep hk f =ᵐ[volume.restrict U] (f.val : PlaneCoord → ℝ) :=
  (Classical.choose_spec
    (localChartAnalysis.2.2.2.2 U hU k 0 p hp hk (f.val : PlaneCoord → ℝ) f.mem)).2.symm

theorem rep_isChartSobolev (hk : ChartSobolevPointwiseCondition k 0 p) (f : ChartW U hU k p hp) :
    IsChartSobolev U k p (rep hk f) :=
  ((localChartAnalysis.2.2.2.1 U hU k p hp).2.1 _ _ (rep_ae hk f).symm f.mem).1

theorem chartSobolevNorm_rep (hk : ChartSobolevPointwiseCondition k 0 p) (f : ChartW U hU k p hp) :
    chartSobolevNorm U k p (rep hk f) = ‖f‖ :=
  ((localChartAnalysis.2.2.2.1 U hU k p hp).2.1 _ _ (rep_ae hk f).symm f.mem).2.2.symm

theorem rep_eqOn (hk : ChartSobolevPointwiseCondition k 0 p) (f : ChartW U hU k p hp)
    {F : PlaneCoord → ℝ} (hFc : ContinuousOn F U)
    (hFae : F =ᵐ[volume.restrict U] (f.val : PlaneCoord → ℝ)) :
    EqOn (rep hk f) F U :=
  eqOn_of_ae_eq_of_continuousOn hU (rep_continuousOn hk f) hFc ((rep_ae hk f).trans hFae.symm)

theorem rep_ofFun (hk : ChartSobolevPointwiseCondition k 0 p) {F : PlaneCoord → ℝ}
    (hFc : ContinuousOn F U) (hFs : IsChartSobolev U k p F) :
    EqOn (rep hk (ChartW.ofFun (hU := hU) (hp := hp) F hFs)) F U :=
  rep_eqOn hk _ hFc (ChartW.coeFn_ofFun F hFs).symm

theorem ext_rep (hk : ChartSobolevPointwiseCondition k 0 p) {f g : ChartW U hU k p hp}
    (h : EqOn (rep hk f) (rep hk g) U) : f = g := by
  ext1
  refine AEEqFun.ext ?_
  have hfg : rep hk f =ᵐ[volume.restrict U] rep hk g := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact h hy
  exact ((rep_ae hk f).symm.trans hfg).trans (rep_ae hk g)

theorem rep_zero (hk : ChartSobolevPointwiseCondition k 0 p) {y : PlaneCoord} (hy : y ∈ U) :
    rep hk (0 : ChartW U hU k p hp) y = 0 :=
  rep_eqOn hk 0 continuousOn_const
    (AEEqFun.coeFn_zero (α := PlaneCoord) (β := ℝ) (μ := volume.restrict U)).symm hy

theorem rep_add (hk : ChartSobolevPointwiseCondition k 0 p) (f g : ChartW U hU k p hp)
    {y : PlaneCoord} (hy : y ∈ U) :
    rep hk (f + g) y = rep hk f y + rep hk g y := by
  refine rep_eqOn hk (f + g) ((rep_continuousOn hk f).add (rep_continuousOn hk g)) ?_ hy
  exact ((rep_ae hk f).add (rep_ae hk g)).trans (AEEqFun.coeFn_add f.val g.val).symm

theorem rep_smul (hk : ChartSobolevPointwiseCondition k 0 p) (c : ℝ) (f : ChartW U hU k p hp)
    {y : PlaneCoord} (hy : y ∈ U) :
    rep hk (c • f) y = c * rep hk f y := by
  refine rep_eqOn hk (c • f) (continuousOn_const.mul (rep_continuousOn hk f)) ?_ hy
  filter_upwards [rep_ae hk f, AEEqFun.coeFn_smul c f.val] with x h1 h2
  change c * rep hk f x = ((c • f.val : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) x
  rw [h2, Pi.smul_apply, smul_eq_mul, h1]

theorem rep_sub (hk : ChartSobolevPointwiseCondition k 0 p) (f g : ChartW U hU k p hp)
    {y : PlaneCoord} (hy : y ∈ U) :
    rep hk (f - g) y = rep hk f y - rep hk g y := by
  have h1 : f - g = f + (-1 : ℝ) • g := by rw [sub_eq_add_neg, neg_one_smul]
  rw [h1, rep_add hk f _ hy, rep_smul hk (-1 : ℝ) g hy]
  ring

theorem rep_sum {ι : Type*} (hk : ChartSobolevPointwiseCondition k 0 p) (s : Finset ι)
    (f : ι → ChartW U hU k p hp) {y : PlaneCoord} (hy : y ∈ U) :
    rep hk (∑ i ∈ s, f i) y = ∑ i ∈ s, rep hk (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rep_zero hk hy]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rep_add hk _ _ hy, ih]

theorem rep_restrictCLM (hk : ChartSobolevPointwiseCondition k 0 p) {V : Set PlaneCoord}
    (hV : IsOpen V) (hVU : V ⊆ U) (f : ChartW U hU k p hp) {y : PlaneCoord} (hy : y ∈ V) :
    rep hk (ChartW.restrictCLM (hU := hU) (hp := hp) hV hVU f) y = rep hk f y := by
  refine rep_eqOn hk _ ((rep_continuousOn hk f).mono hVU) ?_ hy
  have h1 : rep hk f =ᵐ[volume.restrict V] (f.val : PlaneCoord → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hVU (rep_ae hk f)
  have h2 : ((ChartW.restrictCLM (hU := hU) (hp := hp) hV hVU f).val : PlaneCoord → ℝ)
      =ᵐ[volume.restrict V] (f.val : PlaneCoord → ℝ) := AEEqFun.coeFn_mk _ _
  exact Filter.EventuallyEq.trans h1 h2.symm

theorem norm_restrictCLM_le {V : Set PlaneCoord} (hV : IsOpen V) (hVU : V ⊆ U)
    (f : ChartW U hU k p hp) :
    ‖ChartW.restrictCLM (hU := hU) (k := k) (hp := hp) hV hVU f‖ ≤ ‖f‖ := by
  have h1 : ‖ChartW.restrictCLM (hU := hU) (k := k) (hp := hp) hV hVU‖ ≤ 1 := by
    unfold ChartW.restrictCLM
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖ChartW.restrictCLM (hU := hU) (k := k) (hp := hp) hV hVU f‖
      ≤ ‖ChartW.restrictCLM (hU := hU) (k := k) (hp := hp) hV hVU‖ * ‖f‖ :=
        ContinuousLinearMap.le_opNorm _ f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖f‖ := one_mul _

theorem rep_isChartSobolev_restrict (hk : ChartSobolevPointwiseCondition k 0 p)
    {V : Set PlaneCoord} (hV : IsOpen V) (hVU : V ⊆ U) (f : ChartW U hU k p hp) :
    IsChartSobolev V k p (rep hk f) ∧ chartSobolevNorm V k p (rep hk f) ≤ ‖f‖ := by
  let g := ChartW.restrictCLM (hU := hU) (hp := hp) hV hVU f
  have hae : rep hk g =ᵐ[volume.restrict V] rep hk f := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    exact rep_restrictCLM hk hV hVU f hy
  have hcongr := (localChartAnalysis.2.2.2.1 V hV k p hp).2.1 _ _ hae (rep_isChartSobolev hk g)
  refine ⟨hcongr.1, ?_⟩
  rw [← hcongr.2.2, chartSobolevNorm_rep hk g]
  exact norm_restrictCLM_le hV hVU f

theorem exists_sup_bound (hk : ChartSobolevPointwiseCondition k 0 p) {V : Set PlaneCoord}
    (hV : IsOpen V) (hVU : IsChartRelCompact V U) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ChartW U hU k p hp, ∀ y ∈ closure V, ‖rep hk f y‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hEst⟩ := (localChartAnalysis.2.2.2.1 U hU k p hp).2.2 0 hk V hV hVU
  refine ⟨C, hC, fun f y hy => ?_⟩
  rw [← chartSobolevNorm_rep hk f]
  exact (hEst (rep hk f) (rep_isChartSobolev hk f) (rep_contDiffOn hk f) y hy).1

/-! ### Bilinear multiplication `ChartW U →L[ℝ] ChartW U →L[ℝ] ChartW V` -/

theorem exists_mulCLM (hk : ChartSobolevPointwiseCondition k 0 p) {V : Set PlaneCoord}
    (hV : IsOpen V) (hVU : IsChartRelCompact V U) :
    ∃ B : ChartW U hU k p hp →L[ℝ] ChartW U hU k p hp →L[ℝ] ChartW V hV k p hp,
      ∀ f g : ChartW U hU k p hp, ∀ y ∈ V, rep hk (B f g) y = rep hk f y * rep hk g y := by
  obtain ⟨C, _, hprod⟩ := product_local hU hV hVU k p hp hk
  have hmem : ∀ f g : ChartW U hU k p hp,
      IsChartSobolev V k p (fun y => rep hk f y * rep hk g y) :=
    fun f g => (hprod (rep hk f) (rep hk g) (rep_isChartSobolev hk f) (rep_isChartSobolev hk g)).1
  have hVsubU : V ⊆ U := subset_closure.trans hVU.2
  let M : ChartW U hU k p hp →ₗ[ℝ] ChartW U hU k p hp →ₗ[ℝ] ChartW V hV k p hp :=
    { toFun := fun f =>
        { toFun := fun g => ChartW.ofFun (hU := hV) (hp := hp) (fun y => rep hk f y * rep hk g y) (hmem f g)
          map_add' := fun g₁ g₂ => by
            refine ext_rep hk fun y hy => ?_
            rw [rep_ofFun hk (((rep_continuousOn hk f).mono hVsubU).mul
                ((rep_continuousOn hk (g₁ + g₂)).mono hVsubU)) (hmem f (g₁ + g₂)) hy,
              rep_add hk _ _ hy,
              rep_ofFun hk (((rep_continuousOn hk f).mono hVsubU).mul
                ((rep_continuousOn hk g₁).mono hVsubU)) (hmem f g₁) hy,
              rep_ofFun hk (((rep_continuousOn hk f).mono hVsubU).mul
                ((rep_continuousOn hk g₂).mono hVsubU)) (hmem f g₂) hy]
            dsimp only
            rw [rep_add hk g₁ g₂ (hVsubU hy)]
            ring
          map_smul' := fun c g => by
            refine ext_rep hk fun y hy => ?_
            simp only [RingHom.id_apply]
            rw [rep_ofFun hk (((rep_continuousOn hk f).mono hVsubU).mul
                ((rep_continuousOn hk (c • g)).mono hVsubU)) (hmem f (c • g)) hy,
              rep_smul hk c _ hy,
              rep_ofFun hk (((rep_continuousOn hk f).mono hVsubU).mul
                ((rep_continuousOn hk g).mono hVsubU)) (hmem f g) hy]
            dsimp only
            rw [rep_smul hk c g (hVsubU hy)]
            ring }
      map_add' := fun f₁ f₂ => by
        ext g : 1
        refine ext_rep hk fun y hy => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [rep_ofFun hk (((rep_continuousOn hk (f₁ + f₂)).mono hVsubU).mul
            ((rep_continuousOn hk g).mono hVsubU)) (hmem (f₁ + f₂) g) hy,
          rep_add hk _ _ hy,
          rep_ofFun hk (((rep_continuousOn hk f₁).mono hVsubU).mul
            ((rep_continuousOn hk g).mono hVsubU)) (hmem f₁ g) hy,
          rep_ofFun hk (((rep_continuousOn hk f₂).mono hVsubU).mul
            ((rep_continuousOn hk g).mono hVsubU)) (hmem f₂ g) hy]
        dsimp only
        rw [rep_add hk f₁ f₂ (hVsubU hy)]
        ring
      map_smul' := fun c f => by
        ext g : 1
        refine ext_rep hk fun y hy => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [rep_ofFun hk (((rep_continuousOn hk (c • f)).mono hVsubU).mul
            ((rep_continuousOn hk g).mono hVsubU)) (hmem (c • f) g) hy,
          rep_smul hk c _ hy,
          rep_ofFun hk (((rep_continuousOn hk f).mono hVsubU).mul
            ((rep_continuousOn hk g).mono hVsubU)) (hmem f g) hy]
        dsimp only
        rw [rep_smul hk c f (hVsubU hy)]
        ring }
  refine ⟨M.mkContinuous₂ C fun f g => ?_, fun f g y hy => ?_⟩
  · change ‖ChartW.ofFun (hU := hV) (hp := hp) (fun y => rep hk f y * rep hk g y) (hmem f g)‖ ≤
      C * ‖f‖ * ‖g‖
    rw [ChartW.norm_ofFun, ← chartSobolevNorm_rep hk f, ← chartSobolevNorm_rep hk g]
    exact (hprod (rep hk f) (rep hk g) (rep_isChartSobolev hk f) (rep_isChartSobolev hk g)).2
  · change rep hk (ChartW.ofFun (hU := hV) (hp := hp) (fun y => rep hk f y * rep hk g y) (hmem f g)) y = _
    exact rep_ofFun hk (((rep_continuousOn hk f).mono hVsubU).mul
      ((rep_continuousOn hk g).mono hVsubU)) (hmem f g) hy

end Rep

/-! ### Local Nemytskii operator and its smoothness -/

section Nemytskii

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {U U₀ : Set PlaneCoord} {hU : IsOpen U}
variable {k : ℕ} {p : ℝ≥0∞} {hp : IsSobolevExponent p}
variable (hk : ChartSobolevPointwiseCondition k 0 p)

/-- The open set of `κ`-tuples of `ChartW U` functions whose continuous representatives on
`closure U₀` take values in `Ω`. -/
def valSet (U₀ : Set PlaneCoord) (Ω : Set (κ → ℝ)) : Set (κ → ChartW U hU k p hp) :=
  {x | ∀ y ∈ closure U₀, (fun c => rep hk (x c) y) ∈ Ω}

theorem isOpen_valSet (hU₀ : IsOpen U₀) (hU₀U : IsChartRelCompact U₀ U)
    {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) :
    IsOpen (valSet (U := U) (hU := hU) (hp := hp) hk U₀ Ω) := by
  obtain ⟨C, hC, hsup⟩ := exists_sup_bound (hU := hU) (hp := hp) hk hU₀ hU₀U
  rw [Metric.isOpen_iff]
  intro x hx
  have hcont : ContinuousOn (fun y c => rep hk (x c) y) (closure U₀) :=
    continuousOn_pi.mpr fun c => (rep_continuousOn hk (x c)).mono hU₀U.2
  have hK : IsCompact ((fun y c => rep hk (x c) y) '' closure U₀) := hU₀U.1.image_of_continuousOn hcont
  have hKΩ : (fun y c => rep hk (x c) y) '' closure U₀ ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact hx y hy
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  refine ⟨δ / C, div_pos hδ hC, fun x' hx' y hy => ?_⟩
  refine hδΩ (mem_thickening_iff.mpr ⟨fun c => rep hk (x c) y, ⟨y, hy, rfl⟩, ?_⟩)
  rw [dist_eq_norm]
  have hlt : ‖x' - x‖ < δ / C := by simpa [Metric.mem_ball, dist_eq_norm] using hx'
  have hle : ‖(fun c => rep hk (x' c) y) - (fun c => rep hk (x c) y)‖ ≤ C * ‖x' - x‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (norm_nonneg _))).mpr fun c => ?_
    change ‖rep hk (x' c) y - rep hk (x c) y‖ ≤ C * ‖x' - x‖
    rw [← rep_sub hk (x' c) (x c) (hU₀U.2 hy)]
    exact (hsup (x' c - x c) y hy).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x' - x) c) hC.le)
  exact hle.trans_lt ((mul_lt_mul_of_pos_left hlt hC).trans_eq (mul_div_cancel₀ δ hC.ne'))

open Classical in
/-- The local Nemytskii operator from `κ → ChartW U` into `ChartW V`. -/
def localNem {V : Set PlaneCoord} (hV : IsOpen V) (Φ : (κ → ℝ) → ℝ)
    (x : κ → ChartW U hU k p hp) : ChartW V hV k p hp :=
  if h : IsChartSobolev V k p (fun y => Φ (fun c => rep hk (x c) y)) then
    ChartW.ofFun (hU := hV) (hp := hp) (fun y => Φ (fun c => rep hk (x c) y)) h
  else 0

theorem localNem_mem (hU₀ : IsOpen U₀) (hU₀U : IsChartRelCompact U₀ U) {V : Set PlaneCoord}
    (hV : IsOpen V) (hVU₀ : IsChartRelCompact V U₀) {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω)
    {Φ : (κ → ℝ) → ℝ} (hΦ : ContDiffOn ℝ k Φ Ω)
    {x : κ → ChartW U hU k p hp} (hx : x ∈ valSet (U := U) (hU := hU) (hp := hp) hk U₀ Ω) :
    IsChartSobolev V k p (fun y => Φ (fun c => rep hk (x c) y)) := by
  have hcont : ContinuousOn (fun y c => rep hk (x c) y) (closure U₀) :=
    continuousOn_pi.mpr fun c => (rep_continuousOn hk (x c)).mono hU₀U.2
  have hK : IsCompact ((fun y c => rep hk (x c) y) '' closure U₀) := hU₀U.1.image_of_continuousOn hcont
  have hKΩ : (fun y c => rep hk (x c) y) '' closure U₀ ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩; exact hx y hy
  have hQ : IsCompact (closure U₀ ×ˢ ((fun y c => rep hk (x c) y) '' closure U₀)) :=
    hU₀U.1.prod hK
  have hQΩ : closure U₀ ×ˢ ((fun y c => rep hk (x c) y) '' closure U₀) ⊆ Set.univ ×ˢ Ω :=
    Set.prod_mono (subset_univ _) hKΩ
  have hΦ' : ContDiffOn ℝ k (fun q : PlaneCoord × (κ → ℝ) => Φ q.2) (Set.univ ×ˢ Ω) :=
    hΦ.comp contDiffOn_snd (fun _ hq => hq.2)
  obtain ⟨C, hC⟩ := comp_bound_finite U₀ V hU₀ hV hVU₀ κ (Set.univ ×ˢ Ω) (isOpen_univ.prod hΩ)
    k (fun q => Φ q.2) hΦ' _ hQ hQΩ p hp hk ‖x‖
  refine (hC (fun y c => rep hk (x c) y) (hcont.mono subset_closure)
    (fun y hy => ⟨subset_closure hy, ⟨y, subset_closure hy, rfl⟩⟩)
    (fun c => (rep_isChartSobolev_restrict hk hU₀ (subset_closure.trans hU₀U.2) (x c)).1)
    (fun c => (rep_isChartSobolev_restrict hk hU₀ (subset_closure.trans hU₀U.2) (x c)).2.trans
      (norm_le_pi_norm x c))).1

theorem rep_localNem (hU₀ : IsOpen U₀) (hU₀U : IsChartRelCompact U₀ U) {V : Set PlaneCoord}
    (hV : IsOpen V) (hVU₀ : IsChartRelCompact V U₀) {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω)
    {Φ : (κ → ℝ) → ℝ} (hΦ : ContDiffOn ℝ k Φ Ω)
    {x : κ → ChartW U hU k p hp} (hx : x ∈ valSet (U := U) (hU := hU) (hp := hp) hk U₀ Ω)
    {y : PlaneCoord} (hy : y ∈ V) :
    rep hk (localNem (U := U) (hU := hU) (hp := hp) hk hV Φ x) y = Φ (fun c => rep hk (x c) y) := by
  have hm := localNem_mem hk hU₀ hU₀U hV hVU₀ hΩ hΦ hx
  have heq : localNem (U := U) (hU := hU) (hp := hp) hk hV Φ x =
      ChartW.ofFun (hU := hV) (hp := hp) (fun y => Φ (fun c => rep hk (x c) y)) hm := dif_pos hm
  rw [heq]
  have hVsubU₀ : V ⊆ closure U₀ := subset_closure.trans (hVU₀.2.trans subset_closure)
  have hcont : ContinuousOn (fun y => Φ (fun c => rep hk (x c) y)) V :=
    hΦ.continuousOn.comp
      (continuousOn_pi.mpr fun c => (rep_continuousOn hk (x c)).mono (hVsubU₀.trans hU₀U.2))
      (fun y hy => hx y (hVsubU₀ hy))
  exact rep_ofFun hk hcont hm hy

/-- Scalar partial derivative of `Φ : (κ → ℝ) → ℝ`. -/
def partialD (Φ : (κ → ℝ) → ℝ) (j : κ) (z : κ → ℝ) : ℝ :=
  fderiv ℝ Φ z (Pi.single j 1)

theorem contDiffOn_partialD {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) {Φ : (κ → ℝ) → ℝ} {r : ℕ}
    (hΦ : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) Φ Ω) (j : κ) :
    ContDiffOn ℝ r (partialD Φ j) Ω := by
  have h : ContDiffOn ℝ r (fderiv ℝ Φ) Ω :=
    hΦ.fderiv_of_isOpen hΩ (by exact_mod_cast le_rfl)
  exact h.clm_apply contDiffOn_const

theorem hasFDerivAt_localNem (hU₀ : IsOpen U₀) (hU₀U : IsChartRelCompact U₀ U)
    {V W : Set PlaneCoord} (hV : IsOpen V) (hW : IsOpen W)
    (hVW : IsChartRelCompact V W) (hWU₀ : IsChartRelCompact W U₀)
    (B : ChartW W hW k p hp →L[ℝ] ChartW W hW k p hp →L[ℝ] ChartW V hV k p hp)
    (hB : ∀ f g, ∀ y ∈ V, rep hk (B f g) y = rep hk f y * rep hk g y)
    {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) {Φ : (κ → ℝ) → ℝ}
    (hΦ : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) Φ Ω)
    {x : κ → ChartW U hU k p hp} (hx : x ∈ valSet (U := U) (hU := hU) (hp := hp) hk U₀ Ω) :
    HasFDerivAt (localNem (U := U) (hU := hU) (hp := hp) hk hV Φ)
      (∑ j : κ, (B (localNem (U := U) (hU := hU) (hp := hp) hk hW (partialD Φ j) x)).comp
        ((ChartW.restrictCLM (hU := hU) (hp := hp) hW
          ((subset_closure.trans hWU₀.2).trans (subset_closure.trans hU₀U.2))).comp
          (ContinuousLinearMap.proj j))) x := by
  classical
  have hΦk : ContDiffOn ℝ k Φ Ω := hΦ.of_le (by exact_mod_cast (show k ≤ k + 2 by omega))
  have hWsubU : W ⊆ U := (subset_closure.trans hWU₀.2).trans (subset_closure.trans hU₀U.2)
  have hVsubW : V ⊆ W := subset_closure.trans hVW.2
  have hVsubU₀ : V ⊆ U₀ := hVsubW.trans (subset_closure.trans hWU₀.2)
  have hVsubU : V ⊆ U := hVsubW.trans hWsubU
  have hVU₀ : IsChartRelCompact V U₀ := ⟨hVW.1, hVW.2.trans (subset_closure.trans hWU₀.2)⟩
  -- Choose two intermediate open sets V ⊂⊂ W₁ ⊂⊂ W₂ ⊂⊂ U₀ for the quadratic Taylor remainder
  obtain ⟨W₁, hW₁, hVW₁, hW₁U₀⟩ := exists_relCompact_between hU₀ hVU₀
  obtain ⟨W₂, hW₂, hW₁W₂, hW₂U₀⟩ := exists_relCompact_between hU₀ hW₁U₀
  obtain ⟨B₁, hB₁⟩ := exists_mulCLM (hU := hW₂) (hp := hp) hk hW₁ hW₁W₂
  obtain ⟨B₂, hB₂⟩ := exists_mulCLM (hU := hW₁) (hp := hp) hk hV hVW₁
  have hW₁subU : W₁ ⊆ U := (subset_closure.trans hW₁U₀.2).trans (subset_closure.trans hU₀U.2)
  have hW₂subU : W₂ ⊆ U := (subset_closure.trans hW₂U₀.2).trans (subset_closure.trans hU₀U.2)
  -- Sup bound on closure U₀
  obtain ⟨Cs, hCs, hsup⟩ := exists_sup_bound (hU := hU) (hp := hp) hk hU₀ hU₀U
  have hcont : ContinuousOn (fun y c => rep hk (x c) y) (closure U₀) :=
    continuousOn_pi.mpr fun c => (rep_continuousOn hk (x c)).mono hU₀U.2
  have hK : IsCompact ((fun y c => rep hk (x c) y) '' closure U₀) := hU₀U.1.image_of_continuousOn hcont
  have hKΩ : (fun y c => rep hk (x c) y) '' closure U₀ ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩; exact hx y hy
  -- C^{k+2} compactly supported cutoff Φ' : (κ → ℝ) → (Unit → ℝ) agreeing with Φ on thickening δ K
  obtain ⟨Φ', hΦ', hΦ'c, δ, hδ, hδΩ, heq⟩ :=
    exists_cutoff_finite hΩ hK hKΩ (k + 2) (fun z (_ : Unit) => Φ z)
      (contDiffOn_pi.mpr fun _ => hΦ)
  -- Uniform comp_bound_finite for rem Φ' i j on W₂ ⊂⊂ U₀
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set R' : ℝ := max R Cs
  have hR'0 : 0 ≤ R' := hCs.le.trans (le_max_right _ _)
  set M' : ℝ := ‖x‖ + 1
  have hQ : IsCompact (closure U₀ ×ˢ Metric.closedBall (0 : κ ⊕ κ → ℝ) R') :=
    hU₀U.1.prod (isCompact_closedBall 0 R')
  have hWrem : ∀ i j : κ, ∃ C : ℝ, ∀ h : κ → ChartW U hU k p hp, ‖h‖ ≤ 1 →
      IsChartSobolev W₂ k p
        (fun y => rem Φ' i j (fun c => rep hk (x c) y, fun c => rep hk (h c) y) ()) ∧
      chartSobolevNorm W₂ k p
        (fun y => rem Φ' i j (fun c => rep hk (x c) y, fun c => rep hk (h c) y) ()) ≤ C := by
    intro i j
    have hrem_smooth : ContDiff ℝ (k : WithTop ℕ∞) (fun q : PlaneCoord × (κ ⊕ κ → ℝ) =>
        rem Φ' i j (fun c => q.2 (Sum.inl c), fun c => q.2 (Sum.inr c)) ()) := by
      have h1 : ContDiff ℝ (k : WithTop ℕ∞) (rem Φ' i j) := contDiff_rem_finite hΦ' hΦ'c i j
      have h2 : ContDiff ℝ (k : WithTop ℕ∞) (fun q : PlaneCoord × (κ ⊕ κ → ℝ) =>
          (fun c => q.2 (Sum.inl c), fun c => q.2 (Sum.inr c))) :=
        (contDiff_pi.mpr fun c => (contDiff_apply ℝ ℝ (Sum.inl c)).comp contDiff_snd).prod
          (contDiff_pi.mpr fun c => (contDiff_apply ℝ ℝ (Sum.inr c)).comp contDiff_snd)
      exact (contDiff_apply ℝ ℝ ()).comp (h1.comp h2)
    obtain ⟨C, hC⟩ := comp_bound_finite U₀ W₂ hU₀ hW₂ hW₂U₀ (κ ⊕ κ) Set.univ isOpen_univ
      k (fun q => rem Φ' i j (fun c => q.2 (Sum.inl c), fun c => q.2 (Sum.inr c)) ())
      hrem_smooth.contDiffOn
      _ hQ (subset_univ _) p hp hk M'
    refine ⟨C, fun h hh1 => ?_⟩
    let z : PlaneCoord → (κ ⊕ κ → ℝ) := fun y s =>
      match s with
      | Sum.inl c => rep hk (x c) y
      | Sum.inr c => rep hk (h c) y
    refine hC z ?_ ?_ ?_ ?_
    · refine continuousOn_pi.mpr fun s => ?_
      cases s with
      | inl c => exact (rep_continuousOn hk (x c)).mono (subset_closure.trans hU₀U.2)
      | inr c => exact (rep_continuousOn hk (h c)).mono (subset_closure.trans hU₀U.2)
    · intro y hy
      refine ⟨subset_closure hy, mem_closedBall_zero_iff.mpr ?_⟩
      refine (pi_norm_le_iff_of_nonneg hR'0).mpr fun s => ?_
      cases s with
      | inl c =>
        have hmemK : (fun c => rep hk (x c) y) ∈ (fun y c => rep hk (x c) y) '' closure U₀ :=
          ⟨y, subset_closure hy, rfl⟩
        exact (norm_le_pi_norm (fun c => rep hk (x c) y) c).trans
          ((mem_closedBall_zero_iff.mp (hR hmemK)).trans (le_max_left _ _))
      | inr c =>
        calc ‖rep hk (h c) y‖ ≤ Cs * ‖h c‖ := hsup (h c) y (subset_closure hy)
          _ ≤ Cs * ‖h‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm h c) hCs.le
          _ ≤ Cs * 1 := mul_le_mul_of_nonneg_left hh1 hCs.le
          _ = Cs := mul_one _
          _ ≤ R' := le_max_right _ _
    · intro s
      cases s with
      | inl c => exact (rep_isChartSobolev_restrict hk hU₀ (subset_closure.trans hU₀U.2) (x c)).1
      | inr c => exact (rep_isChartSobolev_restrict hk hU₀ (subset_closure.trans hU₀U.2) (h c)).1
    · intro s
      cases s with
      | inl c =>
        calc chartSobolevNorm U₀ k p (fun y => rep hk (x c) y)
            ≤ ‖x c‖ := (rep_isChartSobolev_restrict hk hU₀ (subset_closure.trans hU₀U.2) (x c)).2
          _ ≤ ‖x‖ := norm_le_pi_norm x c
          _ ≤ M' := by dsimp [M']; linarith
      | inr c =>
        calc chartSobolevNorm U₀ k p (fun y => rep hk (h c) y)
            ≤ ‖h c‖ := (rep_isChartSobolev_restrict hk hU₀ (subset_closure.trans hU₀U.2) (h c)).2
          _ ≤ ‖h‖ := norm_le_pi_norm h c
          _ ≤ 1 := hh1
          _ ≤ M' := by dsimp [M']; linarith [norm_nonneg x]
  choose CW hCW using hWrem
  set Cq : ℝ := ∑ i : κ, ∑ j : κ, ‖B₂‖ * (‖B₁‖ * |CW i j|) with hCq
  have hbound : ∀ h : κ → ChartW U hU k p hp, ‖h‖ < min 1 (δ / Cs) →
      ‖localNem (U := U) (hU := hU) (hp := hp) hk hV Φ (x + h) -
        localNem (U := U) (hU := hU) (hp := hp) hk hV Φ x -
        (∑ j : κ, (B (localNem (U := U) (hU := hU) (hp := hp) hk hW (partialD Φ j) x)).comp
          ((ChartW.restrictCLM (hU := hU) (hp := hp) hW hWsubU).comp
            (ContinuousLinearMap.proj j))) h‖ ≤ Cq * ‖h‖ ^ 2 := by
    intro h hh
    have hh1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
    have hηδ : ∀ y ∈ closure U₀, ‖fun c => rep hk (h c) y‖ < δ := by
      intro y hy
      have hle : ‖fun c => rep hk (h c) y‖ ≤ Cs * ‖h‖ := by
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg hCs.le (norm_nonneg _))).mpr fun c => ?_
        exact (hsup (h c) y hy).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm h c) hCs.le)
      exact hle.trans_lt ((mul_lt_mul_of_pos_left (hh.trans_le (min_le_right _ _)) hCs).trans_eq
        (mul_div_cancel₀ δ hCs.ne'))
    have hmem : ∀ y ∈ closure U₀, (fun c => rep hk (x c) y) + (fun c => rep hk (h c) y) ∈
        thickening δ ((fun y c => rep hk (x c) y) '' closure U₀) := by
      intro y hy
      refine mem_thickening_iff.mpr ⟨fun c => rep hk (x c) y, ⟨y, hy, rfl⟩, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hηδ y hy
    have hxh : x + h ∈ valSet (U := U) (hU := hU) (hp := hp) hk U₀ Ω := by
      intro y hy
      have he : (fun c => rep hk ((x + h) c) y) =
          (fun c => rep hk (x c) y) + (fun c => rep hk (h c) y) := by
        funext c
        exact rep_add hk (x c) (h c) (hU₀U.2 hy)
      rw [he]
      exact hδΩ (hmem y hy)
    let Wrem : κ → κ → ChartW W₂ hW₂ k p hp := fun i j =>
      ChartW.ofFun (hU := hW₂) (hp := hp)
        (fun y => rem Φ' i j (fun c => rep hk (x c) y, fun c => rep hk (h c) y) ())
        (hCW i j h hh1).1
    have hWrem_norm : ∀ i j, ‖Wrem i j‖ ≤ |CW i j| := fun i j => by
      rw [ChartW.norm_ofFun]
      exact (hCW i j h hh1).2.trans (le_abs_self _)
    have hWrem_rep : ∀ i j, ∀ y ∈ W₂,
        rep hk (Wrem i j) y = rem Φ' i j (fun c => rep hk (x c) y, fun c => rep hk (h c) y) () := by
      intro i j y hy
      have hcont_rem : ContinuousOn
          (fun y => rem Φ' i j (fun c => rep hk (x c) y, fun c => rep hk (h c) y) ()) W₂ :=
        (continuous_apply ()).comp_continuousOn
          ((contDiff_rem_finite hΦ' hΦ'c i j).continuous.comp_continuousOn
            ((continuousOn_pi.mpr fun c => (rep_continuousOn hk (x c)).mono hW₂subU).prod
              (continuousOn_pi.mpr fun c => (rep_continuousOn hk (h c)).mono hW₂subU)))
      exact rep_ofFun hk hcont_rem (hCW i j h hh1).1 hy
    let rW₂ : κ → ChartW W₂ hW₂ k p hp := fun i =>
      ChartW.restrictCLM (hU := hU) (hp := hp) hW₂ hW₂subU (h i)
    let rW₁ : κ → ChartW W₁ hW₁ k p hp := fun j =>
      ChartW.restrictCLM (hU := hU) (hp := hp) hW₁ hW₁subU (h j)
    have hrW₂_norm : ∀ i, ‖rW₂ i‖ ≤ ‖h‖ := fun i =>
      (norm_restrictCLM_le hW₂ hW₂subU (h i)).trans (norm_le_pi_norm h i)
    have hrW₁_norm : ∀ j, ‖rW₁ j‖ ≤ ‖h‖ := fun j =>
      (norm_restrictCLM_le hW₁ hW₁subU (h j)).trans (norm_le_pi_norm h j)
    have heqn : localNem (U := U) (hU := hU) (hp := hp) hk hV Φ (x + h) -
        localNem (U := U) (hU := hU) (hp := hp) hk hV Φ x -
        (∑ j : κ, (B (localNem (U := U) (hU := hU) (hp := hp) hk hW (partialD Φ j) x)).comp
          ((ChartW.restrictCLM (hU := hU) (hp := hp) hW hWsubU).comp
            (ContinuousLinearMap.proj j))) h =
        ∑ i : κ, ∑ j : κ, B₂ (B₁ (Wrem i j) (rW₂ i)) (rW₁ j) := by
      refine ext_rep hk fun y hy => ?_
      have hyU₀ : y ∈ closure U₀ := subset_closure (hVsubU₀ hy)
      have hyW₁ : y ∈ W₁ := (subset_closure.trans hVW₁.2) hy
      have hyW₂ : y ∈ W₂ := (subset_closure.trans hW₁W₂.2) hyW₁
      have hin : (fun c => rep hk (x c) y) ∈
          thickening δ ((fun y c => rep hk (x c) y) '' closure U₀) :=
        self_subset_thickening hδ _ ⟨y, hyU₀, rfl⟩
      have hD : fderiv ℝ (fun z => Φ' z ()) (fun c => rep hk (x c) y) =
          fderiv ℝ Φ (fun c => rep hk (x c) y) := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [isOpen_thickening.mem_nhds hin] with z hz
        exact congrFun (heq z hz) ()
      have hD' : fderiv ℝ Φ' (fun c => rep hk (x c) y) (fun c => rep hk (h c) y) () =
          fderiv ℝ Φ (fun c => rep hk (x c) y) (fun c => rep hk (h c) y) := by
        have hcomp : HasFDerivAt (fun z => Φ' z ())
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).comp
              (fderiv ℝ Φ' (fun c => rep hk (x c) y))) (fun c => rep hk (x c) y) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).hasFDerivAt.comp _
            (hΦ'.differentiable (by exact_mod_cast (show 1 ≤ k + 2 by omega)) _).hasFDerivAt
        rw [← hD, hcomp.fderiv]
        rfl
      have hl : rep hk (localNem (U := U) (hU := hU) (hp := hp) hk hV Φ (x + h) -
            localNem (U := U) (hU := hU) (hp := hp) hk hV Φ x -
            (∑ j : κ, (B (localNem (U := U) (hU := hU) (hp := hp) hk hW (partialD Φ j) x)).comp
              ((ChartW.restrictCLM (hU := hU) (hp := hp) hW hWsubU).comp
                (ContinuousLinearMap.proj j))) h) y =
          Φ ((fun c => rep hk (x c) y) + (fun c => rep hk (h c) y)) -
          Φ (fun c => rep hk (x c) y) -
          fderiv ℝ Φ (fun c => rep hk (x c) y) (fun c => rep hk (h c) y) := by
        rw [rep_sub hk _ _ hy, rep_sub hk _ _ hy,
          rep_localNem hk hU₀ hU₀U hV hVU₀ hΩ hΦk hxh hy,
          rep_localNem hk hU₀ hU₀U hV hVU₀ hΩ hΦk hx hy,
          ContinuousLinearMap.sum_apply, rep_sum hk _ _ hy]
        have hadd : (fun c => rep hk ((x + h) c) y) =
            (fun c => rep hk (x c) y) + (fun c => rep hk (h c) y) := by
          funext c; exact rep_add hk (x c) (h c) (hVsubU hy)
        rw [hadd]
        congr 1
        have hv : (fun c => rep hk (h c) y) = ∑ j : κ, rep hk (h j) y • (Pi.single j 1 : κ → ℝ) :=
          (sum_single _).symm
        conv_rhs => arg 2; rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
        have hΦd : ContDiffOn ℝ k (partialD Φ j) Ω :=
          contDiffOn_partialD hΩ (hΦ.of_le (by exact_mod_cast (show k + 1 ≤ k + 2 by omega))) j
        rw [hB _ _ y hy,
          rep_localNem hk hU₀ hU₀U hW hWU₀ hΩ hΦd hx (hVsubW hy),
          rep_restrictCLM hk hW hWsubU (h j) (hVsubW hy),
          ContinuousLinearMap.map_smul, smul_eq_mul, partialD, mul_comm]
      have hr : rep hk (∑ i : κ, ∑ j : κ, B₂ (B₁ (Wrem i j) (rW₂ i)) (rW₁ j)) y =
          ∑ i : κ, ∑ j : κ, (rep hk (h i) y * rep hk (h j) y) *
            rem Φ' i j (fun c => rep hk (x c) y, fun c => rep hk (h c) y) () := by
        rw [rep_sum hk _ _ hy]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rep_sum hk _ _ hy]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB₂ _ _ y hy, hB₁ _ _ y hyW₁, hWrem_rep i j y hyW₂,
          rep_restrictCLM hk hW₂ hW₂subU (h i) hyW₂,
          rep_restrictCLM hk hW₁ hW₁subU (h j) hyW₁]
        ring
      have htay := congrFun (taylor_finite
        (hΦ'.of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega)))
        (fun c => rep hk (x c) y) (fun c => rep hk (h c) y)) ()
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at htay
      rw [hl, hr, ← htay, congrFun (heq _ (hmem y hyU₀)) (), congrFun (heq _ hin) (), hD']
    rw [heqn, hCq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have h1 : ‖B₁ (Wrem i j) (rW₂ i)‖ ≤ ‖B₁‖ * |CW i j| * ‖h‖ :=
      (B₁.le_opNorm₂ (Wrem i j) (rW₂ i)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hWrem_norm i j) (ContinuousLinearMap.opNorm_nonneg _))
          (hrW₂_norm i) (norm_nonneg _)
          (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (abs_nonneg _)))
    calc ‖B₂ (B₁ (Wrem i j) (rW₂ i)) (rW₁ j)‖
        ≤ ‖B₂‖ * ‖B₁ (Wrem i j) (rW₂ i)‖ * ‖rW₁ j‖ := B₂.le_opNorm₂ _ _
      _ ≤ ‖B₂‖ * (‖B₁‖ * |CW i j| * ‖h‖) * ‖h‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (ContinuousLinearMap.opNorm_nonneg _))
            (hrW₁_norm j) (norm_nonneg _)
            (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
              (mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (abs_nonneg _)) (norm_nonneg _)))
      _ = ‖B₂‖ * (‖B₁‖ * |CW i j|) * ‖h‖ ^ 2 := by ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO
    (g := fun h : κ → ChartW U hU k p hp => ‖h‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound Cq ?_
  have hpos : 0 < min 1 (δ / Cs) := lt_min one_pos (div_pos hδ hCs)
  filter_upwards [Metric.ball_mem_nhds (0 : κ → ChartW U hU k p hp) hpos] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hbound h hh

/-- Local Nemytskii smoothness of order `r : ℕ`, requiring only `ContDiffOn ℝ (r + k + 2) Φ Ω`. -/
theorem contDiffOn_localNem (hU₀ : IsOpen U₀) (hU₀U : IsChartRelCompact U₀ U)
    {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) (r : ℕ) :
    ∀ (V : Set PlaneCoord) (hV : IsOpen V) (hVU₀ : IsChartRelCompact V U₀)
      (Φ : (κ → ℝ) → ℝ), ContDiffOn ℝ ((r + k + 2 : ℕ) : WithTop ℕ∞) Φ Ω →
      ContDiffOn ℝ r (localNem (U := U) (hU := hU) (hp := hp) hk hV Φ)
        (valSet (U := U) (hU := hU) (hp := hp) hk U₀ Ω) := by
  have hopen := isOpen_valSet (U := U) (hU := hU) (hp := hp) hk hU₀ hU₀U hΩ
  induction r with
  | zero =>
    intro V hV hVU₀ Φ hΦ
    obtain ⟨W, hW, hVW, hWU₀⟩ := exists_relCompact_between hU₀ hVU₀
    obtain ⟨B, hB⟩ := exists_mulCLM (hU := hW) (hp := hp) hk hV hVW
    have hΦ2 : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) Φ Ω := by simpa using hΦ
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx =>
      (hasFDerivAt_localNem hk hU₀ hU₀U hV hW hVW hWU₀ B hB hΩ hΦ2 hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro V hV hVU₀ Φ hΦ
    obtain ⟨W, hW, hVW, hWU₀⟩ := exists_relCompact_between hU₀ hVU₀
    obtain ⟨B, hB⟩ := exists_mulCLM (hU := hW) (hp := hp) hk hV hVW
    have hWsubU : W ⊆ U := (subset_closure.trans hWU₀.2).trans (subset_closure.trans hU₀U.2)
    have hΦ2 : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) Φ Ω :=
      hΦ.of_le (by exact_mod_cast (show k + 2 ≤ n + 1 + k + 2 by omega))
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
    refine ⟨fun x hx =>
      (hasFDerivAt_localNem hk hU₀ hU₀U hV hW hVW hWU₀ B hB hΩ hΦ2 hx).differentiableAt.differentiableWithinAt,
      fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    let Rj : κ → (κ → ChartW U hU k p hp) →L[ℝ] ChartW W hW k p hp := fun j =>
      (ChartW.restrictCLM (hU := hU) (hp := hp) hW hWsubU).comp (ContinuousLinearMap.proj j)
    let Cj : κ → ChartW W hW k p hp →L[ℝ] ((κ → ChartW U hU k p hp) →L[ℝ] ChartW V hV k p hp) :=
      fun j => ((ContinuousLinearMap.compL ℝ (κ → ChartW U hU k p hp)
        (ChartW W hW k p hp) (ChartW V hV k p hp)).flip (Rj j)).comp B
    have hΦ_succ : ContDiffOn ℝ (((n + k + 2) + 1 : ℕ) : WithTop ℕ∞) Φ Ω :=
      hΦ.of_le (by exact_mod_cast (show n + k + 2 + 1 ≤ n + 1 + k + 2 by omega))
    have hsm : ContDiffOn ℝ n
        (fun x => ∑ j : κ, Cj j (localNem (U := U) (hU := hU) (hp := hp) hk hW (partialD Φ j) x))
        (valSet (U := U) (hU := hU) (hp := hp) hk U₀ Ω) :=
      ContDiffOn.sum fun j _ =>
        (Cj j).contDiff.comp_contDiffOn (ih W hW hWU₀ (partialD Φ j) (contDiffOn_partialD hΩ hΦ_succ j))
    exact hsm.congr fun x hx =>
      (hasFDerivAt_localNem hk hU₀ hU₀U hV hW hVW hWU₀ B hB hΩ hΦ2 hx).fderiv

end Nemytskii

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem
