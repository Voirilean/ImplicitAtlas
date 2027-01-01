/- DRAFT, not yet type-checked. Central uniqueness: a based direction with vanishing
obstruction coefficient which vanishes on the fixed compact set is zero. The two hypotheses
`hUC` and `hsm` are the statements `UniqueContinuation` and `CentralSmooth w` of the card. -/
import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.PDE
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.VanishingLambda
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula.Frame
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.NeckAux
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Equation

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric Asymptotics
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

/-! ### General facts -/

/-- A function which is locally determined by any germ of zeros vanishes on a connected set
as soon as it vanishes near one point. -/
lemma eqOn_zero_of_local {Y : Type*} [Zero Y] {Ω : Set ℂ} (hΩ : IsPreconnected Ω) (f : ℂ → Y)
    (hloc : ∀ z ∈ Ω, ∃ r > 0, ball z r ⊆ Ω ∧
      ∀ z₁ ∈ ball z r, (∀ᶠ y in 𝓝 z₁, f y = 0) → ∀ y ∈ ball z r, f y = 0)
    {z₁ : ℂ} (h1 : z₁ ∈ Ω) (h0 : ∀ᶠ y in 𝓝 z₁, f y = 0) : ∀ z ∈ Ω, f z = 0 := by
  have hsub : Ω ⊆ {z : ℂ | ∀ᶠ y in 𝓝 z, f y = 0} := by
    refine hΩ.subset_of_closure_inter_subset isOpen_setOf_eventually_nhds ⟨z₁, h1, h0⟩ ?_
    rintro z ⟨hzS, hzΩ⟩
    obtain ⟨r, hr, -, hr0⟩ := hloc z hzΩ
    obtain ⟨y, hyS, hyz⟩ := Metric.mem_closure_iff.1 hzS r hr
    have hyb : y ∈ ball z r := by rwa [mem_ball, dist_comm]
    show ∀ᶠ x in 𝓝 z, f x = 0
    filter_upwards [ball_mem_nhds z hr] with x hx
    exact hr0 y hyb hyS x hx
  intro z hz
  exact (show ∀ᶠ y in 𝓝 z, f y = 0 from hsub hz).self_of_nhds

set_option maxHeartbeats 1600000 in
/-- Unique continuation for the linearized Cauchy-Riemann equation in a target chart. -/
lemma linearized_unique
    (hUC : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (Ω : Set ℂ) (J : ℂ → E →L[ℝ] E) (v : ℂ → E) (C : ℝ), IsOpen Ω → IsPreconnected Ω →
      ContDiffOn ℝ 1 J Ω → (∀ z ∈ Ω, ∀ x, J z (J z x) = -x) → ContDiffOn ℝ 1 v Ω →
      (∀ z ∈ Ω, ‖fderiv ℝ v z 1 + J z (fderiv ℝ v z Complex.I)‖ ≤ C * ‖v z‖) →
      ∀ z₀ ∈ Ω, (∀ᶠ z in 𝓝 z₀, v z = 0) → ∀ z ∈ Ω, v z = 0)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {J : E → E →L[ℝ] E} (hJ : ContDiffOn ℝ ∞ J U)
    (hsq : ∀ y ∈ U, ∀ x, J y (J y x) = -x) {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {u w : ℂ → E}
    (hu : ContDiffOn ℝ ∞ u (ball z₀ r)) (hw : ContDiffOn ℝ ∞ w (ball z₀ r))
    (huU : MapsTo u (ball z₀ r) U)
    (ew : ∀ z ∈ ball z₀ r, fderiv ℝ w z Complex.I = J (u z) (fderiv ℝ w z 1) +
      fderiv ℝ J (u z) (w z) (fderiv ℝ u z 1))
    {z₁ : ℂ} (h1 : z₁ ∈ ball z₀ (r / 2)) (h0 : ∀ᶠ z in 𝓝 z₁, w z = 0) :
    ∀ z ∈ ball z₀ (r / 2), w z = 0 := by
  have hsub : closedBall z₀ (r / 2) ⊆ ball z₀ r := closedBall_subset_ball (by linarith)
  have hΩ : ball z₀ (r / 2) ⊆ ball z₀ r := ball_subset_closedBall.trans hsub
  have hJu : ContDiffOn ℝ ∞ (fun z => J (u z)) (ball z₀ r) := hJ.comp hu huU
  have hDJ : ContDiffOn ℝ ∞ (fderiv ℝ J) U := hJ.fderiv_of_isOpen hU (m := ∞) le_rfl
  have hDu : ContDiffOn ℝ ∞ (fderiv ℝ u) (ball z₀ r) :=
    hu.fderiv_of_isOpen isOpen_ball (m := ∞) le_rfl
  have hDJu : ContDiffOn ℝ ∞ (fun z => fderiv ℝ J (u z)) (ball z₀ r) := hDJ.comp hu huU
  have h1c : ContinuousOn (fun z => ‖J (u z)‖) (closedBall z₀ (r / 2)) := by
    have := (hJu.continuousOn.mono hsub).norm
    exact this
  have h2c : ContinuousOn (fun z => ‖fderiv ℝ J (u z)‖) (closedBall z₀ (r / 2)) :=
    (continuous_norm (E := E →L[ℝ] E →L[ℝ] E)).comp_continuousOn
      (hDJu.continuousOn.mono hsub)
  have h3c : ContinuousOn (fun z => ‖fderiv ℝ u z 1‖) (closedBall z₀ (r / 2)) := by
    have := ((hDu.continuousOn.mono hsub).clm_apply (continuousOn_const (c := (1 : ℂ)))).norm
    exact this
  have hk := h1c.mul (h2c.mul h3c)
  obtain ⟨C, hC⟩ := (isCompact_closedBall z₀ (r / 2)).exists_bound_of_continuousOn hk
  intro z hz
  refine hUC E (ball z₀ (r / 2)) (fun z => J (u z)) w C isOpen_ball
    (convex_ball z₀ (r / 2)).isPreconnected ((hJu.mono hΩ).of_le (WithTop.coe_le_coe.2 le_top))
    (fun z hz x => hsq _ (huU (hΩ hz)) x) ((hw.mono hΩ).of_le (WithTop.coe_le_coe.2 le_top))
    ?_ z₁ h1 h0 z hz
  intro z hz
  have hz' := hΩ hz
  have e : fderiv ℝ w z 1 + J (u z) (fderiv ℝ w z Complex.I) =
      J (u z) (fderiv ℝ J (u z) (w z) (fderiv ℝ u z 1)) := by
    rw [ew z hz', map_add, hsq _ (huU hz')]
    abel
  rw [e]
  have hb : ‖J (u z)‖ * (‖fderiv ℝ J (u z)‖ * ‖fderiv ℝ u z 1‖) ≤ C :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      (hC z (ball_subset_closedBall hz)))
  calc ‖J (u z) (fderiv ℝ J (u z) (w z) (fderiv ℝ u z 1))‖
      ≤ ‖J (u z)‖ * (‖fderiv ℝ J (u z)‖ * ‖w z‖ * ‖fderiv ℝ u z 1‖) :=
        (J (u z)).le_opNorm_of_le ((fderiv ℝ J (u z)).le_opNorm₂ (w z) (fderiv ℝ u z 1))
    _ = (‖J (u z)‖ * (‖fderiv ℝ J (u z)‖ * ‖fderiv ℝ u z 1‖)) * ‖w z‖ := by ring
    _ ≤ C * ‖w z‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-! ### The central fibre -/

variable {I : Context} {g : G I} {w : W g}

lemma zero_mem_Ω' (hg : g.Good) : (0 : g.D.P) ∈ g.D.Ω := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hg.1
  exact h

/-- A field which vanishes at the fixed points vanishes on the whole core. -/
lemma field_core (hg : g.Good) {v : g.Field 0}
    (h : ∀ z : ↥g.fixed, v (g.c.pos 0 z.val.1 z.val.2) = 0) :
    ∀ q ∈ g.c.core 0, v q = 0 := by
  intro q hq
  have h0Ω := zero_mem_Ω' hg
  have hmid : g.c.middle 0 (Real.exp (-1 / 4)) ⊆ g.c.middle 0 1 := by
    rintro q ⟨j, z, ⟨hz, h1, h2⟩, rfl⟩
    have he : Real.exp (-1 / 4) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    exact ⟨j, z, ⟨hz, h1.trans_le he, h2.trans_le he⟩, rfl⟩
  obtain ⟨i, z, hz, rfl⟩ := (hg.2.1.2 0 h0Ω).2.1 (compl_subset_compl.2 hmid hq)
  exact h ⟨(i, z), hz, hq⟩

lemma exp_quarter_lt_two : Real.exp (1 / 4 : ℝ) < 2 := by
  have h34 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    have := Real.add_one_le_exp (-(1 / 4) : ℝ)
    linarith
  have hm : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4)) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [mul_le_mul_of_nonneg_left h34 (Real.exp_pos (1 / 4 : ℝ)).le]

/-- The collar outside the seam lies in the core. -/
lemma endPt_mem_core (hg : g.Good) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (h1 : -1 / 4 < y 1) (h2 : y 1 < 0) : g.c.endPt 0 j b y ∈ g.c.core 0 := by
  have h0Ω := zero_mem_Ω' hg
  have hn := hg.2.2.1.2 0 h0Ω
  have ha : (0 : g.D.P).1 j = 0 := rfl
  have hyw : y ∈ wide ((0 : g.D.P).1 j) := ⟨h1, Or.inl ha⟩
  have hn1 : 1 < ‖disc y‖ := by
    rw [ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.norm_disc]
    exact Real.one_lt_exp_iff.2 (by linarith)
  have hn2 : ‖disc y‖ < 2 := by
    rw [ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.norm_disc]
    exact (Real.exp_lt_exp.2 (by linarith)).trans exp_quarter_lt_two
  rw [Complex.norm_eq_abs] at hn1 hn2
  have hbox : box ((0 : g.D.P).1 j) b y ∈ ann ((0 : g.D.P).1 j) 2 := by
    rw [ha]
    cases b <;> simp [box, ann, hn2]
  have hend := (((hn.2.2 j).2.2.2 b).2 y hyw).1
  show g.c.endPt 0 j b y ∉ g.c.middle 0 1
  intro hmid
  obtain ⟨l, z', hz', hq⟩ := hmid
  have hz2 : z' ∈ ann ((0 : g.D.P).1 l) 2 :=
    ⟨hz'.1, hz'.2.1.trans one_lt_two, hz'.2.2.trans one_lt_two⟩
  have hlj : l = j := by
    by_contra hne
    exact Set.disjoint_left.1 (hn.2.1 l j hne) ⟨z', hz2, hq⟩ ⟨_, hbox, hend.symm⟩
  rw [hlj] at hz' hz2 hq
  have hxy := (hn.2.2 j).2.2.1
  have hzz : z' = box ((0 : g.D.P).1 j) b y := by
    rw [← hxy z' hz2, hq, hend, hxy _ hbox]
  rw [hzz, ha] at hz'
  cases b <;> simp [box, ann] at hz' <;> linarith

/-- The complex coordinate on a half cylinder. -/
def halfCoord : ℂ →L[ℝ] PlaneCoord :=
  Complex.reCLM.smulRight (planeDir 1) +
    ((2 * Real.pi)⁻¹ • Complex.imCLM).smulRight (planeDir 0)

lemma halfCoord_snd (ζ : ℂ) : halfCoord ζ 1 = ζ.re := by
  simp [halfCoord, planeDir]

lemma halfCoord_one : halfCoord 1 = planeDir 1 := by
  simp [halfCoord]

lemma halfCoord_I : halfCoord Complex.I = (2 * Real.pi)⁻¹ • planeDir 0 := by
  simp [halfCoord]

lemma halfCoord_surj (y : PlaneCoord) : halfCoord ⟨y 1, 2 * Real.pi * y 0⟩ = y := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [halfCoord, planeDir, hp] <;> field_simp [Real.pi_ne_zero] <;> ring

/-- A field on the central fibre which satisfies the linearized equation and vanishes on the
core vanishes on each closed half cylinder. -/
lemma field_halfCylinder
    (hUC : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (Ω : Set ℂ) (J : ℂ → E →L[ℝ] E) (v : ℂ → E) (C : ℝ), IsOpen Ω → IsPreconnected Ω →
      ContDiffOn ℝ 1 J Ω → (∀ z ∈ Ω, ∀ x, J z (J z x) = -x) → ContDiffOn ℝ 1 v Ω →
      (∀ z ∈ Ω, ‖fderiv ℝ v z 1 + J z (fderiv ℝ v z Complex.I)‖ ≤ C * ‖v z‖) →
      ∀ z₀ ∈ Ω, (∀ᶠ z in 𝓝 z₀, v z = 0) → ∀ z ∈ Ω, v z = 0)
    (hg : g.Good) (hw : w.Good)
    (hsm : letI := I.J.ac.manifold
      ∀ κ : w.K, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
        (fun z : g.D.Riem 0 => let q := (g.D.norm 0).ν z
          (⟨g.u 0 q, w.fld 0 κ.val q⟩ : I.TX)))
    (κ : w.K) (hcoeff : w.coeff 0 κ.val = 0)
    (hcore : ∀ q ∈ g.c.core 0, w.fld 0 κ.val q = 0)
    (j : Fin g.D.N) (b : Bool) :
    ∀ y : PlaneCoord, -1 / 4 < y 1 → w.fld 0 κ.val (g.c.endPt 0 j b y) = 0 := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have h0Ω := zero_mem_Ω' hg
  have hn := hg.2.2.1.2 0 h0Ω
  have hT := hg.2.2.2.1
  have ha : (0 : g.D.P).1 j = 0 := rfl
  have hcyl := ((hn.2.2 j).2.2.2 b)
  -- the half cylinder in the complex coordinate
  let Ω : Set ℂ := {ζ | -1 / 4 < ζ.re}
  have hΩo : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩc : IsPreconnected Ω :=
    ((convex_Ioi (-1 / 4 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hmem : ∀ ζ ∈ Ω, halfCoord ζ ∈ wide ((0 : g.D.P).1 j) := fun ζ hζ =>
    ⟨by rw [halfCoord_snd]; exact hζ, Or.inl ha⟩
  have hwo : IsOpen (wide ((0 : g.D.P).1 j)) := by
    have e : wide ((0 : g.D.P).1 j) = {y : PlaneCoord | -1 / 4 < y 1} := by
      ext y
      simp [wide, ha]
    rw [e]
    exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  let z : ℂ → g.D.Riem 0 := fun ζ => g.c.cyl 0 j b (halfCoord ζ)
  have hz : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ z Ω :=
    hcyl.1.comp halfCoord.contMDiff.contMDiffOn fun ζ hζ => hmem ζ hζ
  let ξ : ℂ → I.X := fun ζ => g.u 0 ((g.D.norm 0).ν (z ζ))
  let v : ℂ → I.V := fun ζ => w.fld 0 κ.val ((g.D.norm 0).ν (z ζ))
  let σ : ℂ → I.TX := fun ζ => ⟨ξ ζ, v ζ⟩
  have hσ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞ σ Ω := (hsm κ).comp_contMDiffOn hz
  have hξ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ ξ Ω :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, I.V))).comp_contMDiffOn hσ
  have hhol : ∀ ζ ∈ Ω, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ (Complex.I : ℂ)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ (1 : ℂ)) := by
    intro ζ hζ
    have hd : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j b) (halfCoord ζ) :=
      (hcyl.1.contMDiffAt (hwo.mem_nhds (hmem ζ hζ))).mdifferentiableAt (by simp)
    have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ =
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j b) (halfCoord ζ)).comp halfCoord := by
      have := mfderiv_comp ζ hd (halfCoord.mdifferentiableAt (x := ζ))
      rw [halfCoord.mfderiv_eq] at this
      exact this
    have hj := (hcyl.2 _ (hmem ζ hζ)).2.2.2.1
    let d : PlaneCoord →L[ℝ] ℂ :=
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j b) (halfCoord ζ)
    change d (planeDir 0) = (2 * Real.pi) • (Complex.I * d (planeDir 1)) at hj
    have e1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ (1 : ℂ) = d (planeDir 1) := by
      rw [hcomp]
      exact congrArg d halfCoord_one
    have eI : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ (Complex.I : ℂ) = d ((2 * Real.pi)⁻¹ • planeDir 0) := by
      rw [hcomp]
      exact congrArg d halfCoord_I
    have hp : (2 * Real.pi) ≠ 0 := by positivity
    have key : d ((2 * Real.pi)⁻¹ • planeDir 0) = Complex.I * d (planeDir 1) := by
      rw [map_smul, hj, smul_smul, inv_mul_cancel₀ hp, one_smul]
    exact eI.trans (key.trans (congrArg (fun t : ℂ => Complex.I * t) e1.symm))
  -- vanishing near one point
  have hstart : ∀ᶠ ζ in 𝓝 (((-1 / 8 : ℝ)) : ℂ), v ζ = 0 := by
    have hmemI : (((-1 / 8 : ℝ)) : ℂ) ∈ Complex.re ⁻¹' Ioo (-1 / 4 : ℝ) 0 := by
      simp only [mem_preimage, Complex.ofReal_re, mem_Ioo]
      norm_num
    filter_upwards [(isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hmemI] with ζ hζ
    exact hcore _ (endPt_mem_core hg j b (y := halfCoord ζ)
      (by rw [halfCoord_snd]; exact hζ.1) (by rw [halfCoord_snd]; exact hζ.2))
  have hstartΩ : (((-1 / 8 : ℝ)) : ℂ) ∈ Ω := by
    show -1 / 4 < (((-1 / 8 : ℝ)) : ℂ).re
    rw [Complex.ofReal_re]
    norm_num
  -- local unique continuation
  have hloc : ∀ ζ₀ ∈ Ω, ∃ r > 0, ball ζ₀ r ⊆ Ω ∧
      ∀ ζ' ∈ ball ζ₀ r, (∀ᶠ y in 𝓝 ζ', v y = 0) → ∀ y ∈ ball ζ₀ r, v y = 0 := by
    intro ζ₀ hζ₀
    let x₀ : I.X := ξ ζ₀
    let χ : PartialHomeomorph I.X I.V := chartAt I.V x₀
    have hatlas : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, I.V)) x₀
    have hS : IsOpen (Ω ∩ ξ ⁻¹' χ.source) :=
      hξ.continuousOn.isOpen_inter_preimage hΩo χ.open_source
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hS ζ₀ ⟨hζ₀, mem_chart_source I.V x₀⟩
    have hballΩ : ball ζ₀ R ⊆ Ω := fun ζ hζ => (hball hζ).1
    have hbase : ∀ ζ ∈ ball ζ₀ R, ξ ζ ∈ χ.source := fun ζ hζ => (hball hζ).2
    let e := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
    have hebase : ∀ x ∈ χ.source, x ∈ e.baseSet := fun x hx => hx
    let uh : ℂ → I.V := fun ζ => χ (ξ ζ)
    let wh : ℂ → I.V := fun ζ => (e (σ ζ)).2
    have huh : ContDiffOn ℝ ∞ uh (ball ζ₀ R) :=
      contMDiffOn_iff_contDiffOn.1
        ((contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀)).comp (hξ.mono hballΩ)
          fun ζ hζ => hbase ζ hζ)
    have hwh : ContDiffOn ℝ ∞ wh (ball ζ₀ R) := fun ζ hζ =>
      ((e.contMDiffAt_iff (e.mem_source.2 (hebase _ (hbase ζ hζ)))).1
        (hσ.contMDiffAt (hΩo.mem_nhds (hballΩ hζ)))).2.contDiffAt.contDiffWithinAt
    have hzeroTriv : ∀ x ∈ e.baseSet, (e ⟨x, (0 : I.V)⟩).2 = (0 : I.V) :=
      fun x hx => (e.linear ℝ hx).map_zero
    -- the equation in the chart
    let J : I.V → I.V →L[ℝ] I.V := chartJ I.J χ
    have hJ : ContDiffOn ℝ ∞ J χ.target := chartJ_contDiffOn I.J χ hatlas
    have hsq : ∀ y ∈ χ.target, ∀ a, J y (J y a) = -a :=
      fun y hy a => chartJ_sq I.J χ hatlas hy a
    have hut : MapsTo uh (ball ζ₀ R) χ.target := fun ζ hζ => χ.map_source (hbase ζ hζ)
    have ew : ∀ ζ₁ ∈ ball ζ₀ R, fderiv ℝ wh ζ₁ Complex.I =
        J (uh ζ₁) (fderiv ℝ wh ζ₁ 1) + fderiv ℝ J (uh ζ₁) (wh ζ₁) (fderiv ℝ uh ζ₁ 1) := by
      intro ζ₁ h1
      by_cases hneg : ζ₁.re < 0
      · have hre : ∀ᶠ ζ in 𝓝 ζ₁, ζ.re < 0 :=
          (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hneg
        have hwh0 : wh =ᶠ[𝓝 ζ₁] fun _ => 0 := by
          filter_upwards [hre, isOpen_ball.mem_nhds h1] with ζ hζ hζb
          have h14 : -1 / 4 < ζ.re := hballΩ hζb
          have hv0 : v ζ = 0 := hcore _ (endPt_mem_core hg j b (y := halfCoord ζ)
            (by rw [halfCoord_snd]; exact h14) (by rw [halfCoord_snd]; exact hζ))
          show (e ⟨ξ ζ, v ζ⟩).2 = 0
          rw [hv0]
          exact hzeroTriv _ (hebase _ (hbase ζ hζb))
        rw [hwh0.fderiv_eq, hwh0.self_of_nhds]
        simp
      · have h0re : 0 ≤ ζ₁.re := not_lt.1 hneg
        have hreg : ((g.D.norm 0).ν (z ζ₁)).val ∈ g.D.reg :=
          (hcyl.2 _ (hmem ζ₁ (hballΩ h1))).2.1
        have hv : valid ((0 : g.D.P).1 j) (halfCoord ζ₁ 1) := by
          rw [halfCoord_snd]
          exact ⟨h0re, Or.inl ha⟩
        have h := (chart_equation hg hw κ isOpen_ball (hz.mono hballΩ) h1
          (hhol ζ₁ (hballΩ h1)) hreg
          (fun ζ _ => ((hsm κ).contMDiffAt).of_le (WithTop.coe_le_coe.2 le_top)) x₀ hbase
          (M := ℝ) (m := fun _ => 0) (m' := 0) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
          (Φ := fun _ => 0) (O := univ) isOpen_univ contDiffOn_const (mem_univ _)
          (Filter.Eventually.of_forall fun s hx => by
            intro T
            have h0 := lam_pullback_eq_zero_on_valid hg h0Ω j b (y := halfCoord ζ₁) hv
              (w.tuple 0 (s • κ.val)).param (w.pts 0 (s • κ.val)) hx T
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ₁ (1 : ℂ))
            erw [h0, map_zero])).2
        simp only [map_zero, smul_zero, add_zero, fderiv_const_apply,
          ContinuousLinearMap.zero_apply] at h
        exact h
    refine ⟨R / 2, by positivity, (ball_subset_ball (by linarith)).trans hballΩ, ?_⟩
    intro ζ' hζ' h0' y hy
    have hw0 : ∀ᶠ ζ in 𝓝 ζ', wh ζ = 0 := by
      filter_upwards [h0', isOpen_ball.mem_nhds (show ζ' ∈ ball ζ₀ R from ball_subset_ball (by linarith) hζ')] with ζ hζ hζb
      show (e ⟨ξ ζ, v ζ⟩).2 = 0
      rw [hζ]
      exact hzeroTriv _ (hebase _ (hbase ζ hζb))
    have hwhy := linearized_unique hUC χ.open_target hJ hsq hR huh hwh hut ew hζ' hw0 y hy
    have hyR : y ∈ ball ζ₀ R := ball_subset_ball (by linarith) hy
    have hb := hebase _ (hbase y hyR)
    have : (e.continuousLinearEquivAt ℝ (ξ y) hb) (v y) = 0 := hwhy
    exact (e.continuousLinearEquivAt ℝ (ξ y) hb).map_eq_zero_iff.1 this
  -- conclude on the half cylinder
  have hall := eqOn_zero_of_local hΩc v hloc hstartΩ hstart
  intro y hy
  have := hall ⟨y 1, 2 * Real.pi * y 0⟩ (show -1 / 4 < y 1 from hy)
  have e : z ⟨y 1, 2 * Real.pi * y 0⟩ = g.c.cyl 0 j b y := by
    show g.c.cyl 0 j b (halfCoord _) = _
    rw [halfCoord_surj]
  show w.fld 0 κ.val ((g.D.norm 0).ν (g.c.cyl 0 j b y)) = 0
  rw [← e]
  exact this

/-! ### Conclusion -/

theorem centralUnique
    (hUC : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (Ω : Set ℂ) (J : ℂ → E →L[ℝ] E) (v : ℂ → E) (C : ℝ), IsOpen Ω → IsPreconnected Ω →
      ContDiffOn ℝ 1 J Ω → (∀ z ∈ Ω, ∀ x, J z (J z x) = -x) → ContDiffOn ℝ 1 v Ω →
      (∀ z ∈ Ω, ‖fderiv ℝ v z 1 + J z (fderiv ℝ v z Complex.I)‖ ≤ C * ‖v z‖) →
      ∀ z₀ ∈ Ω, (∀ᶠ z in 𝓝 z₀, v z = 0) → ∀ z ∈ Ω, v z = 0)
    (hg : g.Good) (hw : w.Good)
    (hsm : letI := I.J.ac.manifold
      ∀ κ : w.K, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
        (fun z : g.D.Riem 0 => let q := (g.D.norm 0).ν z
          (⟨g.u 0 q, w.fld 0 κ.val q⟩ : I.TX))) :
    ∀ κ : w.K, w.coeff 0 κ.val = 0 →
      (∀ z : ↥g.fixed, w.fld 0 κ.val (g.c.pos 0 z.val.1 z.val.2) = 0) → κ = 0 := by
  intro κ hcoeff hfix
  have h0Ω := zero_mem_Ω' hg
  have hn := hg.2.2.1.2 0 h0Ω
  have hcore := field_core hg hfix
  have hhalf := fun j b => field_halfCylinder hUC hg hw hsm κ hcoeff hcore j b
  have hSp : w.SpacesAt 0 := (hw.2.2.2.2.2.self_of_nhds).1
  have ha : ∀ j, (0 : g.D.P).1 j = 0 := fun _ => rfl
  -- the values at the nodes
  have hnode : ∀ j, w.fld 0 κ.val (g.c.pair 0 j 0) = 0 := by
    intro j
    obtain ⟨-, a, c, -, hcyl, -⟩ := (hSp.2.2.1 κ.val)
    have h := hcyl j
    unfold CylSq at h
    dsimp only at h
    rw [if_pos (ha j)] at h
    obtain ⟨x, -, hx, -, -⟩ := h
    have h1 : PieceKind.bubbleEnd.IsConstant (g.neckField 0 (w.fld 0 κ.val) j true)
        (g.nodeFrame j (w.fld 0 κ.val (g.c.pair 0 j 0))) := by
      have := hx.2.2.1
      simpa only [eq_self_iff_true, if_true] using this
    have h2 : PieceKind.bubbleEnd.IsConstant (g.neckField 0 (w.fld 0 κ.val) j true) 0 := by
      intro ε hε
      refine ⟨1, fun y hy _ => ?_⟩
      have hv : w.fld 0 κ.val (g.c.endPt 0 j true y) = 0 :=
        hhalf j true y (by linarith)
      have e : g.neckField 0 (w.fld 0 κ.val) j true y = 0 := by
        show g.nodeFrame j (g.tube.pt _ (g.node j) (w.fld 0 κ.val (g.c.endPt 0 j true y))) = 0
        rw [hv, map_zero, map_zero]
      rw [e, sub_zero, norm_zero]
      exact hε
    have := isConstant_bubbleEnd_unique h1 h2
    exact (g.nodeFrame j).map_eq_zero_iff.1 this
  -- every point is in the core, at a node, or in a half cylinder
  have hall : ∀ q : g.D.C 0, w.fld 0 κ.val q = 0 := by
    intro q
    by_cases hq : q ∈ g.c.middle 0 1
    · obtain ⟨j, z, hz, rfl⟩ := hq
      have hz0 : z.1 * z.2 = 0 := hz.1.trans (ha j)
      have hz2 : z ∈ ann ((0 : g.D.P).1 j) 2 :=
        ⟨hz.1, hz.2.1.trans one_lt_two, hz.2.2.trans one_lt_two⟩
      have key : ∀ (b : Bool) (t : ℂ), t ≠ 0 → ‖t‖ < 1 → z = (if b then (t, 0) else (0, t)) →
          w.fld 0 κ.val (g.c.pair 0 j z) = 0 := by
        intro b t ht ht1 hzt
        obtain ⟨y, hy1, hyt⟩ := disc_eq_of_ne_zero ht
        have hpos : 0 < y 1 := by
          rw [hy1]
          exact neg_pos.2 (Real.log_neg (norm_pos_iff.2 ht) ht1)
        have hbox : box ((0 : g.D.P).1 j) b y = z := by
          rw [ha j, hzt]
          cases b <;> simp [box, hyt]
        have hyw : y ∈ wide ((0 : g.D.P).1 j) := ⟨by linarith, Or.inl (ha j)⟩
        have hend := (((hn.2.2 j).2.2.2 b).2 y hyw).1
        rw [← hbox, ← hend]
        exact hhalf j b y (by linarith)
      by_cases h1 : z.1 = 0
      · by_cases h2 : z.2 = 0
        · have e : z = 0 := Prod.ext h1 h2
          rw [e]
          exact hnode j
        · exact key false z.2 h2 hz.2.2 (by
            rw [if_neg Bool.false_ne_true]
            exact Prod.ext h1 rfl)
      · have h2 : z.2 = 0 := (mul_eq_zero.1 hz0).resolve_left h1
        exact key true z.1 h1 hz.2.1 (by
          rw [if_pos rfl]
          exact Prod.ext rfl h2)
    · exact hcore q hq
  have hfld : w.fld 0 κ.val = 0 := funext hall
  have hinj := hSp.2.2.2.2.1
  have hκ : κ.val = 0 := by
    apply hinj
    show (w.fld 0 κ.val, w.coeff 0 κ.val) = (w.fld 0 0, w.coeff 0 0)
    rw [hfld, hcoeff, map_zero, map_zero]
  exact Subtype.ext hκ

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
