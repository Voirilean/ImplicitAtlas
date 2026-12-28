import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Cylinder
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular.Basic

/-!
# Constant complex-linear asymptotic end model

For every `d > 0`, equips `V := EuclideanSpace ℝ (Fin (2 * d))` with its standard constant
symplectic form `ω(v, w) = ⟪JmL d v, w⟫`, constant complex structure `J = JmL d`, and quadratic
Hamiltonian `H(x) = -(π / 2) ‖x‖²`. The constant orbit `γ(t) = 0` is non-degenerate with
return map `-id`, asymptotic operator `A = JmL d ∂_t + π · id`, and spectral gap `≥ π > 1`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

open Set Filter MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular
open scoped ContDiff Manifold Topology RealInnerProductSpace

section ConstOrbit

variable (d : ℕ)

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin (2 * d))

/-- `JmL d` is skew-adjoint with respect to the Euclidean inner product. -/
theorem inner_JmL_left (v w : Euc d) : ⟪JmL d v, w⟫ = -⟪v, JmL d w⟫ := by
  have hre : ∀ u z : Cd d, ⟪J0 d u, z⟫ = -⟪u, J0 d z⟫ := by
    intro u z
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, J0_ofLp]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [J0m_mulVec_zero, J0m_mulVec_one, neg_mul, mul_neg, Finset.sum_neg_distrib]
    ring
  have h1 : JmL d v = (reidx d).symm (J0 d (reidx d v)) := Jm_mulVec d v
  have h2 : JmL d w = (reidx d).symm (J0 d (reidx d w)) := Jm_mulVec d w
  rw [h1, h2]
  have hi1 : ⟪(reidx d).symm (J0 d (reidx d v)), w⟫ = ⟪J0 d (reidx d v), reidx d w⟫ := by
    rw [← (reidx d).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have hi2 : ⟪v, (reidx d).symm (J0 d (reidx d w))⟫ = ⟪reidx d v, J0 d (reidx d w)⟫ := by
    rw [← (reidx d).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [hi1, hi2, hre]

theorem inner_JmL_JmL (v w : Euc d) : ⟪JmL d v, JmL d w⟫ = ⟪v, w⟫ := by
  rw [inner_JmL_left, JmL_JmL, inner_neg_right, neg_neg]

/-- Standard constant almost complex structure `JmL d` on `EuclideanSpace ℝ (Fin (2 * d))`. -/
def constACS (d : ℕ) : AlmostComplexStructure 𝓘(ℝ, Euc d) (Euc d) where
  manifold := inferInstance
  finite := inferInstance
  endo _ := JmL d
  sq _ v := JmL_JmL d v
  smooth Y hY := by
    letI : IsManifold 𝓘(ℝ, Euc d) ∞ (Euc d) := inferInstance
    intro x
    have hYx := hY x
    rw [Bundle.contMDiffAt_totalSpace] at hYx ⊢
    refine ⟨contMDiffAt_id, ?_⟩
    have htriv : ∀ (p : Euc d) (v : Euc d),
        ((trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) x ⟨p, v⟩).2 : Euc d) = v := by
      intro p v
      rw [triv_snd (I := 𝓘(ℝ, Euc d)) x (by simp [extChartAt_model_space_eq_id])]
      have hid : (extChartAt 𝓘(ℝ, Euc d) x : Euc d → Euc d) = id := by
        funext z; simp [extChartAt_model_space_eq_id]
      rw [hid, mfderiv_id]
      rfl
    refine ((JmL d).contDiff.contMDiff.contMDiffAt.comp x hYx.2).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    change ((trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) x ⟨z, JmL d (Y z)⟩).2 : Euc d) =
      JmL d ((trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) x ⟨z, Y z⟩).2 : Euc d)
    rw [htriv z (JmL d (Y z)), htriv z (Y z)]

/-- Standard constant symplectic form `ω(v, w) = ⟪JmL d v, w⟫` on `Euc d`. -/
def constOmega (d : ℕ) : LinearMap.BilinForm ℝ (Euc d) :=
  LinearMap.mk₂ ℝ (fun v w => ⟪JmL d v, w⟫)
    (fun v₁ v₂ w => by dsimp only; rw [map_add, inner_add_left])
    (fun r v w => by dsimp only; rw [_root_.map_smul, real_inner_smul_left]; rfl)
    (fun v w₁ w₂ => by dsimp only; rw [inner_add_right])
    (fun r v w => by dsimp only; rw [real_inner_smul_right]; rfl)

def constSymp (d : ℕ) : SymplecticStructure 𝓘(ℝ, Euc d) (Euc d) where
  manifold := inferInstance
  finite := inferInstance
  omega _ := constOmega d
  skew _ v w := by
    let v' : Euc d := v
    let w' : Euc d := w
    show ⟪JmL d v', w'⟫ = -⟪JmL d w', v'⟫
    rw [inner_JmL_left, real_inner_comm]
  nondegenerate _ := by
    intro v hv
    let v' : Euc d := v
    have h0 := hv (JmL d v')
    change ⟪JmL d v', JmL d v'⟫ = 0 at h0
    rw [inner_JmL_JmL, inner_self_eq_zero] at h0
    exact h0
  smooth x v w := by
    have hconst : (fun y : Euc d => chartTwoForm 𝓘(ℝ, Euc d) (Euc d) (fun _ => constOmega d) x y v w) =
        fun _ => ⟪JmL d v, w⟫ := by
      funext y
      dsimp only [chartTwoForm]
      have hsymm : ((extChartAt 𝓘(ℝ, Euc d) x).symm : Euc d → Euc d) = id := by
        funext z; simp [extChartAt_model_space_eq_id]
      have htgt : (extChartAt 𝓘(ℝ, Euc d) x).target = Set.univ := by
        simp [extChartAt_model_space_eq_id]
      rw [hsymm, htgt, mfderivWithin_univ, mfderiv_id]
      rfl
    rw [hconst]
    exact contDiffOn_const
  closed x y _ u v w := by
    have hconst : ∀ a b : Euc d,
        (fun z : Euc d => chartTwoForm 𝓘(ℝ, Euc d) (Euc d) (fun _ => constOmega d) x z a b) =
        fun _ => ⟪JmL d a, b⟫ := by
      intro a b; funext z
      dsimp only [chartTwoForm]
      have hsymm : ((extChartAt 𝓘(ℝ, Euc d) x).symm : Euc d → Euc d) = id := by
        funext p; simp [extChartAt_model_space_eq_id]
      have htgt : (extChartAt 𝓘(ℝ, Euc d) x).target = Set.univ := by
        simp [extChartAt_model_space_eq_id]
      rw [hsymm, htgt, mfderivWithin_univ, mfderiv_id]
      rfl
    unfold extDeriv
    have htgt : (extChartAt 𝓘(ℝ, Euc d) x).target = Set.univ := by
      simp [extChartAt_model_space_eq_id]
    rw [htgt, hconst v w, hconst w u, hconst u v, fderivWithin_univ, fderivWithin_univ,
      fderivWithin_univ, fderiv_const, fderiv_const, fderiv_const]
    simp

theorem constSymp_compatible (d : ℕ) : (constSymp d).IsCompatibleWith (constACS d) := by
  refine ⟨fun _ v hv => ?_, fun _ v w => ?_⟩
  · let v' : Euc d := v
    change 0 < ⟪JmL d v', JmL d v'⟫
    rw [inner_JmL_JmL, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  · let v' : Euc d := v
    let w' : Euc d := w
    change ⟪JmL d (JmL d v'), JmL d w'⟫ = ⟪JmL d v', w'⟫
    rw [inner_JmL_JmL]

/-- Quadratic Hamiltonian `H(t, x) = -(π / 2) ‖x‖²` whose Hamiltonian vector field is `π • JmL d x`. -/
def constHam (d : ℕ) : ℝ → Euc d → ℝ :=
  fun _ x => -(Real.pi / 2) * ‖x‖ ^ 2

theorem constHam_field (d : ℕ) (t : ℝ) (x : Euc d) :
    hamiltonianField (constSymp d) (constHam d t) x = Real.pi • JmL d x := by
  apply sub_eq_zero.mp
  apply (constSymp d).nondegenerate x
  intro w
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hamiltonianField_spec]
  have hderiv : HasFDerivAt (constHam d t)
      ((-(Real.pi / 2)) • ((2 : ℝ) • innerSL ℝ x)) x := by
    have h1 : HasFDerivAt (fun z : Euc d => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      have h := HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)
      convert h using 1
      · funext z; exact (real_inner_self_eq_norm_sq z).symm
      · ext v
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.add_apply, fderivInnerCLM_apply, innerSL_apply,
          id_eq, two_smul, real_inner_comm]
    exact h1.const_mul (-(Real.pi / 2))
  let w' : Euc d := w
  have hmf : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (constHam d t) x w' = -Real.pi * ⟪x, w'⟫ := by
    rw [mfderiv_eq_fderiv, hderiv.fderiv]
    change (-(Real.pi / 2)) * ((2 : ℝ) * ⟪x, w'⟫) = -Real.pi * ⟪x, w'⟫
    ring
  rw [show mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (constHam d t) x w = -Real.pi * ⟪x, w'⟫ from hmf]
  change -Real.pi * ⟪x, w'⟫ = ⟪JmL d (Real.pi • JmL d x), w'⟫
  rw [_root_.map_smul, JmL_JmL, smul_neg, inner_neg_left, real_inner_smul_left]
  ring

/-- Global Hamiltonian flow `flow t x = cos(π t) • x + sin(π t) • JmL d x`. -/
def constFlow (d : ℕ) (t : ℝ) (x : Euc d) : Euc d :=
  Real.cos (Real.pi * t) • x + Real.sin (Real.pi * t) • JmL d x

/-- Constant `OrbitFrame` at the origin `γ(t) = 0`. -/
def constOrbitFrame (d : ℕ) :
    OrbitFrame (constSymp d) (constACS d) (constHam d) (fun _ => (0 : Euc d)) (Euc d) where
  compatible := constSymp_compatible d
  hSmooth := by
    have hf : ContDiff ℝ ∞ (Function.uncurry (constHam d)) := by
      have h : Function.uncurry (constHam d) = fun p : ℝ × Euc d => -(Real.pi / 2) * ⟪p.2, p.2⟫ := by
        funext ⟨t, x⟩
        change -(Real.pi / 2) * ‖x‖ ^ 2 = -(Real.pi / 2) * ⟪x, x⟫
        rw [real_inner_self_eq_norm_sq]
      rw [h]
      exact contDiff_const.mul (contDiff_snd.inner ℝ contDiff_snd)
    intro z
    rw [contMDiffAt_iff]
    exact ⟨hf.continuous.continuousAt, by simpa [extChartAt_prod] using hf.contDiffAt.contDiffWithinAt⟩
  hPeriodic _ := rfl
  periodic _ := rfl
  frame _ := ContinuousLinearEquiv.refl ℝ (Euc d)
  framePeriodic _ _ := rfl
  frameSmooth _ := contMDiff_const
  metric _ v w := by
    let v' : Euc d := v
    let w' : Euc d := w
    change ⟪v', w'⟫ = ⟪JmL d v', JmL d w'⟫
    exact (inner_JmL_JmL d v' w').symm
  flow := constFlow d
  region := Set.univ
  opened := isOpen_univ
  along _ := Set.mem_univ _
  smooth := by
    rw [contMDiffOn_univ]
    have hf : ContDiff ℝ ∞ (Function.uncurry (constFlow d)) := by
      have h : Function.uncurry (constFlow d) = fun p : ℝ × Euc d =>
          Real.cos (Real.pi * p.1) • p.2 + Real.sin (Real.pi * p.1) • JmL d p.2 := rfl
      rw [h]
      exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).smul contDiff_snd).add
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).smul
          ((JmL d).contDiff.comp contDiff_snd))
    intro z
    rw [contMDiffAt_iff]
    exact ⟨hf.continuous.continuousAt, by simpa [extChartAt_prod] using hf.contDiffAt.contDiffWithinAt⟩
  start x _ := by simp [constFlow]
  trajectory t := by simp [constFlow]
  ode t x _ := by
    rw [mfderiv_eq_fderiv, constHam_field]
    have hd : HasDerivAt (fun r : ℝ => constFlow d r x) (Real.pi • JmL d (constFlow d t x)) t := by
      have hc : HasDerivAt (fun r : ℝ => Real.cos (Real.pi * r))
          (-Real.sin (Real.pi * t) * Real.pi) t := by
        have h := (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
        simpa only [Function.comp_def, id_eq, mul_one] using h
      have hs : HasDerivAt (fun r : ℝ => Real.sin (Real.pi * r))
          (Real.cos (Real.pi * t) * Real.pi) t := by
        have h := (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
        simpa only [Function.comp_def, id_eq, mul_one] using h
      have hsum := (hc.smul_const x).add (hs.smul_const (JmL d x))
      convert hsum using 1
      simp only [constFlow, map_add, _root_.map_smul, JmL_JmL, smul_add, smul_neg, smul_smul]
      module
    rw [hd.hasFDerivAt.fderiv]
    change (1 : ℝ) • (Real.pi • JmL d (constFlow d t x)) = _
    rw [one_smul]
  segment _ _ _ _ _ := Set.mem_univ _

theorem constOrbitFrame_transport (d : ℕ) (t : ℝ) (v : Euc d) :
    (constOrbitFrame d).transport t v = constFlow d t v := by
  change mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (constFlow d t) 0 v = constFlow d t v
  let L : Euc d →L[ℝ] Euc d :=
    Real.cos (Real.pi * t) • ContinuousLinearMap.id ℝ (Euc d) + Real.sin (Real.pi * t) • JmL d
  have hL : constFlow d t = L := funext fun x => rfl
  rw [hL, mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
  rfl

theorem constOrbitFrame_transport_bijective (d : ℕ) (t : ℝ) :
    Function.Bijective ((constOrbitFrame d).transport t) := by
  have hlinv : Function.LeftInverse ((constOrbitFrame d).transport (-t))
      ((constOrbitFrame d).transport t) := fun v => by
    rw [constOrbitFrame_transport, constOrbitFrame_transport]
    have h1 := Real.cos_sq_add_sin_sq (Real.pi * t)
    have h2 : Real.cos (Real.pi * t) • (Real.cos (Real.pi * t) • v + Real.sin (Real.pi * t) • JmL d v) +
          -(Real.sin (Real.pi * t) • (Real.cos (Real.pi * t) • JmL d v + Real.sin (Real.pi * t) • -v)) =
        (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) • v := by
      rw [sq, sq, add_smul, smul_add, smul_add, smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, smul_smul]
      module
    simp only [constFlow, mul_neg, Real.cos_neg, Real.sin_neg, map_add, _root_.map_smul, JmL_JmL, neg_smul]
    rw [h2, h1, one_smul]
  have hrinv : Function.RightInverse ((constOrbitFrame d).transport (-t))
      ((constOrbitFrame d).transport t) := fun v => by
    rw [constOrbitFrame_transport, constOrbitFrame_transport]
    have h1 := Real.cos_sq_add_sin_sq (Real.pi * t)
    have h2 : Real.cos (Real.pi * t) • (Real.cos (Real.pi * t) • v + -(Real.sin (Real.pi * t) • JmL d v)) +
          Real.sin (Real.pi * t) • (Real.cos (Real.pi * t) • JmL d v + -(Real.sin (Real.pi * t) • -v)) =
        (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) • v := by
      rw [sq, sq, add_smul, smul_add, smul_add, smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, smul_smul]
      module
    simp only [constFlow, mul_neg, Real.cos_neg, Real.sin_neg, map_add, map_neg, _root_.map_smul, JmL_JmL, neg_smul]
    rw [h2, h1, one_smul]
  exact ⟨hlinv.injective, hrinv.surjective⟩

theorem constOrbitFrame_nonDegenerate (d : ℕ) : (constOrbitFrame d).nonDegenerate := by
  intro v hv
  rw [constOrbitFrame_transport, constFlow, mul_one, Real.cos_pi, Real.sin_pi,
    neg_one_smul, zero_smul, add_zero] at hv
  have h2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    exact eq_of_sub_eq_zero (by rw [sub_zero]; exact add_eq_zero_iff_eq_neg.mpr hv.symm)
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The constant complex-linear `EndLimit`: `a₁ = (1/2) • 1`, `a₀ = (1/2) • Jm d`, `b = (π / 2) • 1`. -/
def constEndLimit (d : ℕ) : EndLimit (Fin (2 * d)) :=
  endLimit d (fun _ => Real.pi • JmL d) contDiff_const (fun _ => rfl)

theorem constEndLimit_b (d : ℕ) (t : ℝ) :
    (constEndLimit d).b t = (Real.pi / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) := by
  change (-(1 / 2) : ℝ) • (Jm d * matOf (Real.pi • JmL d)) = _
  have hm : matOf (Real.pi • JmL d) = Real.pi • Jm d := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro v
    change eucMulVec (matOf (Real.pi • JmL d)) v = eucMulVec (Real.pi • Jm d) v
    rw [emv_matOf, emv_smul]
    rfl
  rw [hm, Matrix.mul_smul, Jm_sq, smul_neg, smul_neg, neg_smul, neg_neg, smul_smul]
  congr 1
  ring

/-- Builds the constant complex-linear `MainOrbitData` with spectral gap `≥ π > 1 > δ` and
matching `constEndLimit d`. -/
theorem exists_constMainOrbitData (d : ℕ) (hd : 0 < d) :
    ∃ (M : MainOrbitData (Fin (2 * d))),
      Real.pi ≤ M.gap ∧ IsLimitAsymptoticOperator (constEndLimit d) M.A := by
  haveI : Nontrivial (Euc d) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h => ?_⟩⟩
    have h0 := congrArg (fun v : Euc d => v ⟨0, by omega⟩) h
    simp [EuclideanSpace.single_apply] at h0
  let Fr := constOrbitFrame d
  obtain ⟨-, A, hA, hsa, hgap⟩ :=
    spectralClaim 𝓘(ℝ, Euc d) Set.range_id Fr (constOrbitFrame_transport_bijective d)
  obtain ⟨gap, hgap_spec, -⟩ := hgap inferInstance (constOrbitFrame_nonDegenerate d)
  -- Check `IsLimitAsymptoticOperator (constEndLimit d) A`
  have hlim : IsLimitAsymptoticOperator (constEndLimit d) A := by
    intro u z
    rw [← hA.2 u z]
    refine exists_congr fun w => and_congr_right fun _ => Filter.eventually_congr
      (Eventually.of_forall fun t => ?_)
    have hinv : ((constEndLimit d).a₁ t)⁻¹ = (2 : ℝ) • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      show ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)) * ((2 : ℝ) • 1) = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    have hrhs : ∀ x y : Euc d,
        eucMulVec ((constEndLimit d).a₁ t)⁻¹
          (eucMulVec ((constEndLimit d).a₀ t) x + eucMulVec ((constEndLimit d).b t) y) =
          JmL d (x - Real.pi • JmL d y) := by
      intro x y
      rw [hinv, constEndLimit_b]
      change eucMulVec ((2 : ℝ) • 1)
        (eucMulVec ((1 / 2 : ℝ) • Jm d) x + eucMulVec ((Real.pi / 2 : ℝ) • 1) y) =
        JmL d (x - Real.pi • JmL d y)
      rw [emv_smul, emv_one, emv_smul, emv_smul, emv_one, map_sub, _root_.map_smul, JmL_JmL]
      change (2 : ℝ) • ((1 / 2 : ℝ) • JmL d x + (Real.pi / 2 : ℝ) • y) =
        JmL d x - Real.pi • -y
      module
    have hdv : ∀ v, deriv (fun r => (constOrbitFrame d).transport r v) t =
        Real.pi • JmL d ((constOrbitFrame d).transport t v) := by
      intro v
      have hfun : (fun r => (constOrbitFrame d).transport r v) = fun r => constFlow d r v :=
        funext fun r => constOrbitFrame_transport d r v
      rw [hfun]
      have hc : HasDerivAt (fun r : ℝ => Real.cos (Real.pi * r))
          (-Real.sin (Real.pi * t) * Real.pi) t := by
        have h := (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
        simpa only [Function.comp_def, id_eq, mul_one] using h
      have hs : HasDerivAt (fun r : ℝ => Real.sin (Real.pi * r))
          (Real.cos (Real.pi * t) * Real.pi) t := by
        have h := (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
        simpa only [Function.comp_def, id_eq, mul_one] using h
      have hsum := (hc.smul_const v).add (hs.smul_const (JmL d v))
      change deriv (fun x => Real.cos (Real.pi * x) • v + Real.sin (Real.pi * x) • JmL d v) t = _
      rw [hsum.deriv, constOrbitFrame_transport]
      simp only [constFlow, map_add, _root_.map_smul, JmL_JmL, smul_add, smul_neg, smul_smul]
      module
    have hcx : ∀ x : Euc d, Fr.complex t x = JmL d x := fun _ => rfl
    rw [hrhs]
    constructor
    · rintro ⟨v, hv, hz⟩
      dsimp only [Fr] at hv hz
      rw [hz, hcx, hdv, hv]
    · intro hz
      obtain ⟨v, hv⟩ := (constOrbitFrame_transport_bijective d t).2 (u.val t)
      refine ⟨v, hv, ?_⟩
      dsimp only [Fr]
      rw [hz, hcx, hdv, hv]
  -- Show `Real.pi ≤ gap` using `angularModes`!
  have hpi_le : Real.pi ≤ gap := by
    obtain ⟨A_ang, hAng, hspec, -, -⟩ := angularModes (JmL d).toLinearMap (JmL_JmL d)
    have hA_eq : ∀ u : ↥(orbitH1 (Euc d)), A u = (2 * Real.pi) • A_ang u + Real.pi • u.val := by
      intro u
      obtain ⟨w, hw, hzw⟩ := (hAng u (A_ang u)).mp rfl
      refine (hlim u _).mpr ⟨w, hw, ?_⟩
      filter_upwards [hzw, MeasureTheory.Lp.coeFn_add ((2 * Real.pi) • A_ang u) (Real.pi • u.val),
        MeasureTheory.Lp.coeFn_smul (2 * Real.pi) (A_ang u),
        MeasureTheory.Lp.coeFn_smul Real.pi u.val] with t ht hadd hsm1 hsm2
      rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, ht]
      have hinv : ((constEndLimit d).a₁ t)⁻¹ = (2 : ℝ) • 1 := by
        refine Matrix.inv_eq_right_inv ?_
        show ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)) * ((2 : ℝ) • 1) = 1
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        norm_num
      rw [hinv, constEndLimit_b]
      change (2 * Real.pi) • ((2 * Real.pi)⁻¹ • JmL d (w t)) + Real.pi • u.val t =
        eucMulVec ((2 : ℝ) • 1)
          (eucMulVec ((1 / 2 : ℝ) • Jm d) (w t) + eucMulVec ((Real.pi / 2 : ℝ) • 1) (u.val t))
      rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul,
        emv_smul, emv_one, emv_smul, emv_smul, emv_one]
      change JmL d (w t) + Real.pi • u.val t =
        (2 : ℝ) • ((1 / 2 : ℝ) • JmL d (w t) + (Real.pi / 2 : ℝ) • u.val t)
      module
    obtain ⟨a, ⟨u, hu, ha⟩, rfl⟩ := hgap_spec.2.1
    have hAng_eig : (a - Real.pi) / (2 * Real.pi) ∈ endEigenvalues (orbitH1 (Euc d)) A_ang := by
      refine ⟨u, hu, ?_⟩
      have h1 : (2 * Real.pi) • A_ang u = (a - Real.pi) • u.val := by
        rw [sub_smul, ← ha, hA_eq u, add_sub_cancel_right]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      calc A_ang u = (2 * Real.pi)⁻¹ • ((2 * Real.pi) • A_ang u) := by
              rw [smul_smul, inv_mul_cancel₀ h2pi, one_smul]
        _ = (2 * Real.pi)⁻¹ • ((a - Real.pi) • u.val) := by rw [h1]
        _ = ((a - Real.pi) / (2 * Real.pi)) • u.val := by
              rw [smul_smul, div_eq_inv_mul]
    rw [hspec] at hAng_eig
    obtain ⟨n, hn⟩ := hAng_eig
    have ha_eq : a = Real.pi * (2 * (n : ℝ) + 1) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have h1 : a - Real.pi = (n : ℝ) * (2 * Real.pi) := (div_eq_iff h2pi).mp hn.symm
      linarith
    dsimp only
    rw [ha_eq, abs_mul, abs_of_pos Real.pi_pos]
    have hodd : (1 : ℝ) ≤ |2 * (n : ℝ) + 1| := by
      have h1 : (1 : ℤ) ≤ |2 * n + 1| := by
        rcases le_or_gt 0 (2 * n + 1) with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      exact_mod_cast h1
    nlinarith [Real.pi_pos]
  exact ⟨{
    ME := Euc d
    MF := Euc d
    MI := 𝓘(ℝ, Euc d)
    MM := Euc d
    sympl := constSymp d
    cplx := constACS d
    ham := constHam d
    orbit := fun _ => 0
    frame := Fr
    A := A
    gap := gap
    isAsymptotic := hA
    selfAdjoint := hsa
    nonDegenerate := constOrbitFrame_nonDegenerate d
    isGap := hgap_spec }, hpi_le, hlim⟩

end ConstOrbit

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
end
