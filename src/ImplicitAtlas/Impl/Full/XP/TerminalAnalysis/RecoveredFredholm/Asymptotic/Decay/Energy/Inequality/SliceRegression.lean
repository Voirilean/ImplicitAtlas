import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.Slice

/-!
# Regression for the cylinder-slice derivative identities

Machine-checked counterexamples to the former third identity, whose left-hand side was the pure
second angular derivative `t ↦ (∂₀ ∂₀ ξ) !₂[t, s]` instead of the mixed derivative
`t ↦ (∂₁ ∂₀ ξ) !₂[t, s]`, together with direct computations of both mixed derivatives for the
explicit fields `cos (2π t)` and `sin (2π t) · s` on the slice `s = 1`.  The fields satisfy every
hypothesis of `slice_smooth`, and the corrected (Clairaut) form of the third identity is verified
by computation independently of the general proof.
-/

open MeasureTheory Filter Set ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped Topology ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq

/-- Regression field `ξcos (t, s) = cos (2π t)`: smooth, `1`-periodic in `t`, independent of `s`. -/
private def ξcos : PlaneCoord → ℝ := fun x => Real.cos (2 * Real.pi * x 0)

/-- Regression field `ξmix (t, s) = sin (2π t) · s`: smooth and `1`-periodic in `t`, with both mixed
derivatives equal to `2π cos (2π t)` on the slice `s = 1`. -/
private def ξmix : PlaneCoord → ℝ := fun x => Real.sin (2 * Real.pi * x 0) * x 1

private theorem coord0_contDiff : ContDiff ℝ ∞ (fun x : PlaneCoord => x 0) :=
  (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff

private theorem coord1_contDiff : ContDiff ℝ ∞ (fun x : PlaneCoord => x 1) :=
  (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff

private theorem ξcos_contDiff : ContDiff ℝ ∞ ξcos := by
  unfold ξcos
  exact Real.contDiff_cos.comp' (contDiff_const.mul coord0_contDiff)

private theorem ξmix_contDiff : ContDiff ℝ ∞ ξmix := by
  unfold ξmix
  exact (Real.contDiff_sin.comp' (contDiff_const.mul coord0_contDiff)).mul coord1_contDiff

private theorem ξcos_periodic (x : PlaneCoord) : ξcos (x + planeDir 0) = ξcos x := by
  simp [ξcos, planeDir, mul_add, Real.cos_add, Real.cos_two_pi, Real.sin_two_pi]

private theorem ξmix_periodic (x : PlaneCoord) : ξmix (x + planeDir 0) = ξmix x := by
  simp [ξmix, planeDir, mul_add, Real.sin_add, Real.cos_two_pi, Real.sin_two_pi]

private theorem pos_interior_one :
    (1:ℝ) ∈ interior {s : ℝ | !₂[0,s] ∈ cylinderDomain (CylinderRegion.positive 0)} := by
  show (1:ℝ) ∈ interior (Set.Ici (0:ℝ))
  rw [interior_Ici]
  exact Set.mem_Ioi.2 one_pos

/-- Chain rule along the slice for a globally smooth scalar field, in `HasDerivAt` form. -/
private theorem hasDerivAt_slice_zero {ξ : PlaneCoord → ℝ} (hξ : ContDiff ℝ ∞ ξ) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => ξ (!₂[u,s])) (fderiv ℝ ξ (!₂[t,s]) (planeDir 0)) t :=
  (hξ.differentiable (by simp) (!₂[t,s])).hasFDerivAt.comp_hasDerivAt t (slice_hasDerivAt_zero t s)

/-- Chain rule across the slice for a globally smooth scalar field, in `HasDerivAt` form. -/
private theorem hasDerivAt_slice_one {ξ : PlaneCoord → ℝ} (hξ : ContDiff ℝ ∞ ξ) (t s : ℝ) :
    HasDerivAt (fun v : ℝ => ξ (!₂[t,v])) (fderiv ℝ ξ (!₂[t,s]) (planeDir 1)) s :=
  (hξ.differentiable (by simp) (!₂[t,s])).hasFDerivAt.comp_hasDerivAt s (slice_hasDerivAt_one t s)

/-- Chain rule along the slice for a directional derivative of a globally smooth scalar field. -/
private theorem hasDerivAt_dir_slice_zero {ξ : PlaneCoord → ℝ} (hξ : ContDiff ℝ ∞ ξ) (k : Fin 2)
    (t s : ℝ) :
    HasDerivAt (fun u : ℝ => fderiv ℝ ξ (!₂[u,s]) (planeDir k))
      (fderiv ℝ (fun x => fderiv ℝ ξ x (planeDir k)) (!₂[t,s]) (planeDir 0)) t := by
  have hcD : ContDiff ℝ ∞ (fderiv ℝ ξ) :=
    contDiffOn_univ.mp (hξ.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp))
  have hd : DifferentiableAt ℝ (fun x => fderiv ℝ ξ x (planeDir k)) (!₂[t,s]) :=
    (hcD.differentiable (by simp) (!₂[t,s])).hasFDerivAt.clm_apply
      (hasFDerivAt_const (planeDir k) (!₂[t,s])) |>.differentiableAt
  exact hd.hasFDerivAt.comp_hasDerivAt t (slice_hasDerivAt_zero t s)

/-- Chain rule across the slice for a directional derivative of a globally smooth scalar field. -/
private theorem hasDerivAt_dir_slice_one {ξ : PlaneCoord → ℝ} (hξ : ContDiff ℝ ∞ ξ) (k : Fin 2)
    (t s : ℝ) :
    HasDerivAt (fun v : ℝ => fderiv ℝ ξ (!₂[t,v]) (planeDir k))
      (fderiv ℝ (fun x => fderiv ℝ ξ x (planeDir k)) (!₂[t,s]) (planeDir 1)) s := by
  have hcD : ContDiff ℝ ∞ (fderiv ℝ ξ) :=
    contDiffOn_univ.mp (hξ.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp))
  have hd : DifferentiableAt ℝ (fun x => fderiv ℝ ξ x (planeDir k)) (!₂[t,s]) :=
    (hcD.differentiable (by simp) (!₂[t,s])).hasFDerivAt.clm_apply
      (hasFDerivAt_const (planeDir k) (!₂[t,s])) |>.differentiableAt
  exact hd.hasFDerivAt.comp_hasDerivAt s (slice_hasDerivAt_one t s)

private theorem ξcos_D0 (t s : ℝ) :
    fderiv ℝ ξcos (!₂[t,s]) (planeDir 0) = -Real.sin (2 * Real.pi * t) * (2 * Real.pi) := by
  have h1d : HasDerivAt (fun u : ℝ => ξcos (!₂[u,s]))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := by
    simpa only [ξcos, Function.comp_def, mul_one] using
      (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t ((hasDerivAt_id t).const_mul (2 * Real.pi))
  exact (hasDerivAt_slice_zero ξcos_contDiff t s).deriv.symm.trans h1d.deriv

private theorem ξcos_D1 (t s : ℝ) : fderiv ℝ ξcos (!₂[t,s]) (planeDir 1) = 0 := by
  have h1d : HasDerivAt (fun v : ℝ => ξcos (!₂[t,v])) 0 s := by
    simpa only [ξcos] using hasDerivAt_const s (Real.cos (2 * Real.pi * t))
  exact (hasDerivAt_slice_one ξcos_contDiff t s).deriv.symm.trans h1d.deriv

private theorem ξmix_D0 (t s : ℝ) :
    fderiv ℝ ξmix (!₂[t,s]) (planeDir 0) = Real.cos (2 * Real.pi * t) * (2 * Real.pi) * s := by
  have h1d : HasDerivAt (fun u : ℝ => ξmix (!₂[u,s]))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi) * s) t := by
    simpa only [ξmix, Function.comp_def, mul_one] using
      ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t ((hasDerivAt_id t).const_mul (2 * Real.pi))).mul_const s
  exact (hasDerivAt_slice_zero ξmix_contDiff t s).deriv.symm.trans h1d.deriv

private theorem ξmix_D1 (t s : ℝ) :
    fderiv ℝ ξmix (!₂[t,s]) (planeDir 1) = Real.sin (2 * Real.pi * t) := by
  have h1d : HasDerivAt (fun v : ℝ => ξmix (!₂[t,v])) (Real.sin (2 * Real.pi * t)) s := by
    simpa only [ξmix, id_eq, mul_one] using (hasDerivAt_id s).const_mul (Real.sin (2 * Real.pi * t))
  exact (hasDerivAt_slice_one ξmix_contDiff t s).deriv.symm.trans h1d.deriv

/-- Both fields satisfy every hypothesis of `slice_smooth` on the half-infinite cylinder
`CylinderRegion.positive 0` with the slice `s = 1`, so they are legitimate instances of the
statement (in particular, counterexamples to the former version of the third identity are genuine). -/
theorem sliceRegression_cos_hypotheses :
    ContDiffOn ℝ ∞ ξcos (interior (cylinderDomain (CylinderRegion.positive 0))) ∧
      (∀ x ∈ cylinderDomain (CylinderRegion.positive 0), ξcos (x + planeDir 0) = ξcos x) ∧
      (1:ℝ) ∈ interior {s : ℝ | !₂[0,s] ∈ cylinderDomain (CylinderRegion.positive 0)} :=
  ⟨ξcos_contDiff.contDiffOn, fun x _ => ξcos_periodic x, pos_interior_one⟩

theorem sliceRegression_mix_hypotheses :
    ContDiffOn ℝ ∞ ξmix (interior (cylinderDomain (CylinderRegion.positive 0))) ∧
      (∀ x ∈ cylinderDomain (CylinderRegion.positive 0), ξmix (x + planeDir 0) = ξmix x) ∧
      (1:ℝ) ∈ interior {s : ℝ | !₂[0,s] ∈ cylinderDomain (CylinderRegion.positive 0)} :=
  ⟨ξmix_contDiff.contDiffOn, fun x _ => ξmix_periodic x, pos_interior_one⟩

/-- For `ξcos`, the former right-hand side `t ↦ (∂₀ ∂₁ ξ) (!₂[t,1])` of the third identity vanishes
identically, because `∂₁ ξcos = 0`. -/
theorem sliceRegression_cos_old_rhs (t : ℝ) :
    fderiv ℝ (fun x => fderiv ℝ ξcos x (planeDir 1)) (!₂[t,1]) (planeDir 0) = 0 := by
  have h1d : HasDerivAt (fun u : ℝ => fderiv ℝ ξcos (!₂[u,1]) (planeDir 1)) 0 t := by
    have hf : (fun u : ℝ => fderiv ℝ ξcos (!₂[u,1]) (planeDir 1)) = fun _ => (0:ℝ) :=
      funext fun u => ξcos_D1 u 1
    rw [hf]
    exact hasDerivAt_const t (0:ℝ)
  exact (hasDerivAt_dir_slice_zero ξcos_contDiff 1 t 1).deriv.symm.trans h1d.deriv

/-- For `ξcos`, the former left-hand side `t ↦ (∂₀ ∂₀ ξ) (!₂[t,1])` of the third identity equals
`-(2π)²` at `t = 0`: it is the pure second angular derivative, not a mixed derivative. -/
theorem sliceRegression_cos_old_lhs :
    deriv (fun t : ℝ => fderiv ℝ ξcos (!₂[t,1]) (planeDir 0)) 0 = -(2 * Real.pi) * (2 * Real.pi) := by
  have hs := (Real.hasDerivAt_sin (2 * Real.pi * 0)).comp 0 ((hasDerivAt_id 0).const_mul (2 * Real.pi))
  have h' : HasDerivAt (fun t : ℝ => -Real.sin (2 * Real.pi * t) * (2 * Real.pi))
      (-(2 * Real.pi) * (2 * Real.pi)) 0 := by
    simpa only [Function.comp_def, mul_zero, Real.cos_zero, one_mul, mul_one] using
      hs.neg.mul_const (2 * Real.pi)
  have h1d : HasDerivAt (fun t : ℝ => fderiv ℝ ξcos (!₂[t,1]) (planeDir 0))
      (-(2 * Real.pi) * (2 * Real.pi)) 0 := by
    simpa only [ξcos_D0] using h'
  exact h1d.deriv

/-- The former third identity `∂₀ (∂₀ ξ) ∘ slice = (∂₀ ∂₁ ξ) ∘ slice` fails for `ξcos`. -/
theorem sliceRegression_cos_old_false :
    ¬ (deriv (fun t : ℝ => fderiv ℝ ξcos (!₂[t,1]) (planeDir 0)) =
        (fun t => fderiv ℝ (fun x => fderiv ℝ ξcos x (planeDir 1)) (!₂[t,1]) (planeDir 0))) := by
  intro h
  have h0 := congrFun h 0
  simp only [sliceRegression_cos_old_lhs, sliceRegression_cos_old_rhs] at h0
  exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    (mul_ne_zero two_ne_zero Real.pi_ne_zero) h0

/-- The corrected third identity holds for `ξcos`: both sides vanish identically. -/
theorem sliceRegression_cos_fixed (t : ℝ) :
    fderiv ℝ (fun x => fderiv ℝ ξcos x (planeDir 0)) (!₂[t,1]) (planeDir 1) = 0 ∧
      fderiv ℝ (fun x => fderiv ℝ ξcos x (planeDir 1)) (!₂[t,1]) (planeDir 0) = 0 := by
  refine ⟨?_, sliceRegression_cos_old_rhs t⟩
  have h1d : HasDerivAt (fun v : ℝ => fderiv ℝ ξcos (!₂[t,v]) (planeDir 0)) 0 1 := by
    have hf : (fun v : ℝ => fderiv ℝ ξcos (!₂[t,v]) (planeDir 0)) =
        fun _ => (-Real.sin (2 * Real.pi * t) * (2 * Real.pi) : ℝ) :=
      funext fun v => ξcos_D0 t v
    rw [hf]
    exact hasDerivAt_const 1 _
  exact (hasDerivAt_dir_slice_one ξcos_contDiff 0 t 1).deriv.symm.trans h1d.deriv

/-- For `ξmix` both mixed derivatives equal `2π cos (2π t)` on the slice `s = 1` (nonzero), so the
corrected third identity is not vacuous. -/
theorem sliceRegression_mix_fixed (t : ℝ) :
    fderiv ℝ (fun x => fderiv ℝ ξmix x (planeDir 0)) (!₂[t,1]) (planeDir 1) =
        Real.cos (2 * Real.pi * t) * (2 * Real.pi) ∧
      fderiv ℝ (fun x => fderiv ℝ ξmix x (planeDir 1)) (!₂[t,1]) (planeDir 0) =
        Real.cos (2 * Real.pi * t) * (2 * Real.pi) := by
  constructor
  · have h1d : HasDerivAt (fun v : ℝ => fderiv ℝ ξmix (!₂[t,v]) (planeDir 0))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) 1 := by
      have hf : (fun v : ℝ => fderiv ℝ ξmix (!₂[t,v]) (planeDir 0)) =
          fun v => Real.cos (2 * Real.pi * t) * (2 * Real.pi) * v :=
        funext fun v => ξmix_D0 t v
      rw [hf]
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id 1).const_mul (Real.cos (2 * Real.pi * t) * (2 * Real.pi))
    exact (hasDerivAt_dir_slice_one ξmix_contDiff 0 t 1).deriv.symm.trans h1d.deriv
  · have h1d : HasDerivAt (fun u : ℝ => fderiv ℝ ξmix (!₂[u,1]) (planeDir 1))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
      have hf : (fun u : ℝ => fderiv ℝ ξmix (!₂[u,1]) (planeDir 1)) =
          fun u => Real.sin (2 * Real.pi * u) :=
        funext fun u => ξmix_D1 u 1
      rw [hf]
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t ((hasDerivAt_id t).const_mul (2 * Real.pi))
    exact (hasDerivAt_dir_slice_zero ξmix_contDiff 1 t 1).deriv.symm.trans h1d.deriv

/-- The former third identity also fails for `ξmix`: its former left-hand side vanishes at `t = 0`
(`∂₀ ∂₀ (sin (2π t) · s) = -(2π)² sin (2π t)`), while its right-hand side equals `2π`. -/
theorem sliceRegression_mix_old_lhs :
    deriv (fun t : ℝ => fderiv ℝ ξmix (!₂[t,1]) (planeDir 0)) 0 = 0 := by
  have h' : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * t) * (2 * Real.pi)) 0 0 := by
    simpa only [Function.comp_def, mul_zero, Real.sin_zero, neg_zero, zero_mul, mul_one] using
      ((Real.hasDerivAt_cos (2 * Real.pi * 0)).comp 0 ((hasDerivAt_id 0).const_mul (2 * Real.pi))).mul_const (2 * Real.pi)
  have h1d : HasDerivAt (fun t : ℝ => fderiv ℝ ξmix (!₂[t,1]) (planeDir 0)) 0 0 := by
    simpa only [ξmix_D0, mul_one] using h'
  exact h1d.deriv

theorem sliceRegression_mix_old_false :
    ¬ (deriv (fun t : ℝ => fderiv ℝ ξmix (!₂[t,1]) (planeDir 0)) =
        (fun t => fderiv ℝ (fun x => fderiv ℝ ξmix x (planeDir 1)) (!₂[t,1]) (planeDir 0))) := by
  intro h
  have h0 := congrFun h 0
  simp only [sliceRegression_mix_old_lhs, (sliceRegression_mix_fixed 0).2] at h0
  simp only [mul_zero, Real.cos_zero, mul_one] at h0
  linarith [Real.pi_pos]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
