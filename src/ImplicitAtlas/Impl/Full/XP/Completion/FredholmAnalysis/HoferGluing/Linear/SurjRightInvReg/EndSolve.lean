import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.HalfWeight
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.CylZero
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.CompactMul
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted.Estimates
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.ConstOrbitVanish
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.TargetTopo

/-!
# End-localized parametrix for the half-weight conjugated Floer operator

For a smooth, end-constant Floer cylinder `x` and a chosen end `b₀ : Bool`, constructs a bounded
linear operator `P_end : Y →L[ℝ] W` inverting `A + B` on the `b₀`-end, where `A` realizes the
linearized Floer derivative on the doubly-weighted models `(ms, mt)` and `B` is the zeroth-order
commutator multiplier `-(δ/2) * deriv (halfSmooth b₀) (y 1) • antiForm x (jField ξ)`.

Working directly in the EL04 cylindrical tuple spaces `(r.Xs, r.Xt)` of the explicit `cylD`
presentation, the shift `-(δ/2) * sg b₀` from conjugating `endOp` by `exp (-δ * dist)` cancels
`B` identically on the `b₀`-end strip, reducing `A + B` there to the unweighted translation-invariant
end operator `endOp` (equivalently `Dinf L 0`). Solving on the whole cylinder via
`CylZero.cylinder_solve_zero` and proving uniqueness via `ConstOrbitVanish.eq_zero_of_weak_Dinf_zero`
yields exact two-sided end identities:
- `M_{ψ_end}^Y ∘ (A + B) ∘ P_end = M_{χ_end_in}^Y`,
- `P_end ∘ (A + B) ∘ M_{χ_end}^W = M_{χ_end}^W`.
-/

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open Set Filter Topology MeasureTheory Metric Matrix
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange hiding sg pt pt_zero pt_one contDiff_coord
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel hiding strip_eq
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (tsE tsE_apply)
open scoped ENNReal ContDiff Manifold RealInnerProductSpace

/-! ### 1. Smooth axial step cutoffs and weak-equation algebra for `endOp` -/

/-- Smooth axial step function: `0` for `sg b₀ * s ≤ a` and `1` for `a + 1 ≤ sg b₀ * s`. -/
def axialStep (b₀ : Bool) (a s : ℝ) : ℝ :=
  Real.smoothTransition (sg b₀ * s - a)

theorem contDiff_axialStep (b₀ : Bool) (a : ℝ) : ContDiff ℝ ∞ (axialStep b₀ a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem target_rel_ae_eq {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (mt : FloerTargetModel x Y) {y : Y} {η₁ η₂ : FloerForms x.raw}
    (h1 : mt.rel y η₁) (h2 : mt.rel y η₂) : AEEqOnPlane η₁ η₂ := by
  have hdiff := mt.isRealization.rel_add y (-y) η₁ (-η₂) h1
    (by simpa using mt.isRealization.rel_smul (-1) y η₂ h2)
  rw [add_neg_cancel] at hdiff
  have h0 : mt.choice.targetNorm (η₁ + -η₂) = 0 := by
    rw [← mt.isRealization.norm_rep 0 (η₁ + -η₂) hdiff, norm_zero]
  have hmem := mt.isRealization.rep_mem 0 (η₁ + -η₂) hdiff
  have hd0 : ∀ d : Fin 2, ∀ᵐ z : PlaneCoord, (η₁ + -η₂) z (planeDir d) = 0 := fun d => by
    have hal : mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun z => (η₁ + -η₂) z (planeDir d)) = 0 := by
      have hle : mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun z => (η₁ + -η₂) z (planeDir d)) ≤
          mt.choice.targetNorm (η₁ + -η₂) :=
        Finset.single_le_sum (f := fun d' : Fin 2 =>
            mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun z => (η₁ + -η₂) z (planeDir d')))
          (fun _ _ => ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.alongNorm_nonneg _ _ _ _)
          (Finset.mem_univ d)
      exact le_antisymm (hle.trans_eq h0)
        (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.alongNorm_nonneg _ _ _ _)
    exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.ae_zero_of_alongNorm
      mt.choice (x.raw.k - 1)
      (by filter_upwards [hmem.1] with z hz
          change (η₁ + -η₂) (z + planeDir 0) (planeDir d) = (η₁ + -η₂) z (planeDir d)
          rw [hz])
      (hmem.2.2 d).1 (hmem.2.2 d).2 hal
  filter_upwards [hd0 0, hd0 1] with z h0z h1z
  have heq0 : η₁ z (planeDir 0) = η₂ z (planeDir 0) :=
    sub_eq_zero.mp (by
      simpa only [Pi.add_apply, Pi.neg_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.neg_apply, sub_eq_add_neg] using h0z)
  have heq1 : η₁ z (planeDir 1) = η₂ z (planeDir 1) :=
    sub_eq_zero.mp (by
      simpa only [Pi.add_apply, Pi.neg_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.neg_apply, sub_eq_add_neg] using h1z)
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
    ext j; fin_cases j <;> simp [planeDir]
  rw [hv]; simp only [map_add, _root_.map_smul, heq0, heq1]

private theorem source_rel_ae_eq {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ms : FloerSourceModel x W) {w : W} {ξ₁ ξ₂ : FloerAlong x.raw}
    (h1 : ms.rel w ξ₁) (h2 : ms.rel w ξ₂) : AEEqOnPlane ξ₁ ξ₂ := by
  have hdiff := ms.isRealization.rel_add w (-w) ξ₁ (-ξ₂) h1
    (by simpa using ms.isRealization.rel_smul (-1) w ξ₂ h2)
  rw [add_neg_cancel] at hdiff
  have h0 : ms.choice.sourceNorm (ξ₁ + -ξ₂) = 0 := by
    rw [← ms.isRealization.norm_rep 0 (ξ₁ + -ξ₂) hdiff, norm_zero]
  have hmem := ms.isRealization.rep_mem 0 (ξ₁ + -ξ₂) hdiff
  have hd := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.ae_zero_of_alongNorm
    ms.choice x.raw.k hmem.1 hmem.2.1 hmem.2.2 h0
  filter_upwards [hd] with z hz
  exact sub_eq_zero.mp (by simpa only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg] using hz)

theorem axialStep_zero (b₀ : Bool) (a : ℝ) {s : ℝ} (hs : sg b₀ * s ≤ a) :
    axialStep b₀ a s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem axialStep_one (b₀ : Bool) (a : ℝ) {s : ℝ} (hs : a + 1 ≤ sg b₀ * s) :
    axialStep b₀ a s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem axialStep_const_outside (b₀ : Bool) (a : ℝ) :
    ∃ (M c_pos c_neg : ℝ), (∀ s, M ≤ s → axialStep b₀ a s = c_pos) ∧
      (∀ s, s ≤ -M → axialStep b₀ a s = c_neg) := by
  refine ⟨|a| + 2, if b₀ then 1 else 0, if b₀ then 0 else 1, ?_, ?_⟩
  · intro s hs
    have ha1 : a ≤ |a| := le_abs_self a
    have ha2 : -|a| ≤ a := neg_abs_le a
    cases b₀ with
    | true =>
      simp only [↓reduceIte]
      exact axialStep_one true a (by simp [sg]; linarith)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact axialStep_zero false a (by simp [sg]; linarith)
  · intro s hs
    have ha1 : a ≤ |a| := le_abs_self a
    have ha2 : -|a| ≤ a := neg_abs_le a
    cases b₀ with
    | true =>
      simp only [↓reduceIte]
      exact axialStep_zero true a (by simp [sg]; linarith)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact axialStep_one false a (by simp [sg]; linarith)

private theorem axialStep_deriv_bound (b₀ : Bool) (a : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ n, ∀ x : PlaneCoord,
      ‖iteratedFDeriv ℝ m (fun y : PlaneCoord => axialStep b₀ a (y 1)) x‖ ≤ C := by
  let f : PlaneCoord → ℝ := fun y => axialStep b₀ a (y 1)
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_axialStep b₀ a).comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hM : ∃ M : ℝ, 0 < M ∧ ∀ x : PlaneCoord, M < |x 1| →
      ∀ m : ℕ, 1 ≤ m → iteratedFDeriv ℝ m f x = 0 := by
    obtain ⟨M₀, c_pos, c_neg, hpos, hneg⟩ := axialStep_const_outside b₀ a
    refine ⟨max M₀ 0 + 1, by linarith [le_max_right M₀ 0], fun x hx m hm => ?_⟩
    have hM0 : M₀ < |x 1| := lt_of_le_of_lt (by linarith [le_max_left M₀ 0]) hx
    have hev : f =ᶠ[𝓝 x] fun _ => f x := by
      rcases lt_or_gt_of_ne (show x 1 ≠ 0 by
        intro h0
        have hpos0 : (0 : ℝ) < |x 1| := lt_of_le_of_lt (by linarith [le_max_right M₀ 0]) hx
        rw [h0, abs_zero] at hpos0; linarith) with hlt | hgt
      · have hxneg : x 1 < -M₀ := by rw [abs_of_neg hlt] at hM0; linarith
        have ho : IsOpen {y : PlaneCoord | y 1 < -M₀} :=
          isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
        filter_upwards [ho.mem_nhds hxneg] with y hy
        show axialStep b₀ a (y 1) = axialStep b₀ a (x 1)
        rw [hneg _ (le_of_lt hy), hneg _ (le_of_lt hxneg)]
      · have hxpos : M₀ < x 1 := by rw [abs_of_pos hgt] at hM0; linarith
        have ho : IsOpen {y : PlaneCoord | M₀ < y 1} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
        filter_upwards [ho.mem_nhds hxpos] with y hy
        show axialStep b₀ a (y 1) = axialStep b₀ a (x 1)
        rw [hpos _ (le_of_lt hy), hpos _ (le_of_lt hxpos)]
    have hcongr : ∀ (j : ℕ) {z : PlaneCoord} {g : PlaneCoord → ℝ},
        f =ᶠ[𝓝 z] g → iteratedFDeriv ℝ j f z = iteratedFDeriv ℝ j g z := by
      intro j
      induction j with
      | zero => intro z g h; ext v; simp [iteratedFDeriv_zero_apply, h.eq_of_nhds]
      | succ j ih =>
        intro z g h
        rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
        simp only [Function.comp_apply]
        congr 1
        have hev' : iteratedFDeriv ℝ j f =ᶠ[𝓝 z] iteratedFDeriv ℝ j g :=
          h.eventually_nhds.mono fun y hy => ih hy
        exact hev'.fderiv_eq
    rw [hcongr m hev]
    have hm0 : m ≠ 0 := by omega
    rw [iteratedFDeriv_const_of_ne hm0]
    rfl
  obtain ⟨M, hM0, hMzero⟩ := hM
  have hper : ∀ (m : ℕ) (x : PlaneCoord) (t : ℝ),
      iteratedFDeriv ℝ m f (x + t • planeDir 0) = iteratedFDeriv ℝ m f x := by
    intro m x t
    have heq : f = fun y => f (y + t • planeDir 0) := by
      funext y
      show axialStep b₀ a (y 1) = axialStep b₀ a ((y + t • planeDir 0) 1)
      simp [planeDir, EuclideanSpace.single_apply]
    conv_rhs => rw [heq]
    exact (iteratedFDeriv_comp_add_right m (t • planeDir 0) x).symm
  have hper_norm : ∀ (m : ℕ) (x : PlaneCoord),
      ‖iteratedFDeriv ℝ m f x‖ = ‖iteratedFDeriv ℝ m f (pt 0 (x 1))‖ := by
    intro m x
    have hpt : x = pt 0 (x 1) + (x 0) • planeDir 0 := by
      ext i; fin_cases i <;> simp [pt, planeDir, EuclideanSpace.single_apply]
    conv_lhs => rw [hpt, hper m (pt 0 (x 1)) (x 0)]
  have hcm : ∀ m : ℕ, ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ x : PlaneCoord, ‖iteratedFDeriv ℝ m f x‖ ≤ Cm := by
    intro m
    let K : Set PlaneCoord := (fun s : ℝ => pt 0 s) '' Icc (-M) M
    have hKc : IsCompact K :=
      isCompact_Icc.image (continuous_pt.comp (continuous_const.prod_mk continuous_id))
    have hcont : Continuous (fun x => iteratedFDeriv ℝ m f x) :=
      hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 1, by linarith [le_max_right B 1], fun x => ?_⟩
    rw [hper_norm m x]
    by_cases hxm : |x 1| ≤ M
    · have hmem : pt 0 (x 1) ∈ K := ⟨x 1, abs_le.1 hxm, rfl⟩
      exact (hB _ hmem).trans (le_max_left _ _)
    · have hgt : M < |pt 0 (x 1) 1| := by rw [pt_one]; exact not_le.1 hxm
      cases m with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        show |Real.smoothTransition (sg b₀ * pt 0 (x 1) 1 - a)| ≤ max B 1
        have h01 := Real.smoothTransition.nonneg (x := sg b₀ * pt 0 (x 1) 1 - a)
        have h11 := Real.smoothTransition.le_one (x := sg b₀ * pt 0 (x 1) 1 - a)
        rw [abs_of_nonneg h01]
        exact h11.trans (le_max_right _ _)
      | succ m' =>
        rw [hMzero _ hgt (m' + 1) (Nat.succ_le_succ (Nat.zero_le _)), norm_zero]
        linarith [le_max_right B 1]
  choose Cm hCm0 hCm using hcm
  refine ⟨∑ m ∈ Finset.range (n + 1), Cm m, Finset.sum_nonneg fun m _ => hCm0 m, fun m hm x => ?_⟩
  exact (hCm m x).trans (Finset.single_le_sum (fun j _ => hCm0 j) (Finset.mem_range.2 (by omega)))

/-- On any open set `U`, `(endOp d S).WeakEquation U v g` is equivalent to
`(Dinf (endLimit d S hS hSp) 0).WeakEquation U v ((2 : ℝ) • g)`. -/
private theorem endOp_weakEquation_iff_Dinf_on {d : ℕ}
    {S : ℝ → EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d))}
    (hS : ContDiff ℝ ∞ S) (hSp : Function.Periodic S 1)
    {U : Set PlaneCoord}
    {v g : PlaneCoord → (Fin (2 * d) → ℝ)} :
    (endOp d S).WeakEquation U v g ↔
      (Dinf (endLimit d S hS hSp) 0).WeakEquation U v ((2 : ℝ) • g) := by
  let L := endLimit d S hS hSp
  have hP := smoothElliptic_Dinf L 0 (endLimit_det_a₁ hS hSp) (endLimit_elliptic hS hSp)
  have hinv : ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ))⁻¹ = (2 : ℝ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hA : ∀ y dir, (endOp d S).A y dir = (1 / 2 : ℝ) • (Dinf L 0).A y dir := by
    intro y dir
    fin_cases dir
    · ext i j
      simp only [Fin.zero_eta, Fin.isValue]
      rw [Dinf_A_zero]
      unfold ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.M0
      simp only [endOp, L, endLimit, Fin.isValue, Fin.zero_eta,
        show (0 : Fin 2) = 0 from rfl, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
      rw [hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    · ext i j; simp [endOp, Dinf_A_one]
  have hB : ∀ y, (endOp d S).B y = (1 / 2 : ℝ) • (Dinf L 0).B y := by
    intro y; ext i j
    change (-(1 / 2 : ℝ) • (Jm d * matOf (S (y 0)))) i j = (1 / 2 : ℝ) * (N0 L 0 (y 0)) i j
    unfold N0
    simp only [L, endLimit, zero_smul, sub_zero, Matrix.smul_apply, smul_eq_mul]
    rw [hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hadj : ∀ b φ, IsChartTestFunction U φ → ∀ y a,
      (endOp d S).adjointTest b φ y a = (1 / 2 : ℝ) * (Dinf L 0).adjointTest b φ y a := by
    intro b φ hφ y a
    rw [adjointTest_apply, adjointTest_apply]
    have h1 : (endOp d S).B y b a * φ y = (1 / 2 : ℝ) * ((Dinf L 0).B y b a * φ y) := by
      rw [hB y, Matrix.smul_apply, smul_eq_mul]; ring
    have h2 : ∀ dir : Fin 2,
        fderiv ℝ (fun z => (endOp d S).A z dir b a * φ z) y (planeDir dir) =
          (1 / 2 : ℝ) * fderiv ℝ (fun z => (Dinf L 0).A z dir b a * φ z) y (planeDir dir) := by
      intro dir
      have heq : (fun z => (endOp d S).A z dir b a * φ z) =
          fun z => (1 / 2 : ℝ) • ((Dinf L 0).A z dir b a * φ z) := by
        funext z; rw [hA z dir, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      have hdiff : DifferentiableAt ℝ (fun z => (Dinf L 0).A z dir b a * φ z) y :=
        ((((hP.1 dir b a 1).contDiffAt (isOpen_univ.mem_nhds (mem_univ y))).differentiableAt (by norm_num)).mul
          ((hφ.1 1).differentiable (by norm_num) y))
      rw [heq, fderiv_const_smul hdiff, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [h1, Finset.sum_congr rfl fun dir _ => h2 dir, ← Finset.mul_sum, ← mul_sub]
  have hdef : ∀ b φ, IsChartTestFunction U φ →
      (endOp d S).defect U v g b φ = (1 / 2 : ℝ) * (Dinf L 0).defect U v ((2 : ℝ) • g) b φ := by
    intro b φ hφ
    unfold ChartFirstOrder.defect nodeDefectPairing
    have h1 : (∫ x in U, ∑ a, v x a * (endOp d S).adjointTest b φ x a) =
        (1 / 2 : ℝ) * ∫ x in U, ∑ a, v x a * (Dinf L 0).adjointTest b φ x a := by
      rw [← integral_mul_left]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hadj b φ hφ x a]; ring
    have h2 : (∫ x in U, g x b * φ x) =
        (1 / 2 : ℝ) * ∫ x in U, ((2 : ℝ) • g) x b * φ x := by
      rw [← integral_mul_left]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, h2, ← mul_sub]
  have hloc_iff : LocallyIntegrableOn g U volume ↔ LocallyIntegrableOn ((2 : ℝ) • g) U volume := by
    constructor
    · intro hg x hx; obtain ⟨s, hs, hi⟩ := hg x hx; exact ⟨s, hs, hi.smul (2 : ℝ)⟩
    · intro hg x hx
      obtain ⟨s, hs, hi⟩ := hg x hx
      refine ⟨s, hs, (hi.smul (1 / 2 : ℝ)).congr (Eventually.of_forall fun y => ?_)⟩
      simp only [Pi.smul_apply, smul_smul]; norm_num
  constructor
  · rintro ⟨hv, hg, heq⟩
    refine ⟨hv, hloc_iff.1 hg, fun b φ hφ => ?_⟩
    have h := heq b φ hφ
    rw [hdef b φ hφ] at h
    linarith
  · rintro ⟨hv, hg, heq⟩
    refine ⟨hv, hloc_iff.2 hg, fun b φ hφ => ?_⟩
    rw [hdef b φ hφ, heq b φ hφ, mul_zero]

/-- Product rule for `endOp d S` with an exponential axial weight `e(y) = exp (c * y 1 + c₀)`:
`(endOp d S) u = g` on `U` implies `(endOp d S) (e • u) = e • (g + (c / 2) • u)` on `U`. -/
private theorem endOp_weakEquation_mul_exp {d : ℕ}
    {S : ℝ → EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d))}
    (hS : ContDiff ℝ ∞ S) (hSp : Function.Periodic S 1)
    {U : Set PlaneCoord} (hU : IsOpen U) (c c₀ : ℝ)
    {u g : PlaneCoord → (Fin (2 * d) → ℝ)}
    (h : (endOp d S).WeakEquation U u g) :
    (endOp d S).WeakEquation U
      (fun y => Real.exp (c * y 1 + c₀) • u y)
      (fun y => Real.exp (c * y 1 + c₀) • (g y + (c / 2) • u y)) := by
  let e : PlaneCoord → ℝ := fun y => Real.exp (c * y 1 + c₀)
  have he_sm : ContDiff ℝ ∞ e :=
    Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_coord 1)).add contDiff_const)
  have hloc_e : ∀ {f : PlaneCoord → Fin (2 * d) → ℝ}, LocallyIntegrableOn f U volume →
      LocallyIntegrableOn (fun y => e y • f y) U volume := by
    intro f hf x hx
    obtain ⟨s, hs, hint⟩ := hf x hx
    let t : Set PlaneCoord := {y | ‖e y‖ ≤ ‖e x‖ + 1}
    have ht : t ∈ 𝓝 x := he_sm.continuous.continuousAt.norm.eventually (Iic_mem_nhds (lt_add_one _))
    refine ⟨s ∩ t, Filter.inter_mem hs (nhdsWithin_le_nhds ht), ?_⟩
    have hmeas : MeasurableSet t := (isClosed_le he_sm.continuous.norm continuous_const).measurableSet
    have hbdd : ∀ᵐ y ∂volume.restrict (s ∩ t), ‖e y‖ ≤ ‖e x‖ + 1 :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
        ((ae_restrict_mem hmeas).mono fun _ hy => hy)
    exact ((hint.mono_set inter_subset_left).norm.const_mul (‖e x‖ + 1)).mono'
      (he_sm.continuous.aestronglyMeasurable.smul
        (hint.mono_set inter_subset_left).aestronglyMeasurable)
      (hbdd.mono fun y hy => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have hloc1 : LocallyIntegrableOn (fun y => e y • u y) U volume := hloc_e h.1
  have hloc2 : LocallyIntegrableOn (fun y => e y • (g y + (c / 2) • u y)) U volume :=
    hloc_e (h.2.1.add (fun x hx => let ⟨s, hs, hi⟩ := h.1 x hx; ⟨s, hs, hi.smul (c / 2)⟩))
  refine ⟨hloc1, hloc2, fun b φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun y => e y * φ y
  have hψ : IsChartTestFunction U ψ :=
    test_mul hU (fun m => (he_sm.of_le (by exact_mod_cast le_top)).contDiffOn) hφ
  have he_d0 : ∀ y, fderiv ℝ e y (planeDir 0) = 0 := fun y => by
    have hf : HasFDerivAt e (e y • (c • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) y := by
      have h1 : HasFDerivAt (fun z : PlaneCoord => c * z 1 + c₀)
          (c • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) y :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul c).add_const c₀
      exact h1.exp
    rw [hf.fderiv]
    simp [planeDir, EuclideanSpace.single_apply]
  have he_d1 : ∀ y, fderiv ℝ e y (planeDir 1) = c * e y := fun y => by
    have hf : HasFDerivAt e (e y • (c • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) y := by
      have h1 : HasFDerivAt (fun z : PlaneCoord => c * z 1 + c₀)
          (c • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) y :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul c).add_const c₀
      exact h1.exp
    rw [hf.fderiv]
    simp [planeDir, EuclideanSpace.single_apply, mul_comm]
  have hadj : ∀ y a,
      e y * (endOp d S).adjointTest b φ y a =
        (endOp d S).adjointTest b ψ y a +
          (if b = a then (c / 2) * e y * φ y else 0) := by
    intro y a
    rw [adjointTest_apply, adjointTest_apply]
    have hAconst : ∀ dir : Fin 2, ∀ z, (endOp d S).A z dir b a = (endOp d S).A 0 dir b a := by
      intro dir z; fin_cases dir <;> rfl
    have hder_φ : ∀ dir : Fin 2,
        fderiv ℝ (fun z => (endOp d S).A z dir b a * φ z) y (planeDir dir) =
          (endOp d S).A 0 dir b a * fderiv ℝ φ y (planeDir dir) := by
      intro dir
      have heq : (fun z => (endOp d S).A z dir b a * φ z) =
          fun z => (endOp d S).A 0 dir b a • φ z := by
        funext z; rw [hAconst dir z, smul_eq_mul]
      rw [heq, fderiv_const_smul ((hφ.1 1).differentiable (by norm_num) y),
        ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hder_ψ : ∀ dir : Fin 2,
        fderiv ℝ (fun z => (endOp d S).A z dir b a * ψ z) y (planeDir dir) =
          (endOp d S).A 0 dir b a * (fderiv ℝ e y (planeDir dir) * φ y +
            e y * fderiv ℝ φ y (planeDir dir)) := by
      intro dir
      have heq : (fun z => (endOp d S).A z dir b a * ψ z) =
          fun z => (endOp d S).A 0 dir b a • (e z * φ z) := by
        funext z; rw [hAconst dir z, smul_eq_mul]
      have hd_e := (he_sm.differentiable (by simp) y).hasFDerivAt
      have hd_φ := ((hφ.1 1).differentiable (by norm_num) y).hasFDerivAt
      have hd_mul := hd_e.mul hd_φ
      rw [heq, fderiv_const_smul hd_mul.differentiableAt, hd_mul.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
      ring
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hder_φ 0, hder_φ 1, hder_ψ 0, hder_ψ 1,
      he_d0 y, he_d1 y]
    have hA1 : (endOp d S).A 0 1 b a = if b = a then (1 / 2 : ℝ) else 0 := by
      simp [endOp, Matrix.one_apply]
    rw [hA1]
    split_ifs <;> ring
  have hdef := h.2.2 b ψ hψ
  unfold ChartFirstOrder.defect nodeDefectPairing at hdef ⊢
  have hBcont : ∀ a, Continuous (fun y : PlaneCoord => (endOp d S).B y b a) := fun a => by
    have hsm := (endLimit d S hS hSp).smooth_b.2 b a
    exact hsm.continuous.comp (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hadj_int : ∀ {v : PlaneCoord → Fin (2 * d) → ℝ} {η_t : PlaneCoord → ℝ},
      LocallyIntegrableOn v U volume → IsChartTestFunction U η_t →
      IntegrableOn (fun x => ∑ a, v x a * (endOp d S).adjointTest b η_t x a) U volume := by
    intro v η_t hv hη_t
    refine integrable_finset_sum _ fun a _ => ?_
    have hc : Continuous (fun x => (endOp d S).adjointTest b η_t x a) := by
      have heq : (fun x => (endOp d S).adjointTest b η_t x a) =
          fun x => (endOp d S).B x b a * η_t x -
            ((endOp d S).A 0 0 b a * fderiv ℝ η_t x (planeDir 0) +
             (endOp d S).A 0 1 b a * fderiv ℝ η_t x (planeDir 1)) := by
        funext x
        rw [adjointTest_apply, Fin.sum_univ_two]
        congr 1; congr 1
        · have e0 : (fun z => (endOp d S).A z 0 b a * η_t z) = fun z => (endOp d S).A 0 0 b a • η_t z := rfl
          rw [e0, fderiv_const_smul ((hη_t.1 1).differentiable (by norm_num) x)]
          simp [smul_eq_mul]
        · have e1 : (fun z => (endOp d S).A z 1 b a * η_t z) = fun z => (endOp d S).A 0 1 b a • η_t z := rfl
          rw [e1, fderiv_const_smul ((hη_t.1 1).differentiable (by norm_num) x)]
          simp [smul_eq_mul]
      rw [heq]
      have hd : Continuous (fderiv ℝ η_t) := (hη_t.1 1).continuous_fderiv le_rfl
      exact ((hBcont a).mul (hη_t.1 0).continuous).sub
        ((continuous_const.mul (hd.clm_apply continuous_const)).add
         (continuous_const.mul (hd.clm_apply continuous_const)))
    have hsupp_sub : Function.support (fun x => (endOp d S).adjointTest b η_t x a) ⊆ tsupport η_t := by
      intro x hx
      by_contra hn
      have h0 : η_t =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.mp hn
      have h0x : η_t x = 0 := h0.self_of_nhds
      have hz : (endOp d S).adjointTest b η_t x a = 0 := by
        rw [adjointTest_apply]
        have hd0 : ∀ dir : Fin 2, fderiv ℝ (fun z => (endOp d S).A z dir b a * η_t z) x (planeDir dir) = 0 := by
          intro dir
          have hfev : (fun z => (endOp d S).A z dir b a * η_t z) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
            filter_upwards [h0] with z hz; simp [hz]
          rw [hfev.fderiv_eq, fderiv_const_apply]; rfl
        simp [h0x, hd0]
      exact hx hz
    have hsupp : HasCompactSupport (fun x => (endOp d S).adjointTest b η_t x a) :=
      hη_t.2.1.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal hsupp_sub (isClosed_tsupport η_t))
    have htsub : tsupport (fun x => (endOp d S).adjointTest b η_t x a) ⊆ U :=
      (closure_minimal hsupp_sub (isClosed_tsupport η_t)).trans hη_t.2.2
    exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.int_mul_test
      (locInt_apply hU hv a) hc hsupp htsub
  have h1 := hadj_int hloc1 hφ
  have h2 := hφ.integrableOn_mul hU (locInt_apply hU hloc2 b)
  have h3 := hadj_int h.1 hψ
  have h4 := hψ.integrableOn_mul hU (locInt_apply hU h.2.1 b)
  rw [← integral_sub h1 h2]
  rw [← integral_sub h3 h4] at hdef
  rw [← hdef]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hterm : ∀ a, (e y • u y) a * (endOp d S).adjointTest b φ y a =
      u y a * (endOp d S).adjointTest b ψ y a +
        (if b = a then u y a * ((c / 2) * e y * φ y) else 0) := by
    intro a
    calc (e y • u y) a * (endOp d S).adjointTest b φ y a
        = u y a * (e y * (endOp d S).adjointTest b φ y a) := by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = u y a * ((endOp d S).adjointTest b ψ y a +
            if b = a then (c / 2) * e y * φ y else 0) := by rw [hadj y a]
      _ = _ := by split_ifs <;> ring
  have hsum : ∑ a, (e y • u y) a * (endOp d S).adjointTest b φ y a =
      (∑ a, u y a * (endOp d S).adjointTest b ψ y a) + (c / 2) * e y * u y b * φ y := by
    simp only [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq Finset.univ b]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  dsimp only
  rw [hsum]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ψ]
  ring

/-! ### 2. Sobolev extension / restriction between end strips and the full cylinder -/

/-- Gluing a weak derivative on `univ` from two open sets `U₁, U₂` covering `univ`, when the
function and derivative vanish on `U₂`. -/
private theorem chartWeakDerivWord_extend_zero
    {U₁ U₂ : Set PlaneCoord} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ)
    (w : List PlaneCoord) {f g : PlaneCoord → ℝ}
    (hw1 : chartWeakDerivWord U₁ w f g)
    (hf2 : f =ᵐ[volume.restrict U₂] 0) (hg2 : g =ᵐ[volume.restrict U₂] 0) :
    chartWeakDerivWord univ w f g := by
  have hcov' : ∀ y : PlaneCoord, ∃ b : Bool, y ∈ if b then U₁ else U₂ := fun y => by
    have : y ∈ U₁ ∪ U₂ := hcov.symm ▸ mem_univ y
    rcases this with h1 | h2
    · exact ⟨true, h1⟩
    · exact ⟨false, h2⟩
  have hzero_word : ∀ (v : List PlaneCoord), chartWeakDerivWord U₂ v (0 : PlaneCoord → ℝ) (0 : PlaneCoord → ℝ) := by
    intro v
    induction v with
    | nil => exact EventuallyEq.rfl
    | cons d v' ih =>
      refine ⟨0, ih, locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ => ?_⟩
      simp
  have hw2 : chartWeakDerivWord U₂ w f g := by
    have h0 := hzero_word w
    have hstep : ∀ (v : List PlaneCoord) {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ},
        chartWeakDerivWord U₂ v f₁ g₁ →
        f₁ =ᵐ[volume.restrict U₂] f₂ → g₁ =ᵐ[volume.restrict U₂] g₂ →
        chartWeakDerivWord U₂ v f₂ g₂ := by
      intro v
      induction v with
      | nil => intro _ _ _ _ h hf hg; exact hf.symm.trans (h.trans hg)
      | cons d v' ih =>
        rintro f₁ f₂ g₁ g₂ ⟨h, hw', hd⟩ hf hg
        exact ⟨h, ih hw' hf EventuallyEq.rfl,
          ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.weak_congr
            hU₂ hd EventuallyEq.rfl hg⟩
    exact hstep w h0 hf2.symm hg2.symm
  obtain ⟨H, hH, hH_eq⟩ := glue_word (fun b : Bool => if b then U₁ else U₂)
    (fun b => by cases b <;> assumption) hcov' f w (fun _ => g) (fun b => by cases b <;> assumption)
  have hHg : H =ᵐ[volume] g := by
    have h1 := (ae_restrict_iff' hU₁.measurableSet).1 (hH_eq true)
    have h2 := (ae_restrict_iff' hU₂.measurableSet).1 (hH_eq false)
    filter_upwards [h1, h2] with y hy1 hy2
    rcases (hcov.symm ▸ mem_univ y : y ∈ U₁ ∪ U₂) with h | h
    · exact hy1 h
    · exact hy2 h
  exact word_target hH (by rw [Measure.restrict_univ]; exact hHg)

/-- `chartWeakDerivWord` on an open set `U` is preserved under replacing the source function by an
a.e.-equal function. -/
private theorem chartWeakDerivWord_source_congr {U : Set PlaneCoord} (hU : IsOpen U)
    (w : List PlaneCoord) {f₁ f₂ g : PlaneCoord → ℝ}
    (hw : chartWeakDerivWord U w f₁ g) (hf : f₁ =ᵐ[volume.restrict U] f₂) :
    chartWeakDerivWord U w f₂ g := by
  induction w generalizing g with
  | nil => exact hf.symm.trans hw
  | cons d w' ih =>
    rcases hw with ⟨h, hw', hd⟩
    exact ⟨h, ih hw', hd⟩

/-- Extending a cutoff-multiplied `IsEndSobolevVec` function from `reg0 = (dirA b₀).region (stA N b₀)`
to a `1`-periodic global `W^{m,2}(strip01)` function with an `L²` jet bound. -/
private theorem end_to_global_sobolev {d : ℕ} (b₀ : Bool) {N : ℝ} (m : ℕ) (hm : 1 ≤ m) :
    let reg0 := (dirA b₀).region (stA N b₀)
    let χ := axialStep b₀ (N + 2)
    ∃ C_ext : ℝ≥0∞, C_ext ≠ ⊤ ∧
      ∀ (f : PlaneCoord → Fin (2 * d) → ℝ), IsEndSobolevVec reg0 m f →
        ∃ (g : PlaneCoord → Fin (2 * d) → ℝ) (G : Fin (2 * d) → ℕ × ℕ → PlaneCoord → ℝ),
          (∀ y, g (y + planeDir 0) = g y) ∧
          (∀ i, AEStronglyMeasurable (fun y => g y i) volume) ∧
          (∀ᵐ y ∂volume.restrict reg0.strip, g y = χ (y 1) • f y) ∧
          (∀ᵐ y ∂volume.restrict {y : PlaneCoord | sg b₀ * y 1 < N + 2}, g y = 0) ∧
          (∀ i, ∀ ab ∈ chartMultiIndices m,
            chartWeakDerivWord univ (chartDirectionWord ab) (fun y => g y i) (G i ab) ∧
            Memℒp (G i ab) 2 (volume.restrict strip01)) ∧
          ∑ i, ∑ ab ∈ chartMultiIndices m, ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2 : ℝ) ≤
            C_ext * ENNReal.ofReal (endSobolevNormVec reg0 m f ^ 2) := by
  intro reg0 χ
  obtain ⟨Cχ, hCχ0, hCχ⟩ := axialStep_deriv_bound b₀ (N + 2) m
  let α : PlaneCoord → ℝ := fun y => χ (y 1)
  have hα_sm : ContDiff ℝ ∞ α :=
    (contDiff_axialStep b₀ (N + 2)).comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hα_sall : SmoothOnAll reg0.strip α := fun r =>
    (hα_sm.of_le (by exact_mod_cast le_top)).contDiffOn
  set K : ℝ := (chartMultiIndices m).card * ((2 : ℝ) ^ m * Cχ) ^ 2 * (chartMultiIndices m).card with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨ENNReal.ofReal K, ENNReal.ofReal_ne_top, fun f hf => ?_⟩
  classical
  let g_raw : PlaneCoord → Fin (2 * d) → ℝ := fun y =>
    if y ∈ reg0.strip then χ (y 1) • f y else 0
  have hper_raw : ∀ i, ∀ᵐ y : PlaneCoord, g_raw (y + planeDir 0) i = g_raw y i := by
    intro i
    have h1 := (ae_restrict_iff' reg0.isOpen_strip.measurableSet).1 (hf i).1
    filter_upwards [h1] with y hy
    have hsh : (y + planeDir 0) ∈ reg0.strip ↔ y ∈ reg0.strip := by
      rw [strip_eq]
      have h1' : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      simp only [mem_setOf_eq, h1']
    have h1' : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
    by_cases hys : y ∈ reg0.strip
    · simp only [g_raw, hys, hsh.2 hys, ↓reduceIte, Pi.smul_apply, smul_eq_mul, h1', hy hys]
    · simp only [g_raw, hys, show (y + planeDir 0) ∉ reg0.strip from fun h => hys (hsh.1 h),
        ↓reduceIte]
  let g : PlaneCoord → Fin (2 * d) → ℝ := fun y => g_raw (fold y)
  have hg_per : ∀ y, g (y + planeDir 0) = g y := fun y => by
    simp only [g, fold_add_period]
  have hg_ae : ∀ i, (fun y => g y i) =ᵐ[volume] fun y => g_raw y i := fun i =>
    fold_ae (f := fun z => g_raw z i) (hper_raw i)
  have hg_ae_vec : g =ᵐ[volume] g_raw := by
    filter_upwards [ae_all_iff.2 hg_ae] with y hy; exact funext hy
  have hg_strip : ∀ᵐ y ∂volume.restrict reg0.strip, g y = χ (y 1) • f y := by
    filter_upwards [ae_restrict_of_ae hg_ae_vec, ae_restrict_mem reg0.isOpen_strip.measurableSet] with y hy hm
    simp only [hy, g_raw, hm, ↓reduceIte]
  have hV₂_open : IsOpen {y : PlaneCoord | sg b₀ * y 1 < N + 2} :=
    isOpen_lt (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
      continuous_const
  have hg_V₂ : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | sg b₀ * y 1 < N + 2}, g y = 0 := by
    filter_upwards [ae_restrict_of_ae hg_ae_vec, ae_restrict_mem hV₂_open.measurableSet] with y hy hm
    rw [hy]
    by_cases hys : y ∈ reg0.strip
    · simp only [g_raw, hys, ↓reduceIte]
      change axialStep b₀ (N + 2) (y 1) • f y = 0
      rw [axialStep_zero b₀ (N + 2) (le_of_lt hm), zero_smul]
    · simp only [g_raw, hys, ↓reduceIte]
  choose F hF using fun i => (hf i).2
  have hmul : ∀ i, IsWordJet reg0.strip m (fun y => α y * f y i)
        (fun ab => evalTerms (termsXY α ab.2 ab.1) (F i)) ∧
      ∀ ab ∈ chartMultiIndices m,
        Memℒp (evalTerms (termsXY α ab.2 ab.1) (F i)) 2 (volume.restrict reg0.period) := fun i =>
    mul_memLp (w := fun _ => (1 : ℝ)) reg0.isOpen_strip (period_le_strip (dirA b₀) (stA N b₀))
      hm hα_sall hCχ0 (fun r hr x _ => by rw [mul_one]; exact hCχ r hr x)
      (fun _ _ => zero_le_one) (fun ab hab => (hF i ab hab).1)
      (fun cd hcd => by simp only [one_mul]; exact (endJet_memLp hm (hF i) hcd).norm)
  let G : Fin (2 * d) → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    if y ∈ reg0.strip then evalTerms (termsXY α ab.2 ab.1) (F i) y else 0
  have hcov : reg0.strip ∪ {y : PlaneCoord | sg b₀ * y 1 < N + 2} = univ := by
    ext y; simp only [mem_union, mem_univ, iff_true, mem_setOf_eq]
    rcases lt_or_ge (N - 1) (sg b₀ * y 1) with h | h
    · left; rw [strip_eq N b₀]; exact h
    · right; linarith
  have hG_word : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivWord univ (chartDirectionWord ab) (fun y => g y i) (G i ab) := by
    intro i ab hab
    have h1 : chartWeakDerivWord reg0.strip (chartDirectionWord ab) (fun y => g_raw y i) (G i ab) := by
      have hf_eq : (fun y => α y * f y i) =ᵐ[volume.restrict reg0.strip] fun y => g_raw y i := by
        filter_upwards [ae_restrict_mem reg0.isOpen_strip.measurableSet] with y hy
        simp [g_raw, hy, α, smul_eq_mul]
      have hg_eq : evalTerms (termsXY α ab.2 ab.1) (F i) =ᵐ[volume.restrict reg0.strip] G i ab := by
        filter_upwards [ae_restrict_mem reg0.isOpen_strip.measurableSet] with y hy
        simp [G, hy]
      exact word_target (chartWeakDerivWord_source_congr reg0.isOpen_strip _ ((hmul i).1 ab hab) hf_eq) hg_eq
    have h2_f : (fun y => g_raw y i) =ᵐ[volume.restrict {y : PlaneCoord | sg b₀ * y 1 < N + 2}] 0 := by
      filter_upwards [ae_restrict_mem hV₂_open.measurableSet] with y hy
      by_cases hys : y ∈ reg0.strip
      · simp only [g_raw, hys, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        change axialStep b₀ (N + 2) (y 1) * f y i = 0
        rw [axialStep_zero b₀ (N + 2) (le_of_lt hy), zero_mul]
      · simp [g_raw, hys]
    have h2_g : G i ab =ᵐ[volume.restrict {y : PlaneCoord | sg b₀ * y 1 < N + 2}] 0 := by
      have hopen_inter : IsOpen (reg0.strip ∩ {y : PlaneCoord | sg b₀ * y 1 < N + 2}) :=
        reg0.isOpen_strip.inter hV₂_open
      have hw_inter := word_restrict reg0.isOpen_strip hopen_inter inter_subset_left _ _ _ h1
      have h0_inter : chartWeakDerivWord (reg0.strip ∩ {y : PlaneCoord | sg b₀ * y 1 < N + 2})
          (chartDirectionWord ab) (fun y => g_raw y i) 0 := by
        have hz : ∀ (v : List PlaneCoord),
            chartWeakDerivWord (reg0.strip ∩ {y : PlaneCoord | sg b₀ * y 1 < N + 2}) v 0 0 := by
          intro v; induction v with
          | nil => exact EventuallyEq.rfl
          | cons d v' ih =>
            refine ⟨0, ih, locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ => by simp⟩
        exact chartWeakDerivWord_source_congr hopen_inter _ (hz _)
          (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset inter_subset_right h2_f))
      have huniq_word : ∀ (v : List PlaneCoord) {f₁ g₁ g₂ : PlaneCoord → ℝ},
          chartWeakDerivWord (reg0.strip ∩ {y : PlaneCoord | sg b₀ * y 1 < N + 2}) v f₁ g₁ →
          chartWeakDerivWord (reg0.strip ∩ {y : PlaneCoord | sg b₀ * y 1 < N + 2}) v f₁ g₂ →
          g₁ =ᵐ[volume.restrict (reg0.strip ∩ {y : PlaneCoord | sg b₀ * y 1 < N + 2})] g₂ := by
        intro v
        induction v with
        | nil => intro f₁ g₁ g₂ h1' h2'; exact h1'.symm.trans h2'
        | cons d v' ih =>
          rintro f₁ g₁ g₂ ⟨h₁, hw₁, hd₁⟩ ⟨h₂, hw₂, hd₂⟩
          have hh := ih hw₁ hw₂
          exact FloerThickening.Bridge.weak_unique hopen_inter hd₁
            (FloerThickening.Bridge.weak_congr hopen_inter hd₂ hh.symm EventuallyEq.rfl)
      have heq_inter := huniq_word _ hw_inter h0_inter
      have heq_ae := (ae_restrict_iff' hopen_inter.measurableSet).1 heq_inter
      filter_upwards [ae_restrict_of_ae heq_ae, ae_restrict_mem hV₂_open.measurableSet] with y hy hm
      by_cases hys : y ∈ reg0.strip
      · exact hy ⟨hys, hm⟩
      · simp [G, hys]
    have hraw_univ := chartWeakDerivWord_extend_zero reg0.isOpen_strip hV₂_open hcov _ h1 h2_f h2_g
    exact chartWeakDerivWord_source_congr isOpen_univ _ hraw_univ
      (by rw [Measure.restrict_univ]; exact (hg_ae i).symm)
  have hG_lp : ∀ i, ∀ ab ∈ chartMultiIndices m, Memℒp (G i ab) 2 (volume.restrict strip01) := by
    intro i ab hab
    have hlp_per := (hmul i).2 ab hab
    have hsub_s : strip01 ∩ reg0.strip ⊆ reg0.period := fun y ⟨hy0, hys⟩ => by
      refine ⟨hy0.1, hy0.2, ?_⟩
      cases b₀ with
      | true =>
        rw [strip_eq] at hys; simp only [sg, ↓reduceIte, one_mul, mem_setOf_eq] at hys
        change stA N true ≤ y 1; simp only [stA, sg, ↓reduceIte, one_mul]; linarith
      | false =>
        rw [strip_eq] at hys; simp only [sg, Bool.false_eq_true, ↓reduceIte, neg_one_mul, mem_setOf_eq] at hys
        change y 1 ≤ stA N false; simp only [stA, sg, Bool.false_eq_true, ↓reduceIte, neg_one_mul]; linarith
    have hlp_inter : Memℒp (evalTerms (termsXY α ab.2 ab.1) (F i)) 2
        (volume.restrict (strip01 ∩ reg0.strip)) :=
      hlp_per.mono_measure (Measure.restrict_mono hsub_s le_rfl)
    have hmeas_G : AEStronglyMeasurable (G i ab) (volume.restrict strip01) := by
      have h1 : G i ab = reg0.strip.indicator (evalTerms (termsXY α ab.2 ab.1) (F i)) := by
        funext y; simp [G, Set.indicator]
      rw [h1]
      exact (aestronglyMeasurable_indicator_iff reg0.isOpen_strip.measurableSet).2
        (by rw [Measure.restrict_restrict reg0.isOpen_strip.measurableSet, inter_comm]; exact hlp_inter.1)
    refine ⟨hmeas_G, ?_⟩
    have hsn : eLpNorm (G i ab) 2 (volume.restrict strip01) =
        eLpNorm (evalTerms (termsXY α ab.2 ab.1) (F i)) 2 (volume.restrict (strip01 ∩ reg0.strip)) := by
      have h1 : G i ab = reg0.strip.indicator (evalTerms (termsXY α ab.2 ab.1) (F i)) := by
        funext y; simp [G, Set.indicator]
      rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict reg0.isOpen_strip.measurableSet,
        Measure.restrict_restrict reg0.isOpen_strip.measurableSet, inter_comm]
    rw [hsn]
    exact hlp_inter.2
  have hg_aesm : ∀ i, AEStronglyMeasurable (fun y => g y i) volume := fun i => by
    have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
    have hae0 : (fun y => g y i) =ᵐ[volume] G i (0, 0) := by
      have h := hG_word i (0, 0) h00
      change (fun y => g y i) =ᵐ[volume.restrict univ] G i (0, 0) at h
      rwa [Measure.restrict_univ] at h
    have hg_strip_m : AEStronglyMeasurable (fun y => g y i) (volume.restrict strip01) :=
      (hG_lp i (0, 0) h00).1.congr (ae_restrict_of_ae hae0.symm)
    have hfold_eq : (fun y => g y i) = fun y => g (fold y) i := by
      funext y
      have hmf : fold y ∈ strip01 := by
        have h0 : (fold y) 0 = Int.fract (y 0) := by
          unfold fold
          have : (y - (⌊y 0⌋ : ℝ) • planeDir 0 : PlaneCoord) 0 = y 0 - (⌊y 0⌋ : ℝ) := by
            simp [planeDir, EuclideanSpace.single_apply]
          rw [this]; rfl
        exact ⟨h0 ▸ Int.fract_nonneg _, h0 ▸ Int.fract_lt_one _⟩
      simp only [g, fold_of_mem_strip hmf]
    rw [hfold_eq]
    have hmk := hg_strip_m.aemeasurable
    have hcomp : Measurable (fun y => hmk.mk (fun z => g z i) (fold y)) :=
      hmk.measurable_mk.comp measurable_fold
    refine hcomp.aestronglyMeasurable.congr ?_
    have hae_s : (fun y => hmk.mk (fun z => g z i) y) =ᵐ[volume.restrict strip01] fun y => g y i :=
      hmk.ae_eq_mk.symm
    let shiftStrip (n : ℤ) : Set PlaneCoord := (fun y => y + (-(n : ℝ)) • planeDir 0) ⁻¹' strip01
    have hms_shift : ∀ n : ℤ, MeasurableSet (shiftStrip n) := fun n =>
      measurableSet_strip01.preimage (measurable_id.add_const _)
    have hae_all : ∀ n : ℤ, ∀ᵐ y ∂volume.restrict (shiftStrip n),
        hmk.mk (fun z => g z i) (fold y) = g (fold y) i := by
      intro n
      have h1 : ∀ᵐ y ∂volume.restrict strip01,
          hmk.mk (fun z => g z i) (fold (y + (n : ℝ) • planeDir 0)) =
            g (fold (y + (n : ℝ) • planeDir 0)) i := by
        filter_upwards [hae_s, ae_restrict_mem measurableSet_strip01] with y hy hys
        have hfp : fold (y + (n : ℝ) • planeDir 0) = y := by
          have hper_int : ∀ m : ℤ, fold (y + (m : ℝ) • planeDir 0) = fold y := fun m => by
            induction m using Int.induction_on with
            | hz => simp
            | hp k ih =>
              simp only [Int.cast_natCast] at ih
              push_cast; rw [add_smul, one_smul, ← add_assoc, fold_add_period, ih]
            | hn k ih =>
              simp only [Int.cast_neg, Int.cast_natCast] at ih
              push_cast
              have e : y + (-(k : ℝ) - 1) • planeDir 0 + planeDir 0 =
                  y + (-(k : ℝ)) • planeDir 0 := by module
              rw [← fold_add_period, e]; exact ih
          rw [hper_int n, fold_of_mem_strip hys]
        rw [hfp, hy]
      have h2 := (ae_restrict_iff' measurableSet_strip01).1 h1
      have hmp' := measurePreserving_add_right volume ((-(n : ℝ)) • planeDir 0)
      have h4 := hmp'.quasiMeasurePreserving.ae h2
      refine (ae_restrict_iff' (hms_shift n)).2 ?_
      filter_upwards [h4] with y hy hmem
      have hy' := hy hmem
      have heq : y + (-(n : ℝ)) • planeDir 0 + (n : ℝ) • planeDir 0 = y := by module
      rwa [heq] at hy'
    have hcov_z : (⋃ n : ℤ, shiftStrip n) = univ := by
      ext y; simp only [mem_iUnion, mem_univ, iff_true, shiftStrip, mem_preimage]
      refine ⟨⌊y 0⌋, ?_⟩
      have heq : y + (-(⌊y 0⌋ : ℝ)) • planeDir 0 = fold y := by unfold fold; module
      rw [heq]
      have h0 : (fold y) 0 = Int.fract (y 0) := by
        unfold fold
        have : (y - (⌊y 0⌋ : ℝ) • planeDir 0 : PlaneCoord) 0 = y 0 - (⌊y 0⌋ : ℝ) := by
          simp [planeDir, EuclideanSpace.single_apply]
        rw [this]; rfl
      exact ⟨h0 ▸ Int.fract_nonneg _, h0 ▸ Int.fract_lt_one _⟩
    have hall := ae_all_iff.2 fun n : ℤ =>
      (ae_restrict_iff' (hms_shift n)).1 (hae_all n)
    filter_upwards [hall] with y hy
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov_z.symm ▸ mem_univ y)
    exact hy n hn
  refine ⟨g, G, hg_per, hg_aesm, hg_strip, hg_V₂, fun i ab hab => ⟨hG_word i ab hab, hG_lp i ab hab⟩, ?_⟩
  have hper_i : ∀ i : Fin (2 * d),
      ∑ ab ∈ chartMultiIndices m, ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal K * ENNReal.ofReal (endSobolevNorm reg0 m (fun y => f y i) ^ 2) := by
    intro i
    have hnorm_eq : endSobolevNorm reg0 m (fun y => f y i) =
        (endJetNormPow reg0 m (F i) ^ (1 / 2 : ℝ)).toReal :=
      endNorm_eq (hF i)
    have hfin_pow : endJetNormPow reg0 m (F i) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun ab hab => (hF i ab hab).2.ne
    have hsq_eq : ENNReal.ofReal (endSobolevNorm reg0 m (fun y => f y i) ^ 2) =
        endJetNormPow reg0 m (F i) := by
      rw [hnorm_eq, show (endJetNormPow reg0 m (F i) ^ (1 / 2 : ℝ)).toReal ^ (2 : ℕ) =
            (endJetNormPow reg0 m (F i) ^ (1 / 2 : ℝ)).toReal ^ (2 : ℝ) by norm_cast,
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin_pow),
          ← ENNReal.rpow_mul]; norm_num
    rw [hsq_eq]
    have hsub_s : strip01 ∩ reg0.strip ⊆ reg0.period := fun y ⟨hy0, hys⟩ => by
      refine ⟨hy0.1, hy0.2, ?_⟩
      cases b₀ with
      | true =>
        rw [strip_eq] at hys; simp only [sg, ↓reduceIte, one_mul, mem_setOf_eq] at hys
        change stA N true ≤ y 1; simp only [stA, sg, ↓reduceIte, one_mul]; linarith
      | false =>
        rw [strip_eq] at hys; simp only [sg, Bool.false_eq_true, ↓reduceIte, neg_one_mul, mem_setOf_eq] at hys
        change y 1 ≤ stA N false; simp only [stA, sg, Bool.false_eq_true, ↓reduceIte, neg_one_mul]; linarith
    have hab_le : ∀ ab ∈ chartMultiIndices m,
        ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (((2 : ℝ) ^ m * Cχ) ^ 2 * (chartMultiIndices m).card) *
            endJetNormPow reg0 m (F i) := by
      intro ab hab
      have hG_int : ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2 : ℝ) =
          ∫⁻ y in strip01 ∩ reg0.strip, ‖evalTerms (termsXY α ab.2 ab.1) (F i) y‖ₑ ^ (2 : ℝ) := by
        have h1 : (fun y => ‖G i ab y‖ₑ ^ (2 : ℝ)) =
            reg0.strip.indicator (fun y => ‖evalTerms (termsXY α ab.2 ab.1) (F i) y‖ₑ ^ (2 : ℝ)) := by
          funext y; by_cases hys : y ∈ reg0.strip <;> simp [G, hys]
        rw [h1, lintegral_indicator reg0.isOpen_strip.measurableSet,
          Measure.restrict_restrict reg0.isOpen_strip.measurableSet, inter_comm]
      rw [hG_int]
      have hpt : ∀ y ∈ strip01 ∩ reg0.strip,
          ‖evalTerms (termsXY α ab.2 ab.1) (F i) y‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal (((2 : ℝ) ^ m * Cχ) ^ 2 * (chartMultiIndices m).card) *
              ∑ cd ∈ chartMultiIndices m, ‖F i cd y‖ₑ ^ (2 : ℝ) := by
        intro y hy
        have hle := eval_le reg0.isOpen_strip hα_sall (mem_idx.mp hab) hy.2 hCχ0 (G := F i)
          (fun _ r hr => hCχ r hr y)
        have hsq : |evalTerms (termsXY α ab.2 ab.1) (F i) y| ^ 2 ≤
            ((2 : ℝ) ^ m * Cχ) ^ 2 * (chartMultiIndices m).card *
              ∑ cd ∈ chartMultiIndices m, |F i cd y| ^ 2 := by
          have hcs : (∑ cd ∈ chartMultiIndices m, |F i cd y|) ^ 2 ≤
              (chartMultiIndices m).card * ∑ cd ∈ chartMultiIndices m, |F i cd y| ^ 2 := by
            have := sq_sum_le_card_mul_sum_sq (s := chartMultiIndices m) (f := fun cd => |F i cd y|)
            exact_mod_cast this
          have h1 : |evalTerms (termsXY α ab.2 ab.1) (F i) y| ^ 2 ≤
              (((2 : ℝ) ^ m * Cχ) * ∑ cd ∈ chartMultiIndices m, |F i cd y|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hle 2
          rw [mul_pow] at h1
          calc |evalTerms (termsXY α ab.2 ab.1) (F i) y| ^ 2
              ≤ ((2 : ℝ) ^ m * Cχ) ^ 2 * (∑ cd ∈ chartMultiIndices m, |F i cd y|) ^ 2 := h1
            _ ≤ ((2 : ℝ) ^ m * Cχ) ^ 2 * ((chartMultiIndices m).card *
                  ∑ cd ∈ chartMultiIndices m, |F i cd y| ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
            _ = _ := by ring
        have hconv : ∀ r : ℝ, (‖r‖ₑ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (|r| ^ 2) := fun r => by
          rw [Real.enorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg r)]
        rw [hconv]
        refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun cd _ => (hconv _).symm))
      have hmono := lintegral_mono_ae (μ := volume.restrict (strip01 ∩ reg0.strip))
        ((ae_restrict_mem (measurableSet_strip01.inter reg0.isOpen_strip.measurableSet)).mono hpt)
      refine hmono.trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_left' ?_ _
      have hsum_int : (∫⁻ y in strip01 ∩ reg0.strip, ∑ cd ∈ chartMultiIndices m, ‖F i cd y‖ₑ ^ (2 : ℝ)) ≤
          ∑ cd ∈ chartMultiIndices m, ∫⁻ y in reg0.period, ‖F i cd y‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_finset_sum' _ fun cd hcd =>
          ((endJet_memLp hm (hF i) hcd).mono_measure (Measure.restrict_mono hsub_s le_rfl)).1.enorm.pow_const _]
        exact Finset.sum_le_sum fun cd _ => lintegral_mono_set hsub_s
      exact hsum_int
    refine (Finset.sum_le_sum hab_le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_right' ?_ _
    rw [hK, show ((chartMultiIndices m).card : ℝ) * (2 ^ m * Cχ) ^ 2 * (chartMultiIndices m).card =
        ((chartMultiIndices m).card : ℝ) * ((2 ^ m * Cχ) ^ 2 * (chartMultiIndices m).card) by ring,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (Finset.sum_le_sum fun i _ => hper_i i).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_left' ?_ _
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnn : ∀ i : Fin (2 * d), 0 ≤ endSobolevNorm reg0 m (fun y => f y i) := fun _ =>
    ENNReal.toReal_nonneg
  have hsq : ∑ i : Fin (2 * d), endSobolevNorm reg0 m (fun y => f y i) ^ 2 ≤
      (∑ i : Fin (2 * d), endSobolevNorm reg0 m (fun y => f y i)) ^ 2 := by
    have : ∀ (s : Finset (Fin (2 * d))) (a : Fin (2 * d) → ℝ),
        (∀ j ∈ s, 0 ≤ a j) → ∑ j ∈ s, a j ^ 2 ≤ (∑ j ∈ s, a j) ^ 2 := by
      intro s a ha
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s' hj ih =>
        rw [Finset.sum_cons, Finset.sum_cons, add_sq]
        have h1 : 0 ≤ a j := ha j (Finset.mem_cons_self _ _)
        have h2 : 0 ≤ ∑ x ∈ s', a x := Finset.sum_nonneg fun x hx => ha x (Finset.mem_cons_of_mem hx)
        have h3 := ih fun x hx => ha x (Finset.mem_cons_of_mem hx)
        nlinarith
    exact this Finset.univ _ fun i _ => hnn i
  exact hsq

/-- Restricting a `1`-periodic global `W^{k,2}(strip01)` function to `reg0 = (dirA b₀).region (stA N b₀)`
and multiplying by `ψ_end_big := axialStep b₀ N` yields an `IsEndSobolevVec reg0 k` function vanishing
on `reg0.collar` with a uniform `W^{k,2}` norm bound. -/
private theorem global_to_end_sobolev {d : ℕ} (b₀ : Bool) {N : ℝ} (k : ℕ) (hk : 1 ≤ k) :
    let reg0 := (dirA b₀).region (stA N b₀)
    let ψ_big := axialStep b₀ N
    ∃ C_back : ℝ, 0 ≤ C_back ∧
      ∀ (u : PlaneCoord → Fin (2 * d) → ℝ) (H : Fin (2 * d) → ℕ × ℕ → PlaneCoord → ℝ),
        (∀ y, u (y + planeDir 0) = u y) →
        (∀ i, ∀ ab ∈ chartMultiIndices k,
          chartWeakDerivWord univ (chartDirectionWord ab) (fun y => u y i) (H i ab)) →
        (∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2 : ℝ)) ≠ ⊤ →
        IsEndSobolevVec reg0 k (fun y => ψ_big (y 1) • u y) ∧
        endSobolevNormVec reg0 k (fun y => ψ_big (y 1) • u y) ≤
          C_back * ((∑ i, ∑ ab ∈ chartMultiIndices k,
            ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))).toReal := by
  intro reg0 ψ_big
  obtain ⟨Cψ, hCψ0, hCψ⟩ := axialStep_deriv_bound b₀ N k
  let α : PlaneCoord → ℝ := fun y => ψ_big (y 1)
  have hα_sm : ContDiff ℝ ∞ α :=
    (contDiff_axialStep b₀ N).comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hα_sall : SmoothOnAll reg0.strip α := fun r =>
    (hα_sm.of_le (by exact_mod_cast le_top)).contDiffOn
  refine ⟨Fintype.card (Fin (2 * d)) * (mulConst k * Cψ),
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mulConst_nonneg k) hCψ0), fun u H hu_per hH hfin => ?_⟩
  have hsub_per : reg0.period ⊆ strip01 := fun y hy => ⟨hy.1, hy.2.1⟩
  have hH_end : ∀ i, HasEndWeakJet reg0 k (fun y => u y i) (H i) := by
    intro i ab hab
    refine ⟨word_restrict isOpen_univ reg0.isOpen_strip (subset_univ _) _ _ _ (hH i ab hab), ?_⟩
    have hle : ∫⁻ y in reg0.period, ‖H i ab y‖ₑ ^ (2 : ℝ) ≤
        ∑ j, ∑ cd ∈ chartMultiIndices k, ∫⁻ y in strip01, ‖H j cd y‖ₑ ^ (2 : ℝ) :=
      (lintegral_mono_set hsub_per).trans
        ((Finset.single_le_sum (f := fun cd => ∫⁻ y in strip01, ‖H i cd y‖ₑ ^ (2 : ℝ))
          (fun _ _ => zero_le') hab).trans
        (Finset.single_le_sum (f := fun j => ∑ cd ∈ chartMultiIndices k, ∫⁻ y in strip01, ‖H j cd y‖ₑ ^ (2 : ℝ))
          (fun _ _ => zero_le') (Finset.mem_univ i)))
    exact lt_of_le_of_lt hle (lt_top_iff_ne_top.2 hfin)
  have hu_end : ∀ i, IsEndSobolev reg0 k (fun y => u y i) := fun i =>
    ⟨Eventually.of_forall fun y => congrFun (hu_per y) i, H i, hH_end i⟩
  have hα_per : ∀ y ∈ reg0.strip, α (y + planeDir 0) = α y := fun y _ => by
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
    simp only [α, h1]
  have hcut_sob : IsEndSobolevVec reg0 k (fun y => ψ_big (y 1) • u y) := fun i =>
    end_mul hk hα_sall hCψ0 (fun m hm x _ => hCψ m hm x) hα_per (hu_end i)
  refine ⟨hcut_sob, ?_⟩
  set B : ℝ := ((∑ i, ∑ ab ∈ chartMultiIndices k,
    ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))).toReal with hB
  have hper_i : ∀ i : Fin (2 * d),
      endSobolevNorm reg0 k (fun y => ψ_big (y 1) * u y i) ≤ mulConst k * Cψ * B := by
    intro i
    refine end_mul_est hk hα_sall hCψ0 (fun m hm x _ => hCψ m hm x) (hH_end i) univ MeasurableSet.univ
      (fun _ _ h => (h (mem_univ _)).elim) (B := B) fun cd hcd => ?_
    rw [univ_inter, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin) ?_
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    exact (lintegral_mono_set hsub_per).trans
      ((Finset.single_le_sum (f := fun ab => ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2 : ℝ))
        (fun _ _ => zero_le') hcd).trans
      (Finset.single_le_sum (f := fun j => ∑ ab ∈ chartMultiIndices k, ∫⁻ y in strip01, ‖H j ab y‖ₑ ^ (2 : ℝ))
        (fun _ _ => zero_le') (Finset.mem_univ i)))
  unfold endSobolevNormVec
  calc ∑ i : Fin (2 * d), endSobolevNorm reg0 k (fun y => (ψ_big (y 1) • u y) i)
      ≤ ∑ _i : Fin (2 * d), (mulConst k * Cψ * B) := Finset.sum_le_sum fun i _ => hper_i i
    _ = Fintype.card (Fin (2 * d)) * (mulConst k * Cψ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

/-! ### 3. Local correspondence helpers (mirroring `FloerOperatorFredholm.Assembly`) -/

private theorem exists_src_corr_es
    {x : FloerOperatorDatum} {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : CylindricalEllipticData ι} {δb : ℝ}
    (hA : D.Admissible x.raw.k δb x.raw.δ)
    (dict : FloerEL04Dictionary x.raw D)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ms : FloerSourceModel x W)
    {s : SrcTuple D} (hs : s ∈ srcSections D x.raw.k δb x.raw.δ) :
    ∃ ξ ∈ ms.choice.sourceCarrier, dict.SrcCorr δb x.raw.δ ξ s := by
  set δ : ℝ := x.raw.δ
  have h4 := four_le_order x
  have hk1 : 1 ≤ x.raw.k := le_trans (by norm_num) h4
  set fr : BridgeFrames dict :=
    { T := D.src
      smoothT := hA.smoothSrc
      P := dict.srcFrame
      smoothP := dict.smooth_srcFrame
      Fr := fun b => (dict.endSrc b).frame
      smoothFr := dict.smooth_endSrcFrame
      periodicFr := fun b => (dict.endSrc b).periodic_frame
      M := fun b => (endD dict b).srcFrame
      M_eq := fun _ => Or.inl rfl
      collar := fun b y hy v => dict.collar_src b y hy v
      compat := fun w => dict.src_compat (fun _ => w) (Eventually.of_forall fun _ => rfl) }
  obtain ⟨c, hct, hN1, -, -⟩ := exists_choice dict
  have hN : ∀ b, sig dict b ≤ c.cut := fun b => by linarith [hN1 b]
  have hE : ∀ e y, srcEndExpr D δb δ s e y =
      Real.exp (-(δ * (D.endData e).region.distance y)) • s.2.2 e y := by
    intro e y; unfold srcEndExpr
    rw [hs.2.1 e (main_end e dict), weight_end dict, zero_add, neg_mul]
  have hcol : ∀ b, ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
      s.1 (endD dict b).chartIdx ((endD dict b).change y) =
        (fr.M b y).mulVec (Real.exp (-(δ * (reg dict b).distance y)) •
          s.2.2 (dict.endIdx b) y) := by
    intro b
    filter_upwards [hs.2.2.2 (dict.endIdx b)] with y hy
    rw [hE] at hy; exact hy
  obtain ⟨ξ, hξp, hξl, hξt, hcore, hend⟩ := section_of_tuple fr hA hk1 (δ := δ) (N := c.cut)
    hN dict.endSrc (fun _ _ => rfl) s.1 hs.1.1 hs.1.2
    (fun b => s.2.2 (dict.endIdx b)) (fun b i => hs.2.2.1 (dict.endIdx b) i) hcol
  have hmemc : ξ ∈ alongSet x c x.raw.k := by
    refine ⟨Eventually.of_forall fun y => hξp y, hξl, fun b => ?_⟩
    rw [hct]; exact hξt b
  refine ⟨ξ, alongSet_change c ms.choice _ h4 le_rfl hmemc, fun a => ?_, fun b => ?_⟩
  · filter_upwards [hcore a] with z hz
    show s.1 a z = (dict.srcFrame a z).symm (ξ (dict.lift a z))
    rw [hz]; exact ((dict.srcFrame a z).symm_apply_apply _).symm
  · filter_upwards [hend b] with y hy
    rw [hE]; show _ = ((dict.endSrc b).frame y).symm (ξ y)
    rw [hy]; exact (((dict.endSrc b).frame y).symm_apply_apply _).symm

private theorem exists_tgt_corr_es
    {x : FloerOperatorDatum} {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : CylindricalEllipticData ι} {δb : ℝ}
    (hA : D.Admissible x.raw.k δb x.raw.δ)
    (dict : FloerEL04Dictionary x.raw D)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (mt : FloerTargetModel x Y)
    {η : TgtTuple D} (hη : η ∈ tgtSections D x.raw.k δb x.raw.δ) :
    ∃ ζ ∈ mt.choice.targetCarrier, dict.TgtCorr ζ η := by
  set δ : ℝ := x.raw.δ
  have h4 := four_le_pred_order x
  have hmk : x.raw.k - 1 ≤ x.raw.k := Nat.sub_le _ _
  have hk1 : 1 ≤ x.raw.k - 1 := le_trans (by norm_num) h4
  set fr : BridgeFrames dict :=
    { T := D.tgt
      smoothT := hA.smoothTgt
      P := dict.tgtFrame
      smoothP := dict.smooth_tgtFrame
      Fr := fun b => (dict.endTgt b).frame
      smoothFr := dict.smooth_endTgtFrame
      periodicFr := fun b => (dict.endTgt b).periodic_frame
      M := fun b => (endD dict b).tgtFrame
      M_eq := fun _ => Or.inr rfl
      collar := fun b y hy v => dict.collar_tgt b y hy v
      compat := fun w => by
        have hp : Function.Periodic (fun _ : PlaneCoord => w) (planeDir 0) := fun _ => rfl
        have h := dict.tgt_compat (antiForm x fun _ => w)
          (Eventually.of_forall fun y => antiForm_periodic hp y) (antiForm_antilinear _)
        have e : (fun a y => (dict.tgtFrame a y).symm
              (antiForm x (fun _ => w) (dict.lift a y) (planeDir 0))) =
            fun a y => (dict.tgtFrame a y).symm w := by
          funext a y; rw [antiForm_zero]
        rwa [e] at h }
  obtain ⟨c, hct, hN1, hJp, hJm⟩ := exists_choice dict
  have hN : ∀ b, sig dict b ≤ c.cut := fun b => by linarith [hN1 b]
  have hwt : ∀ e y, tgtWeighted D δb δ η e y =
      Real.exp (δ * (D.endData e).region.distance y) • η.2 e y := by
    intro e y; unfold tgtWeighted; rw [weight_end dict]
  have hcancel : ∀ (t : ℝ) (v : ι → ℝ), Real.exp (-t) • Real.exp t • v = v := by
    intro t v; rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hcol : ∀ b, ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
      η.1 (endD dict b).chartIdx ((endD dict b).change y) =
        (fr.M b y).mulVec (Real.exp (-(δ * (reg dict b).distance y)) •
          tgtWeighted D δb δ η (dict.endIdx b) y) := by
    intro b
    filter_upwards [hη.2.2 (dict.endIdx b)] with y hy
    rw [hwt]; refine hy.trans (congrArg _ ?_); exact (hcancel _ _).symm
  obtain ⟨ξ, hξp, hξl, hξt, hcore, hend⟩ := section_of_tuple fr hA (m := x.raw.k - 1) hk1
    (δ := δ) (N := c.cut) hN dict.endTgt (fun _ _ => rfl) η.1 hη.1.1 hη.1.2
    (fun b => tgtWeighted D δb δ η (dict.endIdx b))
    (fun b i => hη.2.1 (dict.endIdx b) i) hcol
  have hin : ∀ (b : Bool) (y : PlaneCoord), c.cut - 1 / 2 ≤ y 1 →
      x.raw.map.outward b y ∈ (c.tube b).image (y 0 : FloerTime) := by
    intro b y hy
    have hs : reflectAt b y ∈ (reg dict b).strip := by
      rw [mem_strip, reflect_reflect]; linarith [hN1 b]
    have h := dict.inTube b _ hs
    rw [liftMap_reflect, reflectAt_apply_zero] at h; rw [hct]; exact h
  have htl : ∀ b, IsFloerTail (x.raw.k - 1) x.raw.δ c.cut
      (x.raw.tubeExpr b (c.tube b) ξ) := by intro b; rw [hct]; exact hξt b
  have h0 : ξ ∈ alongSet x c (x.raw.k - 1) := ⟨Eventually.of_forall fun y => hξp y, hξl, htl⟩
  have h1 : jField x.raw ξ ∈ alongSet x c (x.raw.k - 1) :=
    ⟨Eventually.of_forall fun y => jField_periodic x.raw hξp y,
      jField_local x h4 hmk ξ hξl,
      fun b => jField_tail x c h4 hmk hJp hJm hin ξ hξp hξl b (htl b)⟩
  have hζc : antiForm x ξ ∈ c.targetCarrier := by
    refine mem_targetCarrier_iff.2 ⟨Eventually.of_forall fun y => antiForm_periodic hξp y,
      antiForm_antilinear ξ, fun d => ?_⟩
    show component x d (antiForm x ξ) ∈ alongSet x c (x.raw.k - 1)
    fin_cases d
    · have e : component x 0 (antiForm x ξ) = ξ := funext fun y => antiForm_zero ξ y
      show component x 0 (antiForm x ξ) ∈ _; rw [e]; exact h0
    · have e : component x 1 (antiForm x ξ) = jField x.raw ξ := funext fun y => antiForm_one ξ y
      show component x 1 (antiForm x ξ) ∈ _; rw [e]; exact h1
  have hζS : antiForm x ξ ∈ mt.choice.targetCarrier := by
    have hmem : antiForm x ξ ∈ (targetSpace mt.choice).sub := by rw [targetSpace_sub mt.choice c]; exact hζc
    exact hmem
  refine ⟨antiForm x ξ, hζS, fun a => ?_, fun b => ?_⟩
  · filter_upwards [hcore a] with z hz
    rw [antiForm_zero, hz]; exact ((dict.tgtFrame a z).symm_apply_apply _).symm
  · filter_upwards [hend b] with y hy
    rw [antiForm_zero, hy]
    refine Eq.trans ?_ (((dict.endTgt b).frame y).symm_apply_apply _).symm
    show _ = Real.exp (-(δ * (reg dict b).distance y)) • tgtWeighted D δb δ η (dict.endIdx b) y
    rw [hwt]; exact (hcancel _ _).symm

/-! ### 4. Main end-parametrix theorem -/

private theorem uniq_cyl_zero_aux {d : ℕ}
    {S : ℝ → EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d))}
    (hS : ContDiff ℝ ∞ S) (hSp : Function.Periodic S 1)
    {A : OrbitOperator (EuclideanSpace ℝ (Fin (2 * d)))}
    (hlim : IsLimitAsymptoticOperator (endLimit d S hS hSp) A)
    (hsa : OrbitSelfAdjoint A)
    {gap : ℝ} (hgap : 0 < gap)
    (hbound : ∀ u : ↥(orbitH1 (EuclideanSpace ℝ (Fin (2 * d)))), gap * ‖u.val‖ ≤ ‖A u‖)
    (v : PlaneCoord → Fin (2 * d) → ℝ)
    (hv_per : ∀ y, v (y + planeDir 0) = v y)
    (hv_lp : ∀ i, Memℒp (fun y => v y i) 2 (volume.restrict strip01))
    (hv_weak : (Dinf (endLimit d S hS hSp) 0).WeakEquation univ v 0) :
    v =ᵐ[volume] 0 := by
  have hv_aesm : ∀ i, AEStronglyMeasurable (fun y => v y i) volume := fun i => by
    have hfold_eq : (fun y => v y i) = fun y => v (fold y) i := by
      funext y
      have hper_int : ∀ m : ℤ, v (y + (m : ℝ) • planeDir 0) = v y := fun m => by
        induction m using Int.induction_on with
        | hz => simp
        | hp k ih => push_cast at ih ⊢; rw [add_smul, one_smul, ← add_assoc, hv_per, ih]
        | hn k ih =>
          push_cast at ih ⊢
          have e : y + (-(k : ℝ) - 1) • planeDir 0 + planeDir 0 = y + (-(k : ℝ)) • planeDir 0 := by module
          rw [← hv_per, e]; exact ih
      have hf : fold y = y + ((-⌊y 0⌋ : ℤ) : ℝ) • planeDir 0 := by unfold fold; push_cast; module
      rw [hf, hper_int]
    rw [hfold_eq]
    have hmk := (hv_lp i).1.aemeasurable
    refine (hmk.measurable_mk.comp measurable_fold).aestronglyMeasurable.congr ?_
    have hae_s : (fun y => hmk.mk (fun z => v z i) y) =ᵐ[volume.restrict strip01] fun y => v y i :=
      hmk.ae_eq_mk.symm
    let shiftStrip : ℤ → Set PlaneCoord := fun n =>
      (fun y : PlaneCoord => y - (n : ℝ) • planeDir 0) ⁻¹' strip01
    have hmeas_ss : ∀ n : ℤ, MeasurableSet (shiftStrip n) := fun n =>
      measurableSet_strip01.preimage (continuous_id.sub continuous_const).measurable
    have hae_all : ∀ n : ℤ, ∀ᵐ y ∂volume.restrict (shiftStrip n),
        hmk.mk (fun z => v z i) (fold y) = v (fold y) i := by
      intro n
      have h1 : ∀ᵐ y ∂volume.restrict strip01,
          hmk.mk (fun z => v z i) (fold (y + (n : ℝ) • planeDir 0)) =
            v (fold (y + (n : ℝ) • planeDir 0)) i := by
        filter_upwards [hae_s, ae_restrict_mem measurableSet_strip01] with y hy hys
        have hfp : fold (y + (n : ℝ) • planeDir 0) = y := by
          have hper_int : ∀ m : ℤ, fold (y + (m : ℝ) • planeDir 0) = fold y := fun m => by
            induction m using Int.induction_on with
            | hz => simp
            | hp k ih => push_cast at ih ⊢; rw [add_smul, one_smul, ← add_assoc, fold_add_period, ih]
            | hn k ih =>
              push_cast at ih ⊢
              have e : y + (-(k : ℝ) - 1) • planeDir 0 + planeDir 0 = y + (-(k : ℝ)) • planeDir 0 := by module
              rw [← fold_add_period, e]; exact ih
          rw [hper_int n, fold_of_mem_strip hys]
        rw [hfp, hy]
      have h2 := (ae_restrict_iff' measurableSet_strip01).1 h1
      have hmp' := measurePreserving_add_right volume ((-(n : ℝ)) • planeDir 0)
      have h4 := hmp'.quasiMeasurePreserving.ae h2
      refine (ae_restrict_iff' (hmeas_ss n)).2 ?_
      filter_upwards [h4] with y hy hmem
      have hz_eq : y + (-(n : ℝ)) • planeDir 0 = y - (n : ℝ) • planeDir 0 := by module
      have hy' := hy (by rwa [hz_eq])
      have hback : y + (-(n : ℝ)) • planeDir 0 + (n : ℝ) • planeDir 0 = y := by module
      rwa [hback] at hy'
    have hcov_z : (⋃ n : ℤ, shiftStrip n) = univ := by
      ext y; simp only [mem_iUnion, mem_univ, iff_true, shiftStrip, mem_preimage]
      refine ⟨⌊y 0⌋, ?_⟩
      have h0 : (y - (⌊y 0⌋ : ℝ) • planeDir 0 : PlaneCoord) 0 = Int.fract (y 0) := by
        have : (y - (⌊y 0⌋ : ℝ) • planeDir 0 : PlaneCoord) 0 = y 0 - (⌊y 0⌋ : ℝ) := by
          simp [planeDir, EuclideanSpace.single_apply]
        rw [this]; rfl
      exact ⟨h0 ▸ Int.fract_nonneg _, h0 ▸ Int.fract_lt_one _⟩
    have hall := ae_all_iff.2 fun n : ℤ => (ae_restrict_iff' (hmeas_ss n)).1 (hae_all n)
    filter_upwards [hall] with y hy
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov_z.symm ▸ mem_univ y)
    exact hy n hn
  have hloc : IsChartSobolevLocVec univ 0 2 v := by
    intro i U hU hUc
    refine ⟨fun _ y => v y i, fun ab hab => ?_⟩
    have hab0 : ab = (0, 0) := by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      ext <;> omega
    subst hab0
    exact ⟨EventuallyEq.rfl,
      memℒp_bounded (hv_aesm i) (fun y => congrFun (hv_per y) i) (hv_lp i)
        (hUc.1.isBounded.subset subset_closure)⟩
  have hdecay : IntegrableOn (fun y => Real.exp (-(2 * (0 : ℝ) * |y 1|)) * (v y ⬝ᵥ v y)) strip01 := by
    have heq : (fun y => Real.exp (-(2 * (0 : ℝ) * |y 1|)) * (v y ⬝ᵥ v y)) =
        fun y => ∑ i : Fin (2 * d), v y i ^ 2 := by
      funext y; simp [dotProduct, sq]
    rw [heq]
    exact integrable_finset_sum _ fun i _ => (hv_lp i).integrable_sq
  exact eq_zero_of_weak_Dinf_zero hS hSp hlim hsa hgap hgap hbound hv_per hloc hv_weak hdecay

private theorem tgt_ae_eq_aux {d k : ℕ} (hk : 6 ≤ k) {δ N : ℝ}
    (D : CylindricalEllipticData (Fin (2 * d)))
    (r : CylindricalFredholmRealization D k (1 / 2) δ)
    (b₀ : D.E) (b_dir : Bool)
    (hreg0 : (D.endData b₀).region = (dirA b_dir).region (stA N b_dir))
    {y_t : r.Xt} {t₁ t₂ : TgtTuple D}
    (ht₁ : r.relT y_t t₁) (ht₂ : r.relT y_t t₂) :
    tgtWeighted D (1 / 2) δ t₁ b₀ =ᵐ[volume.restrict (D.endData b₀).region.strip]
      tgtWeighted D (1 / 2) δ t₂ b₀ := by
  letI := r.normedT
  letI := r.spaceT
  set reg0 := (D.endData b₀).region
  have hsub := r.isRealizationT.rel_add _ _ _ _ ht₁ (r.isRealizationT.rel_smul (-1) _ _ ht₂)
  have hn0 : tgtNorm D k (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) = 0 := by
    have h := r.isRealizationT.norm_rep _ _ hsub
    rw [neg_one_smul, add_neg_cancel, norm_zero] at h; exact h.symm
  have he0 : endSobolevNormVec reg0 (k - 1) (tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀) = 0 := by
    unfold tgtNorm at hn0
    have h1 : 0 ≤ D.puncturedSobolevNorm (k - 1) 2 (t₁ + (-1 : ℝ) • t₂).1 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have h2 := Finset.single_le_sum
      (f := fun e : D.E => endSobolevNormVec (D.endData e).region (k - 1)
        (tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) e))
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b₀)
    change endSobolevNormVec reg0 (k - 1) (tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀) ≤ _ at h2
    have hnn : 0 ≤ endSobolevNormVec reg0 (k - 1) (tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀) :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    linarith
  have hsub_mem := r.isRealizationT.rep_mem _ _ hsub
  have hcomp0 : ∀ i, ∀ᵐ y ∂volume.restrict reg0.strip,
      tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀ y i = 0 := by
    intro i
    have hi0 : endSobolevNorm reg0 (k - 1) (fun y => tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀ y i) = 0 := by
      have hle := Finset.single_le_sum
        (f := fun j => endSobolevNorm reg0 (k - 1) (fun y => tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀ y j))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
      have hnn_i : 0 ≤ endSobolevNorm reg0 (k - 1)
          (fun y => tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀ y i) := ENNReal.toReal_nonneg
      unfold endSobolevNormVec at he0
      dsimp only at hle
      linarith
    obtain ⟨hper_i, Gi, hGi⟩ := hsub_mem.2.1 b₀ i
    have h00 : (0, 0) ∈ chartMultiIndices (k - 1) := by simp [chartMultiIndices]
    have heq_j := endNorm_eq hGi
    change endSobolevNorm reg0 (k - 1)
        (fun y => tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀ y i) = _ at heq_j
    rw [hi0] at heq_j
    have hfin_j : endJetNormPow reg0 (k - 1) Gi ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun ab hab => (hGi ab hab).2.ne
    have hpow0 : endJetNormPow reg0 (k - 1) Gi = 0 := by
      have h1 : endJetNormPow reg0 (k - 1) Gi ^ (1 / 2 : ℝ) = 0 := by
        have := (ENNReal.toReal_eq_zero_iff _).1 heq_j.symm
        exact this.resolve_right (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin_j)
      exact (ENNReal.rpow_eq_zero_iff.1 h1).resolve_right (by norm_num) |>.1
    have h00_zero : ∫⁻ y in reg0.period, ‖Gi (0, 0) y‖ₑ ^ (2 : ℝ) = 0 := by
      have hle := Finset.single_le_sum (f := fun ab => ∫⁻ y in reg0.period, ‖Gi ab y‖ₑ ^ (2 : ℝ))
        (fun _ _ => zero_le') h00
      exact le_antisymm (hle.trans_eq hpow0) zero_le'
    have hae_per : ∀ᵐ y ∂volume.restrict reg0.period, Gi (0, 0) y = 0 := by
      have hm := (endJet_memLp (by omega) hGi h00).1.enorm.pow_const (2 : ℝ)
      have hz := (lintegral_eq_zero_iff' hm).1 h00_zero
      filter_upwards [hz] with y hy
      have h1 := (ENNReal.rpow_eq_zero_iff.1 hy).resolve_right (by norm_num) |>.1
      exact enorm_eq_zero.1 h1
    have hae_f_per : ∀ᵐ y ∂volume.restrict reg0.period,
        tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀ y i = 0 := by
      have h1 : (fun y => tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀ y i) =ᵐ[volume.restrict reg0.strip]
          Gi (0, 0) := (hGi (0, 0) h00).1
      have hple : volume.restrict reg0.period ≤ volume.restrict reg0.strip := by
        rw [show reg0 = (dirA b_dir).region (stA N b_dir) from hreg0]
        exact period_le_strip (dirA b_dir) (stA N b_dir)
      filter_upwards [ae_mono hple h1, hae_per] with y hy1 hy2
      rw [hy1, hy2]
    have hper_int : ∀ m : ℤ, ∀ᵐ y ∂volume.restrict reg0.strip,
        tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀ (y + (m : ℝ) • planeDir 0) i =
          tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀ y i := by
      intro m
      have hsh_mp : ∀ c : ℝ, MeasurePreserving (fun y : PlaneCoord => y + c • planeDir 0)
          (volume.restrict reg0.strip) (volume.restrict reg0.strip) := fun c => by
        have hinv : (fun y : PlaneCoord => y + c • planeDir 0) ⁻¹' reg0.strip = reg0.strip := by
          ext y; rw [show reg0 = (dirA b_dir).region (stA N b_dir) from hreg0, strip_eq]
          simp [planeDir, EuclideanSpace.single_apply]
        have h1 := (measurePreserving_add_right volume (c • planeDir 0)).restrict_preimage
          reg0.isOpen_strip.measurableSet
        rwa [hinv] at h1
      induction m using Int.induction_on with
      | hz => exact Eventually.of_forall fun y => by simp
      | hp k ih =>
        have hnext := (hsh_mp (k : ℝ)).quasiMeasurePreserving.ae hper_i
        filter_upwards [ih, hnext] with y hy1 hy2
        push_cast at hy1 ⊢
        rw [add_smul, one_smul, ← add_assoc, hy2, hy1]
      | hn k ih =>
        have hnext := (hsh_mp (-(k : ℝ) - 1)).quasiMeasurePreserving.ae hper_i
        filter_upwards [ih, hnext] with y hy1 hy2
        push_cast at hy1 ⊢
        have e : y + (-(k : ℝ) - 1) • planeDir 0 + planeDir 0 = y + (-(k : ℝ)) • planeDir 0 := by module
        rw [e] at hy2; rw [← hy2, hy1]
    have hsub_s : strip01 ∩ reg0.strip ⊆ reg0.period := fun y ⟨hy0, hys⟩ => by
      refine ⟨hy0.1, hy0.2, ?_⟩
      rw [show reg0 = (dirA b_dir).region (stA N b_dir) from hreg0, strip_eq] at hys
      rw [show reg0 = (dirA b_dir).region (stA N b_dir) from hreg0]
      cases b_dir with
      | true =>
        simp only [dirA, stA, EndDirection.region, CylinderRegion.period, sg, ↓reduceIte, one_mul, mem_setOf_eq] at hys ⊢
        linarith
      | false =>
        simp only [dirA, stA, EndDirection.region, CylinderRegion.period, sg, Bool.false_eq_true, ↓reduceIte, neg_one_mul, mem_setOf_eq] at hys ⊢
        linarith
    have hae_s0 : ∀ᵐ y ∂volume.restrict (strip01 ∩ reg0.strip),
        tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀ y i = 0 :=
      ae_mono (Measure.restrict_mono hsub_s le_rfl) hae_f_per
    let stripN : ℤ → Set PlaneCoord := fun n => (fun y : PlaneCoord => y - (n : ℝ) • planeDir 0) ⁻¹' strip01
    have hmeas_stripN : ∀ n : ℤ, MeasurableSet (stripN n) := fun n =>
      measurableSet_strip01.preimage (continuous_id.sub continuous_const).measurable
    have hae_n : ∀ n : ℤ, ∀ᵐ y ∂volume.restrict (stripN n ∩ reg0.strip),
        tgtWeighted D (1 / 2) δ (t₁ + (-1 : ℝ) • t₂) b₀ y i = 0 := by
      intro n
      have h1 := (ae_restrict_iff' (measurableSet_strip01.inter reg0.isOpen_strip.measurableSet)).1 hae_s0
      have hmp' := measurePreserving_add_right volume ((-(n : ℝ)) • planeDir 0)
      have h2 := hmp'.quasiMeasurePreserving.ae h1
      have h3 := (ae_restrict_iff' reg0.isOpen_strip.measurableSet).1 (hper_int (-n))
      refine (ae_restrict_iff' ((hmeas_stripN n).inter reg0.isOpen_strip.measurableSet)).2 ?_
      filter_upwards [h2, h3] with y hy2 hy3 ⟨hmem1, hmem2⟩
      have hy_eq : y + (-(n : ℝ)) • planeDir 0 = y - (n : ℝ) • planeDir 0 := by module
      have hy_strip : y + (-(n : ℝ)) • planeDir 0 ∈ reg0.strip := by
        rw [show reg0 = (dirA b_dir).region (stA N b_dir) from hreg0, strip_eq] at hmem2 ⊢
        change N - 1 < sg b_dir * (y + (-(n : ℝ)) • planeDir 0) 1
        have h1' : (y + (-(n : ℝ)) • planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
        rw [h1']; exact hmem2
      have hval := hy2 ⟨by rw [hy_eq]; exact hmem1, hy_strip⟩
      have hper' := hy3 hmem2
      push_cast at hper'
      rw [← hper']
      exact hval
    have hcov_z : (⋃ n : ℤ, stripN n) = univ := by
      ext y; simp only [mem_iUnion, mem_univ, iff_true]
      refine ⟨⌊y 0⌋, ?_⟩
      show fold y ∈ strip01
      have h0 : (fold y) 0 = Int.fract (y 0) := by
        unfold fold
        have : (y - (⌊y 0⌋ : ℝ) • planeDir 0 : PlaneCoord) 0 = y 0 - (⌊y 0⌋ : ℝ) := by
          simp [planeDir, EuclideanSpace.single_apply]
        rw [this]; rfl
      exact ⟨h0 ▸ Int.fract_nonneg _, h0 ▸ Int.fract_lt_one _⟩
    have hall := ae_all_iff.2 fun n : ℤ =>
      (ae_restrict_iff' ((hmeas_stripN n).inter reg0.isOpen_strip.measurableSet)).1 (hae_n n)
    refine (ae_restrict_iff' reg0.isOpen_strip.measurableSet).2 ?_
    filter_upwards [hall] with y hy hys
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov_z.symm ▸ mem_univ y)
    exact hy n ⟨hn, hys⟩
  filter_upwards [ae_all_iff.2 hcomp0] with y hy
  ext i
  have h1 := hy i
  simp only [tgtWeighted, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
    neg_one_smul, smul_add] at h1 ⊢
  change Real.exp _ • t₁.2 b₀ y i + Real.exp _ • (-t₂.2 b₀ y i) = 0 at h1
  rw [smul_neg] at h1
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h1)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- Existence of a bounded end-localized parametrix `P_end : Y →L[ℝ] W` for `A + B` on a smooth
end-constant Floer cylinder `x`, satisfying exact two-sided identities on the `b₀`-end. -/
theorem exists_endParametrix
    {x : FloerOperatorDatum} [Nontrivial x.raw.target.E]
    (hsm : ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ x.raw.liftMap)
    (hR : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      x.raw.liftMap y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime) else x.raw.q.loop (y 0 : FloerTime))
    (b₀ : Bool)
    {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y)
    (A : W →L[ℝ] Y) (hA : RealizesFloerDerivativeOn ms mt A)
    (B : W →L[ℝ] Y)
    (hB : ∀ w ξ, ms.rel w ξ →
      mt.rel (B w) (axialMulForm x (fun s => -(x.raw.δ / 2) * deriv (halfSmooth b₀) s) ξ)) :
    ∃ (M : ℝ) (P_end : Y →L[ℝ] W)
      (ψ_end χ_end_in χ_end : ℝ → ℝ)
      (M_ψW : W →L[ℝ] W) (M_ψY : Y →L[ℝ] Y)
      (M_χinY : Y →L[ℝ] Y) (M_χW : W →L[ℝ] W) (M_χY : Y →L[ℝ] Y),
      3 ≤ M ∧
      ContDiff ℝ ∞ ψ_end ∧ ContDiff ℝ ∞ χ_end_in ∧ ContDiff ℝ ∞ χ_end ∧
      (∀ s, sg b₀ * s ≤ M + 1 → ψ_end s = 0) ∧
      (∀ s, M + 2 ≤ sg b₀ * s → ψ_end s = 1) ∧
      (∀ s, sg b₀ * s ≤ M + 2 → χ_end_in s = 0) ∧
      (∀ s, M + 3 ≤ sg b₀ * s → χ_end_in s = 1) ∧
      (∀ s, sg b₀ * s ≤ M + 3 → χ_end s = 0) ∧
      (∀ s, M + 4 ≤ sg b₀ * s → χ_end s = 1) ∧
      (∀ w ξ, ms.rel w ξ → ms.rel (M_ψW w) (fun y => ψ_end (y 1) • ξ y)) ∧
      (∀ y η, mt.rel y η → mt.rel (M_ψY y) (fun z => ψ_end (z 1) • η z)) ∧
      (∀ y η, mt.rel y η → mt.rel (M_χinY y) (fun z => χ_end_in (z 1) • η z)) ∧
      (∀ w ξ, ms.rel w ξ → ms.rel (M_χW w) (fun y => χ_end (y 1) • ξ y)) ∧
      (∀ y η, mt.rel y η → mt.rel (M_χY y) (fun z => χ_end (z 1) • η z)) ∧
      M_ψY.comp ((A + B).comp P_end) = M_χinY ∧
      P_end.comp ((A + B).comp M_χW) = M_χW := by
  classical
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  haveI : LocallyCompactSpace ℝ :=
    LocallyCompactSpace.of_hasBasis (fun _ => Metric.nhds_basis_closedBall)
      (fun x r _ => by rw [Real.closedBall_eq_Icc]; exact isCompact_Icc)
  haveI : ProperSpace PlaneCoord := FiniteDimensional.proper ℝ PlaneCoord
  haveI : LocallyCompactSpace PlaneCoord :=
    LocallyCompactSpace.of_hasBasis (fun _ => Metric.nhds_basis_closedBall)
      (fun x r _ => isCompact_closedBall x r)
  haveI : WeaklyLocallyCompactSpace PlaneCoord := inferInstance
  let X := x.raw
  haveI : SecondCountableTopology X.target.M := secondCountable_target X.target
  obtain ⟨R, hR⟩ := hR
  obtain ⟨C⟩ := exists_cylFrame hsm R hR
  obtain ⟨Cn⟩ := (floerConnectionAnalysis X).1.1
  obtain ⟨S2, hS2⟩ := eventually_atTop.1 X.path.atPlus
  obtain ⟨S1, hS1⟩ := eventually_atBot.1 X.path.atMinus
  set T' : ℝ := max C.T (max S2 (-S1)) with hT'
  have hCT : C.T ≤ T' := le_max_left _ _
  have hS2T : S2 ≤ T' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hS1T : -S1 ≤ T' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT0 : 0 < T' := lt_of_lt_of_le C.pos hCT
  set N : ℝ := T' + 3 with hNdef
  have hN : 3 ≤ N := by linarith
  obtain ⟨Atube⟩ : Nonempty (∀ b : Bool, FloerTube (floerOrbitAt X.p X.q b)) :=
    ⟨fun _ => Classical.choice (floerTubeAnalysis.1 _ _)⟩
  have hlift : ∀ (b : Bool) (w : PlaneCoord), T' < sg b * w 1 →
      X.liftMap w = (floerOrbitAt X.p X.q b).loop (w 0 : FloerTime) := by
    intro b w hw
    cases b
    · simp only [sg, Bool.false_eq_true, if_false] at hw
      have h1 : R ≤ |w 1| := by rw [abs_of_neg (by linarith)]; linarith [C.le]
      rw [hR w h1, if_neg (by linarith)]; rfl
    · simp only [sg, if_true] at hw
      have h1 : R ≤ |w 1| := by rw [abs_of_pos (by linarith)]; linarith [C.le]
      rw [hR w h1, if_pos (by linarith)]; rfl
  have hframe : ∀ (b : Bool) (w : PlaneCoord), T' < sg b * w 1 →
      efr C w = efr C (pt (w 0) (sg b * C.T)) := by
    intro b w hw
    refine ContinuousLinearEquiv.ext (funext fun v => ?_)
    show C.F w (reidx C.d v) = C.F (pt (w 0) (sg b * C.T)) (reidx C.d v)
    cases b
    · simp only [sg, Bool.false_eq_true, if_false] at hw ⊢
      rw [neg_one_mul]; exact C.tail_neg w _ (by linarith)
    · simp only [sg, if_true] at hw ⊢
      rw [one_mul]; exact C.tail_pos w _ (by linarith)
  have hham : ∀ (b : Bool) (w : PlaneCoord), T' < sg b * w 1 →
      X.path.H (w 1) = (floerOrbitAt X.p X.q b).H := by
    intro b w hw
    cases b
    · simp only [sg, Bool.false_eq_true, if_false] at hw; exact (hS1 _ (by linarith)).1
    · simp only [sg, if_true] at hw; exact (hS2 _ (by linarith)).1
  have ends : ∀ b : Bool, ∃ E : EndInput C X.δ T' b, E.p = floerOrbitAt X.p X.q b := by
    intro b
    have hJ : X.path.J (sg b * C.T) = if b then X.path.plus else X.path.minus := by
      cases b
      · simp only [sg, Bool.false_eq_true, if_false]; exact C.jminus _ (by linarith)
      · simp only [sg, if_true]; exact C.jplus _ (by linarith)
    have hcomp : X.target.σ.IsCompatibleWith (if b then X.path.plus else X.path.minus) :=
      hJ ▸ X.path.compatible _
    have hl : ∀ t : ℝ, X.liftMap (pt t (sg b * C.T)) =
        (floerOrbitAt X.p X.q b).loop (t : FloerTime) := by
      intro t
      have h1 : R ≤ |pt t (sg b * C.T) 1| := by
        rw [pt_one]; cases b <;> simp [sg, abs_of_pos C.pos, C.le]
      rw [hR _ h1, pt_one, pt_zero]
      cases b
      · rw [if_neg (by simp [sg, C.pos])]; rfl
      · rw [if_pos (by simp [sg, C.pos.le])]; rfl
    have hav : (floerOrbitAt X.p X.q b).avoids (if b then X.path.plus else X.path.minus) X.δ := by
      cases b
      · exact X.small.2.2.2.1
      · exact X.small.2.2.2.2
    obtain ⟨Q⟩ := exists_endPack C (floerOrbitAt X.p X.q b) _ hcomp (sg b * C.T) X.δ hJ hl hav
    exact ⟨⟨_, _, _, Q, ⟨hlift b, hframe b, hham b⟩⟩, rfl⟩
  choose E hE using ends
  set D := cylD C Cn hN (X.k + 2) E with hD
  have hpunct : ∀ a : Bool, D.puncturedTarget a = punct N := punctT C Cn hN (X.k + 2) E
  have hover : ∀ a b : Bool, D.puncturedOverlap a b = punct N := punctO C Cn hN (X.k + 2) E
  have hstripT : ∀ (b : Bool) (y : PlaneCoord), y ∈ ((dirA b).region (stA N b)).strip →
      T' < sg b * y 1 := by
    intro b y hy; rw [strip_eq] at hy; change N - 1 < sg b * y 1 at hy; linarith
  have hsrcP : ∀ (b : Bool) (t : ℝ), esrc C (sg b * C.T) (t + 1) = esrc C (sg b * C.T) t := by
    intro b t; unfold esrc; rw [efr_pt_per]
  have htgtP : ∀ (b : Bool) (t : ℝ), etgt C (sg b * C.T) (t + 1) = etgt C (sg b * C.T) t := by
    intro b t; unfold etgt; rw [efr_pt_per]
  have hptl : ∀ b : Bool, ∀ t : ℝ, X.liftMap (pt t (sg b * C.T)) =
      (floerOrbitAt X.p X.q b).loop (t : FloerTime) := by
    intro b t
    have h1 : R ≤ |pt t (sg b * C.T) 1| := by
      rw [pt_one]; cases b <;> simp [sg, abs_of_pos C.pos, C.le]
    rw [hR _ h1, pt_one, pt_zero]
    cases b
    · rw [if_neg (by simp [sg, C.pos])]; rfl
    · rw [if_pos (by simp [sg, C.pos.le])]; rfl
  have hfrS : ∀ (b : Bool) (t0 : ℝ) (v : Fin (2 * C.d) → ℝ) (u : EuclideanSpace ℝ (Fin (2 * C.d))),
      ContDiffAt ℝ ∞ (fun t : ℝ => toC X ((floerOrbitAt X.p X.q b).loop (t0 : FloerTime))
        ((floerOrbitAt X.p X.q b).loop (t : FloerTime)) (efr C (pt t (sg b * C.T)) u)) t0 := by
    intro b t0 _ u
    set a := (floerOrbitAt X.p X.q b).loop (t0 : FloerTime)
    have hy : X.liftMap (pt t0 (sg b * C.T)) ∈ (extChartAt X.target.I a).source := by
      rw [hptl b t0]; exact mem_extChartAt_source _
    have h := (efr_smooth C a u (pt t0 (sg b * C.T)) hy).comp t0
      (contDiff_pt contDiff_id (contDiff_const (c := sg b * C.T))).contDiffAt
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show toC X a ((floerOrbitAt X.p X.q b).loop (t : FloerTime)) (efr C (pt t (sg b * C.T)) u) =
      toC X a (X.liftMap (pt t (sg b * C.T))) (efr C (pt t (sg b * C.T)) u)
    rw [hptl b t]
  have hstripL : ∀ (b : Bool), ∀ y ∈ ((dirA b).region (stA N b)).strip,
      X.liftMap y = (floerOrbitAt X.p X.q b).loop (y 0 : FloerTime) := fun b y hy =>
    hlift b y (hstripT b y hy)
  let fsrc : ∀ b : Bool, FloerRelativeFrame X (Atube b) (Fin (2 * C.d)) X.k
      ((dirA b).region (stA N b)).strip := fun b =>
    relFrame (Atube b) C (esrc C (sg b * C.T)) (hsrcP b)
      (fun t0 v => hfrS b t0 v ((eu C.d).symm v)) X.k _ (hstripL b)
  let ftgt : ∀ b : Bool, FloerRelativeFrame X (Atube b) (Fin (2 * C.d)) (X.k - 1)
      ((dirA b).region (stA N b)).strip := fun b =>
    relFrame (Atube b) C (etgt C (sg b * C.T)) (htgtP b)
      (fun t0 v => hfrS b t0 v (negJ C.d ((eu C.d).symm v))) (X.k - 1) _ (hstripL b)
  have hsmoothEnd : ∀ (b : Bool) (F : PlaneCoord → (Fin (2 * C.d) → ℝ) ≃L[ℝ] X.target.E)
      (g : (Fin (2 * C.d) → ℝ) → EuclideanSpace ℝ (Fin (2 * C.d))),
      (∀ w ∈ ((dirA b).region (stA N b)).strip, ∀ v, F w v = efr C w (g v)) →
        IsSmoothFrameAlong X ((dirA b).region (stA N b)).strip id F := by
    intro b F g hF P v y hy
    have h := efr_smooth C P.base (g v) y hy.2
    have h2 : ContDiffAt ℝ ∞ (fun w => P.frame (toC X P.base (X.liftMap w) (efr C w (g v)))) y :=
      (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ)).contDiff.contDiffAt.comp y h
    refine h2.contDiffWithinAt.congr (fun w hw => ?_) ?_
    · show P.frame (toC X P.base (X.liftMap w) (F w v)) = _; rw [hF w hw.1]
    · show P.frame (toC X P.base (X.liftMap y) (F y v)) = _; rw [hF y hy.1]
  have hch : ∀ (a b : Bool), a ≠ b → ∀ z ∈ punct N, D.S.change a b z = invc z :=
    fun a b hab z hz => sph_change_ne (rho N) (one_lt_rho hN) hab (punct_ne hz)
  have hch' : ∀ (a : Bool), ∀ z ∈ punct N, D.S.change a a z = z :=
    fun a z hz => sph_change_self (rho N) (one_lt_rho hN) a (punct_norm_lt hz)
  have hnot : ∀ a b : Bool, a ≠ b → b = !a := by
    intro a b hab; cases a <;> cases b <;> first | rfl | exact absurd rfl hab
  let d : FloerEL04Dictionary X D :=
    { endIdx := Equiv.refl Bool
      positive_end := rfl
      negative_end := rfl
      main_ends := fun _ => trivial
      tube := Atube
      inTube := fun b y hy => by
        have h := ((Atube b).log_exp (y 0 : FloerTime) 0 ((Atube b).zero _)).1
        rw [(Atube b).center] at h; rw [hstripL b y hy]; exact h
      endSrc := fsrc
      endTgt := ftgt
      lift := fun a => liftC a
      liftDeriv := fun a => dlift a
      srcFrame := fun a => srcFr C a
      tgtFrame := fun a => tgtFr C a
      smooth_lift := fun a => by rw [hpunct]; exact smooth_liftC a (isOpen_punct N) fun w hw => punct_ne hw
      lift_diffeo := fun a y hy => by rw [hpunct] at hy; exact bij_dlift a (punct_ne hy)
      smooth_srcFrame := fun a => by rw [hpunct]; exact smooth_srcFr C hsm a fun w hw => punct_ne hw
      smooth_tgtFrame := fun a => by rw [hpunct]; exact smooth_tgtFr C hsm a fun w hw => punct_ne hw
      smooth_endSrcFrame := fun b => by
        refine hsmoothEnd b _ (fun v => (eu C.d).symm v) fun w hw v => ?_
        show efr C (pt (w 0) (sg b * C.T)) ((eu C.d).symm v) = _
        rw [← hframe b w (hstripT b w hw)]
      smooth_endTgtFrame := fun b => by
        refine hsmoothEnd b _ (fun v => negJ C.d ((eu C.d).symm v)) fun w hw v => ?_
        show efr C (pt (w 0) (sg b * C.T)) (negJ C.d ((eu C.d).symm v)) = _
        rw [← hframe b w (hstripT b w hw)]
      lift_compat := fun a b y hy => by
        change Bool at a b; rw [hover] at hy
        by_cases hab : a = b
        · subst hab; refine ⟨0, ?_⟩; rw [hch' a y hy, Int.cast_zero, zero_smul, add_zero]
        · rw [hch a b hab y hy, hnot a b hab]; exact liftC_invc a (punct_ne hy)
      lift_inj := fun a b y hy y' hy' h => by
        change Bool at a b; rw [hpunct] at hy hy'
        obtain ⟨m, hm⟩ := h
        have h1 : chg a (liftC a y) = chg a (liftC b y' + (m : ℝ) • planeDir 0) := congrArg (chg a) hm
        rw [chg_liftC a (punct_ne hy), per_int (chg_add_period a)] at h1
        show (sphChart (rho N) (one_lt_rho hN) a).symm y = (sphChart (rho N) (one_lt_rho hN) b).symm y'
        by_cases hab : a = b
        · subst hab; rw [chg_liftC a (punct_ne hy')] at h1; rw [h1]
        · have ha : a = !b := hnot b a (Ne.symm hab)
          have h2 : chg a (liftC b y') = invc y' := by rw [ha, chg_not, chg_liftC b (punct_ne hy')]
          rw [h2] at h1
          rw [h1, sph_symm_ne _ _ a (invc_ne (punct_ne hy')), sph_symm_ne _ _ b (punct_ne hy'), hnot a b hab]
          cases a <;> simp [invc_invc]
      disjoint_strips := by
        show Disjoint ((dirA true).region (stA N true)).strip ((dirA false).region (stA N false)).strip
        refine disjoint_left.2 fun y h1 h2 => ?_
        rw [strip_eq] at h1 h2
        change N - 1 < sg true * y 1 at h1; change N - 1 < sg false * y 1 at h2
        simp only [sg, if_true, Bool.false_eq_true, if_false] at h1 h2; linarith
      cover := fun y => by
        by_cases h : N - 1 < |y 1|
        · refine ⟨0, Or.inr ?_⟩
          rw [Int.cast_zero, zero_smul, add_zero]
          by_cases h0 : 0 ≤ y 1
          · refine ⟨true, ?_⟩; show y ∈ ((dirA true).region (stA N true)).strip
            rw [strip_eq]; show N - 1 < sg true * y 1; rw [abs_of_nonneg h0] at h; simpa [sg] using h
          · refine ⟨false, ?_⟩; show y ∈ ((dirA false).region (stA N false)).strip
            rw [strip_eq]; show N - 1 < sg false * y 1; rw [abs_of_neg (not_le.1 h0)] at h; simpa [sg] using h
        · have h' := not_lt.1 h
          have hex : ∃ a : Bool, sg a * y 1 = |y 1| := by
            by_cases h0 : 0 ≤ y 1
            · exact ⟨true, by simp [sg, abs_of_nonneg h0]⟩
            · exact ⟨false, by simp [sg, abs_of_neg (not_le.1 h0)]⟩
          obtain ⟨a, ha⟩ := hex
          have h0 : 0 ≤ sg a * y 1 := ha ▸ abs_nonneg _
          have h1 : sg a * y 1 ≤ N - 1 := ha ▸ h'
          have hle : ‖chg a y‖ ≤ 1 := by
            rw [norm_chg]; refine Real.exp_le_one_iff.2 ?_; have := Real.pi_pos; nlinarith
          have hlt : r0 N < ‖chg a y‖ := not_le.1 fun hle' => by
            have := (norm_chg_le_r0 (N := N) a y).1 hle'; linarith
          have hmem : chg a y ∈ punct N := ⟨hlt, lt_of_le_of_lt hle (one_lt_inv (r0_pos N) (r0_lt_one hN))⟩
          obtain ⟨m, hm⟩ := liftC_chg a y
          refine ⟨m, Or.inl ⟨a, chg a y, ⟨?_, ?_⟩, hm⟩⟩
          · show chg a y ∈ Metric.ball (0 : PlaneCoord) 2; rw [mem_ball_zero_iff]; linarith
          · have h2 : chg a y ∈ D.puncturedTarget a := by rw [hpunct]; exact hmem
            exact h2.2
      collar_lift := fun b y _ => by change Bool at b; exact liftC_chg b y
      collar_exact := fun a b z hz hl => by
        change Bool at a b; rw [hpunct] at hz
        have hz0 := punct_ne hz
        set w := liftC a z
        have hcw : chg a w = z := chg_liftC a hz0
        change w ∈ ((dirA b).region (stA N b)).strip at hl
        rw [strip_eq] at hl; change N - 1 < sg b * w 1 at hl
        have hn : ‖z‖ = Real.exp (-(2 * Real.pi) * (sg a * w 1)) := by rw [← hcw, norm_chg]
        have hlo : -N < sg a * w 1 := by
          have h := hz.2; rw [hn, r0, ← Real.exp_neg, neg_neg, Real.exp_lt_exp] at h
          have := Real.pi_pos; nlinarith
        have hhi : sg a * w 1 < N := by
          have h := hz.1; rw [hn, r0, Real.exp_lt_exp] at h
          have := Real.pi_pos; nlinarith
        have hb : sg b * w 1 < N := by
          have h : sg b = sg a ∨ sg b = -sg a := by cases a <;> cases b <;> simp [sg]
          rcases h with h | h <;> rw [h] <;> linarith
        have hcol : w ∈ ((dirA b).region (stA N b)).collarStrip 1 := by
          refine ⟨?_, ?_⟩ <;> rw [dist_eq] <;> linarith
        show (sphChart (rho N) (one_lt_rho hN) a).symm z ∈
          (sphChart (rho N) (one_lt_rho hN) b).symm ''
            (chg b '' ((dirA b).region (stA N b)).collarStrip 1)
        refine ⟨chg b w, ⟨w, hcol, rfl⟩, ?_⟩
        by_cases hab : a = b
        · subst hab; rw [hcw]
        · have h : chg b w = invc z := by rw [hnot a b hab, chg_not, hcw]
          rw [h, sph_symm_ne _ _ b (invc_ne hz0), sph_symm_ne _ _ a hz0, hnot a b hab]
          cases a <;> simp [invc_invc]
      collar_src := fun b y hy v => by
        change Bool at b
        have hyc : y ∈ ((dirA b).region (stA N b)).collarStrip 1 := hy
        have hyT : T' < sg b * y 1 := by have h1 := hyc.1; rw [dist_eq] at h1; linarith
        obtain ⟨m, hm⟩ := liftC_chg b y
        show (srcFr C b (chg b y)).symm (efr C (pt (y 0) (sg b * C.T)) ((eu C.d).symm v)) =
          (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ).mulVec v
        rw [srcFr_symm_apply, hm, efr_per_int, ← hframe b y hyT,
          ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply, Matrix.one_mulVec]
      collar_tgt := fun b y hy v => by
        change Bool at b
        have hyc : y ∈ ((dirA b).region (stA N b)).collarStrip 1 := hy
        have hyT : T' < sg b * y 1 := by have h1 := hyc.1; rw [dist_eq] at h1; linarith
        obtain ⟨m, hm⟩ := liftC_chg b y
        show (tgtFr C b (chg b y)).symm (efr C (pt (y 0) (sg b * C.T)) (negJ C.d ((eu C.d).symm v))) =
          (rhoM C.d (lam b (chg b y))).mulVec v
        rw [tgtFr_symm_apply C b (chg_ne b y), hm, efr_per_int, ← hframe b y hyT,
          ContinuousLinearEquiv.symm_apply_apply, negJ_apply, map_neg, JmL_JmL, neg_neg,
          ← rhoM_eu, ContinuousLinearEquiv.apply_symm_apply]
      src_compat := fun ξ hξ a b => by
        change Bool at a b; rw [hover]
        filter_upwards [ae_restrict_of_ae (ae_liftC a (ae_periodic_int hξ)),
          ae_restrict_mem (isOpen_punct N).measurableSet] with y hy hmem
        have hy0 := punct_ne hmem
        show (srcFr C b (D.S.change a b y)).symm (ξ (liftC b (D.S.change a b y))) =
          (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ).mulVec ((srcFr C a y).symm (ξ (liftC a y)))
        rw [Matrix.one_mulVec]
        by_cases hab : a = b
        · subst hab; rw [hch' a y hmem]
        · obtain ⟨m, hm⟩ := liftC_invc a hy0
          rw [hch a b hab y hmem, hnot a b hab, srcFr_symm_apply, srcFr_symm_apply, hm, efr_per_int, hy hy0 m]
      tgt_compat := fun η hη _ a b => by
        change Bool at a b; rw [hover]
        filter_upwards [ae_restrict_of_ae (ae_liftC a (ae_periodic_int hη)),
          ae_restrict_mem (isOpen_punct N).measurableSet] with y hy hmem
        have hy0 := punct_ne hmem
        show (tgtFr C b (D.S.change a b y)).symm (η (liftC b (D.S.change a b y)) (planeDir 0)) =
          (tgtT C.d N hN (X.k + 2) a b ((sphChart (rho N) (one_lt_rho hN) a).symm y)).mulVec
            ((tgtFr C a y).symm (η (liftC a y) (planeDir 0)))
        by_cases hab : a = b
        · subst hab
          rw [hch' a y hmem,
            show tgtT C.d N hN (X.k + 2) a a ((sphChart (rho N) (one_lt_rho hN) a).symm y) = 1 from if_pos rfl,
            Matrix.one_mulVec]
        · obtain ⟨m, hm⟩ := liftC_invc a hy0
          have htr : tgtT C.d N hN (X.k + 2) a b ((sphChart (rho N) (one_lt_rho hN) a).symm y) =
              rhoM C.d (-(cxi y) ^ 2) := by
            rw [tgtT, if_neg hab]
            show rhoM C.d (-(cxi (sphChart (rho N) (one_lt_rho hN) a
              ((sphChart (rho N) (one_lt_rho hN) a).symm y))) ^ 2) = _
            rw [sph_change_self _ _ a (punct_norm_lt hmem)]
          have hlam : -(cxi y) ^ 2 * lam a y = lam (!a) (invc y) := by
            have h := lam_invc a hy0; have hc := cxi_ne hy0
            rw [← h, mul_comm (lam (!a) (invc y)), ← mul_assoc, neg_mul_neg,
              mul_inv_cancel₀ (pow_ne_zero 2 hc), one_mul]
          rw [hch a b hab y hmem, htr, hnot a b hab, tgtFr_symm_apply C (!a) (invc_ne hy0),
            tgtFr_symm_apply C a hy0, rhoM_eu, rhoE_rhoE, hlam, hm, efr_per_int, hy hy0 m] }
  have hadm : D.Admissible X.k (1 / 2) X.δ :=
    cylD_admissible C Cn hN (X.k + 2) E hsm le_rfl X.small.1 X.small.2.1 X.small.2.2.1
  have hmatch : d.MatchesDerivative Cn := by
    refine ⟨?_, ?_, ?_⟩
    · intro P
      have h : P.uCoord = uC X P.base := by
        funext y; show X.localMap P.base (floerTS y) = uC X P.base y
        rw [localMap_eq, Function.comp_apply, ← tsE_apply, ContinuousLinearEquiv.symm_apply_apply]
      rw [h]
      exact (contDiffOn_uC hsm P.base).mono fun y hy => P.inPatch (subset_closure hy)
    · intro a; change Bool at a; rw [hpunct]
      exact core_coefficients C Cn hsm (r0_pos N) a fun z hz => ⟨punct_ne hz, punct_half hz⟩
    · intro b; change Bool at b
      exact end_coefficients C Cn hsm (E b).pack.S (sg b * C.T)
        (CylinderRegion.isOpen_strip _) (fun z hz => hframe b z (hstripT b z hz))
        (fun z hz v => Bc_tail C Cn hsm (E b) (hstripT b z hz) v)
  -- Step 2: Obtain EL04 realization `r` and FloerBridge isomorphisms `(es, et)` with `A = et ∘ r.op ∘ es.symm`
  obtain ⟨r⟩ := Rows.cylindrical (Fin (2 * C.d)) D X.k (1 / 2) X.δ hadm
  letI := r.normedS; letI := r.spaceS; letI := r.completeS
  letI := r.normedT; letI := r.spaceT; letI := r.completeT
  obtain ⟨⟨es, hes, _⟩, ⟨et, het, _⟩⟩ := FloerBridge.proved x (Fin (2 * C.d)) D d (1 / 2) hadm r W Y ms mt
  have hA_eq : A = (et : r.Xt →L[ℝ] Y).comp (r.op.comp (es.symm : W →L[ℝ] r.Xs)) := by
    ext w
    set u : r.Xs := es.symm w with hu
    obtain ⟨s, hs⟩ := r.isRealizationS.exists_rep u
    obtain ⟨t, ht⟩ := r.isRealizationT.exists_rep (r.op u)
    have hs_mem := r.isRealizationS.rep_mem u s hs
    have ht_mem := r.isRealizationT.rep_mem (r.op u) t ht
    have hweak : IsWeakImage D (1 / 2) X.δ s t := r.realizes u s t hs ht
    obtain ⟨ξ, hξc, hξs⟩ := exists_src_corr_es hadm d ms hs_mem
    obtain ⟨ζ, hζc, hζt⟩ := exists_tgt_corr_es hadm d mt ht_mem
    have hms_rel : ms.rel w ξ := by
      have h := hes u s ξ hs hξs hξc
      rwa [hu, es.apply_symm_apply] at h
    have hmt_et : mt.rel (et (r.op u)) ζ := het (r.op u) t ζ ht hζt hζc
    have hmt_A : mt.rel (A w) ζ :=
      (hA.weakImage_iff FloerThickening.Bridge.proved hadm hmatch hms_rel hζc hs_mem ht_mem hξs hζt).mp hweak
    exact mt.rel_injective hmt_A hmt_et
  -- Step 3: Spectral gap lower bound for `(E b₀).pack.A` (for `ConstOrbitVanish`)
  set P₀ := (E b₀).pack with hP₀
  have htb := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport.transportBijective
    X.target.I X.target.boundaryless P₀.frame
  obtain ⟨-, A', hA', -, hgap'⟩ := spectralClaim X.target.I X.target.boundaryless P₀.frame htb
  haveI : Nontrivial (EuclideanSpace ℝ (Fin (2 * C.d))) := (efr C 0).toEquiv.nontrivial
  obtain ⟨gap', hgap_is, hbound'⟩ := hgap' inferInstance P₀.nonDegenerate
  have hAA' : A' = P₀.A := P₀.frame.operator_unique hA' P₀.isAsymptotic
  subst hAA'
  have hgap_eq : gap' = P₀.gap := isEndGap.unique _ _ hgap_is P₀.isGap
  subst hgap_eq
  -- Uniqueness lemma for `1`-periodic `L²(strip01)` solutions of `(Dinf L0 0).WeakEquation univ v 0`
  set L0 := (D.endData b₀).limit with hL0
  have hL0_eq : L0 = endLimit C.d P₀.S P₀.hS P₀.hSp := rfl
  have hP0_ell := smoothElliptic_Dinf L0 0 (endLimit_det_a₁ P₀.hS P₀.hSp) (endLimit_elliptic P₀.hS P₀.hSp)
  have huniq_cyl : ∀ (v : PlaneCoord → Fin (2 * C.d) → ℝ),
      (∀ y, v (y + planeDir 0) = v y) →
      (∀ i, Memℒp (fun y => v y i) 2 (volume.restrict strip01)) →
      (Dinf L0 0).WeakEquation univ v 0 →
      v =ᵐ[volume] 0 :=
    uniq_cyl_zero_aux P₀.hS P₀.hSp P₀.limit P₀.selfAdjoint P₀.isGap.1 hbound'
  -- Step 4: Construct the 5 smooth cutoffs and their CLMs on W and Y
  let ψ_end_big : ℝ → ℝ := axialStep b₀ N
  let ψ_end : ℝ → ℝ := axialStep b₀ (N + 1)
  let χ_end_in : ℝ → ℝ := axialStep b₀ (N + 2)
  let χ_end : ℝ → ℝ := axialStep b₀ (N + 3)
  obtain ⟨M1, cp1, cn1, hp1, hn1⟩ := axialStep_const_outside b₀ (N + 1)
  obtain ⟨M2, cp2, cn2, hp2, hn2⟩ := axialStep_const_outside b₀ (N + 2)
  obtain ⟨M3, cp3, cn3, hp3, hn3⟩ := axialStep_const_outside b₀ (N + 3)
  obtain ⟨M_ψW, hM_ψW⟩ := exists_cutAlong_clm ms ψ_end (contDiff_axialStep b₀ (N + 1)) hp1 hn1
  obtain ⟨M_ψY, hM_ψY⟩ := exists_cutForms_clm mt ψ_end (contDiff_axialStep b₀ (N + 1)) hp1 hn1
  obtain ⟨M_χinY, hM_χinY⟩ := exists_cutForms_clm mt χ_end_in (contDiff_axialStep b₀ (N + 2)) hp2 hn2
  obtain ⟨M_χW, hM_χW⟩ := exists_cutAlong_clm ms χ_end (contDiff_axialStep b₀ (N + 3)) hp3 hn3
  obtain ⟨M_χY, hM_χY⟩ := exists_cutForms_clm mt χ_end (contDiff_axialStep b₀ (N + 3)) hp3 hn3
  -- Step 5: Construct `P_end_raw : r.Xt →L[ℝ] r.Xs` directly in EL04 tuple space
  set reg0 := (dirA b₀).region (stA N b₀) with hreg0
  have hk_ge6 : 6 ≤ X.k := hadm.order
  obtain ⟨C_ext, hC_ext_top, h_ext⟩ := end_to_global_sobolev (d := C.d) b₀ (N := N) (X.k - 1) (by omega)
  obtain ⟨C_back, hC_back0, h_back⟩ := global_to_end_sobolev (d := C.d) b₀ (N := N) X.k (by omega)
  -- Extract `m0 : MainOrbitData` from `(D.endData b₀).spectral`
  have hsp_eq : ∃ m0 : MainOrbitData (Fin (2 * C.d)), (D.endData b₀).spectral = .main m0 :=
    ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ := hsp_eq
  obtain ⟨C_cyl, hC_cyl_top, h_cyl⟩ := cylinder_solve_zero D X.k (1 / 2) X.δ hadm b₀ m0 hm0
  -- Zero tuple facts from `r.isRealizationS`
  have h0_relS : r.relS 0 0 := by
    obtain ⟨s0, hs0⟩ := r.isRealizationS.exists_rep 0
    simpa using r.isRealizationS.rel_smul (0 : ℝ) 0 s0 hs0
  have h0_memS : (0 : SrcTuple D) ∈ srcSections D X.k (1 / 2) X.δ :=
    r.isRealizationS.rep_mem 0 0 h0_relS
  have h0_normS : srcNorm D X.k (0 : SrcTuple D) = 0 := by
    have h := r.isRealizationS.norm_rep 0 0 h0_relS
    rw [norm_zero] at h; exact h.symm
  have h0_core_norm : D.puncturedSobolevNorm X.k 2 (0 : SectionFamily D.A (Fin (2 * C.d))) = 0 := by
    have hnn1 : 0 ≤ D.puncturedSobolevNorm X.k 2 (0 : SectionFamily D.A (Fin (2 * C.d))) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ ∑ e : D.E, ((∑ i : Fin (2 * C.d), |(0 : D.E → Fin (2 * C.d) → ℝ) e i|) +
        endSobolevNormVec (D.endData e).region X.k (0 : PlaneCoord → Fin (2 * C.d) → ℝ)) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    unfold srcNorm at h0_normS
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, abs_zero, Finset.sum_const_zero,
      zero_add] at h0_normS hnn2
    linarith
  have h0_end_norm : ∀ e : D.E,
      endSobolevNormVec (D.endData e).region X.k (0 : PlaneCoord → Fin (2 * C.d) → ℝ) = 0 := fun e => by
    refine Finset.sum_eq_zero fun (i : Fin (2 * C.d)) _ => ?_
    have hzero_jet : HasEndWeakJet (D.endData e).region X.k
        (fun y => (0 : PlaneCoord → Fin (2 * C.d) → ℝ) y i) 0 := by
      intro ab _
      have hz_word : ∀ (wd : List PlaneCoord), chartWeakDerivWord (D.endData e).region.strip wd 0 0 := fun wd => by
        induction wd with
        | nil => exact EventuallyEq.rfl
        | cons dir wd' ih => refine ⟨0, ih, locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ => by simp⟩
      exact ⟨hz_word _, by simp⟩
    have h := endNorm_eq hzero_jet
    change endSobolevNorm (D.endData e).region X.k (fun y => (0 : PlaneCoord → Fin (2 * C.d) → ℝ) y i) = _ at h
    rw [h]; simp [endJetNormPow]
  -- Total operator bound constant `C_op`
  set C_en : ℝ≥0∞ := C_cyl * ENNReal.ofReal 4 * C_ext with hC_en
  have hC_en_top : C_en ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC_cyl_top ENNReal.ofReal_ne_top) hC_ext_top
  set C_op : ℝ := C_back * Real.sqrt C_en.toReal with hC_op
  have hC_op0 : 0 ≤ C_op := mul_nonneg hC_back0 (Real.sqrt_nonneg _)
  -- Helper: two target tuples representing the same `y_t : r.Xt` agree a.e. on `reg0.strip`
  have htgt_ae_eq : ∀ {y_t : r.Xt} {t₁ t₂ : TgtTuple D}, r.relT y_t t₁ → r.relT y_t t₂ →
      tgtWeighted D (1 / 2) X.δ t₁ b₀ =ᵐ[volume.restrict reg0.strip]
        tgtWeighted D (1 / 2) X.δ t₂ b₀ :=
    fun ht₁ ht₂ => tgt_ae_eq_aux hk_ge6 D r b₀ b₀ rfl ht₁ ht₂
  -- Existence & uniqueness of the solution for any `y_t : r.Xt`
  have hsolve_raw : ∀ y_t : r.Xt,
      ∃ (x_s : r.Xs) (u : PlaneCoord → Fin (2 * C.d) → ℝ),
        (∀ y, u (y + planeDir 0) = u y) ∧
        (∀ i, Memℒp (fun y => u y i) 2 (volume.restrict strip01)) ∧
        (∀ t, r.relT y_t t →
          (endOp C.d P₀.S).WeakEquation reg0.strip u (fun y => χ_end_in (y 1) • tgtWeighted D (1 / 2) X.δ t b₀ y) ∧
          (endOp C.d P₀.S).WeakEquation {y : PlaneCoord | sg b₀ * y 1 < N + 2} u 0) ∧
        r.relS x_s (0, (0, fun e => if e = b₀ then (fun y => ψ_end_big (y 1) • u y) else 0)) ∧
        ‖x_s‖ ≤ C_op * ‖y_t‖ := by
    intro y_t
    obtain ⟨t₀, ht₀⟩ := r.isRealizationT.exists_rep y_t
    have ht₀_mem := r.isRealizationT.rep_mem y_t t₀ ht₀
    have hf_sob : IsEndSobolevVec reg0 (X.k - 1) (tgtWeighted D (1 / 2) X.δ t₀ b₀) := ht₀_mem.2.1 b₀
    have hf_le : endSobolevNormVec reg0 (X.k - 1) (tgtWeighted D (1 / 2) X.δ t₀ b₀) ≤ ‖y_t‖ := by
      rw [r.isRealizationT.norm_rep y_t t₀ ht₀]
      unfold tgtNorm
      have h1 : 0 ≤ D.puncturedSobolevNorm (X.k - 1) 2 t₀.1 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      have h2 := Finset.single_le_sum
        (f := fun e : D.E => endSobolevNormVec (D.endData e).region (X.k - 1) (tgtWeighted D (1 / 2) X.δ t₀ e))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b₀)
      change endSobolevNormVec reg0 (X.k - 1) (tgtWeighted D (1 / 2) X.δ t₀ b₀) ≤ _ at h2
      linarith
    obtain ⟨g, G, hg_per, hg_aesm, hg_strip, hg_V₂, hG, hG_bd⟩ := h_ext _ hf_sob
    -- Scale `g, G` by `2` for `Dinf L0 0`
    let g2 : PlaneCoord → Fin (2 * C.d) → ℝ := (2 : ℝ) • g
    let G2 : Fin (2 * C.d) → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y => 2 * G i ab y
    have hG2 : ∀ i, ∀ ab ∈ chartMultiIndices (X.k - 1),
        chartWeakDerivWord univ (chartDirectionWord ab) (fun y => g2 y i) (G2 i ab) ∧
        Memℒp (G2 i ab) 2 (volume.restrict strip01) := by
      intro i ab hab
      refine ⟨?_, (hG i ab hab).2.const_mul 2⟩
      have hsc : ∀ (v : List PlaneCoord) {f₁ h₁ : PlaneCoord → ℝ},
          chartWeakDerivWord univ v f₁ h₁ →
          chartWeakDerivWord univ v (fun y => 2 * f₁ y) (fun y => 2 * h₁ y) := by
        intro v
        induction v with
        | nil =>
          intro f₁ h₁ hw; filter_upwards [hw] with y hy; simp [hy]
        | cons dir v' ih =>
          rintro f₁ h₁ ⟨m, hmv, hmd⟩
          refine ⟨fun y => 2 * m y, ih hmv, ?_⟩
          refine ⟨fun x hx => ?_, fun x hx => ?_, fun φ hφ => ?_⟩
          · obtain ⟨t, ht, hti⟩ := hmd.1 x hx; exact ⟨t, ht, hti.const_mul 2⟩
          · obtain ⟨t, ht, hti⟩ := hmd.2.1 x hx; exact ⟨t, ht, hti.const_mul 2⟩
          have hid := hmd.2.2 φ hφ
          have h1 : (∫ x in univ, (2 * m x) * fderiv ℝ φ x dir) =
              2 * ∫ x in univ, m x * fderiv ℝ φ x dir := by
            rw [← integral_mul_left]; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
          have h2 : (∫ x in univ, (2 * h₁ x) * φ x) = 2 * ∫ x in univ, h₁ x * φ x := by
            rw [← integral_mul_left]; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
          rw [h1, h2, hid]; ring
      exact hsc _ (hG i ab hab).1
    obtain ⟨u, H, hu_per, hu_weak, hH, hH_bd⟩ :=
      h_cyl g2 (fun y => by simp [g2, hg_per y]) (fun i => (hg_aesm i).const_mul 2) G2 hG2
    have hG2_sum : ∑ i, ∑ ab ∈ chartMultiIndices (X.k - 1), ∫⁻ y in strip01, ‖G2 i ab y‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal 4 * ∑ i, ∑ ab ∈ chartMultiIndices (X.k - 1), ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ab _ => le_of_eq ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      simp only [G2, Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      congr 1
      rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)]; norm_num
    have hH_le : ∑ i, ∑ ab ∈ chartMultiIndices X.k, ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2 : ℝ) ≤
        C_en * ENNReal.ofReal (‖y_t‖ ^ 2) := by
      refine hH_bd.trans ?_
      refine (mul_le_mul_left' hG2_sum C_cyl).trans ?_
      rw [← mul_assoc]
      refine (mul_le_mul_left' hG_bd _).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_left' (ENNReal.ofReal_le_ofReal ?_) _
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hf_le 2
    have hH_fin : ∑ i, ∑ ab ∈ chartMultiIndices X.k, ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2 : ℝ) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hC_en_top ENNReal.ofReal_ne_top) hH_le
    obtain ⟨hcut_sob, hcut_bd⟩ := h_back u H hu_per hH hH_fin
    -- Build `s_out : SrcTuple D`
    let s_out : SrcTuple D := (0, (0, fun e => if e = b₀ then (fun y => ψ_end_big (y 1) • u y) else 0))
    have hs_out_mem : s_out ∈ srcSections D X.k (1 / 2) X.δ := by
      refine ⟨h0_memS.1, fun _ _ => rfl, fun e => ?_, fun e => ?_⟩
      · by_cases he : e = b₀
        · subst he; simpa [s_out] using hcut_sob
        · simpa [s_out, he] using h0_memS.2.2.1 e
      · by_cases he : e = b₀
        · subst he
          filter_upwards [ae_restrict_mem (CylinderRegion.isOpen_collarStrip _ 1).measurableSet] with y hy
          have hy1 : sg e * y 1 < N := by
            have h2 := hy.2; rw [dist_eq] at h2; linarith
          have hz : ψ_end_big (y 1) = 0 := axialStep_zero e N (le_of_lt hy1)
          simp [s_out, srcEndExpr, hz]
        · filter_upwards with y
          simp [s_out, he, srcEndExpr]
    obtain ⟨x_s, hx_s⟩ := r.isRealizationS.surj s_out hs_out_mem
    have hx_norm : ‖x_s‖ ≤ C_op * ‖y_t‖ := by
      rw [r.isRealizationS.norm_rep x_s s_out hx_s]
      have hsn : srcNorm D X.k s_out = endSobolevNormVec reg0 X.k (fun y => ψ_end_big (y 1) • u y) := by
        unfold srcNorm
        rw [h0_core_norm, zero_add]
        have hsum : ∑ e : Bool, ((∑ i : Fin (2 * C.d), |(0 : Bool → Fin (2 * C.d) → ℝ) e i|) +
            endSobolevNormVec (D.endData e).region X.k (s_out.2.2 e)) =
            endSobolevNormVec reg0 X.k (fun y => ψ_end_big (y 1) • u y) := by
          rw [Fintype.sum_eq_single b₀ fun e hne => by
            simp only [s_out, hne, ↓reduceIte, Pi.zero_apply, abs_zero, Finset.sum_const_zero, zero_add]
            exact h0_end_norm e]
          simp only [s_out, ↓reduceIte, Pi.zero_apply, abs_zero, Finset.sum_const_zero, zero_add]
          rfl
        exact hsum
      rw [hsn]
      refine hcut_bd.trans ?_
      have hr : ((∑ i, ∑ ab ∈ chartMultiIndices X.k, ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2 : ℝ)) ^
          (1 / (2 : ℝ))).toReal ≤ Real.sqrt C_en.toReal * ‖y_t‖ := by
        have h1 : (∑ i, ∑ ab ∈ chartMultiIndices X.k, ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
            (C_en * ENNReal.ofReal (‖y_t‖ ^ 2)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hH_le (by norm_num)
        have h2 : (C_en * ENNReal.ofReal (‖y_t‖ ^ 2)) ^ (1 / (2 : ℝ)) =
            C_en ^ (1 / (2 : ℝ)) * ENNReal.ofReal ‖y_t‖ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg ‖y_t‖) (by norm_num),
            ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
        have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC_en_top)
          ENNReal.ofReal_ne_top) (h1.trans_eq h2)
        have h4 : (C_en ^ (1 / (2 : ℝ)) * ENNReal.ofReal ‖y_t‖).toReal = Real.sqrt C_en.toReal * ‖y_t‖ := by
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
            ENNReal.toReal_ofReal (norm_nonneg _)]
        exact h3.trans_eq h4
      rw [hC_op, mul_assoc]
      exact mul_le_mul_of_nonneg_left hr hC_back0
    have hu_lp : ∀ i, Memℒp (fun y => u y i) 2 (volume.restrict strip01) := fun i => by
      have h00 : (0, 0) ∈ chartMultiIndices X.k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      have hae0 : (fun y => u y i) =ᵐ[volume] H i (0, 0) := by
        have h := hH i (0, 0) h00
        change (fun y => u y i) =ᵐ[volume.restrict univ] H i (0, 0) at h
        rwa [Measure.restrict_univ] at h
      have hlt : ∫⁻ y in strip01, ‖H i (0, 0) y‖ₑ ^ (2 : ℝ) < ⊤ :=
        lt_of_le_of_lt ((Finset.single_le_sum (f := fun ab => ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2 : ℝ))
            (fun _ _ => zero_le') h00).trans
          (Finset.single_le_sum (f := fun j => ∑ ab ∈ chartMultiIndices X.k, ∫⁻ y in strip01, ‖H j ab y‖ₑ ^ (2 : ℝ))
            (fun _ _ => zero_le') (Finset.mem_univ i)))
          (lt_top_iff_ne_top.2 hH_fin)
      have hmH : AEStronglyMeasurable (H i (0, 0)) (volume.restrict strip01) := by
        have h1 : AEStronglyMeasurable (fun y => u y i) volume := by
          have h0 := (locInt_apply isOpen_univ hu_weak.1 i).aestronglyMeasurable
          rwa [Measure.restrict_univ] at h0
        exact (h1.congr hae0).mono_measure Measure.restrict_le_self
      have hH_lp : Memℒp (H i (0, 0)) 2 (volume.restrict strip01) := by
        refine ⟨hmH, ?_⟩
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
      exact hH_lp.ae_eq (ae_restrict_of_ae hae0.symm)
    have hu_endOp : (endOp C.d P₀.S).WeakEquation univ u g :=
      (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).2 hu_weak
    refine ⟨x_s, u, hu_per, hu_lp, fun t ht => ?_, hx_s, hx_norm⟩
    -- Any other rep `t` of `y_t` agrees a.e. with `t₀` on `reg0.strip`
    have ht_eq : tgtWeighted D (1 / 2) X.δ t b₀ =ᵐ[volume.restrict reg0.strip]
        tgtWeighted D (1 / 2) X.δ t₀ b₀ := htgt_ae_eq ht ht₀
    constructor
    · refine weakEquation_congr _ reg0.isOpen_strip
        (weakEquation_mono _ isOpen_univ (subset_univ _) hu_endOp) EventuallyEq.rfl ?_
      filter_upwards [hg_strip, ht_eq] with y hy1 hy2
      rw [hy1, hy2]
    · have hV₂_open : IsOpen {y : PlaneCoord | sg b₀ * y 1 < N + 2} :=
        isOpen_lt (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
          continuous_const
      exact weakEquation_congr _ hV₂_open
        (weakEquation_mono _ isOpen_univ (subset_univ _) hu_endOp) EventuallyEq.rfl hg_V₂
  -- Package `P_end_raw : r.Xt →L[ℝ] r.Xs` using `choose` and uniqueness via `huniq_cyl`
  have hP0_ell_on : ∀ U, (Dinf L0 0).SmoothEllipticOn U := fun U =>
    ⟨fun d i j m => (hP0_ell.1 d i j m).mono (subset_univ _),
      fun i j m => (hP0_ell.2.1 i j m).mono (subset_univ _),
      fun x _ => hP0_ell.2.2 x (mem_univ x)⟩
  choose f_raw u_raw hu_per hu_lp hu_eq hf_rel hf_bd using hsolve_raw
  have hf_unique : ∀ (y_t : r.Xt) (u₁ u₂ : PlaneCoord → Fin (2 * C.d) → ℝ),
      (∀ y, u₁ (y + planeDir 0) = u₁ y) → (∀ y, u₂ (y + planeDir 0) = u₂ y) →
      (∀ i, Memℒp (fun y => u₁ y i) 2 (volume.restrict strip01)) →
      (∀ i, Memℒp (fun y => u₂ y i) 2 (volume.restrict strip01)) →
      (∀ t, r.relT y_t t →
        (endOp C.d P₀.S).WeakEquation reg0.strip u₁ (fun y => χ_end_in (y 1) • tgtWeighted D (1 / 2) X.δ t b₀ y) ∧
        (endOp C.d P₀.S).WeakEquation {y : PlaneCoord | sg b₀ * y 1 < N + 2} u₁ 0) →
      (∀ t, r.relT y_t t →
        (endOp C.d P₀.S).WeakEquation reg0.strip u₂ (fun y => χ_end_in (y 1) • tgtWeighted D (1 / 2) X.δ t b₀ y) ∧
        (endOp C.d P₀.S).WeakEquation {y : PlaneCoord | sg b₀ * y 1 < N + 2} u₂ 0) →
      u₁ =ᵐ[volume] u₂ := by
    intro y_t u₁ u₂ hp1 hp2 hlp1 hlp2 he1 he2
    obtain ⟨t, ht⟩ := r.isRealizationT.exists_rep y_t
    have hV₂_open : IsOpen {y : PlaneCoord | sg b₀ * y 1 < N + 2} :=
      isOpen_lt (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
        continuous_const
    have hw_strip : (Dinf L0 0).WeakEquation reg0.strip (u₁ - u₂) 0 := by
      have h1 := (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).1 (he1 t ht).1
      have h2 := (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).1 (he2 t ht).1
      have hsub := weakEquation_add (Dinf L0 0) reg0.isOpen_strip
        (hP0_ell_on _) h1 (weakEquation_smul (Dinf L0 0) (-1) h2)
      refine weakEquation_congr _ reg0.isOpen_strip hsub ?_ ?_
      · exact Eventually.of_forall fun y => by simp [sub_eq_add_neg]
      · exact Eventually.of_forall fun y => by simp [neg_one_smul]
    have hw_V₂ : (Dinf L0 0).WeakEquation {y : PlaneCoord | sg b₀ * y 1 < N + 2} (u₁ - u₂) 0 := by
      have h1 := (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).1 (he1 t ht).2
      have h2 := (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).1 (he2 t ht).2
      have hsub := weakEquation_add (Dinf L0 0) hV₂_open
        (hP0_ell_on _) h1 (weakEquation_smul (Dinf L0 0) (-1) h2)
      refine weakEquation_congr _ hV₂_open hsub ?_ ?_
      · exact Eventually.of_forall fun y => by simp [sub_eq_add_neg]
      · exact Eventually.of_forall fun y => by simp [neg_one_smul]
    -- Glue `(Dinf L0 0).WeakEquation univ (u₁ - u₂) 0` from `reg0.strip` and `V₂`
    -- using explicit smooth axial partition `{ρ, 1 - ρ}` with `ρ = axialStep b₀ N`!
    have hw_univ : (Dinf L0 0).WeakEquation univ (u₁ - u₂) 0 := by
      let ρ : PlaneCoord → ℝ := fun y => axialStep b₀ N (y 1)
      have hρ_sm : ContDiff ℝ ∞ ρ :=
        (contDiff_axialStep b₀ N).comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
      have hcov : reg0.strip ∪ {y : PlaneCoord | sg b₀ * y 1 < N + 2} = univ := by
        ext y; simp only [mem_union, mem_univ, iff_true, hreg0, strip_eq, mem_setOf_eq]
        rcases lt_or_ge (N - 1) (sg b₀ * y 1) with h | h
        · left; exact h
        · right; linarith
      have hloc_v : LocallyIntegrableOn (u₁ - u₂) univ volume := by
        intro x _
        rcases (hcov.symm ▸ mem_univ x : x ∈ reg0.strip ∪ {y : PlaneCoord | sg b₀ * y 1 < N + 2}) with h1 | h2
        · obtain ⟨s, hs, hi⟩ := hw_strip.1 x h1
          exact ⟨s ∩ reg0.strip, nhdsWithin_le_nhds (Filter.inter_mem
            (by rwa [nhdsWithin_eq_nhds.2 (reg0.isOpen_strip.mem_nhds h1)] at hs)
            (reg0.isOpen_strip.mem_nhds h1)), hi.mono_set inter_subset_left⟩
        · obtain ⟨s, hs, hi⟩ := hw_V₂.1 x h2
          exact ⟨s ∩ {y : PlaneCoord | sg b₀ * y 1 < N + 2}, nhdsWithin_le_nhds (Filter.inter_mem
            (by rwa [nhdsWithin_eq_nhds.2 (hV₂_open.mem_nhds h2)] at hs)
            (hV₂_open.mem_nhds h2)), hi.mono_set inter_subset_left⟩
      refine ⟨hloc_v, locallyIntegrableOn_zero, fun b φ hφ => ?_⟩
      let φ₁ : PlaneCoord → ℝ := fun y => ρ y * φ y
      let φ₂ : PlaneCoord → ℝ := fun y => (1 - ρ y) * φ y
      have hφ₁ : IsChartTestFunction reg0.strip φ₁ := by
        refine ⟨fun m => (hρ_sm.of_le (by exact_mod_cast le_top)).mul (hφ.1 m),
          hφ.2.1.mul_left, ?_⟩
        refine (closure_minimal (t := {y : PlaneCoord | N ≤ sg b₀ * y 1}) (fun y hy => ?_)
          (isClosed_le continuous_const
            ((continuous_const (y := sg b₀)).mul
              (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous))).trans ?_
        · by_contra hlt
          have h0 : ρ y = 0 := axialStep_zero b₀ N (le_of_lt (not_le.1 hlt))
          exact hy (by simp [φ₁, h0])
        · intro y hy; rw [strip_eq]; change N - 1 < sg b₀ * y 1; linarith [show N ≤ sg b₀ * y 1 from hy]
      have hφ₂ : IsChartTestFunction {y : PlaneCoord | sg b₀ * y 1 < N + 2} φ₂ := by
        refine ⟨fun m => ((contDiff_const.sub hρ_sm).of_le (by exact_mod_cast le_top)).mul (hφ.1 m),
          hφ.2.1.mul_left, ?_⟩
        refine (closure_minimal (t := {y : PlaneCoord | sg b₀ * y 1 ≤ N + 1}) (fun y hy => ?_)
          (isClosed_le
            ((continuous_const (y := sg b₀)).mul
              (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
            continuous_const)).trans ?_
        · by_contra hlt
          have h1 : ρ y = 1 := axialStep_one b₀ N (le_of_lt (not_le.1 hlt))
          exact hy (by simp [φ₂, h1])
        · intro y hy; change sg b₀ * y 1 < N + 2; linarith [show sg b₀ * y 1 ≤ N + 1 from hy]
      have hd1 := hw_strip.2.2 b φ₁ hφ₁
      have hd2 := hw_V₂.2.2 b φ₂ hφ₂
      unfold ChartFirstOrder.defect nodeDefectPairing at hd1 hd2 ⊢
      simp only [Pi.zero_apply, zero_mul, integral_zero, sub_zero] at hd1 hd2 ⊢
      have hφ_sum : φ = fun y => φ₁ y + φ₂ y := funext fun y => by simp [φ₁, φ₂]; ring
      have hadj_sum : ∀ y a, (Dinf L0 0).adjointTest b φ y a =
          (Dinf L0 0).adjointTest b φ₁ y a + (Dinf L0 0).adjointTest b φ₂ y a := by
        intro y a
        rw [adjointTest_apply, adjointTest_apply, adjointTest_apply, Fin.sum_univ_two,
          Fin.sum_univ_two, Fin.sum_univ_two]
        have hder : ∀ dir : Fin 2,
            fderiv ℝ (fun z => (Dinf L0 0).A z dir b a * φ z) y (planeDir dir) =
              fderiv ℝ (fun z => (Dinf L0 0).A z dir b a * φ₁ z) y (planeDir dir) +
              fderiv ℝ (fun z => (Dinf L0 0).A z dir b a * φ₂ z) y (planeDir dir) := by
          intro dir
          have hA_d : DifferentiableAt ℝ (fun z => (Dinf L0 0).A z dir b a) y :=
            ((hP0_ell.1 dir b a 1).contDiffAt (isOpen_univ.mem_nhds (mem_univ y))).differentiableAt (by norm_num)
          have h1d : DifferentiableAt ℝ (fun z => (Dinf L0 0).A z dir b a * φ₁ z) y :=
            hA_d.mul ((hφ₁.1 1).differentiable (by norm_num) y)
          have h2d : DifferentiableAt ℝ (fun z => (Dinf L0 0).A z dir b a * φ₂ z) y :=
            hA_d.mul ((hφ₂.1 1).differentiable (by norm_num) y)
          have heq : (fun z => (Dinf L0 0).A z dir b a * φ z) =
              fun z => (Dinf L0 0).A z dir b a * φ₁ z + (Dinf L0 0).A z dir b a * φ₂ z := by
            funext z; rw [hφ_sum]; simp [mul_add]
          rw [heq, fderiv_add h1d h2d, ContinuousLinearMap.add_apply]
        rw [hder 0, hder 1, hφ_sum]; ring
      have hint1 := adjoint_integrable (Dinf L0 0) isOpen_univ hP0_ell hloc_v b
        ⟨hφ₁.1, hφ₁.2.1, subset_univ _⟩
      have hint2 := adjoint_integrable (Dinf L0 0) isOpen_univ hP0_ell hloc_v b
        ⟨hφ₂.1, hφ₂.2.1, subset_univ _⟩
      have heq1 : (∫ x in univ, ∑ a, (u₁ - u₂) x a * (Dinf L0 0).adjointTest b φ₁ x a) = 0 := by
        refine Eq.trans ?_ hd1
        exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.setIntegral_eq_of_vanish
          (subset_univ _) fun x hx => by
            refine Finset.sum_eq_zero fun a _ => ?_
            have hn : x ∉ tsupport φ₁ := fun h => hx (hφ₁.2.2 h)
            have h0 : φ₁ =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.mp hn
            have hz : (Dinf L0 0).adjointTest b φ₁ x a = 0 := by
              rw [adjointTest_apply]
              have hd0 : ∀ dir : Fin 2, fderiv ℝ (fun z => (Dinf L0 0).A z dir b a * φ₁ z) x (planeDir dir) = 0 := by
                intro dir
                have hfev : (fun z => (Dinf L0 0).A z dir b a * φ₁ z) =ᶠ[𝓝 x] 0 := by
                  filter_upwards [h0] with z hz; simp [hz]
                rw [hfev.fderiv_eq]
                change fderiv ℝ (fun _ : PlaneCoord => (0 : ℝ)) x (planeDir dir) = 0
                rw [fderiv_const_apply]; rfl
              simp [h0.self_of_nhds, hd0]
            rw [hz, mul_zero]
      have heq2 : (∫ x in univ, ∑ a, (u₁ - u₂) x a * (Dinf L0 0).adjointTest b φ₂ x a) = 0 := by
        refine Eq.trans ?_ hd2
        exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.setIntegral_eq_of_vanish
          (subset_univ _) fun x hx => by
            refine Finset.sum_eq_zero fun a _ => ?_
            have hn : x ∉ tsupport φ₂ := fun h => hx (hφ₂.2.2 h)
            have h0 : φ₂ =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.mp hn
            have hz : (Dinf L0 0).adjointTest b φ₂ x a = 0 := by
              rw [adjointTest_apply]
              have hd0 : ∀ dir : Fin 2, fderiv ℝ (fun z => (Dinf L0 0).A z dir b a * φ₂ z) x (planeDir dir) = 0 := by
                intro dir
                have hfev : (fun z => (Dinf L0 0).A z dir b a * φ₂ z) =ᶠ[𝓝 x] 0 := by
                  filter_upwards [h0] with z hz; simp [hz]
                rw [hfev.fderiv_eq]
                change fderiv ℝ (fun _ : PlaneCoord => (0 : ℝ)) x (planeDir dir) = 0
                rw [fderiv_const_apply]; rfl
              simp [h0.self_of_nhds, hd0]
            rw [hz, mul_zero]
      have hsplit : (fun x => ∑ a, (u₁ - u₂) x a * (Dinf L0 0).adjointTest b φ x a) =
          fun x => (∑ a, (u₁ - u₂) x a * (Dinf L0 0).adjointTest b φ₁ x a) +
          (∑ a, (u₁ - u₂) x a * (Dinf L0 0).adjointTest b φ₂ x a) := by
        funext x; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by rw [hadj_sum x a, mul_add]
      rw [hsplit, integral_add hint1 hint2, heq1, heq2, add_zero]
    have hz := huniq_cyl (u₁ - u₂) (fun y => by simp [hp1, hp2])
      (fun i => (hlp1 i).sub (hlp2 i)) hw_univ
    filter_upwards [hz] with y hy
    exact sub_eq_zero.1 hy
  -- Helper: two `s_out` tuples with a.e. equal `u` on `reg0.strip` represent the same `x_s : r.Xs`
  have hs_out_ae_eq : ∀ {x₁ x₂ : r.Xs} {v₁ v₂ : PlaneCoord → Fin (2 * C.d) → ℝ},
      r.relS x₁ (0, (0, fun e => if e = b₀ then v₁ else 0)) →
      r.relS x₂ (0, (0, fun e => if e = b₀ then v₂ else 0)) →
      v₁ =ᵐ[volume.restrict reg0.strip] v₂ → x₁ = x₂ := by
    intro x₁ x₂ v₁ v₂ h1 h2 hae
    have hsub := r.isRealizationS.rel_add _ _ _ _ h1 (r.isRealizationS.rel_smul (-1) _ _ h2)
    have hsub_mem := r.isRealizationS.rep_mem _ _ hsub
    have hnorm0 : ‖x₁ + (-1 : ℝ) • x₂‖ = 0 := by
      rw [r.isRealizationS.norm_rep _ _ hsub]
      unfold srcNorm
      have h10 : D.puncturedSobolevNorm X.k 2 ((0, (0, fun e => if e = b₀ then v₁ else 0)) +
          (-1 : ℝ) • (0, (0, fun e => if e = b₀ then v₂ else 0)) : SrcTuple D).1 = 0 := by
        convert h0_core_norm; ext a z i; simp
      refine Eq.trans (congrArg (· + _) h10) ?_
      dsimp only
      rw [zero_add]
      refine Finset.sum_eq_zero fun e _ => ?_
      have h0c : ∑ i : Fin (2 * C.d), |((0, (0, fun e => if e = b₀ then v₁ else 0)) +
          (-1 : ℝ) • (0, (0, fun e => if e = b₀ then v₂ else 0)) : SrcTuple D).2.1 e i| = 0 := by simp
      refine Eq.trans (congrArg (· + _) h0c) ?_
      dsimp only
      rw [zero_add]
      rcases eq_or_ne e b₀ with rfl | he
      · refine Finset.sum_eq_zero fun i _ => ?_
        have hzero_jet : HasEndWeakJet (D.endData e).region X.k
            (fun y => ((0, (0, fun e' => if e' = e then v₁ else 0)) +
              (-1 : ℝ) • (0, (0, fun e' => if e' = e then v₂ else 0)) : SrcTuple D).2.2 e y i) 0 := by
          intro ab hab
          have hz_word : ∀ (w : List PlaneCoord), chartWeakDerivWord reg0.strip w 0 0 := fun w => by
            induction w with
            | nil => exact EventuallyEq.rfl
            | cons dir w' ih => refine ⟨0, ih, locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ => by simp⟩
          refine ⟨chartWeakDerivWord_source_congr reg0.isOpen_strip _ (hz_word _) ?_, by simp⟩
          filter_upwards [hae] with y hy; simp [hy]
        change endSobolevNorm (D.endData e).region X.k _ = 0
        exact (endNorm_eq hzero_jet).trans (by simp [endJetNormPow])
      · convert h0_end_norm e using 1
        congr 1
        funext y
        simp [he]
    rw [norm_eq_zero, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hnorm0
    exact hnorm0
  -- Linearity of `f_raw`
  let L_raw : r.Xt →ₗ[ℝ] r.Xs :=
    { toFun := f_raw
      map_add' := fun y₁ y₂ => by
        have hper_s : ∀ y, (u_raw y₁ + u_raw y₂) (y + planeDir 0) = (u_raw y₁ + u_raw y₂) y := fun y => by
          simp [hu_per y₁ y, hu_per y₂ y]
        have hlp_s : ∀ i, Memℒp (fun y => (u_raw y₁ + u_raw y₂) y i) 2 (volume.restrict strip01) := fun i =>
          (hu_lp y₁ i).add (hu_lp y₂ i)
        have heq_s : ∀ t, r.relT (y₁ + y₂) t →
            (endOp C.d P₀.S).WeakEquation reg0.strip (u_raw y₁ + u_raw y₂)
              (fun y => χ_end_in (y 1) • tgtWeighted D (1 / 2) X.δ t b₀ y) ∧
            (endOp C.d P₀.S).WeakEquation {y : PlaneCoord | sg b₀ * y 1 < N + 2} (u_raw y₁ + u_raw y₂) 0 := by
          intro t ht
          obtain ⟨t₁, ht₁⟩ := r.isRealizationT.exists_rep y₁
          obtain ⟨t₂, ht₂⟩ := r.isRealizationT.exists_rep y₂
          have h12 := r.isRealizationT.rel_add _ _ _ _ ht₁ ht₂
          have hV₂_open : IsOpen {y : PlaneCoord | sg b₀ * y 1 < N + 2} :=
            isOpen_lt (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
              continuous_const
          have h12_eq : (fun y => χ_end_in (y 1) • tgtWeighted D (1 / 2) X.δ (t₁ + t₂) b₀ y) =ᵐ[volume.restrict reg0.strip]
              (fun y => χ_end_in (y 1) • tgtWeighted D (1 / 2) X.δ t b₀ y) :=
            weakEquation_unique (endOp C.d P₀.S) reg0.isOpen_strip
              (hu_eq (y₁ + y₂) (t₁ + t₂) h12).1 (hu_eq (y₁ + y₂) t ht).1
          constructor
          · have h1d := (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).1 (hu_eq y₁ t₁ ht₁).1
            have h2d := (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).1 (hu_eq y₂ t₂ ht₂).1
            have had := weakEquation_add (Dinf L0 0) reg0.isOpen_strip
              (hP0_ell_on _) h1d h2d
            have had' : (Dinf L0 0).WeakEquation reg0.strip (u_raw y₁ + u_raw y₂)
                ((2 : ℝ) • fun y => χ_end_in (y 1) • tgtWeighted D (1 / 2) X.δ t b₀ y) := by
              refine weakEquation_congr _ reg0.isOpen_strip had EventuallyEq.rfl ?_
              filter_upwards [h12_eq] with y hy
              simp only [Pi.add_apply, Pi.smul_apply]
              rw [← smul_add, ← hy]
              simp only [tgtWeighted, Prod.snd_add, Pi.add_apply, smul_add]
            exact (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).2 had'
          · have h1d := (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).1 (hu_eq y₁ t₁ ht₁).2
            have h2d := (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).1 (hu_eq y₂ t₂ ht₂).2
            have had := weakEquation_add (Dinf L0 0) hV₂_open
              (hP0_ell_on _) h1d h2d
            have had' : (Dinf L0 0).WeakEquation {y : PlaneCoord | sg b₀ * y 1 < N + 2}
                (u_raw y₁ + u_raw y₂) ((2 : ℝ) • (0 : PlaneCoord → Fin (2 * C.d) → ℝ)) :=
              weakEquation_congr _ hV₂_open had EventuallyEq.rfl
                (Eventually.of_forall fun y => by simp)
            exact (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).2 had'
        have hae := hf_unique (y₁ + y₂) (u_raw (y₁ + y₂)) (u_raw y₁ + u_raw y₂)
          (hu_per _) hper_s (hu_lp _) hlp_s (hu_eq _) heq_s
        have hrel_sum : r.relS (f_raw y₁ + f_raw y₂)
            (0, (0, fun e => if e = b₀ then (fun y => ψ_end_big (y 1) • (u_raw y₁ + u_raw y₂) y) else 0)) := by
          have h := r.isRealizationS.rel_add _ _ _ _ (hf_rel y₁) (hf_rel y₂)
          convert h using 1
          ext1; · simp
          ext1; · simp
          funext e y; simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp [smul_add]
        exact hs_out_ae_eq (hf_rel (y₁ + y₂)) hrel_sum
          ((ae_restrict_of_ae hae).mono fun y hy => by simp [hy])
      map_smul' := fun c y₁ => by
        have hper_s : ∀ y, (c • u_raw y₁) (y + planeDir 0) = (c • u_raw y₁) y := fun y => by
          simp [hu_per y₁ y]
        have hlp_s : ∀ i, Memℒp (fun y => (c • u_raw y₁) y i) 2 (volume.restrict strip01) := fun i =>
          (hu_lp y₁ i).const_mul c
        have heq_s : ∀ t, r.relT (c • y₁) t →
            (endOp C.d P₀.S).WeakEquation reg0.strip (c • u_raw y₁)
              (fun y => χ_end_in (y 1) • tgtWeighted D (1 / 2) X.δ t b₀ y) ∧
            (endOp C.d P₀.S).WeakEquation {y : PlaneCoord | sg b₀ * y 1 < N + 2} (c • u_raw y₁) 0 := by
          intro t ht
          obtain ⟨t₁, ht₁⟩ := r.isRealizationT.exists_rep y₁
          have hc1 := r.isRealizationT.rel_smul c _ _ ht₁
          have hV₂_open : IsOpen {y : PlaneCoord | sg b₀ * y 1 < N + 2} :=
            isOpen_lt (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
              continuous_const
          have hc1_eq : (fun y => χ_end_in (y 1) • tgtWeighted D (1 / 2) X.δ (c • t₁) b₀ y) =ᵐ[volume.restrict reg0.strip]
              (fun y => χ_end_in (y 1) • tgtWeighted D (1 / 2) X.δ t b₀ y) :=
            weakEquation_unique (endOp C.d P₀.S) reg0.isOpen_strip
              (hu_eq (c • y₁) (c • t₁) hc1).1 (hu_eq (c • y₁) t ht).1
          constructor
          · have h1d := (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).1 (hu_eq y₁ t₁ ht₁).1
            have hsd := weakEquation_smul (Dinf L0 0) c h1d
            have hsd' : (Dinf L0 0).WeakEquation reg0.strip (c • u_raw y₁)
                ((2 : ℝ) • fun y => χ_end_in (y 1) • tgtWeighted D (1 / 2) X.δ t b₀ y) := by
              refine weakEquation_congr _ reg0.isOpen_strip hsd EventuallyEq.rfl ?_
              filter_upwards [hc1_eq] with y hy
              simp only [Pi.smul_apply]
              rw [← hy]
              simp only [tgtWeighted, Prod.smul_snd, Pi.smul_apply]
              rw [smul_comm c (2 : ℝ), smul_comm c (χ_end_in (y 1)), smul_comm c (Real.exp _)]
            exact (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).2 hsd'
          · have h1d := (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).1 (hu_eq y₁ t₁ ht₁).2
            have hsd := weakEquation_smul (Dinf L0 0) c h1d
            have hsd' : (Dinf L0 0).WeakEquation {y : PlaneCoord | sg b₀ * y 1 < N + 2}
                (c • u_raw y₁) ((2 : ℝ) • (0 : PlaneCoord → Fin (2 * C.d) → ℝ)) :=
              weakEquation_congr _ hV₂_open hsd EventuallyEq.rfl
                (Eventually.of_forall fun y => by simp)
            exact (endOp_weakEquation_iff_Dinf_on P₀.hS P₀.hSp).2 hsd'
        have hae := hf_unique (c • y₁) (u_raw (c • y₁)) (c • u_raw y₁)
          (hu_per _) hper_s (hu_lp _) hlp_s (hu_eq _) heq_s
        have hrel_smul : r.relS (c • f_raw y₁)
            (0, (0, fun e => if e = b₀ then (fun y => ψ_end_big (y 1) • (c • u_raw y₁) y) else 0)) := by
          have h := r.isRealizationS.rel_smul c _ _ (hf_rel y₁)
          convert h using 1
          refine Prod.ext (by funext a z; simp [Prod.smul_fst])
            (Prod.ext (by funext e i; simp [Prod.smul_snd]) ?_)
          funext e y; simp only [Prod.smul_snd, Pi.smul_apply]
          by_cases he : e = b₀
          · simp only [he, ↓reduceIte, Pi.smul_apply]; rw [smul_comm c]
          · simp only [he, ↓reduceIte, Pi.zero_apply, smul_zero]
        exact hs_out_ae_eq (hf_rel (c • y₁)) hrel_smul
          ((ae_restrict_of_ae hae).mono fun y hy => by simp [hy]) }
  let P_end_raw : r.Xt →L[ℝ] r.Xs := L_raw.mkContinuous C_op hf_bd
  let P_end : Y →L[ℝ] W := (es : r.Xs →L[ℝ] W).comp (P_end_raw.comp (et.symm : Y →L[ℝ] r.Xt))
  -- Step 6: End cancellation lemma: on `reg0.strip`, `(endOp C.d P₀.S) (s.2.2 b₀) = tgtWeighted t_AB b₀`
  have hAB_end : ∀ (w : W) (s : SrcTuple D) (t_AB : TgtTuple D),
      r.relS (es.symm w) s → r.relT (et.symm ((A + B) w)) t_AB →
      (endOp C.d P₀.S).WeakEquation reg0.strip (s.2.2 b₀) (tgtWeighted D (1 / 2) X.δ t_AB b₀) := by
    intro w s t_AB hs ht_AB
    have hs_mem := r.isRealizationS.rep_mem (es.symm w) s hs
    obtain ⟨t_A, ht_A⟩ := r.isRealizationT.exists_rep (r.op (es.symm w))
    have ht_A_mem := r.isRealizationT.rep_mem _ t_A ht_A
    obtain ⟨t_B, ht_B⟩ := r.isRealizationT.exists_rep (et.symm (B w))
    have ht_B_mem := r.isRealizationT.rep_mem _ t_B ht_B
    have hweak_A : IsWeakImage D (1 / 2) X.δ s t_A := r.realizes (es.symm w) s t_A hs ht_A
    -- Part A: `(endOp C.d P₀.S).WeakEquation reg0.strip (exp (-δ*dist) • s.2.2 b₀) (t_A.2 b₀)`
    have hA_end0 : (endOp C.d P₀.S).WeakEquation reg0.strip
        (fun y => Real.exp (-(X.δ * reg0.distance y)) • s.2.2 b₀ y) (t_A.2 b₀) := by
      have h := hweak_A.2 b₀
      refine weakEquation_congr _ reg0.isOpen_strip h ?_ EventuallyEq.rfl
      refine Eventually.of_forall fun y => ?_
      unfold srcEndExpr
      rw [hs_mem.2.1 b₀ (main_end b₀ d), weight_end d, zero_add, neg_mul]; rfl
    have hA_end : (endOp C.d P₀.S).WeakEquation reg0.strip (s.2.2 b₀)
        (fun y => tgtWeighted D (1 / 2) X.δ t_A b₀ y + ((X.δ * sg b₀) / 2) • s.2.2 b₀ y) := by
      have hmul := endOp_weakEquation_mul_exp P₀.hS P₀.hSp reg0.isOpen_strip
        (X.δ * sg b₀) (-(X.δ * (N - 1))) hA_end0
      have hexp : ∀ y : PlaneCoord,
          Real.exp ((X.δ * sg b₀) * y 1 + -(X.δ * (N - 1))) = Real.exp (X.δ * reg0.distance y) := fun y => by
        congr 1; rw [dist_eq]; ring
      refine weakEquation_congr _ reg0.isOpen_strip hmul ?_ ?_
      · refine Eventually.of_forall fun y => ?_
        dsimp only
        rw [hexp y, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
      · refine Eventually.of_forall fun y => ?_
        dsimp only
        rw [hexp y, smul_add]
        congr 1
        rw [smul_smul, smul_smul]
        congr 1
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    -- Part B: `tgtWeighted t_B b₀ =ᵐ ((X.δ * sg b₀) / 2) • s.2.2 b₀` on `reg0.strip`
    obtain ⟨ξ, hξc, hξs⟩ := exists_src_corr_es hadm d ms hs_mem
    have hms_w : ms.rel w ξ := by
      have h := hes (es.symm w) s ξ hs hξs hξc
      rwa [es.apply_symm_apply] at h
    have hmt_B : mt.rel (B w) (axialMulForm x (fun s => -(X.δ / 2) * deriv (halfSmooth b₀) s) ξ) :=
      hB w ξ hms_w
    obtain ⟨ζ_B, hζ_Bc, hζ_Bt⟩ := exists_tgt_corr_es hadm d mt ht_B_mem
    have hmt_B' : mt.rel (B w) ζ_B := by
      have h := het (et.symm (B w)) t_B ζ_B ht_B hζ_Bt hζ_Bc
      rwa [et.apply_symm_apply] at h
    have hζ_B_ae : ζ_B =ᵐ[volume] axialMulForm x (fun s => -(X.δ / 2) * deriv (halfSmooth b₀) s) ξ :=
      target_rel_ae_eq mt hmt_B' hmt_B
    have hB_end : tgtWeighted D (1 / 2) X.δ t_B b₀ =ᵐ[volume.restrict reg0.strip]
        fun y => ((X.δ * sg b₀) / 2) • s.2.2 b₀ y := by
      filter_upwards [hξs.2 b₀, hζ_Bt.2 b₀, ae_restrict_of_ae hζ_B_ae,
        ae_restrict_mem reg0.isOpen_strip.measurableSet] with y hys hyt hζy hy_strip
      have hy2 : 2 < sg b₀ * y 1 := by
        rw [strip_eq] at hy_strip; change N - 1 < sg b₀ * y 1 at hy_strip; linarith
      have hder : deriv (halfSmooth b₀) (y 1) = sg b₀ := by
        cases b₀ with
        | true =>
          simp only [sg, if_true, one_mul] at hy2 ⊢
          have hev : halfSmooth true =ᶠ[𝓝 (y 1)] id := by
            filter_upwards [Ioi_mem_nhds hy2] with s hs
            exact halfSmooth_true_of_two_le (le_of_lt hs)
          rw [hev.deriv_eq, deriv_id]
        | false =>
          simp only [sg, Bool.false_eq_true, if_false, neg_one_mul] at hy2 ⊢
          have hev : halfSmooth false =ᶠ[𝓝 (y 1)] Neg.neg := by
            filter_upwards [Iio_mem_nhds (show y 1 < -2 by linarith)] with s hs
            exact halfSmooth_false_of_le_neg_two (le_of_lt hs)
          rw [hev.deriv_eq, deriv_neg']
      have hξy : ξ y = (d.endSrc b₀).frame y (Real.exp (-(X.δ * reg0.distance y)) • s.2.2 b₀ y) := by
        have h1 := congrArg ((d.endSrc b₀).frame y) hys
        change _ = (d.endSrcFrame b₀ y) ((d.endSrcFrame b₀ y).symm (ξ y)) at h1
        rw [ContinuousLinearEquiv.apply_symm_apply] at h1
        rw [← h1]
        congr 1; unfold srcEndExpr
        change s.2.1 b₀ + Real.exp (-D.endWeight (1 / 2) x.raw.δ b₀ * (D.endData b₀).region.distance y) • s.2.2 b₀ y = _
        rw [hs_mem.2.1 b₀ (main_end b₀ d), weight_end d, zero_add, neg_mul]; rfl
      have hj : jField X ξ y = (d.endTgt b₀).frame y (-(Real.exp (-(X.δ * reg0.distance y)) • s.2.2 b₀ y)) := by
        unfold jField
        rw [hξy]
        have hJ_eq : X.path.J (y 1) = if b₀ then X.path.plus else X.path.minus := by
          cases b₀ with
          | true =>
            have hT := hstripT true y hy_strip
            simp only [sg, ↓reduceIte, one_mul] at hT
            exact C.jplus (y 1) (by linarith [hCT])
          | false =>
            have hT := hstripT false y hy_strip
            simp only [sg, Bool.false_eq_true, if_false, neg_one_mul] at hT
            exact C.jminus (y 1) (by linarith [hCT])
        have hJ_T : X.path.J (sg b₀ * C.T) = if b₀ then X.path.plus else X.path.minus := by
          cases b₀ with
          | true => exact C.jplus _ (by simp [sg])
          | false => exact C.jminus _ (by simp [sg])
        have hsym : ∀ v, (X.path.J (y 1)).endo (X.liftMap y) ((d.endSrc b₀).frame y v) =
            (d.endTgt b₀).frame y (-v) := fun v => by
          have hl : X.liftMap y = X.liftMap (pt (y 0) (sg b₀ * C.T)) := by
            rw [hstripL b₀ y hy_strip, hptl b₀ (y 0)]
          rw [hl, hJ_eq, ← hJ_T]
          change (X.path.J (sg b₀ * C.T)).endo (X.liftMap (pt (y 0) (sg b₀ * C.T)))
              (efr C (pt (y 0) (sg b₀ * C.T)) ((eu C.d).symm v)) =
            efr C (pt (y 0) (sg b₀ * C.T)) (negJ C.d ((eu C.d).symm (-v)))
          have h1 : (pt (y 0) (sg b₀ * C.T)) 1 = sg b₀ * C.T := by simp [pt, planeDir]
          have hJ_pt : X.path.J (sg b₀ * C.T) = X.path.J (pt (y 0) (sg b₀ * C.T) 1) :=
            congrArg X.path.J h1.symm
          rw [hJ_pt, efr_cplx C (pt (y 0) (sg b₀ * C.T)) ((eu C.d).symm v)]
          congr 1
          rw [negJ_apply, map_neg, map_neg, neg_neg]
          rfl
        exact hsym _
      have hyt' : t_B.2 b₀ y = ((X.δ * sg b₀) / 2) • (Real.exp (-(X.δ * reg0.distance y)) • s.2.2 b₀ y) := by
        change t_B.2 b₀ y = _ at hyt
        rw [hyt, hζy]
        change ((d.endTgt b₀).frame y).symm
          ((-(X.δ / 2) * deriv (halfSmooth b₀) (y 1)) • antiForm x (jField X ξ) y (planeDir 0)) = _
        rw [antiForm_zero, hder, hj, _root_.map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_neg, ← neg_smul]
        congr 1; ring
      unfold tgtWeighted
      rw [weight_end d, hyt', smul_smul, smul_smul]
      congr 1
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      change _ * Real.exp (X.δ * reg0.distance y + -(X.δ * reg0.distance y)) = _
      rw [add_neg_cancel, Real.exp_zero, mul_one]
    -- Combine `t_A + t_B` with `t_AB`: both represent `et.symm ((A + B) w)`
    have hAB_rel : r.relT (et.symm ((A + B) w)) (t_A + t_B) := by
      have h1 : et.symm ((A + B) w) = r.op (es.symm w) + et.symm (B w) := by
        rw [ContinuousLinearMap.add_apply, map_add, hA_eq]
        simp
      rw [h1]
      exact r.isRealizationT.rel_add _ _ _ _ ht_A ht_B
    have ht_AB_eq : tgtWeighted D (1 / 2) X.δ t_AB b₀ =ᵐ[volume.restrict reg0.strip]
        tgtWeighted D (1 / 2) X.δ (t_A + t_B) b₀ := htgt_ae_eq ht_AB hAB_rel
    refine weakEquation_congr _ reg0.isOpen_strip hA_end EventuallyEq.rfl ?_
    filter_upwards [hB_end, ht_AB_eq] with y hyB hyAB
    rw [hyAB, ← hyB]
    simp [tgtWeighted, smul_add]
  -- Step 7: Right identity `M_ψY ∘ (A + B) ∘ P_end = M_χinY`
  have hRight : M_ψY.comp ((A + B).comp P_end) = M_χinY := by
    ext y
    set y_t := et.symm y
    set w := P_end y
    have hw_eq : es.symm w = f_raw y_t := es.symm_apply_apply (f_raw y_t)
    let s_out : SrcTuple D := (0, (0, fun e => if e = b₀ then (fun z => ψ_end_big (z 1) • u_raw y_t z) else 0))
    have hs_out : r.relS (es.symm w) s_out := hw_eq.symm ▸ hf_rel y_t
    obtain ⟨t_y, ht_y⟩ := r.isRealizationT.exists_rep y_t
    obtain ⟨t_AB, ht_AB⟩ := r.isRealizationT.exists_rep (et.symm ((A + B) w))
    have hAB_w := hAB_end w s_out t_AB hs_out ht_AB
    have hu_w := (hu_eq y_t t_y ht_y).1
    have hU_open : IsOpen {z : PlaneCoord | N + 1 < sg b₀ * z 1} :=
      isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
    have hU_sub : {z : PlaneCoord | N + 1 < sg b₀ * z 1} ⊆ reg0.strip := fun z hz => by
      rw [strip_eq]; change N - 1 < sg b₀ * z 1; linarith [show N + 1 < sg b₀ * z 1 from hz]
    have hs_eq_u : s_out.2.2 b₀ =ᵐ[volume.restrict {z : PlaneCoord | N + 1 < sg b₀ * z 1}] u_raw y_t := by
      filter_upwards [ae_restrict_mem hU_open.measurableSet] with z hz
      simp only [s_out, ↓reduceIte]
      dsimp only [ψ_end_big]
      rw [axialStep_one b₀ N (le_of_lt hz), one_smul]
    have hAB_U := weakEquation_congr _ hU_open
      (weakEquation_mono _ reg0.isOpen_strip hU_sub hAB_w) hs_eq_u EventuallyEq.rfl
    have hu_U := weakEquation_mono _ reg0.isOpen_strip hU_sub hu_w
    have ht_eq_U : tgtWeighted D (1 / 2) X.δ t_AB b₀ =ᵐ[volume.restrict {z : PlaneCoord | N + 1 < sg b₀ * z 1}]
        fun z => χ_end_in (z 1) • tgtWeighted D (1 / 2) X.δ t_y b₀ z :=
      weakEquation_unique (endOp C.d P₀.S) hU_open hAB_U hu_U
    obtain ⟨ζ_y, hζ_yc, hζ_yt⟩ := exists_tgt_corr_es hadm d mt (r.isRealizationT.rep_mem _ t_y ht_y)
    obtain ⟨ζ_AB, hζ_ABc, hζ_ABt⟩ := exists_tgt_corr_es hadm d mt (r.isRealizationT.rep_mem _ t_AB ht_AB)
    have hmt_y : mt.rel y ζ_y := by
      have h := het y_t t_y ζ_y ht_y hζ_yt hζ_yc; rwa [et.apply_symm_apply] at h
    have hmt_AB : mt.rel ((A + B) w) ζ_AB := by
      have h := het (et.symm ((A + B) w)) t_AB ζ_AB ht_AB hζ_ABt hζ_ABc; rwa [et.apply_symm_apply] at h
    have hmt_L := hM_ψY ((A + B) w) ζ_AB hmt_AB
    have hmt_R := hM_χinY y ζ_y hmt_y
    have hae_LR : (fun z => ψ_end (z 1) • ζ_AB z) =ᵐ[volume] fun z => χ_end_in (z 1) • ζ_y z := by
      have h1 := (ae_restrict_iff' hU_open.measurableSet).1 ht_eq_U
      have h2 := (ae_restrict_iff' reg0.isOpen_strip.measurableSet).1 (hζ_ABt.2 b₀)
      have h3 := (ae_restrict_iff' reg0.isOpen_strip.measurableSet).1 (hζ_yt.2 b₀)
      have h4 := hζ_ABc.2.1
      have h5 := hζ_yc.2.1
      filter_upwards [h1, h2, h3, h4, h5] with z hz1 hz2 hz3 h4z h5z
      by_cases hgt : N + 1 < sg b₀ * z 1
      · have hzs : z ∈ reg0.strip := hU_sub hgt
        have ht_z := hz1 hgt
        have heq_t : t_AB.2 b₀ z = χ_end_in (z 1) • t_y.2 b₀ z := by
          unfold tgtWeighted at ht_z
          rw [weight_end d] at ht_z
          change Real.exp (X.δ * reg0.distance z) • t_AB.2 b₀ z =
            χ_end_in (z 1) • Real.exp (X.δ * reg0.distance z) • t_y.2 b₀ z at ht_z
          have hpos : Real.exp (X.δ * reg0.distance z) ≠ 0 := Real.exp_ne_zero _
          have hsc := congrArg (fun v => (Real.exp (X.δ * reg0.distance z))⁻¹ • v) ht_z
          dsimp only at hsc
          rw [smul_smul, inv_mul_cancel₀ hpos, one_smul, smul_comm _ (χ_end_in (z 1)),
            smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hpos, mul_one] at hsc
          exact hsc
        have h0 : ζ_AB z (planeDir 0) = χ_end_in (z 1) • ζ_y z (planeDir 0) := by
          have hAB0 := hz2 hzs
          have hy0 := hz3 hzs
          change t_AB.2 b₀ z = ((d.endTgt b₀).frame z).symm ((ζ_AB z) (planeDir 0)) at hAB0
          change t_y.2 b₀ z = ((d.endTgt b₀).frame z).symm ((ζ_y z) (planeDir 0)) at hy0
          apply ((d.endTgt b₀).frame z).symm.injective
          rw [_root_.map_smul, ← hAB0, ← hy0, heq_t]
        have hmul_c : ψ_end (z 1) * χ_end_in (z 1) = χ_end_in (z 1) := by
          dsimp only [ψ_end, χ_end_in]
          by_cases h2' : N + 2 ≤ sg b₀ * z 1
          · rw [axialStep_one b₀ (N + 1) (by linarith), one_mul]
          · rw [axialStep_zero b₀ (N + 2) (le_of_lt (not_le.1 h2')), mul_zero]
        have h0' : (ψ_end (z 1) • ζ_AB z) (planeDir 0) = (χ_end_in (z 1) • ζ_y z) (planeDir 0) := by
          simp only [ContinuousLinearMap.smul_apply, h0, smul_smul, hmul_c]
        ext v
        have hv : v = v 0 • planeDir 0 + (-v 1) • planeRot (planeDir 0) := by
          ext i; fin_cases i <;> simp [planeDir, planeRot, EuclideanSpace.single_apply]
        have h1' : ψ_end (z 1) • (ζ_AB z) (planeDir 0) = χ_end_in (z 1) • (ζ_y z) (planeDir 0) := h0'
        conv_lhs => rw [hv]
        conv_rhs => rw [hv]
        simp only [ContinuousLinearMap.smul_apply, map_add, _root_.map_smul, h4z, h5z,
          smul_add, smul_neg]
        rw [← _root_.map_smul ((x.raw.path.J (z 1)).endo (x.raw.liftMap z)) (ψ_end (z 1)),
          ← _root_.map_smul ((x.raw.path.J (z 1)).endo (x.raw.liftMap z)) (χ_end_in (z 1)),
          h1']
      · have hle : sg b₀ * z 1 ≤ N + 1 := not_lt.1 hgt
        dsimp only [ψ_end, χ_end_in]
        rw [axialStep_zero b₀ (N + 1) hle, axialStep_zero b₀ (N + 2) (by linarith), zero_smul, zero_smul]
    exact mt.rel_injective hmt_L (mt.ae_rep _ _ _ hmt_R hae_LR.symm (mt.isRealization.rep_mem _ _ hmt_L))
  -- Step 8: Left identity `P_end ∘ (A + B) ∘ M_χW = M_χW`
  have hLeft : P_end.comp ((A + B).comp M_χW) = M_χW := by
    ext w
    set w₁ := M_χW w
    set y_t := et.symm ((A + B) w₁)
    show es (f_raw y_t) = w₁
    suffices h : f_raw y_t = es.symm w₁ by rw [h, es.apply_symm_apply]
    obtain ⟨s₁, hs₁⟩ := r.isRealizationS.exists_rep (es.symm w₁)
    have hs₁_mem := r.isRealizationS.rep_mem _ s₁ hs₁
    obtain ⟨ξ, hξc, hξs⟩ := exists_src_corr_es hadm d ms hs₁_mem
    have hms_w₁ : ms.rel w₁ ξ := by
      have h := hes (es.symm w₁) s₁ ξ hs₁ hξs hξc; rwa [es.apply_symm_apply] at h
    obtain ⟨ξ₀, hξ₀⟩ := ms.isRealization.exists_rep w
    have hms_w₁' := hM_χW w ξ₀ hξ₀
    have hξ_ae : ξ =ᵐ[volume] fun z => χ_end (z 1) • ξ₀ z := source_rel_ae_eq ms hms_w₁ hms_w₁'
    have hV₃_open : IsOpen {z : PlaneCoord | sg b₀ * z 1 < N + 3} :=
      isOpen_lt (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
        continuous_const
    have hξ_V₃ : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | sg b₀ * z 1 < N + 3}, ξ z = 0 := by
      filter_upwards [ae_restrict_of_ae hξ_ae, ae_restrict_mem hV₃_open.measurableSet] with z hz hm
      rw [hz]; dsimp only [χ_end]
      rw [axialStep_zero b₀ (N + 3) (le_of_lt hm), zero_smul]
    -- `s₁.2.2 b₀` vanishes a.e. on `reg0.strip ∩ {sg b₀ * z 1 < N + 3}`
    have hs₁_V₃ : ∀ᵐ z ∂volume.restrict (reg0.strip ∩ {z : PlaneCoord | sg b₀ * z 1 < N + 3}),
        s₁.2.2 b₀ z = 0 := by
      have h1 : ∀ᵐ z ∂volume.restrict (reg0.strip ∩ {z : PlaneCoord | sg b₀ * z 1 < N + 3}),
          srcEndExpr D (1 / 2) x.raw.δ s₁ (d.endIdx b₀) z = (d.endSrcFrame b₀ z).symm (ξ z) :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (hξs.2 b₀)
      have h2 := ae_restrict_of_ae_restrict_of_subset
        (inter_subset_right (s := reg0.strip) (t := {z : PlaneCoord | sg b₀ * z 1 < N + 3})) hξ_V₃
      filter_upwards [h1, h2] with z hz1 hz2
      rw [hz2, map_zero] at hz1
      change s₁.2.1 b₀ + Real.exp (-D.endWeight (1 / 2) x.raw.δ b₀ *
          (D.endData b₀).region.distance z) • s₁.2.2 b₀ z = 0 at hz1
      rw [hs₁_mem.2.1 b₀ (main_end b₀ d), weight_end d, zero_add, neg_mul] at hz1
      have hpos : Real.exp (-(X.δ * reg0.distance z)) ≠ 0 := Real.exp_ne_zero _
      have := congrArg (fun v => (Real.exp (-(X.δ * reg0.distance z)))⁻¹ • v) hz1
      simpa [smul_smul, inv_mul_cancel₀ hpos] using this
    -- Extend `s₁.2.2 b₀` by zero to a `1`-periodic `L²(strip01)` function `v`
    let v_raw : PlaneCoord → Fin (2 * C.d) → ℝ := fun z => if z ∈ reg0.strip then s₁.2.2 b₀ z else 0
    have hv_per_raw : ∀ i, ∀ᵐ z : PlaneCoord, v_raw (z + planeDir 0) i = v_raw z i := by
      intro i
      have h1 := (ae_restrict_iff' reg0.isOpen_strip.measurableSet).1 (hs₁_mem.2.2.1 b₀ i).1
      filter_upwards [h1] with z hz
      have hsh : (z + planeDir 0) ∈ reg0.strip ↔ z ∈ reg0.strip := by
        rw [strip_eq]; simp [planeDir, EuclideanSpace.single_apply]
      by_cases hzs : z ∈ reg0.strip
      · simp only [v_raw, hzs, hsh.2 hzs, ↓reduceIte, hz hzs]
      · simp only [v_raw, hzs, show (z + planeDir 0) ∉ reg0.strip from fun h => hzs (hsh.1 h), ↓reduceIte]
    let v : PlaneCoord → Fin (2 * C.d) → ℝ := fun z => v_raw (fold z)
    have hv_per : ∀ z, v (z + planeDir 0) = v z := fun z => by simp only [v, fold_add_period]
    have hv_ae : v =ᵐ[volume] v_raw := by
      filter_upwards [ae_all_iff.2 fun i => fold_ae (f := fun z => v_raw z i) (hv_per_raw i)] with z hz
      exact funext hz
    have hv_strip : v =ᵐ[volume.restrict reg0.strip] s₁.2.2 b₀ := by
      filter_upwards [ae_restrict_of_ae hv_ae, ae_restrict_mem reg0.isOpen_strip.measurableSet] with z hz hm
      simp [hz, v_raw, hm]
    have hv_V₃ : v =ᵐ[volume.restrict {z : PlaneCoord | sg b₀ * z 1 < N + 3}] 0 := by
      have h1 := (ae_restrict_iff' (reg0.isOpen_strip.inter hV₃_open).measurableSet).1 hs₁_V₃
      filter_upwards [ae_restrict_of_ae hv_ae, ae_restrict_of_ae h1, ae_restrict_mem hV₃_open.measurableSet] with z hz h1z hm
      rw [hz]
      by_cases hzs : z ∈ reg0.strip
      · simp only [v_raw, hzs, ↓reduceIte]; exact h1z ⟨hzs, hm⟩
      · simp [v_raw, hzs]
    have hv_lp : ∀ i, Memℒp (fun z => v z i) 2 (volume.restrict strip01) := fun i => by
      obtain ⟨-, Gi, hGi⟩ := hs₁_mem.2.2.1 b₀ i
      have h00 : (0, 0) ∈ chartMultiIndices X.k := by simp [chartMultiIndices]
      have hsub_s : strip01 ∩ reg0.strip ⊆ reg0.period := fun z ⟨hz0, hzs⟩ => by
        refine ⟨hz0.1, hz0.2, ?_⟩
        rw [strip_eq] at hzs
        rw [hreg0]; cases b₀ with
        | true =>
          simp only [dirA, stA, EndDirection.region, CylinderRegion.period, sg, ↓reduceIte, one_mul, mem_setOf_eq] at hzs ⊢
          linarith
        | false =>
          simp only [dirA, stA, EndDirection.region, CylinderRegion.period, sg, Bool.false_eq_true, ↓reduceIte, neg_one_mul, mem_setOf_eq] at hzs ⊢
          linarith
      have hlp_inter : Memℒp (fun z => s₁.2.2 b₀ z i) 2 (volume.restrict (strip01 ∩ reg0.strip)) :=
        ((endJet_memLp (by omega) hGi h00).mono_measure (Measure.restrict_mono hsub_s le_rfl)).ae_eq
          (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hGi (0, 0) h00).1.symm)
      have hlp_raw : Memℒp (fun z => v_raw z i) 2 (volume.restrict strip01) := by
        have h1 : (fun z => v_raw z i) = reg0.strip.indicator (fun z => s₁.2.2 b₀ z i) := by
          funext z; by_cases hz : z ∈ reg0.strip <;> simp [v_raw, Set.indicator, hz]
        rw [h1]
        refine ⟨(aestronglyMeasurable_indicator_iff reg0.isOpen_strip.measurableSet).2
          (by rw [Measure.restrict_restrict reg0.isOpen_strip.measurableSet, inter_comm]; exact hlp_inter.1), ?_⟩
        rw [eLpNorm_indicator_eq_eLpNorm_restrict reg0.isOpen_strip.measurableSet,
          Measure.restrict_restrict reg0.isOpen_strip.measurableSet, inter_comm]
        exact hlp_inter.2
      exact hlp_raw.ae_eq ((ae_restrict_of_ae hv_ae.symm).mono fun z hz => congrFun hz i)
    -- Show `v` satisfies the same two weak equations as `u_raw y_t`
    have hv_eq : ∀ t, r.relT y_t t →
        (endOp C.d P₀.S).WeakEquation reg0.strip v (fun z => χ_end_in (z 1) • tgtWeighted D (1 / 2) X.δ t b₀ z) ∧
        (endOp C.d P₀.S).WeakEquation {z : PlaneCoord | sg b₀ * z 1 < N + 2} v 0 := by
      intro t ht
      have hAB := hAB_end w₁ s₁ t hs₁ ht
      have hAB_v := weakEquation_congr _ reg0.isOpen_strip hAB hv_strip.symm EventuallyEq.rfl
      have hV₂_open : IsOpen {z : PlaneCoord | sg b₀ * z 1 < N + 2} :=
        isOpen_lt (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
          continuous_const
      have hV₂_sub : {z : PlaneCoord | sg b₀ * z 1 < N + 2} ⊆ {z : PlaneCoord | sg b₀ * z 1 < N + 3} :=
        fun z hz => by change sg b₀ * z 1 < N + 3; linarith [show sg b₀ * z 1 < N + 2 from hz]
      have hv_V₂ : v =ᵐ[volume.restrict {z : PlaneCoord | sg b₀ * z 1 < N + 2}] 0 :=
        ae_restrict_of_ae_restrict_of_subset hV₂_sub hv_V₃
      have h0_V₃ : (endOp C.d P₀.S).WeakEquation (reg0.strip ∩ {z : PlaneCoord | sg b₀ * z 1 < N + 3}) 0 0 :=
        ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ _ _ => by simp [ChartFirstOrder.defect, nodeDefectPairing]⟩
      have ht_V₃ : tgtWeighted D (1 / 2) X.δ t b₀ =ᵐ[volume.restrict (reg0.strip ∩ {z : PlaneCoord | sg b₀ * z 1 < N + 3})] 0 :=
        weakEquation_unique (endOp C.d P₀.S) (reg0.isOpen_strip.inter hV₃_open)
          (weakEquation_congr _ (reg0.isOpen_strip.inter hV₃_open)
            (weakEquation_mono _ reg0.isOpen_strip inter_subset_left hAB_v)
            (ae_restrict_of_ae_restrict_of_subset inter_subset_right hv_V₃) EventuallyEq.rfl)
          h0_V₃
      constructor
      · refine weakEquation_congr _ reg0.isOpen_strip hAB_v EventuallyEq.rfl ?_
        have h1 := (ae_restrict_iff' (reg0.isOpen_strip.inter hV₃_open).measurableSet).1 ht_V₃
        filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem reg0.isOpen_strip.measurableSet] with z hz hm
        by_cases hlt : sg b₀ * z 1 < N + 3
        · have hz0 : tgtWeighted D (1 / 2) X.δ t b₀ z = 0 := hz ⟨hm, hlt⟩
          rw [hz0, smul_zero]
        · dsimp only [χ_end_in]
          rw [axialStep_one b₀ (N + 2) (by linarith [not_lt.1 hlt]), one_smul]
      · refine weakEquation_congr _ hV₂_open
          ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero,
            fun _ _ _ => by simp [ChartFirstOrder.defect, nodeDefectPairing]⟩
          hv_V₂.symm EventuallyEq.rfl
    have huv : u_raw y_t =ᵐ[volume] v :=
      hf_unique y_t (u_raw y_t) v (hu_per y_t) hv_per (hu_lp y_t) hv_lp (hu_eq y_t) hv_eq
    -- Compare `f_raw y_t` and `es.symm w₁` by showing `s_out - s₁` has `srcNorm = 0`!
    let s_out : SrcTuple D := (0, (0, fun e => if e = b₀ then (fun z => ψ_end_big (z 1) • u_raw y_t z) else 0))
    have hsub := r.isRealizationS.rel_add _ _ _ _ (hf_rel y_t) (r.isRealizationS.rel_smul (-1) _ _ hs₁)
    have hnorm0 : ‖f_raw y_t + (-1 : ℝ) • es.symm w₁‖ = 0 := by
      rw [r.isRealizationS.norm_rep _ _ hsub]
      unfold srcNorm
      have hcore0 : D.puncturedSobolevNorm X.k 2 (s_out + (-1 : ℝ) • s₁).1 = 0 := by
        rw [← h0_core_norm]
        unfold CylindricalEllipticData.puncturedSobolevNorm chartSobolevNormVec
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
        have hae_a : (fun z => (s_out + (-1 : ℝ) • s₁).1 a z i) =ᵐ[volume.restrict (D.puncturedTarget a)] 0 := by
          have h1 := hξs.1 a
          have h2 : ∀ᵐ z ∂volume.restrict (D.puncturedTarget a), ξ (d.lift a z) = 0 := by
            rw [hpunct a]
            have h3 := (ae_restrict_iff' hV₃_open.measurableSet).1 hξ_V₃
            have h4 := ae_liftC a h3
            filter_upwards [ae_restrict_of_ae h4, ae_restrict_mem (isOpen_punct N).measurableSet] with z hz hm
            have hz0 := punct_ne hm
            have hlt : sg b₀ * (liftC a z) 1 < N + 3 := by
              have hn : ‖z‖ = Real.exp (-(2 * Real.pi) * (sg a * (liftC a z) 1)) := by
                have hc := chg_liftC a hz0
                conv_lhs => rw [← hc]
                exact norm_chg a (liftC a z)
              have hlo : -N < sg a * (liftC a z) 1 := by
                have h := hm.2; rw [hn, r0, ← Real.exp_neg, neg_neg, Real.exp_lt_exp] at h
                have := Real.pi_pos; nlinarith
              have hhi : sg a * (liftC a z) 1 < N := by
                have h := hm.1; rw [hn, r0, Real.exp_lt_exp] at h
                have := Real.pi_pos; nlinarith
              have hsg : sg b₀ = sg a ∨ sg b₀ = -sg a := by cases a <;> cases b₀ <;> simp [sg]
              rcases hsg with hsg | hsg <;> rw [hsg] <;> linarith
            exact hz hz0 hlt
          rw [hpunct a] at h1 h2 ⊢
          filter_upwards [h1, h2] with z hz1 hz2
          simp only [Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, s_out, Pi.zero_apply,
            zero_add, neg_one_smul]
          change -(s₁.1 a z i) = 0
          rw [hz1, hz2, map_zero]; simp
        exact chartSobolevNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (puncturedCore_sub a) hae_a)
      rw [hcore0, zero_add]
      refine Finset.sum_eq_zero fun e _ => ?_
      have h0c : ∑ i : Fin (2 * C.d), |(s_out + (-1 : ℝ) • s₁).2.1 e i| = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [s_out, hs₁_mem.2.1 e (main_end e d)]
      rw [h0c, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hae_e : (fun z => (s_out + (-1 : ℝ) • s₁).2.2 e z i) =ᵐ[volume.restrict (D.endData e).region.strip] 0 := by
        by_cases he : e = b₀
        · subst e
          have h1 := (ae_restrict_iff' (reg0.isOpen_strip.inter hV₃_open).measurableSet).1 hs₁_V₃
          filter_upwards [ae_restrict_of_ae huv, hv_strip, ae_restrict_of_ae h1,
            ae_restrict_mem reg0.isOpen_strip.measurableSet] with z hz_uv hz_vs hz_v3 hm
          simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, s_out, ↓reduceIte,
            neg_one_smul, Pi.zero_apply]
          rw [hz_uv, hz_vs]
          by_cases hlt : sg b₀ * z 1 < N + 3
          · have hz0 := hz_v3 ⟨hm, hlt⟩; simp [hz0]
          · dsimp only [ψ_end_big]
            rw [axialStep_one b₀ N (by linarith [not_lt.1 hlt]), one_smul]
            change s₁.2.2 b₀ z i + -(s₁.2.2 b₀ z i) = 0; rw [add_neg_cancel]
        · -- Opposite end `e = !b₀`: `reg_e.strip ⊆ {sg b₀ * z 1 < N + 3}`, so `s₁.2.2 e =ᵐ 0`
          have hsub_opp : (D.endData e).region.strip ⊆ {z : PlaneCoord | sg b₀ * z 1 < N + 3} := fun z hz => by
            change z ∈ ((dirA e).region (stA N e)).strip at hz
            rw [strip_eq] at hz; change N - 1 < sg e * z 1 at hz
            have hsg : sg e = -sg b₀ := by cases e <;> cases b₀ <;> first | exact absurd rfl he | simp [sg]
            rw [hsg] at hz; change sg b₀ * z 1 < N + 3; linarith
          filter_upwards [hξs.2 e, ae_restrict_of_ae_restrict_of_subset hsub_opp hξ_V₃] with z hz1 hz2
          simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, s_out, he, ↓reduceIte,
            Pi.zero_apply, zero_add, neg_one_smul]
          rw [hz2, map_zero] at hz1
          unfold srcEndExpr at hz1
          change s₁.2.1 e + Real.exp (-D.endWeight (1 / 2) x.raw.δ e * (D.endData e).region.distance z) • s₁.2.2 e z = 0 at hz1
          rw [hs₁_mem.2.1 e (main_end e d), weight_end d, zero_add, neg_mul] at hz1
          have hpos : Real.exp (-(X.δ * (D.endData e).region.distance z)) ≠ 0 := Real.exp_ne_zero _
          have h0 := congrArg (fun v => (Real.exp (-(X.δ * (D.endData e).region.distance z)))⁻¹ • v) hz1
          have h0' : s₁.2.2 e z = 0 := by simpa [smul_smul, inv_mul_cancel₀ hpos] using h0
          change -(s₁.2.2 e z i) = 0
          rw [h0']; simp
      have hzero_jet : HasEndWeakJet (D.endData e).region X.k
          (fun z => (s_out + (-1 : ℝ) • s₁).2.2 e z i) 0 := by
        intro ab hab
        have hz_word : ∀ (wd : List PlaneCoord), chartWeakDerivWord (D.endData e).region.strip wd 0 0 := fun wd => by
          induction wd with
          | nil => exact EventuallyEq.rfl
          | cons dir wd' ih => refine ⟨0, ih, locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ => by simp⟩
        refine ⟨chartWeakDerivWord_source_congr (D.endData e).region.isOpen_strip _ (hz_word _) hae_e.symm, by simp⟩
      have heq_end := endNorm_eq hzero_jet
      change endSobolevNorm (D.endData e).region X.k (fun z => (s_out + (-1 : ℝ) • s₁).2.2 e z i) = _ at heq_end
      rw [heq_end]; simp [endJetNormPow]
    rw [norm_eq_zero, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hnorm0
    exact hnorm0
  exact ⟨N, P_end, ψ_end, χ_end_in, χ_end, M_ψW, M_ψY, M_χinY, M_χW, M_χY,
    hN, contDiff_axialStep b₀ (N + 1), contDiff_axialStep b₀ (N + 2), contDiff_axialStep b₀ (N + 3),
    fun s hs => axialStep_zero b₀ (N + 1) hs,
    fun s hs => axialStep_one b₀ (N + 1) (by linarith),
    fun s hs => axialStep_zero b₀ (N + 2) hs,
    fun s hs => axialStep_one b₀ (N + 2) (by linarith),
    fun s hs => axialStep_zero b₀ (N + 3) hs,
    fun s hs => axialStep_one b₀ (N + 3) (by linarith),
    hM_ψW, hM_ψY, hM_χinY, hM_χW, hM_χY, hRight, hLeft⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
