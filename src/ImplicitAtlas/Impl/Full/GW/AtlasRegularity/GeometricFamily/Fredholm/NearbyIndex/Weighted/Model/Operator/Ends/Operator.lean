import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends.Symbol
import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedOperatorParts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular.Basic

/-! The operator on a bubble end.

The principal part is the constant `½(∂ₛ + J(p₀)∂ₜ/(2π))`, which is also the limit operator, and the
zeroth order term is the one of the node disk multiplied by a frame of size `e^{-s}`.  All its
derivatives therefore decay like `e^{-s}`, which is faster than the weight `e^{-δs}` since `δ < 1`.

Pardon, arXiv:1309.2370v6, §B.7, Lemma B.6.1 and Appendix C.4 (cylindrical ends). -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends

open scoped Manifold ContDiff Topology Matrix
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular
open Set Metric Filter

set_option maxHeartbeats 1000000

/-- Moving along the cylinder by `s` and around by an integer rescales the disk point by `e^{-s}`. -/
lemma endToDisc_shift (w : PlaneCoord) (s : ℝ) (m : ℤ) :
    endToDisc (w + (s • planeDir 1 + (m : ℝ) • planeDir 0)) = Real.exp (-s) • endToDisc w := by
  apply planeToC.injective
  have h0 : (w + (s • planeDir 1 + (m : ℝ) • planeDir 0)) 0 = w 0 + (m : ℝ) := by
    simp [planeDir, EuclideanSpace.single_apply]
  have h1 : (w + (s • planeDir 1 + (m : ℝ) • planeDir 0)) 1 = w 1 + s := by
    simp [planeDir, EuclideanSpace.single_apply]
  rw [map_smul, planeToC_endToDisc_eq_exp, planeToC_endToDisc_eq_exp, endExpArg_apply,
    endExpArg_apply, h0, h1, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-m, ?_⟩
  push_cast
  ring

/-- Uniform exponential decay of all derivatives of `e^{-s} c(t) b(e^{-s} e^{-2πit})`. -/
lemma decay_disc {κ : Type*} [Fintype κ] (c : κ → ℝ → ℝ) (hc : ∀ k, ContDiff ℝ ∞ (c k))
    (hcp : ∀ k, Function.Periodic (c k) 1) (b : κ → PlaneCoord → ℝ)
    (hb : ∀ k, ContDiffOn ℝ ∞ (b k) (disk 1)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : PlaneCoord, 1 < y 1 →
      ‖iteratedFDeriv ℝ n
        (fun z : PlaneCoord => ∑ k, Real.exp (-z 1) * c k (z 0) * b k (endToDisc z)) y‖ ≤
        C * Real.exp (-(y 1 - 1)) := by
  obtain ⟨f, hf⟩ : ∃ f : PlaneCoord → ℝ,
      f = fun z => ∑ k, Real.exp (-z 1) * c k (z 0) * b k (endToDisc z) := ⟨_, rfl⟩
  rw [← hf]
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ × PlaneCoord → ℝ,
      F = fun q => ∑ k, Real.exp (-q.2 1) * c k (q.2 0) * b k (q.1 • endToDisc q.2) := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U : Set (ℝ × PlaneCoord), U = {q | q.1 • endToDisc q.2 ∈ disk 1} :=
    ⟨_, rfl⟩
  have hin : ContDiff ℝ ∞ (fun q : ℝ × PlaneCoord => q.1 • endToDisc q.2) :=
    contDiff_fst.smul (endToDisc_contDiff.comp contDiff_snd)
  have hU : IsOpen U := by
    rw [hUdef]; exact Metric.isOpen_ball.preimage hin.continuous
  have h0 : ContDiff ℝ ∞ (fun q : ℝ × PlaneCoord => q.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × PlaneCoord => q.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hF : ContDiffOn ℝ ∞ F U := by
    rw [hFdef]
    refine ContDiffOn.sum fun k _ => ?_
    exact ((Real.contDiff_exp.comp h1.neg).mul ((hc k).comp h0)).contDiffOn.mul
      ((hb k).comp hin.contDiffOn fun q hq => by rw [hUdef] at hq; exact hq)
  obtain ⟨S, hSdef⟩ : ∃ S : Set PlaneCoord,
      S = (fun t : ℝ => t • planeDir 0 + planeDir 1) '' Icc 0 1 := ⟨_, rfl⟩
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ S) := by
    rw [hSdef]; exact isCompact_Icc.prod (isCompact_Icc.image (by fun_prop))
  have hS1 : ∀ z ∈ S, z 1 = 1 := by
    intro z hz
    rw [hSdef] at hz
    obtain ⟨t, _, rfl⟩ := hz
    simp [planeDir, EuclideanSpace.single_apply]
  have hKU : Icc (0 : ℝ) 1 ×ˢ S ⊆ U := by
    rintro ⟨l, z⟩ ⟨hl, hz⟩
    rw [hUdef]
    show l • endToDisc z ∈ disk 1
    simp only [disk, Metric.mem_ball, dist_zero_right, norm_smul, norm_endToDisc, hS1 z hz]
    have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [Real.norm_of_nonneg hl.1]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hl.2).trans_lt h2
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ n F U) U :=
    hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKU)
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : PlaneCoord, v = (y 1 - 1) • planeDir 1 + (⌊y 0⌋ : ℝ) • planeDir 0 :=
    ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : PlaneCoord, z = (y 0 - ⌊y 0⌋) • planeDir 0 + planeDir 1 := ⟨_, rfl⟩
  have hyzv : y = z + v := by
    rw [hz, hv]
    ext i
    fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply] <;> ring
  have hzS : z ∈ S := by
    rw [hSdef, hz]
    exact ⟨_, ⟨sub_nonneg.mpr (Int.floor_le _), by
      have := Int.lt_floor_add_one (y 0); linarith⟩, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.exp (-(y 1 - 1)) := ⟨_, rfl⟩
  have hlI : l ∈ Icc (0 : ℝ) 1 := by
    rw [hl]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hzU : (l, z) ∈ U := hKU ⟨hlI, hzS⟩
  have hshift : ∀ w : PlaneCoord, f (w + v) = l • F (l, w) := by
    intro w
    have e0 : (w + v) 0 = w 0 + (⌊y 0⌋ : ℝ) := by
      rw [hv]; simp [planeDir, EuclideanSpace.single_apply]
    have e1 : (w + v) 1 = w 1 + (y 1 - 1) := by
      rw [hv]; simp [planeDir, EuclideanSpace.single_apply]
    have eD : endToDisc (w + v) = l • endToDisc w := by rw [hv, endToDisc_shift, hl]
    have hper : ∀ k, c k (w 0 + (⌊y 0⌋ : ℝ)) = c k (w 0) := fun k => by
      simpa using (hcp k).int_mul ⌊y 0⌋ (w 0)
    rw [hf, hFdef]
    show ∑ k, Real.exp (-(w + v) 1) * c k ((w + v) 0) * b k (endToDisc (w + v)) =
      l • ∑ k, Real.exp (-w 1) * c k (w 0) * b k (l • endToDisc w)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e0, e1, eD, hper, neg_add, Real.exp_add, ← hl, smul_eq_mul]
    ring
  have hfun : (fun z' => f (z' + v)) = l • fun w => F (l, w) := funext hshift
  have hD : iteratedFDeriv ℝ n f y = iteratedFDeriv ℝ n (l • fun w => F (l, w)) z := by
    rw [← hfun, iteratedFDeriv_comp_add_right, ← hyzv]
  obtain ⟨V, hVdef⟩ : ∃ V : Set PlaneCoord, V = {w | (l, w) ∈ U} := ⟨_, rfl⟩
  have hV : IsOpen V := by
    rw [hVdef]; exact hU.preimage (Continuous.prod_mk continuous_const continuous_id)
  have hzV : z ∈ V := by rw [hVdef]; exact hzU
  have hFV : ContDiffOn ℝ ∞ (fun w => F (l, w)) V :=
    hF.comp (contDiff_const.prod contDiff_id).contDiffOn fun w hw => by
      rw [hVdef] at hw; exact hw
  have hsm : iteratedFDeriv ℝ n (l • fun w => F (l, w)) z =
      l • iteratedFDeriv ℝ n (fun w => F (l, w)) z :=
    iteratedFDeriv_const_smul_apply
      ((hFV.contDiffAt (hV.mem_nhds hzV)).of_le (by exact_mod_cast le_top))
  obtain ⟨L, hL⟩ : ∃ L : PlaneCoord →L[ℝ] ℝ × PlaneCoord,
      L = ContinuousLinearMap.inr ℝ ℝ PlaneCoord := ⟨_, rfl⟩
  have hLa : ∀ w, (l, (0 : PlaneCoord)) + L w = (l, w) := fun w => by simp [hL]
  obtain ⟨T, hTdef⟩ : ∃ T : Set (ℝ × PlaneCoord), T = (fun q => (l, (0 : PlaneCoord)) + q) ⁻¹' U :=
    ⟨_, rfl⟩
  have hT : IsOpen T := by rw [hTdef]; exact hU.preimage (continuous_const.add continuous_id)
  have hpre : L ⁻¹' T = V := by
    ext w; rw [mem_preimage, hTdef, mem_preimage, hLa, hVdef]; rfl
  have hFT : ContDiffOn ℝ ∞ (fun q => F ((l, (0 : PlaneCoord)) + q)) T :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn fun q hq => by rw [hTdef] at hq; exact hq
  have hLzT : L z ∈ T := by rw [hTdef, mem_preimage, hLa]; exact hzU
  have hcomp := L.iteratedFDerivWithin_comp_right (f := fun q => F ((l, (0 : PlaneCoord)) + q))
    (s := T) (n := ∞) hFT hT.uniqueDiffOn (by rw [hpre]; exact hV.uniqueDiffOn) (x := z) hLzT
    (i := n) (by exact_mod_cast le_top)
  have hfc : (fun q => F ((l, (0 : PlaneCoord)) + q)) ∘ L = fun w => F (l, w) := by
    funext w; simp only [Function.comp_apply, hLa]
  have hadd : iteratedFDeriv ℝ n (fun q => F ((l, (0 : PlaneCoord)) + q)) (L z) =
      iteratedFDeriv ℝ n F ((l, (0 : PlaneCoord)) + L z) :=
    iteratedFDeriv_comp_add_left n _ _
  rw [hfc, hpre, iteratedFDerivWithin_of_isOpen n hV hzV,
    iteratedFDerivWithin_of_isOpen n hT hLzT, hadd, hLa,
    ← iteratedFDerivWithin_of_isOpen n hU hzU] at hcomp
  have hLn : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun w => ?_
    rw [one_mul, hL]
    show ‖((0 : ℝ), w)‖ ≤ ‖w‖
    rw [Prod.norm_def]
    simp
  have hbound : ‖iteratedFDeriv ℝ n (fun w => F (l, w)) z‖ ≤ max C 0 := by
    rw [hcomp]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : (∏ _i : Fin n, ‖L‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hLn
    calc _ ≤ max C 0 * 1 := mul_le_mul ((hC _ ⟨hlI, hzS⟩).trans (le_max_left _ _)) hprod
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (le_max_right _ _)
      _ = max C 0 := mul_one _
  rw [hD, hsm, norm_smul, Real.norm_of_nonneg hlI.1, ← hl, mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left hbound hlI.1

variable {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)

/-- The operator on a bubble end, in the constant target frame of the node. -/
def endOp (op : ModelChart g p → ChartFirstOrder (G.UnitFrame (I := I))) (e : NodeEnd g p) :
    ChartFirstOrder (G.UnitFrame (I := I)) where
  A _ d := if d = 1 then (1 / 2 : ℝ) • (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ)
    else ((1 / 2 : ℝ) * (2 * Real.pi)⁻¹) • endJ g e.1.1
  B y := nodeTgtFrameInv g e.1.1 y * (op (Sum.inr (Sum.inl e))).B (endToDisc y)

/-- The translation invariant limit of `endOp`. -/
def endLimit (e : NodeEnd g p) : EndLimit (G.UnitFrame (I := I)) where
  a₁ _ := (1 / 2 : ℝ) • 1
  a₀ _ := ((1 / 2 : ℝ) * (2 * Real.pi)⁻¹) • endJ g e.1.1
  b _ := 0
  smooth_a₁ := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩
  smooth_a₀ := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩
  smooth_b := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩

/-- The complex structure of the end fibre as a linear map. -/
def endJLin (e : NodeEnd g p) :
    EuclideanSpace ℝ (G.UnitFrame (I := I)) →ₗ[ℝ] EuclideanSpace ℝ (G.UnitFrame (I := I)) :=
  (WithLp.linearEquiv 2 ℝ (G.UnitFrame (I := I) → ℝ)).symm.toLinearMap ∘ₗ
    (endJ g e.1.1).mulVecLin ∘ₗ
      (WithLp.linearEquiv 2 ℝ (G.UnitFrame (I := I) → ℝ)).toLinearMap

lemma endJLin_sq (e : NodeEnd g p) (v : EuclideanSpace ℝ (G.UnitFrame (I := I))) :
    endJLin e (endJLin e v) = -v := by
  have h : ∀ w : G.UnitFrame (I := I) → ℝ,
      (endJ g e.1.1).mulVec ((endJ g e.1.1).mulVec w) = -w := fun w => by
    rw [Matrix.mulVec_mulVec, endJ_sq, Matrix.neg_mulVec, Matrix.one_mulVec]
  apply (WithLp.equiv 2 (G.UnitFrame (I := I) → ℝ)).injective
  exact h _

lemma endLimit_formula (e : NodeEnd g p) (w u : EuclideanSpace ℝ (G.UnitFrame (I := I))) (t : ℝ) :
    eucMulVec ((endLimit e).a₁ t)⁻¹ (eucMulVec ((endLimit e).a₀ t) w +
      eucMulVec ((endLimit e).b t) u) = (2 * Real.pi)⁻¹ • endJLin e w := by
  have hinv : ((1 / 2 : ℝ) • (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ))⁻¹ =
      (2 : ℝ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, one_mul]
    norm_num
  apply (WithLp.equiv 2 (G.UnitFrame (I := I) → ℝ)).injective
  change (((1 / 2 : ℝ) • (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ))⁻¹).mulVec
      ((((1 / 2 : ℝ) * (2 * Real.pi)⁻¹) • endJ g e.1.1).mulVec
          (WithLp.equiv 2 (G.UnitFrame (I := I) → ℝ) w) +
        (0 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ).mulVec
          (WithLp.equiv 2 (G.UnitFrame (I := I) → ℝ) u)) =
    (2 * Real.pi)⁻¹ • (endJ g e.1.1).mulVec (WithLp.equiv 2 (G.UnitFrame (I := I) → ℝ) w)
  simp only [hinv, Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
    smul_smul]
  congr 1
  ring

/-- The radial and angular part of the frame change, entry by entry. -/
def coeffC (e : NodeEnd g p) (i k : G.UnitFrame (I := I)) (t : ℝ) : ℝ :=
  -Real.cos (2 * Real.pi * t) * (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) i k -
    Real.sin (2 * Real.pi * t) * endJ g e.1.1 i k

lemma coeffC_contDiff (e : NodeEnd g p) (i k : G.UnitFrame (I := I)) :
    ContDiff ℝ ∞ (coeffC e i k) :=
  (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg).mul contDiff_const).sub
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

lemma coeffC_periodic (e : NodeEnd g p) (i k : G.UnitFrame (I := I)) :
    Function.Periodic (coeffC e i k) 1 := fun t => by
  simp only [coeffC, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma endOp_B_apply (op : ModelChart g p → ChartFirstOrder (G.UnitFrame (I := I)))
    (e : NodeEnd g p) (y : PlaneCoord) (i j : G.UnitFrame (I := I)) :
    (endOp op e).B y i j =
      ∑ k, Real.exp (-y 1) * coeffC e i k (y 0) *
        (op (Sum.inr (Sum.inl e))).B (endToDisc y) k j := by
  show (nodeTgtFrameInv g e.1.1 y * (op (Sum.inr (Sum.inl e))).B (endToDisc y)) i j = _
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [nodeTgtFrameInv, coeffC, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]

lemma contDiffOn_B_disk (op : ModelChart g p → ChartFirstOrder (G.UnitFrame (I := I)))
    (hop : ∀ a, (op a).SmoothEllipticOn ((modelChartSystem hg hp).chart a).target)
    (e : NodeEnd g p) (k j : G.UnitFrame (I := I)) (m : ℕ) :
    ContDiffOn ℝ m (fun x => (op (Sum.inr (Sum.inl e))).B x k j) (disk 1) :=
  (hop (Sum.inr (Sum.inl e))).2.1 k j m

lemma contDiffOn_endOp_B (op : ModelChart g p → ChartFirstOrder (G.UnitFrame (I := I)))
    (hop : ∀ a, (op a).SmoothEllipticOn ((modelChartSystem hg hp).chart a).target)
    (e : NodeEnd g p) (i j : G.UnitFrame (I := I)) (m : ℕ) :
    ContDiffOn ℝ m (fun y => (endOp op e).B y i j) {y : PlaneCoord | 0 < y 1} := by
  rw [show (fun y => (endOp op e).B y i j) = _ from funext fun y => endOp_B_apply op e y i j]
  refine ContDiffOn.sum fun k _ => ?_
  have h0 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hcoef : ContDiff ℝ ∞ (fun y : PlaneCoord => Real.exp (-y 1) * coeffC e i k (y 0)) :=
    (Real.contDiff_exp.comp h1.neg).mul ((coeffC_contDiff e i k).comp h0)
  have hmaps : {y : PlaneCoord | 0 < y 1} ⊆ endToDisc ⁻¹' disk 1 := fun y hy => by
    show endToDisc y ∈ disk 1
    simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
  have hBc := (contDiffOn_B_disk hg hp op hop e k j m).comp
    (endToDisc_contDiff.of_le (by exact_mod_cast le_top)).contDiffOn hmaps
  exact (hcoef.of_le (by exact_mod_cast le_top)).contDiffOn.mul hBc

lemma decay_endOp_B (op : ModelChart g p → ChartFirstOrder (G.UnitFrame (I := I)))
    (hop : ∀ a, (op a).SmoothEllipticOn ((modelChartSystem hg hp).chart a).target)
    (e : NodeEnd g p) (i j : G.UnitFrame (I := I)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : PlaneCoord, 1 < y 1 →
      ‖iteratedFDeriv ℝ n (fun z => (endOp op e).B z i j) y‖ ≤ C * Real.exp (-(y 1 - 1)) := by
  rw [show (fun z => (endOp op e).B z i j) = _ from funext fun z => endOp_B_apply op e z i j]
  exact decay_disc (fun k t => coeffC e i k t) (fun k => coeffC_contDiff e i k)
    (fun k => coeffC_periodic e i k) (fun k x => (op (Sum.inr (Sum.inl e))).B x k j)
    (fun k => contDiffOn_infty.mpr fun m => contDiffOn_B_disk hg hp op hop e k j m) n

lemma bij_add_J {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) (hJ : J * J = -1)
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) : Function.Bijective (a • J + b • 1).mulVec := by
  have hs : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h
    have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hab.elim (fun h => h ((pow_eq_zero_iff two_ne_zero).mp ha))
      (fun h => h ((pow_eq_zero_iff two_ne_zero).mp hb))
  have h1 : (a • J + b • 1) * (b • (1 : Matrix ι ι ℝ) - a • J) = (a ^ 2 + b ^ 2) • 1 := by
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hJ, one_mul, mul_one, smul_smul]
    module
  have h2 : (b • (1 : Matrix ι ι ℝ) - a • J) * (a • J + b • 1) = (a ^ 2 + b ^ 2) • 1 := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, hJ, one_mul, mul_one, smul_smul]
    module
  have left : ∀ v, ((a ^ 2 + b ^ 2)⁻¹ • (b • (1 : Matrix ι ι ℝ) - a • J)).mulVec
      ((a • J + b • 1).mulVec v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, smul_mul_assoc, h2, smul_smul, inv_mul_cancel₀ hs, one_smul,
      Matrix.one_mulVec]
  have right : ∀ v, (a • J + b • 1).mulVec
      (((a ^ 2 + b ^ 2)⁻¹ • (b • (1 : Matrix ι ι ℝ) - a • J)).mulVec v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, mul_smul_comm, h1, smul_smul, inv_mul_cancel₀ hs, one_smul,
      Matrix.one_mulVec]
  exact Function.bijective_iff_has_inverse.mpr ⟨_, left, right⟩

lemma bij_symbol (e : NodeEnd g p) {ξ : PlaneCoord} (hξ : ξ ≠ 0) :
    Function.Bijective (ξ 0 • (((1 / 2 : ℝ) * (2 * Real.pi)⁻¹) • endJ g e.1.1) +
      ξ 1 • ((1 / 2 : ℝ) •
        (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ))).mulVec := by
  rw [smul_smul, smul_smul]
  refine bij_add_J _ (endJ_sq g e.1.1) _ _ ?_
  have h : ξ 0 ≠ 0 ∨ ξ 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hξ
    ext i
    fin_cases i
    exacts [h.1, h.2]
  exact h.imp (fun h => mul_ne_zero h (by positivity)) (fun h => mul_ne_zero h (by norm_num))

lemma endToDisc_periodic (y : PlaneCoord) : endToDisc (y + planeDir 0) = endToDisc y :=
  (endToDisc_eq_iff _ _).mpr ⟨1, by rw [Int.cast_one, one_smul]⟩

lemma nodeTgtFrameInv_periodic (j : Fin g.D.N) (y : PlaneCoord) :
    nodeTgtFrameInv g j (y + planeDir 0) = nodeTgtFrameInv g j y := by
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
  unfold nodeTgtFrameInv
  rw [h0, h1, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The bubble end of the model atlas with its operator. -/
def endCyl (op : ModelChart g p → ChartFirstOrder (G.UnitFrame (I := I))) (e : NodeEnd g p) :
    CylindricalEnd (G.UnitFrame (I := I)) (modelChartSystem hg hp) :=
  (modelEndGeom hg hp e).toCylindricalEnd (endOp op e) (endLimit e)
    (.bubble (endJ g e.1.1) (angOp (endJLin e)))

lemma converges_self {ι : Type} [Fintype ι] [DecidableEq ι] (r : CylinderRegion) (k : ℕ)
    (m : PlaneCoord → Matrix ι ι ℝ) (ℓ : ℝ → Matrix ι ι ℝ) (h : ∀ z, m z = ℓ (z 0)) :
    ConvergesToLimit r k m ℓ := by
  intro i j n _ ε hε
  refine ⟨0, fun y _ _ => ?_⟩
  have : (fun z : PlaneCoord => m z i j - ℓ (z 0) i j) = fun _ => 0 := by
    funext z; rw [h z, sub_self]
  rw [this, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
  exact hε.le

lemma nontrivial_frame [Nontrivial I.V] :
    Nontrivial (EuclideanSpace ℝ (G.UnitFrame (I := I))) := by
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have h : 0 < Module.finrank ℝ I.V := Module.finrank_pos
  haveI : Nonempty (G.UnitFrame (I := I)) := Fin.pos_iff_nonempty.mp h
  exact (WithLp.equiv 2 (G.UnitFrame (I := I) → ℝ)).nontrivial

lemma endCyl_admissible [Nontrivial I.V]
    (op : ModelChart g p → ChartFirstOrder (G.UnitFrame (I := I)))
    (hop : ∀ a, (op a).SmoothEllipticOn ((modelChartSystem hg hp).chart a).target)
    (e : NodeEnd g p) : (endCyl hg hp op e).Admissible g.D.k g.D.δ := by
  have hδ : g.D.δ < 1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hδ, _⟩ := hg.1
    exact hδ
  haveI := nontrivial_frame (I := I)
  have hsub : (endCyl hg hp op e).extStrip ⊆ {y : PlaneCoord | 0 < y 1} := by
    intro y hy
    have h : (1 : ℝ) - 1 < y 1 := hy
    show 0 < y 1
    linarith
  refine
    { collar_gluing := ?_
      elliptic := ?_
      periodic_A := fun _ _ _ => rfl
      periodic_B := ?_
      limit_elliptic := fun _ _ hξ => bij_symbol e hξ
      converges_a₁ := converges_self _ _ _ _ fun _ => rfl
      converges_a₀ := converges_self _ _ _ _ fun _ => rfl
      converges_b := ?_
      spectral := ?_ }
  · obtain ⟨w, ε, h⟩ := modelEndGeom_validCollarGluing hg hp e
    exact ⟨w, ε, h⟩
  · refine ⟨fun _ _ _ _ => contDiffOn_const, fun i j m =>
      (contDiffOn_endOp_B hg hp op hop e i j m).mono hsub, fun y _ ξ hξ => ?_⟩
    show Function.Bijective (∑ d : Fin 2, ξ d • (endOp op e).A y d).mulVec
    rw [Fin.sum_univ_two]
    exact bij_symbol e hξ
  · intro y _
    show nodeTgtFrameInv g e.1.1 (y + planeDir 0) *
        (op (Sum.inr (Sum.inl e))).B (endToDisc (y + planeDir 0)) = (endOp op e).B y
    rw [nodeTgtFrameInv_periodic, endToDisc_periodic]
    rfl
  · intro i j n _ ε hε
    obtain ⟨C, _, hC⟩ := decay_endOp_B hg hp op hop e i j n
    have ht : Tendsto (fun d : ℝ => C * Real.exp (-d)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
    obtain ⟨R, hR⟩ := eventually_atTop.mp (ht.eventually (eventually_le_nhds hε))
    refine ⟨R, fun y hy hd => ?_⟩
    have hfun : (fun z : PlaneCoord => (endOp op e).B z i j -
        (0 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) i j) =
        fun z => (endOp op e).B z i j := funext fun z => sub_zero _
    show ‖iteratedFDeriv ℝ n (fun z : PlaneCoord => (endOp op e).B z i j -
        (0 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) i j) y‖ ≤ ε
    rw [hfun]
    exact (hC y hy).trans (hR _ hd)
  · refine ⟨endJ_sq g e.1.1, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_, 1, hδ, ?_⟩
    · intro u z
      rw [(isAngularOperator_angOp (endJLin e)) u z]
      simp only [show (endCyl hg hp op e).limit = endLimit e from rfl, endLimit_formula]
    · ext a
      exact ⟨fun ha => spectrum_subset (endJLin_sq e) ha, by
        rintro ⟨n, rfl⟩
        exact mode_mem_spectrum (endJLin_sq e) n⟩
    · intro i j n _
      obtain ⟨C, _, hC⟩ := decay_endOp_B hg hp op hop e i j n
      refine ⟨C, fun y hy => ?_⟩
      have hfun : (fun z : PlaneCoord => (endOp op e).B z i j -
          (0 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) i j) =
          fun z => (endOp op e).B z i j := funext fun z => sub_zero _
      show ‖iteratedFDeriv ℝ n (fun z : PlaneCoord => (endOp op e).B z i j -
          (0 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) i j) y‖ ≤
        C * Real.exp (-1 * (y 1 - 1))
      rw [hfun, neg_one_mul]
      exact hC y hy

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Ends
