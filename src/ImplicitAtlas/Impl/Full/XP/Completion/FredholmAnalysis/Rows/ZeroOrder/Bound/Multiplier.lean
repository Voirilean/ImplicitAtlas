import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Ends
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.End
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Chart
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.End
import ImplicitAtlas.Specs.Full.EL.WeightedInclusion

/-!
# Multiplication by coefficients with bounded derivatives

Multiplication by a smooth coefficient whose derivatives up to order `k` are bounded preserves
`W^{k,2}` of an open chart set and of a half cylindrical end, and a smooth periodic function all
of whose derivatives decay exponentially belongs to `W^{k,2}` of an end.  These are the facts
needed for the order zero part of the linearized operator (Pardon, arXiv:1309.2370v6, §B.5, §C.5).
The Leibniz rule for weak jets is the one already proved for the bounded Fredholm realization.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange (eval_le)
open scoped ENNReal Topology ContDiff Matrix

theorem mem_idx {m : ℕ × ℕ} {k : ℕ} : m ∈ chartMultiIndices k ↔ m.1 + m.2 ≤ k := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem idx_mono {m k : ℕ} (h : m ≤ k) : chartMultiIndices m ⊆ chartMultiIndices k := by
  intro ab hab
  rw [mem_idx] at hab ⊢
  omega

/-! ### Uniform bounds for derivatives -/

theorem bounded_on_compact {T K : Set PlaneCoord} (hT : IsOpen T) (hK : IsCompact K)
    (hKT : K ⊆ T) {α : PlaneCoord → ℝ} (hα : SmoothOnAll T α) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ m α x‖ ≤ C := by
  have h : ∀ m : ℕ, ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ m α x‖ ≤ C := fun m => by
    have hc : ContinuousOn (fun x => iteratedFDeriv ℝ m α x) T :=
      ((hα m).continuousOn_iteratedFDerivWithin le_rfl hT.uniqueDiffOn).congr
        fun x hx => (iteratedFDerivWithin_of_isOpen m hT hx).symm
    exact hK.exists_bound_of_continuousOn (hc.mono hKT)
  choose C hC using h
  refine ⟨∑ m ∈ Finset.range (n + 1), |C m|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun m hm x hx => ?_⟩
  exact (hC m x hx).trans ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun m => |C m|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))

/-- A coefficient smooth on the closed disc has bounded derivatives on the open disc. -/
theorem bounded_on_disc {α : PlaneCoord → ℝ}
    (hα : IsChartClassicallySmooth (closure bubbleDisc) α) (n : ℕ) :
    SmoothOnAll bubbleDisc α ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ n, ∀ x ∈ bubbleDisc, ‖iteratedFDeriv ℝ m α x‖ ≤ C := by
  have hball : bubbleDisc = Metric.ball (0 : PlaneCoord) 1 := rfl
  have hcl : closure bubbleDisc = Metric.closedBall (0 : PlaneCoord) 1 := by
    rw [hball]
    exact closure_ball _ one_ne_zero
  have hopen : IsOpen bubbleDisc := hball ▸ Metric.isOpen_ball
  have hU : UniqueDiffOn ℝ (closure bubbleDisc) := by
    rw [hcl]
    refine uniqueDiffOn_convex (convex_closedBall _ _) ⟨0, ?_⟩
    rw [interior_closedBall _ one_ne_zero]
    exact Metric.mem_ball_self one_pos
  have hsub : bubbleDisc ⊆ closure bubbleDisc := subset_closure
  have hK : IsCompact (closure bubbleDisc) := by
    rw [hcl]
    exact isCompact_closedBall _ _
  refine ⟨fun m => (hα m).mono hsub, ?_⟩
  have h : ∀ m : ℕ, ∃ C : ℝ, ∀ x ∈ closure bubbleDisc,
      ‖iteratedFDerivWithin ℝ m α (closure bubbleDisc) x‖ ≤ C := fun m =>
    hK.exists_bound_of_continuousOn ((hα m).continuousOn_iteratedFDerivWithin le_rfl hU)
  choose C hC using h
  refine ⟨∑ m ∈ Finset.range (n + 1), |C m|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun m hm x hx => ?_⟩
  have e : iteratedFDeriv ℝ m α x = iteratedFDerivWithin ℝ m α (closure bubbleDisc) x := by
    rw [← iteratedFDerivWithin_of_isOpen m hopen hx]
    exact iteratedFDerivWithin_subset hsub hopen.uniqueDiffOn hU (hα m) hx
  rw [e]
  exact (hC m x (hsub hx)).trans ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun m => |C m|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))

/-! ### The product of a jet with a coefficient -/

theorem mul_memLp {U P : Set PlaneCoord} (hU : IsOpen U)
    (hP : volume.restrict P ≤ volume.restrict U) {k : ℕ} (hk : 1 ≤ k) {α : PlaneCoord → ℝ}
    (hα : SmoothOnAll U α) {C : ℝ} (hC : 0 ≤ C) {w : PlaneCoord → ℝ}
    (hb : ∀ m ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ m α x‖ ≤ C * w x) (hw : ∀ x ∈ U, 0 ≤ w x)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : IsWordJet U k f G)
    (hL : ∀ cd ∈ chartMultiIndices k,
      Memℒp (fun x => w x * |G cd x|) 2 (volume.restrict P)) :
    IsWordJet U k (fun x => α x * f x) (fun ab => evalTerms (termsXY α ab.2 ab.1) G) ∧
      ∀ ab ∈ chartMultiIndices k,
        Memℒp (evalTerms (termsXY α ab.2 ab.1) G) 2 (volume.restrict P) := by
  have hH := hG.mul hU hα
  refine ⟨hH, fun ab hab => ?_⟩
  have hm : AEStronglyMeasurable (evalTerms (termsXY α ab.2 ab.1) G) (volume.restrict P) :=
    (jet_aesm hU hH hk hab).mono_measure hP
  have hg : Memℒp (fun x => (2 : ℝ) ^ k * C * ∑ cd ∈ chartMultiIndices k, w x * |G cd x|) 2
      (volume.restrict P) :=
    (memℒp_finset_sum (chartMultiIndices k) hL).const_mul _
  refine Memℒp.mono' hg hm ?_
  have hae : ∀ᵐ x ∂volume.restrict P, x ∈ U := ae_mono hP (ae_restrict_mem hU.measurableSet)
  filter_upwards [hae] with x hx
  have h := eval_le hU hα (mem_idx.mp hab) hx (mul_nonneg hC (hw x hx)) (G := G)
    (fun _ m hm => hb m hm x hx)
  rw [Real.norm_eq_abs]
  refine h.trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun cd _ => by ring

theorem chart_mul {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (hk : 1 ≤ k)
    {α : PlaneCoord → ℝ} (hα : SmoothOnAll U α) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ m ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ m α x‖ ≤ C) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) : IsChartSobolev U k 2 (fun x => α x * f x) := by
  obtain ⟨G, hG⟩ := hf
  have hJ : IsWordJet U k f G := fun ab hab => (hG ab hab).1
  obtain ⟨h1, h2⟩ := mul_memLp (w := fun _ => (1 : ℝ)) hU le_rfl hk hα hC
    (fun m hm x hx => by rw [mul_one]; exact hb m hm x hx) (fun _ _ => zero_le_one) hJ
    (fun cd hcd => by
      simp only [one_mul]
      exact (hG cd hcd).2.norm)
  exact ⟨_, fun ab hab => ⟨h1 ab hab, h2 ab hab⟩⟩

theorem end_mul {dir : EndDirection} {N : ℝ} {k : ℕ} (hk : 1 ≤ k) {α : PlaneCoord → ℝ}
    (hα : SmoothOnAll (dir.region N).strip α) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ m ≤ k, ∀ x ∈ (dir.region N).strip, ‖iteratedFDeriv ℝ m α x‖ ≤ C)
    (hp : ∀ y ∈ (dir.region N).strip, α (y + planeDir 0) = α y) {f : PlaneCoord → ℝ}
    (hf : IsEndSobolev (dir.region N) k f) :
    IsEndSobolev (dir.region N) k (fun x => α x * f x) := by
  have hU := (dir.region N).isOpen_strip
  obtain ⟨hfp, G, hG⟩ := hf
  have hJ : IsWordJet (dir.region N).strip k f G := fun ab hab => (hG ab hab).1
  obtain ⟨h1, h2⟩ := mul_memLp (w := fun _ => (1 : ℝ)) hU (period_le_strip dir N) hk hα hC
    (fun m hm x hx => by rw [mul_one]; exact hb m hm x hx) (fun _ _ => zero_le_one) hJ
    (fun cd hcd => by
      simp only [one_mul]
      exact (endJet_memLp hk hG hcd).norm)
  refine ⟨?_, _, fun ab hab => ⟨h1 ab hab, lintegral_sq_lt_top (h2 ab hab)⟩⟩
  unfold IsEndPeriodic at *
  filter_upwards [hfp, ae_restrict_mem hU.measurableSet] with y hy hm
  rw [hp y hm, hy]

/-- A smooth periodic function whose derivatives decay exponentially lies in `W^{k,2}`. -/
theorem end_decay {dir : EndDirection} {N : ℝ} {k : ℕ} (hk : 1 ≤ k) {α : PlaneCoord → ℝ}
    (hα : SmoothOnAll (dir.region N).strip α) {C : ℝ} (hC : 0 ≤ C) {ν : ℝ} (hν : 0 < ν)
    (hb : ∀ m ≤ k, ∀ x ∈ (dir.region N).strip,
      ‖iteratedFDeriv ℝ m α x‖ ≤ C * Real.exp (-ν * (dir.region N).distance x))
    (hp : ∀ y ∈ (dir.region N).strip, α (y + planeDir 0) = α y) :
    IsEndSobolev (dir.region N) k α := by
  have hU := (dir.region N).isOpen_strip
  obtain ⟨σ, hσ, hdist, -, -, hper⟩ := region_affine dir N
  have hJ : IsWordJet (dir.region N).strip k (fun _ => (1 : ℝ)) (constJet 1) :=
    IsWordJet.const _ _ _
  have hwm : AEStronglyMeasurable (fun x => Real.exp (-ν * (dir.region N).distance x))
      (volume.restrict (dir.region N).period) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (dir.region N).continuous_distance)).aestronglyMeasurable
  have hw : Memℒp (fun x => Real.exp (-ν * (dir.region N).distance x)) 2
      (volume.restrict (dir.region N).period) := by
    refine (memℒp_two_iff_integrable_sq hwm).2 ⟨hwm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
    have e : (fun x => ENNReal.ofReal (Real.exp (-ν * (dir.region N).distance x) ^ 2)) =
        fun x => ENNReal.ofReal (Real.exp (-(2 * ν) * (σ * (x 1 - N)))) := by
      funext x
      rw [sq, ← Real.exp_add, hdist x]
      congr 2
      ring
    rw [e]
    exact lintegral_exp_period hσ hν _ hper
  obtain ⟨h1, h2⟩ := mul_memLp (w := fun x => Real.exp (-ν * (dir.region N).distance x)) hU
    (period_le_strip dir N) hk hα hC hb (fun _ _ => (Real.exp_pos _).le) hJ
    (fun cd _ => by
      by_cases h : cd = (0, 0)
      · have e : (fun x => Real.exp (-ν * (dir.region N).distance x) * |constJet 1 cd x|) =
            fun x => Real.exp (-ν * (dir.region N).distance x) := by
          funext x
          simp only [constJet, if_pos h, abs_one, mul_one]
        rw [e]
        exact hw
      · have e : (fun x => Real.exp (-ν * (dir.region N).distance x) * |constJet 1 cd x|) =
            fun _ => (0 : ℝ) := by
          funext x
          simp only [constJet, if_neg h, abs_zero, mul_zero]
        rw [e]
        exact Memℒp.zero')
  have h1' : IsWordJet (dir.region N).strip k α
      (fun ab => evalTerms (termsXY α ab.2 ab.1) (constJet 1)) :=
    h1.congr_fun (Eventually.of_forall fun x => mul_one _)
  refine ⟨?_, _, fun ab hab => ⟨h1' ab hab, lintegral_sq_lt_top (h2 ab hab)⟩⟩
  unfold IsEndPeriodic
  filter_upwards [ae_restrict_mem hU.measurableSet] with y hm
  exact hp y hm

/-! ### Vector valued sections -/

variable {ι : Type} [Fintype ι]

theorem chartVec_mul {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (hk : 1 ≤ k)
    {M : PlaneCoord → Matrix ι ι ℝ} (hM : ∀ i j, SmoothOnAll U (fun x => M x i j))
    (hb : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ k, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ m (fun y => M y i j) x‖ ≤ C)
    {f : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec U k 2 f) :
    IsChartSobolevVec U k 2 (fun x => (M x).mulVec (f x)) := by
  intro i
  have e : (fun x => (M x).mulVec (f x) i) = ∑ j, fun x => M x i j * f x j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [e]
  refine Finset.sum_induction _ (IsChartSobolev U k 2) (fun a b ha hb => sobolev_add hU ha hb)
    sobolev_zero (fun j _ => ?_)
  obtain ⟨C, hC, h⟩ := hb i j
  exact chart_mul hU hk (hM i j) hC h (hf j)

theorem endVec_mul {dir : EndDirection} {N : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {M : PlaneCoord → Matrix ι ι ℝ}
    (hM : ∀ i j, SmoothOnAll (dir.region N).strip (fun x => M x i j))
    (hb : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ k, ∀ x ∈ (dir.region N).strip,
      ‖iteratedFDeriv ℝ m (fun y => M y i j) x‖ ≤ C)
    (hp : ∀ y ∈ (dir.region N).strip, M (y + planeDir 0) = M y)
    {f : PlaneCoord → ι → ℝ} (hf : IsEndSobolevVec (dir.region N) k f) :
    IsEndSobolevVec (dir.region N) k (fun x => (M x).mulVec (f x)) := by
  intro i
  have e : (fun x => (M x).mulVec (f x) i) = ∑ j, fun x => M x i j * f x j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [e]
  refine Finset.sum_induction _ (IsEndSobolev (dir.region N) k)
    (fun a b ha hb => endSobolev_add hk ha hb) endSobolev_zero (fun j _ => ?_)
  obtain ⟨C, hC, h⟩ := hb i j
  exact end_mul hk (hM i j) hC h (fun y hy => by rw [hp y hy]) (hf j)

theorem endSobolev_mono {r : CylinderRegion} {m k : ℕ} (h : m ≤ k) {f : PlaneCoord → ℝ}
    (hf : IsEndSobolev r k f) : IsEndSobolev r m f := by
  obtain ⟨hp, G, hG⟩ := hf
  exact ⟨hp, G, fun ab hab => hG ab (idx_mono h hab)⟩

theorem chartSobolev_mono {U : Set PlaneCoord} {m k : ℕ} (h : m ≤ k) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) : IsChartSobolev U m 2 f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ab hab => hG ab (idx_mono h hab)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound
