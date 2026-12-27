import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.FarEnd

/-!
# The local pieces of the parametrix

The cut off local solution on a disc, and the identification of the image of a source supported in
one chart on all charts (Pardon, arXiv:1309.2370v6, B.5.2).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric KernelRange
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (HasSmoothChartInverse hasSmoothChartInverse_id)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped ENNReal Topology ContDiff Manifold

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Norms of functions equal almost everywhere, and of sums -/

theorem chart_congr {U : Set PlaneCoord} {m : ℕ} {f g : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] g) :
    chartSobolevNorm U m 2 f = chartSobolevNorm U m 2 g ∧
      (IsChartSobolev U m 2 f ↔ IsChartSobolev U m 2 g) := by
  have e : ∀ G, HasChartWeakJet U m 2 f G ↔ HasChartWeakJet U m 2 g G := by
    intro G
    unfold HasChartWeakJet
    refine forall₂_congr fun ab _ => ?_
    unfold chartWeakDerivMulti
    exact and_congr (chartWeakDerivWord_congr U _ h _) Iff.rfl
  refine ⟨?_, exists_congr e⟩
  unfold chartSobolevNorm chartSobolevENorm chartSobolevNormPow
  congr 2
  exact iInf_congr fun G => iInf_congr_Prop (e G) fun _ => rfl

theorem vec_congr {U : Set PlaneCoord} {m : ℕ} {f g : PlaneCoord → ι → ℝ}
    (h : f =ᵐ[volume.restrict U] g) :
    chartSobolevNormVec U m 2 f = chartSobolevNormVec U m 2 g ∧
      (IsChartSobolevVec U m 2 f ↔ IsChartSobolevVec U m 2 g) := by
  have hi : ∀ i, (fun y => f y i) =ᵐ[volume.restrict U] fun y => g y i := fun i =>
    h.mono fun y hy => congrFun hy i
  exact ⟨Finset.sum_congr rfl fun i _ => (chart_congr (hi i)).1,
    forall_congr' fun i => (chart_congr (hi i)).2⟩

theorem vec_sum {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {α : Type*} (s : Finset α)
    (f : α → PlaneCoord → ι → ℝ) (hf : ∀ t ∈ s, IsChartSobolevVec U m 2 (f t)) :
    IsChartSobolevVec U m 2 (fun y => ∑ t ∈ s, f t y) ∧
      chartSobolevNormVec U m 2 (fun y => ∑ t ∈ s, f t y) ≤
        (chartMultiIndices m).card * ∑ t ∈ s, chartSobolevNormVec U m 2 (f t) := by
  have e : ∀ i, (fun y => (∑ t ∈ s, f t y) i) = fun y => ∑ t ∈ s, f t y i := fun i => by
    funext y
    rw [Finset.sum_apply]
  have h := fun i => chart_sum hU (m := m) s (fun t y => f t y i) (fun t ht => hf t ht i)
  refine ⟨fun i => by rw [e]; exact (h i).1, ?_⟩
  unfold chartSobolevNormVec
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [e]
  exact (h i).2

theorem vec_zero_norm (U : Set PlaneCoord) (hU : IsOpen U) (m : ℕ) :
    IsChartSobolevVec U m 2 (fun _ => (0 : ι → ℝ)) ∧
      chartSobolevNormVec U m 2 (fun _ => (0 : ι → ℝ)) ≤ 0 := by
  have h := vec_sum hU (m := m) (∅ : Finset ℕ) (fun _ _ => (0 : ι → ℝ)) (by simp)
  simpa using h

/-! ### Linearity of the constructions -/

theorem per_summable {v : PlaneCoord → ι → ℝ} {y₀ : PlaneCoord} {ρ : ℝ} (hρ : ρ < 1)
    (hv : ∀ y ∉ closedBall y₀ ρ, v y = 0) (y : PlaneCoord) (i : ι) :
    Summable fun n : ℤ => v (y + (n : ℝ) • planeDir 0) i := by
  refine summable_of_ne_finset_zero
    (s := Finset.Icc (⌊y₀ 0 - y 0⌋ - 3) (⌊y₀ 0 - y 0⌋ + 4)) fun n hn => ?_
  have : y + (n : ℝ) • planeDir 0 ∉ closedBall y₀ ρ := by
    intro hm
    refine hn ?_
    rw [mem_closedBall, dist_eq_norm] at hm
    have h1 := (abs_coord_le (y + (n : ℝ) • planeDir 0 - y₀) 0).trans hm
    have e : (y + (n : ℝ) • planeDir 0 - y₀ : PlaneCoord) 0 = y 0 + n - y₀ 0 := by
      have : (y + (n : ℝ) • planeDir 0 - y₀ : PlaneCoord) 0 =
          (y + (n : ℝ) • planeDir 0 : PlaneCoord) 0 - y₀ 0 := rfl
      rw [this, shift_coord]
    rw [e] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have f1 := Int.floor_le (y₀ 0 - y 0)
    have f2 := Int.lt_floor_add_one (y₀ 0 - y 0)
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · have : (⌊y₀ 0 - y 0⌋ : ℝ) - 3 ≤ n := by linarith
      exact_mod_cast this
    · have : (n : ℝ) ≤ ⌊y₀ 0 - y 0⌋ + 4 := by linarith
      exact_mod_cast this
  rw [hv _ this, Pi.zero_apply]

theorem per_sub {v w : PlaneCoord → ι → ℝ} {y₀ : PlaneCoord} {ρ : ℝ} (hρ : ρ < 1)
    (hv : ∀ y ∉ closedBall y₀ ρ, v y = 0) (hw : ∀ y ∉ closedBall y₀ ρ, w y = 0) :
    per (v - w) = per v - per w := by
  funext y i
  unfold per
  simp only [Pi.sub_apply]
  exact tsum_sub (per_summable hρ hv y i) (per_summable hρ hw y i)

theorem per_add {v w : PlaneCoord → ι → ℝ} {y₀ : PlaneCoord} {ρ : ℝ} (hρ : ρ < 1)
    (hv : ∀ y ∉ closedBall y₀ ρ, v y = 0) (hw : ∀ y ∉ closedBall y₀ ρ, w y = 0) :
    per (fun y => v y + w y) = fun y => per v y + per w y := by
  funext y i
  unfold per
  simp only [Pi.add_apply]
  exact tsum_add (per_summable hρ hv y i) (per_summable hρ hw y i)

variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}

theorem chartSection_sub (a c : D.A) (T : BundleCocycle D.S ι) (h₁ h₂ : PlaneCoord → ι → ℝ) :
    chartSection D a T (h₁ - h₂) c = chartSection D a T h₁ c - chartSection D a T h₂ c := by
  funext z
  unfold chartSection
  simp only [Pi.sub_apply]
  split_ifs
  · rw [Matrix.mulVec_sub]
  · rw [sub_zero]

theorem pull_sub (e : D.E) (w ε : ℝ) (a : D.A) (T : BundleCocycle D.S ι)
    (Fr : PlaneCoord → Matrix ι ι ℝ) (ρ : ℝ) (h₁ h₂ : PlaneCoord → ι → ℝ) :
    pull D e w ε a T Fr ρ (h₁ - h₂) =
      pull D e w ε a T Fr ρ h₁ - pull D e w ε a T Fr ρ h₂ := by
  funext y
  unfold pull
  simp only [Pi.sub_apply, chartSection_sub]
  split_ifs
  · rw [Matrix.mulVec_sub, smul_sub]
  · rw [sub_zero]

theorem push_sub (e : D.E) (y₀ : PlaneCoord) (r : ℝ) (τ : PlaneCoord → PlaneCoord)
    (Fr : PlaneCoord → Matrix ι ι ℝ) (v w : PlaneCoord → ι → ℝ) :
    push D e y₀ r τ Fr (v - w) = push D e y₀ r τ Fr v - push D e y₀ r τ Fr w := by
  funext z
  unfold push
  simp only [Pi.sub_apply]
  split_ifs
  · rw [Matrix.mulVec_sub]
  · rw [sub_zero]

/-! ### Multiplication by a smooth factor -/

theorem smul_bound (m : ℕ) {wf : PlaneCoord → ℝ} (hwf : ContDiff ℝ ∞ wf) {x : PlaneCoord} {ρ : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : PlaneCoord → ι → ℝ, (∀ y ∉ closedBall x ρ, h y = 0) →
      IsChartSobolevVec univ m 2 h →
      IsChartSobolevVec univ m 2 (fun y => wf y • h y) ∧
        chartSobolevNormVec univ m 2 (fun y => wf y • h y) ≤
          C * chartSobolevNormVec univ m 2 h := by
  set U : Set PlaneCoord := ball x (|ρ| + 1) with hU
  have hUo : IsOpen U := isOpen_ball
  have hUc : IsCompact (closure U) :=
    (isCompact_closedBall x (|ρ| + 1)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  obtain ⟨C, hC, h⟩ := transport_pt (ι := ι) m hUo hUc (fun _ => True) (fun h y => wf y • h y)
    (fun z _ => ⟨univ, isOpen_univ, mem_univ z, id, fun y => wf y • (1 : Matrix ι ι ℝ),
      fun r => contDiff_id.contDiffOn, hasSmoothChartInverse_id _ isOpen_univ,
      fun r => by
        refine ContDiff.contDiffOn ?_
        refine contDiff_pi.2 fun i => contDiff_pi.2 fun i' => ?_
        show ContDiff ℝ r fun y => wf y * (1 : Matrix ι ι ℝ) i i'
        exact (contDiff_infty.1 hwf r).mul contDiff_const,
      fun f _ y _ => by
        show wf y • f y = (wf y • (1 : Matrix ι ι ℝ)) *ᵥ f y
        rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec]⟩)
  refine ⟨(chartMultiIndices m).card * C, mul_nonneg (Nat.cast_nonneg _) hC, fun f hf hfs => ?_⟩
  obtain ⟨h1, h2⟩ := h f trivial hfs
  have hsub : closedBall x ρ ⊆ U :=
    closedBall_subset_ball (lt_of_le_of_lt (le_abs_self ρ) (lt_add_one _))
  have h3 := vec_univ hUo (isClosed_ball (x := x) (ε := ρ)) hsub h1
    (fun y hy => by rw [hf y hy, smul_zero])
  refine ⟨h3.1, h3.2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-! ### The cut off local solution -/

set_option maxHeartbeats 2000000 in
theorem local_piece (P : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U)
    (hP : P.SmoothEllipticOn U) (x : PlaneCoord) {r : ℝ} (hr : 0 < r) (hsub : closedBall x r ⊆ U)
    (solve : ∀ f : PlaneCoord → ι → ℝ,
      (∀ i, Memℒp (fun y => f y i) 2 (volume.restrict (ball x r))) →
      ∃ u : PlaneCoord → ι → ℝ, (∀ i, Memℒp (fun y => u y i) 2 (volume.restrict (ball x r))) ∧
        P.WeakEquation (ball x r) u f ∧ ∀ i,
          (eLpNorm (fun y => u y i) 2 (volume.restrict (ball x r))).toReal ≤
            ∑ j, (eLpNorm (fun y => f y j) 2 (volume.restrict (ball x r))).toReal)
    (k : ℕ) (hk : 2 ≤ k) (M : ℝ) (f : ℕ → PlaneCoord → ι → ℝ)
    (hf0 : ∀ n, ∀ y ∉ closedBall x (r / 2), f n y = 0)
    (hfs : ∀ n, IsChartSobolevVec univ (k - 1) 2 (f n))
    (hfM : ∀ n, chartSobolevNormVec univ (k - 1) 2 (f n) ≤ M) :
    ∃ (v R : ℕ → PlaneCoord → ι → ℝ) (G : ℕ → ι → ℕ × ℕ → PlaneCoord → ℝ),
      (∀ n, ∀ y ∉ closedBall x (3 * r / 4), v n y = 0) ∧
      (∀ n, ∀ y ∉ closedBall x (3 * r / 4), R n y = 0) ∧
      (∀ n i ab, ∀ y ∉ closedBall x (3 * r / 4), G n i ab y = 0) ∧
      (∀ n i, HasChartWeakJet univ k 2 (fun y => v n y i) (G n i)) ∧
      (∀ n, ∀ᵐ y : PlaneCoord, P.onJet y (v n y)
        (fun d i => G n i (if d = 0 then (1, 0) else (0, 1)) y) = f n y + R n y) ∧
      (∀ n, IsChartSobolevVec univ (k - 1) 2 (R n)) ∧
      (∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b →
          chartSobolevNormVec univ (k - 1) 2 (R (ns (ms a)) - R (ns (ms b))) < ε) := by
  classical
  have h00 : ∀ n : ℕ, ((0:ℕ), (0:ℕ)) ∈ chartMultiIndices n := fun n => extMem_idx.mpr (by simp)
  set B : Set PlaneCoord := ball x r with hB
  set V : Set PlaneCoord := ball x (7 * r / 8) with hV
  set W : Set PlaneCoord := ball x (15 * r / 16) with hW
  set K : Set PlaneCoord := closedBall x (3 * r / 4) with hK
  have hBo : IsOpen B := isOpen_ball
  have hVo : IsOpen V := isOpen_ball
  have hWo : IsOpen W := isOpen_ball
  have hKc : IsClosed K := isClosed_ball
  have hKV : K ⊆ V := closedBall_subset_ball (by linarith)
  have hVW : V ⊆ W := ball_subset_ball (by linarith)
  have hWB : W ⊆ B := ball_subset_ball (by linarith)
  have hBU : B ⊆ U := ball_subset_closedBall.trans hsub
  have hVU : V ⊆ U := (hVW.trans hWB).trans hBU
  have rc : ∀ s t : ℝ, 0 < s → s < t → IsChartRelCompact (ball x s) (ball x t) := by
    intro s t hs hst
    refine ⟨?_, ?_⟩ <;> rw [closure_ball x hs.ne']
    · exact isCompact_closedBall _ _
    · exact closedBall_subset_ball hst
  have rcU : IsChartRelCompact W U := by
    refine ⟨?_, ?_⟩ <;> rw [hW, closure_ball x (by positivity : (15 * r / 16) ≠ 0)]
    · exact isCompact_closedBall _ _
    · exact (closedBall_subset_closedBall (by linarith)).trans hsub
  obtain ⟨C, hC, hest⟩ :=
    XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.chartInteriorEstimate P U hU hP k
      (by omega) V W hVo hWo (rc _ _ (by positivity) (by linarith)) rcU
  -- the data are square integrable on the disc
  have hfj : ∀ n i, ∃ F, HasChartWeakJet univ (k - 1) 2 (fun y => f n y i) F := fun n i => hfs n i
  choose F hF using hfj
  have hfi : ∀ n i, chartSobolevNorm univ (k - 1) 2 (fun y => f n y i) ≤ M := fun n i =>
    (Finset.single_le_sum (f := fun i => chartSobolevNorm univ (k - 1) 2 (fun y => f n y i))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans (hfM n)
  have M0 : 0 ≤ M := (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg).trans (hfM 0)
  have hf2 : ∀ n i, Memℒp (fun y => f n y i) 2 (volume.restrict B) ∧
      (eLpNorm (fun y => f n y i) 2 (volume.restrict B)).toReal ≤ M := by
    intro n i
    have h1 := le_cnorm isOpen_univ (hfs n i) (fun ab hab => (hF n i ab hab).1) (h00 _)
    have e : F n i (0, 0) =ᵐ[volume] fun y => f n y i := by
      have h2 : (fun y => f n y i) =ᵐ[volume.restrict univ] F n i (0, 0) := (hF n i _ (h00 _)).1
      rw [Measure.restrict_univ] at h2
      exact h2.symm
    have h3 : Memℒp (fun y => f n y i) 2 volume := by
      have h4 := h1.1
      rw [Measure.restrict_univ] at h4
      exact h4.ae_eq e
    refine ⟨h3.restrict B, ?_⟩
    have h5 : eLpNorm (fun y => f n y i) 2 (volume.restrict B) ≤
        eLpNorm (F n i (0, 0)) 2 (volume.restrict univ) := by
      rw [Measure.restrict_univ, eLpNorm_congr_ae e]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    exact (ENNReal.toReal_mono h1.1.eLpNorm_ne_top h5).trans (h1.2.trans (hfi n i))
  have hsol := fun n => solve (f n) fun i => (hf2 n i).1
  choose u hu2 hueq hub using hsol
  set c0 : ℝ := Fintype.card ι * M with hc0
  have c00 : 0 ≤ c0 := mul_nonneg (Nat.cast_nonneg _) M0
  have hub' : ∀ n i, (eLpNorm (fun y => u n y i) 2 (volume.restrict B)).toReal ≤ c0 := by
    intro n i
    refine (hub n i).trans ((Finset.sum_le_sum fun j _ => (hf2 n j).2).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  -- the interior estimate
  have hu0 : ∀ n i, HasChartWeakJet W 0 2 (fun y => u n y i) (fun _ y => u n y i) := by
    intro n i ab hab
    have e : ab = (0, 0) := by
      have := extMem_idx.mp hab
      exact Prod.ext (by omega) (by omega)
    subst e
    exact ⟨EventuallyEq.rfl, (hu2 n i).mono_measure (Measure.restrict_mono hWB le_rfl)⟩
  have hu0n : ∀ n, chartSobolevNormVec W 0 2 (u n) ≤ Fintype.card ι * c0 := by
    intro n
    have h1 : ∀ i, chartSobolevNorm W 0 2 (fun y => u n y i) ≤ c0 := by
      intro i
      refine (cnorm_le_sum hWo (hu0 n i)).trans ?_
      have e : chartMultiIndices 0 = {(0, 0)} := by
        ext ab
        rw [Finset.mem_singleton]
        constructor
        · intro h
          have := extMem_idx.mp h
          exact Prod.ext (by omega) (by omega)
        · intro h
          rw [h]
          exact h00 0
      rw [e, Finset.sum_singleton]
      refine le_trans ?_ (hub' n i)
      exact ENNReal.toReal_mono (hu2 n i).eLpNorm_ne_top
        (eLpNorm_mono_measure _ (Measure.restrict_mono hWB le_rfl))
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hgW : ∀ n i, HasChartWeakJet W (k - 1) 2 (fun y => f n y i) (F n i) := fun n i ab hab =>
    ⟨word_restrict isOpen_univ hWo (subset_univ _) _ _ _ (hF n i ab hab).1,
      (hF n i ab hab).2.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)⟩
  have hgWn : ∀ n, chartSobolevNormVec W (k - 1) 2 (f n) ≤
      Fintype.card ι * ((chartMultiIndices (k - 1)).card * M) := by
    intro n
    have h1 : ∀ i, chartSobolevNorm W (k - 1) 2 (fun y => f n y i) ≤
        (chartMultiIndices (k - 1)).card * M := by
      intro i
      refine (cnorm_le_sum hWo (hgW n i)).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => M) fun ab hab => ?_).trans (le_of_eq ?_)
      · have h2 := le_cnorm isOpen_univ (hfs n i) (fun cd hcd => (hF n i cd hcd).1) hab
        refine le_trans ?_ (h2.2.trans (hfi n i))
        exact ENNReal.toReal_mono h2.1.eLpNorm_ne_top
          (eLpNorm_mono_measure _ (Measure.restrict_mono (subset_univ _) le_rfl))
      · rw [Finset.sum_const, nsmul_eq_mul]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have huV := fun n => hest (u n) (f n) (weakEquation_mono P hBo hWB (hueq n))
    (fun i => ⟨_, hu0 n i⟩) (fun i => ⟨_, hgW n i⟩)
  set cV : ℝ := C * (Fintype.card ι * c0 +
    Fintype.card ι * ((chartMultiIndices (k - 1)).card * M)) with hcV
  have huVn : ∀ n, chartSobolevNormVec V k 2 (u n) ≤ cV := fun n =>
    (huV n).2.trans (mul_le_mul_of_nonneg_left (add_le_add (hu0n n) (hgWn n)) hC.le)
  have hHex : ∀ n i, ∃ H, HasChartWeakJet V k 2 (fun y => u n y i) H := fun n i => (huV n).1 i
  choose H hH using hHex
  have hHj : ∀ n i, IsWordJet V k (fun y => u n y i) (H n i) := fun n i ab hab => (hH n i ab hab).1
  have hHM : ∀ n i, ∀ ab ∈ chartMultiIndices k,
      (eLpNorm (H n i ab) 2 (volume.restrict V)).toReal ≤ cV := by
    intro n i ab hab
    refine (le_cnorm hVo ((huV n).1 i) (hHj n i) hab).2.trans ?_
    exact (Finset.single_le_sum (f := fun i => chartSobolevNorm V k 2 (fun y => u n y i))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans (huVn n)
  -- the cut off
  let ψ : ContDiffBump x := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  have ψs : ContDiff ℝ ∞ (ψ : PlaneCoord → ℝ) := ψ.contDiff
  have ψm : ∀ (s : Set PlaneCoord), SmoothOnAll s (ψ : PlaneCoord → ℝ) := fun s m =>
    (contDiff_infty.1 ψs m).contDiffOn
  have ψ0 : ∀ y ∉ K, ψ y = 0 := by
    intro y hy
    refine ψ.zero_of_le_dist ?_
    rw [hK, mem_closedBall, not_le] at hy
    exact hy.le
  have ψd : ∀ y ∉ K, ∀ v, fderiv ℝ (ψ : PlaneCoord → ℝ) y v = 0 := by
    intro y hy v
    have h1 : (ψ : PlaneCoord → ℝ) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hKc.isOpen_compl.mem_nhds hy] with z hz
      exact ψ0 z hz
    rw [h1.fderiv_eq, fderiv_const_apply]
    rfl
  have ψ1 : ∀ y ∈ closedBall x (r / 2), ψ y = 1 := fun y hy => ψ.one_of_mem_closedBall hy
  set v : ℕ → PlaneCoord → ι → ℝ := fun n y => ψ y • u n y with hv
  set R : ℕ → PlaneCoord → ι → ℝ := fun n y =>
    ∑ d : Fin 2, fderiv ℝ (ψ : PlaneCoord → ℝ) y (planeDir d) • (P.A y d *ᵥ u n y) with hR
  set G : ℕ → ι → ℕ × ℕ → PlaneCoord → ℝ := fun n i ab =>
    K.indicator (evalTerms (termsXY (ψ : PlaneCoord → ℝ) ab.2 ab.1) (H n i)) with hG
  have hvj : ∀ n i, IsWordJet V k (fun y => v n y i)
      (fun ab => evalTerms (termsXY (ψ : PlaneCoord → ℝ) ab.2 ab.1) (H n i)) := fun n i =>
    (hHj n i).mul hVo (ψm V)
  have hev0 : ∀ n i, ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ k → ∀ y ∉ K,
      evalTerms (termsXY (ψ : PlaneCoord → ℝ) ab.2 ab.1) (H n i) y = 0 := by
    intro n i ab hab y hy
    have ho : IsOpen (Kᶜ : Set PlaneCoord) := hKc.isOpen_compl
    have h1 := terms_bound ho (ψm _) hab hy le_rfl (fun m _ => by
      have e : EqOn (ψ : PlaneCoord → ℝ) (fun _ => 0) Kᶜ := fun z hz => ψ0 z hz
      have h2 := iteratedFDerivWithin_congr (𝕜 := ℝ) e hy m
      rw [iteratedFDerivWithin_of_isOpen m ho hy, iteratedFDerivWithin_of_isOpen m ho hy] at h2
      rw [h2, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]) (H n i)
    rw [mul_zero, zero_mul] at h1
    exact abs_nonpos_iff.1 h1
  have hGj : ∀ n i, HasChartWeakJet univ k 2 (fun y => v n y i) (G n i) := by
    intro n i
    have hψb : ∃ Kψ : ℝ, 0 ≤ Kψ ∧ ∀ m ≤ k, ∀ y,
        ‖iteratedFDeriv ℝ m (ψ : PlaneCoord → ℝ) y‖ ≤ Kψ :=
      derBound_test (fun m => contDiff_infty.1 ψs m) ψ.hasCompactSupport k
    obtain ⟨Kψ, Kψ0, hKψ⟩ := hψb
    have hmem : HasChartWeakJet V k 2 (fun y => v n y i)
        (fun ab => evalTerms (termsXY (ψ : PlaneCoord → ℝ) ab.2 ab.1) (H n i)) := by
      intro ab hab
      have habk : ab.1 + ab.2 ≤ k := extMem_idx.mp hab
      refine ⟨hvj n i ab hab, ?_⟩
      have h1 := lp_le_sum (chartMultiIndices k) (H n i) (volume.restrict V)
        (fun cd hcd => (hH n i cd hcd).2) (K := 2 ^ k * Kψ)
        (mul_nonneg (pow_nonneg zero_le_two _) Kψ0)
        (E := evalTerms (termsXY (ψ : PlaneCoord → ℝ) ab.2 ab.1) (H n i))
        (jet_meas hVo (by omega) (hvj n i) ab habk)
        ((ae_restrict_mem hVo.measurableSet).mono fun y hy =>
          terms_bound hVo (ψm V) habk hy Kψ0 (fun m hm => hKψ m hm y) (H n i))
      exact h1.1
    exact jet_univ hVo hKc hKV hmem fun y hy => by
      show ψ y * u n y i = 0
      rw [ψ0 y hy, zero_mul]
  -- the equation
  have hPu : ∀ n, ∀ᵐ y ∂volume.restrict V,
      f n y = P.onJet y (u n y) (fun d i => H n i (if d = 0 then (1, 0) else (0, 1)) y) := by
    intro n
    set du : Fin 2 → PlaneCoord → ι → ℝ := fun d y i =>
      H n i (if d = 0 then (1, 0) else (0, 1)) y with hdu
    have hduw : ∀ d i, chartWeakDeriv V (planeDir d) (fun y => u n y i) (fun y => du d y i) := by
      intro d i
      have h1 := jet_first hVo (hHj n i) (by omega)
      fin_cases d
      · exact h1.1
      · exact h1.2
    have h2 := weakEquation_of_weakDeriv P hVo (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.smoothElliptic_mono hP hVU) (u n) du
      (fun y => P.onJet y (u n y) (fun d => du d y)) hduw (Eventually.of_forall fun _ => rfl)
    exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_unique P hVo
      (weakEquation_mono P hBo (hVW.trans hWB) (hueq n)) h2
  have hid : ∀ n, ∀ᵐ y : PlaneCoord, P.onJet y (v n y)
      (fun d i => G n i (if d = 0 then (1, 0) else (0, 1)) y) = f n y + R n y := by
    intro n
    have h1 := (ae_restrict_iff' hVo.measurableSet).1 (hPu n)
    have h2 : ∀ᵐ y : PlaneCoord, y ∈ V → ∀ i, u n y i = H n i (0, 0) y := by
      refine (ae_restrict_iff' hVo.measurableSet).1 (ae_all_iff.2 fun i => ?_)
      exact (hHj n i).ae_zero
    filter_upwards [h1, h2] with y e1 e2
    by_cases hy : y ∈ K
    · have hyV : y ∈ V := hKV hy
      have hG1 : ∀ d : Fin 2, (fun i => G n i (if d = 0 then (1, 0) else (0, 1)) y) =
          ψ y • (fun i => H n i (if d = 0 then (1, 0) else (0, 1)) y) +
            fderiv ℝ (ψ : PlaneCoord → ℝ) y (planeDir d) • u n y := by
        intro d
        funext i
        have h3 := evalTerms_zero_one (ψ : PlaneCoord → ℝ) (H n i) y
        show G n i _ y = ψ y * H n i _ y + fderiv ℝ (ψ : PlaneCoord → ℝ) y (planeDir d) * u n y i
        rw [e2 hyV i]
        fin_cases d
        · show K.indicator (evalTerms (termsXY (ψ : PlaneCoord → ℝ) 0 1) (H n i)) y = _
          rw [indicator_of_mem hy, h3.2.1]
          rfl
        · show K.indicator (evalTerms (termsXY (ψ : PlaneCoord → ℝ) 1 0) (H n i)) y = _
          rw [indicator_of_mem hy, h3.2.2]
          rfl
      have hψf : ψ y • f n y = f n y := by
        by_cases h : y ∈ closedBall x (r / 2)
        · rw [ψ1 y h, one_smul]
        · rw [hf0 n y h, smul_zero]
      have e3 : f n y = (∑ d : Fin 2, P.A y d *ᵥ
          (fun i => H n i (if d = 0 then (1, 0) else (0, 1)) y)) + P.B y *ᵥ u n y := e1 hyV
      rw [← hψf, e3]
      unfold ChartFirstOrder.onJet
      simp only [hG1, hv, hR, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add,
        Finset.sum_add_distrib, Finset.smul_sum]
      abel
    · have z1 : v n y = 0 := by
        show ψ y • u n y = 0
        rw [ψ0 y hy, zero_smul]
      have z2 : ∀ d : Fin 2, (fun i => G n i (if d = 0 then (1, 0) else (0, 1)) y) = 0 := by
        intro d
        funext i
        exact indicator_of_not_mem hy _
      have z3 : f n y = 0 := hf0 n y fun h =>
        hy (closedBall_subset_closedBall (by linarith) h)
      have z4 : R n y = 0 := Finset.sum_eq_zero fun d _ => by rw [ψd y hy, zero_smul]
      rw [z3, z4, add_zero, z1]
      unfold ChartFirstOrder.onJet
      simp only [z2, Matrix.mulVec_zero, Finset.sum_const_zero, add_zero]
  -- the error
  set c : ι → ι → PlaneCoord → ℝ := fun i j y =>
    ∑ d : Fin 2, fderiv ℝ (ψ : PlaneCoord → ℝ) y (planeDir d) * P.A y d i j with hc
  have cz : ∀ i j, ∀ y ∉ K, c i j y = 0 := fun i j y hy =>
    Finset.sum_eq_zero fun d _ => by rw [ψd y hy, zero_mul]
  have ct : ∀ i j, IsChartTestFunction V (c i j) := by
    intro i j
    refine ⟨fun m => ?_, ?_, ?_⟩
    · refine contDiff_iff_contDiffAt.2 fun z => ?_
      by_cases hz : z ∈ U
      · refine ContDiffAt.sum fun d _ => ContDiffAt.mul ?_
          ((hP.1 d i j m).contDiffAt (hU.mem_nhds hz))
        exact (contDiff_infty.1 ((ψs.fderiv_right (m := ∞) (by simp)).clm_apply
          contDiff_const) m).contDiffAt
      · have hz' : z ∈ (Kᶜ : Set PlaneCoord) := fun h => hz (hVU (hKV h))
        have h1 : c i j =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hKc.isOpen_compl.mem_nhds hz'] with w hw
          exact cz i j w hw
        exact contDiffAt_const.congr_of_eventuallyEq h1
    · exact HasCompactSupport.intro (isCompact_closedBall x (3 * r / 4)) (cz i j)
    · refine (closure_minimal (fun y hy => ?_) hKc).trans hKV
      by_contra h
      exact hy (cz i j y h)
  have hRc : ∀ n i, (fun y => R n y i) = fun y => ∑ j, c i j y * u n y j := by
    intro n i
    funext y
    show (∑ d : Fin 2, fderiv ℝ (ψ : PlaneCoord → ℝ) y (planeDir d) • (P.A y d *ᵥ u n y)) i = _
    rw [Finset.sum_apply]
    simp only [hc, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => by ring
  have Rz : ∀ n, ∀ y ∉ K, R n y = 0 := fun n y hy =>
    Finset.sum_eq_zero fun d _ => by rw [ψd y hy, zero_smul]
  have cu : ∀ n i j, IsChartSobolev V (k - 1) 2 (fun y => c i j y * u n y j) := by
    intro n i j
    have cs : SmoothOnAll V (c i j) := fun m => ((ct i j).1 m).contDiffOn
    obtain ⟨Kc, Kc0, hKc'⟩ := derBound_test (ct i j).1 (ct i j).2.1 (k - 1)
    have hj : IsWordJet V (k - 1) (fun y => u n y j) (H n j) := (hHj n j).mono (by omega)
    have hm := hj.mul hVo cs
    refine ⟨_, fun ab hab => ⟨hm ab hab, ?_⟩⟩
    have habk : ab.1 + ab.2 ≤ k - 1 := extMem_idx.mp hab
    exact (lp_le_sum (chartMultiIndices (k - 1)) (H n j) (volume.restrict V)
      (fun cd hcd => (hH n j cd (extMem_idx.mpr ((extMem_idx.mp hcd).trans (by omega)))).2)
      (K := 2 ^ (k - 1) * Kc) (mul_nonneg (pow_nonneg zero_le_two _) Kc0)
      (E := evalTerms (termsXY (c i j) ab.2 ab.1) (H n j))
      (jet_meas hVo (by omega) hm ab habk)
      ((ae_restrict_mem hVo.measurableSet).mono fun y hy =>
        terms_bound hVo cs habk hy Kc0 (fun m hm => hKc' m hm y) (H n j))).1
  have hRs : ∀ n, IsChartSobolevVec univ (k - 1) 2 (R n) := by
    intro n
    have h1 : IsChartSobolevVec V (k - 1) 2 (R n) := fun i => by
      rw [hRc]
      exact (chart_sum hVo Finset.univ (fun j y => c i j y * u n y j) fun j _ => cu n i j).1
    exact (vec_univ hVo hKc hKV h1 (Rz n)).1
  refine ⟨v, R, G, fun n y hy => ?_, Rz, fun n i ab y hy => indicator_of_not_mem hy _, hGj, hid,
    hRs, fun ns hns => ?_⟩
  · show ψ y • u n y = 0
    rw [ψ0 y hy, zero_smul]
  obtain ⟨ms, hms, hP'⟩ :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.exists_common_subseq (J := ι × ι)
      (fun q ms => ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b →
        IsChartSobolev V (k - 1) 2
            (fun y => c q.1 q.2 y * (u (ns (ms a)) y q.2 - u (ns (ms b)) y q.2)) ∧
          chartSobolevNorm V (k - 1) 2
            (fun y => c q.1 q.2 y * (u (ns (ms a)) y q.2 - u (ns (ms b)) y q.2)) < ε)
      (fun q ms _ => by
        obtain ⟨φ, hφ, h⟩ := rellich hVo (m := k) (by omega) (ct q.1 q.2)
          (fun n y => u (ns (ms n)) y q.2) (fun n => H (ns (ms n)) q.2)
          (fun n => hHj (ns (ms n)) q.2) (fun n ab hab => (hH (ns (ms n)) q.2 ab hab).2) cV
          (fun n ab hab => hHM (ns (ms n)) q.2 ab hab)
        exact ⟨φ, hφ, h⟩)
      (fun q ms ms' hms' h ε hε => by
        obtain ⟨N, hN⟩ := h ε hε
        exact ⟨N, fun a b ha hb => hN (ms' a) (ms' b) (ha.trans (hms'.id_le a))
          (hb.trans (hms'.id_le b))⟩)
  refine ⟨ms, hms, fun ε hε => ?_⟩
  set I : ℝ := ((chartMultiIndices (k - 1)).card : ℝ) with hI
  have I0 : 0 ≤ I := Nat.cast_nonneg _
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set C5 : ℝ := I * (n * (I * n)) with hC5
  have C50 : 0 ≤ C5 := mul_nonneg I0 (mul_nonneg n0 (mul_nonneg I0 n0))
  set ε1 : ℝ := ε / (C5 + 1) with hε1
  have ε10 : 0 < ε1 := div_pos hε (add_pos_of_nonneg_of_pos C50 one_pos)
  have hN : ∀ q : ι × ι, ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b →
      IsChartSobolev V (k - 1) 2
          (fun y => c q.1 q.2 y * (u (ns (ms a)) y q.2 - u (ns (ms b)) y q.2)) ∧
        chartSobolevNorm V (k - 1) 2
          (fun y => c q.1 q.2 y * (u (ns (ms a)) y q.2 - u (ns (ms b)) y q.2)) < ε1 :=
    fun q => hP' q ε1 ε10
  choose N hN using hN
  refine ⟨∑ q, N q, fun a b ha hb => ?_⟩
  have hNq : ∀ q, N q ≤ ∑ q, N q := fun q =>
    Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  set d : PlaneCoord → ι → ℝ := R (ns (ms a)) - R (ns (ms b)) with hd
  have hdi : ∀ i, (fun y => d y i) =
      fun y => ∑ j, c i j y * (u (ns (ms a)) y j - u (ns (ms b)) y j) := by
    intro i
    funext y
    show R (ns (ms a)) y i - R (ns (ms b)) y i = _
    rw [congrFun (hRc (ns (ms a)) i) y, congrFun (hRc (ns (ms b)) i) y,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hdV : ∀ i, IsChartSobolev V (k - 1) 2 (fun y => d y i) ∧
      chartSobolevNorm V (k - 1) 2 (fun y => d y i) ≤ I * (n * ε1) := by
    intro i
    rw [hdi]
    have h1 := chart_sum hVo (m := k - 1) Finset.univ
      (fun j y => c i j y * (u (ns (ms a)) y j - u (ns (ms b)) y j))
      (fun j _ => (hN (i, j) a b ((hNq _).trans ha) ((hNq _).trans hb)).1)
    refine ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left ?_ I0)⟩
    refine (Finset.sum_le_sum fun j _ =>
      (hN (i, j) a b ((hNq _).trans ha) ((hNq _).trans hb)).2.le).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hdn : chartSobolevNormVec V (k - 1) 2 d ≤ n * (I * (n * ε1)) := by
    refine (Finset.sum_le_sum fun i _ => (hdV i).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have dz : ∀ y ∉ K, d y = 0 := fun y hy => by
    show R (ns (ms a)) y - R (ns (ms b)) y = 0
    rw [Rz _ y hy, Rz _ y hy, sub_zero]
  have h1 := vec_univ hVo hKc hKV (fun i => (hdV i).1) dz
  have h2 : chartSobolevNormVec univ (k - 1) 2 d ≤ C5 * ε1 := by
    refine h1.2.trans ((mul_le_mul_of_nonneg_left hdn I0).trans (le_of_eq ?_))
    rw [hC5]
    ring
  refine h2.trans_lt ?_
  rw [hε1, mul_div_assoc', div_lt_iff₀ (add_pos_of_nonneg_of_pos C50 one_pos)]
  nlinarith

/-! ### The image of a source supported in one chart -/

theorem identify (hD : D.Admissible k δb δm) (a : D.A) {K : Set PlaneCoord} (hK : IsCompact K)
    (hKa : K ⊆ (D.S.chart a).target) {v h : PlaneCoord → ι → ℝ}
    (v0 : ∀ y ∉ K, v y = 0) (h0 : ∀ y ∉ K, h y = 0) {s : SrcTuple D}
    (hs : s.1 = chartSection D a D.src v) {θ : TgtTuple D} (hθm : θ ∈ tgtSections D k δb δm)
    (hθ : IsWeakImage D δb δm s θ) (ha : θ.1 a =ᵐ[volume.restrict (D.puncturedTarget a)] h)
    (b : D.A) : θ.1 b =ᵐ[volume.restrict (D.puncturedTarget b)] chartSection D a D.tgt h b := by
  set O1 : Set PlaneCoord := D.puncturedOverlap b a with hO1
  set O2 : Set PlaneCoord := D.puncturedTarget b ∩
    ((D.S.chart b).target ∩ (D.S.chart b).symm ⁻¹' ((D.S.chart a).symm '' K)ᶜ) with hO2
  have o1 : IsOpen O1 := isOpen_puncturedOverlap hD b a
  have o2 : IsOpen O2 := (isOpen_punctured hD b).inter (open_away hD a b hK hKa)
  have hcover : D.puncturedTarget b ⊆ O1 ∪ O2 := by
    intro z hz
    by_cases hza : (D.S.chart b).symm z ∈ (D.S.chart a).source
    · refine Or.inl ⟨mem_overlap.2 ⟨hz.1, hza⟩, hz.2⟩
    · refine Or.inr ⟨hz, hz.1, fun h => hza ?_⟩
      obtain ⟨w, hw, e⟩ := h
      rw [← e]
      exact (D.S.chart a).map_target (hKa hw)
  have e1 : θ.1 b =ᵐ[volume.restrict O1] chartSection D a D.tgt h b := by
    have h1 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.ae_pullback_change hD b a ha
    have h2 := hθm.1.1 b a
    filter_upwards [h1, h2, ae_restrict_mem o1.measurableSet] with z k1 k2 hz
    have hzo := overlap_target hz.1
    set p := (D.S.chart b).symm z with hp
    have hpb : p ∈ (D.S.chart b).source := (D.S.chart b).map_target hzo.1
    have hpa : p ∈ (D.S.chart a).source := hzo.2
    have hch : D.S.change b a z = D.S.chart a p := rfl
    rw [hch] at k1
    have k3 : D.tgt.trans a b p * D.tgt.trans b a p = 1 := by
      rw [D.tgt.trans_comp b a b p hpb hpa hpb, D.tgt.trans_self b p hpb]
    unfold chartSection
    rw [if_pos hpa, ← k1, k2, Matrix.mulVec_mulVec, k3, Matrix.one_mulVec]
  have e2 : θ.1 b =ᵐ[volume.restrict O2] chartSection D a D.tgt h b := by
    have hz : ∀ z ∈ O2, s.1 b z = 0 := by
      intro z hz
      rw [hs]
      exact section_zero a b D.src v0 hz.2.2
    have h1 := weakEquation_mono (D.op b) (isOpen_punctured hD b)
      (W := O2) (fun z hz => hz.1) (hθ.1 b)
    have h2 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_congr
      (D.op b) o2 h1 (u' := 0) (η' := θ.1 b)
      ((ae_restrict_mem o2.measurableSet).mono fun z hz' => hz z hz') EventuallyEq.rfl
    have h3 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_smul
      (D.op b) 0 h2
    rw [zero_smul, zero_smul] at h3
    have h4 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_unique
      (D.op b) o2 h2 h3
    filter_upwards [h4, ae_restrict_mem o2.measurableSet] with z k1 hz'
    rw [k1]
    exact (section_zero a b D.tgt h0 hz'.2.2).symm
  have h3 := (ae_restrict_union_iff O1 O2 (fun z => θ.1 b z = chartSection D a D.tgt h b z)).2
    ⟨e1, e2⟩
  exact ae_restrict_of_ae_restrict_of_subset hcover h3

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
end
