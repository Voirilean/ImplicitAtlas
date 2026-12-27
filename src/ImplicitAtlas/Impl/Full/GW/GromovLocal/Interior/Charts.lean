import ImplicitAtlas.Specs.Full.GW.GromovLocalFacts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalCoordinates

/-!
# Finitely many `J`-holomorphic charts

A finite cover of the closed target by charts defined on the ball of radius two of
`ℝ^{2n}`, with uniformly bounded almost complex structures, a metric `g_J`
comparable with the euclidean one, and a smooth embedding of the target into a
euclidean space with bounded derivative in these charts.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Filter Metric Set

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.EL (BallModel)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
  (chartD jAt exists_coordJ)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
  (mdifferentiableAt_chart contMDiffAt_chart_symm)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X}

/-- The quadratic form `g_J` read through a parametrization `ψ`. -/
def chartForm (J : TameJ M) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ψ : V → X) (y a : V) : ℝ :=
  M.symp.omega (ψ y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y a)
    (J.ac.endo (ψ y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y a))

theorem chartForm_smul (J : TameJ M) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ψ : V → X) (y a : V) (t : ℝ) : chartForm J ψ y (t • a) = t ^ 2 * chartForm J ψ y a := by
  unfold chartForm
  have h : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y) (t • a) =
      t • (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y) a :=
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ψ y).map_smul t a
  rw [h, map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- A `J`-chart: a parametrization of an open set of the target by the ball of
radius two, in which the almost complex structure is the matrix `j`. -/
structure Chart (J : TameJ M) (n : ℕ) where
  j : BallModel n → BallModel n →L[ℝ] BallModel n
  ψ : BallModel n → X
  χ : X → BallModel n
  W : Set X
  W_open : IsOpen W
  χ_mem : ∀ x ∈ W, χ x ∈ ball (0 : BallModel n) 2
  ψ_mem : ∀ y ∈ ball (0 : BallModel n) 2, ψ y ∈ W
  χψ : ∀ y ∈ ball (0 : BallModel n) 2, χ (ψ y) = y
  ψχ : ∀ x ∈ W, ψ (χ x) = x
  χ_smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) ∞ χ W
  ψ_smooth : ContMDiffOn 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ∞ ψ (ball 0 2)
  j_smooth : ContDiffOn ℝ ∞ j (ball 0 2)
  j_sq : ∀ y ∈ ball (0 : BallModel n) 2, ∀ a, j y (j y a) = -a
  j_χ : ∀ x ∈ W, ∀ b : E,
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ x (J.ac.endo x b) : BallModel n) =
      j (χ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ x b)
  j_ψ : ∀ y ∈ ball (0 : BallModel n) 2, ∀ a : BallModel n,
    (mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ y (j y a) : E) =
      J.ac.endo (ψ y) (mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ y a)
  form_cont : ContinuousOn (fun q : BallModel n × BallModel n => chartForm J ψ q.1 q.2)
    (ball 0 2 ×ˢ univ)
  form_pos : ∀ y ∈ ball (0 : BallModel n) 2, ∀ a, a ≠ 0 → 0 < chartForm J ψ y a

theorem exists_chart (J : TameJ M) (n : ℕ) (hn : Module.finrank ℝ E = 2 * n) (p : X) :
    ∃ c : Chart J n, p ∈ c.W ∧ c.χ p = 0 := by
  haveI := J.ac.manifold
  haveI := J.ac.finite
  haveI := M.hausdorff
  obtain ⟨O, Jh, hO, hpO, hJh, hJ⟩ := exists_coordJ J.ac p
  set φ := extChartAt 𝓘(ℝ, E) p with hφ
  set y0 : E := φ p with hy0
  have hopen : IsOpen (O ∩ φ.target) := hO.inter (isOpen_extChartAt_target p)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen y0
    ⟨hpO, φ.map_source (mem_extChartAt_source p)⟩
  have hfin : Module.finrank ℝ (BallModel n) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hn]
  set L : BallModel n ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hfin with hL
  set ℓ : ℝ := ‖(L : BallModel n →L[ℝ] E)‖ with hℓ
  have hℓ0 : 0 ≤ ℓ := norm_nonneg _
  set ρ : ℝ := δ / (3 * (ℓ + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  set A : BallModel n → E := fun y => y0 + ρ • L y with hA
  have hAmem : ∀ y ∈ ball (0 : BallModel n) 3, A y ∈ O ∩ φ.target := by
    intro y hy
    apply hsub
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball, dist_eq_norm]
    show ‖y0 + ρ • L y - y0‖ < δ
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le]
    have h1 : ‖L y‖ ≤ ℓ * ‖y‖ := (L : BallModel n →L[ℝ] E).le_opNorm y
    have h2 : ‖L y‖ < (ℓ + 1) * 3 := by
      have h3 : ℓ * ‖y‖ ≤ ℓ * 3 := mul_le_mul_of_nonneg_left hy.le hℓ0
      linarith
    calc ρ * ‖L y‖ < ρ * ((ℓ + 1) * 3) := mul_lt_mul_of_pos_left h2 hρ0
      _ = δ := by
        have : ℓ + 1 ≠ 0 := by positivity
        rw [hρ, div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
  have h23 : ball (0 : BallModel n) 2 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  set χ : X → BallModel n := fun x => ρ⁻¹ • L.symm (φ x - y0) with hχ
  set ψ : BallModel n → X := fun y => φ.symm (A y) with hψ
  set W : Set X := φ.source ∩ χ ⁻¹' ball 0 2 with hW
  have hsrc : φ.source = (chartAt E p).source := extChartAt_source 𝓘(ℝ, E) p
  have hAff : ContDiff ℝ ∞ (fun e : E => ρ⁻¹ • L.symm (e - y0)) :=
    (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul ρ⁻¹
  have hAs : ContDiff ℝ ∞ A := contDiff_const.add (L.contDiff.const_smul ρ)
  have hχc : ContinuousOn χ φ.source :=
    hAff.continuous.comp_continuousOn (continuousOn_extChartAt p)
  have hWo : IsOpen W :=
    hχc.isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  have hψmem : ∀ y ∈ ball (0 : BallModel n) 2, ψ y ∈ W ∧ χ (ψ y) = y := by
    intro y hy
    have ht : A y ∈ φ.target := (hAmem y (h23 hy)).2
    have h1 : χ (ψ y) = y := by
      show ρ⁻¹ • L.symm (φ (φ.symm (A y)) - y0) = y
      rw [φ.right_inv ht]
      show ρ⁻¹ • L.symm (y0 + ρ • L y - y0) = y
      rw [add_sub_cancel_left, map_smul, L.symm_apply_apply, smul_smul,
        inv_mul_cancel₀ hρ0.ne', one_smul]
    refine ⟨⟨φ.map_target ht, ?_⟩, h1⟩
    show χ (ψ y) ∈ ball 0 2
    rw [h1]; exact hy
  have hAχ : ∀ x, A (χ x) = φ x := by
    intro x
    show y0 + ρ • L (ρ⁻¹ • L.symm (φ x - y0)) = φ x
    rw [map_smul, L.apply_symm_apply, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul,
      add_sub_cancel]
  have hψχ : ∀ x ∈ W, ψ (χ x) = x := by
    intro x hx
    show φ.symm (A (χ x)) = x
    rw [hAχ x]
    exact φ.left_inv hx.1
  have hχs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) ∞ χ W := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ W :=
      (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := p)).mono
        (fun x hx => by rw [← hsrc]; exact hx.1)
    exact hAff.contMDiff.comp_contMDiffOn h1
  have hψs : ContMDiffOn 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ∞ ψ (ball 0 2) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).comp
      hAs.contMDiff.contMDiffOn (fun y hy => (hAmem y (h23 hy)).2)
  set j : BallModel n → BallModel n →L[ℝ] BallModel n := fun y =>
    (L.symm : E →L[ℝ] BallModel n).comp ((Jh (A y)).comp (L : BallModel n →L[ℝ] E)) with hj
  have hjs : ContDiffOn ℝ ∞ j (ball 0 2) := by
    have h1 : ContDiffOn ℝ ∞ (fun y => Jh (A y)) (ball 0 2) :=
      hJh.comp hAs.contDiffOn (fun y hy => (hAmem y (h23 hy)).1)
    exact contDiffOn_const.clm_comp (h1.clm_comp contDiffOn_const)
  have hdχ : ∀ x ∈ W, ∀ b : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ x b : BallModel n) =
      ρ⁻¹ • L.symm (chartD 𝓘(ℝ, E) p x b) := by
    intro x hx b
    have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := mdifferentiableAt_chart p hx.1
    have h2 := ((L.symm : E →L[ℝ] BallModel n).hasFDerivAt.comp (φ x)
      ((hasFDerivAt_id (φ x)).sub_const y0)).const_smul ρ⁻¹
    have h3 := h2.hasMFDerivAt.comp x h1.hasMFDerivAt
    have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ x = _ := h3.mfderiv
    rw [h4]
    rfl
  have hjχ : ∀ x ∈ W, ∀ b : E,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ x (J.ac.endo x b) : BallModel n) =
        j (χ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ x b) := by
    intro x hx b
    have hxO : φ x ∈ O := by
      rw [← hAχ x]; exact (hAmem _ (h23 hx.2)).1
    rw [hdχ x hx, hdχ x hx]
    show _ = L.symm (Jh (A (χ x)) (L (ρ⁻¹ • L.symm (chartD 𝓘(ℝ, E) p x b))))
    rw [hAχ]
    simp only [map_smul, L.apply_symm_apply]
    rw [hJ x hx.1 hxO b]
    rfl
  have hψd : ∀ y ∈ ball (0 : BallModel n) 2,
      MDifferentiableAt 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ y := fun y hy =>
    (hψs.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by norm_num)
  have hχd : ∀ x ∈ W, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ x := fun x hx =>
    (hχs.contMDiffAt (hWo.mem_nhds hx)).mdifferentiableAt (by norm_num)
  have hid1 : ∀ y ∈ ball (0 : BallModel n) 2, ∀ a : BallModel n,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ (ψ y)
        (mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ y a) : BallModel n) = a := by
    intro y hy a
    have h := mfderiv_comp y (hχd _ (hψmem y hy).1) (hψd y hy)
    have he : χ ∘ ψ =ᶠ[𝓝 y] id := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using (hψmem z hz).2
    rw [he.mfderiv_eq, mfderiv_id] at h
    exact (DFunLike.congr_fun h a).symm
  have hid2 : ∀ x ∈ W, ∀ b : E, (mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ (χ x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ x b) : E) = b := by
    intro x hx b
    have h := mfderiv_comp x (hψd _ hx.2) (hχd x hx)
    have he : ψ ∘ χ =ᶠ[𝓝 x] id := by
      filter_upwards [hWo.mem_nhds hx] with z hz using hψχ z hz
    rw [he.mfderiv_eq, mfderiv_id] at h
    exact (DFunLike.congr_fun h b).symm
  have hjχ' : ∀ y ∈ ball (0 : BallModel n) 2, ∀ b : E,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ (ψ y) (J.ac.endo (ψ y) b) : BallModel n) =
        j y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ (ψ y) b) := by
    intro y hy b
    have h := hjχ _ (hψmem y hy).1 b
    have h2 : j (χ (ψ y)) = j y := by rw [(hψmem y hy).2]
    rw [h]
    exact DFunLike.congr_fun h2 _
  have hj2 : ∀ y ∈ ball (0 : BallModel n) 2, ∀ a, j y (j y a) = -a := by
    intro y hy a
    set b : E := mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ y a with hb
    have h1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ (ψ y) b : BallModel n) = a := hid1 y hy a
    have h2 := hjχ' y hy b
    have h3 := hjχ' y hy (J.ac.endo (ψ y) b)
    rw [h1] at h2
    rw [h2] at h3
    rw [← h3]
    have h4 : J.ac.endo (ψ y) (J.ac.endo (ψ y) b) = -b := J.ac.sq (ψ y) b
    rw [h4]
    exact (map_neg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ (ψ y)) b).trans (congrArg _ h1)
  have hjψ : ∀ y ∈ ball (0 : BallModel n) 2, ∀ a : BallModel n,
      (mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ y (j y a) : E) =
        J.ac.endo (ψ y) (mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ y a) := by
    intro y hy a
    set b : E := mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ y a with hb
    have h1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ (ψ y) b : BallModel n) = a := hid1 y hy a
    have h2 := hjχ' y hy b
    rw [h1] at h2
    rw [← h2]
    have h4 := hid2 _ (hψmem y hy).1 (J.ac.endo (ψ y) b)
    have h5 : mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ (χ (ψ y)) =
        mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ y := by rw [(hψmem y hy).2]
    exact (DFunLike.congr_fun h5 _).symm.trans h4
  have hdψ : ∀ y ∈ ball (0 : BallModel n) 2, ∀ a : BallModel n,
      (mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ y a : E) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (A y) (ρ • L a) := by
    intro y hy a
    have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (A y) :=
      (contMDiffAt_chart_symm (I := 𝓘(ℝ, E)) p (hAmem y (h23 hy)).2).mdifferentiableAt
        (by norm_num)
    have h2 : HasFDerivAt A (ρ • (L : BallModel n →L[ℝ] E)) y :=
      ((L : BallModel n →L[ℝ] E).hasFDerivAt.const_smul ρ).const_add y0
    have h3 := h1.hasMFDerivAt.comp y h2.hasMFDerivAt
    have h4 : mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) ψ y = _ := h3.mfderiv
    rw [h4]
    rfl
  have hform : ∀ y ∈ ball (0 : BallModel n) 2, ∀ a, chartForm J ψ y a =
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p (A y) (ρ • L a) (ρ • L (j y a)) := by
    intro y hy a
    have ht : A y ∈ φ.target := (hAmem y (h23 hy)).2
    have hmw : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target (A y) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (A y) :=
      mfderivWithin_of_isOpen (isOpen_extChartAt_target p) ht
    unfold chartForm
    rw [← hjψ y hy a, hdψ y hy a, hdψ y hy (j y a)]
    show _ = M.symp.omega (φ.symm (A y))
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target (A y) (ρ • L a))
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target (A y) (ρ • L (j y a)))
    rw [hmw]
  have htwo : ContinuousOn (fun q : E × E × E =>
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p q.1 q.2.1 q.2.2) (φ.target ×ˢ univ) := by
    let D : E → E →L[ℝ] E := fun y => mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target y
    let β : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ := fun y =>
      (M.symp.omega (φ.symm y) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ).compl₁₂ (D y).toLinearMap (D y).toLinearMap
    let B : E → E →L[ℝ] E →L[ℝ] ℝ := fun y => LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ β y)
    have hB : ContinuousOn B φ.target := by
      rw [continuousOn_clm_apply]
      intro v
      rw [continuousOn_clm_apply]
      intro w
      exact (M.symp.smooth p v w).continuousOn
    exact ((hB.comp continuousOn_fst fun q hq => hq.1).clm_apply
      continuousOn_snd.fst).clm_apply continuousOn_snd.snd
  have hcont : ContinuousOn (fun q : BallModel n × BallModel n => chartForm J ψ q.1 q.2)
      (ball 0 2 ×ˢ univ) := by
    have hg : ContinuousOn (fun q : BallModel n × BallModel n =>
        (A q.1, ρ • L q.2, ρ • L (j q.1 q.2))) (ball 0 2 ×ˢ univ) := by
      refine ContinuousOn.prod ?_ (ContinuousOn.prod ?_ ?_)
      · exact (hAs.continuous.comp continuous_fst).continuousOn
      · exact ((L.continuous.comp continuous_snd).const_smul ρ).continuousOn
      · refine ContinuousOn.const_smul (L.continuous.comp_continuousOn ?_) ρ
        exact (hjs.continuousOn.comp continuousOn_fst fun q hq => hq.1).clm_apply
          continuousOn_snd
    refine (htwo.comp hg fun q hq => ⟨(hAmem _ (h23 hq.1)).2, mem_univ _⟩).congr
      fun q hq => ?_
    exact hform q.1 hq.1 q.2
  have hpos : ∀ y ∈ ball (0 : BallModel n) 2, ∀ a, a ≠ 0 → 0 < chartForm J ψ y a := by
    intro y hy a ha
    refine J.tame (ψ y) _ fun h0 => ha ?_
    have h1 := hid1 y hy a
    rw [h0] at h1
    rw [← h1]
    exact map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) χ (ψ y))
  refine ⟨⟨j, ψ, χ, W, hWo, fun x hx => hx.2, fun y hy => (hψmem y hy).1,
    fun y hy => (hψmem y hy).2, hψχ, hχs, hψs, hjs, hj2, hjχ, hjψ, hcont, hpos⟩, ?_, ?_⟩
  · refine ⟨mem_extChartAt_source p, ?_⟩
    show χ p ∈ ball 0 2
    have : χ p = 0 := by
      show ρ⁻¹ • L.symm (φ p - y0) = 0
      rw [← hy0, sub_self, map_zero, smul_zero]
    rw [this]; exact mem_ball_self (by norm_num)
  · show ρ⁻¹ • L.symm (φ p - y0) = 0
    rw [← hy0, sub_self, map_zero, smul_zero]

/-- A finite atlas of `J`-charts with uniform constants and an embedding. -/
structure Atlas (J : TameJ M) (n : ℕ) where
  ι : Type
  fintype : Fintype ι
  chart : ι → Chart J n
  cover : ∀ x : X, ∃ i, ∃ y : BallModel n, ‖y‖ ≤ 1 / 4 ∧ (chart i).ψ y = x
  Bj : ℕ → ℝ
  one_le_Bj : ∀ m, 1 ≤ Bj m
  j_bound : ∀ i m, ∀ y ∈ closedBall (0 : BallModel n) 1,
    ‖iteratedFDeriv ℝ m (chart i).j y‖ ≤ Bj m
  low : ℝ
  low_pos : 0 < low
  up : ℝ
  up_pos : 0 < up
  low_le : ∀ i, ∀ y ∈ closedBall (0 : BallModel n) 1, ∀ a,
    low * ‖a‖ ^ 2 ≤ chartForm J (chart i).ψ y a
  le_up : ∀ i, ∀ y ∈ closedBall (0 : BallModel n) 1, ∀ a,
    chartForm J (chart i).ψ y a ≤ up * ‖a‖ ^ 2
  N : ℕ
  e : X → EuclideanSpace ℝ (Fin N)
  e_cont : Continuous e
  e_inj : Function.Injective e
  K : ℝ
  K_nonneg : 0 ≤ K
  e_diff : ∀ i, ∀ y ∈ closedBall (0 : BallModel n) 1,
    DifferentiableAt ℝ (e ∘ (chart i).ψ) y ∧ ‖fderiv ℝ (e ∘ (chart i).ψ) y‖ ≤ K

theorem exists_atlas (J : TameJ M) (n : ℕ) (hn : Module.finrank ℝ E = 2 * n) :
    Nonempty (Atlas J n) := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI := J.ac.manifold
  haveI := J.ac.finite
  choose c hcW hc0 using exists_chart J n hn
  have hU : ∀ p, IsOpen ((c p).W ∩ (c p).χ ⁻¹' ball 0 (1 / 4)) := fun p =>
    (c p).χ_smooth.continuousOn.isOpen_inter_preimage (c p).W_open isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hU
    (fun x _ => mem_iUnion.2 ⟨x, hcW x, by
      rw [mem_preimage, hc0 x]; exact mem_ball_self (by norm_num)⟩)
  have h12 : closedBall (0 : BallModel n) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  have hcb : IsCompact (closedBall (0 : BallModel n) 1) := isCompact_closedBall _ _
  -- bounds for the matrices `j`
  have hj : ∀ (i : t) (m : ℕ), ∃ B : ℝ, ∀ y ∈ closedBall (0 : BallModel n) 1,
      ‖iteratedFDeriv ℝ m (c i).j y‖ ≤ B := by
    intro i m
    refine hcb.exists_bound_of_continuousOn (ContinuousOn.mono ?_ h12)
    exact ((c i).j_smooth.continuousOn_iteratedFDerivWithin (m := m)
      (by exact_mod_cast le_top) isOpen_ball.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen m isOpen_ball).symm
  choose bj hbj using hj
  -- comparison of the metrics
  have hm : ∀ i : t, ∃ m U : ℝ, 0 < m ∧ 0 < U ∧ ∀ y ∈ closedBall (0 : BallModel n) 1,
      ∀ a, m * ‖a‖ ^ 2 ≤ chartForm J (c i).ψ y a ∧
        chartForm J (c i).ψ y a ≤ U * ‖a‖ ^ 2 := by
    intro i
    set S := closedBall (0 : BallModel n) 1 ×ˢ sphere (0 : BallModel n) 1 with hS
    have hSc : IsCompact S := hcb.prod (isCompact_sphere _ _)
    have hcont : ContinuousOn (fun q : BallModel n × BallModel n =>
        chartForm J (c i).ψ q.1 q.2) S :=
      (c i).form_cont.mono fun q hq => ⟨h12 hq.1, mem_univ _⟩
    have hunit : ∃ m U : ℝ, 0 < m ∧ 0 < U ∧ ∀ q ∈ S,
        m ≤ chartForm J (c i).ψ q.1 q.2 ∧ chartForm J (c i).ψ q.1 q.2 ≤ U := by
      rcases S.eq_empty_or_nonempty with h | h
      · exact ⟨1, 1, one_pos, one_pos, fun q hq => by rw [h] at hq; exact hq.elim⟩
      · obtain ⟨q0, hq0, hmin⟩ := hSc.exists_isMinOn h hcont
        obtain ⟨q1, hq1, hmax⟩ := hSc.exists_isMaxOn h hcont
        have hp : ∀ q ∈ S, 0 < chartForm J (c i).ψ q.1 q.2 := by
          intro q hq
          refine (c i).form_pos _ (h12 hq.1) _ fun h0 => ?_
          have h1 : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.mp hq.2
          rw [h0, norm_zero] at h1
          exact zero_ne_one h1
        exact ⟨_, _, hp q0 hq0, hp q1 hq1, fun q hq =>
          ⟨isMinOn_iff.mp hmin q hq, isMaxOn_iff.mp hmax q hq⟩⟩
    obtain ⟨m, U, hm0, hU0, hmu⟩ := hunit
    refine ⟨m, U, hm0, hU0, fun y hy a => ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · have h0 : chartForm J (c i).ψ y 0 = 0 := by
        have h := chartForm_smul J (c i).ψ y 0 0
        rw [zero_smul] at h
        rw [h]; simp
      rw [h0, norm_zero]; simp
    · have hn0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      set v : BallModel n := ‖a‖⁻¹ • a with hv
      have hvS : (y, v) ∈ S := by
        refine ⟨hy, mem_sphere_zero_iff_norm.mpr ?_⟩
        rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0]
      have hav : a = ‖a‖ • v := by rw [hv, smul_smul, mul_inv_cancel₀ hn0, one_smul]
      have hf : chartForm J (c i).ψ y a = ‖a‖ ^ 2 * chartForm J (c i).ψ y v := by
        conv_lhs => rw [hav]
        exact chartForm_smul J (c i).ψ y v ‖a‖
      obtain ⟨h1, h2⟩ := hmu (y, v) hvS
      rw [hf, mul_comm m, mul_comm U]
      exact ⟨mul_le_mul_of_nonneg_left h1 (sq_nonneg _),
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)⟩
  choose m U hm0 hU0 hmU using hm
  -- the embedding
  obtain ⟨N, e, hes, hee, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := X)
  have heψ : ∀ i : t, ContDiffOn ℝ ∞ (e ∘ (c i).ψ) (ball 0 2) := fun i =>
    (hes.comp_contMDiffOn (c i).ψ_smooth).contDiffOn
  have hed : ∀ i : t, ∃ K : ℝ, ∀ y ∈ closedBall (0 : BallModel n) 1,
      ‖fderiv ℝ (e ∘ (c i).ψ) y‖ ≤ K := fun i =>
    hcb.exists_bound_of_continuousOn
      (((heψ i).continuousOn_fderiv_of_isOpen isOpen_ball (by exact_mod_cast le_top)).mono h12)
  choose K hK using hed
  have hsum : ∀ (f : t → ℝ), (∀ i, 0 ≤ f i) → ∀ i, f i ≤ 1 + ∑ k, f k := by
    intro f hf i
    have := Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ i)
    linarith
  have hlow : ∀ i, (1 + ∑ k : t, (m k)⁻¹)⁻¹ ≤ m i := by
    intro i
    have h1 := hsum (fun k => (m k)⁻¹) (fun k => (inv_pos.mpr (hm0 k)).le) i
    have h2 := inv_anti₀ (inv_pos.mpr (hm0 i)) h1
    rwa [inv_inv] at h2
  have hlow0 : 0 < (1 + ∑ k : t, (m k)⁻¹)⁻¹ :=
    inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun k _ => (inv_pos.mpr (hm0 k)).le))
  refine ⟨{
    ι := t
    fintype := inferInstance
    chart := fun i => c i
    cover := fun x => ?_
    Bj := fun q => 1 + ∑ k : t, max (bj k q) 0
    one_le_Bj := fun q => le_add_of_nonneg_right
      (Finset.sum_nonneg fun k _ => le_max_right _ _)
    j_bound := fun i q y hy => (hbj i q y hy).trans ((le_max_left _ 0).trans
      (hsum (fun k => max (bj k q) 0) (fun k => le_max_right _ _) i))
    low := (1 + ∑ k : t, (m k)⁻¹)⁻¹
    low_pos := hlow0
    up := 1 + ∑ k, U k
    up_pos := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => (hU0 k).le)
    low_le := fun i y hy a =>
      (mul_le_mul_of_nonneg_right (hlow i) (sq_nonneg _)).trans (hmU i y hy a).1
    le_up := fun i y hy a => (hmU i y hy a).2.trans
      (mul_le_mul_of_nonneg_right (hsum U (fun k => (hU0 k).le) i) (sq_nonneg _))
    N := N
    e := e
    e_cont := hee.continuous
    e_inj := hee.injective
    K := 1 + ∑ k : t, max (K k) 0
    K_nonneg := add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => le_max_right _ _)
    e_diff := fun i y hy => ⟨((heψ i).differentiableOn (by exact_mod_cast le_top)).differentiableAt
        (isOpen_ball.mem_nhds (h12 hy)), (hK i y hy).trans ((le_max_left _ 0).trans
        (hsum (fun k => max (K k) 0) (fun k => le_max_right _ _) i))⟩ }⟩
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  refine ⟨⟨p, hp⟩, (c p).χ x, ?_, (c p).ψχ x hx.1⟩
  exact (mem_ball_zero_iff.mp hx.2).le

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior
