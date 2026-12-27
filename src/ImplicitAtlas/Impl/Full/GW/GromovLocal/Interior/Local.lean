import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Charts

/-!
# Holomorphic maps read in the charts

The equation and the energy density in a chart, the Lipschitz estimate for the
embedded map, and the fact that a point whose image in the euclidean space is
close to a point of a chart lies in that chart.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Filter Metric Set

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.EL (BallModel)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {n : ℕ}

theorem energyDensity_nonneg (J : TameJ M) (u : ℂ → X) (w : ℂ) : 0 ≤ energyDensity J u w := by
  unfold energyDensity
  set v := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)
  rcases eq_or_ne v 0 with h | h
  · rw [h]; simp
  · exact (J.tame _ _ h).le

theorem holomorphicOn_mono {u : ℂ → X} {U V : Set ℂ} (hu : HolomorphicOn J u U)
    (h : V ⊆ U) : HolomorphicOn J u V :=
  ⟨hu.1.mono h, fun w hw => hu.2 w (h hw)⟩

/-- A holomorphic map read in a chart. -/
theorem chart_map (c : Chart J n) {u : ℂ → X} {V : Set ℂ} (hV : IsOpen V)
    (hu : HolomorphicOn J u V) (hW : ∀ w ∈ V, u w ∈ c.W) :
    ContDiffOn ℝ ∞ (c.χ ∘ u) V ∧
      (∀ w ∈ V, fderiv ℝ (c.χ ∘ u) w Complex.I =
        c.j (c.χ (u w)) (fderiv ℝ (c.χ ∘ u) w 1)) ∧
      ∀ w ∈ V, energyDensity J u w =
        chartForm J c.ψ (c.χ (u w)) (fderiv ℝ (c.χ ∘ u) w 1) := by
  have hs : ContDiffOn ℝ ∞ (c.χ ∘ u) V := (c.χ_smooth.comp hu.1 hW).contDiffOn
  have hd : ∀ w ∈ V, ∀ v : ℂ, fderiv ℝ (c.χ ∘ u) w v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) c.χ (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w v) := by
    intro w hw v
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w :=
      (hu.1.contMDiffAt (hV.mem_nhds hw)).mdifferentiableAt (by norm_num)
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, BallModel n) c.χ (u w) :=
      (c.χ_smooth.contMDiffAt (c.W_open.mem_nhds (hW w hw))).mdifferentiableAt (by norm_num)
    have h := mfderiv_comp w h2 h1
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h v
  refine ⟨hs, fun w hw => ?_, fun w hw => ?_⟩
  · rw [hd w hw, hd w hw, hu.2 w hw]
    exact c.j_χ (u w) (hW w hw) _
  · have hu1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ) =
        mfderiv 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) c.ψ (c.χ (u w)) (fderiv ℝ (c.χ ∘ u) w 1) := by
      have he : c.ψ ∘ (c.χ ∘ u) =ᶠ[𝓝 w] u := by
        filter_upwards [hV.mem_nhds hw] with z hz using c.ψχ (u z) (hW z hz)
      have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, BallModel n) (c.χ ∘ u) w :=
        (hs.contDiffAt (hV.mem_nhds hw)).contMDiffAt.mdifferentiableAt (by norm_num)
      have hψ : MDifferentiableAt 𝓘(ℝ, BallModel n) 𝓘(ℝ, E) c.ψ (c.χ (u w)) :=
        (c.ψ_smooth.contMDiffAt
          (isOpen_ball.mem_nhds (c.χ_mem _ (hW w hw)))).mdifferentiableAt (by norm_num)
      have h := mfderiv_comp w hψ hf
      rw [he.mfderiv_eq, mfderiv_eq_fderiv] at h
      exact DFunLike.congr_fun h (1 : ℂ)
    have key : ∀ (p q : X) (a : E), p = q →
        M.symp.omega p a (J.ac.endo p a) = M.symp.omega q a (J.ac.endo q a) := by
      intro p q a h
      subst h
      rfl
    unfold energyDensity chartForm
    rw [hu1]
    exact key _ _ _ (c.ψχ (u w) (hW w hw)).symm

/-- A complex-linear map is controlled by its value at `1`. -/
theorem norm_le_of_equation {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : V →L[ℝ] V) (L : ℂ →L[ℝ] V) (h : L Complex.I = j (L 1)) :
    ‖L‖ ≤ (1 + ‖j‖) * ‖L 1‖ := by
  refine L.opNorm_le_bound (mul_nonneg (add_nonneg zero_le_one (norm_nonneg _))
    (norm_nonneg _)) fun z => ?_
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  have hL : L z = z.re • L 1 + z.im • j (L 1) := by
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, h]
  have hre : ‖z.re‖ ≤ ‖z‖ := by
    rw [Real.norm_eq_abs, Complex.norm_eq_abs]; exact Complex.abs_re_le_abs z
  have him : ‖z.im‖ ≤ ‖z‖ := by
    rw [Real.norm_eq_abs, Complex.norm_eq_abs]; exact Complex.abs_im_le_abs z
  rw [hL]
  calc ‖z.re • L 1 + z.im • j (L 1)‖
      ≤ ‖z.re‖ * ‖L 1‖ + ‖z.im‖ * ‖j (L 1)‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
    _ ≤ ‖z‖ * ‖L 1‖ + ‖z‖ * (‖j‖ * ‖L 1‖) :=
        add_le_add (mul_le_mul_of_nonneg_right hre (norm_nonneg _))
          (mul_le_mul him (j.le_opNorm _) (norm_nonneg _) (norm_nonneg _))
    _ = (1 + ‖j‖) * ‖L 1‖ * ‖z‖ := by ring

namespace Atlas

variable (A : Atlas J n)

theorem norm_j_le (i : A.ι) {y : BallModel n} (hy : ‖y‖ ≤ 1) : ‖(A.chart i).j y‖ ≤ A.Bj 0 := by
  have h := A.j_bound i 0 y (mem_closedBall_zero_iff.mpr hy)
  rwa [norm_iteratedFDeriv_zero] at h

/-- Near a point of its domain a holomorphic map stays in one chart. -/
theorem nbhd {u : ℂ → X} {V : Set ℂ} (hV : IsOpen V) (hu : HolomorphicOn J u V) {w : ℂ}
    (hw : w ∈ V) : ∃ i, ∃ V' : Set ℂ, IsOpen V' ∧ w ∈ V' ∧ V' ⊆ V ∧
      ∀ z ∈ V', u z ∈ (A.chart i).W ∧ ‖(A.chart i).χ (u z)‖ < 1 / 2 := by
  obtain ⟨i, y0, hy0, hψ⟩ := A.cover (u w)
  set c := A.chart i
  have hy2 : y0 ∈ ball (0 : BallModel n) 2 := by
    rw [mem_ball_zero_iff]; linarith
  have hopen : IsOpen (c.W ∩ c.χ ⁻¹' ball 0 (1 / 2)) :=
    c.χ_smooth.continuousOn.isOpen_inter_preimage c.W_open isOpen_ball
  refine ⟨i, V ∩ u ⁻¹' (c.W ∩ c.χ ⁻¹' ball 0 (1 / 2)),
    hu.1.continuousOn.isOpen_inter_preimage hV hopen, ⟨hw, ?_, ?_⟩, inter_subset_left,
    fun z hz => ⟨hz.2.1, mem_ball_zero_iff.mp hz.2.2⟩⟩
  · rw [← hψ]; exact c.ψ_mem _ hy2
  · rw [mem_preimage, ← hψ, c.χψ _ hy2, mem_ball_zero_iff]; linarith

include A in
theorem continuousOn_energy {u : ℂ → X} {V : Set ℂ} (hV : IsOpen V)
    (hu : HolomorphicOn J u V) : ContinuousOn (energyDensity J u) V := by
  intro w hw
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨i, V', hV', hwV', hsub, hch⟩ := A.nbhd hV hu hw
  set c := A.chart i
  obtain ⟨hs, -, hd⟩ := chart_map c hV' (holomorphicOn_mono hu hsub) fun z hz => (hch z hz).1
  have hfd : ContinuousOn (fun z => fderiv ℝ (c.χ ∘ u) z (1 : ℂ)) V' :=
    (hs.continuousOn_fderiv_of_isOpen hV' (by exact_mod_cast le_top)).clm_apply
      continuousOn_const
  have hpair : ContinuousOn (fun z => (c.χ (u z), fderiv ℝ (c.χ ∘ u) z (1 : ℂ))) V' :=
    hs.continuousOn.prod hfd
  have hcont : ContinuousOn
      (fun z => chartForm J c.ψ (c.χ (u z)) (fderiv ℝ (c.χ ∘ u) z (1 : ℂ))) V' := by
    refine c.form_cont.comp hpair fun z hz => ⟨?_, mem_univ _⟩
    exact c.χ_mem _ (hch z hz).1
  exact (hcont.congr hd).continuousAt (hV'.mem_nhds hwV')

/-- The Lipschitz estimate for the embedded map. -/
theorem lipschitz : ∃ L : ℝ, 0 < L ∧ ∀ (u : ℂ → X) (z : ℂ) (r B : ℝ),
    HolomorphicOn J u (ball z r) → (∀ w ∈ ball z r, energyDensity J u w ≤ B) →
    ∀ w ∈ ball z r, ‖A.e (u w) - A.e (u z)‖ ≤ L * Real.sqrt B * ‖w - z‖ := by
  set L : ℝ := A.K * (1 + A.Bj 0) / Real.sqrt A.low + 1 with hL
  have hB0 : (0 : ℝ) ≤ 1 + A.Bj 0 := by linarith [A.one_le_Bj 0]
  have hKB : 0 ≤ A.K * (1 + A.Bj 0) / Real.sqrt A.low :=
    div_nonneg (mul_nonneg A.K_nonneg hB0) (Real.sqrt_nonneg _)
  refine ⟨L, by rw [hL]; linarith, fun u z r B hu hB w hw => ?_⟩
  have key : ∀ y ∈ ball z r, DifferentiableAt ℝ (A.e ∘ u) y ∧
      ‖fderiv ℝ (A.e ∘ u) y‖ ≤ L * Real.sqrt B := by
    intro y hy
    obtain ⟨i, V', hV', hyV', hsub, hch⟩ := A.nbhd isOpen_ball hu hy
    set c := A.chart i
    obtain ⟨hs, heq, hd⟩ := chart_map c hV' (holomorphicOn_mono hu hsub)
      fun z hz => (hch z hz).1
    set f := c.χ ∘ u with hf
    have hfy : ‖f y‖ ≤ 1 := (hch y hyV').2.le.trans (by norm_num)
    have he : (A.e ∘ c.ψ) ∘ f =ᶠ[𝓝 y] A.e ∘ u := by
      filter_upwards [hV'.mem_nhds hyV'] with z hz
      show A.e (c.ψ (c.χ (u z))) = A.e (u z)
      rw [c.ψχ _ (hch z hz).1]
    have hfd : DifferentiableAt ℝ f y :=
      (hs.contDiffAt (hV'.mem_nhds hyV')).differentiableAt (by exact_mod_cast le_top)
    obtain ⟨heψ, heK⟩ := A.e_diff i (f y) (mem_closedBall_zero_iff.mpr hfy)
    have hcomp := heψ.hasFDerivAt.comp y hfd.hasFDerivAt
    have hder := hcomp.congr_of_eventuallyEq he.symm
    refine ⟨hder.differentiableAt, ?_⟩
    rw [hder.fderiv]
    have h1 : ‖fderiv ℝ f y‖ ≤ (1 + A.Bj 0) * ‖fderiv ℝ f y 1‖ :=
      (norm_le_of_equation (c.j (f y)) _ (heq y hyV')).trans
        (mul_le_mul_of_nonneg_right (add_le_add_left (A.norm_j_le i hfy) 1) (norm_nonneg _))
    have h2 : A.low * ‖fderiv ℝ f y 1‖ ^ 2 ≤ B := by
      refine (A.low_le i (f y) (mem_closedBall_zero_iff.mpr hfy) _).trans ?_
      exact (hd y hyV').symm.le.trans (hB y hy)
    have h3 : ‖fderiv ℝ f y 1‖ ≤ Real.sqrt B / Real.sqrt A.low := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr A.low_pos)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt A.low_pos.le, mul_comm]
      exact h2
    calc ‖(fderiv ℝ (A.e ∘ c.ψ) (f y)).comp (fderiv ℝ f y)‖
        ≤ ‖fderiv ℝ (A.e ∘ c.ψ) (f y)‖ * ‖fderiv ℝ f y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ A.K * ((1 + A.Bj 0) * (Real.sqrt B / Real.sqrt A.low)) :=
          mul_le_mul heK (h1.trans (mul_le_mul_of_nonneg_left h3 hB0)) (norm_nonneg _)
            A.K_nonneg
      _ = A.K * (1 + A.Bj 0) / Real.sqrt A.low * Real.sqrt B := by ring
      _ ≤ L * Real.sqrt B := by
          rw [hL]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hz : z ∈ ball z r := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hw))
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun y hy => (key y hy).1)
    (fun y hy => (key y hy).2) (convex_ball z r) hz hw

/-- A point whose image is close to a point of a chart lies in the chart. -/
theorem stable {ε : ℝ} (hε : 0 < ε) : ∃ α : ℝ, 0 < α ∧ ∀ i, ∀ y ∈
    closedBall (0 : BallModel n) (1 / 2), ∀ q : X,
    ‖A.e q - A.e ((A.chart i).ψ y)‖ < α →
      q ∈ (A.chart i).W ∧ ‖(A.chart i).χ q - y‖ < ε := by
  haveI := M.compact
  haveI := M.hausdorff
  letI := A.fintype
  have h1 : ∀ i, ∃ α : ℝ, 0 < α ∧ ∀ y ∈ closedBall (0 : BallModel n) (1 / 2), ∀ q : X,
      ‖A.e q - A.e ((A.chart i).ψ y)‖ < α →
        q ∈ (A.chart i).W ∧ ‖(A.chart i).χ q - y‖ < ε := by
    intro i
    set c := A.chart i
    set S := closedBall (0 : BallModel n) (1 / 2) ×ˢ (univ : Set X) with hS
    set B := {p : BallModel n × X | p.2 ∈ c.W ∧ ‖c.χ p.2 - p.1‖ < ε} with hB
    have hBo : IsOpen B := by
      have hc : ContinuousOn (fun p : BallModel n × X => c.χ p.2 - p.1) (univ ×ˢ c.W) :=
        (c.χ_smooth.continuousOn.comp continuousOn_snd fun p hp => hp.2).sub continuousOn_fst
      have h := hc.isOpen_inter_preimage (isOpen_univ.prod c.W_open)
        (isOpen_ball (x := (0 : BallModel n)) (ε := ε))
      convert h using 1
      ext p
      simp [hB, mem_ball_zero_iff]
    have hSc : IsCompact (S \ B) := ((isCompact_closedBall _ _).prod isCompact_univ).diff hBo
    have hcont : ContinuousOn (fun p : BallModel n × X => ‖A.e p.2 - A.e (c.ψ p.1)‖) S := by
      have hψ : ContinuousOn c.ψ (closedBall 0 (1 / 2)) :=
        c.ψ_smooth.continuousOn.mono (closedBall_subset_ball (by norm_num))
      exact ((A.e_cont.comp continuous_snd).continuousOn.sub
        (A.e_cont.comp_continuousOn (hψ.comp continuousOn_fst fun p hp => hp.1))).norm
    rcases (S \ B).eq_empty_or_nonempty with h | hne
    · refine ⟨1, one_pos, fun y hy q _ => ?_⟩
      by_contra hq
      have hmem : (y, q) ∈ S \ B := ⟨⟨hy, mem_univ _⟩, hq⟩
      rw [h] at hmem
      exact hmem
    · obtain ⟨p1, hp1, hmin⟩ := hSc.exists_isMinOn hne (hcont.mono diff_subset)
      refine ⟨‖A.e p1.2 - A.e (c.ψ p1.1)‖, ?_, fun y hy q hq => ?_⟩
      · refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hp1.2 ?_)
        have h2 : p1.2 = c.ψ p1.1 := A.e_inj h
        have hy : p1.1 ∈ ball (0 : BallModel n) 2 :=
          closedBall_subset_ball (by norm_num) hp1.1.1
        refine ⟨by rw [h2]; exact c.ψ_mem _ hy, ?_⟩
        rw [h2, c.χψ _ hy, sub_self, norm_zero]
        exact hε
      · by_contra hq'
        have hmem : (y, q) ∈ S \ B := ⟨⟨hy, mem_univ _⟩, hq'⟩
        exact absurd (isMinOn_iff.mp hmin (y, q) hmem) (not_le.mpr hq)
  choose α hα0 hα using h1
  have hpos : 0 < (1 + ∑ i, (α i)⁻¹)⁻¹ :=
    inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun i _ => (inv_pos.mpr (hα0 i)).le))
  refine ⟨_, hpos, fun i y hy q hq => hα i y hy q (hq.trans_le ?_)⟩
  have h1 : (α i)⁻¹ ≤ 1 + ∑ k, (α k)⁻¹ := by
    have := Finset.single_le_sum (fun k _ => (inv_pos.mpr (hα0 k)).le) (Finset.mem_univ i)
    linarith
  have h2 := inv_anti₀ (inv_pos.mpr (hα0 i)) h1
  rwa [inv_inv] at h2

end Atlas

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior
