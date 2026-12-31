import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.InvDiffeo
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.TranslateDiffeo

/-!
# Stereographic, Möbius, and Punctured-Disk Helpers for Node Extension

Basic complex-analytic and topological tools on `AN.RiemannSphere`:
1. Stereographic closed embedding `stSphere : AN.RiemannSphere → R3` onto the unit sphere
   `S² ⊂ ℝ³`, pairwise separation of `{0, 1, ∞}`, and connectedness of the complement of
   two small spherical caps via `CourantLebesgue.sphere_compl_two_balls_isConnected`.
2. Holomorphic automorphisms `sphereToZero c` and `sphereToInfty c` of `AN.RiemannSphere`.
3. Polar-coordinate connectedness and path-connectedness of punctured disks `ball z₀ δ \ {z₀}`.
4. Local conversion between `ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω` and `AnalyticAt ℂ`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node

/-- North pole `(0, 0, 1)` on the unit sphere `S² ⊂ ℝ³`. -/
def northPole : R3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1]

/-- Stereographic embedding of `AN.RiemannSphere = OnePoint ℂ` onto the unit sphere `S² ⊂ ℝ³`. -/
def stSphere : AN.RiemannSphere → R3
  | OnePoint.infty => northPole
  | OnePoint.some z => st z

lemma stSphere_coe (z : ℂ) : stSphere (OnePoint.some z) = st z := rfl
lemma stSphere_infty : stSphere OnePoint.infty = northPole := rfl

lemma northPole_norm_sq : ‖northPole‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [northPole, Fin.sum_univ_three, WithLp.equiv_symm_pi_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Real.norm_eq_abs, sq_abs]
  norm_num

lemma northPole_norm : ‖northPole‖ = 1 := by
  nlinarith [northPole_norm_sq, norm_nonneg northPole]

lemma stSphere_norm (x : AN.RiemannSphere) : ‖stSphere x‖ = 1 := by
  induction x using OnePoint.rec with
  | infty => exact northPole_norm
  | coe z => exact st_norm z

lemma continuous_stSphere : Continuous stSphere := by
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact, Metric.tendsto_nhds]
    intro ε hε
    have hmem : (Metric.closedBall (0 : ℂ) (max 1 (4 / ε)))ᶜ ∈ Filter.cocompact ℂ :=
      (isCompact_closedBall (0 : ℂ) (max 1 (4 / ε))).compl_mem_cocompact
    filter_upwards [hmem] with z hz
    have hz_gt : max 1 (4 / ε) < ‖z‖ := by
      simpa only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hz
    have hzε : 4 / ε < ‖z‖ := (le_max_right _ _).trans_lt hz_gt
    have hden : (0 : ℝ) < 1 + ‖z‖ ^ 2 := one_add_norm_sq_pos z
    have hdist_sq : ‖st z - northPole‖ ^ 2 = 4 / (1 + ‖z‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [st, northPole, PiLp.sub_apply, Fin.sum_univ_three, WithLp.equiv_symm_pi_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, Real.norm_eq_abs, _root_.sq_abs, sub_zero]
      have hre : Complex.abs z ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.norm_eq_abs]; exact norm_sq_eq_re_im z
      have hden' : (0 : ℝ) < 1 + Complex.abs z ^ 2 := by
        rw [← Complex.norm_eq_abs]; exact hden
      rw [Complex.norm_eq_abs]
      field_simp [hden'.ne']
      nlinarith only [hre]
    have hlt : 4 / (1 + ‖z‖ ^ 2) < ε ^ 2 := by
      have h1 : 4 < ‖z‖ * ε := (div_lt_iff₀ hε).1 hzε
      have h2 : 4 < ε ^ 2 * (1 + ‖z‖ ^ 2) := by
        have : 16 < ε ^ 2 * ‖z‖ ^ 2 := by nlinarith
        nlinarith [sq_nonneg ε]
      exact (div_lt_iff₀ hden).2 h2
    rw [dist_eq_norm, Function.comp_apply, stSphere_coe, stSphere_infty]
    nlinarith [hdist_sq, hlt, norm_nonneg (st z - northPole)]
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact continuous_st.continuousAt

lemma stSphere_injective : Function.Injective stSphere := by
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      exfalso
      have h2 := congrArg (fun v : R3 => v 2) h
      have hw : (st w) 2 = 1 := by simpa [stSphere_infty, stSphere_coe, northPole] using h2.symm
      exact st_z_ne_one w hw
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      exfalso
      have h2 := congrArg (fun v : R3 => v 2) h
      have hz : (st z) 2 = 1 := by simpa [stSphere_infty, stSphere_coe, northPole] using h2
      exact st_z_ne_one z hz
    | coe w =>
      have : z = w := by
        have := congrArg stInv h
        simpa [stSphere_coe, stInv_st] using this
      rw [this]

lemma stSphere_isClosedEmbedding : Topology.IsClosedEmbedding stSphere := by
  haveI : T2Space R3 := ⟨fun x y hxy => by
    have hd : 0 < dist x y := dist_pos.2 hxy
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
      Metric.mem_ball_self (by linarith), Set.disjoint_left.2 fun z hzx hzy => ?_⟩
    rw [Metric.mem_ball] at hzx hzy
    linarith [dist_triangle_left x y z]⟩
  exact continuous_stSphere.isClosedEmbedding stSphere_injective

lemma stSphere_range : Set.range stSphere = {v : R3 | ‖v‖ = 1} := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact stSphere_norm x
  · intro hv
    by_cases hv2 : v 2 = 1
    · refine ⟨OnePoint.infty, ?_⟩
      have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
        have h1 : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
        simpa only [Fin.sum_univ_three, Real.norm_eq_abs, _root_.sq_abs] using h1
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), hv2]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), hv2]
      apply PiLp.ext
      intro i
      fin_cases i
      · simpa [stSphere_infty, northPole] using h0.symm
      · simpa [stSphere_infty, northPole] using h1.symm
      · simpa [stSphere_infty, northPole] using hv2.symm
    · exact ⟨OnePoint.some (stInv v), st_stInv hv hv2⟩

/-- Pairwise chordal distances among `0, 1, ∞` on `RiemannSphere` exceed `1`. -/
lemma stSphere_zero_one_infty_sep :
    1 < ‖stSphere (OnePoint.some 0) - stSphere (OnePoint.some 1)‖ ∧
    1 < ‖stSphere (OnePoint.some 0) - stSphere OnePoint.infty‖ ∧
    1 < ‖stSphere (OnePoint.some 1) - stSphere OnePoint.infty‖ := by
  have h01 : ‖stSphere (OnePoint.some 0) - stSphere (OnePoint.some 1)‖ ^ 2 = 2 := by
    rw [stSphere_coe, stSphere_coe, st_dist_sq]
    norm_num
  have h0i : ‖stSphere (OnePoint.some 0) - stSphere OnePoint.infty‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [stSphere_coe, stSphere_infty, st, northPole, PiLp.sub_apply, Fin.sum_univ_three,
      WithLp.equiv_symm_pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    norm_num
  have h1i : ‖stSphere (OnePoint.some 1) - stSphere OnePoint.infty‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [stSphere_coe, stSphere_infty, st, northPole, PiLp.sub_apply, Fin.sum_univ_three,
      WithLp.equiv_symm_pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    norm_num
  refine ⟨by nlinarith [norm_nonneg (stSphere (OnePoint.some 0) - stSphere (OnePoint.some 1))],
    by nlinarith [norm_nonneg (stSphere (OnePoint.some 0) - stSphere OnePoint.infty)],
    by nlinarith [norm_nonneg (stSphere (OnePoint.some 1) - stSphere OnePoint.infty)]⟩

/-- The complement in `RiemannSphere` of two small closed chordal balls of radius `η < 1/4`
is connected. -/
lemma isConnected_stSphere_preimage_compl_two_balls {p₁ p₂ : R3}
    (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) {η : ℝ} (hη0 : 0 < η) (hη : η < 1 / 4) :
    IsConnected {x : AN.RiemannSphere | η < ‖stSphere x - p₁‖ ∧ η < ‖stSphere x - p₂‖} := by
  set Ω : Set R3 := {v : R3 | ‖v‖ = 1 ∧ η < ‖v - p₁‖ ∧ η < ‖v - p₂‖}
  have hΩ : IsConnected Ω := sphere_compl_two_balls_isConnected hp₁ hp₂ hη0 hη
  have hpre : stSphere '' {x : AN.RiemannSphere | η < ‖stSphere x - p₁‖ ∧ η < ‖stSphere x - p₂‖} = Ω := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨stSphere_norm x, hx.1, hx.2⟩
    · intro hv
      have hv' : v ∈ Set.range stSphere := by rw [stSphere_range]; exact hv.1
      obtain ⟨x, rfl⟩ := hv'
      exact ⟨x, ⟨hv.2.1, hv.2.2⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := hΩ.nonempty
    have hv' : v ∈ Set.range stSphere := by rw [stSphere_range]; exact hv.1
    obtain ⟨x, rfl⟩ := hv'
    exact ⟨x, hv.2.1, hv.2.2⟩
  · rw [← stSphere_isClosedEmbedding.isInducing.isPreconnected_image, hpre]
    exact hΩ.isPreconnected

/-- Holomorphic automorphism of `AN.RiemannSphere` sending `c` to `OnePoint.some 0`. -/
def sphereToZero : AN.RiemannSphere →
    (AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere)
  | OnePoint.infty => invDiffeo
  | OnePoint.some z => translateDiffeo z

lemma sphereToZero_self (c : AN.RiemannSphere) : sphereToZero c c = OnePoint.some 0 := by
  induction c using OnePoint.rec with
  | infty => exact invDiffeo_infty
  | coe z => exact translateDiffeo_self z

/-- Holomorphic automorphism of `AN.RiemannSphere` sending `c` to `OnePoint.infty`. -/
def sphereToInfty (c : AN.RiemannSphere) :
    AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
  (sphereToZero c).trans invDiffeo

lemma sphereToInfty_self (c : AN.RiemannSphere) : sphereToInfty c c = OnePoint.infty := by
  change invDiffeo (sphereToZero c c) = OnePoint.infty
  rw [sphereToZero_self, invDiffeo_zero]

/-- Polar-coordinate path-connectedness of a punctured open disk in `ℂ`. -/
lemma isPathConnected_puncturedBall {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    IsPathConnected (Metric.ball z₀ δ \ {z₀}) := by
  let Φ : ℝ × ℝ → ℂ := fun p => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hΦ_cont : Continuous Φ :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
      (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).cexp))
  have hdom : IsPathConnected (Set.Ioo (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ)) :=
    ((convex_Ioo (0 : ℝ) δ).prod convex_univ).isPathConnected
      ⟨(δ / 2, 0), ⟨by linarith, by linarith⟩, trivial⟩
  have him : Φ '' (Set.Ioo (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ)) = Metric.ball z₀ δ \ {z₀} := by
    ext z
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hrδ⟩, _⟩, rfl⟩
      have hn : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, _root_.abs_of_pos hr0,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨?_, ?_⟩
      · simpa only [Metric.mem_ball, dist_eq_norm, Φ, add_sub_cancel_left, hn] using hrδ
      · intro h0
        have : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = 0 := by
          simpa [Φ] using h0
        rw [this, norm_zero] at hn
        linarith
    · rintro ⟨hzb, hz0⟩
      have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.2 hz0
      have hnpos : 0 < ‖z - z₀‖ := norm_pos_iff.2 hsub_ne
      have hnlt : ‖z - z₀‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hzb
      refine ⟨(‖z - z₀‖, Complex.arg (z - z₀)), ⟨⟨hnpos, hnlt⟩, trivial⟩, ?_⟩
      change z₀ + (‖z - z₀‖ : ℂ) * Complex.exp ((Complex.arg (z - z₀) : ℂ) * Complex.I) = z
      rw [Complex.norm_eq_abs, Complex.abs_mul_exp_arg_mul_I, add_sub_cancel]
  rw [← him]
  exact hdom.image hΦ_cont

lemma isConnected_puncturedBall {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    IsConnected (Metric.ball z₀ δ \ {z₀}) :=
  (isPathConnected_puncturedBall hδ).isConnected

/-- If `f : ℂ → AN.RiemannSphere` is holomorphic at `z` and `f z ≠ ∞`, then `toC ∘ f` is
analytic at `z`. -/
lemma analyticAt_toC_of_contMDiffAt {f : ℂ → AN.RiemannSphere} {z : ℂ}
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f z) (hne : f z ≠ OnePoint.infty) :
    AnalyticAt ℂ (AN.RiemannSphere.toC ∘ f) z := by
  have h := (contMDiffAt_iff.1 hf).2
  have hch : chartAt ℂ (f z) = AN.RiemannSphere.chart0 := Chartwise.chartAt_of_ne hne
  have hcd : ContDiffWithinAt ℂ ω (AN.RiemannSphere.toC ∘ f) Set.univ z := by
    simpa only [Function.comp_def, Chartwise.extChartAt_apply, hch, AN.RiemannSphere.chart0_apply,
      extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
      modelWithCornersSelf_coe, Set.range_id] using h
  exact (hcd.contDiffAt Filter.univ_mem).analyticAt

/-- If `g : ℂ → ℂ` is analytic at `z`, then `OnePoint.some ∘ g` is `ContMDiffAt ω` at `z`. -/
lemma contMDiffAt_coe_of_analyticAt {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => (OnePoint.some (g w) : AN.RiemannSphere)) z := by
  rw [contMDiffAt_iff]
  refine ⟨OnePoint.continuous_coe.continuousAt.comp hg.continuousAt, ?_⟩
  have hch : chartAt ℂ (OnePoint.some (g z) : AN.RiemannSphere) = AN.RiemannSphere.chart0 :=
    Chartwise.chartAt_coe (g z)
  have hcd : ContDiffWithinAt ℂ ω g Set.univ z := hg.contDiffAt.contDiffWithinAt
  simpa only [Function.comp_def, Chartwise.extChartAt_apply, hch, AN.RiemannSphere.chart0_apply,
    AN.RiemannSphere.toC_coe, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe, Set.range_id] using hcd

/-- `AN.RiemannSphere` is Hausdorff (via the closed embedding `stSphere` into `R3`). -/
lemma t2Space_riemannSphere : T2Space AN.RiemannSphere := by
  haveI : T2Space R3 := ⟨fun x y hxy => by
    have hd : 0 < dist x y := dist_pos.2 hxy
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
      Metric.mem_ball_self (by linarith), Set.disjoint_left.2 fun z hzx hzy => ?_⟩
    rw [Metric.mem_ball] at hzx hzy
    linarith [dist_triangle_left x y z]⟩
  exact stSphere_isClosedEmbedding.isEmbedding.t2Space

/-- `ℂ` is first-countable (cached here to avoid expensive manifold typeclass search downstream). -/
lemma firstCountableTopology_C : FirstCountableTopology ℂ := inferInstance

/-- `{y : AN.RiemannSphere | y ≠ ∞}` is open (without triggering `T1Space (OnePoint ℂ)` synthesis). -/
lemma isOpen_ne_infty : IsOpen {y : AN.RiemannSphere | y ≠ OnePoint.infty} := by
  have heq : {y : AN.RiemannSphere | y ≠ OnePoint.infty} = AN.RiemannSphere.chart0.source := by
    ext y; exact (AN.RiemannSphere.mem_chart0_source y).symm
  rw [heq]
  exact AN.RiemannSphere.chart0.open_source

/-- Two finite points of `AN.RiemannSphere` with equal `toC` coordinates are equal. -/
lemma riemannSphere_eq_of_toC_eq {x y : AN.RiemannSphere}
    (hx : x ≠ OnePoint.infty) (hy : y ≠ OnePoint.infty)
    (h : AN.RiemannSphere.toC x = AN.RiemannSphere.toC y) : x = y := by
  cases x with
  | none => exact absurd rfl hx
  | some a =>
    cases y with
    | none => exact absurd rfl hy
    | some b => exact congrArg OnePoint.some h

/-- Holomorphicity of `(chartAt ℂ x).symm` on `(chartAt ℂ x).target` for a complex 1-manifold. -/
lemma contMDiffAt_chart_symm_c {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) ω N] {x : N} {w : ℂ} (hw : w ∈ (chartAt ℂ x).target) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ x).symm w := by
  have h : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (extChartAt 𝓘(ℂ, ℂ) x).symm w :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, ℂ)) (n := ω) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (by simpa [extChartAt_target] using hw))
  exact h

/-- Holomorphicity of `chartAt ℂ x` on `(chartAt ℂ x).source` for a complex 1-manifold. -/
lemma contMDiffAt_chart_c {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) ω N] {x y : N} (hy : y ∈ (chartAt ℂ x).source) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ x) y := by
  have h : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (extChartAt 𝓘(ℂ, ℂ) x) y :=
    (contMDiffOn_extChartAt (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x)).contMDiffAt
      ((chartAt ℂ x).open_source.mem_nhds hy)
  exact h

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node
