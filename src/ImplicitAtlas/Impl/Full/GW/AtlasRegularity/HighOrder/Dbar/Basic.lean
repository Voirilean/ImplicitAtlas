import ImplicitAtlas.Specs.Full.GW.AtlasRegularityHighOrder
import ImplicitAtlas.Impl.Full.GW.TameGeometry.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.Reflect
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.ChartW
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.CoverLift
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.LocalFormula
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.ChartNem

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.Basic

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

private lemma pointwise_of_eLpNorm_le {U : Set PlaneCoord} (hU : IsOpen U)
    {f : PlaneCoord → ℝ} (hf : ContinuousOn f U) {B : ℝ} (hB : 0 ≤ B)
    (hnorm : eLpNorm f ∞ (volume.restrict U) ≤ ENNReal.ofReal B) :
    ∀ y ∈ U, |f y| ≤ B := by
  intro y hy
  by_contra hlt
  push_neg at hlt
  have hopen : IsOpen (U ∩ {x : PlaneCoord | B < |f x|}) :=
    hf.abs.isOpen_inter_preimage hU isOpen_Ioi
  have hpos : 0 < volume (U ∩ {x : PlaneCoord | B < |f x|}) :=
    hopen.measure_pos volume ⟨y, hy, hlt⟩
  have hae : ∀ᵐ x ∂volume.restrict U, ‖f x‖ₑ ≤ ENNReal.ofReal B := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict U)] with x hx
    exact hx.trans ((eLpNorm_exponent_top (f := f) (μ := volume.restrict U)) ▸ hnorm)
  have hzero : volume (U ∩ {x : PlaneCoord | B < |f x|}) = 0 := by
    refine measure_mono_null (fun x hx => ?_)
      (ae_iff.1 ((ae_restrict_iff' hU.measurableSet).1 hae))
    simp only [Set.mem_setOf_eq, not_forall, not_le]
    refine ⟨hx.1, ?_⟩
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hB hx.2)).2 hx.2
  exact hpos.ne' hzero

private lemma form_rawDbar {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M) (t : M.U) :
    Form a (rawDbar c t) := by
  intro z
  constructor
  · refine ⟨{
      toFun := fun v => rawDbar c t z v
      map_add' := fun v w => by
        have hj : a.domain.curve.surface.j z (v + w) =
            a.domain.curve.surface.j z v + a.domain.curve.surface.j z w := by
          have h1 := AN.NormalizingSurface.j_apply a.domain.curve.surface z (v + w)
          have h2 := AN.NormalizingSurface.j_apply a.domain.curve.surface z v
          have h3 := AN.NormalizingSurface.j_apply a.domain.curve.surface z w
          change a.domain.curve.surface.j z (v + w) = _
          rw [h1, h2, h3, mul_add]
        unfold rawDbar normalizedDbar curveDbar AN.antilinearPart
        dsimp only
        rw [hj]
        simp only [ContinuousLinearMap.coe_coe, _root_.map_add, smul_add]
        abel
      map_smul' := fun r v => by
        have hj : a.domain.curve.surface.j z (r • v) =
            r • a.domain.curve.surface.j z v := by
          have h1 := AN.NormalizingSurface.j_apply a.domain.curve.surface z (r • v)
          have h2 := AN.NormalizingSurface.j_apply a.domain.curve.surface z v
          change a.domain.curve.surface.j z (r • v) = _
          rw [h1, h2, mul_smul_comm]
        unfold rawDbar normalizedDbar curveDbar AN.antilinearPart
        dsimp only
        rw [hj]
        simp only [ContinuousLinearMap.coe_coe, _root_.map_smul, _root_.map_add,
          RingHom.id_apply, smul_add]
        congr 1 <;> exact smul_comm (1 / 2 : ℝ) r _ }, rfl⟩
  · intro v
    change c.transport _ _ (normalizedDbar J a.domain.curve.surface a.domain.curve.ν
        (vary c t) z (a.domain.curve.surface.j z v)) =
      -J.ac.endo _ (c.transport _ _ (normalizedDbar J a.domain.curve.surface a.domain.curve.ν
        (vary c t) z v))
    rw [normalizedDbar_antilinear, map_neg]
    exact congrArg Neg.neg (c.complexLinear _ _ _)

private lemma pointwise_km1 {k : ℕ} {p : ℝ} (M : Model a k p) :
    ChartSobolevPointwiseCondition (k - 1) 0 (ENNReal.ofReal p) := by
  have h1 : 1 < p := M.order.1
  have h2 : 2 < ((k : ℝ) - (1 : ℕ)) * p := M.order.2
  have hk1 : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    simp at h2
    nlinarith
  unfold ChartSobolevPointwiseCondition
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), Nat.cast_sub hk1]
  simpa using h2

private lemma source_add {k : ℕ} {p : ℝ} (M : Model a k p) (t₁ t₂ : M.U)
    (i : Fin M.H.count) (j : Fin M.H.dim) (y : PlaneCoord) :
    M.H.source (M.ξ (t₁ + t₂)) i j y =
      M.H.source (M.ξ t₁) i j y + M.H.source (M.ξ t₂) i j y := by
  simp only [Cover.source, Cover.components, map_add, Pi.add_apply]

private lemma source_smul {k : ℕ} {p : ℝ} (M : Model a k p) (s : ℝ) (t : M.U)
    (i : Fin M.H.count) (j : Fin M.H.dim) (y : PlaneCoord) :
    M.H.source (M.ξ (s • t)) i j y = s * M.H.source (M.ξ t) i j y := by
  simp only [Cover.source, Cover.components, _root_.map_smul, Pi.smul_apply, smul_eq_mul]

private lemma target_add {k : ℕ} {p : ℝ} (M : Model a k p) (v₁ v₂ : M.Y)
    (d : Fin 2) (i : Fin M.H.count) (j : Fin M.H.dim) (y : PlaneCoord) :
    M.H.target (M.η (v₁ + v₂)) d i j y =
      M.H.target (M.η v₁) d i j y + M.H.target (M.η v₂) d i j y := by
  simp only [Cover.target, Cover.components, map_add, Pi.add_apply]

private lemma target_smul {k : ℕ} {p : ℝ} (M : Model a k p) (s : ℝ) (v : M.Y)
    (d : Fin 2) (i : Fin M.H.count) (j : Fin M.H.dim) (y : PlaneCoord) :
    M.H.target (M.η (s • v)) d i j y = s * M.H.target (M.η v) d i j y := by
  simp only [Cover.target, Cover.components, _root_.map_smul, Pi.smul_apply, smul_eq_mul]

set_option maxHeartbeats 800000 in
/-- High-order smoothness of `rawDbar` into `M.Y` on a shrunken neighborhood of `0 ∈ M.U`. -/
theorem proved : DbarSmooth := by
  classical
  intro V X _ _ _ _ W atlas J β g n _ Idx _ data A a k p l _ M c O hO h0 hexp
  set r : ℕ := max 1 l
  set j₀ : ℕ := k - 1
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  set N : ℕ := r + j₀ + 2
  have hp : IsSobolevExponent pE := Coords.sobolevExponent M
  have hc : ChartSobolevPointwiseCondition j₀ 0 pE := pointwise_km1 M
  -- 1. Obtain enlarged open charts `U' i` with `core i ⊂⊂ U' i ⊂⊂ coverFitSet i` and uniform bounds.
  obtain ⟨U', C, hC, hU', hcoreU', hU'fit, hbounds⟩ := exists_enlarged_source_bounds M
  -- Choose two intermediate open charts `core i ⊂⊂ Vi i ⊂⊂ Ui i ⊂⊂ U' i`.
  have hUi_ex : ∀ i, ∃ Ui, IsOpen Ui ∧ IsChartRelCompact (M.H.core i) Ui ∧
      IsChartRelCompact Ui (U' i) :=
    fun i => exists_intermediate_relCompact (hU' i) (hcoreU' i)
  choose Ui hUi hcoreUi hUiU' using hUi_ex
  have hVi_ex : ∀ i, ∃ Vi, IsOpen Vi ∧ IsChartRelCompact (M.H.core i) Vi ∧
      IsChartRelCompact Vi (Ui i) :=
    fun i => exists_intermediate_relCompact (hUi i) (hcoreUi i)
  choose Vi hVi hcoreVi hViUi using hVi_ex
  have hUi_sub_U' : ∀ i, Ui i ⊆ U' i := fun i => subset_closure.trans (hUiU' i).2
  have hVi_sub_Ui : ∀ i, Vi i ⊆ Ui i := fun i => subset_closure.trans (hViUi i).2
  have hcore_sub_Vi : ∀ i, M.H.core i ⊆ Vi i := fun i => subset_closure.trans (hcoreVi i).2
  have hUi_fit : ∀ i, IsChartRelCompact (Ui i) (coverFitSet M.H i) := fun i =>
    ⟨(hUiU' i).1, (hUiU' i).2.trans (subset_closure.trans (hU'fit i).2)⟩
  -- 2. Local affine-in-derivative formula for `rawDbar` on each `Ui i` with `C^N` coefficients.
  have hloc_ex : ∀ i : Fin M.H.count,
      ∃ (ρ : ℝ) (Ω : Set (PlaneCoord × (Fin M.H.dim → ℝ)))
        (Af : Fin 2 → Fin M.H.dim → PlaneCoord × (Fin M.H.dim → ℝ) → ℝ)
        (Bf : Fin 2 → Fin M.H.dim → Fin 2 → Fin M.H.dim →
          PlaneCoord × (Fin M.H.dim → ℝ) → ℝ),
        0 < ρ ∧ IsOpen Ω ∧ closure (Ui i) ×ˢ closedBall (0 : Fin M.H.dim → ℝ) ρ ⊆ Ω ∧
        (∀ d j, ContDiffOn ℝ N (Af d j) Ω) ∧
        (∀ d j m j', ContDiffOn ℝ N (Bf d j m j') Ω) ∧
        ∀ (t : M.U), t ∈ c.radius →
          (∀ y ∈ Ui i, (y, fun j' => M.H.source (M.ξ t) i j' y) ∈ Ω) →
          ∀ (d : Fin 2) (j : Fin M.H.dim) (y : PlaneCoord), y ∈ Ui i →
            M.H.target (rawDbar c t) d i j y =
              Af d j (y, fun j' => M.H.source (M.ξ t) i j' y) +
                ∑ m : Fin 2, ∑ j' : Fin M.H.dim,
                  Bf d j m j' (y, fun j' => M.H.source (M.ξ t) i j' y) *
                    fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) :=
    fun i => exists_local_dbar_formula M c hO h0 hexp i (hUi i) (hUi_fit i) N
  choose ρ Ω Af Bf hρ hΩ htube hAf_cd hBf_cd hformula using hloc_ex
  -- 3. Uniform sup-norm bound on `Ui i` from `W^{k-1,p}(U' i)` to shrink `R ⊆ c.radius`.
  have hsup_ex : ∀ i : Fin M.H.count,
      ∃ Cs : ℝ, 0 < Cs ∧ ∀ f : PlaneCoord → ℝ, IsChartSobolev (U' i) j₀ pE f →
        eLpNorm f ∞ (volume.restrict (Ui i)) ≤
          ENNReal.ofReal (Cs * chartSobolevNorm (U' i) j₀ pE f) :=
    fun i => sup_bound (hU' i) (hUi i) (hUiU' i) j₀ pE hp hc
  choose Cs hCs hsup using hsup_ex
  -- Pick `δ > 0` small enough for every chart `i`.
  obtain ⟨δ, hδ, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin M.H.count, δ * (Cs i * C) ≤ ρ i := by
    let s : Finset (Fin M.H.count) := Finset.univ
    by_cases hne : s.Nonempty
    · refine ⟨s.inf' hne (fun i => ρ i / (Cs i * C)), ?_, fun i => ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro i _
        exact div_pos (hρ i) (mul_pos (hCs i) hC)
      · have hle := Finset.inf'_le (f := fun i => ρ i / (Cs i * C)) (Finset.mem_univ i)
        exact (le_div_iff₀ (mul_pos (hCs i) hC)).1 hle
    · exact ⟨1, zero_lt_one, fun i => (hne ⟨i, Finset.mem_univ i⟩).elim⟩
  let R : Set M.U := c.radius ∩ ball (0 : M.U) δ
  have hR_open : IsOpen R := c.isOpen.inter isOpen_ball
  have h0R : (0 : M.U) ∈ R := ⟨c.zero_mem, mem_ball_self hδ⟩
  have hR_sub : R ⊆ c.radius := inter_subset_left
  let wi : ∀ i : Fin M.H.count, M.U → PlaneCoord → Fin M.H.dim → ℝ :=
    fun i t y j' => M.H.source (M.ξ t) i j' y
  have hQmem : ∀ i (t : M.U), t ∈ R → ∀ y ∈ Ui i,
      (y, wi i t y) ∈ closure (Ui i) ×ˢ closedBall (0 : Fin M.H.dim → ℝ) (ρ i) := by
    intro i t ht y hy
    refine ⟨subset_closure hy, ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (hρ i).le]
    intro j'
    have hcont : ContinuousOn (M.H.source (M.ξ t) i j') (Ui i) :=
      ((contDiffOn_source_fitSet M t i j').continuousOn).mono
        (subset_closure.trans (hUi_fit i).2)
    have hsob := (hbounds t i j').2.2.1
    have hnm := (hbounds t i j').2.2.2.1
    have hLinf : eLpNorm (M.H.source (M.ξ t) i j') ∞ (volume.restrict (Ui i)) ≤
        ENNReal.ofReal (Cs i * (C * ‖t‖)) :=
      (hsup i _ hsob).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnm (hCs i).le))
    have hpt := pointwise_of_eLpNorm_le (hUi i) hcont
      (mul_nonneg (hCs i).le (mul_nonneg hC.le (norm_nonneg t))) hLinf y hy
    have ht_lt : ‖t‖ < δ := by simpa [mem_ball, dist_zero_right] using ht.2
    rw [Real.norm_eq_abs]
    calc |M.H.source (M.ξ t) i j' y| ≤ Cs i * (C * ‖t‖) := hpt
      _ = ‖t‖ * (Cs i * C) := by ring
      _ ≤ δ * (Cs i * C) := mul_le_mul_of_nonneg_right ht_lt.le (mul_pos (hCs i) hC).le
      _ ≤ ρ i := hδ_le i
  have hΩt : ∀ i (t : M.U), t ∈ R → ∀ y ∈ Ui i, (y, wi i t y) ∈ Ω i :=
    fun i t ht y hy => htube i (hQmem i t ht y hy)
  -- 4. Build smooth chart-valued maps `G d i j : M.U → ChartW (M.H.core i) j₀ pE` agreeing a.e.
  -- with `M.H.target (rawDbar c t) d i j` on `M.H.core i` for all `t ∈ R`.
  letI : ∀ i, NormedAddCommGroup (ChartW (M.H.core i) j₀ pE) :=
    fun i => chartWNormedAddCommGroup (U := M.H.core i) (k := j₀) (p := pE) (M.H.isOpen i) hp
  letI : ∀ i, NormedSpace ℝ (ChartW (M.H.core i) j₀ pE) :=
    fun i => chartWNormedSpace (U := M.H.core i) (k := j₀) (p := pE) (M.H.isOpen i) hp
  have hG_ex : ∀ (i : Fin M.H.count) (d : Fin 2) (j : Fin M.H.dim),
      ∃ G : M.U → ChartW (M.H.core i) j₀ pE,
        ContDiffOn ℝ r G R ∧
        ∀ t ∈ R, ((G t).val : PlaneCoord → ℝ) =ᵐ[volume.restrict (M.H.core i)]
          M.H.target (rawDbar c t) d i j := by
    intro i d j
    letI := chartWNormedAddCommGroup (U := Vi i) (k := j₀) (p := pE) (hVi i) hp
    letI := chartWNormedSpace (U := Vi i) (k := j₀) (p := pE) (hVi i) hp
    obtain ⟨Bmul, hBmul_ae, -⟩ := exists_mulCLM (hVi i) (M.H.isOpen i) (hcoreVi i) j₀ pE hp hc
    -- Bounded linear derivative maps `L_d m j' : M.U →L[ℝ] ChartW (Vi i) j₀ pE`.
    have hLd_ex : ∀ (m : Fin 2) (j' : Fin M.H.dim),
        ∃ L : M.U →L[ℝ] ChartW (Vi i) j₀ pE,
          ∀ t : M.U, ((L t).val : PlaneCoord → ℝ) =ᵐ[volume.restrict (Vi i)]
            fun y => fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) := by
      intro m j'
      let df : M.U → PlaneCoord → ℝ := fun t y =>
        if y ∈ Vi i then fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) else 0
      have hdf_ae : ∀ t : M.U, df t =ᵐ[volume.restrict (Vi i)]
          fun y => fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) := fun t => by
        filter_upwards [ae_restrict_mem (hVi i).measurableSet] with y hy
        simp [df, hy]
      have hdf_sob : ∀ t : M.U, IsChartSobolev (Vi i) j₀ pE (df t) := fun t => by
        have hsub : Vi i ⊆ U' i := (hVi_sub_Ui i).trans (hUi_sub_U' i)
        have h1 := isChartSobolev_restrict (hU' i) hsub ((hbounds t i j').2.2.2.2 m).1
        obtain ⟨G0, hG0⟩ := h1
        exact ⟨G0, congrJet (Vi i) j₀ pE _ _ G0 (hdf_ae t).symm hG0⟩
      have hdf_norm : ∀ t : M.U, chartSobolevNorm (Vi i) j₀ pE (df t) ≤ C * ‖t‖ := fun t => by
        have hsub : Vi i ⊆ U' i := (hVi_sub_Ui i).trans (hUi_sub_U' i)
        rw [chartSobolevNorm_congr_ae (hdf_ae t)]
        exact (chartSobolevNorm_restrict_le (hU' i) hsub hp ((hbounds t i j').2.2.2.2 m).1).trans
          ((hbounds t i j').2.2.2.2 m).2
      have hdiff_at : ∀ t (y : PlaneCoord), y ∈ Vi i →
          DifferentiableAt ℝ (M.H.source (M.ξ t) i j') y := fun t y hy =>
        ((contDiffOn_source_fitSet M t i j').contDiffAt
          ((isOpen_coverFitSet M.H i).mem_nhds
            ((hUi_fit i).2 (subset_closure (hVi_sub_Ui i hy))))).differentiableAt le_rfl
      obtain ⟨L, hL⟩ := exists_linearCLM_chartW (hVi i) hp df
        (fun t₁ t₂ y => by
          by_cases hy : y ∈ Vi i
          · simp only [df, hy, ↓reduceIte]
            have heq : M.H.source (M.ξ (t₁ + t₂)) i j' =
                fun y' => M.H.source (M.ξ t₁) i j' y' + M.H.source (M.ξ t₂) i j' y' :=
              funext (source_add M t₁ t₂ i j')
            rw [heq, fderiv_add (hdiff_at t₁ y hy) (hdiff_at t₂ y hy), ContinuousLinearMap.add_apply]
          · simp [df, hy])
        (fun s t y => by
          by_cases hy : y ∈ Vi i
          · simp only [df, hy, ↓reduceIte]
            have heq : M.H.source (M.ξ (s • t)) i j' = fun y' => s • M.H.source (M.ξ t) i j' y' :=
              funext (source_smul M s t i j')
            rw [heq, fderiv_const_smul (hdiff_at t y hy), ContinuousLinearMap.smul_apply, smul_eq_mul]
          · simp [df, hy])
        hdf_sob hdf_norm
      refine ⟨L, fun t => ?_⟩
      rw [hL t]
      exact (AEEqFun.coeFn_mk _ _).trans (hdf_ae t)
    choose Ld hLd using hLd_ex
    -- Apply `ChartNem.contDiffOn_chartComp` on `Ui i` for `Af i d j` and `Bf i d j m j'`.
    have hw_cont : ∀ t : M.U, ContinuousOn (wi i t) (Ui i) := fun t =>
      continuousOn_pi.2 fun j' =>
        ((contDiffOn_source_fitSet M t i j').continuousOn).mono
          (subset_closure.trans (hUi_fit i).2)
    have hw_sob : ∀ (t : M.U) (j' : Fin M.H.dim), IsChartSobolev (Ui i) j₀ pE (fun y => wi i t y j') :=
      fun t j' => isChartSobolev_restrict (hU' i) (hUi_sub_U' i) (hbounds t i j').2.2.1
    have hw_norm : ∀ (t : M.U) (j' : Fin M.H.dim),
        chartSobolevNorm (Ui i) j₀ pE (fun y => wi i t y j') ≤ C * ‖t‖ := fun t j' =>
      (chartSobolevNorm_restrict_le (hU' i) (hUi_sub_U' i) hp (hbounds t i j').2.2.1).trans
        (hbounds t i j').2.2.2.1
    have hQ_comp : IsCompact (closure (Ui i) ×ˢ closedBall (0 : Fin M.H.dim → ℝ) (ρ i)) :=
      (hUiU' i).1.prod (isCompact_closedBall 0 (ρ i))
    have hA_smooth : ContDiffOn ℝ r (chartComp (M.H.core i) j₀ pE (wi i) (Af i d j)) R :=
      contDiffOn_chartComp (hUi i) hp hc (fun t₁ t₂ y j' => source_add M t₁ t₂ i j' y)
        (fun s t y j' => source_smul M s t i j' y) hw_cont hw_sob hC.le hw_norm
        hR_open (hΩ i) hQ_comp (htube i) (hQmem i) r (M.H.core i) (M.H.isOpen i) (hcoreUi i)
        (Af i d j) (hAf_cd i d j)
    have hB_smooth : ∀ m j', ContDiffOn ℝ r (chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j')) R :=
      fun m j' =>
        contDiffOn_chartComp (hUi i) hp hc (fun t₁ t₂ y c' => source_add M t₁ t₂ i c' y)
          (fun s t y c' => source_smul M s t i c' y) hw_cont hw_sob hC.le hw_norm
          hR_open (hΩ i) hQ_comp (htube i) (hQmem i) r (Vi i) (hVi i) (hViUi i)
          (Bf i d j m j') (hBf_cd i d j m j')
    let G : M.U → ChartW (M.H.core i) j₀ pE := fun t =>
      chartComp (M.H.core i) j₀ pE (wi i) (Af i d j) t +
        ∑ m : Fin 2, ∑ j' : Fin M.H.dim,
          Bmul (chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j') t) (Ld m j' t)
    have hG_cd : ContDiffOn ℝ r G R := by
      refine hA_smooth.add (ContDiffOn.sum fun m _ => ContDiffOn.sum fun j' _ => ?_)
      exact Bmul.isBoundedBilinearMap.contDiff.comp_contDiffOn
        ((hB_smooth m j').prod ((Ld m j').contDiff.contDiffOn))
    refine ⟨G, hG_cd, fun t ht => ?_⟩
    -- Prove `G t` equals `M.H.target (rawDbar c t) d i j` a.e. on `M.H.core i`.
    have hA_sob : IsChartSobolev (M.H.core i) j₀ pE (fun y => Af i d j (y, wi i t y)) := by
      obtain ⟨C', hC'⟩ := comp_bound_finite (Ui i) (M.H.core i) (hUi i) (M.H.isOpen i) (hcoreUi i)
        (Fin M.H.dim) (Ω i) (hΩ i) N (Af i d j) (hAf_cd i d j)
        (closure (Ui i) ×ˢ closedBall 0 (ρ i)) hQ_comp (htube i) j₀ (by omega) pE hp hc (C * ‖t‖)
      exact (hC' (wi i t) (hw_cont t) (hQmem i t ht) (hw_sob t) (hw_norm t)).1
    have hB_sob : ∀ m j', IsChartSobolev (Vi i) j₀ pE (fun y => Bf i d j m j' (y, wi i t y)) :=
      fun m j' => by
        obtain ⟨C', hC'⟩ := comp_bound_finite (Ui i) (Vi i) (hUi i) (hVi i) (hViUi i)
          (Fin M.H.dim) (Ω i) (hΩ i) N (Bf i d j m j') (hBf_cd i d j m j')
          (closure (Ui i) ×ˢ closedBall 0 (ρ i)) hQ_comp (htube i) j₀ (by omega) pE hp hc (C * ‖t‖)
        exact (hC' (wi i t) (hw_cont t) (hQmem i t ht) (hw_sob t) (hw_norm t)).1
    have hA_ae : ((chartComp (M.H.core i) j₀ pE (wi i) (Af i d j) t).val : PlaneCoord → ℝ)
        =ᵐ[volume.restrict (M.H.core i)] fun y => Af i d j (y, wi i t y) := by
      rw [chartComp_eq hA_sob]
      exact AEEqFun.coeFn_mk _ _
    have hterm_ae : ∀ m j',
        ((Bmul (chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j') t) (Ld m j' t)).val :
          PlaneCoord → ℝ) =ᵐ[volume.restrict (M.H.core i)]
          fun y => Bf i d j m j' (y, wi i t y) *
            fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) := by
      intro m j'
      have h1 := hBmul_ae (chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j') t) (Ld m j' t)
      have h2 : ((chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j') t).val : PlaneCoord → ℝ)
          =ᵐ[volume.restrict (M.H.core i)] fun y => Bf i d j m j' (y, wi i t y) := by
        rw [chartComp_eq (hB_sob m j')]
        exact ae_restrict_of_ae_restrict_of_subset (hcore_sub_Vi i) (AEEqFun.coeFn_mk _ _)
      have h3 := ae_restrict_of_ae_restrict_of_subset (hcore_sub_Vi i) (hLd m j' t)
      filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
      rw [hy1, hy2, hy3]
    have hsum1 := chartW_sum_val (M.H.isOpen i) hp Finset.univ (fun m : Fin 2 =>
      ∑ j' : Fin M.H.dim, Bmul (chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j') t) (Ld m j' t))
    have hsum2 : ∀ m : Fin 2,
        ((∑ j' : Fin M.H.dim,
          Bmul (chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j') t) (Ld m j' t)).val :
          PlaneCoord → ℝ) =ᵐ[volume.restrict (M.H.core i)]
          fun y => ∑ j' : Fin M.H.dim,
            (Bmul (chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j') t) (Ld m j' t)).val y :=
      fun m => chartW_sum_val (M.H.isOpen i) hp Finset.univ _
    have hall_m : ∀ᵐ y ∂volume.restrict (M.H.core i),
        ∀ m : Fin 2, ∀ j' : Fin M.H.dim,
          (Bmul (chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j') t) (Ld m j' t)).val y =
            Bf i d j m j' (y, wi i t y) * fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) := by
      rw [ae_all_iff]
      intro m
      rw [ae_all_iff]
      exact hterm_ae m
    have hall_s2 : ∀ᵐ y ∂volume.restrict (M.H.core i), ∀ m : Fin 2,
        (∑ j' : Fin M.H.dim,
          Bmul (chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j') t) (Ld m j' t)).val y =
          ∑ j' : Fin M.H.dim,
            (Bmul (chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j') t) (Ld m j' t)).val y :=
      ae_all_iff.2 hsum2
    have hadd_ae := AEEqFun.coeFn_add
      (chartComp (M.H.core i) j₀ pE (wi i) (Af i d j) t).val
      (∑ m : Fin 2, ∑ j' : Fin M.H.dim,
        Bmul (chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j') t) (Ld m j' t)).val
    filter_upwards [hadd_ae, hA_ae, hsum1, hall_s2, hall_m,
      ae_restrict_mem (M.H.isOpen i).measurableSet] with y hadd hA' hs1 hs2 hm hy
    change ((chartComp (M.H.core i) j₀ pE (wi i) (Af i d j) t).val +
      (∑ m : Fin 2, ∑ j' : Fin M.H.dim,
        Bmul (chartComp (Vi i) j₀ pE (wi i) (Bf i d j m j') t) (Ld m j' t)).val :
        PlaneCoord →ₘ[volume.restrict (M.H.core i)] ℝ) y = _
    rw [hadd, Pi.add_apply, hA', hs1]
    simp_rw [hs2, hm]
    exact (hformula i t (hR_sub ht) (hΩt i t ht) d j y (hVi_sub_Ui i (hcore_sub_Vi i hy))).symm
  choose G hG_cd hG_ae using hG_ex
  -- 5. Construct `F_dbar : M.U → M.Y` on `R` using `M.target`.
  have hmem_range : ∀ t ∈ R, rawDbar c t ∈ Set.range M.η := by
    intro t ht
    rw [M.target]
    refine ⟨form_rawDbar M c t, fun d i j => ⟨?_, ?_⟩⟩
    · obtain ⟨J0, hJ0⟩ := (G i d j t).property
      exact ⟨J0, congrJet (M.H.core i) j₀ pE _ _ J0 (hG_ae i d j t ht) hJ0⟩
    · have hcont_w : ContinuousOn (fun y => (y, wi i t y)) (M.H.core i) :=
        continuousOn_id.prod (continuousOn_pi.2 fun j' =>
          ((contDiffOn_source_fitSet M t i j').continuousOn).mono
            ((hcore_sub_Vi i).trans ((hVi_sub_Ui i).trans (subset_closure.trans (hUi_fit i).2))))
      have hmaps : MapsTo (fun y => (y, wi i t y)) (M.H.core i) (Ω i) :=
        fun y hy => hΩt i t ht y (hVi_sub_Ui i (hcore_sub_Vi i hy))
      have hcont_rhs : ContinuousOn (fun y =>
          Af i d j (y, wi i t y) + ∑ m : Fin 2, ∑ j' : Fin M.H.dim,
            Bf i d j m j' (y, wi i t y) *
              fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m)) (M.H.core i) := by
        refine ((hAf_cd i d j).continuousOn.comp hcont_w hmaps).add
          (continuousOn_finset_sum _ fun m _ => continuousOn_finset_sum _ fun j' _ =>
            ((hBf_cd i d j m j').continuousOn.comp hcont_w hmaps).mul ?_)
        have hcd1 : ContDiffOn ℝ 1 (M.H.source (M.ξ t) i j') (coverFitSet M.H i) :=
          contDiffOn_source_fitSet M t i j'
        have hfd_cont : ContinuousOn
            (fun y => fderiv ℝ (M.H.source (M.ξ t) i j') y) (coverFitSet M.H i) := by
          have h1 := hcd1.continuousOn_fderivWithin (isOpen_coverFitSet M.H i).uniqueDiffOn le_rfl
          exact h1.congr fun y hy => (fderivWithin_of_isOpen (isOpen_coverFitSet M.H i) hy).symm
        exact ((ContinuousLinearMap.apply ℝ ℝ (planeDir m)).continuous.comp_continuousOn hfd_cont).mono
          ((hcore_sub_Vi i).trans ((hVi_sub_Ui i).trans (subset_closure.trans (hUi_fit i).2)))
      exact hcont_rhs.congr fun y hy =>
        hformula i t (hR_sub ht) (hΩt i t ht) d j y (hVi_sub_Ui i (hcore_sub_Vi i hy))
  let F_dbar : M.U → M.Y := fun t =>
    if h : t ∈ R then (hmem_range t h).choose else 0
  have hF_eq : ∀ t ∈ R, M.η (F_dbar t) = rawDbar c t := fun t ht => by
    simp only [F_dbar, ht, ↓reduceDIte]
    exact (hmem_range t ht).choose_spec
  -- 6. Reflect `ContDiffOn ℝ r` along the closed linear embedding `M.Y →L[ℝ] ∀ d i j, ChartW`.
  let Z := Fin 2 → ∀ i : Fin M.H.count, Fin M.H.dim → ChartW (M.H.core i) j₀ pE
  have hv_sob : ∀ (v : M.Y) (d : Fin 2) (i : Fin M.H.count) (j : Fin M.H.dim),
      IsChartSobolev (M.H.core i) j₀ pE (M.H.target (M.η v) d i j) :=
    fun v d i j => (((M.target (M.η v)).1 ⟨v, rfl⟩).2 d i j).1
  let eLin : M.Y →ₗ[ℝ] Z :=
    { toFun := fun v d i j => toChartW (hv_sob v d i j)
      map_add' := fun v₁ v₂ => by
        funext d i j
        rw [Pi.add_apply, Pi.add_apply, Pi.add_apply,
          ← toChartW_add (M.H.isOpen i) hp (hv_sob v₁ d i j) (hv_sob v₂ d i j)
            (by simpa only [← target_add M v₁ v₂ d i j] using hv_sob (v₁ + v₂) d i j),
          toChartW_eq_iff]
        exact Eventually.of_forall (target_add M v₁ v₂ d i j)
      map_smul' := fun s v => by
        funext d i j
        change toChartW (hv_sob (s • v) d i j) = s • toChartW (hv_sob v d i j)
        rw [← toChartW_smul (M.H.isOpen i) hp s (hv_sob v d i j)
            (by simpa only [← target_smul M s v d i j] using hv_sob (s • v) d i j),
          toChartW_eq_iff]
        exact Eventually.of_forall (target_smul M s v d i j) }
  let e : M.Y →L[ℝ] Z := eLin.mkContinuous 1 fun v => by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro d
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro j
    change ‖toChartW (hv_sob v d i j)‖ ≤ ‖v‖
    rw [norm_toChartW (M.H.isOpen i) hp, M.tnorm v]
    have hnn : ∀ d' i' j', 0 ≤ chartSobolevNorm (M.H.core i') j₀ pE (M.H.target (M.η v) d' i' j') :=
      fun d' i' j' => ENNReal.toReal_nonneg
    calc chartSobolevNorm (M.H.core i) j₀ pE (M.H.target (M.η v) d i j)
        ≤ ∑ j' : Fin M.H.dim, chartSobolevNorm (M.H.core i) j₀ pE (M.H.target (M.η v) d i j') :=
          Finset.single_le_sum (fun j' _ => hnn d i j') (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin M.H.count, ∑ j' : Fin M.H.dim,
            chartSobolevNorm (M.H.core i') j₀ pE (M.H.target (M.η v) d i' j') :=
          Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hnn d i' j')
            (Finset.mem_univ i)
      _ ≤ ∑ d' : Fin 2, M.H.norm j₀ p (M.H.target (M.η v) d') :=
          Finset.single_le_sum (fun d' _ => Finset.sum_nonneg fun i' _ =>
            Finset.sum_nonneg fun j' _ => hnn d' i' j') (Finset.mem_univ d)
  have he_low : ∀ v : M.Y, ‖v‖ ≤ (2 * M.H.count * M.H.dim : ℝ) * ‖e v‖ := by
    intro v
    rw [M.tnorm v]
    have hle : ∀ d i j, chartSobolevNorm (M.H.core i) j₀ pE (M.H.target (M.η v) d i j) ≤ ‖e v‖ :=
      fun d i j => by
        rw [← norm_toChartW (M.H.isOpen i) hp (hv_sob v d i j)]
        exact ((norm_le_pi_norm (e v d i) j).trans (norm_le_pi_norm (e v d) i)).trans
          (norm_le_pi_norm (e v) d)
    calc ∑ d : Fin 2, M.H.norm j₀ p (M.H.target (M.η v) d)
        ≤ ∑ _d : Fin 2, ∑ _i : Fin M.H.count, ∑ _j : Fin M.H.dim, ‖e v‖ :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hle d i j
      _ = (2 * M.H.count * M.H.dim : ℝ) * ‖e v‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  have heF_cd : ContDiffOn ℝ r (e ∘ F_dbar) R := by
    have hG_pi : ContDiffOn ℝ r (fun t d i j => G i d j t) R :=
      contDiffOn_pi.2 fun d => contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => hG_cd i d j
    refine hG_pi.congr fun t ht => ?_
    funext d i j
    change toChartW (hv_sob (F_dbar t) d i j) = G i d j t
    apply chartW_ext_ae
    refine (AEEqFun.coeFn_mk _ _).trans ?_
    rw [hF_eq t ht]
    exact (hG_ae i d j t ht).symm
  have hF_cd : ContDiffOn ℝ r F_dbar R :=
    contDiffOn_of_closedLinearEmbedding (by positivity : (0 : ℝ) ≤ 2 * M.H.count * M.H.dim)
      he_low hR_open heF_cd
  exact ⟨R, hR_open, h0R, hR_sub, F_dbar, hF_cd, hF_eq⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.Basic
