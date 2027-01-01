import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.ChartFormula
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Basic

/-!
# `C¹` Lifting of `rawOp` into the Target Sobolev Banach Space `setup.M.Y`

Uses `exists_enlarged_source_bounds` (`CoverLift.lean`), `exists_local_rawOp_formula`
(`ChartFormula.lean`), `HighOrder.Pert.LocalNem.contDiffOn_localNem`, and
`HighOrder.Pert.contDiffOn_of_closedEmbedding` to prove that on an open neighborhood `B_sm ∋ 0`,
`rawOp fd mp (triv.b₀ w.1) w.2.1 w.2.2 ∈ Set.range setup.M.η` and the induced operator
`F_pde : BaseModel × M.U × M.E → M.Y` is `ContDiffOn ℝ 1 F_pde B_sm`.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal Topology BigOperators
open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart (localChartAnalysis)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde

section ChartSmoothness

/-- Finite index set flattening `BaseModel g m × (Fin r_pts → ℂ) × PlaneCoord × (Fin dW → ℝ)` into `κ → ℝ`. -/
inductive NemIdx (dB r_pts dW : ℕ) : Type
  | base (a : Fin dB) (c : Fin 2)
  | pts (k : Fin r_pts) (c : Fin 2)
  | coord (l : Fin 2)
  | sec (j : Fin dW)
  deriving DecidableEq

instance (dB r_pts dW : ℕ) : Fintype (NemIdx dB r_pts dW) :=
  Fintype.ofEquiv
    (((Fin dB × Fin 2) ⊕ (Fin r_pts × Fin 2)) ⊕ (Fin 2 ⊕ Fin dW))
    { toFun := fun
        | Sum.inl (Sum.inl (a, c)) => NemIdx.base a c
        | Sum.inl (Sum.inr (k, c)) => NemIdx.pts k c
        | Sum.inr (Sum.inl l) => NemIdx.coord l
        | Sum.inr (Sum.inr j) => NemIdx.sec j
      invFun := fun
        | NemIdx.base a c => Sum.inl (Sum.inl (a, c))
        | NemIdx.pts k c => Sum.inl (Sum.inr (k, c))
        | NemIdx.coord l => Sum.inr (Sum.inl l)
        | NemIdx.sec j => Sum.inr (Sum.inr j)
      left_inv := by rintro ((⟨_, _⟩ | ⟨_, _⟩) | (_ | _)) <;> rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }

/-- Continuous `ℝ`-linear equivalence flattening the chart formula domain into `NemIdx → ℝ`. -/
def domEquiv (dB r_pts dW : ℕ) :
    ((Fin dB → ℂ) × (Fin r_pts → ℂ) × PlaneCoord × (Fin dW → ℝ)) ≃L[ℝ]
      (NemIdx dB r_pts dW → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => fun
        | NemIdx.base a c => if c = 0 then (q.1 a).re else (q.1 a).im
        | NemIdx.pts k c => if c = 0 then (q.2.1 k).re else (q.2.1 k).im
        | NemIdx.coord l => q.2.2.1 l
        | NemIdx.sec j => q.2.2.2 j
      invFun := fun v =>
        (fun a => ⟨v (NemIdx.base a 0), v (NemIdx.base a 1)⟩,
         fun k => ⟨v (NemIdx.pts k 0), v (NemIdx.pts k 1)⟩,
         fun l => v (NemIdx.coord l),
         fun j => v (NemIdx.sec j))
      map_add' := fun q₁ q₂ => by
        ext idx; cases idx with
        | base a c => dsimp only; split_ifs with hc <;> simp [hc]
        | pts k c => dsimp only; split_ifs with hc <;> simp [hc]
        | coord l => rfl
        | sec j => rfl
      map_smul' := fun r q => by
        ext idx; cases idx with
        | base a c => dsimp only; split_ifs with hc <;> simp [hc]
        | pts k c => dsimp only; split_ifs with hc <;> simp [hc]
        | coord l => rfl
        | sec j => rfl
      left_inv := fun ⟨b, p, y, w⟩ => by
        refine Prod.ext (funext fun a => Complex.ext rfl rfl)
          (Prod.ext (funext fun k => Complex.ext rfl rfl) (Prod.ext rfl rfl))
      right_inv := fun v => by
        ext idx; cases idx with
        | base a c => fin_cases c <;> rfl
        | pts k c => fin_cases c <;> rfl
        | coord l => rfl
        | sec j => rfl }

/-- Constant function `1` as an element of `ChartW U hU j₀ pE hp` for relatively compact `U ⊂⊂ W`. -/
private def oneChartW {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W)
    (hUW : IsChartRelCompact U W) {j₀ : ℕ} {pE : ℝ≥0∞} {hp : IsSobolevExponent pE} :
    ChartW U hU j₀ pE hp :=
  ChartW.ofFun (fun _ => (1 : ℝ)) ⟨_, ChartW.hasChartWeakJet_of_contDiffOn hU hW hUW contDiffOn_const⟩

/-- Coordinate function `y ↦ y l` as an element of `ChartW U hU j₀ pE hp`. -/
private def coordChartW {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W)
    (hUW : IsChartRelCompact U W) {j₀ : ℕ} {pE : ℝ≥0∞} {hp : IsSobolevExponent pE} (l : Fin 2) :
    ChartW U hU j₀ pE hp :=
  ChartW.ofFun (fun y : PlaneCoord => y l)
    ⟨_, ChartW.hasChartWeakJet_of_contDiffOn hU hW hUW
      (EuclideanSpace.proj l : PlaneCoord →L[ℝ] ℝ).contDiff.contDiffOn⟩

private lemma rep_const_smul {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W)
    (hUW : IsChartRelCompact U W) {j₀ : ℕ} {pE : ℝ≥0∞} {hp : IsSobolevExponent pE}
    (hk : ChartSobolevPointwiseCondition j₀ 0 pE) (r : ℝ) {y : PlaneCoord} (hy : y ∈ U) :
    rep hk (r • oneChartW hU hW hUW (j₀ := j₀) (pE := pE) (hp := hp)) y = r := by
  rw [rep_smul hk r _ hy, oneChartW, rep_ofFun hk continuousOn_const _ hy, mul_one]

private lemma rep_coordChartW {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W)
    (hUW : IsChartRelCompact U W) {j₀ : ℕ} {pE : ℝ≥0∞} {hp : IsSobolevExponent pE}
    (hk : ChartSobolevPointwiseCondition j₀ 0 pE) (l : Fin 2) {y : PlaneCoord} (hy : y ∈ U) :
    rep hk (coordChartW hU hW hUW (j₀ := j₀) (pE := pE) (hp := hp) l) y = y l := by
  exact rep_ofFun hk (EuclideanSpace.proj l : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn _ hy

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}

private lemma rep_finset_sum {U : Set PlaneCoord} {hU : IsOpen U} {j₀ : ℕ} {pE : ℝ≥0∞}
    {hp : IsSobolevExponent pE} (hk : ChartSobolevPointwiseCondition j₀ 0 pE)
    {κ : Type*} (s : Finset κ) (f : κ → ChartW U hU j₀ pE hp) {y : PlaneCoord} (hy : y ∈ U) :
    rep hk (∑ a ∈ s, f a) y = ∑ a ∈ s, rep hk (f a) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rep_zero hk hy]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rep_add hk _ _ hy, ih]

private lemma model_target_pointwise :
    ChartSobolevPointwiseCondition (setup.k - 1) 0 (ENNReal.ofReal setup.p) := by
  have hord := setup.M.order
  have hp0 : 0 ≤ setup.p := by linarith [hord.1]
  have hk1 : 1 ≤ setup.k := by
    by_contra hlt
    have hk0 : setup.k = 0 := by omega
    have h2 := hord.2
    rw [hk0] at h2
    simp at h2
    nlinarith [hord.1]
  unfold ChartSobolevPointwiseCondition
  rw [ENNReal.toReal_ofReal hp0, Nat.cast_zero, sub_zero, Nat.cast_sub hk1, Nat.cast_one]
  simpa [evaluationOrder] using hord.2

private lemma model_target_add (v₁ v₂ : setup.M.Y) (l : Fin 2) (i : Fin setup.M.H.count)
    (j : Fin setup.M.H.dim) (y : PlaneCoord) :
    setup.M.H.target (setup.M.η (v₁ + v₂)) l i j y =
      setup.M.H.target (setup.M.η v₁) l i j y + setup.M.H.target (setup.M.η v₂) l i j y := by
  unfold Cover.target Cover.components
  simp only [map_add, Pi.add_apply]

private lemma model_target_smul (s : ℝ) (v : setup.M.Y) (l : Fin 2) (i : Fin setup.M.H.count)
    (j : Fin setup.M.H.dim) (y : PlaneCoord) :
    setup.M.H.target (setup.M.η (s • v)) l i j y =
      s * setup.M.H.target (setup.M.η v) l i j y := by
  unfold Cover.target Cover.components
  simp only [_root_.map_smul, Pi.smul_apply, smul_eq_mul]

/-- The finite product of `ChartW` spaces over all target chart cores `M.H.core i`. -/
private abbrev TargetChartProd (setup : SmoothSliceSetup x) :=
  Fin 2 → ∀ i : Fin setup.M.H.count, Fin setup.M.H.dim →
    ChartW (setup.M.H.core i) (setup.M.H.isOpen i) (setup.k - 1)
      (ENNReal.ofReal setup.p) (Coords.sobolevExponent setup.M)

/-- Closed linear embedding of `setup.M.Y` into `TargetChartProd setup`. -/
private def targetEmbed (setup : SmoothSliceSetup x) :
    setup.M.Y →L[ℝ] TargetChartProd setup :=
  let M := setup.M
  let hp := Coords.sobolevExponent M
  let hsob : ∀ (w : M.Y) (l : Fin 2) (i : Fin M.H.count) (j : Fin M.H.dim),
      IsChartSobolev (M.H.core i) (setup.k - 1) (ENNReal.ofReal setup.p)
        (M.H.target (M.η w) l i j) := fun w l i j =>
    (((M.target (M.η w)).1 ⟨w, rfl⟩).2 l i j).1
  let toFun : M.Y → TargetChartProd setup := fun w l i j =>
    ChartW.ofFun (hU := M.H.isOpen i) (hp := hp) (M.H.target (M.η w) l i j) (hsob w l i j)
  let L : M.Y →ₗ[ℝ] TargetChartProd setup :=
    { toFun := toFun
      map_add' := fun w₁ w₂ => by
        funext l i j
        apply ChartW.ext
        apply AEEqFun.ext
        filter_upwards [ChartW.coeFn_ofFun _ (hsob (w₁ + w₂) l i j),
          ChartW.coeFn_ofFun _ (hsob w₁ l i j),
          ChartW.coeFn_ofFun _ (hsob w₂ l i j),
          AEEqFun.coeFn_add (toFun w₁ l i j).val (toFun w₂ l i j).val] with
          y hy12 hy1 hy2 hadd
        change (toFun (w₁ + w₂) l i j).val y = ((toFun w₁ l i j).val + (toFun w₂ l i j).val) y
        rw [hy12, hadd, Pi.add_apply, hy1, hy2, model_target_add]
      map_smul' := fun r w => by
        funext l i j
        apply ChartW.ext
        apply AEEqFun.ext
        filter_upwards [ChartW.coeFn_ofFun _ (hsob (r • w) l i j),
          ChartW.coeFn_ofFun _ (hsob w l i j),
          AEEqFun.coeFn_smul r (toFun w l i j).val] with y hyrw hyw hsmul
        change (toFun (r • w) l i j).val y = (r • (toFun w l i j).val) y
        rw [hyrw, hsmul, Pi.smul_apply, smul_eq_mul, hyw, model_target_smul] }
  L.mkContinuous 1 fun w => by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg w)]
    intro l
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
    intro j
    have htnorm : ‖w‖ = ∑ l' : Fin 2, ∑ i' : Fin M.H.count, ∑ j' : Fin M.H.dim,
        ‖toFun w l' i' j'‖ := by
      rw [M.tnorm w]
      refine Finset.sum_congr rfl fun l' _ => ?_
      unfold Cover.norm
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
        (ChartW.norm_ofFun (hU := M.H.isOpen i') (hp := hp) _ (hsob w l' i' j')).symm
    rw [htnorm]
    calc ‖L w l i j‖ = ‖toFun w l i j‖ := rfl
      _ ≤ ∑ j' : Fin M.H.dim, ‖toFun w l i j'‖ :=
          Finset.single_le_sum (fun j' _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin M.H.count, ∑ j' : Fin M.H.dim, ‖toFun w l i' j'‖ :=
          Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => norm_nonneg _)
            (Finset.mem_univ i)
      _ ≤ ∑ l' : Fin 2, ∑ i' : Fin M.H.count, ∑ j' : Fin M.H.dim, ‖toFun w l' i' j'‖ :=
          Finset.single_le_sum (fun l' _ => Finset.sum_nonneg fun i' _ =>
            Finset.sum_nonneg fun j' _ => norm_nonneg _) (Finset.mem_univ l)

private lemma targetEmbed_norm_lower (setup : SmoothSliceSetup x) :
    let c_low : ℝ := ((2 * setup.M.H.count * setup.M.H.dim : ℝ) + 1)⁻¹
    0 < c_low ∧ ∀ w : setup.M.Y, c_low * ‖w‖ ≤ ‖targetEmbed setup w‖ := by
  intro c_low
  let M := setup.M
  let hp := Coords.sobolevExponent M
  have hpos : (0 : ℝ) < (2 * M.H.count * M.H.dim : ℝ) + 1 := by positivity
  refine ⟨inv_pos.mpr hpos, fun w => ?_⟩
  have hle : ‖w‖ ≤ ((2 * M.H.count * M.H.dim : ℝ) + 1) * ‖targetEmbed setup w‖ := by
    have htnorm : ‖w‖ = ∑ l' : Fin 2, ∑ i' : Fin M.H.count, ∑ j' : Fin M.H.dim,
        ‖targetEmbed setup w l' i' j'‖ := by
      rw [M.tnorm w]
      refine Finset.sum_congr rfl fun l' _ => ?_
      unfold Cover.norm
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
        (ChartW.norm_ofFun (hU := M.H.isOpen i') (hp := hp) _
          (((M.target (M.η w)).1 ⟨w, rfl⟩).2 l' i' j').1).symm
    rw [htnorm]
    have hterm : ∀ l' i' j', ‖targetEmbed setup w l' i' j'‖ ≤ ‖targetEmbed setup w‖ :=
      fun l' i' j' =>
        (norm_le_pi_norm (targetEmbed setup w l' i') j').trans
          ((norm_le_pi_norm (targetEmbed setup w l') i').trans
            (norm_le_pi_norm (targetEmbed setup w) l'))
    calc ∑ l' : Fin 2, ∑ i' : Fin M.H.count, ∑ j' : Fin M.H.dim, ‖targetEmbed setup w l' i' j'‖
        ≤ ∑ _l' : Fin 2, ∑ _i' : Fin M.H.count, ∑ _j' : Fin M.H.dim, ‖targetEmbed setup w‖ :=
          Finset.sum_le_sum fun l' _ => Finset.sum_le_sum fun i' _ =>
            Finset.sum_le_sum fun j' _ => hterm l' i' j'
      _ = (2 * M.H.count * M.H.dim : ℝ) * ‖targetEmbed setup w‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((2 * M.H.count * M.H.dim : ℝ) + 1) * ‖targetEmbed setup w‖ := by
          nlinarith [norm_nonneg (targetEmbed setup w)]
  rw [show c_low = ((2 * M.H.count * M.H.dim : ℝ) + 1)⁻¹ from rfl, inv_mul_le_iff₀ hpos]
  exact hle

set_option maxHeartbeats 1600000 in
/-- Main `C¹` lifting theorem: on an open neighborhood `B_sm ∋ 0`, `rawOp` lands in `Set.range setup.M.η`
and defines a `ContDiffOn ℝ 1` map `F_pde : BaseModel × M.U × M.E → M.Y`. -/
theorem exists_contDiffOn_F_pde (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T) :
    ∃ (B_sm : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E))
      (F_pde : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E → setup.M.Y),
      IsOpen B_sm ∧
      (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_sm ∧
      (∀ w ∈ B_sm, w.1 ∈ fd.Ω₀ ∧ triv.b₀ w.1 ∈ mp.V_B_pts ∧ w.2.1 ∈ mp.U_pts) ∧
      ContDiffOn ℝ 1 F_pde B_sm ∧
      ∀ w ∈ B_sm, setup.M.η (F_pde w) = rawOp fd mp (triv.b₀ w.1) w.2.1 w.2.2 := by
  classical
  let m := n + setup.S.stab.ℓ
  let dB := 3 * g + m - 3
  let EB := BaseModel g m
  haveI : IsManifold 𝓘(ℝ, EB) ∞ setup.S.P.B := isManifold_real_of_complex
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ setup.a.val.domain.curve.N := setup.a.val.domain.curve.surface.smooth
  let M := setup.M
  let r_pts := ∑ k, (α k).r
  let dE := Module.finrank ℝ M.E
  let bE := Module.finBasis ℝ M.E
  let j₀ := setup.k - 1
  let pE := ENNReal.ofReal setup.p
  have hp : IsSobolevExponent pE := Coords.sobolevExponent M
  have hk0 : ChartSobolevPointwiseCondition j₀ 0 pE := model_target_pointwise (setup := setup)
  let eB := chartAt EB setup.S.s
  let eNk : Fin r_pts → PartialHomeomorph setup.a.val.domain.curve.N ℂ :=
    fun k => chartAt ℂ (mp.z_mov 0 k)
  obtain ⟨U_en, C_en, _, hU_open, hcoreU, hUfit, hU_bds⟩ := exists_enlarged_source_bounds M
  -- For each chart `i`, construct an open neighborhood `W_i ∋ 0` in `EB × M.U` and a `C¹` map
  -- `G_i : Fin 2 → Fin M.H.dim → (EB × M.U × M.E) → ChartW (M.H.core i) ...` matching `rawOp`.
  have hchart_step : ∀ i : Fin M.H.count,
      ∃ (Ω_t : Set EB) (U_u : Set M.U)
        (G_i : Fin 2 → Fin M.H.dim → (EB × M.U × M.E) →
          ChartW (M.H.core i) (M.H.isOpen i) j₀ pE hp),
        IsOpen Ω_t ∧ (0 : EB) ∈ Ω_t ∧ Ω_t ⊆ fd.Ω₀ ∧ (∀ t ∈ Ω_t, triv.b₀ t ∈ mp.V_B_pts) ∧
        IsOpen U_u ∧ (0 : M.U) ∈ U_u ∧ U_u ⊆ mp.U_pts ∧
        (∀ l j, ContDiffOn ℝ 1 (G_i l j) (Ω_t ×ˢ U_u ×ˢ Set.univ)) ∧
        ∀ w ∈ Ω_t ×ˢ U_u ×ˢ (Set.univ : Set M.E), ∀ l j, ∀ y ∈ M.H.core i,
          rep hk0 (G_i l j w) y =
            M.H.target (rawOp fd mp (triv.b₀ w.1) w.2.1 w.2.2) l i j y := by
    intro i
    -- Insert `M.H.core i ⊂⊂ V₁ ⊂⊂ U₀ ⊂⊂ U_en i`.
    obtain ⟨U₀, hU₀_open, hcoreU₀, hU₀U⟩ := exists_relCompact_between (hU_open i) (hcoreU i)
    obtain ⟨V₁, hV₁_open, hcoreV₁, hV₁U₀⟩ := exists_relCompact_between hU₀_open hcoreU₀
    obtain ⟨Bmul, hBmul⟩ := exists_mulCLM (hU := hV₁_open) (hp := hp) hk0 (M.H.isOpen i) hcoreV₁
    -- Get the `C^{1 + j₀ + 2}` local chart formula on `U₀ ⊂⊂ coverFitSet M.H i`.
    have hU₀fit : IsChartRelCompact U₀ (coverFitSet M.H i) :=
      ⟨hU₀U.1, hU₀U.2.trans (subset_closure.trans (hUfit i).2)⟩
    let N_ord : ℕ := 1 + j₀ + 2
    obtain ⟨rB, rP, ρ, Ω_q, A_dbar, B_dbar, P_pert, hrB, hrP, hρ, hΩ_q_open, hΩ_q_sub,
      _, _, hA_cd, hB_cd, hP_cd, hformula⟩ :=
      exists_local_rawOp_formula fd mp hπ_smooth i hU₀_open hU₀fit N_ord
    let Dom := EB × (Fin r_pts → ℂ) × PlaneCoord × (Fin M.H.dim → ℝ)
    let Ω_all : Set Dom :=
      ball (eB setup.S.s) rB ×ˢ (Set.pi Set.univ fun k => ball (eNk k (mp.z_mov 0 k)) rP) ×ˢ Ω_q
    have hΩ_all_open : IsOpen Ω_all :=
      isOpen_ball.prod ((isOpen_set_pi finite_univ fun _ _ => isOpen_ball).prod hΩ_q_open)
    let eqv := domEquiv dB r_pts M.H.dim
    let Ω_flat : Set (NemIdx dB r_pts M.H.dim → ℝ) := eqv.symm ⁻¹' Ω_all
    have hΩ_flat_open : IsOpen Ω_flat := hΩ_all_open.preimage eqv.symm.continuous
    -- Continuous linear maps `M.U →L[ℝ] ChartW (U_en i) ...` for `source` and its `fderiv`s.
    have hsec_add : ∀ u₁ u₂ j' y, M.H.source (M.ξ (u₁ + u₂)) i j' y =
        M.H.source (M.ξ u₁) i j' y + M.H.source (M.ξ u₂) i j' y := fun u₁ u₂ j' y => by
      unfold Cover.source Cover.components; simp only [map_add, Pi.add_apply]
    have hsec_smul : ∀ (r : ℝ) u j' y, M.H.source (M.ξ (r • u)) i j' y =
        r * M.H.source (M.ξ u) i j' y := fun r u j' y => by
      unfold Cover.source Cover.components; simp only [_root_.map_smul, Pi.smul_apply, smul_eq_mul]
    let secCLM : Fin M.H.dim → M.U →L[ℝ] ChartW (U_en i) (hU_open i) j₀ pE hp := fun j' =>
      LinearMap.mkContinuous
        { toFun := fun u => ChartW.ofFun (M.H.source (M.ξ u) i j') (hU_bds u i j').2.2.1
          map_add' := fun u₁ u₂ => by
            refine ext_rep hk0 fun y hy => ?_
            have hc1 : ContinuousOn (M.H.source (M.ξ u₁) i j') (U_en i) :=
              (contDiffOn_source_fitSet M u₁ i j').continuousOn.mono
                (subset_closure.trans (hUfit i).2)
            have hc2 : ContinuousOn (M.H.source (M.ξ u₂) i j') (U_en i) :=
              (contDiffOn_source_fitSet M u₂ i j').continuousOn.mono
                (subset_closure.trans (hUfit i).2)
            have hc12 : ContinuousOn (M.H.source (M.ξ (u₁ + u₂)) i j') (U_en i) :=
              (contDiffOn_source_fitSet M (u₁ + u₂) i j').continuousOn.mono
                (subset_closure.trans (hUfit i).2)
            rw [rep_ofFun hk0 hc12 _ hy, rep_add hk0 _ _ hy, rep_ofFun hk0 hc1 _ hy,
              rep_ofFun hk0 hc2 _ hy, hsec_add]
          map_smul' := fun r u => by
            refine ext_rep hk0 fun y hy => ?_
            simp only [RingHom.id_apply]
            have hc1 : ContinuousOn (M.H.source (M.ξ u) i j') (U_en i) :=
              (contDiffOn_source_fitSet M u i j').continuousOn.mono
                (subset_closure.trans (hUfit i).2)
            have hcr : ContinuousOn (M.H.source (M.ξ (r • u)) i j') (U_en i) :=
              (contDiffOn_source_fitSet M (r • u) i j').continuousOn.mono
                (subset_closure.trans (hUfit i).2)
            rw [rep_ofFun hk0 hcr _ hy, rep_smul hk0 r _ hy, rep_ofFun hk0 hc1 _ hy, hsec_smul] }
        C_en (fun u => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, ChartW.norm_ofFun]
          exact (hU_bds u i j').2.2.2.1)
    let dsecCLM : Fin 2 → Fin M.H.dim → M.U →L[ℝ] ChartW (U_en i) (hU_open i) j₀ pE hp := fun m' j' =>
      LinearMap.mkContinuous
        { toFun := fun u => ChartW.ofFun
            (fun y => fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m'))
            ((hU_bds u i j').2.2.2.2 m').1
          map_add' := fun u₁ u₂ => by
            refine ext_rep hk0 fun y hy => ?_
            have hcont : ∀ u, ContinuousOn (fun y => fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m'))
                (U_en i) := fun u =>
              (((contDiffOn_source_fitSet M u i j').fderiv_of_isOpen (isOpen_coverFitSet M.H i)
                (m := 0) (by norm_num)).clm_apply contDiffOn_const).continuousOn.mono
                (subset_closure.trans (hUfit i).2)
            rw [rep_ofFun hk0 (hcont (u₁ + u₂)) _ hy, rep_add hk0 _ _ hy,
              rep_ofFun hk0 (hcont u₁) _ hy, rep_ofFun hk0 (hcont u₂) _ hy]
            have hfd1 := ((contDiffOn_source_fitSet M u₁ i j').contDiffAt
              ((isOpen_coverFitSet M.H i).mem_nhds ((hUfit i).2 (subset_closure hy)))).differentiableAt le_rfl
            have hfd2 := ((contDiffOn_source_fitSet M u₂ i j').contDiffAt
              ((isOpen_coverFitSet M.H i).mem_nhds ((hUfit i).2 (subset_closure hy)))).differentiableAt le_rfl
            have hsum_fn : M.H.source (M.ξ (u₁ + u₂)) i j' =
                fun z => M.H.source (M.ξ u₁) i j' z + M.H.source (M.ξ u₂) i j' z :=
              funext (hsec_add u₁ u₂ j')
            dsimp only
            rw [hsum_fn, fderiv_add hfd1 hfd2]; rfl
          map_smul' := fun r u => by
            refine ext_rep hk0 fun y hy => ?_
            simp only [RingHom.id_apply]
            have hcont : ∀ u, ContinuousOn (fun y => fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m'))
                (U_en i) := fun u =>
              (((contDiffOn_source_fitSet M u i j').fderiv_of_isOpen (isOpen_coverFitSet M.H i)
                (m := 0) (by norm_num)).clm_apply contDiffOn_const).continuousOn.mono
                (subset_closure.trans (hUfit i).2)
            rw [rep_ofFun hk0 (hcont (r • u)) _ hy, rep_smul hk0 r _ hy, rep_ofFun hk0 (hcont u) _ hy]
            have hfd := ((contDiffOn_source_fitSet M u i j').contDiffAt
              ((isOpen_coverFitSet M.H i).mem_nhds ((hUfit i).2 (subset_closure hy)))).differentiableAt le_rfl
            have hsm_fn : M.H.source (M.ξ (r • u)) i j' =
                fun z => r • M.H.source (M.ξ u) i j' z :=
              funext (hsec_smul r u j')
            dsimp only
            rw [hsm_fn, fderiv_const_smul hfd]; rfl }
        C_en (fun u => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, ChartW.norm_ofFun]
          exact ((hU_bds u i j').2.2.2.2 m').2)
    -- Open base/section neighborhoods mapping into `ball (eB S.s) rB`, `ball (eNk k z₀) rP`, and `valSet`.
    let oneW := oneChartW (hU_open i) (isOpen_coverFitSet M.H i) (hUfit i) (j₀ := j₀) (pE := pE) (hp := hp)
    let xIn : EB × M.U → NemIdx dB r_pts M.H.dim → ChartW (U_en i) (hU_open i) j₀ pE hp :=
      fun p => fun
        | NemIdx.base a c =>
            (if c = 0 then (eB (triv.b₀ p.1) a).re else (eB (triv.b₀ p.1) a).im) • oneW
        | NemIdx.pts k c =>
            (if c = 0 then (eNk k (mp.z_mov p.2 k)).re else (eNk k (mp.z_mov p.2 k)).im) • oneW
        | NemIdx.coord l =>
            coordChartW (hU_open i) (isOpen_coverFitSet M.H i) (hUfit i) (j₀ := j₀) (pE := pE) (hp := hp) l
        | NemIdx.sec j' => secCLM j' p.2
    -- Shrink `Ω_t ⊆ fd.Ω₀` and `U_pts' ⊆ mp.U_pts` so `b₀ t ∈ mp.V_B_pts ∩ eB.source ∩ eB⁻¹(ball rB)`
    -- and `mp.z_mov u k ∈ (eNk k).source ∩ (eNk k)⁻¹(ball rP)`.
    let Ω_t : Set EB := fd.Ω₀ ∩ triv.b₀ ⁻¹' (mp.V_B_pts ∩ (eB.source ∩ eB ⁻¹' ball (eB setup.S.s) rB))
    have hΩ_t_open : IsOpen Ω_t :=
      (triv.contMDiffOn_b₀.continuousOn.mono fd.Ω₀_sub).isOpen_inter_preimage fd.isOpen_Ω₀
        (mp.isOpen_V_B_pts.inter (eB.continuousOn_toFun.isOpen_inter_preimage eB.open_source isOpen_ball))
    have h0_Ω_t : (0 : EB) ∈ Ω_t :=
      ⟨fd.zero_mem_Ω₀, by
        show triv.b₀ 0 ∈ mp.V_B_pts ∧ triv.b₀ 0 ∈ eB.source ∧ eB (triv.b₀ 0) ∈ ball (eB setup.S.s) rB
        rw [triv.b₀_zero]
        exact ⟨mp.s_mem_V_B_pts, mem_chart_source EB setup.S.s, mem_ball_self hrB⟩⟩
    let U_pts' : Set M.U :=
      mp.U_pts ∩ ⋂ k : Fin r_pts,
        (mp.U_pts ∩ (fun u => mp.z_mov u k) ⁻¹'
          ((eNk k).source ∩ (eNk k) ⁻¹' ball (eNk k (mp.z_mov 0 k)) rP))
    have hU_pts'_open : IsOpen U_pts' :=
      mp.isOpen_U_pts.inter (isOpen_iInter_of_finite fun k =>
        (mp.z_mov_contMDiffOn k).continuousOn.isOpen_inter_preimage mp.isOpen_U_pts
          ((eNk k).continuousOn_toFun.isOpen_inter_preimage (eNk k).open_source isOpen_ball))
    have h0_U_pts' : (0 : M.U) ∈ U_pts' :=
      ⟨mp.zero_mem_U_pts, mem_iInter.mpr fun k =>
        ⟨mp.zero_mem_U_pts, mem_chart_source ℂ (mp.z_mov 0 k), mem_ball_self hrP⟩⟩
    have hxIn_cd : ContDiffOn ℝ 1 xIn (Ω_t ×ˢ U_pts') := by
      rw [contDiffOn_pi]
      intro idx
      cases idx with
      | base a c =>
        have hb_cd : ContDiffOn ℝ 1 (fun t : EB => eB (triv.b₀ t)) Ω_t := by
          have h1 : ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EB) 1 (fun t => eB (triv.b₀ t)) Ω_t :=
            (contMDiffOn_chart (I := 𝓘(ℝ, EB)) (x := setup.S.s) (n := ∞) |>.of_le (mod_cast le_top)).comp
              (triv.contMDiffOn_b₀.mono fun _ ht => fd.Ω₀_sub ht.1) (fun _ ht => ht.2.2.1)
          exact contMDiffOn_iff_contDiffOn.1 h1
        have hcoord : ContDiffOn ℝ 1
            (fun p : EB × M.U => if c = 0 then (eB (triv.b₀ p.1) a).re else (eB (triv.b₀ p.1) a).im)
            (Ω_t ×ˢ U_pts') := by
          have hpa : ContDiffOn ℝ 1 (fun p : EB × M.U => eB (triv.b₀ p.1) a) (Ω_t ×ˢ U_pts') :=
            (ContinuousLinearMap.proj (R := ℝ) a).contDiff.comp_contDiffOn
              (hb_cd.comp contDiffOn_fst fun _ h => h.1)
          split_ifs
          · exact Complex.reCLM.contDiff.comp_contDiffOn hpa
          · exact Complex.imCLM.contDiff.comp_contDiffOn hpa
        exact hcoord.smul contDiffOn_const
      | pts k c =>
        have hz_cd : ContDiffOn ℝ 1 (fun u : M.U => eNk k (mp.z_mov u k)) U_pts' := by
          have h1 : ContMDiffOn 𝓘(ℝ, M.U) 𝓘(ℝ, ℂ) 1 (fun u => eNk k (mp.z_mov u k)) U_pts' :=
            (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := mp.z_mov 0 k) (n := ∞) |>.of_le (mod_cast le_top)).comp
              ((mp.z_mov_contMDiffOn k).mono fun _ hu => hu.1)
              (fun _ hu => (mem_iInter.mp hu.2 k).2.1)
          exact contMDiffOn_iff_contDiffOn.1 h1
        have hcoord : ContDiffOn ℝ 1
            (fun p : EB × M.U => if c = 0 then (eNk k (mp.z_mov p.2 k)).re else (eNk k (mp.z_mov p.2 k)).im)
            (Ω_t ×ˢ U_pts') := by
          have hpk : ContDiffOn ℝ 1 (fun p : EB × M.U => eNk k (mp.z_mov p.2 k)) (Ω_t ×ˢ U_pts') :=
            hz_cd.comp contDiffOn_snd fun _ h => h.2
          split_ifs
          · exact Complex.reCLM.contDiff.comp_contDiffOn hpk
          · exact Complex.imCLM.contDiff.comp_contDiffOn hpk
        exact hcoord.smul contDiffOn_const
      | coord l => exact contDiffOn_const
      | sec j' => exact (secCLM j').contDiff.comp_contDiffOn contDiffOn_snd
    -- At `(0, 0)`, `xIn (0, 0) ∈ valSet hk0 U₀ Ω_flat`!
    have hxIn_0 : xIn (0, 0) ∈ valSet (U := U_en i) (hU := hU_open i) (hp := hp) hk0 U₀ Ω_flat := by
      intro y hy
      have hyU : y ∈ U_en i := hU₀U.2 hy
      have heqv : eqv.symm (fun c => rep hk0 (xIn (0, 0) c) y) =
          (eB setup.S.s, fun k => eNk k (mp.z_mov 0 k), y, (0 : Fin M.H.dim → ℝ)) := by
        apply eqv.injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        ext idx
        cases idx with
        | base a c =>
          rw [rep_const_smul (hU_open i) (isOpen_coverFitSet M.H i) (hUfit i) hk0 _ hyU, triv.b₀_zero]
          rfl
        | pts k c =>
          rw [rep_const_smul (hU_open i) (isOpen_coverFitSet M.H i) (hUfit i) hk0 _ hyU]
          rfl
        | coord l =>
          rw [rep_coordChartW (hU_open i) (isOpen_coverFitSet M.H i) (hUfit i) hk0 l hyU]
          rfl
        | sec j' =>
          change rep hk0 (secCLM j' 0) y = 0
          rw [map_zero, rep_zero hk0 hyU]
      show eqv.symm (fun c => rep hk0 (xIn (0, 0) c) y) ∈ Ω_all
      rw [heqv]
      exact ⟨mem_ball_self hrB, fun k _ => mem_ball_self hrP,
        hΩ_q_sub ⟨hy, mem_closedBall_self hρ.le⟩⟩
    have hval_open := isOpen_valSet (U := U_en i) (hU := hU_open i) (hp := hp) hk0 hU₀_open hU₀U hΩ_flat_open
    have hpre_nhds : (Ω_t ×ˢ U_pts') ∩ xIn ⁻¹' valSet (U := U_en i) (hU := hU_open i) (hp := hp) hk0 U₀ Ω_flat ∈
        𝓝 ((0 : EB), (0 : M.U)) :=
      (hxIn_cd.continuousOn.isOpen_inter_preimage (hΩ_t_open.prod hU_pts'_open) hval_open).mem_nhds
        ⟨⟨h0_Ω_t, h0_U_pts'⟩, hxIn_0⟩
    rw [nhds_prod_eq] at hpre_nhds
    obtain ⟨Ω_t1, hΩt1_nhds, U_u1, hUu1_nhds, hprod1⟩ := Filter.mem_prod_iff.mp hpre_nhds
    obtain ⟨Ω_t', hΩt'_sub, hΩt'_open, h0_Ωt'⟩ := _root_.mem_nhds_iff.mp hΩt1_nhds
    obtain ⟨U_u', hUu'_sub, hUu'_open, h0_Uu'⟩ := _root_.mem_nhds_iff.mp hUu1_nhds
    let resV₁ : ChartW (U_en i) (hU_open i) j₀ pE hp →L[ℝ] ChartW V₁ hV₁_open j₀ pE hp :=
      ChartW.restrictCLM hV₁_open ((subset_closure.trans hV₁U₀.2).trans (subset_closure.trans hU₀U.2))
    let resCore : ChartW V₁ hV₁_open j₀ pE hp →L[ℝ] ChartW (M.H.core i) (M.H.isOpen i) j₀ pE hp :=
      ChartW.restrictCLM (M.H.isOpen i) (subset_closure.trans hcoreV₁.2)
    let G_i : Fin 2 → Fin M.H.dim → (EB × M.U × M.E) →
        ChartW (M.H.core i) (M.H.isOpen i) j₀ pE hp := fun l j w =>
      resCore (localNem hk0 hV₁_open (A_dbar l j ∘ eqv.symm) (xIn (w.1, w.2.1))) +
      (∑ m' : Fin 2, ∑ j' : Fin M.H.dim,
        Bmul (localNem hk0 hV₁_open (B_dbar l j m' j' ∘ eqv.symm) (xIn (w.1, w.2.1)))
          (resV₁ (dsecCLM m' j' w.2.1))) +
      ∑ a_idx : Fin dE,
        (bE.repr (M.coeff.symm setup.a.val.param + w.2.2) a_idx) •
          resCore (localNem hk0 hV₁_open (P_pert a_idx l j ∘ eqv.symm) (xIn (w.1, w.2.1)))
    have hΩt'_sub_t : Ω_t' ⊆ Ω_t := fun t ht => (hprod1 (mk_mem_prod (hΩt'_sub ht) (hUu'_sub h0_Uu'))).1.1
    have hUu'_sub_u : U_u' ⊆ U_pts' := fun u hu => (hprod1 (mk_mem_prod (hΩt'_sub h0_Ωt') (hUu'_sub hu))).1.2
    have hpair_val : MapsTo (fun w : EB × M.U × M.E => xIn (w.1, w.2.1))
        (Ω_t' ×ˢ U_u' ×ˢ Set.univ) (valSet (U := U_en i) (hU := hU_open i) (hp := hp) hk0 U₀ Ω_flat) :=
      fun w hw => (hprod1 (mk_mem_prod (hΩt'_sub hw.1) (hUu'_sub hw.2.1))).2
    have hxIn_w_cd : ContDiffOn ℝ 1 (fun w : EB × M.U × M.E => xIn (w.1, w.2.1))
        (Ω_t' ×ˢ U_u' ×ˢ Set.univ) :=
      hxIn_cd.comp (contDiffOn_fst.prod (contDiff_fst.comp contDiff_snd).contDiffOn)
        fun w hw => ⟨hΩt'_sub_t hw.1, hUu'_sub_u hw.2.1⟩
    have hnem_cd : ∀ (Φ : Dom → ℝ), ContDiffOn ℝ (N_ord : WithTop ℕ∞) Φ Ω_all →
        ContDiffOn ℝ 1 (fun w : EB × M.U × M.E =>
          localNem (U := U_en i) (hU := hU_open i) (hp := hp) hk0 hV₁_open (Φ ∘ eqv.symm)
            (xIn (w.1, w.2.1))) (Ω_t' ×ˢ U_u' ×ˢ Set.univ) := fun Φ hΦ => by
      have hΦ' : ContDiffOn ℝ ((1 + j₀ + 2 : ℕ) : WithTop ℕ∞) (Φ ∘ eqv.symm) Ω_flat :=
        hΦ.comp eqv.symm.contDiff.contDiffOn (mapsTo_preimage _ _)
      exact (contDiffOn_localNem hk0 hU₀_open hU₀U hΩ_flat_open 1 V₁ hV₁_open hV₁U₀
        (Φ ∘ eqv.symm) hΦ').comp hxIn_w_cd hpair_val
    have hG_cd : ∀ l j, ContDiffOn ℝ 1 (G_i l j) (Ω_t' ×ˢ U_u' ×ˢ Set.univ) := fun l j => by
      refine ((resCore.contDiff.comp_contDiffOn (hnem_cd _ (hA_cd l j))).add
        (ContDiffOn.sum fun m' _ => ContDiffOn.sum fun j' _ => ?_)).add
        (ContDiffOn.sum fun a_idx _ => ?_)
      · exact (Bmul.contDiff.comp_contDiffOn (hnem_cd _ (hB_cd l j m' j'))).clm_apply
          ((resV₁.comp (dsecCLM m' j')).contDiff.comp_contDiffOn
            (contDiff_fst.comp contDiff_snd).contDiffOn)
      · have haff : ContDiffOn ℝ 1
            (fun w : EB × M.U × M.E => bE.repr (M.coeff.symm setup.a.val.param + w.2.2) a_idx)
            (Ω_t' ×ˢ U_u' ×ˢ Set.univ) :=
          ((bE.coord a_idx).toContinuousLinearMap.contDiff.comp
            (contDiff_const.add (contDiff_snd.comp contDiff_snd))).contDiffOn
        exact haff.smul (resCore.contDiff.comp_contDiffOn (hnem_cd _ (hP_cd a_idx l j)))
    refine ⟨Ω_t', U_u', G_i, hΩt'_open, h0_Ωt', fun t ht => (hΩt'_sub_t ht).1,
      fun t ht => (hΩt'_sub_t ht).2.1, hUu'_open, h0_Uu', fun u hu => (hUu'_sub_u hu).1, hG_cd, ?_⟩
    intro w hw l j y hy_core
    have ht_Ω : w.1 ∈ Ω_t := hΩt'_sub_t hw.1
    have hu_pts : w.2.1 ∈ U_pts' := hUu'_sub_u hw.2.1
    have hval_w := hpair_val hw
    have heqv_w : ∀ z ∈ U_en i,
        eqv.symm (fun c => rep hk0 (xIn (w.1, w.2.1) c) z) =
          (eB (triv.b₀ w.1), fun k => eNk k (mp.z_mov w.2.1 k), z,
            fun j' => M.H.source (M.ξ w.2.1) i j' z) := fun z hz => by
      apply eqv.injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      ext idx
      cases idx with
      | base a c =>
        rw [rep_const_smul (hU_open i) (isOpen_coverFitSet M.H i) (hUfit i) hk0 _ hz]
        rfl
      | pts k c =>
        rw [rep_const_smul (hU_open i) (isOpen_coverFitSet M.H i) (hUfit i) hk0 _ hz]
        rfl
      | coord l' =>
        rw [rep_coordChartW (hU_open i) (isOpen_coverFitSet M.H i) (hUfit i) hk0 l' hz]
        rfl
      | sec j' =>
        change rep hk0 (secCLM j' w.2.1) z = M.H.source (M.ξ w.2.1) i j' z
        have hc : ContinuousOn (M.H.source (M.ξ w.2.1) i j') (U_en i) :=
          (contDiffOn_source_fitSet M w.2.1 i j').continuousOn.mono
            (subset_closure.trans (hUfit i).2)
        exact rep_ofFun hk0 hc (hU_bds w.2.1 i j').2.2.1 hz
    have hu_Ω : ∀ z ∈ U₀, (z, fun j' => M.H.source (M.ξ w.2.1) i j' z) ∈ Ω_q := fun z hz => by
      have hz_cl : z ∈ closure U₀ := subset_closure hz
      have hz_en : z ∈ U_en i := hU₀U.2 hz_cl
      have hmem : eqv.symm (fun c => rep hk0 (xIn (w.1, w.2.1) c) z) ∈ Ω_all := hval_w z hz_cl
      rw [heqv_w z hz_en] at hmem
      exact hmem.2.2
    have hy_V₁ : y ∈ V₁ := hcoreV₁.2 (subset_closure hy_core)
    have hy_U₀ : y ∈ U₀ := hV₁U₀.2 (subset_closure hy_V₁)
    have hy_en : y ∈ U_en i := hU₀U.2 (subset_closure hy_U₀)
    have hrep_nem : ∀ (Φ : Dom → ℝ), ContDiffOn ℝ (N_ord : WithTop ℕ∞) Φ Ω_all →
        rep hk0 (localNem (U := U_en i) (hU := hU_open i) (hp := hp) hk0 hV₁_open (Φ ∘ eqv.symm)
          (xIn (w.1, w.2.1))) y =
          Φ (eB (triv.b₀ w.1), fun k => eNk k (mp.z_mov w.2.1 k), y,
            fun j' => M.H.source (M.ξ w.2.1) i j' y) := fun Φ hΦ => by
      have hΦ' : ContDiffOn ℝ ((1 + j₀ + 2 : ℕ) : WithTop ℕ∞) (Φ ∘ eqv.symm) Ω_flat :=
        hΦ.comp eqv.symm.contDiff.contDiffOn (mapsTo_preimage _ _)
      have h1 := rep_localNem (hk := hk0) hU₀_open hU₀U hV₁_open hV₁U₀ hΩ_flat_open
        (hΦ'.of_le (by norm_cast; omega)) hval_w hy_V₁
      simpa only [Function.comp_apply, heqv_w y hy_en] using h1
    have hrep_resCore : ∀ f : ChartW V₁ hV₁_open j₀ pE hp,
        rep hk0 (resCore f) y = rep hk0 f y := fun f =>
      rep_restrictCLM hk0 (M.H.isOpen i) (subset_closure.trans hcoreV₁.2) f hy_core
    have hrep_resV₁ : ∀ f : ChartW (U_en i) (hU_open i) j₀ pE hp,
        rep hk0 (resV₁ f) y = rep hk0 f y := fun f =>
      rep_restrictCLM hk0 hV₁_open
        ((subset_closure.trans hV₁U₀.2).trans (subset_closure.trans hU₀U.2)) f hy_V₁
    have hrep_dsec : ∀ m' j', rep hk0 (dsecCLM m' j' w.2.1) y =
        fderiv ℝ (M.H.source (M.ξ w.2.1) i j') y (planeDir m') := fun m' j' => by
      have hcont : ContinuousOn (fun z => fderiv ℝ (M.H.source (M.ξ w.2.1) i j') z (planeDir m'))
          (U_en i) :=
        (((contDiffOn_source_fitSet M w.2.1 i j').fderiv_of_isOpen (isOpen_coverFitSet M.H i)
          (m := 0) (by norm_num)).clm_apply contDiffOn_const).continuousOn.mono
          (subset_closure.trans (hUfit i).2)
      exact rep_ofFun hk0 hcont ((hU_bds w.2.1 i j').2.2.2.2 m').1 hy_en
    -- Expand `rep hk0 (G_i l j w) y` and match `hformula`.
    rw [rep_add hk0 _ _ hy_core, rep_add hk0 _ _ hy_core,
      rep_finset_sum hk0 _ _ hy_core, rep_finset_sum hk0 _ _ hy_core]
    have h1 : rep hk0 (resCore (localNem hk0 hV₁_open (A_dbar l j ∘ eqv.symm) (xIn (w.1, w.2.1)))) y =
        A_dbar l j (eB (triv.b₀ w.1), fun k => eNk k (mp.z_mov w.2.1 k), y,
          fun j' => M.H.source (M.ξ w.2.1) i j' y) := by
      rw [hrep_resCore, hrep_nem _ (hA_cd l j)]
    have h2 : (∑ m' : Fin 2, rep hk0 (∑ j' : Fin M.H.dim,
          Bmul (localNem hk0 hV₁_open (B_dbar l j m' j' ∘ eqv.symm) (xIn (w.1, w.2.1)))
            (resV₁ (dsecCLM m' j' w.2.1))) y) =
        ∑ m' : Fin 2, ∑ j' : Fin M.H.dim,
          B_dbar l j m' j' (eB (triv.b₀ w.1), fun k => eNk k (mp.z_mov w.2.1 k), y,
            fun j'' => M.H.source (M.ξ w.2.1) i j'' y) *
            fderiv ℝ (M.H.source (M.ξ w.2.1) i j') y (planeDir m') := by
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [rep_finset_sum hk0 _ _ hy_core]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [hBmul _ _ y hy_core, hrep_nem _ (hB_cd l j m' j'), hrep_resV₁, hrep_dsec]
    have h3 : (∑ a_idx : Fin dE, rep hk0
          ((bE.repr (M.coeff.symm setup.a.val.param + w.2.2) a_idx) •
            resCore (localNem hk0 hV₁_open (P_pert a_idx l j ∘ eqv.symm) (xIn (w.1, w.2.1)))) y) =
        ∑ a_idx : Fin dE, (bE.repr (M.coeff.symm setup.a.val.param + w.2.2) a_idx) *
          P_pert a_idx l j (eB (triv.b₀ w.1), fun k => eNk k (mp.z_mov w.2.1 k), y,
            fun j' => M.H.source (M.ξ w.2.1) i j' y) := by
      refine Finset.sum_congr rfl fun a_idx _ => ?_
      rw [rep_smul hk0 _ _ hy_core, hrep_resCore, hrep_nem _ (hP_cd a_idx l j)]
    rw [h1, h2, h3]
    exact (hformula (triv.b₀ w.1) ht_Ω.2.2.1 ht_Ω.2.2.2 w.2.1 hu_pts.1
      (fun k => ⟨(mem_iInter.mp hu_pts.2 k).2.1, (mem_iInter.mp hu_pts.2 k).2.2⟩)
      hu_Ω w.2.2 l j y hy_U₀).symm
  -- Assemble global `B_sm = Ω_glob ×ˢ U_glob ×ˢ Set.univ`, prove `rawOp ∈ Set.range M.η`,
  -- and reflect `ContDiffOn ℝ 1` along `targetEmbed setup`.
  choose Ω_ti U_ui G_i hΩ_open h0_Ω _ _ hU_open_i h0_U _ hG_cd hG_rep using hchart_step
  let Ω_glob : Set EB :=
    (fd.Ω₀ ∩ triv.b₀ ⁻¹' mp.V_B_pts) ∩ ⋂ i : Fin M.H.count, Ω_ti i
  let U_glob : Set M.U := mp.U_pts ∩ ⋂ i : Fin M.H.count, U_ui i
  let B_sm : Set (EB × M.U × M.E) := Ω_glob ×ˢ U_glob ×ˢ Set.univ
  have hΩ_glob_open : IsOpen Ω_glob :=
    ((triv.contMDiffOn_b₀.continuousOn.mono fd.Ω₀_sub).isOpen_inter_preimage fd.isOpen_Ω₀
      mp.isOpen_V_B_pts).inter (isOpen_iInter_of_finite hΩ_open)
  have hU_glob_open : IsOpen U_glob :=
    mp.isOpen_U_pts.inter (isOpen_iInter_of_finite hU_open_i)
  have hB_sm_open : IsOpen B_sm := hΩ_glob_open.prod (hU_glob_open.prod isOpen_univ)
  have h0_B_sm : (0 : EB × M.U × M.E) ∈ B_sm :=
    ⟨⟨⟨fd.zero_mem_Ω₀, by show triv.b₀ 0 ∈ mp.V_B_pts; rw [triv.b₀_zero]; exact mp.s_mem_V_B_pts⟩,
      mem_iInter.mpr h0_Ω⟩,
      ⟨mp.zero_mem_U_pts, mem_iInter.mpr h0_U⟩, mem_univ _⟩
  have hB_mem : ∀ w ∈ B_sm, w.1 ∈ fd.Ω₀ ∧ triv.b₀ w.1 ∈ mp.V_B_pts ∧ w.2.1 ∈ mp.U_pts :=
    fun w hw => ⟨hw.1.1.1, hw.1.1.2, hw.2.1.1⟩
  have hw_in_i : ∀ w ∈ B_sm, ∀ i : Fin M.H.count, w ∈ Ω_ti i ×ˢ U_ui i ×ˢ (Set.univ : Set M.E) :=
    fun w hw i => ⟨mem_iInter.mp hw.1.2 i, mem_iInter.mp hw.2.1.2 i, mem_univ _⟩
  have hrange : ∀ w ∈ B_sm, rawOp fd mp (triv.b₀ w.1) w.2.1 w.2.2 ∈ Set.range M.η := by
    intro w hw
    rw [M.target]
    refine ⟨rawOp_isForm fd mp (triv.b₀ w.1) w.2.1 w.2.2,
      fun l i j => ?_⟩
    have heqOn : EqOn (rep hk0 (G_i i l j w))
        (M.H.target (rawOp fd mp (triv.b₀ w.1) w.2.1 w.2.2) l i j) (M.H.core i) :=
      fun y hy => hG_rep i w (hw_in_i w hw i) l j y hy
    have hae : rep hk0 (G_i i l j w) =ᵐ[volume.restrict (M.H.core i)]
        M.H.target (rawOp fd mp (triv.b₀ w.1) w.2.1 w.2.2) l i j := by
      filter_upwards [ae_restrict_mem (M.H.isOpen i).measurableSet] with y hy
      exact heqOn hy
    exact ⟨((localChartAnalysis.2.2.2.1 (M.H.core i) (M.H.isOpen i) j₀ pE hp).2.1 _ _
        hae (rep_isChartSobolev hk0 (G_i i l j w))).1,
      (rep_continuousOn hk0 (G_i i l j w)).congr fun y hy => (heqOn hy).symm⟩
  let F_pde : EB × M.U × M.E → M.Y := fun w =>
    if hw : w ∈ B_sm then Classical.choose (hrange w hw) else 0
  have hF_eq : ∀ w ∈ B_sm, M.η (F_pde w) = rawOp fd mp (triv.b₀ w.1) w.2.1 w.2.2 := fun w hw => by
    simp only [F_pde, dif_pos hw]
    exact Classical.choose_spec (hrange w hw)
  -- `targetEmbed setup ∘ F_pde` agrees on `B_sm` with the `C¹` map `fun w l i j => G_i i l j w`.
  let G_all : (EB × M.U × M.E) → TargetChartProd setup := fun w l i j => G_i i l j w
  have hG_all_cd : ContDiffOn ℝ 1 G_all B_sm := by
    rw [contDiffOn_pi]; intro l
    rw [contDiffOn_pi]; intro i
    rw [contDiffOn_pi]; intro j
    exact (hG_cd i l j).mono fun w hw => hw_in_i w hw i
  have hcomp_eq : EqOn (targetEmbed setup ∘ F_pde) G_all B_sm := by
    intro w hw
    funext l i j
    refine ext_rep hk0 fun y hy => ?_
    have hcont : ContinuousOn (M.H.target (M.η (F_pde w)) l i j) (M.H.core i) :=
      (((M.target (M.η (F_pde w))).1 ⟨F_pde w, rfl⟩).2 l i j).2
    have hsob : IsChartSobolev (M.H.core i) j₀ pE (M.H.target (M.η (F_pde w)) l i j) :=
      (((M.target (M.η (F_pde w))).1 ⟨F_pde w, rfl⟩).2 l i j).1
    change rep hk0 (ChartW.ofFun (M.H.target (M.η (F_pde w)) l i j) hsob) y = rep hk0 (G_i i l j w) y
    rw [rep_ofFun hk0 hcont hsob hy, hF_eq w hw]
    exact (hG_rep i w (hw_in_i w hw i) l j y hy).symm
  obtain ⟨hc_low, hlow⟩ := targetEmbed_norm_lower setup
  have hF_cd : ContDiffOn ℝ 1 F_pde B_sm :=
    contDiffOn_of_closedEmbedding hB_sm_open 1 hc_low hlow (hG_all_cd.congr hcomp_eq)
  exact ⟨B_sm, F_pde, hB_sm_open, h0_B_sm, hB_mem, hF_cd, hF_eq⟩

end ChartSmoothness

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde
end
