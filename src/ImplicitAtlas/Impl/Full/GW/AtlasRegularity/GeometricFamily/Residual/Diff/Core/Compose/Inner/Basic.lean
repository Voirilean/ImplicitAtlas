import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Inner.TaylorD

/-!
# Hilbert-Valued `C²` Superposition Map on the Inner Disk

Constructs the Hilbert-valued map `F`, its first derivative `D`, and its second derivative `H`
on `ball 0 rad`, verifies `HasFDerivAt F (D x) x`, `HasFDerivAt D (H x) x`, `‖H x‖ ≤ M_bound`,
`Rep` for `F x` and `D x h`, and proves `InnerSuperposition`.
-/

noncomputable section

open MeasureTheory Filter Metric Set Topology
open scoped ContDiff BigOperators ENNReal Classical
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCompose
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Inner

namespace InnerCtx

variable {P E X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {q n k : ℕ}
  (ctx : InnerCtx P E X q n k)

/-- Hilbert-valued superposition map `F x` (zero outside `ball 0 ctx.rad`). -/
def F (x : X) : Hilbert (Fin 2 × Fin n) (k - 1) μ1 :=
  if hx : x ∈ ball (0 : X) ctx.rad then
    (ctx.memLp_bundle_jetF hx).toLp (bundle (k - 1) 0 (fun _ => 0) (ctx.jetF x))
  else 0

/-- Raw value of the first derivative `D x h`. -/
def Dval (x h : X) : Hilbert (Fin 2 × Fin n) (k - 1) μ1 :=
  if hx : x ∈ ball (0 : X) ctx.rad then
    (ctx.memLp_and_eLpNorm_bundle_jetD hx h).1.toLp (bundle (k - 1) 0 (fun _ => 0) (ctx.jetD x h))
  else 0

/-- Raw value of the second derivative `H x h₁ h₂`. -/
def Hval (x h₁ h₂ : X) : Hilbert (Fin 2 × Fin n) (k - 1) μ1 :=
  if hx : x ∈ ball (0 : X) ctx.rad then
    (ctx.memLp_and_eLpNorm_bundle_jetH hx h₁ h₂).1.toLp (bundle (k - 1) 0 (fun _ => 0) (ctx.jetH x h₁ h₂))
  else 0

private theorem bundle_congr_ae {J₁ J₂ : List (Fin 2) → PlaneCoord → Out n}
    (h : ∀ w, w.length ≤ k - 1 → J₁ w =ᵐ[μ1] J₂ w) :
    bundle (k - 1) 0 (fun _ => 0) J₁ =ᵐ[μ1] bundle (k - 1) 0 (fun _ => 0) J₂ := by
  have hall : ∀ᵐ z ∂μ1, ∀ j : Fin (k - 1 + 1), ∀ a : Fin j.val → Fin 2,
      J₁ (List.ofFn a) z = J₂ (List.ofFn a) z := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro a
    exact h (List.ofFn a) (by rw [List.length_ofFn]; exact Nat.le_of_lt_succ j.isLt)
  filter_upwards [hall] with z hz
  ext j a c
  simp [bundle, hz j a]

private theorem bundle_add (J₁ J₂ : List (Fin 2) → PlaneCoord → Out n) (z : PlaneCoord) :
    bundle (k - 1) 0 (fun _ => 0) (fun w z => J₁ w z + J₂ w z) z =
      bundle (k - 1) 0 (fun _ => 0) J₁ z + bundle (k - 1) 0 (fun _ => 0) J₂ z := by
  ext j a c; simp [bundle]

private theorem bundle_sub (J₁ J₂ : List (Fin 2) → PlaneCoord → Out n) (z : PlaneCoord) :
    bundle (k - 1) 0 (fun _ => 0) (fun w z => J₁ w z - J₂ w z) z =
      bundle (k - 1) 0 (fun _ => 0) J₁ z - bundle (k - 1) 0 (fun _ => 0) J₂ z := by
  ext j a c; simp [bundle]

private theorem bundle_smul (c : ℝ) (J : List (Fin 2) → PlaneCoord → Out n) (z : PlaneCoord) :
    bundle (k - 1) 0 (fun _ => 0) (fun w z => c • J w z) z =
      c • bundle (k - 1) 0 (fun _ => 0) J z := by
  ext j a i; simp [bundle]

/-- First derivative `D x : X →L[ℝ] Hilbert (Fin 2 × Fin n) (k - 1) μ1`. -/
def D (x : X) : X →L[ℝ] Hilbert (Fin 2 × Fin n) (k - 1) μ1 :=
  LinearMap.mkContinuous
    { toFun := ctx.Dval x
      map_add' := fun h₁ h₂ => by
        by_cases hx : x ∈ ball (0 : X) ctx.rad
        · simp only [Dval, hx, ↓reduceDIte]
          rw [← Memℒp.toLp_add]
          refine Memℒp.toLp_congr _ _ ?_
          have h1 := bundle_congr_ae (fun w hw => ctx.jetD_add_ae x h₁ h₂ hw)
          filter_upwards [h1] with z hz
          simpa [bundle_add] using hz
        · simp [Dval, hx]
      map_smul' := fun c h => by
        by_cases hx : x ∈ ball (0 : X) ctx.rad
        · simp only [Dval, hx, ↓reduceDIte, RingHom.id_apply]
          rw [← Memℒp.toLp_const_smul]
          refine Memℒp.toLp_congr _ _ ?_
          have h1 := bundle_congr_ae (fun w hw => ctx.jetD_smul_ae x c h hw)
          filter_upwards [h1] with z hz
          simpa [bundle_smul] using hz
        · simp [Dval, hx] }
    ctx.boundD
    (fun h => by
      by_cases hx : x ∈ ball (0 : X) ctx.rad
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, Dval, hx, ↓reduceDIte]
        rw [Lp.norm_toLp]
        have hle := (ctx.memLp_and_eLpNorm_bundle_jetD hx h).2
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rwa [ENNReal.toReal_ofReal (mul_nonneg ctx.boundD_nonneg (norm_nonneg h))] at htr
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, Dval, hx, ↓reduceDIte, norm_zero]
        exact mul_nonneg ctx.boundD_nonneg (norm_nonneg h))

/-- Inner linear map `h₂ ↦ Hval x h₁ h₂`. -/
def H1 (x h₁ : X) : X →L[ℝ] Hilbert (Fin 2 × Fin n) (k - 1) μ1 :=
  LinearMap.mkContinuous
    { toFun := ctx.Hval x h₁
      map_add' := fun h₂ h₂' => by
        by_cases hx : x ∈ ball (0 : X) ctx.rad
        · simp only [Hval, hx, ↓reduceDIte]
          rw [← Memℒp.toLp_add]
          refine Memℒp.toLp_congr _ _ ?_
          have h1 := bundle_congr_ae (fun w hw => ctx.jetH_add_right_ae x h₁ h₂ h₂' hw)
          filter_upwards [h1] with z hz
          simpa [bundle_add] using hz
        · simp [Hval, hx]
      map_smul' := fun c h₂ => by
        by_cases hx : x ∈ ball (0 : X) ctx.rad
        · simp only [Hval, hx, ↓reduceDIte, RingHom.id_apply]
          rw [← Memℒp.toLp_const_smul]
          refine Memℒp.toLp_congr _ _ ?_
          have h1 := bundle_congr_ae (fun w hw => ctx.jetH_smul_right_ae x c h₁ h₂ hw)
          filter_upwards [h1] with z hz
          simpa [bundle_smul] using hz
        · simp [Hval, hx] }
    (M_bound n k ctx.C ctx.B * ‖h₁‖)
    (fun h₂ => by
      have hM := (M_bound_pos n k ctx.hC ctx.hB).le
      by_cases hx : x ∈ ball (0 : X) ctx.rad
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, Hval, hx, ↓reduceDIte]
        rw [Lp.norm_toLp]
        have hle := (ctx.memLp_and_eLpNorm_bundle_jetH hx h₁ h₂).2
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hM (norm_nonneg h₁)) (norm_nonneg h₂))] at htr
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, Hval, hx, ↓reduceDIte, norm_zero]
        exact mul_nonneg (mul_nonneg hM (norm_nonneg h₁)) (norm_nonneg h₂))

/-- Second derivative `H x : X →L[ℝ] X →L[ℝ] Hilbert (Fin 2 × Fin n) (k - 1) μ1`. -/
def H (x : X) : X →L[ℝ] X →L[ℝ] Hilbert (Fin 2 × Fin n) (k - 1) μ1 :=
  LinearMap.mkContinuous
    { toFun := ctx.H1 x
      map_add' := fun h₁ h₁' => by
        refine ContinuousLinearMap.ext fun h₂ => ?_
        simp only [ContinuousLinearMap.add_apply, H1, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hx : x ∈ ball (0 : X) ctx.rad
        · simp only [Hval, hx, ↓reduceDIte]
          rw [← Memℒp.toLp_add]
          refine Memℒp.toLp_congr _ _ ?_
          have h1 := bundle_congr_ae (fun w hw => ctx.jetH_add_left_ae x h₁ h₁' h₂ hw)
          filter_upwards [h1] with z hz
          simpa [bundle_add] using hz
        · simp [Hval, hx]
      map_smul' := fun c h₁ => by
        refine ContinuousLinearMap.ext fun h₂ => ?_
        simp only [ContinuousLinearMap.smul_apply, H1, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
        by_cases hx : x ∈ ball (0 : X) ctx.rad
        · simp only [Hval, hx, ↓reduceDIte]
          rw [← Memℒp.toLp_const_smul]
          refine Memℒp.toLp_congr _ _ ?_
          have h1 := bundle_congr_ae (fun w hw => ctx.jetH_smul_left_ae x c h₁ h₂ hw)
          filter_upwards [h1] with z hz
          simpa [bundle_smul] using hz
        · simp [Hval, hx] }
    (M_bound n k ctx.C ctx.B)
    (fun h₁ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (M_bound_pos n k ctx.hC ctx.hB).le (norm_nonneg h₁)) _)

theorem norm_H_le (x : X) : ‖ctx.H x‖ ≤ M_bound n k ctx.C ctx.B :=
  LinearMap.mkContinuous_norm_le _ (M_bound_pos n k ctx.hC ctx.hB).le _

theorem hasFDerivAt_F {x : X} (hx : x ∈ ball (0 : X) ctx.rad) :
    HasFDerivAt ctx.F (ctx.D x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let N : ℝ := (∑ j : Fin k, (Fintype.card (Fin j.val → Fin 2) : ℝ)) + 1
  have hN_pos : 0 < N := by
    have : 0 ≤ ∑ j : Fin k, (Fintype.card (Fin j.val → Fin 2) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    dsimp only [N]; linarith
  have hsq_pos : 0 < Real.sqrt (2 * n + 1) := Real.sqrt_pos.2 (by positivity)
  let εw : ℝ := ε / (Real.sqrt (2 * n + 1) * N)
  have hεw_pos : 0 < εw := div_pos hε (mul_pos hsq_pos hN_pos)
  have hδw : ∀ (p : (j : Fin k) × (Fin j.val → Fin 2)),
      ∃ δ > 0, ∀ h : X, ‖h‖ < δ → x + h ∈ ball (0 : X) ctx.rad →
        eLpNorm (fun z => ctx.jetF (x + h) (List.ofFn p.2) z - ctx.jetF x (List.ofFn p.2) z -
          ctx.jetD x h (List.ofFn p.2) z) 2 μ1 ≤ ENNReal.ofReal (εw * ‖h‖) :=
    fun p => ctx.eLpNorm_jetF_taylor_le hx (by rw [List.length_ofFn]; omega) hεw_pos
  choose δw hδw_pos hδw using hδw
  have hrad_gap : 0 < ctx.rad - ‖x‖ := sub_pos.2 (by simpa using hx)
  let δ : ℝ := if hne : (Finset.univ : Finset ((j : Fin k) × (Fin j.val → Fin 2))).Nonempty then
    min (ctx.rad - ‖x‖) (Finset.univ.inf' hne δw) else ctx.rad - ‖x‖
  have hδ_pos : 0 < δ := by
    by_cases hne : (Finset.univ : Finset ((j : Fin k) × (Fin j.val → Fin 2))).Nonempty
    · simp only [δ, hne, ↓reduceDIte]
      exact lt_min hrad_gap ((Finset.lt_inf'_iff hne).2 fun p _ => hδw_pos p)
    · simp [δ, hne, hrad_gap]
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun h hh => ?_⟩
  have hnh : ‖h‖ < δ := by simpa [dist_zero_right] using hh
  have hδ_le_gap : δ ≤ ctx.rad - ‖x‖ := by
    by_cases hne : (Finset.univ : Finset ((j : Fin k) × (Fin j.val → Fin 2))).Nonempty
    · simp [δ, hne, min_le_left]
    · simp [δ, hne]
  have hxh : x + h ∈ ball (0 : X) ctx.rad := by
    simp only [mem_ball_zero_iff]
    calc ‖x + h‖ ≤ ‖x‖ + ‖h‖ := norm_add_le _ _
      _ < ‖x‖ + (ctx.rad - ‖x‖) := by linarith
      _ = ctx.rad := by ring
  let remJ : List (Fin 2) → PlaneCoord → Out n :=
    fun w z => ctx.jetF (x + h) w z - ctx.jetF x w z - ctx.jetD x h w z
  have hrem_meas : ∀ w, w.length ≤ k - 1 → AEStronglyMeasurable (remJ w) μ1 := fun w hw =>
    ((ctx.jetF_aesm hxh hw).sub (ctx.jetF_aesm hx hw)).sub (ctx.jetD_aesm hx h hw)
  have hrem_bd : ∀ w, w.length ≤ k - 1 → eLpNorm (remJ w) 2 μ1 ≤ ENNReal.ofReal (εw * ‖h‖) := by
    intro w hw
    let j : Fin k := ⟨w.length, by have := ctx.hk; omega⟩
    let a : Fin j.val → Fin 2 := fun i => w.get i
    have ha : List.ofFn a = w := by
      refine List.ext_get (by simp [j]) fun i h1 h2 => by simp [a, List.getElem_ofFn]
    let p : (j : Fin k) × (Fin j.val → Fin 2) := ⟨j, a⟩
    have hne : (Finset.univ : Finset ((j : Fin k) × (Fin j.val → Fin 2))).Nonempty := ⟨p, Finset.mem_univ p⟩
    have hδ_le_p : δ ≤ δw p := by
      simp only [δ, hne, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.inf'_le δw (Finset.mem_univ p))
    simpa [remJ, p, ha] using hδw p h (lt_of_lt_of_le hnh hδ_le_p) hxh
  obtain ⟨haesm_b, hle_b⟩ := ctx.eLpNorm_bundle_le
    (J := remJ) (fun _ => mul_nonneg hεw_pos.le (norm_nonneg h))
    hrem_meas hrem_bd
  have hmem_rem : Memℒp (bundle (k - 1) 0 (fun _ => 0) remJ) 2 μ1 :=
    ⟨haesm_b, lt_of_le_of_lt hle_b ENNReal.ofReal_lt_top⟩
  have hlp_eq : ctx.F (x + h) - ctx.F x - ctx.D x h =
      hmem_rem.toLp (bundle (k - 1) 0 (fun _ => 0) remJ) := by
    simp only [F, D, Dval, hx, hxh, ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Memℒp.toLp_sub, ← Memℒp.toLp_sub]
    refine Memℒp.toLp_congr _ _ (EventuallyEq.of_eq ?_)
    funext z; simp only [Pi.sub_apply, ← bundle_sub]; rfl
  rw [hlp_eq, Lp.norm_toLp]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_b
  have hsum_eq : Real.sqrt (2 * n + 1) * ∑ j : Fin k, ∑ _a : Fin j.val → Fin 2, (εw * ‖h‖) ≤ ε * ‖h‖ := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
    have h1 : (∑ j : Fin k, (Fintype.card (Fin j.val → Fin 2) : ℝ)) ≤ N := by dsimp only [N]; linarith
    have h2 : Real.sqrt (2 * n + 1) * (N * εw) = ε := by
      dsimp only [εw]
      rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hsq_pos hN_pos).ne']
    have h3 : Real.sqrt (2 * n + 1) * ((∑ j : Fin k, (Fintype.card (Fin j.val → Fin 2) : ℝ)) * (εw * ‖h‖)) ≤
        Real.sqrt (2 * n + 1) * (N * (εw * ‖h‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (mul_nonneg hεw_pos.le (norm_nonneg h))) (Real.sqrt_nonneg _)
    have h4 : Real.sqrt (2 * n + 1) * (N * (εw * ‖h‖)) = ε * ‖h‖ := by
      rw [← h2]; ring
    linarith
  have hnn : 0 ≤ Real.sqrt (2 * n + 1) * ∑ j : Fin k, ∑ _a : Fin j.val → Fin 2, (εw * ‖h‖) :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg hεw_pos.le (norm_nonneg h))
  rw [ENNReal.toReal_ofReal hnn] at htr
  exact htr.trans hsum_eq

theorem hasFDerivAt_D {x : X} (hx : x ∈ ball (0 : X) ctx.rad) :
    HasFDerivAt ctx.D (ctx.H x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let N : ℝ := (∑ j : Fin k, (Fintype.card (Fin j.val → Fin 2) : ℝ)) + 1
  have hN_pos : 0 < N := by
    have : 0 ≤ ∑ j : Fin k, (Fintype.card (Fin j.val → Fin 2) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    dsimp only [N]; linarith
  have hsq_pos : 0 < Real.sqrt (2 * n + 1) := Real.sqrt_pos.2 (by positivity)
  let εw : ℝ := ε / (Real.sqrt (2 * n + 1) * N)
  have hεw_pos : 0 < εw := div_pos hε (mul_pos hsq_pos hN_pos)
  have hδw : ∀ (p : (j : Fin k) × (Fin j.val → Fin 2)),
      ∃ δ > 0, ∀ h₁ : X, ‖h₁‖ < δ → x + h₁ ∈ ball (0 : X) ctx.rad → ∀ h₂ : X,
        eLpNorm (fun z => ctx.jetD (x + h₁) h₂ (List.ofFn p.2) z - ctx.jetD x h₂ (List.ofFn p.2) z -
          ctx.jetH x h₁ h₂ (List.ofFn p.2) z) 2 μ1 ≤ ENNReal.ofReal (εw * ‖h₁‖ * ‖h₂‖) :=
    fun p => ctx.eLpNorm_jetD_taylor_le hx (by rw [List.length_ofFn]; omega) hεw_pos
  choose δw hδw_pos hδw using hδw
  have hrad_gap : 0 < ctx.rad - ‖x‖ := sub_pos.2 (by simpa using hx)
  let δ : ℝ := if hne : (Finset.univ : Finset ((j : Fin k) × (Fin j.val → Fin 2))).Nonempty then
    min (ctx.rad - ‖x‖) (Finset.univ.inf' hne δw) else ctx.rad - ‖x‖
  have hδ_pos : 0 < δ := by
    by_cases hne : (Finset.univ : Finset ((j : Fin k) × (Fin j.val → Fin 2))).Nonempty
    · simp only [δ, hne, ↓reduceDIte]
      exact lt_min hrad_gap ((Finset.lt_inf'_iff hne).2 fun p _ => hδw_pos p)
    · simp [δ, hne, hrad_gap]
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun h₁ hh₁ => ?_⟩
  have hnh₁ : ‖h₁‖ < δ := by simpa [dist_zero_right] using hh₁
  have hδ_le_gap : δ ≤ ctx.rad - ‖x‖ := by
    by_cases hne : (Finset.univ : Finset ((j : Fin k) × (Fin j.val → Fin 2))).Nonempty
    · simp [δ, hne, min_le_left]
    · simp [δ, hne]
  have hxh₁ : x + h₁ ∈ ball (0 : X) ctx.rad := by
    simp only [mem_ball_zero_iff]
    calc ‖x + h₁‖ ≤ ‖x‖ + ‖h₁‖ := norm_add_le _ _
      _ < ‖x‖ + (ctx.rad - ‖x‖) := by linarith
      _ = ctx.rad := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg h₁)) fun h₂ => ?_
  let remJ : List (Fin 2) → PlaneCoord → Out n :=
    fun w z => ctx.jetD (x + h₁) h₂ w z - ctx.jetD x h₂ w z - ctx.jetH x h₁ h₂ w z
  have hrem_meas : ∀ w, w.length ≤ k - 1 → AEStronglyMeasurable (remJ w) μ1 := fun w hw =>
    ((ctx.jetD_aesm hxh₁ h₂ hw).sub (ctx.jetD_aesm hx h₂ hw)).sub (ctx.jetH_aesm hx h₁ h₂ hw)
  have hrem_bd : ∀ w, w.length ≤ k - 1 → eLpNorm (remJ w) 2 μ1 ≤ ENNReal.ofReal (εw * ‖h₁‖ * ‖h₂‖) := by
    intro w hw
    let j : Fin k := ⟨w.length, by have := ctx.hk; omega⟩
    let a : Fin j.val → Fin 2 := fun i => w.get i
    have ha : List.ofFn a = w := by
      refine List.ext_get (by simp [j]) fun i h1 h2 => by simp [a, List.getElem_ofFn]
    let p : (j : Fin k) × (Fin j.val → Fin 2) := ⟨j, a⟩
    have hne : (Finset.univ : Finset ((j : Fin k) × (Fin j.val → Fin 2))).Nonempty := ⟨p, Finset.mem_univ p⟩
    have hδ_le_p : δ ≤ δw p := by
      simp only [δ, hne, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.inf'_le δw (Finset.mem_univ p))
    simpa [remJ, p, ha] using hδw p h₁ (lt_of_lt_of_le hnh₁ hδ_le_p) hxh₁ h₂
  obtain ⟨haesm_b, hle_b⟩ := ctx.eLpNorm_bundle_le
    (J := remJ) (fun _ => mul_nonneg (mul_nonneg hεw_pos.le (norm_nonneg h₁)) (norm_nonneg h₂))
    hrem_meas hrem_bd
  have hmem_rem : Memℒp (bundle (k - 1) 0 (fun _ => 0) remJ) 2 μ1 :=
    ⟨haesm_b, lt_of_le_of_lt hle_b ENNReal.ofReal_lt_top⟩
  have hlp_eq : (ctx.D (x + h₁) - ctx.D x - ctx.H x h₁) h₂ =
      hmem_rem.toLp (bundle (k - 1) 0 (fun _ => 0) remJ) := by
    simp only [ContinuousLinearMap.sub_apply, D, H, H1, Dval, Hval, hx, hxh₁, ↓reduceDIte,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Memℒp.toLp_sub, ← Memℒp.toLp_sub]
    refine Memℒp.toLp_congr _ _ (EventuallyEq.of_eq ?_)
    funext z; simp only [Pi.sub_apply, ← bundle_sub]; rfl
  rw [hlp_eq, Lp.norm_toLp]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_b
  have hsum_eq : Real.sqrt (2 * n + 1) * ∑ j : Fin k, ∑ _a : Fin j.val → Fin 2, (εw * ‖h₁‖ * ‖h₂‖) ≤
      ε * ‖h₁‖ * ‖h₂‖ := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
    have h1 : (∑ j : Fin k, (Fintype.card (Fin j.val → Fin 2) : ℝ)) ≤ N := by dsimp only [N]; linarith
    have h2 : Real.sqrt (2 * n + 1) * (N * εw) = ε := by
      dsimp only [εw]
      rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hsq_pos hN_pos).ne']
    have h3 : Real.sqrt (2 * n + 1) * ((∑ j : Fin k, (Fintype.card (Fin j.val → Fin 2) : ℝ)) * (εw * ‖h₁‖ * ‖h₂‖)) ≤
        Real.sqrt (2 * n + 1) * (N * (εw * ‖h₁‖ * ‖h₂‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg hεw_pos.le (norm_nonneg h₁)) (norm_nonneg h₂)))
        (Real.sqrt_nonneg _)
    have h4 : Real.sqrt (2 * n + 1) * (N * (εw * ‖h₁‖ * ‖h₂‖)) = ε * ‖h₁‖ * ‖h₂‖ := by
      rw [← h2]; ring
    linarith
  have hnn : 0 ≤ Real.sqrt (2 * n + 1) * ∑ j : Fin k, ∑ _a : Fin j.val → Fin 2, (εw * ‖h₁‖ * ‖h₂‖) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg hεw_pos.le (norm_nonneg h₁)) (norm_nonneg h₂))
  rw [ENNReal.toReal_ofReal hnn] at htr
  exact htr.trans hsum_eq

theorem rep_F {x : X} (hx : x ∈ ball (0 : X) ctx.rad) :
    Rep (disk 1) 0 (fun _ => 0) (fun z => ctx.A (arg ctx.p ctx.e ctx.t ctx.u x z)) (ctx.F x) := by
  refine ⟨ctx.jetF x, ?_, ?_⟩
  · exact hasCovJet_jetSumF (ctx.disk_isOpen 1) (hood_isOpen q n ctx.ρ) ctx.hk ctx.hA_cd
      ((ctx.gArg_contDiffOn x).mono ctx.disk1_subset_disk2)
      (fun z hz => ctx.gArg_mem_hood hx (ball_subset_closedBall hz))
      (fun d z hz => ctx.fderiv_gArg x d (ctx.disk1_subset_disk2 hz))
      (ctx.jetArgReg_dgArg x)
  · simp only [F, hx, ↓reduceDIte]
    exact (ctx.memLp_bundle_jetF hx).coeFn_toLp

theorem rep_D {x : X} (hx : x ∈ ball (0 : X) ctx.rad) (h : X) :
    Rep (disk 1) 0 (fun _ => 0) (dirDeriv ctx.A ctx.p ctx.e ctx.t ctx.u x h) (ctx.D x h) := by
  refine ⟨ctx.jetD x h, ?_, ?_⟩
  · exact hasCovJet_jetSumD (ctx.disk_isOpen 1) (hood_isOpen q n ctx.ρ) ctx.hk ctx.hA_cd
      ((ctx.gArg_contDiffOn x).mono ctx.disk1_subset_disk2)
      (fun z hz => ctx.gArg_mem_hood hx (ball_subset_closedBall hz))
      (fun d z hz => ctx.fderiv_gArg x d (ctx.disk1_subset_disk2 hz))
      (ctx.jetArgReg_dgArg x)
      ((ctx.h0Arg_contDiffOn x h).mono ctx.disk1_subset_disk2)
      (fun d z hz => ctx.fderiv_h0Arg x h d (ctx.disk1_subset_disk2 hz))
      (ctx.jetArgReg_dhArg h)
  · simp only [D, Dval, hx, ↓reduceDIte, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact (ctx.memLp_and_eLpNorm_bundle_jetD hx h).1.coeFn_toLp

end InnerCtx

/-- Main theorem: `InnerSuperposition` (Pardon B.8.2 inner-disk nonlinear superposition lift). -/
theorem Basic.proved : InnerSuperposition := by
  intro P E _ _ _ _ q n m k hk A ρ C R B hρ hC hR hB hA
  let r : ℝ := min (min R 1) (ρ / (2 * B))
  let M : ℝ := InnerCtx.M_bound n k C B
  have hr_pos : 0 < r := lt_min (lt_min hR one_pos) (div_pos hρ (by linarith))
  have hr_le_R : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hM_pos : 0 < M := InnerCtx.M_bound_pos n k hC hB
  refine ⟨r, M, hr_pos, hr_le_R, hM_pos, fun p hp i X _ _ e t u he ht hu_sq hu_cd hu_bd => ?_⟩
  let ctx : InnerCtx P E X q n k :=
    { hk := hk
      A := A i
      ρ := ρ
      C := C
      R := R
      B := B
      hρ := hρ
      hC := hC
      hR := hR
      hB := hB
      hA_cd := (hA i).1
      hA_bd := (hA i).2
      p := p
      hp := hp
      e := e
      he := he
      t := t
      ht := ht
      u := u
      hu_sq := hu_sq
      hu_cd := hu_cd
      hu_bd := hu_bd }
  refine ⟨ctx.F, ctx.D, fun x hx => ?_⟩
  have hx' : x ∈ ball (0 : X) ctx.rad := hx
  exact ⟨ctx.hasFDerivAt_F hx', ⟨ctx.H x, ctx.hasFDerivAt_D hx', ctx.norm_H_le x⟩,
    ctx.rep_F hx', ctx.rep_D hx'⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Inner
