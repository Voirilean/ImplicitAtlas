import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.TrigComm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.GluedFamily
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.PieceOps

/-!
# Two-piece adapted operators, `L`-uniform Neumann series, and `L²`-bounded right inverse

On the fixed Banach space `Z = P₁.Y × P₂.Y` built from adapted pieces `(P₁, P₂)` at the basepoint
`t₀`, constructs for any neck length `L ≥ 2 * R₀ + 10`:
1. Explicit operator-norm bounds `diagAxisMulY_norm_le`, `crossTailShiftY_norm_le`, and
   `tailCutMulY` (with tail-decay convergence as `u → ∞`).
2. Two-piece partition of unity `(chi1_2, chi2_2)` and wide cutoffs `(gam1_2, gam2_2)`.
3. `CutY : g₃.Y →ₗ[ℝ] Z`, `GlueY : Z →ₗ[ℝ] g₃.Y` (`GlueY ∘ CutY = id`), `PZ : Z →L[ℝ] Z`
   with `‖PZ‖ ≤ C_PZ` independent of `L` and `τ`.
4. Approximate right inverse `T0 : Z →ₗ[ℝ] Aux (n₁ + n₂) × g₃.W` with `L`-uniform `L²` bound
   `gluedL2Norm₀ (T0 u) ≤ C_D * ‖u‖`.
5. Perturbation + commutator error `EZ τ = PZ ∘ Δ_diag τ + E_comm τ : Z →L[ℝ] Z` with
   `‖EZ τ‖ ≤ C_PZ * max (‖D₁ τ - P₁.op‖ * ‖P₁.Q‖) (‖D₂ τ - P₂.op‖ * ‖P₂.Q‖) + C_comm * exp (-δ * L)`.
6. Neumann inversion yielding surjectivity and an `L`-uniform `L²`-bounded right inverse for all
   `τ ∈ [0, 1]` whenever `‖EZ τ‖ ≤ 1 / 2`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.FloerGluingAssoc (IsSmoothEndConstantAt)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (alongSet_change four_le_order four_le_pred_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (fundStrip measurableSet_fundStrip)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq targetModel_rel_ae_eq targetModel_rel_of_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (weak_unique)
open scoped Manifold ContDiff ENNReal

section PureNeumann

/-- Pure Banach-space Neumann series inversion of `id + EZ` on `ker (id - PZ)`. -/
theorem neumann_inv_on_subspace {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (PZ EZ : Z →L[ℝ] Z) (hEZ : ‖EZ‖ ≤ 1 / 2)
    (hEZ_range : ∀ u : Z, PZ (EZ u) = EZ u) (v₀ : Z) (hv₀ : PZ v₀ = v₀) :
    ∃ u : Z, PZ u = u ∧ u + EZ u = v₀ ∧ ‖u‖ ≤ 2 * ‖v₀‖ := by
  let iterEZ : ℕ → (Z →L[ℝ] Z) := Nat.rec (ContinuousLinearMap.id ℝ Z)
    (fun _ prev => (-EZ).comp prev)
  have hiter_norm : ∀ n : ℕ, ‖iterEZ n‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simpa only [iterEZ, pow_zero] using ContinuousLinearMap.norm_id_le
    | succ n ih =>
      calc ‖iterEZ (n + 1)‖ = ‖(-EZ).comp (iterEZ n)‖ := rfl
        _ ≤ ‖-EZ‖ * ‖iterEZ n‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖EZ‖ * ‖iterEZ n‖ := by rw [norm_neg]
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := mul_le_mul hEZ ih (norm_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) := by ring
  let term : ℕ → Z := fun n => iterEZ n v₀
  have hterm_norm : ∀ n : ℕ, ‖term n‖ ≤ (1 / 2 : ℝ) ^ n * ‖v₀‖ := fun n =>
    ((iterEZ n).le_opNorm v₀).trans (mul_le_mul_of_nonneg_right (hiter_norm n) (norm_nonneg v₀))
  have hsumm_norm : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖v₀‖) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖v₀‖
  have hsumm : Summable term := Summable.of_norm_bounded _ hsumm_norm hterm_norm
  let u : Z := ∑' n : ℕ, term n
  have hPZ_term : ∀ n : ℕ, PZ (term n) = term n := by
    intro n
    cases n with
    | zero => exact hv₀
    | succ n =>
      change PZ ((-EZ) (iterEZ n v₀)) = (-EZ) (iterEZ n v₀)
      simp only [ContinuousLinearMap.neg_apply, map_neg, hEZ_range]
  have hPZu : PZ u = u := by
    change PZ (∑' n : ℕ, term n) = ∑' n : ℕ, term n
    rw [PZ.map_tsum hsumm]
    exact tsum_congr hPZ_term
  have hu_has : HasSum term u := hsumm.hasSum
  have hEZ_tend : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, EZ (term n))
      Filter.atTop (nhds (EZ u)) := by
    have h1 := (EZ.continuous.tendsto u).comp hu_has.tendsto_sum_nat
    exact h1.congr fun N => map_sum EZ term (Finset.range N)
  have htele : ∀ N : ℕ, (∑ n ∈ Finset.range N, term n) + (∑ n ∈ Finset.range N, EZ (term n)) =
      v₀ - term N := by
    intro N
    induction N with
    | zero => simp [term, iterEZ]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hstep : term (N + 1) = -EZ (term N) := by
        change ((-EZ).comp (iterEZ N)) v₀ = -EZ (iterEZ N v₀); simp
      rw [hstep]
      calc (∑ n ∈ Finset.range N, term n + term N) + (∑ n ∈ Finset.range N, EZ (term n) + EZ (term N))
          = ((∑ n ∈ Finset.range N, term n) + (∑ n ∈ Finset.range N, EZ (term n))) + term N + EZ (term N) := by abel
        _ = (v₀ - term N) + term N + EZ (term N) := by rw [ih]
        _ = v₀ - (-EZ (term N)) := by abel
  have hterm_tend : Filter.Tendsto term Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hterm_norm ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖v₀‖
  have hEZu : u + EZ u = v₀ := by
    have hlhs := (hu_has.tendsto_sum_nat.add hEZ_tend).congr htele
    have hrhs : Filter.Tendsto (fun N => v₀ - term N) Filter.atTop (nhds v₀) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hterm_tend
    exact tendsto_nhds_unique hlhs hrhs
  have hpart : ∀ N : ℕ, ‖∑ n ∈ Finset.range N, term n‖ ≤ 2 * ‖v₀‖ := fun N => by
    calc ‖∑ n ∈ Finset.range N, term n‖
        ≤ ∑ n ∈ Finset.range N, ‖term n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * ‖v₀‖ :=
          Finset.sum_le_sum fun n _ => hterm_norm n
      _ = (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n) * ‖v₀‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * ‖v₀‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v₀)
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have h12 : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
        rw [h12]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
        linarith
  have hu_norm : ‖u‖ ≤ 2 * ‖v₀‖ :=
    le_of_tendsto hu_has.tendsto_sum_nat.norm (Filter.Eventually.of_forall hpart)
  exact ⟨u, hPZu, hEZu, hu_norm⟩

end PureNeumann

section PieceNormBounds

variable {T : FloerTarget}

private theorem floerTailNorm_nonneg'' {n m : ℕ} {δ N : ℝ} (f : PlaneCoord → Fin n → ℝ) :
    0 ≤ floerTailNorm m δ N f := ENNReal.toReal_nonneg

private theorem chartSobolevNormVec_nonneg'' {n m : ℕ} (U : Set PlaneCoord)
    (f : PlaneCoord → Fin n → ℝ) : 0 ≤ chartSobolevNormVec U m 2 f :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

private theorem alongNorm_nonneg' {X : FloerCylinderInput} (c : FloerNormChoice X)
    (m : ℕ) (δ : ℝ) (f : FloerAlong X) : 0 ≤ c.alongNorm m δ f :=
  add_nonneg (Finset.sum_nonneg fun _ _ => chartSobolevNormVec_nonneg'' _ _)
    (Finset.sum_nonneg fun _ _ => floerTailNorm_nonneg'' _)

private theorem reflectAt_false_zero (y : PlaneCoord) : (reflectAt false y) 0 = y 0 := by
  simp [reflectAt, planeDir]

private theorem reflectAt_false_one (y : PlaneCoord) : (reflectAt false y) 1 = -y 1 := by
  simp only [reflectAt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, planeDir]
  norm_num; ring

/-- Explicit operator-norm bound for any operator realizing `η ↦ ψ(y 1) • η`. -/
private theorem diagAxisMulY_norm_le_of_rel {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {C : FloerCompactStabilization m}
    {R₀ : ℕ} {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m C R₀ A_pos A_neg)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ1 : ∀ s : ℝ, |s| ≤ (R₀ : ℝ) + 2 → ψ s = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ s| ≤ B)
    (op : P.Y →L[ℝ] P.Y)
    (hop_rel : ∀ u η, P.mt.rel u η → P.mt.rel (op u) (fun y => ψ (y 1) • η y)) :
    ‖op‖ ≤ 1 + (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) := by
  let K : ℝ := 1 + (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)
  have hK : 0 ≤ K := by positivity
  refine ContinuousLinearMap.opNorm_le_bound op hK fun w => ?_
  obtain ⟨η, hη⟩ := P.mt.isRealization.exists_rep w
  have hη_mem := P.mt.isRealization.rep_mem w η hη
  have hrel := hop_rel w η hη
  rw [P.mt.isRealization.norm_rep (op w) _ hrel, P.mt.isRealization.norm_rep w η hη]
  unfold FloerNormChoice.targetNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  unfold FloerNormChoice.alongNorm
  have hpatches :
      (∑ j, chartSobolevNormVec (P.mt.choice.patch j).region (m.stage.includeData.1.raw.k - 1) 2
          ((P.mt.choice.patch j).expr (fun y => (ψ (y 1) • η y) (planeDir d)))) =
        ∑ j, chartSobolevNormVec (P.mt.choice.patch j).region (m.stage.includeData.1.raw.k - 1) 2
          ((P.mt.choice.patch j).expr (fun y => η y (planeDir d))) := by
    refine Finset.sum_congr rfl fun j _ =>
      chartSobolevNormVec_eq_of_eq_on (P.mt.choice.patch j).isOpen_region
        (m.stage.includeData.1.raw.k - 1) fun y hy => ?_
    have hyb : |y 1| < (R₀ : ℝ) + 2 := by
      have hpb : ∀ (c' : FloerNormChoice m.stage.includeData.1.raw) (_ : c' = P.c)
          (j' : Fin c'.m) (z : PlaneCoord),
          z ∈ (c'.patch j').region → |z 1| < (R₀ : ℝ) + 2 := by
        rintro _ rfl j' z hz; exact P.patch_bound j' z hz
      exact hpb P.mt.choice P.mt_choice j y hy
    simp only [FloerPatch.expr, ContinuousLinearMap.smul_apply, hψ1 (y 1) hyb.le, one_smul]
  have htail : ∀ b : Bool,
      floerTailNorm (m.stage.includeData.1.raw.k - 1) m.stage.includeData.1.raw.δ P.mt.choice.cut
          (m.stage.includeData.1.raw.tubeExpr b (P.mt.choice.tube b)
            (fun y => (ψ (y 1) • η y) (planeDir d))) ≤
        ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)) *
          floerTailNorm (m.stage.includeData.1.raw.k - 1) m.stage.includeData.1.raw.δ P.mt.choice.cut
            (m.stage.includeData.1.raw.tubeExpr b (P.mt.choice.tube b)
              (fun y => η y (planeDir d))) := by
    intro b
    let ψb : ℝ → ℝ := fun s => ψ (if b then s else -s)
    have hψb_cd : ContDiff ℝ ∞ ψb := by
      cases b
      · exact hψ.comp contDiff_neg
      · exact hψ
    have hψb_bd : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψb s| ≤ B := fun r hr s => by
      cases b
      · change |iteratedDeriv r (fun t => ψ (-t)) s| ≤ B
        rw [Associativity.TripleLinear.iteratedDeriv_comp_neg, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul]
        exact hψB r hr (-s)
      · exact hψB r hr s
    have hte_eq : m.stage.includeData.1.raw.tubeExpr b (P.mt.choice.tube b)
          (fun y => (ψ (y 1) • η y) (planeDir d)) =
        fun y => ψb (y 1) • m.stage.includeData.1.raw.tubeExpr b (P.mt.choice.tube b)
          (fun z => η z (planeDir d)) y := by
      funext y
      have hψy : ψ ((reflectAt b y) 1) = ψb (y 1) := by
        cases b
        · simp only [ψb, Bool.false_eq_true, ↓reduceIte, reflectAt_false_one]
        · simp only [ψb, ↓reduceIte, reflectAt]
      change (mfderiv m.stage.includeData.1.raw.target.I
        𝓘(ℝ, Fin (P.mt.choice.tube b).n → ℝ)
        ((P.mt.choice.tube b).log (y 0 : FloerTime))
        (m.stage.includeData.1.raw.map.outward b y))
        (ψ ((reflectAt b y) 1) • η (reflectAt b y) (planeDir d)) = _
      rw [hψy, _root_.map_smul]; rfl
    have hkpos : 1 ≤ k := le_trans (by norm_num) m.stage.includeData.1.raw.small.1
    have hkcast : ((m.stage.includeData.1.raw.k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      change ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ)
      rw [Nat.cast_sub hkpos, Nat.cast_one]; ring
    rw [hte_eq]
    refine (floerTailNorm_le_of_jetPow (C := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B))
      (by positivity) ((hη_mem.2.2 d).2 b) fun G hG => ?_).2
    have ha := axisMulJet_tail (m := m.stage.includeData.1.raw.k - 1)
      (δ := m.stage.includeData.1.raw.δ) (N := P.mt.choice.cut)
      hB hψb_cd (fun r hr s _ => hψb_bd r hr s) hG
    refine ⟨_, ha.1, ?_⟩
    simpa only [hkcast, mul_pow] using ha.2
  rw [hpatches]
  have hp_nn : 0 ≤ ∑ j, chartSobolevNormVec (P.mt.choice.patch j).region (m.stage.includeData.1.raw.k - 1) 2
      ((P.mt.choice.patch j).expr (fun y => η y (planeDir d))) :=
    Finset.sum_nonneg fun _ _ => chartSobolevNormVec_nonneg'' _ _
  have ht_nn : 0 ≤ ∑ b : Bool, floerTailNorm (m.stage.includeData.1.raw.k - 1) m.stage.includeData.1.raw.δ
      P.mt.choice.cut (m.stage.includeData.1.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d))) :=
    Finset.sum_nonneg fun _ _ => floerTailNorm_nonneg'' _
  have ht_le : (∑ b : Bool, floerTailNorm (m.stage.includeData.1.raw.k - 1) m.stage.includeData.1.raw.δ
        P.mt.choice.cut (m.stage.includeData.1.raw.tubeExpr b (P.mt.choice.tube b)
          (fun y => (ψ (y 1) • η y) (planeDir d)))) ≤
      ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)) *
        ∑ b : Bool, floerTailNorm (m.stage.includeData.1.raw.k - 1) m.stage.includeData.1.raw.δ
          P.mt.choice.cut (m.stage.includeData.1.raw.tubeExpr b (P.mt.choice.tube b)
            (fun y => η y (planeDir d))) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => htail b
  have hc_nn : 0 ≤ (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) := by positivity
  have hmul_p : 0 ≤ ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)) *
      ∑ j, chartSobolevNormVec (P.mt.choice.patch j).region (m.stage.includeData.1.raw.k - 1) 2
        ((P.mt.choice.patch j).expr (fun y => η y (planeDir d))) :=
    mul_nonneg hc_nn hp_nn
  have hring : ∀ (a b c : ℝ), (1 + c) * (a + b) = (a + c * b) + (c * a + b) := fun a b c => by ring
  rw [hring]
  exact le_add_of_le_of_nonneg (add_le_add_left ht_le _) (add_nonneg hmul_p ht_nn)

/-- Explicit operator-norm bound for `PieceOps.diagAxisMulY`. -/
theorem diagAxisMulY_norm_le {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {C : FloerCompactStabilization m}
    {R₀ : ℕ} {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m C R₀ A_pos A_neg)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ1 : ∀ s : ℝ, |s| ≤ (R₀ : ℝ) + 2 → ψ s = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ s| ≤ B) :
    ‖(diagAxisMulY P ψ hψ hψ1 hB hψB).1‖ ≤ 1 + (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) :=
  diagAxisMulY_norm_le_of_rel P ψ hψ hψ1 hB hψB
    (diagAxisMulY P ψ hψ hψ1 hB hψB).1 (diagAxisMulY P ψ hψ hψ1 hB hψB).2

/-- Explicit operator-norm bound for `PieceOps.crossTailShiftY` with an explicit derivative bound `B`. -/
theorem crossTailShiftY_norm_le {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m_src : FloerModelledDatum T p₁ q₁ k δ} {C_src : FloerCompactStabilization m_src}
    {m_dst : FloerModelledDatum T p₂ q₂ k δ} {C_dst : FloerCompactStabilization m_dst}
    {R₀ : ℕ} {A_pos₁ : FloerTube p₁} {A_neg₁ : FloerTube q₁}
    {A_pos₂ : FloerTube p₂} {A_neg₂ : FloerTube q₂}
    (P_src : AdaptedPiece m_src C_src R₀ A_pos₁ A_neg₁)
    (P_dst : AdaptedPiece m_dst C_dst R₀ A_pos₂ A_neg₂)
    (hSm_src : IsSmoothEndConstantAt m_src R₀) (hSm_dst : IsSmoothEndConstantAt m_dst R₀)
    (b_dst : Bool)
    (horb : floerOrbitAt p₁ q₁ (!b_dst) = floerOrbitAt p₂ q₂ b_dst)
    (htube : HEq (P_src.c.tube (!b_dst)) (P_dst.c.tube b_dst))
    (hJ_end : ∀ s₁ s₂ : ℝ, (R₀ : ℝ) < (if !b_dst then s₁ else -s₁) →
      (R₀ : ℝ) < (if b_dst then s₂ else -s₂) →
      m_dst.stage.path.J s₂ = m_src.stage.path.J s₁)
    (g u v : ℝ) (hu : (R₀ : ℝ) + 2 ≤ u) (huv : u ≤ v) (hv : (R₀ : ℝ) + 2 ≤ 2 * g - v)
    (ψ_out : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ_out)
    (hψ_supp : ∀ s : ℝ, s < u ∨ v < s → ψ_out s = 0)
    {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ_out s| ≤ B) :
    ‖(crossTailShiftY P_src P_dst hSm_src hSm_dst b_dst horb htube hJ_end
        g u v hu huv hv ψ_out hψ hψ_supp).1‖ ≤
      (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g)) := by
  have hOp_rel_orig := (crossTailShiftY P_src P_dst hSm_src hSm_dst b_dst horb htube hJ_end
      g u v hu huv hv ψ_out hψ hψ_supp).2
  generalize (crossTailShiftY P_src P_dst hSm_src hSm_dst b_dst horb htube hJ_end
      g u v hu huv hv ψ_out hψ hψ_supp).1 = op at hOp_rel_orig ⊢
  let x_src := m_src.stage.includeData.1
  let x_dst := m_dst.stage.includeData.1
  let s_shift : ℝ := if b_dst then 2 * g else -(2 * g)
  let ψ_dst : ℝ → ℝ := fun s => ψ_out (if b_dst then s else -s)
  let opRep : FloerForms x_src.raw → FloerForms x_dst.raw :=
    fun η y => ψ_dst (y 1) • η (y - !₂[0, s_shift])
  let K : ℝ := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g))
  have hK : 0 ≤ K := by positivity
  refine ContinuousLinearMap.opNorm_le_bound op hK fun w => ?_
  obtain ⟨η, hη⟩ := P_src.mt.isRealization.exists_rep w
  have hη_mem := P_src.mt.isRealization.rep_mem w η hη
  have hrel := hOp_rel_orig w η hη
  rw [P_dst.mt.isRealization.norm_rep _ _ hrel, P_src.mt.isRealization.norm_rep w η hη]
  unfold FloerNormChoice.targetNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  have hcut_dst : P_dst.mt.choice.cut = (R₀ : ℝ) + 1 := by rw [P_dst.mt_choice, P_dst.cut_eq]
  have hcut_src : P_src.mt.choice.cut = (R₀ : ℝ) + 1 := by rw [P_src.mt_choice, P_src.cut_eq]
  have hp0 : (∑ j, chartSobolevNormVec (P_dst.mt.choice.patch j).region (x_dst.raw.k - 1) 2
      ((P_dst.mt.choice.patch j).expr (fun y => opRep η y (planeDir d)))) = 0 := by
    refine Finset.sum_eq_zero fun j _ =>
      chartSobolevNormVec_zero_of_eq_zero (P_dst.mt.choice.patch j).isOpen_region _ fun y hy => ?_
    have hyb : |y 1| < (R₀ : ℝ) + 2 := by
      have hpb : ∀ (c' : FloerNormChoice x_dst.raw) (_ : c' = P_dst.c) (j' : Fin c'.m) (z : PlaneCoord),
          z ∈ (c'.patch j').region → |z 1| < (R₀ : ℝ) + 2 := by
        rintro _ rfl j' z hz; exact P_dst.patch_bound j' z hz
      exact hpb P_dst.mt.choice P_dst.mt_choice j y hy
    have hlt : (if b_dst then y 1 else -y 1) < u := by
      cases b_dst <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [(abs_lt.mp hyb).1, (abs_lt.mp hyb).2, hu]
    have hv0 : opRep η y (planeDir d) = 0 := by
      change (ψ_dst (y 1) • η (y - !₂[0, s_shift])) (planeDir d) = 0
      rw [ContinuousLinearMap.smul_apply, show ψ_dst (y 1) = 0 from hψ_supp _ (Or.inl hlt), zero_smul]
    simp only [FloerPatch.expr, hv0, map_zero]
  have htail_opp : floerTailNorm (k - 1) δ P_dst.mt.choice.cut
      (x_dst.raw.tubeExpr (!b_dst) (P_dst.mt.choice.tube (!b_dst))
        (fun y => opRep η y (planeDir d))) = 0 := by
    refine (floerTailNorm_zero_of_eq_zero fun y hy => ?_).2
    have hlt : (if b_dst then (reflectAt (!b_dst) y) 1 else -(reflectAt (!b_dst) y) 1) < u := by
      rw [reflectAt_not_coord1]
      have h1 : (R₀ : ℝ) + 1 < y 1 := by rwa [← hcut_dst]
      linarith [Nat.cast_nonneg (α := ℝ) R₀]
    have h0 : ψ_dst ((reflectAt (!b_dst) y) 1) = 0 := hψ_supp _ (Or.inl hlt)
    have hv0 : opRep η (reflectAt (!b_dst) y) (planeDir d) = 0 := by
      change ψ_dst ((reflectAt (!b_dst) y) 1) • (η (reflectAt (!b_dst) y - !₂[0, s_shift]) (planeDir d)) = 0
      rw [h0, zero_smul]
    simp only [FloerCylinderInput.tubeExpr, hv0, map_zero]
  have htail_match :
      floerTailNorm (k - 1) δ P_dst.mt.choice.cut
        (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
          (fun y => opRep η y (planeDir d))) ≤
      K * floerTailNorm (k - 1) δ P_src.mt.choice.cut
        (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
          (fun y => η y (planeDir d))) := by
    let A_dst : FloerTube (floerOrbitAt p₂ q₂ b_dst) := P_dst.mt.choice.tube b_dst
    have htube_mt : HEq (P_src.mt.choice.tube (!b_dst)) A_dst := by
      dsimp only [A_dst]; rw [P_src.mt_choice, P_dst.mt_choice]; exact htube
    rw [hcut_dst, hcut_src]
    have hte_src0 : IsFloerTail (k - 1) δ ((R₀ : ℝ) + 1)
        (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst)) (fun y => η y (planeDir d))) := by
      rw [← hcut_src]; exact (hη_mem.2.2 d).2 (!b_dst)
    -- Transfer `tubeExpr` across `horb, htube_mt`
    have hte_tr : ∀ {o₁ o₂ : FloerEnd T} (ho : o₁ = o₂) (A₁ : FloerTube o₁) (A₂ : FloerTube o₂)
        (_ : HEq A₁ A₂) (u : PlaneCoord → T.M) (f : PlaneCoord → T.E),
        IsFloerTail (k - 1) δ ((R₀ : ℝ) + 1) (fun y => mfderiv T.I 𝓘(ℝ, Fin A₁.n → ℝ) (A₁.log (y 0 : FloerTime)) (u y) (f y)) →
        IsFloerTail (k - 1) δ ((R₀ : ℝ) + 1) (fun y => mfderiv T.I 𝓘(ℝ, Fin A₂.n → ℝ) (A₂.log (y 0 : FloerTime)) (u y) (f y)) ∧
        floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1) (fun y => mfderiv T.I 𝓘(ℝ, Fin A₂.n → ℝ) (A₂.log (y 0 : FloerTime)) (u y) (f y)) =
        floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1) (fun y => mfderiv T.I 𝓘(ℝ, Fin A₁.n → ℝ) (A₁.log (y 0 : FloerTime)) (u y) (f y)) := by
      intro o₁ o₂ ho A₁ A₂ hA u f hf; subst ho; cases eq_of_heq hA; exact ⟨hf, rfl⟩
    obtain ⟨hte_src, hnorm_tr⟩ := hte_tr horb (P_src.mt.choice.tube (!b_dst)) A_dst htube_mt
      (fun y => x_src.raw.map.outward (!b_dst) y)
      (fun y => η (reflectAt (!b_dst) y) (planeDir d)) hte_src0
    have hsh := floerTailNorm_cutoff_refShift_le (n := A_dst.n) (m := k - 1)
      (δ := δ) (N := (R₀ : ℝ) + 1) (g := g) (u := u) (v := v) (B := B)
      x_src.raw.small.2.1.le hB (by linarith) huv (by linarith) hψ hψ_supp hψB hte_src
    have hkpos : 1 ≤ k := le_trans (by norm_num) x_src.raw.small.1
    have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub hkpos, Nat.cast_one]; ring
    have hcongr : ∀ y ∈ endStrip ((R₀ : ℝ) + 1),
        x_dst.raw.tubeExpr b_dst A_dst (fun z => opRep η z (planeDir d)) y =
          ψ_out (y 1) • (mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log ((refShift g y) 0 : FloerTime))
            (x_src.raw.map.outward (!b_dst) (refShift g y))
            (η (reflectAt (!b_dst) (refShift g y)) (planeDir d))) := by
      intro y hy
      have hy1 : (R₀ : ℝ) + 1 < y 1 := hy
      by_cases hband : u ≤ y 1 ∧ y 1 ≤ v
      · have hmap_eq : x_dst.raw.map.outward b_dst y = x_src.raw.map.outward (!b_dst) (refShift g y) := by
          have h1 : x_dst.raw.map.outward b_dst y = (floerOrbitAt p₂ q₂ b_dst).loop (y 0 : FloerTime) := by
            have habs : |(reflectAt b_dst y) 1| = y 1 := by
              cases b_dst
              · rw [reflectAt_false_one, abs_neg, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) R₀])]
              · change |y 1| = y 1
                exact abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
            have hh := hSm_dst.2 (reflectAt b_dst y) (by rw [habs]; linarith)
            cases b_dst
            · unfold FloerCylinderMap.outward at hh
              simp only [↓reduceIte, reflectAt_false_zero, reflectAt_false_one] at hh
              have hneg : ¬ (0 ≤ -y 1) := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
              simpa only [FloerCylinderMap.outward, Bool.false_eq_true, ↓reduceIte,
                floerOrbitAt, hneg] using hh
            · have hpos : 0 ≤ y 1 := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
              simpa only [FloerCylinderMap.outward, reflectAt, ↓reduceIte,
                floerOrbitAt, hpos] using hh
          have h2 : x_src.raw.map.outward (!b_dst) (refShift g y) =
              (floerOrbitAt p₁ q₁ (!b_dst)).loop ((refShift g y) 0 : FloerTime) := by
            have hy_sh : (R₀ : ℝ) + 2 ≤ (refShift g y) 1 := by
              change (R₀ : ℝ) + 2 ≤ 2 * g - y 1; linarith [hband.2]
            have habs : |(reflectAt (!b_dst) (refShift g y)) 1| = (refShift g y) 1 := by
              cases b_dst
              · change |(refShift g y) 1| = (refShift g y) 1
                exact abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
              · rw [Bool.not_true, reflectAt_false_one, abs_neg,
                  abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) R₀])]
            have hh := hSm_src.2 (reflectAt (!b_dst) (refShift g y)) (by rw [habs]; linarith)
            cases b_dst
            · have hpos : 0 ≤ (refShift g y) 1 := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
              simpa only [FloerCylinderMap.outward, reflectAt, Bool.not_false, ↓reduceIte,
                floerOrbitAt, hpos] using hh
            · unfold FloerCylinderMap.outward at hh
              simp only [Bool.not_true, ↓reduceIte, reflectAt_false_zero, reflectAt_false_one] at hh
              have hneg : ¬ (0 ≤ -(refShift g y) 1) := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
              simpa only [FloerCylinderMap.outward, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                floerOrbitAt, hneg] using hh
          have h0 : ((refShift g y) 0 : FloerTime) = (y 0 : FloerTime) := rfl
          rw [h1, h2, h0, horb]
        have hψ_eq : ψ_dst ((reflectAt b_dst y) 1) = ψ_out (y 1) := by
          cases b_dst
          · simp only [ψ_dst, Bool.false_eq_true, ↓reduceIte, reflectAt_false_one, neg_neg]
          · simp only [ψ_dst, ↓reduceIte, reflectAt]
        have hsh_eq : reflectAt b_dst y - !₂[0, s_shift] = reflectAt (!b_dst) (refShift g y) :=
          reflectAt_shift_eq_refShift b_dst g y
        have h0 : ((refShift g y) 0 : FloerTime) = (y 0 : FloerTime) := rfl
        change (mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log (y 0 : FloerTime))
          (x_dst.raw.map.outward b_dst y))
          (ψ_dst ((reflectAt b_dst y) 1) •
            η (reflectAt b_dst y - !₂[0, s_shift]) (planeDir d)) = _
        rw [hψ_eq, hsh_eq, hmap_eq, h0, _root_.map_smul]
      · have hor : y 1 < u ∨ v < y 1 := by by_contra h; push_neg at h; exact hband h
        have hψ0 : ψ_out (y 1) = 0 := hψ_supp (y 1) hor
        have hψd0 : ψ_dst ((reflectAt b_dst y) 1) = 0 := by
          cases b_dst
          · simp only [ψ_dst, Bool.false_eq_true, ↓reduceIte, reflectAt_false_one, neg_neg, hψ0]
          · simp only [ψ_dst, ↓reduceIte, reflectAt, hψ0]
        have hv0 : opRep η (reflectAt b_dst y) (planeDir d) = 0 := by
          change (ψ_dst ((reflectAt b_dst y) 1) • η (reflectAt b_dst y - !₂[0, s_shift])) (planeDir d) = 0
          rw [ContinuousLinearMap.smul_apply, hψd0, zero_smul]
        simp only [FloerCylinderInput.tubeExpr, hv0, hψ0, zero_smul, map_zero]
    rw [(floerTailNorm_eq_of_eq_on hcongr).2]
    have htr_eq : floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1)
        (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst)) (fun y => η y (planeDir d))) =
        floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1)
          (fun y => mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log (y 0 : FloerTime))
            (x_src.raw.map.outward (!b_dst) y) (η (reflectAt (!b_dst) y) (planeDir d))) :=
      hnorm_tr.symm
    rw [htr_eq]
    have hK_eq : (((k - 1 : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g)) = K := by
      dsimp only [K]; rw [hkcast]
    rw [← hK_eq]
    exact hsh.2
  unfold FloerNormChoice.alongNorm
  dsimp only [x_dst, x_src] at hp0 htail_opp htail_match ⊢
  rw [hp0, zero_add, Fintype.sum_bool]
  have hsrc_le : floerTailNorm (k - 1) δ P_src.mt.choice.cut
      (m_src.stage.includeData.1.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst)) (fun y => η y (planeDir d))) ≤
      P_src.mt.choice.alongNorm (m_src.stage.includeData.1.raw.k - 1) m_src.stage.includeData.1.raw.δ
        (fun y => η y (planeDir d)) := by
    unfold FloerNormChoice.alongNorm
    have h1 : floerTailNorm (k - 1) δ P_src.mt.choice.cut
        (m_src.stage.includeData.1.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst)) (fun y => η y (planeDir d))) ≤
        ∑ b : Bool, floerTailNorm (m_src.stage.includeData.1.raw.k - 1) m_src.stage.includeData.1.raw.δ
          P_src.mt.choice.cut
          (m_src.stage.includeData.1.raw.tubeExpr b (P_src.mt.choice.tube b) (fun y => η y (planeDir d))) :=
      Finset.single_le_sum
        (f := fun b : Bool => floerTailNorm (m_src.stage.includeData.1.raw.k - 1)
          m_src.stage.includeData.1.raw.δ P_src.mt.choice.cut
          (m_src.stage.includeData.1.raw.tubeExpr b (P_src.mt.choice.tube b) (fun y => η y (planeDir d))))
        (fun _ _ => floerTailNorm_nonneg'' _) (Finset.mem_univ (!b_dst))
    exact le_add_of_nonneg_of_le
      (Finset.sum_nonneg fun _ _ => chartSobolevNormVec_nonneg'' _ _) h1
  cases b_dst
  · have h0 : floerTailNorm (k - 1) δ P_dst.mt.choice.cut
        (m_dst.stage.includeData.1.raw.tubeExpr true (P_dst.mt.choice.tube true) (fun y => opRep η y (planeDir d))) = 0 :=
      htail_opp
    change floerTailNorm (k - 1) δ P_dst.mt.choice.cut _ + floerTailNorm (k - 1) δ P_dst.mt.choice.cut _ ≤ _
    rw [h0, zero_add]; exact htail_match.trans (mul_le_mul_of_nonneg_left hsrc_le hK)
  · have h0 : floerTailNorm (k - 1) δ P_dst.mt.choice.cut
        (m_dst.stage.includeData.1.raw.tubeExpr false (P_dst.mt.choice.tube false) (fun y => opRep η y (planeDir d))) = 0 :=
      htail_opp
    change floerTailNorm (k - 1) δ P_dst.mt.choice.cut _ + floerTailNorm (k - 1) δ P_dst.mt.choice.cut _ ≤ _
    rw [h0, add_zero]; exact htail_match.trans (mul_le_mul_of_nonneg_left hsrc_le hK)

end PieceNormBounds

section TwoPieceCutoffs

/-- Two-piece partition of unity `chi1_2 + chi2_2 = 1` transitioning on `[-1/2, 1/2]`. -/
def chi1_2 (s : ℝ) : ℝ := stepUp (-1 / 2) s
def chi2_2 (s : ℝ) : ℝ := stepDown (-1 / 2) s

/-- Wide cutoffs equal to `1` on `supp chi_i` and transitioning halfway into the neck. -/
def gam1_2 (L s : ℝ) : ℝ := stepUp (-L / 2) s
def gam2_2 (L s : ℝ) : ℝ := stepDown (L / 2 - 1) s

theorem contDiff_chi1_2 : ContDiff ℝ ∞ chi1_2 := contDiff_stepUp _
theorem contDiff_chi2_2 : ContDiff ℝ ∞ chi2_2 := contDiff_stepDown _
theorem contDiff_gam1_2 (L : ℝ) : ContDiff ℝ ∞ (gam1_2 L) := contDiff_stepUp _
theorem contDiff_gam2_2 (L : ℝ) : ContDiff ℝ ∞ (gam2_2 L) := contDiff_stepDown _

theorem chi_2_sum_one (s : ℝ) : chi1_2 s + chi2_2 s = 1 := by
  unfold chi1_2 chi2_2 stepDown; ring

theorem chi1_2_zero_of_le {s : ℝ} (h : s ≤ -1 / 2) : chi1_2 s = 0 := stepUp_zero_of_le h
theorem chi1_2_one_of_le {s : ℝ} (h : 1 / 2 ≤ s) : chi1_2 s = 1 := stepUp_one_of_le (by linarith)
theorem chi2_2_one_of_le {s : ℝ} (h : s ≤ -1 / 2) : chi2_2 s = 1 := stepDown_one_of_le h
theorem chi2_2_zero_of_le {s : ℝ} (h : 1 / 2 ≤ s) : chi2_2 s = 0 := stepDown_zero_of_le (by linarith)

theorem gam1_2_zero_of_le {L s : ℝ} (h : s ≤ -L / 2) : gam1_2 L s = 0 := stepUp_zero_of_le h
theorem gam1_2_one_of_le {L s : ℝ} (h : -L / 2 + 1 ≤ s) : gam1_2 L s = 1 := stepUp_one_of_le h
theorem gam2_2_one_of_le {L s : ℝ} (h : s ≤ L / 2 - 1) : gam2_2 L s = 1 := stepDown_one_of_le h
theorem gam2_2_zero_of_le {L s : ℝ} (h : L / 2 ≤ s) : gam2_2 L s = 0 := stepDown_zero_of_le (by linarith)

theorem deriv_gam1_2_zero_outside {L s : ℝ} (h : s < -L / 2 ∨ -L / 2 + 1 < s) :
    deriv (gam1_2 L) s = 0 := deriv_stepUp_zero_outside h

theorem deriv_gam2_2_zero_outside {L s : ℝ} (h : s < L / 2 - 1 ∨ L / 2 < s) :
    deriv (gam2_2 L) s = 0 := by
  unfold gam2_2; rw [deriv_stepDown_eq, deriv_stepUp_zero_outside (by rcases h with h | h <;> [left; right] <;> linarith), neg_zero]

/-- Uniform derivative bound for `stepDown a` up to order `m`, independent of `a`. -/
theorem exists_stepDown_deriv_bound (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : ℝ) (r : ℕ), r ≤ m → ∀ s : ℝ, |iteratedDeriv r (stepDown a) s| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_stepUp_deriv_bound m
  refine ⟨B + 1, by positivity, fun a r hr s => ?_⟩
  cases r with
  | zero =>
    rw [iteratedDeriv_zero, abs_of_nonneg (stepDown_nonneg a s)]
    have h1 := stepDown_le_one a s
    linarith
  | succ r' =>
    have hderiv : deriv (stepDown a) = fun t => -deriv (stepUp a) t := funext (deriv_stepDown_eq a)
    have h1 : iteratedDeriv (r' + 1) (stepDown a) s = iteratedDeriv r' (deriv (stepDown a)) s :=
      congrFun iteratedDeriv_succ' s
    rw [h1, hderiv, iteratedDeriv_neg, abs_neg]
    have h2 : iteratedDeriv r' (deriv (stepUp a)) s = iteratedDeriv (r' + 1) (stepUp a) s :=
      (congrFun iteratedDeriv_succ' s).symm
    rw [h2]
    linarith [hB a (r' + 1) hr s]

end TwoPieceCutoffs

section TailCutOperator

variable {T : FloerTarget}

private def mkTargetCLM'
    {x₂ : FloerOperatorDatum} {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F₁ : Type} [AddCommGroup F₁] [Module ℝ F₁]
    {carr₁ : Set F₁} {norm₁ : F₁ → ℝ} {rel₁ : E₁ → F₁ → Prop}
    (hR₁ : IsClassRealization E₁ rel₁ carr₁ norm₁)
    (mt₂ : FloerTargetModel x₂ E₂)
    (opRep : F₁ → FloerForms x₂.raw)
    (hadd : ∀ f g, opRep (f + g) = opRep f + opRep g)
    (hsmul : ∀ (r : ℝ) f, opRep (r • f) = r • opRep f)
    (hmem : ∀ f ∈ carr₁, opRep f ∈ mt₂.choice.targetCarrier)
    (hae : ∀ f g, (∀ v : E₁, rel₁ v f → rel₁ v g → AEEqOnPlane (opRep f) (opRep g)))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f ∈ carr₁, mt₂.choice.targetNorm (opRep f) ≤ C * norm₁ f) :
    {T : E₁ →L[ℝ] E₂ // ‖T‖ ≤ C ∧ ∀ v f, rel₁ v f → mt₂.rel (T v) (opRep f)} := by
  have hex : ∀ v : E₁, ∃ u : E₂, ∀ f, rel₁ v f → mt₂.rel u (opRep f) := by
    intro v
    obtain ⟨f₀, hf₀⟩ := hR₁.exists_rep v
    obtain ⟨u, hu⟩ := mt₂.isRealization.surj (opRep f₀) (hmem f₀ (hR₁.rep_mem v f₀ hf₀))
    refine ⟨u, fun f hf => ?_⟩
    exact mt₂.ae_rep u (opRep f₀) (opRep f) hu (hae f₀ f v hf₀ hf) (hmem f (hR₁.rep_mem v f hf))
  let toFun : E₁ → E₂ := fun v => Classical.choose (hex v)
  have hrel : ∀ v f, rel₁ v f → mt₂.rel (toFun v) (opRep f) :=
    fun v f hf => Classical.choose_spec (hex v) f hf
  let lin : E₁ →ₗ[ℝ] E₂ :=
    { toFun := toFun
      map_add' := fun v₁ v₂ => by
        obtain ⟨f₁, hf₁⟩ := hR₁.exists_rep v₁
        obtain ⟨f₂, hf₂⟩ := hR₁.exists_rep v₂
        have hsum := hrel (v₁ + v₂) (f₁ + f₂) (hR₁.rel_add v₁ v₂ f₁ f₂ hf₁ hf₂)
        rw [hadd] at hsum
        exact mt₂.rel_injective hsum (mt₂.isRealization.rel_add _ _ _ _ (hrel v₁ f₁ hf₁) (hrel v₂ f₂ hf₂))
      map_smul' := fun r v => by
        obtain ⟨f, hf⟩ := hR₁.exists_rep v
        have hsm := hrel (r • v) (r • f) (hR₁.rel_smul r v f hf)
        rw [hsmul] at hsm
        exact mt₂.rel_injective hsm (mt₂.isRealization.rel_smul r _ _ (hrel v f hf)) }
  have hnorm : ∀ v : E₁, ‖lin v‖ ≤ C * ‖v‖ := by
    intro v
    obtain ⟨f, hf⟩ := hR₁.exists_rep v
    change ‖toFun v‖ ≤ C * ‖v‖
    rw [mt₂.isRealization.norm_rep (toFun v) (opRep f) (hrel v f hf), hR₁.norm_rep v f hf]
    exact hbound f (hR₁.rep_mem v f hf)
  refine ⟨lin.mkContinuous C hnorm, LinearMap.mkContinuous_norm_le lin hC hnorm, hrel⟩

/-- Same-piece tail cutoff operator `P.Y →L[ℝ] P.Y` multiplying representatives by
`ψ_out (if b then y 1 else -y 1)` supported in `{s ≥ u}` (`u ≥ R₀ + 2`), together with its
operator-norm bound and pointwise tail-decay estimate for `u → ∞`. -/
theorem exists_tailCutMulY {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {C : FloerCompactStabilization m}
    {R₀ : ℕ} {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m C R₀ A_pos A_neg) (b : Bool) (u : ℝ) (hu : (R₀ : ℝ) + 2 ≤ u)
    (ψ_out : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ_out)
    (hψ_supp : ∀ s : ℝ, s < u → ψ_out s = 0)
    {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ_out s| ≤ B) :
    ∃ op : P.Y →L[ℝ] P.Y,
      ‖op‖ ≤ (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) ∧
      (∀ w η, P.mt.rel w η →
        P.mt.rel (op w) (fun y => ψ_out (if b then y 1 else -y 1) • η y)) ∧
      ∀ (w : P.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), P.mt.rel w η →
        ∀ (G : Fin 2 → Fin (P.mt.choice.tube b).n → ℕ × ℕ → PlaneCoord → ℝ),
          (∀ d : Fin 2,
            FloerTailJet (k - 1) P.mt.choice.cut
              (m.stage.includeData.1.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d))) (G d) ∧
            floerTailJetPow (k - 1) δ P.mt.choice.cut (G d) < ⊤) →
          ‖op w‖ ≤ ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)) *
            ∑ d : Fin 2, Real.sqrt (floerTailJetPow (k - 1) δ u (G d)).toReal := by
  let x := m.stage.includeData.1
  let ψ : ℝ → ℝ := fun s => ψ_out (if b then s else -s)
  let opRep : FloerForms x.raw → FloerForms x.raw := fun η y => ψ (y 1) • η y
  let K : ℝ := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)
  have hK : 0 ≤ K := by positivity
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    cases b
    · exact hψ.comp contDiff_neg
    · exact hψ
  have hcut : P.mt.choice.cut = (R₀ : ℝ) + 1 := by rw [P.mt_choice, P.cut_eq]
  have hkpos : 1 ≤ k := le_trans (by norm_num) x.raw.small.1
  have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub hkpos, Nat.cast_one]; ring
  have hmem_and_bound : ∀ η ∈ P.mt.choice.targetCarrier,
      opRep η ∈ P.mt.choice.targetCarrier ∧
      P.mt.choice.targetNorm (opRep η) ≤ K * P.mt.choice.targetNorm η ∧
      ∀ (G : Fin 2 → Fin (P.mt.choice.tube b).n → ℕ × ℕ → PlaneCoord → ℝ),
        (∀ d : Fin 2,
          FloerTailJet (k - 1) P.mt.choice.cut
            (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d))) (G d) ∧
          floerTailJetPow (k - 1) δ P.mt.choice.cut (G d) < ⊤) →
        P.mt.choice.targetNorm (opRep η) ≤ K *
          ∑ d : Fin 2, Real.sqrt (floerTailJetPow (k - 1) δ u (G d)).toReal := by
    intro η hη
    have hper : IsPeriodicAE (opRep η) := by
      filter_upwards [hη.1] with y hy
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      simp only [opRep, h1, hy]
    have hanti : AntiLinearForm x.raw (opRep η) := by
      filter_upwards [hη.2.1] with y hy v
      simp only [opRep, x, ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
    have hcomp : ∀ d : Fin 2,
        x.raw.IsLocalSobolev (x.raw.k - 1) (fun y => opRep η y (planeDir d)) ∧
        (∀ b' : Bool, IsFloerTail (x.raw.k - 1) x.raw.δ P.mt.choice.cut
          (x.raw.tubeExpr b' (P.mt.choice.tube b') (fun y => opRep η y (planeDir d)))) ∧
        P.mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => opRep η y (planeDir d)) ≤
          K * P.mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => η y (planeDir d)) ∧
        ∀ (Gd : Fin (P.mt.choice.tube b).n → ℕ × ℕ → PlaneCoord → ℝ),
          FloerTailJet (k - 1) P.mt.choice.cut
            (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d))) Gd →
          floerTailJetPow (k - 1) δ P.mt.choice.cut Gd < ⊤ →
          P.mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => opRep η y (planeDir d)) ≤
            K * Real.sqrt (floerTailJetPow (k - 1) δ u Gd).toReal := by
      intro d
      have hloc_d : x.raw.IsLocalSobolev (x.raw.k - 1) (fun y => opRep η y (planeDir d)) := by
        have heq : (fun y => opRep η y (planeDir d)) =
            fun y => ψ (y 1) • (η (y - !₂[0, 0]) (planeDir d)) := by
          funext y; have h0 : y - !₂[0, 0] = y := by ext j; fin_cases j <;> simp
          simp only [opRep, h0]; rfl
        rw [heq]
        exact isLocalSobolev_shiftCutoff (X_a := x.raw) (X_b := x.raw) rfl rfl (x.raw.k - 1) 0
          hψ_cd isOpen_univ (subset_univ _) (fun _ _ _ => by simp) (hη.2.2 d).1
      have hp0 : (∑ j, chartSobolevNormVec (P.mt.choice.patch j).region (x.raw.k - 1) 2
          ((P.mt.choice.patch j).expr (fun y => opRep η y (planeDir d)))) = 0 := by
        refine Finset.sum_eq_zero fun j _ =>
          chartSobolevNormVec_zero_of_eq_zero (P.mt.choice.patch j).isOpen_region _ fun y hy => ?_
        have hyb : |y 1| < (R₀ : ℝ) + 2 := by
          have hpb : ∀ (c' : FloerNormChoice x.raw) (_ : c' = P.c) (j' : Fin c'.m) (z : PlaneCoord),
              z ∈ (c'.patch j').region → |z 1| < (R₀ : ℝ) + 2 := by
            rintro _ rfl j' z hz; exact P.patch_bound j' z hz
          exact hpb P.mt.choice P.mt_choice j y hy
        have hlt : (if b then y 1 else -y 1) < u := by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [(abs_lt.mp hyb).1, (abs_lt.mp hyb).2, hu]
        have hv0 : opRep η y (planeDir d) = 0 := by
          change (ψ (y 1) • η y) (planeDir d) = 0
          rw [ContinuousLinearMap.smul_apply, show ψ (y 1) = 0 from hψ_supp _ hlt, zero_smul]
        simp only [FloerPatch.expr, hv0, map_zero]
      have htail_opp : IsFloerTail (k - 1) δ P.mt.choice.cut
            (x.raw.tubeExpr (!b) (P.mt.choice.tube (!b)) (fun y => opRep η y (planeDir d))) ∧
          floerTailNorm (k - 1) δ P.mt.choice.cut
            (x.raw.tubeExpr (!b) (P.mt.choice.tube (!b)) (fun y => opRep η y (planeDir d))) = 0 := by
        refine floerTailNorm_zero_of_eq_zero fun y hy => ?_
        have hlt : (if b then (reflectAt (!b) y) 1 else -(reflectAt (!b) y) 1) < u := by
          rw [reflectAt_not_coord1]
          have h1 : (R₀ : ℝ) + 1 < y 1 := by rwa [← hcut]
          linarith [Nat.cast_nonneg (α := ℝ) R₀]
        have h0 : ψ ((reflectAt (!b) y) 1) = 0 := hψ_supp _ hlt
        have hv0 : opRep η (reflectAt (!b) y) (planeDir d) = 0 := by
          change (ψ ((reflectAt (!b) y) 1) • η (reflectAt (!b) y)) (planeDir d) = 0
          rw [ContinuousLinearMap.smul_apply, h0, zero_smul]
        simp only [FloerCylinderInput.tubeExpr, hv0, map_zero]
      have hte_eq : x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => opRep η y (planeDir d)) =
          fun y => ψ_out (y 1) • x.raw.tubeExpr b (P.mt.choice.tube b) (fun z => η z (planeDir d)) y := by
        funext y
        have hψy : ψ ((reflectAt b y) 1) = ψ_out (y 1) := by
          cases b
          · simp only [ψ, Bool.false_eq_true, ↓reduceIte, reflectAt_false_one, neg_neg]
          · simp only [ψ, ↓reduceIte, reflectAt]
        change (mfderiv x.raw.target.I 𝓘(ℝ, Fin (P.mt.choice.tube b).n → ℝ)
          ((P.mt.choice.tube b).log (y 0 : FloerTime)) (x.raw.map.outward b y))
          (ψ ((reflectAt b y) 1) • η (reflectAt b y) (planeDir d)) = _
        rw [hψy, _root_.map_smul]; rfl
      have hte_b : IsFloerTail (k - 1) δ P.mt.choice.cut
          (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d))) := (hη.2.2 d).2 b
      have hmul_b : IsFloerTail (k - 1) δ P.mt.choice.cut
            (fun y => ψ_out (y 1) • x.raw.tubeExpr b (P.mt.choice.tube b) (fun z => η z (planeDir d)) y) ∧
          floerTailNorm (k - 1) δ P.mt.choice.cut
            (fun y => ψ_out (y 1) • x.raw.tubeExpr b (P.mt.choice.tube b) (fun z => η z (planeDir d)) y) ≤
            K * floerTailNorm (k - 1) δ P.mt.choice.cut
              (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d))) := by
        refine floerTailNorm_le_of_jetPow hK hte_b fun G hG => ?_
        have ha := axisMulJet_tail (m := k - 1) (δ := δ) (N := P.mt.choice.cut)
          hB hψ (fun r hr s _ => hψB r hr s) hG
        refine ⟨_, ha.1, ?_⟩
        have hKsq : K ^ 2 = (((k - 1 : ℕ) : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (k - 1) * B) ^ 2 := by
          dsimp only [K]; rw [hkcast]; ring
        rw [hKsq]; exact ha.2
      have htail_all : ∀ b' : Bool, IsFloerTail (x.raw.k - 1) x.raw.δ P.mt.choice.cut
          (x.raw.tubeExpr b' (P.mt.choice.tube b') (fun y => opRep η y (planeDir d))) := fun b' => by
        by_cases hb' : b' = b
        · subst hb'; rw [hte_eq]; exact hmul_b.1
        · have hb'' : b' = !b := by cases b <;> cases b' <;> simp_all
          subst hb''; exact htail_opp.1
      have hal_eq : P.mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => opRep η y (planeDir d)) =
          floerTailNorm (k - 1) δ P.mt.choice.cut
            (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => opRep η y (planeDir d))) := by
        unfold FloerNormChoice.alongNorm
        rw [hp0, zero_add, Fintype.sum_bool]
        cases b
        · have h0 : floerTailNorm (k - 1) δ P.mt.choice.cut
              (m.stage.includeData.1.raw.tubeExpr true (P.mt.choice.tube true) (fun y => opRep η y (planeDir d))) = 0 :=
            htail_opp.2
          change floerTailNorm (k - 1) δ P.mt.choice.cut _ + floerTailNorm (k - 1) δ P.mt.choice.cut _ = _
          rw [h0, zero_add]
        · have h0 : floerTailNorm (k - 1) δ P.mt.choice.cut
              (m.stage.includeData.1.raw.tubeExpr false (P.mt.choice.tube false) (fun y => opRep η y (planeDir d))) = 0 :=
            htail_opp.2
          change floerTailNorm (k - 1) δ P.mt.choice.cut _ + floerTailNorm (k - 1) δ P.mt.choice.cut _ = _
          rw [h0, add_zero]
      have hbd_full : P.mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => opRep η y (planeDir d)) ≤
          K * P.mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => η y (planeDir d)) := by
        rw [hal_eq, hte_eq]
        refine hmul_b.2.trans (mul_le_mul_of_nonneg_left ?_ hK)
        unfold FloerNormChoice.alongNorm
        have h1 : floerTailNorm (k - 1) δ P.mt.choice.cut
            (m.stage.includeData.1.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d))) ≤
            ∑ b' : Bool, floerTailNorm (m.stage.includeData.1.raw.k - 1) m.stage.includeData.1.raw.δ
              P.mt.choice.cut
              (m.stage.includeData.1.raw.tubeExpr b' (P.mt.choice.tube b') (fun y => η y (planeDir d))) :=
          Finset.single_le_sum
            (f := fun b' : Bool => floerTailNorm (m.stage.includeData.1.raw.k - 1)
              m.stage.includeData.1.raw.δ P.mt.choice.cut
              (m.stage.includeData.1.raw.tubeExpr b' (P.mt.choice.tube b') (fun y => η y (planeDir d))))
            (fun _ _ => floerTailNorm_nonneg'' _) (Finset.mem_univ b)
        exact le_add_of_nonneg_of_le
          (Finset.sum_nonneg fun _ _ => chartSobolevNormVec_nonneg'' _ _) h1
      have hbd_u : ∀ (Gd : Fin (P.mt.choice.tube b).n → ℕ × ℕ → PlaneCoord → ℝ),
          FloerTailJet (k - 1) P.mt.choice.cut
            (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d))) Gd →
          floerTailJetPow (k - 1) δ P.mt.choice.cut Gd < ⊤ →
          P.mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => opRep η y (planeDir d)) ≤
            K * Real.sqrt (floerTailJetPow (k - 1) δ u Gd).toReal := by
        intro Gd hGd hfinGd
        rw [hal_eq, hte_eq]
        have hsupp := floerTailNorm_axisMul_supp_le (n := (P.mt.choice.tube b).n) (m := k - 1)
          (δ := δ) (N := P.mt.choice.cut) (u := u) hB (by rw [hcut]; linarith)
          hψ hψ_supp hψB hGd hfinGd
        have hKsq : K ^ 2 = (((k - 1 : ℕ) : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (k - 1) * B) ^ 2 := by
          dsimp only [K]; rw [hkcast]; ring
        have hsq : (floerTailNorm (k - 1) δ P.mt.choice.cut
            (fun y => ψ_out (y 1) • x.raw.tubeExpr b (P.mt.choice.tube b) (fun z => η z (planeDir d)) y)) ^ 2 ≤
            (K * Real.sqrt (floerTailJetPow (k - 1) δ u Gd).toReal) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, hKsq]
          exact hsupp.2
        have hlhs_nn : 0 ≤ floerTailNorm (k - 1) δ P.mt.choice.cut
            (fun y => ψ_out (y 1) • x.raw.tubeExpr b (P.mt.choice.tube b) (fun z => η z (planeDir d)) y) :=
          floerTailNorm_nonneg'' _
        have hrhs_nn : 0 ≤ K * Real.sqrt (floerTailJetPow (k - 1) δ u Gd).toReal := by positivity
        nlinarith
      exact ⟨hloc_d, htail_all, hbd_full, hbd_u⟩
    refine ⟨⟨hper, hanti, fun d => ⟨(hcomp d).1, (hcomp d).2.1⟩⟩, ?_, ?_⟩
    · unfold FloerNormChoice.targetNorm; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun d _ => (hcomp d).2.2.1
    · intro G hG
      unfold FloerNormChoice.targetNorm; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun d _ => (hcomp d).2.2.2 (G d) (hG d).1 (hG d).2
  obtain ⟨op, hop_norm, hop_rel⟩ := mkTargetCLM' P.mt.isRealization P.mt opRep
    (fun f g => by funext y; simp [opRep, smul_add])
    (fun r f => by funext y; ext v; simp only [opRep, Pi.smul_apply, ContinuousLinearMap.smul_apply]; exact smul_comm _ _ _)
    (fun f hf => (hmem_and_bound f hf).1)
    (fun f g w hf hg => by
      have hae : AEEqOnPlane f g := targetModel_rel_ae_eq P.mt hf hg
      filter_upwards [hae] with y hy; simp only [opRep, hy])
    K hK (fun f hf => (hmem_and_bound f hf).2.1)
  refine ⟨op, hop_norm, hop_rel, fun w η hη G hG => ?_⟩
  rw [P.mt.isRealization.norm_rep (op w) (opRep η) (hop_rel w η hη)]
  exact (hmem_and_bound η (P.mt.isRealization.rep_mem w η hη)).2.2 G hG

/-- Uniform tail-cut decay for a single element `w : P.Y`: as the cutoff threshold `u → ∞`,
`‖op w‖ → 0` uniformly over all smooth `ψ_out` supported in `[u, ∞)` with derivative bound `B`. -/
theorem exists_tailCut_small_pointwise {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {C : FloerCompactStabilization m}
    {R₀ : ℕ} {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m C R₀ A_pos A_neg) (b : Bool)
    {B : ℝ} (hB : 0 ≤ B) (w : P.Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ U₀ : ℝ, (R₀ : ℝ) + 2 ≤ U₀ ∧ ∀ (u : ℝ) (hu : U₀ ≤ u)
      (ψ_out : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ_out)
      (hψ_supp : ∀ s : ℝ, s < u → ψ_out s = 0)
      (hψB : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ_out s| ≤ B)
      (op : P.Y →L[ℝ] P.Y),
      (∀ w' η', P.mt.rel w' η' →
        P.mt.rel (op w') (fun y => ψ_out (if b then y 1 else -y 1) • η' y)) →
      ‖op w‖ < ε := by
  obtain ⟨η, hη⟩ := P.mt.isRealization.exists_rep w
  have hmem := P.mt.isRealization.rep_mem w η hη
  have hexG : ∀ d : Fin 2, ∃ Gd : Fin (P.mt.choice.tube b).n → ℕ × ℕ → PlaneCoord → ℝ,
      FloerTailJet (k - 1) P.mt.choice.cut
        (m.stage.includeData.1.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d))) Gd ∧
      floerTailJetPow (k - 1) δ P.mt.choice.cut Gd < ⊤ :=
    fun d => (hmem.2.2 d).2 b
  choose G hG_jet hG_fin using hexG
  let K : ℝ := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)
  have hK : 0 ≤ K := by positivity
  have hlim : Filter.Tendsto
      (fun u : ℝ => K * ∑ d : Fin 2, Real.sqrt (floerTailJetPow (k - 1) δ u (G d)).toReal)
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = K * ∑ _d : Fin 2, Real.sqrt (0 : ℝ) := by simp
    rw [h0]
    refine Filter.Tendsto.const_mul K (tendsto_finset_sum Finset.univ fun d _ => ?_)
    exact (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_floerTailJetPow_toReal_atTop (fun i ab hab => (hG_jet d i ab hab).2.2) (hG_fin d))
  obtain ⟨U₁, hU₁⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max ((R₀ : ℝ) + 2) U₁, le_max_left _ _, fun u hu ψ_out hψ hψ_supp hψB op hop_rel => ?_⟩
  have hu2 : (R₀ : ℝ) + 2 ≤ u := (le_max_left _ _).trans hu
  obtain ⟨op', _, hop'_rel, hop'_bd⟩ := exists_tailCutMulY P b u hu2 ψ_out hψ hψ_supp hB hψB
  have heq : op w = op' w := P.mt.rel_injective (hop_rel w η hη) (hop'_rel w η hη)
  rw [heq]
  exact lt_of_le_of_lt (hop'_bd w η hη G fun d => ⟨hG_jet d, hG_fin d⟩)
    (hU₁ u ((le_max_right _ _).trans hu))

/-- Uniform tail-cut decay along a continuous family `w : unitInterval → P.Y`. -/
theorem exists_tailCut_small_uniform {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {C : FloerCompactStabilization m}
    {R₀ : ℕ} {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m C R₀ A_pos A_neg) (b : Bool)
    {B : ℝ} (hB : 0 ≤ B) (w : unitInterval → P.Y) (hw : Continuous w) {ε : ℝ} (hε : 0 < ε) :
    ∃ U₀ : ℝ, (R₀ : ℝ) + 2 ≤ U₀ ∧ ∀ (u : ℝ) (hu : U₀ ≤ u)
      (ψ_out : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ_out)
      (hψ_supp : ∀ s : ℝ, s < u → ψ_out s = 0)
      (hψB : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ_out s| ≤ B)
      (op : P.Y →L[ℝ] P.Y),
      (∀ w' η', P.mt.rel w' η' →
        P.mt.rel (op w') (fun y => ψ_out (if b then y 1 else -y 1) • η' y)) →
      ∀ τ : unitInterval, ‖op (w τ)‖ < ε := by
  let K : ℝ := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)
  have hK : 0 ≤ K := by positivity
  let r : ℝ := ε / (2 * (K + 1))
  have hr : 0 < r := by positivity
  have hcov : (Set.univ : Set unitInterval) ⊆
      ⋃ τ : unitInterval, {σ : unitInterval | ‖w σ - w τ‖ < r} := fun σ _ =>
    Set.mem_iUnion.mpr ⟨σ, by simp [hr]⟩
  have hopen : ∀ τ : unitInterval, IsOpen {σ : unitInterval | ‖w σ - w τ‖ < r} := fun τ =>
    isOpen_lt (hw.sub continuous_const).norm continuous_const
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  have hexU : ∀ τ : unitInterval, ∃ Uτ : ℝ, (R₀ : ℝ) + 2 ≤ Uτ ∧ ∀ (u : ℝ) (hu : Uτ ≤ u)
      (ψ_out : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ_out)
      (hψ_supp : ∀ s : ℝ, s < u → ψ_out s = 0)
      (hψB : ∀ r' ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r' ψ_out s| ≤ B)
      (op : P.Y →L[ℝ] P.Y),
      (∀ w' η', P.mt.rel w' η' →
        P.mt.rel (op w') (fun y => ψ_out (if b then y 1 else -y 1) • η' y)) →
      ‖op (w τ)‖ < ε / 2 :=
    fun τ => exists_tailCut_small_pointwise P b hB (w τ) (half_pos hε)
  choose Uf hUf_ge hUf using hexU
  let U₀ : ℝ := max ((R₀ : ℝ) + 2) (S.sup' (by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : (0 : unitInterval) ∈ ⋃ i ∈ S, {σ : unitInterval | ‖w σ - w i‖ < r} := hS (Set.mem_univ 0)
    simp [hne] at h0) Uf)
  refine ⟨U₀, le_max_left _ _, fun u hu ψ_out hψ hψ_supp hψB op hop_rel τ => ?_⟩
  have hu2 : (R₀ : ℝ) + 2 ≤ u := (le_max_left _ _).trans hu
  obtain ⟨op', hop'_norm, hop'_rel, _⟩ := exists_tailCutMulY P b u hu2 ψ_out hψ hψ_supp hB hψB
  have hop_eq : op = op' := by
    ext v
    obtain ⟨η, hη⟩ := P.mt.isRealization.exists_rep v
    exact P.mt.rel_injective (hop_rel v η hη) (hop'_rel v η hη)
  have hmem : τ ∈ ⋃ i ∈ S, {σ : unitInterval | ‖w σ - w i‖ < r} := hS (Set.mem_univ τ)
  simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hmem
  obtain ⟨τ₀, hτ₀S, hdist⟩ := hmem
  have huτ₀ : Uf τ₀ ≤ u := (le_trans (Finset.le_sup' Uf hτ₀S) (le_max_right _ _)).trans hu
  have h1 : ‖op (w τ₀)‖ < ε / 2 := hUf τ₀ u huτ₀ ψ_out hψ hψ_supp hψB op hop_rel
  have h2 : ‖op (w τ - w τ₀)‖ ≤ K * ‖w τ - w τ₀‖ := by
    rw [hop_eq]
    exact (op'.le_opNorm _).trans (mul_le_mul_of_nonneg_right hop'_norm (norm_nonneg _))
  have h3 : K * ‖w τ - w τ₀‖ < ε / 2 := by
    have hK1 : K < K + 1 := lt_add_one K
    have hmul : K * ‖w τ - w τ₀‖ ≤ K * r :=
      mul_le_mul_of_nonneg_left hdist.le hK
    have hrK : K * r < (K + 1) * r := mul_lt_mul_of_pos_right hK1 hr
    have hr_val : (K + 1) * r = ε / 2 := by
      dsimp only [r]; field_simp; ring
    linarith
  have htri : ‖op (w τ)‖ ≤ ‖op (w τ - w τ₀)‖ + ‖op (w τ₀)‖ := by
    have : w τ = (w τ - w τ₀) + w τ₀ := by abel
    conv_lhs => rw [this, map_add]
    exact norm_add_le _ _
  linarith

end TailCutOperator

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

end
