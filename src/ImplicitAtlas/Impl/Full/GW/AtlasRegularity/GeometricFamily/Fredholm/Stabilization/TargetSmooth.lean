import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Iso
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SourceReg
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.WeakJetComp
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeightedSplit

/-!
# Smoothness of ordinary `(0,1)`-forms and compact/neck/end `TargetSq` criteria

Establishes:
1. `target_contDiffOn`: for `M : Model a.val k 2` with `1 ≤ g.D.k` and `g.D.k + 2 ≤ k`,
   `M.H.target (M.η y₀)` is classically `C^{g.D.k - 1}` on every core `M.H.core i'`.
2. `compactSq_of_contDiffOn`: any `C^m` function on `disk 2` satisfies `CompactSq m`.
3. `cylSq_neck_of_contDiffOn`: any periodic `C^m` function on an open neighborhood of
   `{y | valid a_p (y 1)}` (`a_p ≠ 0`) satisfies `CylSq false m δ a_p _ 0`.
4. `cylSq_end_of_exp_decay`: any pair of periodic `C^m` functions on open neighborhoods of
   `{y | valid 0 (y 1)}` whose derivatives up to order `m` decay as `O(exp (-y 1))` satisfies
   `CylSq false m δ 0 _ 0` when `δ < 1`.
-/

noncomputable section

set_option maxHeartbeats 1000000

open scoped Manifold ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
open Set Metric MeasureTheory Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section TargetSmooth

variable {I : Context} {g : G I} {a : StableThickened I.J I.β (FinFam I.data I.B)}

/-- If `1 ≤ g.D.k` and `g.D.k + 2 ≤ k`, every `y₀ : M.Y` has classically `C^{g.D.k - 1}` target
components on every core `M.H.core i'`. -/
theorem target_contDiffOn {k : ℕ} (M : Model a.val k 2)
    (hg_k : 1 ≤ g.D.k) (hk : g.D.k + 2 ≤ k) (y₀ : M.Y) (l : Fin 2)
    (i' : Fin M.H.count) (r' : Fin M.H.dim) :
    ContDiffOn ℝ ((g.D.k - 1 : ℕ) : WithTop ℕ∞)
      (M.H.target (M.η y₀) l i' r') (M.H.core i') := by
  have hsob : M.H.sobolev (k - 1) 2 (M.H.target (M.η y₀) l) :=
    ((M.target (M.η y₀)).mp ⟨y₀, rfl⟩).2 l
  obtain ⟨hW, hcont⟩ := hsob i' r'
  have hpt : ChartSobolevPointwiseCondition (k - 1) (g.D.k - 1) (ENNReal.ofReal (2 : ℝ)) := by
    unfold ChartSobolevPointwiseCondition
    rw [ENNReal.toReal_ofReal (by norm_num)]
    have hle : g.D.k - 1 ≤ k - 1 := by omega
    have hdiff_nat : 2 ≤ (k - 1) - (g.D.k - 1) := by omega
    have hcast : ((2 : ℕ) : ℝ) ≤ (((k - 1) - (g.D.k - 1) : ℕ) : ℝ) := by exact_mod_cast hdiff_nat
    rw [Nat.cast_sub hle] at hcast
    have hdiff : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) - ((g.D.k - 1 : ℕ) : ℝ) := by simpa using hcast
    nlinarith
  obtain ⟨F, hFcd, hFae⟩ := representativeEmbedding
    (M.H.core i') (M.H.isOpen i') (k - 1) (g.D.k - 1) (ENNReal.ofReal (2 : ℝ))
    (model_isSobolevExponent M) hpt (M.H.target (M.η y₀) l i' r') hW
  exact hFcd.congr (eqOn_of_ae_eq_open (M.H.isOpen i') hcont hFcd.continuousOn hFae)

private lemma continuous_planeCoord_proj (d : Fin 2) :
    Continuous (fun y : PlaneCoord => y d) :=
  (EuclideanSpace.proj (𝕜 := ℝ) d).continuous

private lemma continuousOn_pieceJets_partialWord {ι : Type} [Fintype ι]
    {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {f : PlaneCoord → ι → ℝ}
    (hf : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f y i) U)
    {j : ℕ} (hj : j ≤ m) :
    ContinuousOn (fun y => (pieceJets 0 f
      (fun w y' i => partialWord w (fun z => f z i) y') y j) ^ 2) U := by
  cases j with
  | zero =>
    have hfun : (fun y => (pieceJets 0 f
        (fun w y' i => partialWord w (fun z => f z i) y') y 0) ^ 2) =
        fun y => ∑ i : ι, (f y i) ^ 2 := by
      funext y
      simp only [pieceJets, sub_zero, frameNormSq]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hfun]
    exact continuousOn_finset_sum _ fun i _ => (hf i).continuousOn.pow 2
  | succ j' =>
    have hfun : (fun y => (pieceJets 0 f
        (fun w y' i => partialWord w (fun z => f z i) y') y (j' + 1)) ^ 2) =
        fun y => ∑ u : Fin (j' + 1) → Fin 2, ∑ i : ι,
          (partialWord (List.ofFn u) (fun z => f z i) y) ^ 2 := by
      funext y
      simp only [pieceJets, covTensorNormSq, frameNormSq]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hfun]
    refine continuousOn_finset_sum _ fun u _ => continuousOn_finset_sum _ fun i _ => ?_
    have hlen : (List.ofFn u).length ≤ m := by simpa using hj
    exact ((partialWord_contDiffOn_nat hU (hf i) (List.ofFn u) hlen).continuousOn).pow 2

/-- Any `C^m` function on `disk 2` satisfies `CompactSq m f r` for some `r`. -/
theorem compactSq_of_contDiffOn {ι : Type} [Fintype ι] {m : ℕ}
    {f : PlaneCoord → ι → ℝ} (hf : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f y i) (disk 2)) :
    ∃ r, CompactSq m f r := by
  let J : List (Fin 2) → PlaneCoord → ι → ℝ := fun w y i => partialWord w (fun z => f z i) y
  have hJ : HasCovJet (disk 2) 0 m f J := hasCovJet_of_contDiffOn_nat isOpen_ball hf
  have hcont_f : ContinuousOn f (disk 2) := continuousOn_pi.mpr fun i => (hf i).continuousOn
  have hcont_int : ContinuousOn (fun y => (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f J y j) ^ 2) *
      Real.exp (2 * 0 * 0)) (closure (disk 1)) := by
    have hsub : closure (disk 1) ⊆ disk 2 :=
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
    refine ContinuousOn.mul ?_ continuousOn_const
    refine continuousOn_finset_sum _ fun j hj => ?_
    exact (continuousOn_pieceJets_partialWord isOpen_ball hf
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mono hsub
  have hcomp_cl : IsCompact (closure (disk 1)) :=
    (isCompact_closedBall (0 : PlaneCoord) 1).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hint_cl : IntegrableOn (fun y => (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f J y j) ^ 2) *
      Real.exp (2 * 0 * 0)) (closure (disk 1)) volume :=
    hcont_int.integrableOn_compact hcomp_cl
  have hfin : weightedFinite (volume.restrict (disk 1)) m 0 (fun _ => 0) (pieceJets 0 f J) :=
    hint_cl.mono_set subset_closure
  exact ⟨0 + weightedIntegral (volume.restrict (disk 1)) m 0 (fun _ => 0) (pieceJets 0 f J),
    hcont_f, J, hJ, hfin, rfl⟩

/-- Any periodic `C^m` function on an open neighborhood `U` of `{y | valid a_p (y 1)}` (`a_p ≠ 0`)
satisfies `CylSq false m δ a_p f 0 r`. -/
theorem cylSq_neck_of_contDiffOn {ι : Type} [Fintype ι] {m : ℕ} {δ : ℝ} {a_p : ℂ}
    (ha : a_p ≠ 0) {U : Set PlaneCoord} (hU_open : IsOpen U)
    (hU_sub : {y : PlaneCoord | valid a_p (y 1)} ⊆ U)
    {f : Bool → PlaneCoord → ι → ℝ}
    (hf : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f true y i) U)
    (hper : IsPeriodicIn (PieceKind.bubbleNeck (length a_p)).region (f true)) :
    ∃ r, CylSq false m δ a_p f 0 r := by
  classical
  let reg := (PieceKind.bubbleNeck (length a_p)).region
  have hstrip_sub : reg.strip ⊆ U := fun y hy => by
    apply hU_sub
    simp only [reg, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy
    exact ⟨hy.1.le, Or.inr hy.2.le⟩
  have hstrip_open : IsOpen reg.strip := by
    simp only [reg, PieceKind.region, CylinderRegion.strip]
    exact (isOpen_lt continuous_const (continuous_planeCoord_proj 1)).inter
      (isOpen_lt (continuous_planeCoord_proj 1) continuous_const)
  have hf_strip : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f true y i) reg.strip :=
    fun i => (hf i).mono hstrip_sub
  let J : List (Fin 2) → PlaneCoord → ι → ℝ := fun w y i => partialWord w (fun z => f true z i) y
  have hJ : HasCovJet reg.strip 0 m (f true) J := hasCovJet_of_contDiffOn_nat hstrip_open hf_strip
  let K : Set PlaneCoord := {y | y 0 ∈ Icc (0 : ℝ) 1 ∧ y 1 ∈ Icc (0 : ℝ) (6 * length a_p)}
  have hK_eq : K = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
      (Set.pi Set.univ fun d : Fin 2 =>
        if d = 0 then Icc (0 : ℝ) 1 else Icc (0 : ℝ) (6 * length a_p)) := by
    ext y
    constructor
    · intro hy
      refine ⟨EuclideanSpace.equiv (Fin 2) ℝ y, ?_, by simp⟩
      intro d _
      fin_cases d
      · simpa using hy.1
      · simpa using hy.2
    · rintro ⟨x, hx, rfl⟩
      refine ⟨by simpa using hx 0 (mem_univ _), by simpa using hx 1 (mem_univ _)⟩
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    exact (isCompact_univ_pi fun d => by fin_cases d <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  have hK_sub : K ⊆ U := fun y hy => hU_sub ⟨hy.2.1, Or.inr hy.2.2⟩
  have hper_sub : reg.period ⊆ K := by
    intro y hy
    simp only [reg, PieceKind.region, CylinderRegion.period, mem_setOf_eq] at hy
    exact ⟨⟨hy.1, hy.2.1.le⟩, ⟨hy.2.2.1, hy.2.2.2⟩⟩
  have hcont_dist : Continuous reg.distance := by
    simp only [reg, PieceKind.region, CylinderRegion.distance]
    exact ((continuous_planeCoord_proj 1).sub continuous_const).min
      (continuous_const.sub (continuous_planeCoord_proj 1))
  have hcont_int : ContinuousOn (fun y => (∑ j ∈ Finset.range (m + 1), (pieceJets 0 (f true) J y j) ^ 2) *
      Real.exp (2 * δ * reg.distance y)) K := by
    refine ContinuousOn.mul ?_ ((continuous_const.mul hcont_dist).rexp.continuousOn)
    refine continuousOn_finset_sum _ fun j hj => ?_
    exact (continuousOn_pieceJets_partialWord hU_open hf
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mono hK_sub
  have hfin : weightedFinite (volume.restrict reg.period) m δ reg.distance (pieceJets 0 (f true) J) :=
    (hcont_int.integrableOn_compact hK_compact).mono_set hper_sub
  have hcont_valid : ContinuousOn (f true) {y | valid a_p (y 1)} :=
    (continuousOn_pi.mpr fun i => (hf i).continuousOn).mono hU_sub
  refine ⟨frameNormSq (0 : ι → ℝ) +
      weightedIntegral (volume.restrict reg.period) m δ reg.distance (pieceJets 0 (f true) J), ?_⟩
  simp only [CylSq, ha, ↓reduceIte, Bool.false_eq_true]
  exact ⟨0, hcont_valid, hper, rfl, J, hJ, hfin, rfl⟩

/-- On a nodal end (`a_p = 0`), a periodic `C^m` function on an open neighborhood of `{y | 0 ≤ y 1}`
whose derivatives up to order `m` decay as `O(exp (-y 1))` has finite weighted `L²_δ` norm (`δ < 1`). -/
private lemma end_piece_of_exp_decay {ι : Type} [Fintype ι] {m : ℕ} {δ : ℝ} (hδ : δ < 1)
    {U : Set PlaneCoord} (hU_open : IsOpen U) (hU_sub : {y : PlaneCoord | valid 0 (y 1)} ⊆ U)
    {f : PlaneCoord → ι → ℝ} (hf : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f y i) U)
    (hper : IsPeriodicIn PieceKind.bubbleEnd.region f)
    {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ y ∈ PieceKind.bubbleEnd.region.period, ∀ w : List (Fin 2), w.length ≤ m →
      ∀ i, |partialWord w (fun z => f z i) y| ≤ C * Real.exp (-y 1)) :
    ∃ s : ℝ, ContinuousOn f {y | valid 0 (y 1)} ∧
      IsPeriodicIn PieceKind.bubbleEnd.region f ∧
      HasPieceNormSq PieceKind.bubbleEnd.region 0 m δ 0 f s := by
  let reg := PieceKind.bubbleEnd.region
  have hstrip_sub : reg.strip ⊆ U := fun y hy => by
    apply hU_sub
    simp only [reg, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy
    exact ⟨hy.le, Or.inl rfl⟩
  have hper_sub : reg.period ⊆ U := fun y hy => by
    apply hU_sub
    simp only [reg, PieceKind.region, CylinderRegion.period, mem_setOf_eq] at hy
    exact ⟨hy.2.2, Or.inl rfl⟩
  have hstrip_open : IsOpen reg.strip := by
    simp only [reg, PieceKind.region, CylinderRegion.strip]
    exact isOpen_lt continuous_const (continuous_planeCoord_proj 1)
  have hf_strip : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f y i) reg.strip :=
    fun i => (hf i).mono hstrip_sub
  let J : List (Fin 2) → PlaneCoord → ι → ℝ := fun w y i => partialWord w (fun z => f z i) y
  have hJ : HasCovJet reg.strip 0 m f J := hasCovJet_of_contDiffOn_nat hstrip_open hf_strip
  let F_int : PlaneCoord → ℝ := fun y =>
    (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f J y j) ^ 2) * Real.exp (2 * δ * reg.distance y)
  have hcont_dist : Continuous reg.distance := by
    simp only [reg, PieceKind.region, CylinderRegion.distance]
    exact (continuous_planeCoord_proj 1).sub continuous_const
  have hcont_F : ContinuousOn F_int reg.period := by
    refine ContinuousOn.mul ?_ ((continuous_const.mul hcont_dist).rexp.continuousOn)
    refine continuousOn_finset_sum _ fun j hj => ?_
    exact (continuousOn_pieceJets_partialWord hU_open hf
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mono hper_sub
  have hmeas_F : AEStronglyMeasurable F_int (volume.restrict reg.period) :=
    hcont_F.aestronglyMeasurable (measurableSet_period_pos 0)
  let M : ℝ := (∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j) * (Fintype.card ι : ℝ) * C ^ 2
  have hdom : Integrable (fun y => M * Real.exp (-2 * (1 - δ) * y 1)) (volume.restrict reg.period) :=
    (integrableOn_exp_period hδ).const_mul M
  have hbound : ∀ᵐ y ∂(volume.restrict reg.period), ‖F_int y‖ ≤ M * Real.exp (-2 * (1 - δ) * y 1) := by
    refine (ae_restrict_mem (measurableSet_period_pos 0)).mono fun y hy => ?_
    have hF_nonneg : 0 ≤ F_int y :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_nonneg _)
    rw [Real.norm_of_nonneg hF_nonneg]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (pieceJets 0 f J y j) ^ 2 ≤ (2 : ℝ) ^ j * (Fintype.card ι : ℝ) * C ^ 2 * Real.exp (-2 * y 1) := by
      intro j hj
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      cases j with
      | zero =>
        simp only [pieceJets, sub_zero, frameNormSq, pow_zero, one_mul]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc ∑ i : ι, (f y i) ^ 2
            ≤ ∑ _i : ι, C ^ 2 * Real.exp (-2 * y 1) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := hdecay y hy [] (by simp) i
              have hsq : (f y i) ^ 2 ≤ (C * Real.exp (-y 1)) ^ 2 := by
                have h2 : |f y i| ≤ C * Real.exp (-y 1) := by simpa [partialWord] using h1
                nlinarith [sq_abs (f y i), abs_nonneg (f y i), mul_nonneg hC (Real.exp_nonneg (-y 1))]
              calc (f y i) ^ 2 ≤ C ^ 2 * (Real.exp (-y 1)) ^ 2 := by linarith
                _ = C ^ 2 * Real.exp (-2 * y 1) := by
                  rw [← Real.exp_nat_mul]; congr 2; ring
          _ = (Fintype.card ι : ℝ) * C ^ 2 * Real.exp (-2 * y 1) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      | succ j' =>
        simp only [pieceJets, covTensorNormSq, frameNormSq]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc ∑ u : Fin (j' + 1) → Fin 2, ∑ i : ι,
              (partialWord (List.ofFn u) (fun z => f z i) y) ^ 2
            ≤ ∑ _u : Fin (j' + 1) → Fin 2, ∑ _i : ι, C ^ 2 * Real.exp (-2 * y 1) := by
              refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun i _ => ?_
              have hlen : (List.ofFn u).length ≤ m := by simpa using hjle
              have h1 := hdecay y hy (List.ofFn u) hlen i
              have hsq : (partialWord (List.ofFn u) (fun z => f z i) y) ^ 2 ≤
                  (C * Real.exp (-y 1)) ^ 2 := by
                nlinarith [sq_abs (partialWord (List.ofFn u) (fun z => f z i) y),
                  abs_nonneg (partialWord (List.ofFn u) (fun z => f z i) y),
                  mul_nonneg hC (Real.exp_nonneg (-y 1))]
              calc (partialWord (List.ofFn u) (fun z => f z i) y) ^ 2
                  ≤ C ^ 2 * (Real.exp (-y 1)) ^ 2 := by linarith
                _ = C ^ 2 * Real.exp (-2 * y 1) := by
                  rw [← Real.exp_nat_mul]; congr 2; ring
          _ = (2 : ℝ) ^ (j' + 1) * (Fintype.card ι : ℝ) * C ^ 2 * Real.exp (-2 * y 1) := by
              simp [Finset.sum_const, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hsum_le : ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f J y j) ^ 2 ≤
        M * Real.exp (-2 * y 1) := by
      calc ∑ j ∈ Finset.range (m + 1), (pieceJets 0 f J y j) ^ 2
          ≤ ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j * (Fintype.card ι : ℝ) * C ^ 2 * Real.exp (-2 * y 1) :=
            Finset.sum_le_sum hterm
        _ = M * Real.exp (-2 * y 1) := by
            simp only [M, Finset.sum_mul]
    have hdist : reg.distance y = y 1 := by
      simp [reg, PieceKind.region, CylinderRegion.distance]
    calc F_int y = (∑ j ∈ Finset.range (m + 1), (pieceJets 0 f J y j) ^ 2) * Real.exp (2 * δ * y 1) := by
          simp only [F_int, hdist]
      _ ≤ M * Real.exp (-2 * y 1) * Real.exp (2 * δ * y 1) :=
          mul_le_mul_of_nonneg_right hsum_le (Real.exp_nonneg _)
      _ = M * Real.exp (-2 * (1 - δ) * y 1) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hfin : weightedFinite (volume.restrict reg.period) m δ reg.distance (pieceJets 0 f J) :=
    hdom.mono' hmeas_F hbound
  have hcont_valid : ContinuousOn f {y | valid 0 (y 1)} :=
    (continuousOn_pi.mpr fun i => (hf i).continuousOn).mono hU_sub
  exact ⟨frameNormSq (0 : ι → ℝ) + weightedIntegral (volume.restrict reg.period) m δ reg.distance (pieceJets 0 f J),
    hcont_valid, hper, J, hJ, hfin, rfl⟩

/-- Any pair of periodic `C^m` functions on open neighborhoods of `{y | valid 0 (y 1)}` whose
derivatives up to order `m` decay as `O(exp (-y 1))` satisfies `CylSq false m δ 0 f 0 r` (`δ < 1`). -/
theorem cylSq_end_of_exp_decay {ι : Type} [Fintype ι] {m : ℕ} {δ : ℝ} (hδ : δ < 1)
    {U : Bool → Set PlaneCoord} (hU_open : ∀ b, IsOpen (U b))
    (hU_sub : ∀ b, {y : PlaneCoord | valid 0 (y 1)} ⊆ U b)
    {f : Bool → PlaneCoord → ι → ℝ}
    (hf : ∀ b i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f b y i) (U b))
    (hper : ∀ b, IsPeriodicIn PieceKind.bubbleEnd.region (f b))
    (hdecay : ∀ b, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ PieceKind.bubbleEnd.region.period, ∀ w : List (Fin 2), w.length ≤ m →
        ∀ i, |partialWord w (fun z => f b z i) y| ≤ C * Real.exp (-y 1)) :
    ∃ r, CylSq false m δ 0 f 0 r := by
  obtain ⟨Ct, hCt, hdt⟩ := hdecay true
  obtain ⟨Cf, hCf, hdf⟩ := hdecay false
  obtain ⟨st, hct, hpt, hnt⟩ := end_piece_of_exp_decay hδ (hU_open true) (hU_sub true)
    (hf true) (hper true) hCt hdt
  obtain ⟨sf, hcf, hpf, hnf⟩ := end_piece_of_exp_decay hδ (hU_open false) (hU_sub false)
    (hf false) (hper false) hCf hdf
  refine ⟨st + sf, ?_⟩
  simp only [CylSq, ↓reduceIte, Bool.false_eq_true]
  exact ⟨st, sf, ⟨hct, hpt, trivial, hnt⟩, ⟨hcf, hpf, trivial, hnf⟩, rfl⟩

end TargetSmooth

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
