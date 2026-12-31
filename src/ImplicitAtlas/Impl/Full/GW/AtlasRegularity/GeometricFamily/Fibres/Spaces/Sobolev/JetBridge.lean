import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresSpaces
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.SmoothCoeff

/-!
# Sobolev Jet Bridge

Connects `HasCovJet U 0 k h G` with `IsChartSobolev U k 2` and applies
`interiorRepresentative_of_analysis sobolevLegality` to obtain uniform `C^{k-2}` bounds
on `iteratedFDeriv ℝ l h x` for vector-valued functions.
-/

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

noncomputable section
open scoped Manifold ContDiff BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open MeasureTheory Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev

/-! ### Frame norm and multi-index word helpers -/

theorem norm_le_sqrt_frameNormSq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ≤ Real.sqrt (frameNormSq v) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (v j) ^ 2)
    (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))

def multiWord (ab : ℕ × ℕ) : List (Fin 2) :=
  List.replicate ab.1 0 ++ List.replicate ab.2 1

@[simp] theorem multiWord_length (ab : ℕ × ℕ) : (multiWord ab).length = ab.1 + ab.2 := by
  simp [multiWord]

@[simp] theorem multiWord_map_planeDir (ab : ℕ × ℕ) :
    (multiWord ab).map planeDir = chartDirectionWord ab := by
  simp [multiWord, chartDirectionWord]

theorem sq_le_covTensorNormSq {ι : Type*} [Fintype ι]
    (G : List (Fin 2) → PlaneCoord → ι → ℝ) (w : List (Fin 2)) (y : PlaneCoord) (m : ι) :
    (G w y m) ^ 2 ≤ covTensorNormSq G w.length y := by
  unfold covTensorNormSq
  let f : Fin w.length → Fin 2 := fun t => w.get t
  have hof : List.ofFn f = w := List.ofFn_get w
  calc (G w y m) ^ 2 ≤ frameNormSq (G w y) :=
        Finset.single_le_sum (f := fun i => (G w y i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ m)
    _ = frameNormSq (G (List.ofFn f) y) := by rw [hof]
    _ ≤ ∑ u : Fin w.length → Fin 2, frameNormSq (G (List.ofFn u) y) :=
        Finset.single_le_sum (f := fun u => frameNormSq (G (List.ofFn u) y))
          (fun u _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ f)

theorem chartWeakCovWord_zero_to_derivWord {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    {h g : PlaneCoord → ι → ℝ} :
    ∀ {w : List (Fin 2)}, chartWeakCovWord U 0 w h g →
      ∀ m : ι, chartWeakDerivWord U (w.map planeDir) (fun x => h x m) (fun x => g x m)
  | [], hcov, m => hcov.mono fun _ hx => congrFun hx m
  | d :: w, ⟨mid, hmid, hd⟩, m => by
    refine ⟨fun x => mid x m, chartWeakCovWord_zero_to_derivWord hmid m, ?_⟩
    rcases hd with ⟨h', hh', heq⟩
    refine chartWeakDeriv_congr EventuallyEq.rfl ?_ (hh' m)
    exact heq.symm.mono fun x hx => by
      have := congrFun hx m
      simpa using this

theorem hasCovJet_sub_const {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hG : HasCovJet U 0 k f G) (c : ι → ℝ) :
    HasCovJet U 0 k (fun x => f x - c)
      (fun w x => if w = [] then f x - c else G w x) := by
  have h1 := hasCovJet_add hU hG (hasCovJet_const hU (k := k) (-c))
  intro w hw
  have hw1 := h1 w hw
  have hf : (fun x => f x + -c) = (fun x => f x - c) := by ext x; simp [sub_eq_add_neg]
  rw [hf] at hw1
  cases w with
  | nil =>
    simp only [↓reduceIte]
    exact EventuallyEq.rfl
  | cons d w' =>
    simp only [reduceCtorEq, ↓reduceIte]
    simp only [reduceCtorEq, ↓reduceIte, Pi.zero_apply, add_zero] at hw1
    exact hw1

theorem isSobolevExponent_two : IsSobolevExponent (2 : ℝ≥0∞) :=
  ⟨by norm_num, ENNReal.ofNat_lt_top⟩

theorem pointwiseCondition_sub_two {k : ℕ} (hk : 3 ≤ k) :
    ChartSobolevPointwiseCondition k (k - 2) (2 : ℝ≥0∞) := by
  unfold ChartSobolevPointwiseCondition
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, Nat.cast_sub (by omega : 2 ≤ k)]
  norm_num

theorem eventuallyEq_iteratedFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : PlaneCoord → F} {x : PlaneCoord} (h : f =ᶠ[𝓝 x] g) :
    ∀ l : ℕ, iteratedFDeriv ℝ l f =ᶠ[𝓝 x] iteratedFDeriv ℝ l g
  | 0 => h.mono fun y hy => by ext v; simp [hy]
  | l + 1 => by
    have ih := eventuallyEq_iteratedFDeriv h l
    have hfd : fderiv ℝ (iteratedFDeriv ℝ l f) =ᶠ[𝓝 x] fderiv ℝ (iteratedFDeriv ℝ l g) := ih.fderiv
    exact hfd.mono fun y hy => by
      rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
      exact congrArg _ hy

/-! ### `HasCovJet` + `L²` integral bound → `IsChartSobolev` and `chartSobolevNorm` -/

theorem isChartSobolev_of_hasCovJet {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {h : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hcont : ContinuousOn h U) (hG : HasCovJet U 0 k h G)
    (hint : IntegrableOn (fun x => ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h G x j) ^ 2)
      U volume) (m : ι) :
    IsChartSobolev U k 2 (fun x => h x m) ∧
    chartSobolevNorm U k 2 (fun x => h x m) ≤
      Real.sqrt ((chartMultiIndices k).card : ℝ) *
        Real.sqrt (∫ x in U, ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h G x j) ^ 2) := by
  let E : PlaneCoord → ℝ := fun x => ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h G x j) ^ 2
  have hE_nonneg : ∀ x, 0 ≤ E x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let H : ℕ × ℕ → PlaneCoord → ℝ := fun ab x =>
    if ab = (0, 0) then h x m else G (multiWord ab) x m
  have hH_weak : ∀ ab ∈ chartMultiIndices k, chartWeakDerivMulti U ab (fun x => h x m) (H ab) := by
    intro ab hab
    have hlen : (multiWord ab).length ≤ k := by
      simp only [chartMultiIndices, Finset.mem_filter] at hab
      simpa using hab.2
    unfold chartWeakDerivMulti
    rw [← multiWord_map_planeDir]
    by_cases h0 : ab = (0, 0)
    · subst h0
      simp only [H, ↓reduceIte, multiWord, List.replicate_zero, List.append_nil, List.map_nil]
      exact EventuallyEq.rfl
    · simp only [H, h0, ↓reduceIte]
      exact chartWeakCovWord_zero_to_derivWord (hG (multiWord ab) hlen) m
  have hH_bound : ∀ ab ∈ chartMultiIndices k, ∀ x, (H ab x) ^ 2 ≤ E x := by
    intro ab hab x
    simp only [chartMultiIndices, Finset.mem_filter] at hab
    have hle : ab.1 + ab.2 ≤ k := hab.2
    by_cases h0 : ab = (0, 0)
    · subst h0
      simp only [H, ↓reduceIte]
      have hnn : 0 ≤ frameNormSq (h x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (h x m) ^ 2 ≤ (pieceJets 0 h G x 0) ^ 2 := by
        rw [pieceJets, sub_zero, Real.sq_sqrt hnn]
        exact Finset.single_le_sum (f := fun i => (h x i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
      exact hsq.trans (Finset.single_le_sum (f := fun j => (pieceJets 0 h G x j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos k)))
    · simp only [H, h0, ↓reduceIte]
      have hpos : 1 ≤ ab.1 + ab.2 := by
        rcases ab with ⟨a, b⟩
        by_contra hc
        push_neg at hc
        exact h0 (Prod.ext (by omega) (by omega))
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ab.1 + ab.2 ≠ 0)
      have hnn : 0 ≤ covTensorNormSq G (j' + 1) x :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (G (multiWord ab) x m) ^ 2 ≤ (pieceJets 0 h G x (j' + 1)) ^ 2 := by
        rw [pieceJets, Real.sq_sqrt hnn]
        have := sq_le_covTensorNormSq G (multiWord ab) x m
        rwa [multiWord_length, hj'] at this
      exact hsq.trans (Finset.single_le_sum (f := fun j => (pieceJets 0 h G x j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega)))
  have hH_meas : ∀ ab ∈ chartMultiIndices k, AEStronglyMeasurable (H ab) (volume.restrict U) := by
    haveI : SecondCountableTopology PlaneCoord :=
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
    intro ab hab
    by_cases h0 : ab = (0, 0)
    · subst h0
      simp only [H, ↓reduceIte]
      exact ((continuous_apply m).comp_continuousOn hcont).aestronglyMeasurable hU.measurableSet
    · have hw := hH_weak ab hab
      have hne : chartDirectionWord ab ≠ [] := by
        intro hemp
        have := congrArg List.length hemp
        simp only [chartDirectionWord, List.length_append, List.length_replicate,
          List.length_nil] at this
        exact h0 (Prod.ext (by omega) (by omega))
      cases hword : chartDirectionWord ab with
      | nil => exact absurd hword hne
      | cons v rest =>
        rw [chartWeakDerivMulti, hword] at hw
        rcases hw with ⟨_, _, hd⟩
        exact hd.2.1.aestronglyMeasurable
  have hH_lint : ∀ ab ∈ chartMultiIndices k,
      ∫⁻ x in U, (‖H ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ ENNReal.ofReal (∫ x in U, E x) := by
    intro ab hab
    calc ∫⁻ x in U, (‖H ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
        = ∫⁻ x in U, ENNReal.ofReal ((H ab x) ^ 2) := by
          refine lintegral_congr fun x => ?_
          have h1 : (‖H ab x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖H ab x‖ := by
            rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
          rw [h1, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            Real.rpow_two, Real.norm_eq_abs, sq_abs]
      _ ≤ ∫⁻ x in U, ENNReal.ofReal (E x) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hH_bound ab hab x)
      _ = ENNReal.ofReal (∫ x in U, E x) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hE_nonneg)).symm
  have hjet : HasChartWeakJet U k 2 (fun x => h x m) H := by
    intro ab hab
    refine ⟨hH_weak ab hab, hH_meas ab hab, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hlt : ∫⁻ x in U, (‖H ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) < ⊤ :=
      lt_of_le_of_lt (hH_lint ab hab) ENNReal.ofReal_lt_top
    simpa [enorm_eq_nnnorm] using ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  refine ⟨⟨H, hjet⟩, ?_⟩
  have hpow : chartSobolevNormPow U k 2 (fun x => h x m) ≤
      ((chartMultiIndices k).card : ℝ≥0∞) * ENNReal.ofReal (∫ x in U, E x) := by
    calc chartSobolevNormPow U k 2 (fun x => h x m)
        ≤ chartJetNormPow U k 2 H := iInf₂_le H hjet
      _ = ∑ ab ∈ chartMultiIndices k, ∫⁻ x in U, (‖H ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
          simp [chartJetNormPow]
      _ ≤ ∑ _ab ∈ chartMultiIndices k, ENNReal.ofReal (∫ x in U, E x) :=
          Finset.sum_le_sum hH_lint
      _ = ((chartMultiIndices k).card : ℝ≥0∞) * ENNReal.ofReal (∫ x in U, E x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hen : chartSobolevENorm U k 2 (fun x => h x m) ≤
      ENNReal.ofReal (Real.sqrt ((chartMultiIndices k).card : ℝ) *
        Real.sqrt (∫ x in U, E x)) := by
    unfold chartSobolevENorm
    rw [h2]
    calc chartSobolevNormPow U k 2 (fun x => h x m) ^ (1 / 2 : ℝ)
        ≤ (((chartMultiIndices k).card : ℝ≥0∞) * ENNReal.ofReal (∫ x in U, E x)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hpow (by norm_num)
      _ = ENNReal.ofReal (((chartMultiIndices k).card : ℝ) * (∫ x in U, E x)) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((((chartMultiIndices k).card : ℝ) * (∫ x in U, E x)) ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (integral_nonneg hE_nonneg)) (by norm_num)]
      _ = ENNReal.ofReal (Real.sqrt ((chartMultiIndices k).card : ℝ) *
            Real.sqrt (∫ x in U, E x)) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hnonneg : 0 ≤ Real.sqrt ((chartMultiIndices k).card : ℝ) * Real.sqrt (∫ x in U, E x) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc chartSobolevNorm U k 2 (fun x => h x m)
      = (chartSobolevENorm U k 2 (fun x => h x m)).toReal := rfl
    _ ≤ (ENNReal.ofReal (Real.sqrt ((chartMultiIndices k).card : ℝ) *
          Real.sqrt (∫ x in U, E x))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hen
    _ = Real.sqrt ((chartMultiIndices k).card : ℝ) * Real.sqrt (∫ x in U, E x) :=
        ENNReal.toReal_ofReal hnonneg

/-! ### Vector-valued interior `C^{k-2}` Sobolev bound -/

theorem norm_iteratedFDeriv_pi_le {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {l : ℕ} {h : PlaneCoord → ι → ℝ} (hcd : ContDiffOn ℝ (l : WithTop ℕ∞) h U)
    {x : PlaneCoord} (hx : x ∈ U) {B : ℝ} (hB : 0 ≤ B)
    (hcomp : ∀ m : ι, ‖iteratedFDeriv ℝ l (fun z => h z m) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ l h x‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun v => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hB (Finset.prod_nonneg fun _ _ => norm_nonneg _))]
  intro m
  have hca : ContDiffAt ℝ (l : WithTop ℕ∞) h x := hcd.contDiffAt (hU.mem_nhds hx)
  have hproj : (ContinuousLinearMap.proj (R := ℝ) m).compContinuousMultilinearMap
      (iteratedFDeriv ℝ l h x) = iteratedFDeriv ℝ l (fun z => h z m) x :=
    ((ContinuousLinearMap.proj (R := ℝ) m).iteratedFDeriv_comp_left hca le_rfl).symm
  have happ : iteratedFDeriv ℝ l h x v m = iteratedFDeriv ℝ l (fun z => h z m) x v := by
    rw [← hproj]; rfl
  rw [happ]
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (hcomp m) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

theorem local_sobolev_vec_bound {ι : Type*} [Fintype ι]
    (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V) (hc : IsChartRelCompact V U)
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : PlaneCoord → ι → ℝ) (G : List (Fin 2) → PlaneCoord → ι → ℝ),
      ContinuousOn h U → HasCovJet U 0 k h G →
      IntegrableOn (fun x => ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h G x j) ^ 2) U volume →
      ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) h U ∧
      ∀ x ∈ closure V, ∀ l : ℕ, l + 2 ≤ k →
        ‖iteratedFDeriv ℝ l h x‖ ≤
          C * Real.sqrt (∫ y in U, ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h G y j) ^ 2) := by
  obtain ⟨C₀, hC₀, hbound⟩ := interiorRepresentative_of_analysis sobolevLegality
    U hU k (k - 2) 2 isSobolevExponent_two (pointwiseCondition_sub_two hk) V hV hc
  let C := C₀ * (Real.sqrt ((chartMultiIndices k).card : ℝ) + 1)
  have hC : 0 < C := mul_pos hC₀ (by positivity)
  refine ⟨C, hC, fun h G hcont hG hint => ?_⟩
  have hrep : ∀ m : ι, ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) (fun z => h z m) U ∧
      ∀ x ∈ closure V, ∀ l : ℕ, l ≤ k - 2 →
        ‖iteratedFDeriv ℝ l (fun z => h z m) x‖ ≤
          C * Real.sqrt (∫ y in U, ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h G y j) ^ 2) := by
    intro m
    obtain ⟨hsob, hnorm⟩ := isChartSobolev_of_hasCovJet hU hcont hG hint m
    obtain ⟨F, hFcd, _, hFuniq, hFbd⟩ := hbound (fun z => h z m) hsob
    have hEqOn : Set.EqOn F (fun z => h z m) U :=
      hFuniq (fun z => h z m) ((continuous_apply m).comp_continuousOn hcont) EventuallyEq.rfl
    have hcdm : ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) (fun z => h z m) U :=
      hFcd.congr (fun z hz => (hEqOn hz).symm)
    refine ⟨hcdm, fun x hx l hl => ?_⟩
    have hxU : x ∈ U := hc.2 hx
    have hfeq : iteratedFDeriv ℝ l (fun z => h z m) x = iteratedFDeriv ℝ l F x := by
      have hev : (fun z => h z m) =ᶠ[𝓝 x] F :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hxU, fun z hz => (hEqOn hz).symm⟩
      exact (eventuallyEq_iteratedFDeriv hev l).self_of_nhds
    rw [hfeq]
    calc ‖iteratedFDeriv ℝ l F x‖
        ≤ C₀ * chartSobolevNorm U k 2 (fun z => h z m) := (hFbd x hx).2 l hl
      _ ≤ C₀ * (Real.sqrt ((chartMultiIndices k).card : ℝ) *
            Real.sqrt (∫ y in U, ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h G y j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hnorm hC₀.le
      _ ≤ C * Real.sqrt (∫ y in U, ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h G y j) ^ 2) := by
          dsimp only [C]
          have hsq := Real.sqrt_nonneg
            (∫ y in U, ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h G y j) ^ 2)
          nlinarith
  have hcd : ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) h U := contDiffOn_pi.mpr fun m => (hrep m).1
  refine ⟨hcd, fun x hx l hl => ?_⟩
  have hle : l ≤ k - 2 := by omega
  have hB : 0 ≤ C * Real.sqrt (∫ y in U, ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h G y j) ^ 2) :=
    mul_nonneg hC.le (Real.sqrt_nonneg _)
  exact norm_iteratedFDeriv_pi_le hU (hcd.of_le (by exact_mod_cast hle)) (hc.2 hx) hB
    fun m => (hrep m).2 x hx l hle

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
