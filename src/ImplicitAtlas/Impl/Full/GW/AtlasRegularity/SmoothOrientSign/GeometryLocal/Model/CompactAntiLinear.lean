import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Model.SymbolCancel
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic

/-!
Lower-order Sobolev estimate for `modelAU` and compactness of `modelC₀ - modelD₀`:
- `exists_A_U_low_norm_bound`: `‖modelAU M b u‖ ≤ C * M.H.norm (k - 1) p (M.H.source (M.ξ u))`.
- `isCompactOperator_C₀_sub_D₀`: compactness of `C₀ - D₀` via Rellich compactness and finite rank.
-/

noncomputable section
set_option maxHeartbeats 1200000

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Model

section CompactAntiLinear

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Smoothness of `y ↦ fderiv ℝ (fun y' => jMat M ic y' r j') y d` on `coverFitSet M.H ic`. -/
private theorem contDiffOn_fderiv_jMat (M : Vertical.Model a k p) (ic : Fin M.H.count)
    (r j' : Fin M.H.dim) (d : PlaneCoord) :
    ∀ s : ℕ, ContDiffOn ℝ s
      (fun y => fderiv ℝ (fun y' => jMat M ic y' r j') y d) (coverFitSet M.H ic) := by
  intro s
  have hcd : ContDiffOn ℝ (s + 1 : ℕ) (fun y' => jMat M ic y' r j') (coverFitSet M.H ic) :=
    (contDiffOn_pi.1 ((contDiffOn_pi.1 (contDiffOn_jMat M ic (s + 1))) r)) j'
  have hfd : ContDiffOn ℝ s (fderiv ℝ (fun y' => jMat M ic y' r j')) (coverFitSet M.H ic) :=
    hcd.fderiv_of_isOpen (isOpen_coverFitSet M.H ic) (by exact_mod_cast le_rfl)
  exact ((ContinuousLinearMap.apply ℝ ℝ d).contDiff.of_le (mod_cast le_top)).comp_contDiffOn hfd

/-- `W^{k-1, p}` bound on `modelAU M b u` in terms of `M.H.norm (k - 1) p (M.H.source (M.ξ u))`. -/
theorem exists_A_U_low_norm_bound (hatlas : atlas.Holomorphic)
    (M : Vertical.Model a k p) (b : Vertical.Chart M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M.U,
      ‖modelAU M b u‖ ≤ C * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
  classical
  let hp := Coords.sobolevExponent M
  obtain ⟨CJ, hCJ_nn, hCJ⟩ := exists_source_J_low_norm_bound M
  have hcomp_bd : ∀ (l : Fin 2) (ic : Fin M.H.count) (j : Fin M.H.dim),
      ∃ Cij : ℝ, 0 ≤ Cij ∧ ∀ u : M.U,
        chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p)
          (M.H.target (M.η (modelAU M b u)) l ic j) ≤
          Cij * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
    intro l ic j
    have hO := isOpen_coverFitSet M.H ic
    have hW := M.H.isOpen ic
    have hrc := relCompact_core_fitSet M.H ic
    have hsmooth_jMat : ∀ r j' (s : ℕ), ContDiffOn ℝ s (fun y => jMat M ic y r j') (coverFitSet M.H ic) :=
      fun r j' s => (contDiffOn_pi.1 ((contDiffOn_pi.1 (contDiffOn_jMat M ic s)) r)) j'
    have hsmooth_jDom : ∀ m (s : ℕ), ContDiffOn ℝ s (fun y => jDomChart M ic l y m) (coverFitSet M.H ic) :=
      fun m s => (((ContinuousLinearMap.proj (R := ℝ) m).contDiff.of_le (mod_cast le_top)).comp_contDiffOn
        ((contDiffOn_jDomChart M ic l).of_le (WithTop.coe_le_coe.mpr le_top))).mono inter_subset_left
    have hsm1 : ∀ j' (s : ℕ), ContDiffOn ℝ s (fun y => (1 / 2 : ℝ) * ∑ r : Fin M.H.dim,
        jMat M ic y j r * fderiv ℝ (fun y' => jMat M ic y' r j') y (planeDir l)) (coverFitSet M.H ic) :=
      fun j' s => contDiffOn_const.mul (ContDiffOn.sum fun r _ =>
        (hsmooth_jMat j r s).mul (contDiffOn_fderiv_jMat M ic r j' (planeDir l) s))
    have hsm2 : ∀ j' (s : ℕ), ContDiffOn ℝ s (fun y => -(1 / 2 : ℝ) * ∑ m : Fin 2,
        jDomChart M ic l y m * fderiv ℝ (fun y' => jMat M ic y' j j') y (planeDir m)) (coverFitSet M.H ic) :=
      fun j' s => contDiffOn_const.mul (ContDiffOn.sum fun m _ =>
        (hsmooth_jDom m s).mul (contDiffOn_fderiv_jMat M ic j j' (planeDir m) s))
    have hmul_w : ∀ j' : Fin M.H.dim, ∃ Cw : ℝ, 0 < Cw ∧ ∀ f : PlaneCoord → ℝ,
        IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p) f →
        IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p)
          (fun y => ((1 / 2 : ℝ) * (∑ r : Fin M.H.dim, jMat M ic y j r *
              fderiv ℝ (fun y' => jMat M ic y' r j') y (planeDir l)) +
            (-(1 / 2 : ℝ) * ∑ m : Fin 2, jDomChart M ic l y m *
              fderiv ℝ (fun y' => jMat M ic y' j j') y (planeDir m)) +
            dbarLinA M b.toCoordinates ic l j j' y) * f y) ∧
        chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p)
          (fun y => ((1 / 2 : ℝ) * (∑ r : Fin M.H.dim, jMat M ic y j r *
              fderiv ℝ (fun y' => jMat M ic y' r j') y (planeDir l)) +
            (-(1 / 2 : ℝ) * ∑ m : Fin 2, jDomChart M ic l y m *
              fderiv ℝ (fun y' => jMat M ic y' j j') y (planeDir m)) +
            dbarLinA M b.toCoordinates ic l j j' y) * f y) ≤
          Cw * chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p) f := fun j' =>
      exists_scalar_mul_bound hO hW hrc (fun s => ((hsm1 j' s).add (hsm2 j' s)).add
        (contDiffOn_dbarLinA M b.toCoordinates ic l j j' s)) hp
    choose Cw hCw_pos hCw_bd using hmul_w
    have hmul_w' : ∀ j' : Fin M.H.dim, ∃ Cw' : ℝ, 0 < Cw' ∧ ∀ f : PlaneCoord → ℝ,
        IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p) f →
        IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p)
          (fun y => (∑ r : Fin M.H.dim, jMat M ic y j r *
            dbarLinA M b.toCoordinates ic l r j' y) * f y) ∧
        chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p)
          (fun y => (∑ r : Fin M.H.dim, jMat M ic y j r *
            dbarLinA M b.toCoordinates ic l r j' y) * f y) ≤
          Cw' * chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p) f := fun j' =>
      exists_scalar_mul_bound hO hW hrc (fun s => ContDiffOn.sum fun r _ =>
        (hsmooth_jMat j r s).mul (contDiffOn_dbarLinA M b.toCoordinates ic l r j' s)) hp
    choose Cw' hCw'_pos hCw'_bd using hmul_w'
    have hpert_all := fun r i =>
      exists_linearized_pertComp_bound hatlas M b.toCoordinates b.isOpen b.zero_mem b.extendsMap
        i (a.param i) l ic r
    choose Cp hCp_nn hCp_bd using hpert_all
    have hmul_j := fun r => exists_scalar_mul_bound (m := k - 1) hO hW hrc (hsmooth_jMat j r) hp
    choose Cjm hCjm_pos hCjm_bd using hmul_j
    let Cij : ℝ := (∑ j' : Fin M.H.dim, Cw j') + (∑ j' : Fin M.H.dim, Cw' j') * CJ +
      (∑ i : ι, Cp j i) + (∑ r : Fin M.H.dim, Cjm r * (∑ i : ι, Cp r i)) * CJ
    have hCij_nn : 0 ≤ Cij := by
      have h1 : 0 ≤ ∑ j' : Fin M.H.dim, Cw j' := Finset.sum_nonneg fun j' _ => (hCw_pos j').le
      have h2 : 0 ≤ ∑ j' : Fin M.H.dim, Cw' j' := Finset.sum_nonneg fun j' _ => (hCw'_pos j').le
      have h3 : 0 ≤ ∑ i : ι, Cp j i := Finset.sum_nonneg fun i _ => hCp_nn j i
      have h4 : 0 ≤ ∑ r : Fin M.H.dim, Cjm r * ∑ i : ι, Cp r i :=
        Finset.sum_nonneg fun r _ => mul_nonneg (hCjm_pos r).le
          (Finset.sum_nonneg fun i _ => hCp_nn r i)
      positivity
    refine ⟨Cij, hCij_nn, fun u => ?_⟩
    set ju := (modelSourceComplexStruct M).1.J u
    have hu_sob : ∀ v : M.U, ∀ j', IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p)
        (M.H.source (M.ξ v) ic j') := fun v j' =>
      isChartSobolev_pred ((M.source (M.ξ v)).1 ⟨v, rfl⟩ ic j').1
    have hle_src : ∀ v : M.U, ∀ j',
        chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p) (M.H.source (M.ξ v) ic j') ≤
          M.H.norm (k - 1) p (M.H.source (M.ξ v)) := fun v j' => by
      unfold Cover.norm
      exact (Finset.single_le_sum (f := fun j'' => chartSobolevNorm (M.H.core ic) (k - 1)
          (ENNReal.ofReal p) (M.H.source (M.ξ v) ic j''))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j')).trans
        (Finset.single_le_sum (f := fun i' => ∑ j'' : Fin M.H.dim,
          chartSobolevNorm (M.H.core i') (k - 1) (ENNReal.ofReal p) (M.H.source (M.ξ v) i' j''))
          (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ic))
    have hS1 := chartSobolev_sum Finset.univ hW hp fun j' _ => (hCw_bd j' _ (hu_sob u j')).1
    have hS2 := chartSobolev_sum Finset.univ hW hp fun j' _ => (hCw'_bd j' _ (hu_sob ju j')).1
    have hS3 := chartSobolev_sum Finset.univ hW hp fun i _ => (hCp_bd j i u).2.1
    have hS4_r : ∀ r : Fin M.H.dim,
        IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p)
          (fun y => jMat M ic y j r * ∑ i : ι,
            deriv (fun s : ℝ => pertComp b.toCoordinates b.φ i (a.param i) l ic r (s • ju) y) 0) ∧
        chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p)
          (fun y => jMat M ic y j r * ∑ i : ι,
            deriv (fun s : ℝ => pertComp b.toCoordinates b.φ i (a.param i) l ic r (s • ju) y) 0) ≤
          Cjm r * (∑ i : ι, Cp r i) * M.H.norm (k - 1) p (M.H.source (M.ξ ju)) := fun r => by
      have hSr := chartSobolev_sum Finset.univ hW hp fun i _ => (hCp_bd r i ju).2.1
      have hMr := hCjm_bd r _ hSr.1
      refine ⟨hMr.1, hMr.2.trans ?_⟩
      have hbd : chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p) _ ≤
          (∑ i : ι, Cp r i) * M.H.norm (k - 1) p (M.H.source (M.ξ ju)) :=
        hSr.2.trans ((Finset.sum_le_sum fun i _ => (hCp_bd r i ju).2.2).trans_eq (Finset.sum_mul ..).symm)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbd (hCjm_pos r).le
    have hS4 := chartSobolev_sum Finset.univ hW hp fun r _ => (hS4_r r).1
    have hAll := chartSobolev_add hW hp (chartSobolev_add hW hp (chartSobolev_add hW hp hS1.1 hS2.1).1 hS3.1).1 hS4.1
    have hae : M.H.target (M.η (modelAU M b u)) l ic j =ᵐ[MeasureTheory.volume.restrict (M.H.core ic)]
        fun y =>
          ((∑ j' : Fin M.H.dim, ((1 / 2 : ℝ) * (∑ r : Fin M.H.dim, jMat M ic y j r *
              fderiv ℝ (fun y' => jMat M ic y' r j') y (planeDir l)) +
            (-(1 / 2 : ℝ) * ∑ m : Fin 2, jDomChart M ic l y m *
              fderiv ℝ (fun y' => jMat M ic y' j j') y (planeDir m)) +
            dbarLinA M b.toCoordinates ic l j j' y) * M.H.source (M.ξ u) ic j' y) +
          (∑ j' : Fin M.H.dim, (∑ r : Fin M.H.dim, jMat M ic y j r *
            dbarLinA M b.toCoordinates ic l r j' y) * M.H.source (M.ξ ju) ic j' y)) +
          (∑ i : ι, deriv (fun s : ℝ => pertComp b.toCoordinates b.φ i (a.param i) l ic j (s • u) y) 0) +
          (∑ r : Fin M.H.dim, jMat M ic y j r * ∑ i : ι,
            deriv (fun s : ℝ => pertComp b.toCoordinates b.φ i (a.param i) l ic r (s • ju) y) 0) := by
      refine (MeasureTheory.ae_restrict_iff' hW.measurableSet).2 (Filter.Eventually.of_forall fun y hy => ?_)
      rw [target_A_U_eq M b u l ic j hy (fun i => (hCp_bd j i u).1 y hy)
        (fun r i => (hCp_bd r i ju).1 y hy)]
      have hT1 : (1 / 2 : ℝ) * ∑ r : Fin M.H.dim, jMat M ic y j r *
          ∑ j' : Fin M.H.dim, fderiv ℝ (fun y' => jMat M ic y' r j') y (planeDir l) *
            M.H.source (M.ξ u) ic j' y =
          ∑ j' : Fin M.H.dim, ((1 / 2 : ℝ) * ∑ r : Fin M.H.dim, jMat M ic y j r *
            fderiv ℝ (fun y' => jMat M ic y' r j') y (planeDir l)) * M.H.source (M.ξ u) ic j' y := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
      have hT2 : (1 / 2 : ℝ) * ∑ m : Fin 2, jDomChart M ic l y m *
          ∑ j' : Fin M.H.dim, fderiv ℝ (fun y' => jMat M ic y' j j') y (planeDir m) *
            M.H.source (M.ξ u) ic j' y =
          ∑ j' : Fin M.H.dim, ((1 / 2 : ℝ) * ∑ m : Fin 2, jDomChart M ic l y m *
            fderiv ℝ (fun y' => jMat M ic y' j j') y (planeDir m)) * M.H.source (M.ξ u) ic j' y := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
      have hT4 : ∑ r : Fin M.H.dim, jMat M ic y j r *
          ∑ j' : Fin M.H.dim, dbarLinA M b.toCoordinates ic l r j' y * M.H.source (M.ξ ju) ic j' y =
          ∑ j' : Fin M.H.dim, (∑ r : Fin M.H.dim, jMat M ic y j r *
            dbarLinA M b.toCoordinates ic l r j' y) * M.H.source (M.ξ ju) ic j' y := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
      rw [hT1, hT2, hT4]
      simp only [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    have heq_norm := (aeInvariant (M.H.core ic) hW (k - 1) (ENNReal.ofReal p) hp _ _ hae.symm hAll.1).2.2.symm
    rw [heq_norm]
    have hB1 : chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p) _ ≤
        (∑ j' : Fin M.H.dim, Cw j') * M.H.norm (k - 1) p (M.H.source (M.ξ u)) :=
      hS1.2.trans ((Finset.sum_le_sum fun j' _ => (hCw_bd j' _ (hu_sob u j')).2.trans
        (mul_le_mul_of_nonneg_left (hle_src u j') (hCw_pos j').le)).trans_eq (Finset.sum_mul ..).symm)
    have hB2 := (hS2.2.trans ((Finset.sum_le_sum fun j' _ => (hCw'_bd j' _ (hu_sob ju j')).2.trans
      (mul_le_mul_of_nonneg_left (hle_src ju j') (hCw'_pos j').le)).trans_eq
        (Finset.sum_mul ..).symm)).trans
      ((mul_le_mul_of_nonneg_left (hCJ u) (Finset.sum_nonneg fun j' _ => (hCw'_pos j').le)).trans_eq
        (mul_assoc _ _ _).symm)
    have hB3 := hS3.2.trans ((Finset.sum_le_sum fun i _ => (hCp_bd j i u).2.2).trans_eq
      (Finset.sum_mul ..).symm)
    have hB4 := (hS4.2.trans ((Finset.sum_le_sum fun r _ => (hS4_r r).2).trans_eq
      (Finset.sum_mul ..).symm)).trans
      ((mul_le_mul_of_nonneg_left (hCJ u) (Finset.sum_nonneg fun r _ =>
        mul_nonneg (hCjm_pos r).le (Finset.sum_nonneg fun i _ => hCp_nn r i))).trans_eq
        (mul_assoc _ _ _).symm)
    have hsum_add := hAll.2.trans (add_le_add_right
      ((chartSobolev_add hW hp (chartSobolev_add hW hp hS1.1 hS2.1).1 hS3.1).2.trans
        (add_le_add_right (chartSobolev_add hW hp hS1.1 hS2.1).2 _)) _)
    have htot := hsum_add.trans (add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4)
    calc _ ≤ _ := htot
      _ = Cij * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by simp only [Cij]; ring
  choose Cij hCij_nn hCij_bd using hcomp_bd
  refine ⟨∑ l : Fin 2, ∑ ic : Fin M.H.count, ∑ j : Fin M.H.dim, Cij l ic j,
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun ic _ => Finset.sum_nonneg fun j _ => hCij_nn l ic j,
    fun u => ?_⟩
  rw [M.tnorm (modelAU M b u)]
  calc ∑ l : Fin 2, M.H.norm (k - 1) p (M.H.target (M.η (modelAU M b u)) l)
      = ∑ l : Fin 2, ∑ ic : Fin M.H.count, ∑ j : Fin M.H.dim,
          chartSobolevNorm (M.H.core ic) (k - 1) (ENNReal.ofReal p)
            (M.H.target (M.η (modelAU M b u)) l ic j) := rfl
    _ ≤ ∑ l : Fin 2, ∑ ic : Fin M.H.count, ∑ j : Fin M.H.dim,
          Cij l ic j * M.H.norm (k - 1) p (M.H.source (M.ξ u)) :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun ic _ => Finset.sum_le_sum fun j _ =>
          hCij_bd l ic j u
    _ = _ := by simp only [← Finset.sum_mul]

/-- Compactness of `C₀ - D₀`. -/
theorem isCompactOperator_C₀_sub_D₀
    (D_met : GraphMetrics X) (hDM : D_met.DMCompatible)
    {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
    (hatlas : atlas.Holomorphic) (A : Finset Idx) (r : StableThickened J β (FinFam data A))
    (M : Vertical.Model r.val k p) (b : Vertical.Chart M) :
    IsCompactOperator (modelC₀ (g := g) (n := n) M b - modelD₀ (g := g) (n := n) M b) := by
  obtain ⟨C, hC_nn, hAU⟩ := exists_A_U_low_norm_bound hatlas M b
  have hAU_cpt : IsCompactOperator (modelAU M b) := by
    refine compact_of_seq (modelAU M b) fun u hu => ?_
    obtain ⟨φ, hφ, hδ⟩ := sourceCompactness W atlas J β D_met g n hDM hatlas Idx data A r k p M u ⟨1, hu⟩
    refine ⟨φ, hφ, Metric.cauchySeq_iff.2 fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hδ (ε / (C + 1)) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have hlt := hN i j hi hj
    have hnn : 0 ≤ M.H.norm (k - 1) p (M.H.source (M.ξ (u (φ i) - u (φ j)))) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    calc ‖modelAU M b (u (φ i) - u (φ j))‖
        ≤ C * M.H.norm (k - 1) p (M.H.source (M.ξ (u (φ i) - u (φ j)))) := hAU _
      _ ≤ (C + 1) * M.H.norm (k - 1) p (M.H.source (M.ξ (u (φ i) - u (φ j)))) := by nlinarith
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε := by field_simp
  let projU : (Base g n × M.U × M.E × M.E) →L[ℝ] M.U :=
    (ContinuousLinearMap.fst ℝ M.U (M.E × M.E)).comp
      (ContinuousLinearMap.snd ℝ (Base g n) (M.U × M.E × M.E))
  let D_E : M.E →L[ℝ] M.Y := (fderiv ℝ b.F b.center).comp (ContinuousLinearMap.inr ℝ M.U M.E)
  let projEE : (Base g n × M.U × M.E × M.E) →L[ℝ] (M.E × M.E) :=
    (ContinuousLinearMap.snd ℝ M.U (M.E × M.E)).comp
      (ContinuousLinearMap.snd ℝ (Base g n) (M.U × M.E × M.E))
  let finPart : (M.E × M.E) →L[ℝ] M.Y :=
    (-(1 / 2 : ℝ)) • (D_E.comp (ContinuousLinearMap.fst ℝ M.E M.E) -
      (modelTargetComplexStruct M).1.J.toContinuousLinearMap.comp
        (D_E.comp (ContinuousLinearMap.snd ℝ M.E M.E)))
  let T₁ : (Base g n × M.U × M.E × M.E) →L[ℝ] M.Y := (-(1 / 2 : ℝ)) • ((modelAU M b).comp projU)
  let T₂ : (Base g n × M.U × M.E × M.E) →L[ℝ] M.Y := finPart.comp projEE
  have hsplit : modelC₀ (g := g) (n := n) M b - modelD₀ (g := g) (n := n) M b = T₁ + T₂ := by
    apply ContinuousLinearMap.ext; rintro ⟨u, v, e, t⟩
    have hD1 : fderiv ℝ b.F b.center (v, e) =
        fderiv ℝ b.F b.center (v, 0) + fderiv ℝ b.F b.center (0, e) := by
      rw [← map_add]; congr 1; simp
    have hD2 : fderiv ℝ b.F b.center ((modelSourceComplexStruct M).1.J v, -t) =
        fderiv ℝ b.F b.center ((modelSourceComplexStruct M).1.J v, 0) -
          fderiv ℝ b.F b.center (0, t) := by
      rw [← map_sub]; congr 1; simp
    change ((1 / 2 : ℝ) • (fderiv ℝ b.F b.center (v, e) -
        (modelTargetComplexStruct M).1.J
          (fderiv ℝ b.F b.center ((modelSourceComplexStruct M).1.J v, -t))) -
        fderiv ℝ b.F b.center (v, e)) =
      (-(1 / 2 : ℝ)) • (fderiv ℝ b.F b.center (v, 0) +
        (modelTargetComplexStruct M).1.J
          (fderiv ℝ b.F b.center ((modelSourceComplexStruct M).1.J v, 0))) +
      (-(1 / 2 : ℝ)) • (fderiv ℝ b.F b.center (0, e) -
        (modelTargetComplexStruct M).1.J (fderiv ℝ b.F b.center (0, t)))
    rw [hD1, hD2, map_sub]
    module
  have hT1 : IsCompactOperator T₁ :=
    (hAU_cpt.comp_clm projU).smul (-(1 / 2 : ℝ))
  have hT2 : IsCompactOperator T₂ := by
    refine isCompactOperator_of_finiteDimensional_range T₂ ?_
    have hsub : LinearMap.range T₂.toLinearMap ≤ LinearMap.range finPart.toLinearMap := by
      rintro y ⟨w, rfl⟩; exact ⟨projEE w, rfl⟩
    exact Submodule.finiteDimensional_of_le hsub
  rw [hsplit]
  exact hT1.add hT2

end CompactAntiLinear

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Model
end
