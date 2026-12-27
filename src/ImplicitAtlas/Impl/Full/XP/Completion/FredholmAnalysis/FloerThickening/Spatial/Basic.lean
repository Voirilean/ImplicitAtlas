import ImplicitAtlas.Specs.Full.EL.FloerThickeningDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted.Basic

/-!
# The spatial multiplier of the thickened Floer linearization is bounded and compact

Pardon, arXiv:1309.2370v6, (C.5.7) and §C.11.  For legal chart data `g` the operator which
multiplies a source representative by `g.Z` on the core charts and vanishes on the ends maps the
weighted source row to the weighted target row one order lower; it is bounded by the closed graph
theorem and compact by the Rellich type compactness of the core and finite end windows.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Spatial

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.PuncturedCoreRegression
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange (word_restrict)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted
open scoped ENNReal Topology ContDiff Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Multiplication by `Z` on the core, zero on the ends. -/
def mulImg (D : CylindricalEllipticData ι) (Z : D.A → PlaneCoord → Matrix ι ι ℝ)
    (s : SrcTuple D) : TgtTuple D :=
  (fun a y => Z a y *ᵥ s.1 a y, fun _ _ => 0)

def mulL (D : CylindricalEllipticData ι) (Z : D.A → PlaneCoord → Matrix ι ι ℝ) :
    SrcTuple D →ₗ[ℝ] TgtTuple D where
  toFun := mulImg D Z
  map_add' u v := by
    refine Prod.ext (funext fun a => funext fun y => ?_) (funext fun e => funext fun y => ?_)
    · change Z a y *ᵥ (u.1 a y + v.1 a y) = Z a y *ᵥ u.1 a y + Z a y *ᵥ v.1 a y
      rw [Matrix.mulVec_add]
    · change (0 : ι → ℝ) = 0 + 0
      rw [add_zero]
  map_smul' c u := by
    refine Prod.ext (funext fun a => funext fun y => ?_) (funext fun e => funext fun y => ?_)
    · change Z a y *ᵥ (c • u.1 a y) = c • (Z a y *ᵥ u.1 a y)
      rw [Matrix.mulVec_smul]
    · change (0 : ι → ℝ) = c • 0
      rw [smul_zero]

theorem tgtWeighted_mulImg (D : CylindricalEllipticData ι)
    (Z : D.A → PlaneCoord → Matrix ι ι ℝ) (δb δm : ℝ) (s : SrcTuple D) (e : D.E) :
    tgtWeighted D δb δm (mulImg D Z s) e = fun _ => 0 := by
  funext y
  exact smul_zero _

section Multiplier

variable {D : CylindricalEllipticData ι} {Z : D.A → PlaneCoord → Matrix ι ι ℝ}
  {k : ℕ} {δb δm : ℝ} (hD : D.Admissible k δb δm)
  (hZs : ∀ a i j, SmoothOnAll (D.S.chart a).target (fun y => Z a y i j))
  (hZn : ∀ a b, ∀ y ∈ D.S.overlap a b,
    Z b (D.S.change a b y) * D.src.trans a b ((D.S.chart a).symm y) =
      D.tgt.trans a b ((D.S.chart a).symm y) * Z a y)
  (hZc : ∀ e, ∀ y ∈ (D.endData e).collar,
    Z (D.endData e).chartIdx ((D.endData e).change y) = 0)

theorem core_sub (D : CylindricalEllipticData ι) (a : D.A) :
    D.puncturedCore a ⊆ (D.S.chart a).target := fun _ hy =>
  (subset_closure.trans (D.S.relCompact_core a).2) hy.1

include hZs in
theorem Z_bound (a : D.A) (i j : ι) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ n, ∀ x ∈ D.puncturedCore a,
      ‖iteratedFDeriv ℝ m (fun y => Z a y i j) x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := bounded_on_compact (D.S.isOpen_target a)
    (D.S.relCompact_core a).1 (D.S.relCompact_core a).2 (hZs a i j) n
  exact ⟨C, hC, fun m hm x hx => h m hm x (subset_closure hx.1)⟩

include hD hZs hZn hZc in
theorem mulImg_mem {s : SrcTuple D} (hs : s ∈ srcSections D k δb δm) :
    mulImg D Z s ∈ tgtSections D k δb δm := by
  have hk : 1 ≤ k := by
    have h := order_pred_one_le hD
    omega
  have hu := hs.1
  refine ⟨⟨fun a b => ?_, fun a => ?_⟩, fun e => ?_, fun e => ?_⟩
  · filter_upwards [hu.1 a b,
      ae_restrict_mem (hD.isOpen_puncturedOverlap a b).measurableSet] with y hy hm
    change Z b (D.S.change a b y) *ᵥ s.1 b (D.S.chart b ((D.S.chart a).symm y)) =
      D.tgt.trans a b ((D.S.chart a).symm y) *ᵥ (Z a y *ᵥ s.1 a y)
    change Z b (D.S.chart b ((D.S.chart a).symm y)) *ᵥ
        s.1 b (D.S.chart b ((D.S.chart a).symm y)) =
      D.tgt.trans a b ((D.S.chart a).symm y) *ᵥ (Z a y *ᵥ s.1 a y)
    rw [hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun M => M *ᵥ s.1 a y) (hZn a b y hm.1)
  · have h := chartVec_mul (M := Z a) (hD.isOpen_puncturedCore a) hk
      (fun i j m => (hZs a i j m).mono (core_sub D a))
      (fun i j => Z_bound hZs a i j k) (hu.2 a)
    exact fun i => chartSobolev_mono (Nat.sub_le _ _) (h i)
  · rw [tgtWeighted_mulImg]
    exact fun i => endSobolev_zero (dir := (D.endData e).direction)
      (N := (D.endData e).start)
  · filter_upwards [ae_restrict_mem (D.endData e).isOpen_collar.measurableSet] with y hm
    change Z (D.endData e).chartIdx ((D.endData e).change y) *ᵥ
        s.1 (D.endData e).chartIdx ((D.endData e).change y) =
      (D.endData e).tgtFrame y *ᵥ (0 : ι → ℝ)
    rw [hZc e y hm, Matrix.zero_mulVec, Matrix.mulVec_zero]

include hD hZs hZn hZc in
theorem mulImg_closed (s : ℕ → SrcTuple D) (η : TgtTuple D)
    (hs : ∀ n, s n ∈ srcSections D k δb δm) (hη : η ∈ tgtSections D k δb δm)
    (hn : Tendsto (fun n => srcNorm D k (s n)) atTop (𝓝 0))
    (hm : Tendsto (fun n => tgtNorm D k δb δm (mulImg D Z (s n) - η)) atTop (𝓝 0)) :
    tgtNorm D k δb δm η = 0 := by
  have hk' : 1 ≤ k - 1 := order_pred_one_le hD
  have hF := fun n => mulImg_mem hD hZs hZn hZc (hs n)
  have hsnn : ∀ (t : SrcTuple D) (e : D.E), 0 ≤ (∑ i, |t.2.1 e i|) +
      endSobolevNormVec (D.endData e).region k (t.2.2 e) := fun t e =>
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (endVecNorm_nonneg _ _ _)
  have hcoreSrc : ∀ n a, chartSobolevNormVec (D.puncturedCore a) k 2 ((s n).1 a) ≤
      srcNorm D k (s n) := by
    intro n a
    refine le_trans (Finset.single_le_sum
      (f := fun a => chartSobolevNormVec (D.puncturedCore a) k 2 ((s n).1 a))
      (fun _ _ => sobolevNormVec_nonneg _ _ _) (Finset.mem_univ a)) ?_
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hsnn (s n) e)
  have core0 : ∀ a i, ∀ᵐ y ∂volume.restrict (D.puncturedCore a), η.1 a y i = 0 := by
    intro a i
    have hU := hD.isOpen_puncturedCore a
    refine limit_zero (Z a) (fun n => (s n).1 a) (fun y => η.1 a y i) i
      (fun n j => chart_aesm ((hs n).1.2 a j))
      (fun j => chart_tendsto hU (fun n => (hs n).1.2 a j)
        (fun n => (sobolevNorm_le_vec ((s n).1 a) j).trans (hcoreSrc n a)) hn)
      (fun n => ?_) ?_
    · exact chart_aesm (sobolev_sub hU ((hF n).1.2 a i) (hη.1.2 a i))
    · refine chart_tendsto hU (fun n => sobolev_sub hU ((hF n).1.2 a i) (hη.1.2 a i))
        (fun n => ?_) hm
      refine le_trans (puncturedNorm_le D (k - 1) (mulImg D Z (s n) - η).1 a i) ?_
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => endVecNorm_nonneg _ _ _)
  have hterm : ∀ e, endSobolevNormVec (D.endData e).region (k - 1)
      (tgtWeighted D δb δm η e) = 0 := by
    intro e
    have hηs : ∀ i, IsEndSobolev (D.endData e).region (k - 1)
        (fun y => tgtWeighted D δb δm η e y i) := fun i => hη.2.1 e i
    refine Finset.sum_eq_zero fun i _ => le_antisymm ?_ (endNorm_nonneg _ _ _)
    refine ge_of_tendsto' hm fun n => ?_
    have e2 : (fun y => tgtWeighted D δb δm (mulImg D Z (s n) - η) e y i) =
        fun y => (-1) * tgtWeighted D δb δm η e y i := by
      funext y
      change (_ • ((0 : ι → ℝ) - η.2 e y)) i = (-1) * (_ • η.2 e y) i
      rw [zero_sub, smul_neg, Pi.neg_apply, neg_one_mul]
    have h1 := endNorm_smul (dir := (D.endData e).direction)
      (N := (D.endData e).start) hk' (-1) (hηs i)
    rw [abs_neg, abs_one, one_mul] at h1
    refine le_of_eq_of_le h1.symm ?_
    change endSobolevNorm (D.endData e).region (k - 1)
      (fun y => (-1) * tgtWeighted D δb δm η e y i) ≤ _
    rw [← e2]
    refine (endNorm_le_vec _ _ (tgtWeighted D δb δm (mulImg D Z (s n) - η) e) i).trans ?_
    refine le_trans (Finset.single_le_sum (f := fun e =>
      endSobolevNormVec (D.endData e).region (k - 1)
        (tgtWeighted D δb δm (mulImg D Z (s n) - η) e))
      (fun _ _ => endVecNorm_nonneg _ _ _) (Finset.mem_univ e)) ?_
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sobolevNormVec_nonneg _ _ _)
  have h1 : D.puncturedSobolevNorm (k - 1) 2 η.1 = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ =>
      chartNorm_ae_zero (hD.isOpen_puncturedCore a) _ (core0 a i)
  unfold tgtNorm
  rw [h1, zero_add]
  exact Finset.sum_eq_zero fun e _ => hterm e

end Multiplier

theorem proved :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι)
      (g : Thickening.ChartData L) (k : ℕ) (δb δm : ℝ),
      L.data.Admissible k δb δm → g.Legal →
      ∀ R : ComparisonRealization L.data k δb δm,
        ∃ spatial : R.XsW →L[ℝ] R.XtW,
          IsCompactOperator spatial ∧
          ∀ w s η, R.relSW w s → R.relTW (spatial w) η →
            (∀ a, ∀ᵐ y ∂(volume.restrict (L.data.puncturedTarget a)),
              η.1 a y = (g.Z a y).mulVec (s.1 a y)) ∧
              ∀ e, ∀ᵐ y ∂(volume.restrict (L.data.endData e).region.strip), η.2 e y = 0 := by
  intro ι _ _ L g k δb δm hD hg R
  have hZs : ∀ a i j, SmoothOnAll (L.data.S.chart a).target (fun y => g.Z a y i j) :=
    fun a i j m => hg.smoothZ a i j m
  have hZn := hg.naturalZ
  have hZc := hg.collarZ
  obtain ⟨Zw, hZw⟩ : ∃ Zw : R.XsW →L[ℝ] R.XtW,
      ∀ x s, R.relSW x s → R.relTW (Zw x) (mulImg L.data g.Z s) :=
    exists_lift R.classSW R.classTW (mulL L.data g.Z)
      (fun _ hs => mulImg_mem hD hZs hZn hZc hs)
      (fun s η hs hη hn hm => mulImg_closed hD hZs hZn hZc s η hs hη hn hm)
  refine ⟨Zw, compact_of_subseq Zw fun x hx => ?_, fun x s η hs hη => ?_⟩
  swap
  · have h := R.classTW.rel_add _ _ _ _ hη (R.classTW.rel_smul (-1) _ _ (hZw x s hs))
    rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at h
    have h0 : tgtNorm L.data k δb δm (η - mulImg L.data g.Z s) = 0 := by
      rw [← R.classTW.norm_rep _ _ h, norm_zero]
    have h1 := tgt_ae_eq hD (R.classTW.rep_mem _ _ hη) (R.classTW.rep_mem _ _ (hZw x s hs)) h0
    exact ⟨fun a => h1.1 a, fun e => h1.2 e⟩
  have hk1 : 1 ≤ k - 1 := order_pred_one_le hD
  have hk : 1 ≤ k := by omega
  have hnk : k - 1 ≤ k := Nat.sub_le k 1
  choose s hs using fun n => R.classSW.exists_rep (x n)
  have hsc : ∀ n, s n ∈ srcSections L.data k δb δm := fun n => R.classSW.rep_mem _ _ (hs n)
  have hsn : ∀ n, srcNorm L.data k (s n) ≤ 1 := fun n => by
    rw [← R.classSW.norm_rep _ _ (hs n)]
    exact hx n
  have hvec : ∀ (r : CylinderRegion) (m : ℕ) (f : PlaneCoord → ι → ℝ),
      0 ≤ endSobolevNormVec r m f := fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hchart : ∀ (U : Set PlaneCoord) (m : ℕ) (f : PlaneCoord → ι → ℝ),
      0 ≤ chartSobolevNormVec U m 2 f := fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hsum : ∀ n (e : L.data.E), 0 ≤ (∑ i, |(s n).2.1 e i|) +
      endSobolevNormVec (L.data.endData e).region k ((s n).2.2 e) := fun n e =>
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hvec _ _ _)
  have hcore : ∀ n, L.data.puncturedSobolevNorm k 2 (s n).1 ≤ 1 := fun n =>
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hsum n e)) (hsn n)
  have hend : ∀ n e, (∑ i, |(s n).2.1 e i|) +
      endSobolevNormVec (L.data.endData e).region k ((s n).2.2 e) ≤ 1 := by
    intro n e
    refine le_trans ?_ (hsn n)
    refine le_trans (Finset.single_le_sum (f := fun e => (∑ i, |(s n).2.1 e i|) +
      endSobolevNormVec (L.data.endData e).region k ((s n).2.2 e)) (fun e _ => hsum n e)
      (Finset.mem_univ e)) ?_
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => hchart _ _ _)
  have hc1 : ∀ n e i, |(s n).2.1 e i| ≤ 1 := fun n e i =>
    (Finset.single_le_sum (f := fun i => |(s n).2.1 e i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_right (hvec _ _ _)).trans (hend n e))
  have hρ1 : ∀ n e, endSobolevNormVec (L.data.endData e).region k ((s n).2.2 e) ≤ 1 := fun n e =>
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hend n e)
  have hcol : ∀ e : L.data.E, ∃ w : ℝ,
      (L.data.endData e).collar = (L.data.endData e).region.collarStrip w := by
    intro e
    obtain ⟨w, -, -, -, -, hcol, -⟩ := (hD.ends e).collar_gluing
    exact ⟨w, hcol⟩
  choose w hw using hcol
  set f : ℕ → L.data.E → PlaneCoord → ι → ℝ := fun n e y =>
    chi L.data e (w e) y • (s n).2.1 e +
      Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y) •
        (s n).2.2 e y with hf
  have hfi : ∀ n e i, (fun y => f n e y i) = fun y => chi L.data e (w e) y * (s n).2.1 e i +
      Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y) *
        (s n).2.2 e y i := fun _ _ _ => rfl
  have hfend : ∀ e : L.data.E, ∃ Bf : ℝ, ∀ n,
      IsEndSobolevVec (L.data.endData e).region k (f n e) ∧
        endSobolevNormVec (L.data.endData e).region k (f n e) ≤ Bf := by
    intro e
    set dir := (L.data.endData e).direction
    set N := (L.data.endData e).start
    set W := L.data.endWeight δb δm e with hWdef
    have hW : 0 < W := weight_pos hD e
    obtain ⟨hes, Ke, hKe, hKeb⟩ := exp_bound dir N (-W) k
    have heb : ∀ m ≤ k, ∀ y ∈ (dir.region N).strip,
        ‖iteratedFDeriv ℝ m (fun z => Real.exp (-W * (dir.region N).distance z)) y‖ ≤ Ke := by
      intro m hm y hy
      refine (hKeb m hm y hy).trans (mul_le_of_le_one_right hKe (Real.exp_le_one_iff.2 ?_))
      rw [neg_mul]
      exact neg_nonpos.2 (mul_nonneg hW.le (distance_pos dir N hy).le)
    have hep : ∀ y ∈ (dir.region N).strip,
        Real.exp (-W * (dir.region N).distance (y + planeDir 0)) =
          Real.exp (-W * (dir.region N).distance y) := by
      intro y _
      have h1 := (dir.region N).distance_add_period y 1
      rw [one_smul] at h1
      rw [h1]
    have hχ : IsEndSobolev (dir.region N) k (chi L.data e (w e)) :=
      chi_sobolev L.data hk e (w e)
    refine ⟨∑ _i : ι, (endSobolevNorm (dir.region N) k (chi L.data e (w e)) +
      mulConst k * Ke), fun n => ?_⟩
    have hρ : ∀ i, IsEndSobolev (dir.region N) k (fun y => (s n).2.2 e y i) :=
      fun i => (hsc n).2.2.1 e i
    have h1 : ∀ i, IsEndSobolev (dir.region N) k
        (fun y => (s n).2.1 e i * chi L.data e (w e) y) :=
      fun i => endSobolev_smul hk _ hχ
    have h2 : ∀ i, IsEndSobolev (dir.region N) k
        (fun y => Real.exp (-W * (dir.region N).distance y) * (s n).2.2 e y i) :=
      fun i => end_mul hk hes hKe heb hep (hρ i)
    have e1 : ∀ i, (fun y => f n e y i) = fun y => (s n).2.1 e i * chi L.data e (w e) y +
        Real.exp (-W * (dir.region N).distance y) * (s n).2.2 e y i := by
      intro i
      rw [hfi]
      funext y
      rw [mul_comm ((s n).2.1 e i)]
      rfl
    refine ⟨fun i => ?_, Finset.sum_le_sum fun i _ => ?_⟩
    · rw [e1]
      exact endSobolev_add hk (h1 i) (h2 i)
    · rw [e1]
      refine (endNorm_add_le hk (h1 i) (h2 i)).trans (add_le_add ?_ ?_)
      · refine (endNorm_smul hk _ hχ).le.trans ?_
        exact mul_le_of_le_one_left ENNReal.toReal_nonneg (hc1 n e i)
      · refine (end_mul_le hk hes hKe heb (hρ i)).trans ?_
        refine mul_le_of_le_one_right (mul_nonneg (mulConst_nonneg _) hKe) ?_
        exact (Finset.single_le_sum (f := fun i => endSobolevNorm (dir.region N) k
          (fun y => (s n).2.2 e y i)) (fun _ _ => ENNReal.toReal_nonneg)
          (Finset.mem_univ i)).trans (hρ1 n e)
  choose Bf hBf using hfend
  set C : ℝ := 1 + ∑ e, |Bf e| with hC
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hfb : ∀ n e, endSobolevNormVec (L.data.endData e).region k (f n e) ≤ C := fun n e =>
    ((hBf e n).2.trans (le_abs_self _)).trans
      ((Finset.single_le_sum (f := fun e => |Bf e|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ e)).trans (le_add_of_nonneg_left zero_le_one))
  have hcomp : ∀ n (e : L.data.E), ∀ᵐ y ∂(volume.restrict (L.data.endData e).collar),
      (s n).1 (L.data.endData e).chartIdx ((L.data.endData e).change y) =
        ((L.data.endData e).srcFrame y).mulVec (f n e y) := by
    intro n e
    have hm : MeasurableSet (L.data.endData e).collar := by
      rw [hw e]
      exact ((L.data.endData e).region.isOpen_collarStrip (w e)).measurableSet
    filter_upwards [(hsc n).2.2.2 e, ae_restrict_mem hm] with y hy hmem
    rw [hy]
    have h1 : chi L.data e (w e) y = 1 := by
      rw [hw e] at hmem
      exact chi_one L.data e (le_of_lt hmem.2)
    have h2 : srcEndExpr L.data δb δm (s n) e y = f n e y := by
      simp only [srcEndExpr, hf, h1, one_smul]
    rw [h2]
  obtain ⟨φ, hφ, hcoreC, hendC⟩ := Glue.proved ι L.data k δb δm hD (fun n => (s n).1) f C
    (fun n => (hsc n).1) (fun n e => (hBf e n).1) hcomp (fun n => (hcore n).trans hC1) hfb
  -- multiplication by `Z` is bounded from the core norms to the core norms
  have hKa : ∀ a : L.data.A, ∃ K : ℝ, 0 ≤ K ∧ ∀ f : PlaneCoord → ι → ℝ,
      IsChartSobolevVec (L.data.puncturedCore a) (k - 1) 2 f →
        chartSobolevNormVec (L.data.puncturedCore a) (k - 1) 2 (fun y => g.Z a y *ᵥ f y) ≤
          K * chartSobolevNormVec (L.data.puncturedCore a) (k - 1) 2 f := by
    intro a
    exact chartVec_mul_le (hD.isOpen_puncturedCore a) hk1 (M := g.Z a)
      (fun i j m => (hZs a i j m).mono (core_sub L.data a)) (fun i j => Z_bound hZs a i j (k - 1))
  choose Ka hKa0 hKab using hKa
  set Kco : ℝ := ∑ a, Ka a with hKco
  have hKco0 : 0 ≤ Kco := Finset.sum_nonneg fun a _ => hKa0 a
  refine ⟨φ, hφ, Metric.cauchySeq_iff.2 fun ε hε => ?_⟩
  have hδ : 0 < ε / (Kco + 1) := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := hcoreC _ hδ
  refine ⟨N, fun i hi j hj => ?_⟩
  have hPij := hN i j hi hj
  set m := φ i with hm
  set m' := φ j with hm'
  have hrel : R.relTW (Zw (x m) - Zw (x m'))
      (mulImg L.data g.Z (s m) - mulImg L.data g.Z (s m')) := by
    have h := R.classTW.rel_add _ _ _ _ (hZw _ _ (hs m))
      (R.classTW.rel_smul (-1) _ _ (hZw _ _ (hs m')))
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  show dist (Zw (x m)) (Zw (x m')) < ε
  rw [dist_eq_norm, R.classTW.norm_rep _ _ hrel]
  set η := mulImg L.data g.Z (s m) - mulImg L.data g.Z (s m') with hη
  have hcoreB : L.data.puncturedSobolevNorm (k - 1) 2 η.1 ≤
      Kco * L.data.puncturedSobolevNorm (k - 1) 2 ((s m).1 - (s m').1) := by
    unfold CylindricalEllipticData.puncturedSobolevNorm
    rw [hKco, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    set f : PlaneCoord → ι → ℝ := fun y => (s m).1 a y - (s m').1 a y with hfdef
    have e1 : η.1 a = fun y => g.Z a y *ᵥ f y := by
      funext y
      change g.Z a y *ᵥ (s m).1 a y - g.Z a y *ᵥ (s m').1 a y = _
      rw [hfdef, Matrix.mulVec_sub]
    have hfs : IsChartSobolevVec (L.data.puncturedCore a) (k - 1) 2 f := fun l =>
      sobolev_sub (hD.isOpen_puncturedCore a) (chartSobolev_mono hnk ((hsc m).1.2 a l))
        (chartSobolev_mono hnk ((hsc m').1.2 a l))
    rw [e1]
    refine (hKab a f hfs).trans (mul_le_mul_of_nonneg_left ?_ (hKa0 a))
    exact Finset.single_le_sum (f := fun a => chartSobolevNormVec (L.data.puncturedCore a)
      (k - 1) 2 (((s m).1 - (s m').1) a)) (fun _ _ => hchart _ _ _) (Finset.mem_univ a)
  have hend0 : ∀ e : L.data.E, endSobolevNormVec (L.data.endData e).region (k - 1)
      (tgtWeighted L.data δb δm η e) = 0 := by
    intro e
    refine Finset.sum_eq_zero fun i _ => ?_
    refine endNorm_ae_zero (dir := (L.data.endData e).direction)
      (N := (L.data.endData e).start) hk1 ?_ (Eventually.of_forall fun y => ?_)
    · have h : (fun y => tgtWeighted L.data δb δm η e y i) = fun _ => (0 : ℝ) := by
        funext y
        change (Real.exp (L.data.endWeight δb δm e * (L.data.endData e).region.distance y) •
          ((0 : ι → ℝ) - 0)) i = 0
        rw [sub_self, smul_zero, Pi.zero_apply]
      rw [h]
      have h0 := endSobolev_zero (dir := (L.data.endData e).direction)
        (N := (L.data.endData e).start) (k := k - 1)
      exact h0.1
    · change (Real.exp (L.data.endWeight δb δm e * (L.data.endData e).region.distance y) •
          ((0 : ι → ℝ) - 0)) i = 0
      rw [sub_self, smul_zero, Pi.zero_apply]
  have htot : tgtNorm L.data k δb δm η = L.data.puncturedSobolevNorm (k - 1) 2 η.1 := by
    unfold tgtNorm
    rw [Finset.sum_eq_zero fun e _ => hend0 e, add_zero]
  rw [htot]
  refine lt_of_le_of_lt (hcoreB.trans (mul_le_mul_of_nonneg_left hPij.le hKco0)) ?_
  rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
  nlinarith

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Spatial
end
