import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.ComplexPartner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Spatial.Basic

/-!
# Core-multiplier compactness and `WeakEquation` difference/conjugation lemmas

1. `isCompactOperator_mulZ`: any bounded linear operator `T : r.Xs →L[ℝ] r.Xt` on a cylindrical
   Fredholm realization `r` that acts on representatives as multiplication by a smooth, natural,
   collar-vanishing core matrix field `Z` (and `0` on ends) is compact.
2. `weakEquation_zero_src`, `weakEquation_diff_same_A`, and `weakEquation_conj_mul`: elementary
   distributional identities for `ChartFirstOrder.WeakEquation`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

open Set Filter MeasureTheory Finset
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.PuncturedCoreRegression
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Spatial
open scoped ENNReal Topology ContDiff Matrix

/-! ### 1. Core-multiplier compactness on any `CylindricalFredholmRealization` -/

section MultiplierCompact

theorem rel_sub_of_realization {T X : Type} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {rel : X → T → Prop} {carrier : Set T} {nrm : T → ℝ}
    (r : IsClassRealization X rel carrier nrm) {x₁ x₂ : X} {t₁ t₂ : T}
    (h1 : rel x₁ t₁) (h2 : rel x₂ t₂) : rel (x₁ - x₂) (t₁ - t₂) := by
  have h := r.rel_add x₁ (-1 • x₂) t₁ (-1 • t₂) h1 (r.rel_smul (-1) x₂ t₂ h2)
  simpa [neg_one_smul, sub_eq_add_neg] using h

attribute [local instance] CylindricalFredholmRealization.normedS
  CylindricalFredholmRealization.spaceS CylindricalFredholmRealization.completeS
  CylindricalFredholmRealization.normedT CylindricalFredholmRealization.spaceT
  CylindricalFredholmRealization.completeT

theorem isCompactOperator_mulZ {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (hD : D.Admissible k δb δm)
    (r : CylindricalFredholmRealization D k δb δm)
    (Z : D.A → PlaneCoord → Matrix ι ι ℝ)
    (hZs : ∀ a i j, SmoothOnAll (D.S.chart a).target (fun y => Z a y i j))
    (hZn : ∀ a b, ∀ y ∈ D.S.overlap a b,
      Z b (D.S.change a b y) * D.src.trans a b ((D.S.chart a).symm y) =
        D.tgt.trans a b ((D.S.chart a).symm y) * Z a y)
    (hZc : ∀ e, ∀ y ∈ (D.endData e).collar,
      Z (D.endData e).chartIdx ((D.endData e).change y) = 0)
    (T : r.Xs →L[ℝ] r.Xt)
    (hT : ∀ x s η, r.relS x s → r.relT (T x) η →
      (∀ a, ∀ᵐ y ∂(volume.restrict (D.puncturedTarget a)), η.1 a y = Z a y *ᵥ s.1 a y) ∧
        ∀ e, ∀ᵐ y ∂(volume.restrict (D.endData e).region.strip), η.2 e y = 0) :
    IsCompactOperator T := by
  -- First show `r.relT (T x) (mulImg D Z s)` whenever `r.relS x s`.
  have hT_mul : ∀ x s, r.relS x s → r.relT (T x) (mulImg D Z s) := by
    intro x s hs
    obtain ⟨η, hη⟩ := r.isRealizationT.exists_rep (T x)
    have hmul_mem : mulImg D Z s ∈ tgtSections D k δb δm :=
      mulImg_mem hD hZs hZn hZc (r.isRealizationS.rep_mem x s hs)
    obtain ⟨y, hy⟩ := r.isRealizationT.surj (mulImg D Z s) hmul_mem
    have hsub_rel := rel_sub_of_realization r.isRealizationT hη hy
    have hsub_mem := r.isRealizationT.rep_mem _ _ hsub_rel
    obtain ⟨hc, he⟩ := hT x s η hs hη
    have hc0 : ∀ a i, ∀ᵐ z ∂(volume.restrict (D.puncturedTarget a)),
        (η - mulImg D Z s).1 a z i = 0 := by
      intro a i; filter_upwards [hc a] with z hz
      show η.1 a z i - (Z a z *ᵥ s.1 a z) i = 0; rw [hz, sub_self]
    have he0 : ∀ e i, ∀ᵐ z ∂(volume.restrict (D.endData e).region.strip),
        (η - mulImg D Z s).2 e z i = 0 := by
      intro e i; filter_upwards [he e] with z hz
      show η.2 e z i - 0 = 0; rw [hz, Pi.zero_apply, sub_self]
    have hn0 := tgtNorm_eq_zero_of_ae_zero hD hsub_mem hc0 he0
    have heq : T x = y := sub_eq_zero.mp (norm_eq_zero.mp (by rw [r.isRealizationT.norm_rep _ _ hsub_rel, hn0]))
    rwa [heq]
  -- Apply `compact_of_subseq` via Rellich-type compactness `Glue.proved` (as in `Spatial/Basic.lean`).
  refine compact_of_subseq T fun x hx => ?_
  have hk1 : 1 ≤ k - 1 := order_pred_one_le hD
  have hk : 1 ≤ k := by omega
  have hnk : k - 1 ≤ k := Nat.sub_le k 1
  choose s hs using fun n => r.isRealizationS.exists_rep (x n)
  have hsc : ∀ n, s n ∈ srcSections D k δb δm := fun n => r.isRealizationS.rep_mem _ _ (hs n)
  have hsn : ∀ n, srcNorm D k (s n) ≤ 1 := fun n => by
    rw [← r.isRealizationS.norm_rep _ _ (hs n)]; exact hx n
  have hvec : ∀ (reg : CylinderRegion) (m : ℕ) (f : PlaneCoord → ι → ℝ),
      0 ≤ endSobolevNormVec reg m f := fun _ _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hchart : ∀ (U : Set PlaneCoord) (m : ℕ) (f : PlaneCoord → ι → ℝ),
      0 ≤ chartSobolevNormVec U m 2 f := fun _ _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hsum : ∀ n (e : D.E), 0 ≤ (∑ i, |(s n).2.1 e i|) +
      endSobolevNormVec (D.endData e).region k ((s n).2.2 e) := fun n e =>
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hvec _ _ _)
  have hcore : ∀ n, D.puncturedSobolevNorm k 2 (s n).1 ≤ 1 := fun n =>
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hsum n e)) (hsn n)
  have hend : ∀ n e, (∑ i, |(s n).2.1 e i|) +
      endSobolevNormVec (D.endData e).region k ((s n).2.2 e) ≤ 1 := fun n e =>
    le_trans (le_trans (Finset.single_le_sum (f := fun e => (∑ i, |(s n).2.1 e i|) +
      endSobolevNormVec (D.endData e).region k ((s n).2.2 e)) (fun e _ => hsum n e)
      (Finset.mem_univ e)) (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => hchart _ _ _))) (hsn n)
  have hc1 : ∀ n e i, |(s n).2.1 e i| ≤ 1 := fun n e i =>
    (Finset.single_le_sum (f := fun i => |(s n).2.1 e i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans ((le_add_of_nonneg_right (hvec _ _ _)).trans (hend n e))
  have hρ1 : ∀ n e, endSobolevNormVec (D.endData e).region k ((s n).2.2 e) ≤ 1 := fun n e =>
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hend n e)
  have hcol : ∀ e : D.E, ∃ w : ℝ, (D.endData e).collar = (D.endData e).region.collarStrip w := by
    intro e; obtain ⟨w, -, -, -, -, hcol, -⟩ := (hD.ends e).collar_gluing; exact ⟨w, hcol⟩
  choose w hw using hcol
  set f : ℕ → D.E → PlaneCoord → ι → ℝ := fun n e y =>
    chi D e (w e) y • (s n).2.1 e +
      Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance y) • (s n).2.2 e y with hf
  have hfend : ∀ e : D.E, ∃ Bf : ℝ, ∀ n,
      IsEndSobolevVec (D.endData e).region k (f n e) ∧
        endSobolevNormVec (D.endData e).region k (f n e) ≤ Bf := by
    intro e
    set dir := (D.endData e).direction
    set N := (D.endData e).start
    set W := D.endWeight δb δm e
    have hW : 0 < W := (hD.weight_mem_Ioo e).1
    obtain ⟨hes, Ke, hKe, hKeb⟩ := exp_bound dir N (-W) k
    have heb : ∀ m ≤ k, ∀ y ∈ (dir.region N).strip,
        ‖iteratedFDeriv ℝ m (fun z => Real.exp (-W * (dir.region N).distance z)) y‖ ≤ Ke := by
      intro m hm y hy
      refine (hKeb m hm y hy).trans (mul_le_of_le_one_right hKe (Real.exp_le_one_iff.2 ?_))
      rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg hW.le (distance_pos dir N hy).le)
    have hep : ∀ y ∈ (dir.region N).strip,
        Real.exp (-W * (dir.region N).distance (y + planeDir 0)) =
          Real.exp (-W * (dir.region N).distance y) := by
      intro y _; have h1 := (dir.region N).distance_add_period y 1; rw [one_smul] at h1; rw [h1]
    have hχ : IsEndSobolev (dir.region N) k (chi D e (w e)) := chi_sobolev D hk e (w e)
    refine ⟨∑ _i : ι, (endSobolevNorm (dir.region N) k (chi D e (w e)) + mulConst k * Ke), fun n => ?_⟩
    have hρ : ∀ i, IsEndSobolev (dir.region N) k (fun y => (s n).2.2 e y i) := fun i => (hsc n).2.2.1 e i
    have h1 : ∀ i, IsEndSobolev (dir.region N) k (fun y => (s n).2.1 e i * chi D e (w e) y) :=
      fun i => endSobolev_smul hk _ hχ
    have h2 : ∀ i, IsEndSobolev (dir.region N) k
        (fun y => Real.exp (-W * (dir.region N).distance y) * (s n).2.2 e y i) :=
      fun i => end_mul hk hes hKe heb hep (hρ i)
    have e1 : ∀ i, (fun y => f n e y i) = fun y => (s n).2.1 e i * chi D e (w e) y +
        Real.exp (-W * (dir.region N).distance y) * (s n).2.2 e y i := fun i => by
      funext y; change chi D e (w e) y * (s n).2.1 e i + _ = _; rw [mul_comm]; rfl
    refine ⟨fun i => ?_, Finset.sum_le_sum fun i _ => ?_⟩
    · rw [e1]; exact endSobolev_add hk (h1 i) (h2 i)
    · rw [e1]
      refine (endNorm_add_le hk (h1 i) (h2 i)).trans (add_le_add ?_ ?_)
      · exact (endNorm_smul hk _ hχ).le.trans (mul_le_of_le_one_left ENNReal.toReal_nonneg (hc1 n e i))
      · refine (end_mul_le hk hes hKe heb (hρ i)).trans ?_
        refine mul_le_of_le_one_right (mul_nonneg (mulConst_nonneg _) hKe) ?_
        exact (Finset.single_le_sum (f := fun i => endSobolevNorm (dir.region N) k
          (fun y => (s n).2.2 e y i)) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans (hρ1 n e)
  choose Bf hBf using hfend
  set C : ℝ := 1 + ∑ e, |Bf e|
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hfb : ∀ n e, endSobolevNormVec (D.endData e).region k (f n e) ≤ C := fun n e =>
    ((hBf e n).2.trans (le_abs_self _)).trans
      ((Finset.single_le_sum (f := fun e => |Bf e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)).trans
        (le_add_of_nonneg_left zero_le_one))
  have hcomp : ∀ n (e : D.E), ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
      (s n).1 (D.endData e).chartIdx ((D.endData e).change y) = ((D.endData e).srcFrame y).mulVec (f n e y) := by
    intro n e
    have hm : MeasurableSet (D.endData e).collar := by
      rw [hw e]; exact ((D.endData e).region.isOpen_collarStrip (w e)).measurableSet
    filter_upwards [(hsc n).2.2.2 e, ae_restrict_mem hm] with y hy hmem
    rw [hy]
    have h1 : chi D e (w e) y = 1 := by rw [hw e] at hmem; exact chi_one D e (le_of_lt hmem.2)
    have h2 : srcEndExpr D δb δm (s n) e y = f n e y := by simp only [srcEndExpr, hf, h1, one_smul]
    rw [h2]
  obtain ⟨φ, hφ, hcoreC, -⟩ := Glue.proved ι D k δb δm hD (fun n => (s n).1) f C
    (fun n => (hsc n).1) (fun n e => (hBf e n).1) hcomp (fun n => (hcore n).trans hC1) hfb
  have hKa : ∀ a : D.A, ∃ K : ℝ, 0 ≤ K ∧ ∀ g : PlaneCoord → ι → ℝ,
      IsChartSobolevVec (D.puncturedCore a) (k - 1) 2 g →
        chartSobolevNormVec (D.puncturedCore a) (k - 1) 2 (fun y => Z a y *ᵥ g y) ≤
          K * chartSobolevNormVec (D.puncturedCore a) (k - 1) 2 g := fun a =>
    chartVec_mul_le (hD.isOpen_puncturedCore a) hk1 (M := Z a)
      (fun i j m => (hZs a i j m).mono (core_sub D a)) (fun i j => Z_bound hZs a i j (k - 1))
  choose Ka hKa0 hKab using hKa
  set Kco : ℝ := ∑ a, Ka a with hKco
  have hKco0 : 0 ≤ Kco := Finset.sum_nonneg fun a _ => hKa0 a
  refine ⟨φ, hφ, Metric.cauchySeq_iff.2 fun ε hε => ?_⟩
  have hδ : 0 < ε / (Kco + 1) := div_pos hε (by linarith)
  obtain ⟨N₀, hN₀⟩ := hcoreC _ hδ
  refine ⟨N₀, fun i hi j hj => ?_⟩
  have hPij := hN₀ i j hi hj
  set m := φ i; set m' := φ j
  have hrel : r.relT (T (x m) - T (x m')) (mulImg D Z (s m) - mulImg D Z (s m')) :=
    rel_sub_of_realization r.isRealizationT (hT_mul _ _ (hs m)) (hT_mul _ _ (hs m'))
  show dist (T (x m)) (T (x m')) < ε
  rw [dist_eq_norm, r.isRealizationT.norm_rep _ _ hrel]
  set η := mulImg D Z (s m) - mulImg D Z (s m')
  have hcoreB : D.puncturedSobolevNorm (k - 1) 2 η.1 ≤
      Kco * D.puncturedSobolevNorm (k - 1) 2 ((s m).1 - (s m').1) := by
    unfold CylindricalEllipticData.puncturedSobolevNorm
    rw [hKco, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    set g : PlaneCoord → ι → ℝ := fun y => (s m).1 a y - (s m').1 a y
    have e1 : η.1 a = fun y => Z a y *ᵥ g y := by
      funext y; change Z a y *ᵥ (s m).1 a y - Z a y *ᵥ (s m').1 a y = _; rw [Matrix.mulVec_sub]
    have hgs : IsChartSobolevVec (D.puncturedCore a) (k - 1) 2 g := fun l =>
      sobolev_sub (hD.isOpen_puncturedCore a) (chartSobolev_mono hnk ((hsc m).1.2 a l))
        (chartSobolev_mono hnk ((hsc m').1.2 a l))
    rw [e1]
    refine (hKab a g hgs).trans (mul_le_mul_of_nonneg_left ?_ (hKa0 a))
    exact Finset.single_le_sum (f := fun a => chartSobolevNormVec (D.puncturedCore a) (k - 1) 2
      (((s m).1 - (s m').1) a)) (fun _ _ => hchart _ _ _) (Finset.mem_univ a)
  have hend0 : ∀ e : D.E, endSobolevNormVec (D.endData e).region (k - 1)
      (tgtWeighted D δb δm η e) = 0 := by
    intro e
    refine Finset.sum_eq_zero fun i _ => ?_
    refine endNorm_ae_zero (dir := (D.endData e).direction) (N := (D.endData e).start) hk1 ?_
      (Eventually.of_forall fun y => ?_)
    · have h : (fun y => tgtWeighted D δb δm η e y i) = fun _ => (0 : ℝ) := by
        funext y
        change (Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • ((0 : ι → ℝ) - 0)) i = 0
        rw [sub_self, smul_zero, Pi.zero_apply]
      rw [h]; exact (endSobolev_zero (dir := (D.endData e).direction) (N := (D.endData e).start) (k := k - 1)).1
    · change (Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • ((0 : ι → ℝ) - 0)) i = 0
      rw [sub_self, smul_zero, Pi.zero_apply]
  have htot : tgtNorm D k δb δm η = D.puncturedSobolevNorm (k - 1) 2 η.1 := by
    unfold tgtNorm; rw [Finset.sum_eq_zero fun e _ => hend0 e, add_zero]
  rw [htot]
  refine lt_of_le_of_lt (hcoreB.trans (mul_le_mul_of_nonneg_left hPij.le hKco0)) ?_
  rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
  nlinarith

end MultiplierCompact

/-! ### 2. `WeakEquation` zero, difference, and smooth-conjugation identities -/

section WeakIdentities

theorem locallyIntegrableOn_proj {ι : Type} [Fintype ι] {U : Set PlaneCoord}
    {f : PlaneCoord → ι → ℝ} (hf : LocallyIntegrableOn f U volume) (b : ι) :
    LocallyIntegrableOn (fun x => f x b) U volume := fun x hx => by
  obtain ⟨s, hs, hInt⟩ := hf x hx
  exact ⟨s, hs, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b).integrable_comp hInt⟩

theorem locallyIntegrableOn_finset_sum {α : Type*} {U : Set PlaneCoord} (s : Finset α)
    {f : α → PlaneCoord → ℝ} (hf : ∀ a ∈ s, LocallyIntegrableOn (f a) U volume) :
    LocallyIntegrableOn (fun x => ∑ a ∈ s, f a x) U volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (locallyIntegrableOn_const (0 : ℝ))
  | @insert a t ha ih =>
    have h1 : (fun x => ∑ b ∈ insert a t, f b x) = fun x => f a x + ∑ b ∈ t, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- If `u = 0` a.e. on open `U` and `L.WeakEquation U u η`, then `η = 0` a.e. on `U`. -/
theorem weakEquation_zero_src {ι : Type} [Fintype ι] (L : ChartFirstOrder ι)
    {U : Set PlaneCoord} (hU : IsOpen U) {u η : PlaneCoord → ι → ℝ}
    (hW : L.WeakEquation U u η) (hu : ∀ᵐ x ∂(volume.restrict U), u x = 0) :
    ∀ᵐ x ∂(volume.restrict U), η x = 0 := by
  have hcomp : ∀ b : ι, ∀ᵐ x ∂(volume.restrict U), η x b = 0 := by
    intro b
    have hl : LocallyIntegrableOn (fun x => η x b) U volume :=
      locallyIntegrableOn_proj hW.2.1 b
    refine ae_eq_of_integral_mul_eq hU hl (locallyIntegrableOn_const 0) fun φ hφ => ?_
    have e := hW.2.2 b φ hφ
    unfold ChartFirstOrder.defect nodeDefectPairing at e
    have h0 : ∫ x in U, ∑ a, u x a * L.adjointTest b φ x a = 0 := by
      have hae : (fun x => ∑ a, u x a * L.adjointTest b φ x a) =ᵐ[volume.restrict U] (fun _ => (0 : ℝ)) := by
        filter_upwards [hu] with x hx; simp [hx]
      rw [integral_congr_ae hae, integral_zero]
    simp only [zero_mul, integral_zero]
    linarith
  filter_upwards [ae_all_iff.mpr hcomp] with x hx
  exact funext hx

/-- For an operator `L` with constant `A` and continuous `B` on open `U`, `u · L.adjointTest b φ`
is integrable on `U` whenever `u` is locally integrable on `U`. -/
theorem integrableOn_mul_adjointTest {ι : Type} [Fintype ι] [DecidableEq ι] (L : ChartFirstOrder ι)
    {U : Set PlaneCoord} (hU : IsOpen U)
    (hAconst : ∀ x dir, L.A x dir = L.A 0 dir)
    (hB : ∀ i j, ContinuousOn (fun x => L.B x i j) U)
    {u : PlaneCoord → ι → ℝ} (hu : LocallyIntegrableOn u U volume)
    (b : ι) {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction U φ) :
    IntegrableOn (fun x => ∑ a, u x a * L.adjointTest b φ x a) U volume := by
  have hadv_eq : ∀ x a, L.adjointTest b φ x a =
      L.B x b a * φ x - ∑ dir : Fin 2, L.A 0 dir b a * fderiv ℝ φ x (planeDir dir) := by
    intro x a
    unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun dir _ => ?_
    have hfn : (fun y => L.A y dir b a * φ y) = fun y => L.A 0 dir b a * φ y :=
      funext fun y => by rw [hAconst y dir]
    rw [hfn, fderiv_const_mul ((hφ.1 1).differentiable le_rfl x), ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hK : IsCompact (tsupport φ) := hφ.2.1
  refine integrable_finset_sum _ fun a _ => ?_
  have hu_a : LocallyIntegrableOn (fun x => u x a) U volume :=
    locallyIntegrableOn_proj hu a
  have hcont : ContinuousOn (fun x => L.adjointTest b φ x a) U := by
    simp_rw [hadv_eq]
    refine ((hB b a).mul (hφ.1 0).continuous.continuousOn).sub ?_
    refine continuousOn_finset_sum _ fun dir _ => ?_
    have hdf : Continuous (fun x => fderiv ℝ φ x (planeDir dir)) :=
      ((hφ.1 2).continuous_fderiv (by decide)).clm_apply continuous_const
    exact continuousOn_const.mul hdf.continuousOn
  have h1 : IntegrableOn (fun x => u x a) (tsupport φ) volume :=
    hu_a.integrableOn_compact_subset hφ.2.2 hK
  have h2 : IntegrableOn (fun x => u x a * L.adjointTest b φ x a) (tsupport φ) volume :=
    h1.mul_continuousOn (hcont.mono hφ.2.2) hK
  refine h2.of_forall_diff_eq_zero hU.measurableSet fun x hx => ?_
  have h0 : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx.2] with y hy
    exact image_eq_zero_of_nmem_tsupport hy
  have hφx : φ x = 0 := h0.self_of_nhds
  have hdfx : fderiv ℝ φ x = 0 := by rw [h0.fderiv_eq]; exact fderiv_const_apply 0
  rw [hadv_eq, hφx, hdfx]
  simp

/-- Difference of two `WeakEquation`s sharing the same constant principal part `A` is multiplication
by `L₁.B - L₂.B`. -/
theorem weakEquation_diff_same_A {ι : Type} [Fintype ι] [DecidableEq ι]
    (L₁ L₂ : ChartFirstOrder ι) (hA : L₁.A = L₂.A)
    (hAconst : ∀ x dir, L₁.A x dir = L₁.A 0 dir)
    {U : Set PlaneCoord} (hU : IsOpen U)
    (hB1 : ∀ i j, ContinuousOn (fun x => L₁.B x i j) U)
    (hB2 : ∀ i j, ContinuousOn (fun x => L₂.B x i j) U)
    {u η₁ η₂ : PlaneCoord → ι → ℝ}
    (h1 : L₁.WeakEquation U u η₁) (h2 : L₂.WeakEquation U u η₂) :
    ∀ᵐ x ∂(volume.restrict U), η₁ x - η₂ x = (L₁.B x - L₂.B x) *ᵥ u x := by
  have hAconst2 : ∀ x dir, L₂.A x dir = L₂.A 0 dir := by rw [← hA]; exact hAconst
  have hcomp : ∀ b : ι, ∀ᵐ x ∂(volume.restrict U),
      η₁ x b - η₂ x b = ((L₁.B x - L₂.B x) *ᵥ u x) b := by
    intro b
    have hl1 : LocallyIntegrableOn (fun x => η₁ x b - η₂ x b) U volume :=
      (locallyIntegrableOn_proj h1.2.1 b).sub (locallyIntegrableOn_proj h2.2.1 b)
    have hl2 : LocallyIntegrableOn (fun x => ((L₁.B x - L₂.B x) *ᵥ u x) b) U volume := by
      have hsum : (fun x => ((L₁.B x - L₂.B x) *ᵥ u x) b) =
          fun x => ∑ a, (L₁.B x b a - L₂.B x b a) * u x a := by
        funext x; simp [Matrix.mulVec, dotProduct]
      rw [hsum]
      refine locallyIntegrableOn_finset_sum _ fun a _ => ?_
      have hc : ContinuousOn (fun x => L₁.B x b a - L₂.B x b a) U := (hB1 b a).sub (hB2 b a)
      have hu_a : LocallyIntegrableOn (fun x => u x a) U volume :=
        locallyIntegrableOn_proj h1.1 a
      exact hu_a.continuousOn_mul hc hU.isLocallyClosed
    refine ae_eq_of_integral_mul_eq hU hl1 hl2 fun φ hφ => ?_
    have e1 := h1.2.2 b φ hφ
    have e2 := h2.2.2 b φ hφ
    unfold ChartFirstOrder.defect nodeDefectPairing at e1 e2
    have hφ_int1 := hφ.integrableOn_mul hU (locallyIntegrableOn_proj h1.2.1 b)
    have hφ_int2 := hφ.integrableOn_mul hU (locallyIntegrableOn_proj h2.2.1 b)
    have hi1 := integrableOn_mul_adjointTest L₁ hU hAconst hB1 h1.1 b hφ
    have hi2 := integrableOn_mul_adjointTest L₂ hU hAconst2 hB2 h2.1 b hφ
    have hadv_diff : ∀ x, (∑ a, u x a * L₁.adjointTest b φ x a) -
        (∑ a, u x a * L₂.adjointTest b φ x a) = ((L₁.B x - L₂.B x) *ᵥ u x) b * φ x := by
      intro x
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ a, u x a * L₁.adjointTest b φ x a - u x a * L₂.adjointTest b φ x a =
          (L₁.B x b a - L₂.B x b a) * u x a * φ x := by
        intro a
        unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
        simp only [hA, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      simp_rw [hterm, ← Finset.sum_mul, Matrix.mulVec, dotProduct, Matrix.sub_apply]
    have hint_lhs : (∫ x in U, ∑ a, u x a * L₁.adjointTest b φ x a) -
        (∫ x in U, ∑ a, u x a * L₂.adjointTest b φ x a) =
        ∫ x in U, ((L₁.B x - L₂.B x) *ᵥ u x) b * φ x := by
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun hU.measurableSet fun x _ => hadv_diff x
    have hlhs_sub : (∫ x in U, (η₁ x b - η₂ x b) * φ x) =
        (∫ x in U, η₁ x b * φ x) - ∫ x in U, η₂ x b * φ x := by
      simp_rw [sub_mul]; exact integral_sub hφ_int1 hφ_int2
    rw [hlhs_sub]
    linarith
  filter_upwards [ae_all_iff.mpr hcomp] with x hx
  exact funext hx

/-- Smooth gauge conjugation of a `WeakEquation`: if `M, M_inv` are smooth inverse matrix fields
commuting with constant `L.A` and with `L.B`, then `L(M u) = M η_conj` and `L u = η_B` imply
`η_conj - η_B = (∑ dir, M_inv * (L.A 0 dir * ∂_dir M)) u` almost everywhere on `U`. -/
theorem weakEquation_conj_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U)
    (hAconst : ∀ x dir, L.A x dir = L.A 0 dir)
    (hB : ∀ i j, ContinuousOn (fun x => L.B x i j) U)
    (M M_inv : PlaneCoord → Matrix ι ι ℝ)
    (hM_smooth : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j))
    (hMinv_smooth : ∀ i j, ContDiff ℝ ∞ (fun x => M_inv x i j))
    (hMinv_mul : ∀ x, M_inv x * M x = 1)
    (hM_commA : ∀ x dir, M_inv x * L.A 0 dir = L.A 0 dir * M_inv x)
    (hM_commB : ∀ x, M_inv x * L.B x = L.B x * M_inv x)
    {u η_conj η_B : PlaneCoord → ι → ℝ}
    (h1 : L.WeakEquation U (fun x => M x *ᵥ u x) (fun x => M x *ᵥ η_conj x))
    (h2 : L.WeakEquation U u η_B)
    (hη_conj_loc : LocallyIntegrableOn η_conj U volume) :
    ∀ᵐ x ∂(volume.restrict U), η_conj x - η_B x =
      (∑ dir : Fin 2, M_inv x * (L.A 0 dir *
        Matrix.of fun i j => fderiv ℝ (fun y => M y i j) x (planeDir dir))) *ᵥ u x := by
  let dM : PlaneCoord → Fin 2 → Matrix ι ι ℝ := fun x dir =>
    Matrix.of fun i j => fderiv ℝ (fun y => M y i j) x (planeDir dir)
  let dMinv : PlaneCoord → Fin 2 → Matrix ι ι ℝ := fun x dir =>
    Matrix.of fun i j => fderiv ℝ (fun y => M_inv y i j) x (planeDir dir)
  let Z : PlaneCoord → Matrix ι ι ℝ := fun x => ∑ dir : Fin 2, M_inv x * (L.A 0 dir * dM x dir)
  -- Key matrix identities at every `x`:
  have hM_mul_Minv : ∀ x, M x * M_inv x = 1 := fun x => Matrix.mul_eq_one_comm.mp (hMinv_mul x)
  have hA_comm_M : ∀ x dir, L.A 0 dir * M x = M x * L.A 0 dir := fun x dir => by
    calc L.A 0 dir * M x = (M x * M_inv x) * (L.A 0 dir * M x) := by rw [hM_mul_Minv x, Matrix.one_mul]
      _ = M x * (M_inv x * L.A 0 dir) * M x := by simp [Matrix.mul_assoc]
      _ = M x * (L.A 0 dir * M_inv x) * M x := by rw [hM_commA x dir]
      _ = M x * L.A 0 dir * (M_inv x * M x) := by simp [Matrix.mul_assoc]
      _ = M x * L.A 0 dir := by rw [hMinv_mul x, Matrix.mul_one]
  have hd_prod : ∀ x dir, dMinv x dir * M x + M_inv x * dM x dir = 0 := by
    intro x dir
    ext b k
    have hconst : (fun y => ∑ c, M_inv y b c * M y c k) = fun _ => (1 : Matrix ι ι ℝ) b k := by
      funext y; rw [← Matrix.mul_apply, hMinv_mul y]
    have hfd0 : fderiv ℝ (fun y => ∑ c, M_inv y b c * M y c k) x (planeDir dir) = 0 := by
      rw [hconst, fderiv_const_apply, ContinuousLinearMap.zero_apply]
    have hd_sum : fderiv ℝ (fun y => ∑ c, M_inv y b c * M y c k) x =
        ∑ c, fderiv ℝ (fun y => M_inv y b c * M y c k) x := by
      have hdiff : ∀ c ∈ (Finset.univ : Finset ι),
          DifferentiableAt ℝ (fun y => M_inv y b c * M y c k) x := fun c _ =>
        ((hMinv_smooth b c).differentiable (by exact_mod_cast le_top) x).mul
          ((hM_smooth c k).differentiable (by exact_mod_cast le_top) x)
      exact fderiv_sum hdiff
    rw [hd_sum, ContinuousLinearMap.sum_apply] at hfd0
    have hterm : ∀ c, fderiv ℝ (fun y => M_inv y b c * M y c k) x (planeDir dir) =
        dMinv x dir b c * M x c k + M_inv x b c * dM x dir c k := by
      intro c
      have h1d := (hMinv_smooth b c).differentiable (by exact_mod_cast le_top) x
      have h2d := (hM_smooth c k).differentiable (by exact_mod_cast le_top) x
      rw [fderiv_mul h1d h2d, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      dsimp only [dMinv, dM, Matrix.of_apply]
      ring
    simp_rw [hterm, Finset.sum_add_distrib] at hfd0
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply] using hfd0
  have hdM_commA : ∀ x dir, dM x dir * L.A 0 dir = L.A 0 dir * dM x dir := by
    intro x dir
    ext i k
    have heq : (fun y => ∑ j, M y i j * L.A 0 dir j k) = fun y => ∑ j, L.A 0 dir i j * M y j k := by
      funext y; rw [← Matrix.mul_apply, ← Matrix.mul_apply, hA_comm_M y dir]
    have hfd := congrArg (fun f => fderiv ℝ f x (planeDir dir)) heq
    have hdL : fderiv ℝ (fun y => ∑ j, M y i j * L.A 0 dir j k) x (planeDir dir) =
        ∑ j, dM x dir i j * L.A 0 dir j k := by
      rw [fderiv_sum fun j _ => ((hM_smooth i j).differentiable (by exact_mod_cast le_top) x).mul_const _,
        ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_mul_const ((hM_smooth i j).differentiable (by exact_mod_cast le_top) x),
        ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]
      rfl
    have hdR : fderiv ℝ (fun y => ∑ j, L.A 0 dir i j * M y j k) x (planeDir dir) =
        ∑ j, L.A 0 dir i j * dM x dir j k := by
      rw [fderiv_sum fun j _ => ((hM_smooth j k).differentiable (by exact_mod_cast le_top) x).const_mul _,
        ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_const_mul ((hM_smooth j k).differentiable (by exact_mod_cast le_top) x),
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      rfl
    dsimp only at hfd
    rw [hdL, hdR] at hfd
    simpa only [Matrix.mul_apply] using hfd
  have hZ_cont : ∀ i j, ContinuousOn (fun x => Z x i j) U := by
    intro i j
    have hcont : Continuous (fun x => Z x i j) := by
      simp only [Z, Matrix.sum_apply, Matrix.mul_apply]
      refine continuous_finset_sum _ fun dir _ => continuous_finset_sum _ fun p _ =>
        ((hMinv_smooth i p).continuous).mul (continuous_finset_sum _ fun q _ =>
          continuous_const.mul (((hM_smooth q j).continuous_fderiv (by exact_mod_cast le_top)).clm_apply continuous_const))
    exact hcont.continuousOn
  have hcomp : ∀ b : ι, ∀ᵐ x ∂(volume.restrict U),
      η_conj x b - η_B x b = (Z x *ᵥ u x) b := by
    intro b
    have hl1 : LocallyIntegrableOn (fun x => η_conj x b - η_B x b) U volume :=
      (locallyIntegrableOn_proj hη_conj_loc b).sub (locallyIntegrableOn_proj h2.2.1 b)
    have hl2 : LocallyIntegrableOn (fun x => (Z x *ᵥ u x) b) U volume := by
      have hsum : (fun x => (Z x *ᵥ u x) b) = fun x => ∑ k, Z x b k * u x k := by
        funext x; simp [Matrix.mulVec, dotProduct]
      rw [hsum]
      refine locallyIntegrableOn_finset_sum _ fun k _ => ?_
      exact (locallyIntegrableOn_proj h2.1 k).continuousOn_mul (hZ_cont b k) hU.isLocallyClosed
    refine ae_eq_of_integral_mul_eq hU hl1 hl2 fun φ hφ => ?_
    let ψ : ι → PlaneCoord → ℝ := fun c y => M_inv y b c * φ y
    have hψ : ∀ c, IsChartTestFunction U (ψ c) := fun c =>
      ⟨fun m => ((hMinv_smooth b c).of_le (by exact_mod_cast le_top)).mul (hφ.1 m),
        hφ.2.1.mul_left, (tsupport_mul_subset_right (f := fun y => M_inv y b c) (g := φ)).trans hφ.2.2⟩
    have hsum_eq : (∑ c, ∫ x in U, ∑ a, (M x *ᵥ u x) a * L.adjointTest c (ψ c) x a) =
        ∑ c, ∫ x in U, (M x *ᵥ η_conj x) c * ψ c x := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have ec := h1.2.2 c (ψ c) (hψ c)
      unfold ChartFirstOrder.defect nodeDefectPairing at ec
      linarith
    -- Simplify RHS of `hsum_eq` to `∫ x in U, η_conj x b * φ x`
    have hrhs_int : ∀ c, IntegrableOn (fun x => (M x *ᵥ η_conj x) c * ψ c x) U volume := fun c =>
      (hψ c).integrableOn_mul hU (locallyIntegrableOn_proj h1.2.1 c)
    have hrhs_eq : (∑ c, ∫ x in U, (M x *ᵥ η_conj x) c * ψ c x) = ∫ x in U, η_conj x b * φ x := by
      rw [← integral_finset_sum _ fun c _ => hrhs_int c]
      refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
      calc ∑ c, (M x *ᵥ η_conj x) c * (M_inv x b c * φ x)
          = (∑ c, M_inv x b c * (M x *ᵥ η_conj x) c) * φ x := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
        _ = ((M_inv x * M x) *ᵥ η_conj x) b * φ x := by
            rw [← Matrix.mulVec_mulVec]; rfl
        _ = η_conj x b * φ x := by rw [hMinv_mul x, Matrix.one_mulVec]
    -- Simplify LHS of `hsum_eq` to `(∫ u · L.adjointTest b φ) + (∫ (Z u)_b φ)`
    have hlhs_int : ∀ c, IntegrableOn (fun x => ∑ a, (M x *ᵥ u x) a * L.adjointTest c (ψ c) x a) U volume :=
      fun c => integrableOn_mul_adjointTest L hU hAconst hB h1.1 c (hψ c)
    have hlhs_pt : ∀ x, (∑ c, ∑ a, (M x *ᵥ u x) a * L.adjointTest c (ψ c) x a) =
        (∑ k, u x k * L.adjointTest b φ x k) + (Z x *ᵥ u x) b * φ x := by
      intro x
      have hadv : ∀ c a (g : PlaneCoord → ℝ), DifferentiableAt ℝ g x →
          L.adjointTest c g x a =
            L.B x c a * g x - ∑ dir : Fin 2, L.A 0 dir c a * fderiv ℝ g x (planeDir dir) := by
        intro c a g hg
        unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun dir _ => ?_
        have hfn : (fun y => L.A y dir c a * g y) = fun y => L.A 0 dir c a * g y :=
          funext fun y => by rw [hAconst y dir]
        rw [hfn, fderiv_const_mul hg, ContinuousLinearMap.smul_apply, smul_eq_mul]
      have hdφ : DifferentiableAt ℝ φ x := (hφ.1 1).differentiable le_rfl x
      have hdψ : ∀ c, DifferentiableAt ℝ (ψ c) x := fun c =>
        ((hMinv_smooth b c).differentiable (by exact_mod_cast le_top) x).mul hdφ
      have hdψ_val : ∀ c dir, fderiv ℝ (ψ c) x (planeDir dir) =
          dMinv x dir b c * φ x + M_inv x b c * fderiv ℝ φ x (planeDir dir) := by
        intro c dir
        rw [fderiv_mul ((hMinv_smooth b c).differentiable (by exact_mod_cast le_top) x) hdφ,
          ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        dsimp only [dMinv, Matrix.of_apply]; ring
      have hB_sum : ∑ c, ∑ a, (M x *ᵥ u x) a * (L.B x c a * (M_inv x b c * φ x)) =
          ∑ k, u x k * (L.B x b k * φ x) := by
        calc ∑ c, ∑ a, (∑ k, M x a k * u x k) * (L.B x c a * (M_inv x b c * φ x))
            = ∑ k, u x k * ((∑ c, ∑ a, M_inv x b c * L.B x c a * M x a k) * φ x) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ k, u x k * (((M_inv x * L.B x) * M x) b k * φ x) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 2; simp only [Matrix.mul_apply, Finset.sum_mul]
              rw [Finset.sum_comm]
          _ = ∑ k, u x k * (L.B x b k * φ x) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hM_commB x, Matrix.mul_assoc, hMinv_mul x, Matrix.mul_one]
      have hA_sum : ∀ dir : Fin 2,
          ∑ c, ∑ a, (M x *ᵥ u x) a * (L.A 0 dir c a * fderiv ℝ (ψ c) x (planeDir dir)) =
          (∑ k, u x k * (L.A 0 dir b k * fderiv ℝ φ x (planeDir dir))) -
            ∑ k, u x k * ((M_inv x * (L.A 0 dir * dM x dir)) b k * φ x) := by
        intro dir
        have h1 : ∑ c, ∑ a, (M x *ᵥ u x) a * (L.A 0 dir c a * (M_inv x b c * fderiv ℝ φ x (planeDir dir))) =
            ∑ k, u x k * (L.A 0 dir b k * fderiv ℝ φ x (planeDir dir)) := by
          calc ∑ c, ∑ a, (∑ k, M x a k * u x k) * (L.A 0 dir c a * (M_inv x b c * fderiv ℝ φ x (planeDir dir)))
              = ∑ k, u x k * ((∑ c, ∑ a, M_inv x b c * L.A 0 dir c a * M x a k) * fderiv ℝ φ x (planeDir dir)) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
            _ = ∑ k, u x k * (((M_inv x * L.A 0 dir) * M x) b k * fderiv ℝ φ x (planeDir dir)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                congr 2; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
            _ = ∑ k, u x k * (L.A 0 dir b k * fderiv ℝ φ x (planeDir dir)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [hM_commA x dir, Matrix.mul_assoc, hMinv_mul x, Matrix.mul_one]
        have h2 : ∑ c, ∑ a, (M x *ᵥ u x) a * (L.A 0 dir c a * (dMinv x dir b c * φ x)) =
            -(∑ k, u x k * ((M_inv x * (L.A 0 dir * dM x dir)) b k * φ x)) := by
          have hneg_mat : (dMinv x dir * L.A 0 dir) * M x = -(M_inv x * (L.A 0 dir * dM x dir)) := by
            have hd0 : dMinv x dir * M x = -(M_inv x * dM x dir) := eq_neg_of_add_eq_zero_left (hd_prod x dir)
            calc (dMinv x dir * L.A 0 dir) * M x = dMinv x dir * (L.A 0 dir * M x) := Matrix.mul_assoc _ _ _
              _ = dMinv x dir * (M x * L.A 0 dir) := by rw [hA_comm_M x dir]
              _ = (dMinv x dir * M x) * L.A 0 dir := (Matrix.mul_assoc _ _ _).symm
              _ = -(M_inv x * dM x dir) * L.A 0 dir := by rw [hd0]
              _ = -(M_inv x * (dM x dir * L.A 0 dir)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
              _ = -(M_inv x * (L.A 0 dir * dM x dir)) := by rw [hdM_commA x dir]
          calc ∑ c, ∑ a, (∑ k, M x a k * u x k) * (L.A 0 dir c a * (dMinv x dir b c * φ x))
              = ∑ k, u x k * ((∑ c, ∑ a, dMinv x dir b c * L.A 0 dir c a * M x a k) * φ x) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
            _ = ∑ k, u x k * (((dMinv x dir * L.A 0 dir) * M x) b k * φ x) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                congr 2; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
            _ = -(∑ k, u x k * ((M_inv x * (L.A 0 dir * dM x dir)) b k * φ x)) := by
                rw [hneg_mat, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun k _ => by simp [Matrix.neg_apply]
        simp_rw [hdψ_val, mul_add, Finset.sum_add_distrib]
        rw [h2, h1]; ring
      -- Assemble `hB_sum` and `hA_sum`!
      have hL : ∑ c, ∑ a, (M x *ᵥ u x) a * L.adjointTest c (ψ c) x a =
          (∑ c, ∑ a, (M x *ᵥ u x) a * (L.B x c a * (M_inv x b c * φ x))) -
            ∑ dir : Fin 2, ∑ c, ∑ a, (M x *ᵥ u x) a * (L.A 0 dir c a * fderiv ℝ (ψ c) x (planeDir dir)) := by
        simp_rw [fun c a => hadv c a (ψ c) (hdψ c), mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      have hR : (∑ k, u x k * L.adjointTest b φ x k) + (Z x *ᵥ u x) b * φ x =
          (∑ k, u x k * (L.B x b k * φ x)) -
            ∑ dir : Fin 2, ((∑ k, u x k * (L.A 0 dir b k * fderiv ℝ φ x (planeDir dir))) -
              ∑ k, u x k * ((M_inv x * (L.A 0 dir * dM x dir)) b k * φ x)) := by
        simp_rw [fun k => hadv b k φ hdφ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        have hZ : (Z x *ᵥ u x) b * φ x =
            ∑ dir : Fin 2, ∑ k, u x k * ((M_inv x * (L.A 0 dir * dM x dir)) b k * φ x) := by
          simp only [Z, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun dir _ => Finset.sum_congr rfl fun k _ => by ring
        rw [hZ, Finset.sum_comm]
        ring
      rw [hL, hB_sum, hR]
      congr 1
      exact Finset.sum_congr rfl fun dir _ => hA_sum dir
    have hlhs_eq : (∑ c, ∫ x in U, ∑ a, (M x *ᵥ u x) a * L.adjointTest c (ψ c) x a) =
        (∫ x in U, ∑ k, u x k * L.adjointTest b φ x k) + ∫ x in U, (Z x *ᵥ u x) b * φ x := by
      rw [← integral_finset_sum _ fun c _ => hlhs_int c]
      have hi_adv := integrableOn_mul_adjointTest L hU hAconst hB h2.1 b hφ
      have hi_Z := hφ.integrableOn_mul hU hl2
      rw [← integral_add hi_adv hi_Z]
      exact setIntegral_congr_fun hU.measurableSet fun x _ => hlhs_pt x
    rw [hlhs_eq, hrhs_eq] at hsum_eq
    have e2 := h2.2.2 b φ hφ
    unfold ChartFirstOrder.defect nodeDefectPairing at e2
    have hi_c := hφ.integrableOn_mul hU (locallyIntegrableOn_proj hη_conj_loc b)
    have hi_B := hφ.integrableOn_mul hU (locallyIntegrableOn_proj h2.2.1 b)
    have hsub_int : (∫ x in U, (η_conj x b - η_B x b) * φ x) =
        (∫ x in U, η_conj x b * φ x) - ∫ x in U, η_B x b * φ x := by
      simp_rw [sub_mul]; exact integral_sub hi_c hi_B
    rw [hsub_int]
    linarith
  filter_upwards [ae_all_iff.mpr hcomp] with x hx
  exact funext hx

end WeakIdentities

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
end
