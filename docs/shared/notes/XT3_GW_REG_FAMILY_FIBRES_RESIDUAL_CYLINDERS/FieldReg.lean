import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.BaseMap
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.JetBridge
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.SobolevC2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches.DiskReg
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.SmoothCoeff

/-!
# Source Field `C^{k-2}` Regularity and `partialWord`–`iteratedFDeriv` Bridge

Proves:
- `srcPatch_contDiffAt`: every source patch (`coreField` on `disk 1`, `neckField` on `r.strip`)
  is `ContDiffAt ℝ (g.D.k - 2)` on its `inner` domain.
- `abs_partialWord_le_iteratedFDeriv`: pointwise bound `|partialWord w (f · i) y| ≤ ‖iteratedFDeriv ℝ w.length f y‖`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2500000

/-- Field read in the chart `c : Patch g`. -/
def srcPatch {I : Context} (g : G I) (p : g.D.P) (w : g.Field p) :
    Patch g → PlaneCoord → I.R
  | .inl i => g.coreField p w i
  | .inr (j, b) => g.neckField p w j b

lemma hasPieceNormSq_contDiffAt_kSub2 {ι : Type} [Fintype ι] {k : ℕ} (hk : 6 ≤ k)
    {r : CylinderRegion} {δ : ℝ} (hδ : 0 < δ) {c : ι → ℝ} {f : PlaneCoord → ι → ℝ} {s : ℝ}
    (hcont : ContinuousOn f r.strip) (hper : IsPeriodicIn r f)
    (hP : HasPieceNormSq r 0 k δ c f s) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ r.strip) :
    ContDiffAt ℝ ((k - 2 : ℕ) : WithTop ℕ∞) f y₀ := by
  have hper_eq : ∀ y ∈ r.strip, f (y + planeDir 0) = f y := by
    have hcont_sh : ContinuousOn (fun y => f (y + planeDir 0)) r.strip :=
      hcont.comp (continuous_id.add continuous_const).continuousOn fun y hy => by
        cases r <;> simpa [CylinderRegion.strip, planeDir, EuclideanSpace.single_apply] using hy
    intro y hy; ext i
    exact eqOn_of_ae_eq_continuousOn r.isOpen_strip
      ((continuous_apply i).comp_continuousOn hcont_sh)
      ((continuous_apply i).comp_continuousOn hcont)
      (hper.mono fun _ hz => congrFun hz i) hy
  let m : ℤ := ⌊y₀ 0⌋
  let y' : PlaneCoord := y₀ + ((-m : ℤ) : ℝ) • planeDir 0
  have hy'_strip : y' ∈ r.strip := by
    cases r <;> simpa [y', CylinderRegion.strip, planeDir, EuclideanSpace.single_apply] using hy₀
  have hy'0_lo : 0 ≤ y' 0 := by
    have h : y' 0 = Int.fract (y₀ 0) := by
      rw [Int.fract]; change (y₀ + ((-m : ℤ) : ℝ) • planeDir 0) 0 = y₀ 0 - (⌊y₀ 0⌋ : ℝ)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
        EuclideanSpace.single_apply, ↓reduceIte, mul_one, Int.cast_neg, m]; ring
    rw [h]; exact Int.fract_nonneg _
  have hy'0_hi : y' 0 < 1 := by
    have h : y' 0 = Int.fract (y₀ 0) := by
      rw [Int.fract]; change (y₀ + ((-m : ℤ) : ℝ) • planeDir 0) 0 = y₀ 0 - (⌊y₀ 0⌋ : ℝ)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
        EuclideanSpace.single_apply, ↓reduceIte, mul_one, Int.cast_neg, m]; ring
    rw [h]; exact Int.fract_lt_one _
  rcases hP with ⟨J, hJ, hW⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp r.isOpen_strip y' hy'_strip
  let ρ' : ℝ := min ρ (min (1 / 4) ((1 - y' 0) / 2))
  have hρ'_pos : 0 < ρ' := lt_min hρ_pos (lt_min (by norm_num) (by linarith))
  have hB_sub : ball y' ρ' ⊆ r.strip := (ball_subset_ball (min_le_left _ _)).trans hρ_sub
  have hB_split : ball y' ρ' ⊆ r.period ∪ ((fun x => x + planeDir 0) ⁻¹' r.period) :=
    ball_subset_period_union r hB_sub hy'0_lo hy'0_hi
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
  let J' : List (Fin 2) → PlaneCoord → ι → ℝ := fun w x => if w = [] then f x - c else J w x
  have hJB : HasCovJet (ball y' ρ') 0 k (fun z => f z - c) J' :=
    hasCovJet_sub_const isOpen_ball (hasCovJet_mono hB_sub isOpen_ball.measurableSet hJ) c
  have hrel : IsChartRelCompact (ball y' (ρ' / 2)) (ball y' ρ') :=
    ⟨(isCompact_closedBall y' (ρ' / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hρ'_pos))⟩
  obtain ⟨_, _, hloc⟩ := local_sobolev_vec_bound (ι := ι)
    (ball y' ρ') (ball y' (ρ' / 2)) isOpen_ball isOpen_ball hrel k (by omega)
  have hint_B : IntegrableOn (fun x => ∑ j ∈ Finset.range (k + 1),
      (pieceJets 0 (fun z => f z - c) J' x j) ^ 2) (ball y' ρ') volume := by
    have hshift_mp : MeasurePreserving (fun x : PlaneCoord => x + planeDir 0)
        (volume.restrict ((fun x => x + planeDir 0) ⁻¹' r.period)) (volume.restrict r.period) :=
      (measurePreserving_add_right volume (planeDir 0)).restrict_preimage
        (measurableSet_period r)
    have hW_shift : Integrable (fun x => weightedIntegrand k δ r.distance (pieceJets c f J)
        (x + planeDir 0)) (volume.restrict ((fun x => x + planeDir 0) ⁻¹' r.period)) :=
      (hshift_mp.integrable_comp_emb (MeasurableEquiv.addRight (planeDir 0)).measurableEmbedding).mpr hW.1
    have hpj_eq : ∀ x, pieceJets 0 (fun z => f z - c) J' x = pieceJets c f J x := fun x => by
      ext j; cases j with
      | zero => simp [pieceJets]
      | succ l =>
        simp only [pieceJets, covTensorNormSq, J']
        congr 1; refine Finset.sum_congr rfl fun w _ => ?_
        have hne : List.ofFn w ≠ [] := by intro h; simpa using congrArg List.length h
        simp [hne]
    have hInt1 : IntegrableOn (fun x => ∑ j ∈ Finset.range (k + 1),
        (pieceJets 0 (fun z => f z - c) J' x j) ^ 2) (ball y' ρ' ∩ r.period) volume := by
      have hmeas1 : AEStronglyMeasurable (fun x => ∑ j ∈ Finset.range (k + 1),
          (pieceJets 0 (fun z => f z - c) J' x j) ^ 2) (volume.restrict (ball y' ρ' ∩ r.period)) := by
        have heq : (fun x => ∑ j ∈ Finset.range (k + 1), (pieceJets 0 (fun z => f z - c) J' x j) ^ 2) =
            fun x => weightedIntegrand k δ r.distance (pieceJets c f J) x *
              Real.exp (-(2 * δ * r.distance x)) := by
          funext x; simp only [hpj_eq, weightedIntegrand, mul_assoc, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
        rw [heq]
        exact (hW.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul r.continuous_distance).neg)).aestronglyMeasurable
      refine (hW.1.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).mono' hmeas1 ?_
      filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.inter (measurableSet_period r))] with x hx
      simp only [hpj_eq]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hge1 : 1 ≤ Real.exp (2 * δ * r.distance x) :=
        Real.one_le_exp (mul_nonneg (by positivity) (cylinderRegion_distance_nonneg r hx.2))
      have hsnn : 0 ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets c f J x j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hInt2 : IntegrableOn (fun x => ∑ j ∈ Finset.range (k + 1),
        (pieceJets 0 (fun z => f z - c) J' x j) ^ 2)
        (ball y' ρ' ∩ (fun x => x + planeDir 0) ⁻¹' r.period) volume := by
      have hae_J : ∀ᵐ x ∂(volume.restrict (ball y' ρ')),
          (∑ j ∈ Finset.range (k + 1), (pieceJets c f J (x + planeDir 0) j) ^ 2) =
            ∑ j ∈ Finset.range (k + 1), (pieceJets c f J x j) ^ 2 := by
        have hall : ∀ᵐ x ∂(volume.restrict r.strip),
            ∀ (l : Fin k) (w : Fin (l.1 + 1) → Fin 2),
              J (List.ofFn w) (x + planeDir 0) = J (List.ofFn w) x := by
          rw [ae_all_iff]; intro l
          rw [ae_all_iff]; intro w
          exact hasCovJet_region_periodic_ae hper hJ (List.ofFn w) (by simp; omega)
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hB_sub hall,
          ae_restrict_mem isOpen_ball.measurableSet] with x hx hxb
        refine Finset.sum_congr rfl fun j hj => ?_
        cases j with
        | zero => simp [pieceJets, hper_eq x (hB_sub hxb)]
        | succ l =>
          have hl : l < k := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hj)
          simp only [pieceJets, covTensorNormSq]
          congr 2; refine Finset.sum_congr rfl fun w _ => ?_
          rw [hx ⟨l, hl⟩ w]
      have hmeas2 : AEStronglyMeasurable (fun x => ∑ j ∈ Finset.range (k + 1),
          (pieceJets 0 (fun z => f z - c) J' x j) ^ 2)
          (volume.restrict (ball y' ρ' ∩ (fun x => x + planeDir 0) ⁻¹' r.period)) := by
        have hm_sh : AEStronglyMeasurable (fun x => ∑ j ∈ Finset.range (k + 1),
            (pieceJets c f J (x + planeDir 0) j) ^ 2)
            (volume.restrict (ball y' ρ' ∩ (fun x => x + planeDir 0) ⁻¹' r.period)) := by
          have heq : (fun x => ∑ j ∈ Finset.range (k + 1), (pieceJets c f J (x + planeDir 0) j) ^ 2) =
              fun x => weightedIntegrand k δ r.distance (pieceJets c f J) (x + planeDir 0) *
                Real.exp (-(2 * δ * r.distance (x + planeDir 0))) := by
            funext x; simp only [weightedIntegrand, mul_assoc, ← Real.exp_add, add_neg_cancel,
              Real.exp_zero, mul_one]
          rw [heq]
          exact (hW_shift.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono inter_subset_right le_rfl)).mul
            (Real.continuous_exp.comp ((continuous_const.mul
              (r.continuous_distance.comp (continuous_id.add continuous_const))).neg)).aestronglyMeasurable
        exact hm_sh.congr ((ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_J).mono
          fun x hx => by simp only [hpj_eq, hx])
      refine (hW_shift.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).mono' hmeas2 ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_J,
        ae_restrict_mem (isOpen_ball.measurableSet.inter
          ((measurableSet_period r).preimage (measurable_add_const (planeDir 0))))] with x hxj hx
      simp only [hpj_eq]
      rw [← hxj, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hge1 : 1 ≤ Real.exp (2 * δ * r.distance (x + planeDir 0)) :=
        Real.one_le_exp (mul_nonneg (by positivity) (cylinderRegion_distance_nonneg r hx.2))
      have hsnn : 0 ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets c f J (x + planeDir 0) j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      unfold weightedIntegrand
      nlinarith
    have hcov : ball y' ρ' = (ball y' ρ' ∩ r.period) ∪
        (ball y' ρ' ∩ (fun x => x + planeDir 0) ⁻¹' r.period) := by
      ext x; constructor
      · intro hx; rcases hB_split hx with h | h <;> [left; right] <;> exact ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    rw [hcov]
    exact hInt1.union hInt2
  have hcd_sub := (hloc (fun z => f z - c) J' ((hcont.mono hB_sub).sub continuousOn_const) hJB hint_B).1
  have hcd_y' : ContDiffAt ℝ ((k - 2 : ℕ) : WithTop ℕ∞) f y' := by
    have h1 := (hcd_sub.add (contDiffOn_const (c := c))).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hρ'_pos))
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp)
  have hper_all : ∀ z ∈ r.strip, f (z + ((-m : ℤ) : ℝ) • planeDir 0) = f z :=
    fun z hz => periodic_int_shift (fun l x hx => by
      cases r <;> simpa [CylinderRegion.strip, planeDir, EuclideanSpace.single_apply] using hx)
      hper_eq (-m) z hz
  have hshift_cd : ContDiffAt ℝ ((k - 2 : ℕ) : WithTop ℕ∞)
      (fun z => f (z + ((-m : ℤ) : ℝ) • planeDir 0)) y₀ :=
    hcd_y'.comp y₀ (contDiffAt_id.add contDiffAt_const)
  exact hshift_cd.congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨r.strip, r.isOpen_strip.mem_nhds hy₀,
      fun z hz => (hper_all z hz).symm⟩)

lemma srcPatch_contDiffAt {I : Context} {g : G I} {S : FiberSpaces g}
    (hg : g.Good) {p : g.D.P} (hSp : S.SpacesAt p) (x : S.X p)
    (c : Patch g) {z₀ : PlaneCoord} (hz₀ : z₀ ∈ AtlasFamilyFibresPieces.inner g p c) :
    ContDiffAt ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (srcPatch g p (S.fld p x) c) z₀ := by
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, a, b, hcore, hneck, _⟩ := hSp.2.2.1 x
  cases c with
  | inl i =>
    have hsq := restrictDisk (hcore i)
    obtain ⟨_, hcont, J, hJ, hW⟩ := hsq
    have hrel : IsChartRelCompact (ball (0 : PlaneCoord) (1 / 2)) (disk 1) :=
      ⟨(isCompact_closedBall 0 (1 / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
        closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))⟩
    obtain ⟨_, _, hloc⟩ := local_sobolev_vec_bound (ι := Component I)
      (disk 1) (ball 0 (1 / 2)) isOpen_ball isOpen_ball hrel g.D.k (by omega)
    have hint : IntegrableOn (fun y => ∑ j ∈ Finset.range (g.D.k + 1),
        (pieceJets 0 (g.coreField p (S.fld p x) i) J y j) ^ 2) (disk 1) volume := by
      have heq : (fun y => ∑ j ∈ Finset.range (g.D.k + 1),
          (pieceJets 0 (g.coreField p (S.fld p x) i) J y j) ^ 2) =
          weightedIntegrand g.D.k 0 (fun _ => 0) (pieceJets 0 (g.coreField p (S.fld p x) i) J) := by
        funext y; simp [weightedIntegrand]
      rw [heq]; exact hW.1
    exact (hloc _ J hcont hJ hint).1.contDiffAt (isOpen_ball.mem_nhds hz₀)
  | inr lb =>
    rcases lb with ⟨l, d⟩
    have hn := hneck l
    by_cases ha : p.1 l = 0
    · simp only [CylSq, if_pos ha] at hn
      obtain ⟨s1, s2, h1, h2, _⟩ := hn
      have hst : z₀ ∈ PieceKind.bubbleEnd.region.strip := hz₀.2.1
      cases d with
      | true =>
        have hcont : ContinuousOn (g.neckField p (S.fld p x) l true) PieceKind.bubbleEnd.region.strip :=
          h1.1.mono fun y hy => ⟨le_of_lt hy, Or.inl ha⟩
        exact hasPieceNormSq_contDiffAt_kSub2 hk hδ hcont h1.2.1 h1.2.2.2 hst
      | false =>
        have hcont : ContinuousOn (g.neckField p (S.fld p x) l false) PieceKind.bubbleEnd.region.strip :=
          h2.1.mono fun y hy => ⟨le_of_lt hy, Or.inl ha⟩
        exact hasPieceNormSq_contDiffAt_kSub2 hk hδ hcont h2.2.1 h2.2.2.2 hst
    · have hd : d = true := hz₀.1.resolve_left ha
      subst hd
      simp only [CylSq, if_neg ha] at hn
      obtain ⟨c_m, hcont_cl, hper, _, hP⟩ := hn
      have hst : z₀ ∈ (PieceKind.bubbleNeck (length (p.1 l))).region.strip :=
        ⟨hz₀.2.1, hz₀.2.2.resolve_left ha⟩
      have hcont : ContinuousOn (g.neckField p (S.fld p x) l true)
          (PieceKind.bubbleNeck (length (p.1 l))).region.strip :=
        hcont_cl.mono fun y hy => ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩
      exact hasPieceNormSq_contDiffAt_kSub2 hk hδ hcont hper hP hst

def wordVec (w : List (Fin 2)) : Fin w.length → PlaneCoord :=
  fun l => planeDir (w[l.1]'l.2)

lemma partialWord_eq_iteratedFDeriv {ι : Type} [Fintype ι] {U : Set PlaneCoord}
    (hU : IsOpen U) {m : ℕ} {f : PlaneCoord → ι → ℝ}
    (hf : ContDiffOn ℝ (m : WithTop ℕ∞) f U) :
    ∀ (w : List (Fin 2)), w.length ≤ m → ∀ y ∈ U, ∀ i : ι,
      partialWord w (fun z => f z i) y = iteratedFDeriv ℝ w.length f y (wordVec w) i
  | [], _, y, _, i => by simp [partialWord, iteratedFDeriv_zero_apply]
  | d :: w, hw, y, hy, i => by
    have ih := partialWord_eq_iteratedFDeriv hU hf w (Nat.le_of_succ_le hw)
    have hev : partialWord w (fun z => f z i) =ᶠ[𝓝 y]
        fun z => iteratedFDeriv ℝ w.length f z (wordVec w) i :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hy, fun z hz => ih z hz i⟩
    have hd_it : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) y :=
      ((hf.contDiffAt (hU.mem_nhds hy)).iteratedFDeriv_right (m := 1)
        (by norm_cast; simp only [List.length_cons] at hw; omega)).differentiableAt le_rfl
    let evL : ContinuousMultilinearMap ℝ (fun _ : Fin w.length => PlaneCoord) (ι → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => PlaneCoord) (ι → ℝ) (wordVec w))
    have hcomp := (evL.hasFDerivAt.comp y hd_it.hasFDerivAt).fderiv
    have hstep : partialWord (d :: w) (fun z => f z i) y =
        (fderiv ℝ (iteratedFDeriv ℝ w.length f) y (planeDir d) (wordVec w)) i := by
      change fderiv ℝ (partialWord w (fun z => f z i)) y (planeDir d) = _
      rw [hev.fderiv_eq]
      exact congrArg (fun L : PlaneCoord →L[ℝ] ℝ => L (planeDir d)) hcomp
    rw [hstep]
    have hcons : wordVec (d :: w) = Fin.cons (planeDir d) (wordVec w) := by
      ext ⟨l, hl⟩; cases l with
      | zero => rfl
      | succ l => rfl
    change ((fderiv ℝ (iteratedFDeriv ℝ w.length f) y) (planeDir d)) (wordVec w) i =
      (iteratedFDeriv ℝ (w.length + 1) f y) (wordVec (d :: w)) i
    rw [hcons, iteratedFDeriv_succ_apply_left]
    simp [Fin.cons_zero, Fin.tail_cons]

lemma abs_partialWord_le_iteratedFDeriv {ι : Type} [Fintype ι] {U : Set PlaneCoord}
    (hU : IsOpen U) {m : ℕ} {f : PlaneCoord → ι → ℝ}
    (hf : ContDiffOn ℝ (m : WithTop ℕ∞) f U) {w : List (Fin 2)} (hw : w.length ≤ m)
    {y : PlaneCoord} (hy : y ∈ U) (i : ι) :
    |partialWord w (fun z => f z i) y| ≤ ‖iteratedFDeriv ℝ w.length f y‖ := by
  rw [partialWord_eq_iteratedFDeriv hU hf w hw y hy i, ← Real.norm_eq_abs]
  have h1 : ‖iteratedFDeriv ℝ w.length f y (wordVec w) i‖ ≤
      ‖iteratedFDeriv ℝ w.length f y (wordVec w)‖ := norm_le_pi_norm _ i
  have h2 : ‖iteratedFDeriv ℝ w.length f y (wordVec w)‖ ≤
      ‖iteratedFDeriv ℝ w.length f y‖ * ∏ l : Fin w.length, ‖wordVec w l‖ :=
    ContinuousMultilinearMap.le_opNorm _ _
  have hprod : ∏ l : Fin w.length, ‖wordVec w l‖ = 1 := by
    refine Finset.prod_eq_one fun l _ => ?_
    simp [wordVec, planeDir, EuclideanSpace.norm_single]
  rw [hprod, mul_one] at h2
  exact h1.trans h2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
