import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.WeightedL2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.PointwiseFormula

/-!
# Piece-Level Sobolev Jet & `L²_δ` Combinators (`PieceExist`)

Provides reusable building blocks for assembling `HasPieceNormSq` of `dnform2` on a neck/end:
1. `ae_mem_strip_of_period`: a.e. `y ∈ r.strip` on `r.period` for `neckKind g p j`.
2. `hasCovJet_shift`: shifting an order-(m+2) covariant weak jet by one partial derivative `a'`.
3. `inWeightedL2_of_hasPieceNormSq`: extracting `InWeightedL2` of all non-empty jet derivatives.
4. `hasCovJet_pi_of_coord`: combining coordinatewise `Fin 1 → ℝ` jets into an `ι → ℝ` jet.
5. `inWeightedL2_flatPlane_deriv`: `InWeightedL2` for all order `1..k` derivatives of `flatPlane`.
6. `inWeightedL2_comp_mul_term`: `HasCovJet` + `InWeightedL2` for `F (z y) * g y`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {I : Context}

private lemma t2Space_of_metric_pe {α : Type*} [MetricSpace α] : T2Space α :=
  ⟨fun x y hxy => by
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    rw [Metric.mem_ball] at hzx hzy
    linarith [dist_triangle x z y, dist_comm z x]⟩

/-! ### 1. A.e. strip membership and `exp(-2δ dist)` integrability on `neckKind` -/

private lemma volume_coord1_eq_zero (c : ℝ) :
    volume {y : PlaneCoord | y 1 = c} = 0 := by
  let S : Submodule ℝ PlaneCoord := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : planeDir 1 ∈ S := htop ▸ Submodule.mem_top
    have h1 : (planeDir 1) 1 = 0 := hmem
    simp [planeDir, EuclideanSpace.single_apply] at h1
  have hS0 : volume (S : Set PlaneCoord) = 0 := Measure.addHaar_submodule volume S hS_ne
  have heq : {y : PlaneCoord | y 1 = c} = (fun y => y + -(c • planeDir 1)) ⁻¹' (S : Set PlaneCoord) := by
    ext y
    change y 1 = c ↔ (y + -(c • planeDir 1)) 1 = 0
    simp [planeDir, EuclideanSpace.single_apply, add_neg_eq_zero]
  rw [heq, measure_preimage_add_right, hS0]

lemma ae_mem_strip_neckKind {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) :
    ∀ᵐ y ∂(volume.restrict (neckKind g p j).region.period), y ∈ (neckKind g p j).region.strip := by
  by_cases ha : p.1 j = 0
  · simp only [neckKind, ha, ↓reduceIte, PieceKind.region]
    have hnull : volume {y : PlaneCoord | y 1 = 0} = 0 := volume_coord1_eq_zero 0
    have hae : ∀ᵐ (y : PlaneCoord) ∂volume, y 1 ≠ 0 := by
      rw [ae_iff]; simpa using hnull
    have hres := ae_restrict_of_ae (s := (CylinderRegion.positive 0).period) hae
    have hmem : ∀ᵐ y ∂(volume.restrict (CylinderRegion.positive 0).period),
        y ∈ (CylinderRegion.positive 0).period :=
      ae_restrict_mem (measurableSet_period_pos 0)
    filter_upwards [hmem, hres] with y hy hne
    exact lt_of_le_of_ne hy.2.2 hne.symm
  · simp only [neckKind, ha, ↓reduceIte, PieceKind.region]
    have hnull0 : volume {y : PlaneCoord | y 1 = 0} = 0 := volume_coord1_eq_zero 0
    have hnull1 : volume {y : PlaneCoord | y 1 = 6 * length (p.1 j)} = 0 :=
      volume_coord1_eq_zero (6 * length (p.1 j))
    have hae0 : ∀ᵐ (y : PlaneCoord) ∂volume, y 1 ≠ 0 := by rw [ae_iff]; simpa using hnull0
    have hae1 : ∀ᵐ (y : PlaneCoord) ∂volume, y 1 ≠ 6 * length (p.1 j) := by rw [ae_iff]; simpa using hnull1
    have hper_meas : MeasurableSet (CylinderRegion.finite 0 (6 * length (p.1 j))).period := by
      have h1 : MeasurableSet {y : PlaneCoord | 0 ≤ y 0} :=
        isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous |>.measurableSet
      have h2 : MeasurableSet {y : PlaneCoord | y 0 < 1} :=
        isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const |>.measurableSet
      have h3 : MeasurableSet {y : PlaneCoord | 0 ≤ y 1} :=
        isClosed_le continuous_const coord1_cont |>.measurableSet
      have h4 : MeasurableSet {y : PlaneCoord | y 1 ≤ 6 * length (p.1 j)} :=
        isClosed_le coord1_cont continuous_const |>.measurableSet
      have heq : (CylinderRegion.finite 0 (6 * length (p.1 j))).period =
          {y | 0 ≤ y 0} ∩ ({y | y 0 < 1} ∩ ({y | 0 ≤ y 1} ∩ {y | y 1 ≤ 6 * length (p.1 j)})) := by
        ext y; simp [CylinderRegion.period, and_assoc]
      rw [heq]; exact h1.inter (h2.inter (h3.inter h4))
    have hmem : ∀ᵐ y ∂(volume.restrict (CylinderRegion.finite 0 (6 * length (p.1 j))).period),
        y ∈ (CylinderRegion.finite 0 (6 * length (p.1 j))).period :=
      ae_restrict_mem hper_meas
    filter_upwards [hmem, ae_restrict_of_ae hae0, ae_restrict_of_ae hae1] with y hy hne0 hne1
    exact ⟨lt_of_le_of_ne hy.2.2.1 hne0.symm, lt_of_le_of_ne hy.2.2.2 hne1⟩

lemma integrableOn_exp_neg_two_delta_neckKind {g : G I} (hg : g.Good) (p : g.D.P) (j : Fin g.D.N) :
    IntegrableOn (fun y => Real.exp (-2 * g.D.δ * (neckKind g p j).region.distance y))
      (neckKind g p j).region.period volume := by
  by_cases ha : p.1 j = 0
  · simp only [neckKind, ha, ↓reduceIte, PieceKind.region]
    exact integrableOn_exp_neg_two_delta_distance_pos hg.1.2.2.2.2.2.2.2.2.2.1
  · simp only [neckKind, ha, ↓reduceIte, PieceKind.region]
    exact integrableOn_exp_neg_two_delta_distance_finite (length (p.1 j)) g.D.δ

/-! ### 2. Shifting a weak jet, extracting `InWeightedL2`, and combining coordinates -/

def shiftedJet {ι : Type} (f : PlaneCoord → ι → ℝ) (J : List (Fin 2) → PlaneCoord → ι → ℝ)
    (a' : Fin 2) (β : ι) : List (Fin 2) → PlaneCoord → Fin 1 → ℝ
  | [], y, _ => fderiv ℝ f y (planeDir a') β
  | d :: v, y, _ => J ((d :: v) ++ [a']) y β

lemma shiftedJet_nil_ae_eq {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (hJ : HasCovJet U 0 (m + 2) f J)
    (a' : Fin 2) (β : ι) :
    (fun y => shiftedJet f J a' β [] y 0) =ᵐ[volume.restrict U] (fun y => J [a'] y β) := by
  have hf1 : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) f U := by simpa using hf
  have hcoord : ∀ i : ι, ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (fun y => f y i) U := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.comp_contDiffOn hf1
  have hae := partialWord_ae_eq_of_hasCovJet hU (show 1 ≤ m + 2 by omega) hcoord hJ
    (w := [a']) (by simp)
  have hmem : ∀ᵐ y ∂(volume.restrict U), y ∈ U := ae_restrict_mem hU.measurableSet
  filter_upwards [hae, hmem] with y hy hyU
  have hpi := partialWord_pi_apply hU hf1 [a'] (by simp) y hyU β
  have h1 : partialWord [a'] f y β = fderiv ℝ f y (planeDir a') β := rfl
  change fderiv ℝ f y (planeDir a') β = J [a'] y β
  rw [← h1, hpi]
  exact congrFun hy β

lemma hasCovJet_shift {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (hJ : HasCovJet U 0 (m + 2) f J)
    (a' : Fin 2) (β : ι) :
    HasCovJet U 0 (m + 1)
      (fun y (_ : Fin 1) => fderiv ℝ f y (planeDir a') β)
      (shiftedJet f J a' β) := by
  have h0_ae := shiftedJet_nil_ae_eq hU hf hJ a' β
  intro v
  induction v with
  | nil =>
    intro _
    exact EventuallyEq.rfl
  | cons d v ih =>
    intro hlen
    have hlen' : v.length ≤ m + 1 := Nat.le_of_succ_le hlen
    refine ⟨shiftedJet f J a' β v, ih hlen', shiftedJet f J a' β (d :: v),
      fun _ => ?_, Eventually.of_forall fun _ => by simp⟩
    have hstep : (d :: (v ++ [a'])).length ≤ m + 2 := by
      simp at hlen ⊢; omega
    have hwd := hasCovJet_step_weakDeriv hU hJ hstep β
    cases v with
    | nil =>
      exact chartWeakDeriv_congr_left h0_ae.symm hwd
    | cons d' v' =>
      exact hwd

lemma inWeightedL2_of_hasPieceNormSq {ι : Type} [Fintype ι] {r : CylinderRegion} {k : ℕ} {δ : ℝ}
    {c : ι → ℝ} {f : PlaneCoord → ι → ℝ} {s : ℝ}
    (hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
    (hnorm : HasPieceNormSq r 0 k δ c f s) :
    ∃ J : List (Fin 2) → PlaneCoord → ι → ℝ,
      HasCovJet r.strip 0 k f J ∧
      ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ k → ∀ β : ι,
        InWeightedL2 r δ (fun y => J w y β) := by
  rcases hnorm with ⟨J, hJ, hfin, _⟩
  refine ⟨J, hJ, fun w hw1 hwk β => ?_⟩
  cases w with
  | nil => simp at hw1
  | cons d w' =>
    have hwd := hasCovJet_step_weakDeriv r.isOpen_strip hJ hwk β
    have hmeas : AEStronglyMeasurable (fun y => J (d :: w') y β) (volume.restrict r.period) :=
      aestronglyMeasurable_on_period_of_locallyIntegrableOn_strip hae hwd.2.1
    refine ⟨hmeas, hfin.mono' ((hmeas.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)⟩
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    let l : ℕ := (d :: w').length
    have hl_mem : l ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hwk)
    have hle_sum : (pieceJets c f J y l) ^ 2 ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets c f J y j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (pieceJets c f J y j) ^ 2) (fun _ _ => sq_nonneg _) hl_mem
    refine le_trans ?_ hle_sum
    have hl_eq : l = w'.length + 1 := rfl
    rw [hl_eq]
    simp only [pieceJets, covTensorNormSq, frameNormSq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    let wf : Fin (w'.length + 1) → Fin 2 := fun i => (d :: w').get i
    have hwf : List.ofFn wf = d :: w' := List.ofFn_get (d :: w')
    have h1 : (J (d :: w') y β) ^ 2 ≤ ∑ i : ι, (J (List.ofFn wf) y i) ^ 2 := by
      rw [hwf]; exact Finset.single_le_sum (f := fun i => (J (d :: w') y i) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ β)
    exact h1.trans (Finset.single_le_sum (f := fun u : Fin (w'.length + 1) → Fin 2 =>
      ∑ i : ι, (J (List.ofFn u) y i) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ wf))

lemma hasCovJet_pi_of_coord {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ι → ℝ}
    (J : ι → List (Fin 2) → PlaneCoord → Fin 1 → ℝ)
    (hJ : ∀ i : ι, HasCovJet U 0 k (fun y _ => f y i) (J i)) :
    HasCovJet U 0 k f (fun w y i => J i w y 0) := by
  intro w
  induction w with
  | nil =>
    intro _
    have h0 : ∀ i : ι, (fun y => f y i) =ᵐ[volume.restrict U] (fun y => J i [] y 0) := fun i => by
      filter_upwards [hJ i [] (Nat.zero_le k)] with y hy using congrFun hy 0
    have hall : ∀ᵐ y ∂(volume.restrict U), ∀ i : ι, f y i = J i [] y 0 :=
      ae_all_iff.mpr h0
    filter_upwards [hall] with y hy
    funext i; exact hy i
  | cons d w ih =>
    intro hlen
    have hlen' : w.length ≤ k := Nat.le_of_succ_le hlen
    refine ⟨fun y i => J i w y 0, ih hlen', fun y i => J i (d :: w) y 0, fun i => ?_,
      Eventually.of_forall fun _ => by simp⟩
    obtain ⟨hprev, hcov_prev, hd_vec, hwd_vec, hgd_eq⟩ := hJ i (d :: w) hlen
    have hprev_eq : (fun y => hprev y 0) =ᵐ[volume.restrict U] (fun y => J i w y 0) := by
      have h1 := chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl hcov_prev (hJ i w hlen')
      filter_upwards [h1] with y hy using congrFun hy 0
    exact chartWeakDeriv_congr_right
      (hgd_eq.symm.mono fun x hx => by simpa using congrFun hx 0)
      (chartWeakDeriv_congr_left hprev_eq (hwd_vec 0))

/-! ### 3. `InWeightedL2` for `flatPlane` derivatives and `F (z y) * g y` terms -/

lemma inWeightedL2_flatPlane_deriv {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    (α : G.UnitFrame (I := I)) {w : List (Fin 2)} (hw1 : 1 ≤ w.length) (hwk : w.length ≤ g.D.k) :
    InWeightedL2 (neckKind g p j).region g.D.δ
      (partialWord w (fun y => g.nodeFrame j (flatPlane g p j b y) α)) := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : T2Space I.V := t2Space_of_metric_pe
  haveI : T2Space I.R := t2Space_of_metric_pe
  have hae := ae_mem_strip_neckKind hg hp j
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨ε, hε0, _, hsm_f, C_dec, hC_dec0, hdec_f⟩ := flatPlane_smooth_and_decay hg hp j b hb
  let L : I.V →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).comp
      (g.nodeFrame j).toLinearMap.toContinuousLinearMap
  have hU_sub : (neckKind g p j).region.strip ⊆
      {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} := by
    intro y hy
    by_cases ha : p.1 j = 0
    · have hy1 : 0 < y 1 := by simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
      exact ⟨by linarith, Or.inl ha⟩
    · have hy1 : 0 < y 1 ∧ y 1 < 6 * length (p.1 j) := by
        simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
      exact ⟨by linarith [hy1.1], Or.inr (by linarith [hy1.2])⟩
  have hsm_strip : ContDiffOn ℝ ∞ (flatPlane g p j b) (neckKind g p j).region.strip :=
    hsm_f.mono hU_sub
  have hpw_cont : ContinuousOn (partialWord w (fun y => L (flatPlane g p j b y)))
      (neckKind g p j).region.strip :=
    (partialWord_contDiffOn_nat (neckKind g p j).region.isOpen_strip
      ((L.contDiff.comp_contDiffOn hsm_strip).of_le (WithTop.coe_le_coe.mpr le_top))
      w hwk).continuousOn
  have hmeas : AEStronglyMeasurable (partialWord w (fun y => L (flatPlane g p j b y)))
      (volume.restrict (neckKind g p j).region.period) :=
    aestronglyMeasurable_on_period_of_continuousOn_strip hae hpw_cont
  have hpw_L : ∀ y ∈ (neckKind g p j).region.strip,
      partialWord w (fun y' => L (flatPlane g p j b y')) y = L (partialWord w (flatPlane g p j b) y) := by
    intro y hy
    have haux : ∀ (u : List (Fin 2)) (z : PlaneCoord), z ∈ (neckKind g p j).region.strip →
        partialWord u (fun y' => L (flatPlane g p j b y')) z = L (partialWord u (flatPlane g p j b) z) := by
      intro u; induction u with
      | nil => intro z _; rfl
      | cons d u ih =>
        intro z hz
        have hcd : ContDiffOn ℝ ∞ (partialWord u (flatPlane g p j b)) (neckKind g p j).region.strip := by
          clear ih; induction u with
          | nil => exact hsm_strip
          | cons d' u' ih' => exact (ih'.fderiv_of_isOpen (neckKind g p j).region.isOpen_strip (by simp)).clm_apply contDiffOn_const
        have hdiff : DifferentiableAt ℝ (partialWord u (flatPlane g p j b)) z :=
          (hcd.contDiffAt ((neckKind g p j).region.isOpen_strip.mem_nhds hz)).differentiableAt (by simp)
        have hev : partialWord u (fun y' => L (flatPlane g p j b y')) =ᶠ[𝓝 z]
            fun y' => L (partialWord u (flatPlane g p j b) y') := by
          filter_upwards [(neckKind g p j).region.isOpen_strip.mem_nhds hz] with y' hy'
          exact ih y' hy'
        change fderiv ℝ (partialWord u (fun y' => L (flatPlane g p j b y'))) z (planeDir d) = _
        rw [hev.fderiv_eq]
        change fderiv ℝ (L ∘ partialWord u (flatPlane g p j b)) z (planeDir d) = _
        rw [(L.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv]; rfl
    exact haux w y hy
  by_cases ha : p.1 j = 0
  · obtain ⟨_, _, _, _, _, C₁, hC₁0, hdec₁⟩ := oldPlane_smooth_and_decay g hg j b
    have heq_old : flatPlane g p j b = oldPlane g j b := by
      funext y; simp [flatPlane, G.flat, ha, oldPlane]
    have hint_exp : IntegrableOn (fun y : PlaneCoord =>
        Real.exp (-2 * (1 - g.D.δ) * (neckKind g p j).region.distance y))
        (neckKind g p j).region.period volume := by
      simp only [neckKind, ha, ↓reduceIte, PieceKind.region]
      have h := integrableOn_exp_period (δ := g.D.δ) hδ1
      refine h.congr_fun (fun y _ => ?_) (measurableSet_period_pos 0)
      simp [CylinderRegion.distance]
    refine ⟨hmeas, (hint_exp.const_mul ((‖L‖ * C₁) ^ 2)).mono' ((hmeas.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (neckKind g p j).region.continuous_distance)).aestronglyMeasurable) ?_⟩
    filter_upwards [hae] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hy1 : 0 < y 1 := by simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
    have hd : (neckKind g p j).region.distance y = y 1 := by
      simp [neckKind, ha, PieceKind.region, CylinderRegion.distance]
    have hbd : ‖partialWord w (fun y' => L (flatPlane g p j b y')) y‖ ≤ ‖L‖ * C₁ * Real.exp (-y 1) := by
      rw [hpw_L y hy, heq_old]
      calc ‖L (partialWord w (oldPlane g j b) y)‖
          ≤ ‖L‖ * ‖partialWord w (oldPlane g j b) y‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (C₁ * Real.exp (-y 1)) :=
            mul_le_mul_of_nonneg_left ((hdec₁ y hy1.le).2 w hw1 hwk) (norm_nonneg L)
        _ = ‖L‖ * C₁ * Real.exp (-y 1) := by ring
    have hsq : (partialWord w (fun y' => L (flatPlane g p j b y')) y) ^ 2 ≤
        (‖L‖ * C₁ * Real.exp (-y 1)) ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [norm_nonneg (partialWord w (fun y' => L (flatPlane g p j b y')) y)]) hbd
    calc (partialWord w (fun y' => L (flatPlane g p j b y')) y) ^ 2 *
          Real.exp (2 * g.D.δ * (neckKind g p j).region.distance y)
        ≤ (‖L‖ * C₁ * Real.exp (-y 1)) ^ 2 * Real.exp (2 * g.D.δ * y 1) := by
          rw [hd]; exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = (‖L‖ * C₁) ^ 2 * Real.exp (-2 * (1 - g.D.δ) * (neckKind g p j).region.distance y) := by
          rw [hd, mul_pow, mul_assoc, sq (Real.exp (-y 1)), ← Real.exp_add, ← Real.exp_add]
          congr 1; congr 1; ring
  · have hint_one : IntegrableOn (fun _ : PlaneCoord => (1 : ℝ))
        (neckKind g p j).region.period volume := by
      have h := integrableOn_exp_neg_two_delta_distance_finite (length (p.1 j)) 0
      simp only [neckKind, ha, ↓reduceIte, PieceKind.region]
      convert h using 1; ext y; simp
    refine ⟨hmeas, (hint_one.const_mul ((‖L‖ * C_dec) ^ 2)).mono' ((hmeas.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (neckKind g p j).region.continuous_distance)).aestronglyMeasurable) ?_⟩
    filter_upwards [hae] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hbd : ‖partialWord w (fun y' => L (flatPlane g p j b y')) y‖ ≤
        ‖L‖ * C_dec * Real.exp (-g.D.δ * (neckKind g p j).region.distance y) := by
      rw [hpw_L y hy]
      calc ‖L (partialWord w (flatPlane g p j b) y)‖
          ≤ ‖L‖ * ‖partialWord w (flatPlane g p j b) y‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (C_dec * Real.exp (-g.D.δ * (neckKind g p j).region.distance y)) :=
            mul_le_mul_of_nonneg_left (hdec_f y hy w hw1 hwk) (norm_nonneg L)
        _ = ‖L‖ * C_dec * Real.exp (-g.D.δ * (neckKind g p j).region.distance y) := by ring
    have hsq : (partialWord w (fun y' => L (flatPlane g p j b y')) y) ^ 2 ≤
        (‖L‖ * C_dec * Real.exp (-g.D.δ * (neckKind g p j).region.distance y)) ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [norm_nonneg (partialWord w (fun y' => L (flatPlane g p j b y')) y)]) hbd
    calc (partialWord w (fun y' => L (flatPlane g p j b y')) y) ^ 2 *
          Real.exp (2 * g.D.δ * (neckKind g p j).region.distance y)
        ≤ (‖L‖ * C_dec * Real.exp (-g.D.δ * (neckKind g p j).region.distance y)) ^ 2 *
          Real.exp (2 * g.D.δ * (neckKind g p j).region.distance y) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = (‖L‖ * C_dec) ^ 2 * 1 := by
          rw [mul_pow, mul_assoc, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
          have h0 : -g.D.δ * (neckKind g p j).region.distance y +
              -g.D.δ * (neckKind g p j).region.distance y +
              2 * g.D.δ * (neckKind g p j).region.distance y = 0 := by ring
          rw [h0, Real.exp_zero]

lemma inWeightedL2_comp_mul_term {κ : Type} [Fintype κ] {r : CylinderRegion} {δ : ℝ} (hδ : 0 < δ)
    (hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
    (hexp : IntegrableOn (fun y => Real.exp (-2 * δ * r.distance y)) r.period volume)
    {Ω K : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {m : ℕ} (hm2 : 2 ≤ m)
    {z : PlaneCoord → κ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z r.strip)
    (hzK : ∀ y ∈ r.strip, z y ∈ K)
    (hz_dec : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ r.strip, ‖partialWord u z y‖ ≤ M * Real.exp (-δ * r.distance y))
    (hJz : HasCovJet r.strip 0 (m + 1) z Jz)
    (hJz_top : ∀ w : List (Fin 2), w.length = m + 1 → ∀ a : κ, InWeightedL2 r δ (fun y => Jz w y a))
    {g : PlaneCoord → ℝ} {Jg : List (Fin 2) → PlaneCoord → Fin 1 → ℝ}
    (hg_cd : ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) g r.strip)
    (hJg : HasCovJet r.strip 0 (m + 1) (fun y _ => g y) Jg)
    (hJg_bdd : ∃ Cg : ℝ, ∀ y ∈ r.strip, ‖Jg [] y 0‖ ≤ Cg)
    (hJg_l2 : ∀ v : List (Fin 2), v.length ≤ m + 1 → InWeightedL2 r δ (fun y => Jg v y 0)) :
    ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
      HasCovJet r.strip 0 (m + 1) (fun y _ => F (z y) * g y) J ∧
      ∀ w : List (Fin 2), w.length ≤ m + 1 → InWeightedL2 r δ (fun y => J w y 0) := by
  have hm1 : 1 ≤ m := by omega
  have hJA := hasCovJet_comp_top r.isOpen_strip hΩ hF hm1 hz (fun y hy => hKΩ (hzK y hy)) hJz
  have hA_cd : ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => F (z y)) r.strip :=
    (hF.of_le (WithTop.coe_le_coe.mpr le_top)).comp hz (fun y hy => hKΩ (hzK y hy))
  have hmul_jet : HasCovJet r.strip 0 (m + 1) (fun y _ => F (z y) * g y)
      (mulJet (compJet F z Jz m) Jg) := by
    have h := hasCovJet_mul_c1 r.isOpen_strip (k := m + 1) (by omega)
      (A := fun y _ => F (z y)) (g := fun y _ => g y)
      (by simpa using hA_cd) (by simpa [show m + 1 - 2 = m - 1 by omega] using hg_cd) hJA hJg
    exact h
  have hJA_bdd : ∀ u : List (Fin 2), u.length ≤ m →
      AEStronglyMeasurable (fun y => compJet F z Jz m u y 0) (volume.restrict r.period) ∧
      ∃ C : ℝ, ∀ y ∈ r.strip, ‖compJet F z Jz m u y 0‖ ≤ C := by
    intro u hu
    have heq_pt : ∀ y, compJet F z Jz m u y 0 = partialWord u (F ∘ z) y := fun y => by
      simp [compJet, hu]
    have heq : (fun y => compJet F z Jz m u y 0) = partialWord u (F ∘ z) := funext heq_pt
    have hcont : ContinuousOn (partialWord u (F ∘ z)) r.strip :=
      (partialWord_contDiffOn_nat r.isOpen_strip hA_cd u hu).continuousOn
    refine ⟨heq ▸ aestronglyMeasurable_on_period_of_continuousOn_strip hae hcont, ?_⟩
    cases u with
    | nil =>
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hKΩ)
      exact ⟨M, fun y hy => by rw [heq_pt]; exact hM (z y) (hzK y hy)⟩
    | cons d u' =>
      have hB0 : ∀ y ∈ r.strip, 0 ≤ Real.exp (-δ * r.distance y) := fun y _ => (Real.exp_pos _).le
      have hB1 : ∀ y ∈ r.strip, Real.exp (-δ * r.distance y) ≤ 1 := fun y hy =>
        Real.exp_le_one_iff.mpr (by nlinarith [cylinderRegion_distance_nonneg_of_mem_strip r hy])
      obtain ⟨hdec_eq, _⟩ := partialWord_comp_decomp_and_rem r.isOpen_strip hΩ hF hz
        (fun y hy => hKΩ (hzK y hy)) (d :: u') (by simp) hu
      obtain ⟨C_rem, hC_rem0, hrem⟩ := partialWord_remComp_decay r.isOpen_strip hΩ hK hKΩ hF hz hzK
        hB0 hB1 hz_dec (d :: u') (by simp) hu [] (by simp only [List.length_cons, List.length_nil] at hu ⊢; omega)
      obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn
        ((hF.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn.mono hKΩ)
      obtain ⟨Mz, hMz0, hMz⟩ := hz_dec (d :: u') (by simp) hu
      refine ⟨max M1 0 * Mz + C_rem, fun y hy => ?_⟩
      rw [heq_pt, hdec_eq y hy]
      calc ‖fderiv ℝ F (z y) (partialWord (d :: u') z y) + remComp F z (d :: u') y‖
          ≤ ‖fderiv ℝ F (z y) (partialWord (d :: u') z y)‖ + ‖remComp F z (d :: u') y‖ := norm_add_le _ _
        _ ≤ ‖fderiv ℝ F (z y)‖ * ‖partialWord (d :: u') z y‖ + C_rem * (Real.exp (-δ * r.distance y)) ^ 2 := by
            gcongr
            · exact ContinuousLinearMap.le_opNorm _ _
            · exact hrem y hy
        _ ≤ max M1 0 * (Mz * Real.exp (-δ * r.distance y)) + C_rem * 1 := by
            have hsq1 : (Real.exp (-δ * r.distance y)) ^ 2 ≤ 1 := by
              nlinarith [hB0 y hy, hB1 y hy]
            gcongr
            · exact (hM1 (z y) (hzK y hy)).trans (le_max_left _ _)
            · exact hMz y hy
        _ ≤ max M1 0 * Mz + C_rem := by
            have h1 : Mz * Real.exp (-δ * r.distance y) ≤ Mz := by nlinarith [hB1 y hy, hMz0]
            have h2 : max M1 0 * (Mz * Real.exp (-δ * r.distance y)) ≤ max M1 0 * Mz :=
              mul_le_mul_of_nonneg_left h1 (le_max_right M1 0)
            linarith
  have hJA_top : ∀ u : List (Fin 2), u.length = m + 1 →
      InWeightedL2 r δ (fun y => compJet F z Jz m u y 0) := by
    intro u hu
    cases u with
    | nil => simp at hu
    | cons d u' =>
      have hu' : u'.length = m := by simp only [List.length_cons] at hu; omega
      exact inWeightedL2_compJet_top hδ hae hexp hΩ hK hKΩ hF hm1 hz hzK hz_dec hu'
        (hJz_top (d :: u') hu)
  exact ⟨mulJet (compJet F z Jz m) Jg, hmul_jet,
    fun w hw => inWeightedL2_mulJet hae hJA_bdd hJA_top hJg_bdd hJg_l2 hw⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
