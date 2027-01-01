import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.Core
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.CylShift
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression

/-!
# Punctured-Core Sobolev Membership for `A.srcMap w ξ`

Proves `srcMap_isChartSobolevVec_puncturedCore`: for every chart `a : ModelChart g p`,
`(A.srcMap w ξ).1 a` lies in `W^{k,2}` on `A.dummyData.puncturedCore a`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (HasSmoothChartInverse)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open MeasureTheory Set Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

lemma abs_planeCoord_le_norm (v : PlaneCoord) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  exact Real.le_sqrt_of_sq_le (by
    simpa [Real.norm_eq_abs] using
      Finset.single_le_sum (fun j : Fin 2 => fun _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))

/-! ### Explicit local smooth inverse of `endToDisc` away from `0` -/
lemma contDiff_endToDisc : ContDiff ℝ ∞ endToDisc := by
  have h : endToDisc = fun y => planeToC.symm (disc y) := funext fun y =>
    (planeToC.symm_apply_apply _).symm
  rw [h]
  exact planeToC.symm.contDiff.comp contDiff_disc

/-- At any `z₀ ≠ 0`, `endToDisc` has a local smooth inverse
`Φ : Metric.ball z₀ δ → Metric.ball y₀ (1/16)` with `y₀ 1 = -Real.log ‖z₀‖` and `endToDisc (Φ z) = z`. -/
lemma endToDisc_local_smooth_inv {z₀ : PlaneCoord} (hz₀ : z₀ ≠ 0) :
    let y₀ : PlaneCoord := plane (-Real.log ‖planeToC z₀‖) (-Complex.arg (planeToC z₀) / (2 * Real.pi))
    ∃ δ : ℝ, 0 < δ ∧
      ∃ Φ : PlaneCoord → PlaneCoord,
        (∀ r : ℕ, ContDiffOn ℝ r Φ (Metric.ball z₀ δ)) ∧
        HasSmoothChartInverse (Metric.ball z₀ δ) Φ ∧
        MapsTo Φ (Metric.ball z₀ δ) (Metric.ball y₀ (1 / 16 : ℝ)) ∧
        ∀ z ∈ Metric.ball z₀ δ, endToDisc (Φ z) = z := by
  intro y₀
  have hzc0 : planeToC z₀ ≠ 0 := fun h => hz₀ (planeToC.injective (by simpa using h))
  have hz_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have hy₀_eq : endToDisc y₀ = z₀ := by simpa [y₀] using endToDisc_plane_log_arg hzc0
  have hdisc_y₀ : disc y₀ = planeToC z₀ := by rw [← planeToC_endToDisc, hy₀_eq]
  let Φ : PlaneCoord → PlaneCoord :=
    fun z => y₀ + discLogInvCLM (Complex.log (planeToC z / planeToC z₀))
  have hΦ_z₀ : Φ z₀ = y₀ := by simp [Φ, div_self hzc0]
  have hslit : ∀ z ∈ Metric.ball z₀ (‖z₀‖ / 2), planeToC z / planeToC z₀ ∈ Complex.slitPlane := by
    intro z hz
    have hdist : ‖z - z₀‖ < ‖z₀‖ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hsub : ‖planeToC z / planeToC z₀ - 1‖ < 1 / 2 := by
      have heq : planeToC z / planeToC z₀ - 1 = planeToC (z - z₀) / planeToC z₀ := by
        rw [map_sub, sub_div, div_self hzc0]
      rw [heq, norm_div, norm_planeToC, norm_planeToC, div_lt_iff₀ hz_pos]
      linarith
    have hre : 0 < (planeToC z / planeToC z₀).re := by
      have h1 : |(planeToC z / planeToC z₀ - 1).re| ≤ ‖planeToC z / planeToC z₀ - 1‖ := by
        rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs _
      have h2 : (planeToC z / planeToC z₀ - 1).re = (planeToC z / planeToC z₀).re - 1 := by simp
      rw [h2] at h1
      linarith [(abs_le.mp (h1.trans hsub.le)).1, h1.trans_lt hsub]
    exact Or.inl hre
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ (Metric.ball z₀ (‖z₀‖ / 2)) := by
    have hlog_r : ContDiffOn ℝ ∞ Complex.log Complex.slitPlane :=
      (DifferentiableOn.contDiffOn
        (fun w hw => (Complex.differentiableAt_log hw).differentiableWithinAt)
        Complex.isOpen_slitPlane).restrict_scalars ℝ
    exact contDiffOn_const.add (discLogInvCLM.contDiff.comp_contDiffOn
      (hlog_r.comp (planeToC.contDiff.div_const (planeToC z₀)).contDiffOn hslit))
  have hright_inv : ∀ z ∈ Metric.ball z₀ (‖z₀‖ / 2), endToDisc (Φ z) = z := by
    intro z hz
    apply planeToC.injective
    rw [planeToC_endToDisc, Residual.Small.disc_eq_exp]
    have harg : discLogCLM (Φ z) = discLogCLM y₀ + Complex.log (planeToC z / planeToC z₀) := by
      simp only [Φ, map_add, discLogCLM_comp_inv]
    rw [harg, Complex.exp_add, ← Residual.Small.disc_eq_exp, hdisc_y₀,
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz)), mul_div_cancel₀ _ hzc0]
  have hleft_inv : ∀ y ∈ Metric.ball y₀ (1 / 16 : ℝ), Φ (endToDisc y) = y := by
    intro y hy
    have hdist : ‖y - y₀‖ < 1 / 16 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hdiv_eq : planeToC (endToDisc y) / planeToC z₀ = Complex.exp (discLogCLM (y - y₀)) := by
      rw [planeToC_endToDisc, ← hdisc_y₀, Residual.Small.disc_eq_exp, Residual.Small.disc_eq_exp,
        ← Complex.exp_sub, ← map_sub]
    have him : |(discLogCLM (y - y₀)).im| < Real.pi := by
      have him_eq : (discLogCLM (y - y₀)).im = -(2 * Real.pi * (y - y₀) 0) := by
        rw [discLogCLM_apply]; simp
      rw [him_eq, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have hc0 := abs_planeCoord_le_norm (y - y₀) 0
      nlinarith [Real.pi_pos]
    have hlog_eq : Complex.log (planeToC (endToDisc y) / planeToC z₀) = discLogCLM (y - y₀) := by
      rw [hdiv_eq]
      exact Complex.log_exp (neg_lt_of_abs_lt him) (le_of_lt (lt_of_abs_lt him))
    simp only [Φ, hlog_eq, discLogInvCLM_comp, add_sub_cancel]
  have hcont_z₀ : ContinuousAt Φ z₀ :=
    hΦ_smooth.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
  obtain ⟨δ₀, hδ₀, hmap₀⟩ := Metric.continuousAt_iff.mp hcont_z₀ (1 / 16) (by norm_num)
  let δ : ℝ := min δ₀ (‖z₀‖ / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hsub : Metric.ball z₀ δ ⊆ Metric.ball z₀ (‖z₀‖ / 2) :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hmaps : MapsTo Φ (Metric.ball z₀ δ) (Metric.ball y₀ (1 / 16 : ℝ)) := by
    intro z hz
    rw [Metric.mem_ball, ← hΦ_z₀]
    exact hmap₀ (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
  have himg_eq : Φ '' Metric.ball z₀ δ =
      Metric.ball y₀ (1 / 16 : ℝ) ∩ endToDisc ⁻¹' Metric.ball z₀ δ := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hmaps hz, by rw [mem_preimage, hright_inv z (hsub hz)]; exact hz⟩
    · rintro ⟨hy, hye⟩; exact ⟨endToDisc y, hye, hleft_inv y hy⟩
  refine ⟨δ, hδ, Φ, fun r => (hΦ_smooth.mono hsub).of_le (WithTop.coe_le_coe.mpr le_top), ?_, hmaps,
    fun z hz => hright_inv z (hsub hz)⟩
  exact ⟨himg_eq ▸ Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage contDiff_endToDisc.continuous),
    endToDisc, fun r => (contDiff_endToDisc.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn,
    fun z hz => hright_inv z (hsub hz)⟩

/-! ### `HasPieceNormSq` on a strip implies `IsChartSobolevVec` on interior balls -/

lemma chartWeakDerivWord_add {U : Set PlaneCoord} (hU : IsOpen U) {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ} :
    ∀ w : List PlaneCoord,
      chartWeakDerivWord U w f₁ g₁ → chartWeakDerivWord U w f₂ g₂ →
      chartWeakDerivWord U w (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x)
  | [], h₁, h₂ => h₁.add h₂
  | _ :: w, ⟨m₁, hm₁, hd₁⟩, ⟨m₂, hm₂, hd₂⟩ =>
    ⟨fun x => m₁ x + m₂ x, chartWeakDerivWord_add hU w hm₁ hm₂, chartWeakDeriv_add hU hd₁ hd₂⟩

lemma isChartSobolev_add_const_ball {y₀ : PlaneCoord} {r : ℝ} {k : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev (Metric.ball y₀ r) k 2 f) (c : ℝ) :
    IsChartSobolev (Metric.ball y₀ r) k 2 (fun x => f x + c) := by
  obtain ⟨G, hG⟩ := hf
  refine ⟨fun ab x => if ab = (0, 0) then G ab x + c else G ab x, fun ab hab => ?_⟩
  have hGab := hG ab hab
  by_cases h0 : ab = (0, 0)
  · subst h0
    simp only [↓reduceIte]
    refine ⟨hGab.1.mono fun x hx => by simp [hx], ?_⟩
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball y₀ r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact hGab.2.add (memℒp_const c)
  · simp only [h0, ↓reduceIte]
    refine ⟨?_, hGab.2⟩
    have hweak_c : chartWeakDerivMulti (Metric.ball y₀ r) ab (fun _ => c) (fun _ => 0) := by
      have hpos : 0 < ab.1 + ab.2 := by
        rcases ab with ⟨a, b⟩
        by_contra hc; push_neg at hc; exact h0 (Prod.ext (by omega) (by omega))
      have hconst := hasCovJet_const (ι := Unit) (U := Metric.ball y₀ r) Metric.isOpen_ball (k := k) (fun _ => c)
      have hlen : (multiWord ab).length ≤ k := by
        simp only [chartMultiIndices, Finset.mem_filter] at hab; simpa using hab.2
      have hne : multiWord ab ≠ [] := fun hemp => by
        have := congrArg List.length hemp; simp [multiWord] at this; omega
      simpa [chartWeakDerivMulti, multiWord_map_planeDir, hne] using
        chartWeakCovWord_zero_to_derivWord (hconst (multiWord ab) hlen) ()
    simpa only [add_zero] using
      chartWeakDerivWord_add Metric.isOpen_ball (chartDirectionWord ab) hGab.1 hweak_c

lemma isChartSobolevVec_ball_of_pieceNorm {ι : Type} [Fintype ι]
    {reg : CylinderRegion} {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    {f : PlaneCoord → ι → ℝ} {c : ι → ℝ} {s : ℝ}
    (hcont : ContinuousOn f reg.strip) (hper : IsPeriodicIn reg f)
    (hp : HasPieceNormSq reg 0 k δ c f s)
    {y₀ : PlaneCoord} (hball : Metric.ball y₀ (1 / 16 : ℝ) ⊆ reg.strip) :
    IsChartSobolevVec (Metric.ball y₀ (1 / 16 : ℝ)) k 2 f := by
  rcases hp with ⟨G, hG, hwf, hs⟩
  have hE := (strip_ball_integral_bound hδ0 hper hG hwf hs y₀ hball).1
  have hG_ball := hasCovJet_mono hball Metric.isOpen_ball.measurableSet hG
  let G' : List (Fin 2) → PlaneCoord → ι → ℝ := fun w x => if w = [] then f x - c else G w x
  have hG'_cov := hasCovJet_sub_const Metric.isOpen_ball hG_ball c
  have hEqE : (fun z => ∑ j ∈ Finset.range (k + 1), (pieceJets 0 (fun x => f x - c) G' z j) ^ 2) =
      (fun z => ∑ j ∈ Finset.range (k + 1), (pieceJets c f G z j) ^ 2) := by
    funext z; refine Finset.sum_congr rfl fun j _ => ?_
    cases j with
    | zero => simp [pieceJets]
    | succ n =>
      have hne : ∀ u : Fin (n + 1) → Fin 2, List.ofFn u ≠ [] := fun u h => by
        have := congrArg List.length h; simp at this
      simp [pieceJets, covTensorNormSq, G', hne]
  have hsub_sob : IsChartSobolevVec (Metric.ball y₀ (1 / 16 : ℝ)) k 2 (fun x => f x - c) :=
    fun m => (isChartSobolev_of_hasCovJet Metric.isOpen_ball
      ((hcont.mono hball).sub continuousOn_const) hG'_cov (hEqE ▸ hE) m).1
  intro m
  simpa [sub_add_cancel] using isChartSobolev_add_const_ball (hsub_sob m) (c m)

/-! ### Annulus transport for node-disc and neck-annulus punctured cores -/

lemma isChartSobolevVec_annulus_of_pieceNorm {ι : Type} [Fintype ι] [DecidableEq ι]
    {reg : CylinderRegion} {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUc : IsCompact (closure U))
    {f g : PlaneCoord → ι → ℝ} {c : ι → ℝ} {s : ℝ}
    (hcont : ContinuousOn f reg.strip) (hper : IsPeriodicIn reg f)
    (hp : HasPieceNormSq reg 0 k δ c f s)
    (hnonzero : ∀ z ∈ closure U, z ≠ 0)
    (hstrip : ∀ z ∈ closure U,
      Metric.ball (plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi)))
        (1 / 16 : ℝ) ⊆ reg.strip)
    (heq : ∀ y ∈ reg.strip, g (endToDisc y) = f y) :
    IsChartSobolevVec U k 2 g := by
  classical
  choose ρ hρ Φ hΦ hinv hmaps hri using fun z : closure U => endToDisc_local_smooth_inv (hnonzero z.1 z.2)
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover (fun z : closure U => Metric.ball z.1 (ρ z))
    (fun _ => Metric.isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hρ _)⟩)
  have hcov : closure U ⊆ ⋃ x : t, Metric.ball x.1.1 (ρ x.1) := fun z hz => by
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht hz); exact mem_iUnion.mpr ⟨⟨x, hx⟩, hzx⟩
  let V' : t → Set PlaneCoord := fun x =>
    Metric.ball (plane (-Real.log ‖planeToC x.1.1‖) (-Complex.arg (planeToC x.1.1) / (2 * Real.pi)))
      (1 / 16 : ℝ)
  obtain ⟨_, _, htr⟩ := transport (ι := ι) (κ := t) k U hU hUc
    (fun x => Metric.ball x.1.1 (ρ x.1)) (fun _ => Metric.isOpen_ball) hcov
    (fun x => Φ x.1) (fun x r => hΦ x.1 r) (fun x => hinv x.1)
    V' (fun _ => Metric.isOpen_ball) (fun x => hmaps x.1)
    (fun _ _ => (1 : Matrix ι ι ℝ)) (fun _ _ => contDiffOn_const)
  have hf_sob : ∀ x : t, IsChartSobolevVec (V' x) k 2 f :=
    fun x => isChartSobolevVec_ball_of_pieceNorm hδ0 hcont hper hp (hstrip x.1.1 x.1.2)
  have hmatch : ∀ x : t, ∀ᵐ z ∂volume.restrict (Metric.ball x.1.1 (ρ x.1)),
      g z = (1 : Matrix ι ι ℝ).mulVec (f (Φ x.1 z)) := fun x =>
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
      rw [Matrix.one_mulVec, ← heq (Φ x.1 z) (hstrip x.1.1 x.1.2 (hmaps x.1 hz)), hri x.1 z hz]
  exact (htr (fun _ => f) hf_sob g hmatch).1

/-! ### Main membership theorem for all charts `a : ModelChart g p` -/

theorem srcMap_isChartSobolevVec_puncturedCore {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p) (ξ : ↥(FrozenSubspace w p))
    (a : ModelChart g p) :
    let A := modelWeightedAtlasData hg hp
    IsChartSobolevVec (A.dummyData.puncturedCore a) g.D.k 2 ((A.srcMap w ξ).1 a) := by
  intro A
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, aCore, bCyl, hCore, hCyl, _⟩ := hw_sp.2.2.1 ξ.1
  have hU_open : IsOpen (A.dummyData.puncturedCore a) := by
    have heq : A.dummyData.puncturedCore a = A.S.core a ∩ A.dummyData.puncturedTarget a := by
      ext y
      exact ⟨fun hy => ⟨hy.1, (subset_closure.trans (A.S.relCompact_core a).2) hy.1, hy.2⟩,
        fun hy => ⟨hy.1, hy.2.2⟩⟩
    rw [heq]
    exact (A.S.isOpen_core a).inter
      (A.dummyData.isOpen_puncturedTarget_of_separated A.separatedAtlas a)
  have hUc : IsCompact (closure (A.dummyData.puncturedCore a)) :=
    (A.S.relCompact_core a).1.of_isClosed_subset isClosed_closure (closure_mono fun _ hy => hy.1)
  rcases a with i | e | j
  · exact (core_isChartSobolevVec_and_bound w hg hp ξ i (hCore i)).1
  · have hCyl_e := hCyl e.1.1
    rw [CylSq, if_pos e.2] at hCyl_e
    rcases hCyl_e with ⟨xT, xF, hpT, hpF, _⟩
    have hpiece : ContinuousOn (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) {y | valid (p.1 e.1.1) (y 1)} ∧
        IsPeriodicIn PieceKind.bubbleEnd.region (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) ∧
        HasPieceNormSq PieceKind.bubbleEnd.region 0 g.D.k g.D.δ
          (g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0)))
          (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) (if e.1.2 then xT else xF) := by
      cases hb : e.1.2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact ⟨hpF.1, hpF.2.1, hpF.2.2.2⟩
      · simp only [hb, ↓reduceIte]; exact ⟨hpT.1, hpT.2.1, hpT.2.2.2⟩
    have hcl_ann : closure (A.dummyData.puncturedCore (.inr (.inl e))) ⊆
        {z : PlaneCoord | Real.exp (-2) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-1 / 8)} := by
      refine closure_minimal (fun z hz => ⟨?_, ?_⟩)
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
      · by_contra hlt; push_neg at hlt
        apply hz.2; refine mem_iUnion.mpr ⟨e, z, ?_, rfl⟩
        change z ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2))
        simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le
      · have hz_core : ‖z‖ < Real.exp (-1 / 8) := by
          simpa [A, modelWeightedAtlasData, WeightedAtlasData.dummyData, WeightedAtlasData.toData,
            modelChartSystem, modelCore, disk, Metric.mem_ball, dist_zero_right] using hz.1
        exact hz_core.le
    refine isChartSobolevVec_annulus_of_pieceNorm (reg := PieceKind.bubbleEnd.region) hδ0 hU_open hUc
      (hpiece.1.mono fun y hy => ⟨le_of_lt hy, Or.inl e.2⟩) hpiece.2.1 hpiece.2.2
      (fun z hz h0 => by
        have hge := (hcl_ann hz).1; rw [h0, norm_zero] at hge; linarith [Real.exp_pos (-2)])
      (fun z hz y hy => by
        have hpos : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos (-2)) (hcl_ann hz).1
        have hlog : 1 / 8 ≤ -Real.log ‖z‖ := by
          have := Real.log_le_log hpos (hcl_ann hz).2; rw [Real.log_exp] at this; linarith
        have hdist : |y 1 - (-Real.log ‖z‖)| < 1 / 16 := by
          have hv := abs_planeCoord_le_norm
            (y - plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi))) 1
          have hlt := hv.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
          rw [PiLp.sub_apply, plane_apply_one, norm_planeToC] at hlt
          linarith
        show (0 : ℝ) < y 1; linarith [(abs_lt.mp hdist).1])
      (fun y hy => by
        have hnd := nodeDiscMap_endToDisc hg hp e hy
        change (g.nodeFrame e.1.1)
            (g.tube.pt (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e (endToDisc y)))) (g.node e.1.1)
              (w.fld p ξ.1 ((g.D.norm p).ν (nodeDiscMap hg hp e (endToDisc y))))) = _
        rw [hnd]; rfl)
  · have hCyl_j := hCyl j.1
    rw [CylSq, if_neg j.2] at hCyl_j
    rcases hCyl_j with ⟨c, hcont_j, hper_j, _, hp_j⟩
    have hcl_ann : closure (A.dummyData.puncturedCore (.inr (.inr j))) ⊆
        {z : PlaneCoord | ‖p.1 j.1‖ * Real.exp (1 / 8) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-1 / 8)} :=
      closure_minimal (fun z hz => ⟨hz.1.1.le, hz.1.2.le⟩)
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
    have hpj_pos : 0 < ‖p.1 j.1‖ := norm_pos_iff.mpr j.2
    refine isChartSobolevVec_annulus_of_pieceNorm
      (reg := (PieceKind.bubbleNeck (length (p.1 j.1))).region) hδ0 hU_open hUc
      (hcont_j.mono fun y hy => ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩) hper_j hp_j
      (fun z hz h0 => by
        have hge := (hcl_ann hz).1; rw [h0, norm_zero] at hge
        linarith [mul_pos hpj_pos (Real.exp_pos (1 / 8))])
      (fun z hz y hy => by
        have hge := (hcl_ann hz).1
        have hpos : 0 < ‖z‖ := lt_of_lt_of_le (mul_pos hpj_pos (Real.exp_pos (1 / 8))) hge
        have hlog_lo : 1 / 8 ≤ -Real.log ‖z‖ := by
          have := Real.log_le_log hpos (hcl_ann hz).2; rw [Real.log_exp] at this; linarith
        have hlog_hi : -Real.log ‖z‖ ≤ 6 * length (p.1 j.1) - 1 / 8 := by
          have h1 := Real.log_le_log (mul_pos hpj_pos (Real.exp_pos (1 / 8))) hge
          rw [Real.log_mul hpj_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
          have hlen : 6 * length (p.1 j.1) = -Real.log ‖p.1 j.1‖ := by unfold length; ring
          linarith
        have hdist : |y 1 - (-Real.log ‖z‖)| < 1 / 16 := by
          have hv := abs_planeCoord_le_norm
            (y - plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi))) 1
          have hlt := hv.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
          rw [PiLp.sub_apply, plane_apply_one, norm_planeToC] at hlt
          linarith
        exact ⟨by linarith [(abs_lt.mp hdist).1], by linarith [(abs_lt.mp hdist).2]⟩)
      (fun y hy => by
        have hna := neckAnnulusMap_endToDisc hg hp j hy.1 hy.2
        change (g.nodeFrame j.1)
            (g.tube.pt (g.u p ((g.D.norm p).ν (neckAnnulusMap g p j (endToDisc y)))) (g.node j.1)
              (w.fld p ξ.1 ((g.D.norm p).ν (neckAnnulusMap g p j (endToDisc y))))) = _
        rw [hna]; rfl)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower
