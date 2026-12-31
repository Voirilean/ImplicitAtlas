import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.NeckIdentities
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.StripGlue
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakLeibniz
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakJetSmooth

/-!
# Uniform Bubble-Neck Norm Bound (`NeckBound`)

For a fixed nodal kernel vector `κ : w.K` and node `j : Fin g.D.N`, proves a uniform-in-`p`
upper bound on the cylinder norm-squared component `b_p j` of `w.pre p κ` for `p` near `0`.
-/

noncomputable section

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

set_option maxHeartbeats 800000 in
/-- Uniform-in-`p` upper bound on the node `j` cylinder norm-squared of `w.pre p κ`. -/
theorem neck_norm_bounded {I : Context} {g : G I} {w : W g}
    (hg : g.Good) (hw : w.Good) (κ : w.K) (j : Fin g.D.N) :
    ∃ B : ℝ, ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ r : ℝ, CylSq true g.D.k g.D.δ (p.1 j) (g.neckField p (w.fld p (w.pre p κ)) j)
        (g.nodeFrame j (w.fld p (w.pre p κ) (g.c.pair p j 0))) r → r ≤ B := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  have hsp0 : w.SpacesAt 0 := (hw.2.2.2.2.2.self_of_nhds).1
  obtain ⟨_, _, b₀, _, hb₀, _⟩ := hsp0.2.2.1 κ.val
  let v_n : I.R := g.nodeFrame j (w.fld 0 κ.val (g.c.pair 0 j 0))
  have hcyl0 := hb₀ j
  simp only [CylSq, show (0 : g.D.P).1 j = 0 from rfl, ↓reduceIte] at hcyl0
  obtain ⟨xT, xF, hT0, hF0, hb0_eq⟩ := hcyl0
  obtain ⟨GT, hGT_jet, hGT_wt⟩ := hT0.2.2.2
  obtain ⟨GF, hGF_jet, hGF_wt⟩ := hF0.2.2.2
  obtain ⟨ST, MT, KT, hST4, hMT0, hKT0, hbdT⟩ := halfNeck_bounds g hg j true v_n
  obtain ⟨SF, MF, KF, hSF4, hMF0, hKF0, hbdF⟩ := halfNeck_bounds g hg j false v_n
  let S₀ : ℝ := max ST SF
  have hS₀4 : 4 < S₀ := lt_of_lt_of_le hST4 (le_max_left _ _)
  let f₀ : Bool → PlaneCoord → I.R := fun b => g.neckField 0 (w.fld 0 κ.val) j b
  let G₀ : Bool → List (Fin 2) → PlaneCoord → I.R := fun b => if b then GT else GF
  let Gsub0 : Bool → List (Fin 2) → PlaneCoord → I.R := fun b u y =>
    G₀ b u y + partialWord u (fun _ => -v_n) y
  have hGsub0_jet : ∀ b, HasCovJet (CylinderRegion.positive 0).strip 0 g.D.k
      (fun y => f₀ b y - v_n) (Gsub0 b) := by
    intro b
    have hbase : HasCovJet (CylinderRegion.positive 0).strip 0 g.D.k (f₀ b) (G₀ b) := by
      cases b; exact hGF_jet; exact hGT_jet
    have hcnst := hasCovJet_of_contDiffOn (CylinderRegion.positive 0).isOpen_strip
      (contDiffOn_const (c := -v_n)) (k := g.D.k)
    simpa only [sub_eq_add_neg] using hasCovJet_add (CylinderRegion.positive 0).isOpen_strip hbase hcnst
  have hf0_per : ∀ b (y : PlaneCoord), 0 ≤ y 1 → f₀ b (y + planeDir 0) - v_n = f₀ b y - v_n := by
    intro b
    have hcont : ContinuousOn (f₀ b) {y : PlaneCoord | 0 ≤ y 1} := by
      have hc : ContinuousOn (f₀ b) {y : PlaneCoord | valid ((0 : g.D.P).1 j) (y 1)} := by
        cases b; exact hF0.1; exact hT0.1
      exact hc.mono fun y hy => ⟨hy, Or.inl rfl⟩
    have hcont_shift : ContinuousOn (fun y => f₀ b (y + planeDir 0)) {y : PlaneCoord | 0 ≤ y 1} :=
      hcont.comp (continuous_id.add continuous_const).continuousOn fun y hy => by
        simpa [planeDir, EuclideanSpace.single_apply] using hy
    have hper : IsPeriodicIn (CylinderRegion.positive 0) (f₀ b) := by
      cases b; exact hF0.2.1; exact hT0.2.1
    have hsub : (CylinderRegion.positive 0).strip ⊆ {z : PlaneCoord | 0 ≤ z 1} :=
      fun z hz => le_of_lt (by simpa [CylinderRegion.strip] using hz)
    have hopen_eq : EqOn (fun y => f₀ b (y + planeDir 0)) (f₀ b) (CylinderRegion.positive 0).strip := by
      intro y hy
      by_contra hne
      have hU_open : IsOpen {z ∈ (CylinderRegion.positive 0).strip | f₀ b (z + planeDir 0) ≠ f₀ b z} :=
        ((hcont_shift.mono hsub).prod (hcont.mono hsub)).isOpen_inter_preimage
          (CylinderRegion.positive 0).isOpen_strip isClosed_diagonal.isOpen_compl
      have hpos : 0 < volume {z ∈ (CylinderRegion.positive 0).strip | f₀ b (z + planeDir 0) ≠ f₀ b z} :=
        hU_open.measure_pos volume ⟨y, hy, hne⟩
      have hzero : volume {z ∈ (CylinderRegion.positive 0).strip | f₀ b (z + planeDir 0) ≠ f₀ b z} = 0 := by
        have hae : ∀ᵐ z ∂volume, z ∈ (CylinderRegion.positive 0).strip → f₀ b (z + planeDir 0) = f₀ b z :=
          (ae_restrict_iff' (CylinderRegion.positive 0).isOpen_strip.measurableSet).mp hper
        have hnull : volume {z | ¬ (z ∈ (CylinderRegion.positive 0).strip → f₀ b (z + planeDir 0) = f₀ b z)} = 0 :=
          ae_iff.mp hae
        have hsub_null : {z ∈ (CylinderRegion.positive 0).strip | f₀ b (z + planeDir 0) ≠ f₀ b z} ⊆
            {z | ¬ (z ∈ (CylinderRegion.positive 0).strip → f₀ b (z + planeDir 0) = f₀ b z)} :=
          fun z hz h => hz.2 (h hz.1)
        exact measure_mono_null hsub_null hnull
      exact hpos.ne' hzero
    have hcl : ({y : PlaneCoord | 0 ≤ y 1} : Set PlaneCoord) ⊆ closure (CylinderRegion.positive 0).strip := by
      intro y hy
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨y + (ε / 2) • planeDir 1, ?_, ?_⟩
      · change 0 < (y + (ε / 2) • planeDir 1) 1
        simp [planeDir, EuclideanSpace.single_apply]; linarith [show 0 ≤ y 1 from hy]
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
        have h1 : ‖planeDir 1‖ = 1 := by simp [planeDir]
        rw [h1, mul_one]; linarith
    have heq_all : EqOn (fun y => f₀ b (y + planeDir 0)) (f₀ b) {y : PlaneCoord | 0 ≤ y 1} :=
      hopen_eq.of_subset_closure hcont_shift hcont hsub hcl
    intro y hy
    exact congrArg (· - v_n) (heq_all hy)
  let Gsub : Bool → List (Fin 2) → PlaneCoord → I.R := fun b u y =>
    Gsub0 b u (plane (y 1) (Int.fract (y 0)))
  have hGsub_per : ∀ b u y, Gsub b u (y + planeDir 0) = Gsub b u y := fun b =>
    (hasCovJet_periodic_rep (fun y hy => hf0_per b y (le_of_lt hy)) (hGsub0_jet b)).1
  have hGsub_jet : ∀ b, HasCovJet (CylinderRegion.positive 0).strip 0 g.D.k
      (fun y => f₀ b y - v_n) (Gsub b) := fun b =>
    (hasCovJet_periodic_rep (fun y hy => hf0_per b y (le_of_lt hy)) (hGsub0_jet b)).2.2
  have hGsub_on_period : ∀ b u (y : PlaneCoord), y ∈ (CylinderRegion.positive 0).period →
      Gsub b u y = Gsub0 b u y := by
    intro b u y hy
    have hfr : Int.fract (y 0) = y 0 := Int.fract_eq_self.mpr ⟨hy.1, hy.2.1⟩
    simp [Gsub, hfr, plane_apply_coord]
  have hGsub_pj : ∀ b (y : PlaneCoord), y ∈ (CylinderRegion.positive 0).period → ∀ m,
      pieceJets 0 (fun z => f₀ b z - v_n) (Gsub b) y m = pieceJets v_n (f₀ b) (G₀ b) y m := by
    intro b y hy m; cases m with
    | zero => simp [pieceJets]
    | succ n =>
      simp only [pieceJets, covTensorNormSq]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      have hne : List.ofFn u ≠ [] := by intro h; have := congrArg List.length h; simp at this
      rw [hGsub_on_period b _ y hy]
      dsimp only [Gsub0]
      rw [partialWord_const_zero (-v_n) _ hne, add_zero]
  have hGsub_fin : ∀ b, weightedFinite (volume.restrict (CylinderRegion.positive 0).period)
      g.D.k g.D.δ (CylinderRegion.positive 0).distance (pieceJets 0 (fun z => f₀ b z - v_n) (Gsub b)) := by
    intro b
    have hfin : weightedFinite (volume.restrict (CylinderRegion.positive 0).period)
        g.D.k g.D.δ (CylinderRegion.positive 0).distance (pieceJets v_n (f₀ b) (G₀ b)) := by
      cases b; exact hGF_wt.1; exact hGT_wt.1
    refine hfin.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_period_pos 0)] with y hy
    congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [hGsub_pj b y hy m]
  let I_exp : ℝ := ∫ y in (CylinderRegion.positive 0).period, Real.exp (-2 * (1 - g.D.δ) * y 1)
  let cardR : ℝ := Fintype.card (G.UnitFrame (I := I))
  let BT : ℝ := ((g.D.k + 1 : ℝ) * (2 : ℝ) ^ g.D.k * (2 * cardR ^ 2 * (4 : ℝ) ^ g.D.k * MT ^ 2)) *
      weightedIntegral (volume.restrict (CylinderRegion.positive 0).period) g.D.k g.D.δ
        (CylinderRegion.positive 0).distance (pieceJets 0 (fun z => f₀ true z - v_n) (Gsub true)) +
      ((g.D.k + 1 : ℝ) * (2 : ℝ) ^ g.D.k * (2 * cardR * KT ^ 2)) * I_exp
  let BF : ℝ := ((g.D.k + 1 : ℝ) * (2 : ℝ) ^ g.D.k * (2 * cardR ^ 2 * (4 : ℝ) ^ g.D.k * MF ^ 2)) *
      weightedIntegral (volume.restrict (CylinderRegion.positive 0).period) g.D.k g.D.δ
        (CylinderRegion.positive 0).distance (pieceJets 0 (fun z => f₀ false z - v_n) (Gsub false)) +
      ((g.D.k + 1 : ℝ) * (2 : ℝ) ^ g.D.k * (2 * cardR * KF ^ 2)) * I_exp
  refine ⟨max (b₀ j) (frameNormSq v_n + (BT + BF)), ?_⟩
  have hΩ : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hp0
  have hS_ev : ∀ᶠ p in 𝓝 (0 : g.D.P), p.1 j ≠ 0 → S₀ ≤ length (p.1 j) := by
    have hcont : Continuous (fun p : g.D.P => ‖p.1 j‖) :=
      ((continuous_apply j).comp continuous_fst).norm
    have h0 : (fun p : g.D.P => ‖p.1 j‖) 0 = 0 := by simp
    filter_upwards [(hcont.continuousAt.eventually (Iio_mem_nhds (by rw [h0]; exact Real.exp_pos (-6 * S₀))))]
      with p hp ha
    have hlog := Real.log_lt_log (norm_pos_iff.mpr ha) hp
    rw [Real.log_exp] at hlog; unfold length; linarith
  filter_upwards [hΩ, hw.2.2.2.2.2, hS_ev] with p hp hwp hSp r hr
  have hins := hwp.2.2.1 κ
  by_cases ha : p.1 j = 0
  · simp only [CylSq, ha, ↓reduceIte] at hr
    obtain ⟨xT', xF', hT', hF', hr_eq⟩ := hr
    have hvn_eq : g.nodeFrame j (w.fld p (w.pre p κ) (g.c.pair p j 0)) = v_n := by
      rw [(hins.2.2 j).1 ha]
    have hnf_eq : ∀ b, EqOn (g.neckField p (w.fld p (w.pre p κ)) j b) (f₀ b)
        PieceKind.bubbleEnd.region.strip := fun b y hy => by
      have hvalp : valid (p.1 j) (y 1) := ⟨le_of_lt hy, Or.inl ha⟩
      have hval0 : valid ((0 : g.D.P).1 j) (y 1) := ⟨le_of_lt hy, Or.inl rfl⟩
      have hfld := (hins.2.2 j).2 b y hvalp
      simp only [ha, ↓reduceIte, plane_apply_coord] at hfld
      have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hvalp |>.1
      have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y hval0 |>.1
      have hfl : g.flat p j b (y 1, y 0) = g.flat 0 j b (y 1, y 0) := by simp [G.flat, ha]
      simp only [f₀, G.neckField, G.anchored, hup, hu0, hfl, hfld]
    rw [hvn_eq] at hT' hF'
    have h1 := hasPieceNormSq_bubbleEnd_unique_of_eqOn (hnf_eq true) hT'.2.2.2 hT0.2.2.2
    have h2 := hasPieceNormSq_bubbleEnd_unique_of_eqOn (hnf_eq false) hF'.2.2.2 hF0.2.2.2
    rw [hr_eq, h1, h2, ← hb0_eq]; exact le_max_left _ _
  · have hS_ge : S₀ ≤ length (p.1 j) := hSp ha
    let S := length (p.1 j)
    let θ := twist (p.1 j)
    have hS4 : 4 < S := lt_of_lt_of_le hS₀4 hS_ge
    simp only [CylSq, ha, ↓reduceIte] at hr
    obtain ⟨c_p, _, _, hc_const, hr_norm⟩ := hr
    let f_p := g.neckField p (w.fld p (w.pre p κ)) j true
    have hcp_eq : c_p = v_n := by
      have h3S : ∀ t : ℝ, g.neckField p (w.fld p (w.pre p κ)) j true !₂[t, 3 * length (p.1 j)] = v_n := fun t => by
        have h := neckField_sub_left hg hp hins ha hS4 (y := !₂[t, 3 * length (p.1 j)])
          (by simp; dsimp only [S] at hS4; linarith) (by simp; dsimp only [S] at hS4; linarith)
        have hχ1 : g.blend.χ (3 * length (p.1 j) - length (p.1 j)) = 1 :=
          g.blend.one_of_one_le _ (by dsimp only [S] at hS4; linarith)
        have h0 : g.neckField p (w.fld p (w.pre p κ)) j true !₂[t, 3 * length (p.1 j)] - v_n = 0 := by
          rw [h]; ext i; simp [matLeft, vecLeft, hχ1]
        exact sub_eq_zero.mp h0
      rw [hc_const.2.2]
      simp only [h3S, integral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
    rw [hcp_eq] at hr_norm
    obtain ⟨εT, hεT, hmatT_cd, hvecT_cd, _, hbdT_pw⟩ := hbdT S (le_trans (le_max_left _ _) hS_ge)
    obtain ⟨εF, hεF, hmatF_cd, hvecF_cd, hperF, hbdF_pw⟩ := hbdF S (le_trans (le_max_right _ _) hS_ge)
    let AL := matLeft g j true S
    let BL := vecLeft g j true v_n S
    let AR := matLeft g j false S
    let BR := vecLeft g j false v_n S
    let hL : PlaneCoord → I.R := fun y => (fun i => ∑ l, AL y i l * (f₀ true y l - v_n l)) + BL y
    let hR0 : PlaneCoord → I.R := fun y => (fun i => ∑ l, AR y i l * (f₀ false y l - v_n l)) + BR y
    let JL : List (Fin 2) → PlaneCoord → I.R := fun u y => leibnizJet AL (Gsub true) u y + partialWord u BL y
    let JR0 : List (Fin 2) → PlaneCoord → I.R := fun u y => leibnizJet AR (Gsub false) u y + partialWord u BR y
    let U4 : Set PlaneCoord := {y | 0 < y 1 ∧ y 1 < 4 * S}
    let U6 : Set PlaneCoord := {y | 0 < y 1 ∧ y 1 < 6 * S}
    have isOpen_Ioo : ∀ a b : ℝ, IsOpen {y : PlaneCoord | a < y 1 ∧ y 1 < b} := fun a b =>
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
    have hU4_open : IsOpen U4 := isOpen_Ioo 0 (4 * S)
    have hU6_open : IsOpen U6 := isOpen_Ioo 0 (6 * S)
    have hU4_sub_pos : U4 ⊆ (CylinderRegion.positive 0).strip := fun y hy => hy.1
    have hU4_sub_T : U4 ⊆ {y | -εT < y 1} := fun y hy => by change -εT < y 1; linarith [hy.1]
    have hU4_sub_F : U4 ⊆ {y | -εF < y 1} := fun y hy => by change -εF < y 1; linarith [hy.1]
    have hJL_U4 : HasCovJet U4 0 g.D.k hL JL :=
      hasCovJet_add hU4_open
        (hasCovJet_mat_mul_smooth hU4_open (fun i l => (hmatT_cd i l).mono hU4_sub_T)
          (hasCovJet_mono (CylinderRegion.positive 0).isOpen_strip hU4_sub_pos (hGsub_jet true)))
        (hasCovJet_of_contDiffOn hU4_open (hvecT_cd.mono hU4_sub_T))
    have hJR0_U4 : HasCovJet U4 0 g.D.k hR0 JR0 :=
      hasCovJet_add hU4_open
        (hasCovJet_mat_mul_smooth hU4_open (fun i l => (hmatF_cd i l).mono hU4_sub_F)
          (hasCovJet_mono (CylinderRegion.positive 0).isOpen_strip hU4_sub_pos (hGsub_jet false)))
        (hasCovJet_of_contDiffOn hU4_open (hvecF_cd.mono hU4_sub_F))
    have hpw0 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : List (Fin 2)),
        partialWord u (fun _ : PlaneCoord => (0 : E)) = fun _ => 0 := by
      intro E _ _ u; induction u with
      | nil => rfl
      | cons d u' ih => funext x; simp [partialWord, ih]
    have hvan : ∀ (b' : Bool) (y : PlaneCoord), S + 1 < y 1 →
        (∀ i l, ∀ u : List (Fin 2), partialWord u (fun z => matLeft g j b' S z i l) y = 0) ∧
        (∀ u : List (Fin 2), partialWord u (vecLeft g j b' v_n S) y = 0) := by
      intro b' y hy
      have hopen : IsOpen {z : PlaneCoord | S + 1 < z 1} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
      have hmat0 : ∀ i l, (fun z => matLeft g j b' S z i l) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := fun i l => by
        filter_upwards [hopen.mem_nhds hy] with z hz
        simp [matLeft, g.blend.one_of_one_le (z 1 - S) (by change S + 1 < z 1 at hz; linarith)]
      have hvec0 : vecLeft g j b' v_n S =ᶠ[𝓝 y] fun _ => (0 : I.R) := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        ext i; simp [vecLeft, g.blend.one_of_one_le (z 1 - S) (by change S + 1 < z 1 at hz; linarith)]
      exact ⟨fun i l u => by
          rw [(partialWord_eventuallyEq (hmat0 i l) u).eq_of_nhds]
          exact congrFun (hpw0 u) y,
        fun u => by
          rw [(partialWord_eventuallyEq hvec0 u).eq_of_nhds]
          exact congrFun (hpw0 u) y⟩
    have hJL_U6 : HasCovJet U6 0 g.D.k hL JL :=
      hasCovJet_ext_zero_left g.blend.smooth g.blend.zero_of_nonpos g.blend.one_of_one_le
        (b := S + 1) (c := 4 * S) (L := 6 * S) (by linarith) (by linarith)
        (fun y hy => by
          have ⟨hm, hv⟩ := hvan true y hy
          have hm0 : ∀ i l, AL y i l = 0 := fun i l => hm i l []
          have hv0 : BL y = 0 := hv []
          ext i; simp [hL, hm0, hv0])
        (fun u _ y hy => by
          have ⟨hm, hv⟩ := hvan true y hy; ext i
          have hlj : leibnizJet AL (Gsub true) u y i = 0 := by
            dsimp only [leibnizJet]
            have : ∀ L : List (List (Fin 2) × List (Fin 2)),
                (L.map fun q => ∑ l, partialWord q.1 (fun z => AL z i l) y * Gsub true q.2 y l).sum = 0 := by
              intro L; induction L with | nil => simp | cons q qs ih => simp [AL, hm i _ q.1, ih]
            exact this _
          simp [JL, hlj, BL, hv u]) hJL_U4
    have hJR0_U6 : HasCovJet U6 0 g.D.k hR0 JR0 :=
      hasCovJet_ext_zero_left g.blend.smooth g.blend.zero_of_nonpos g.blend.one_of_one_le
        (b := S + 1) (c := 4 * S) (L := 6 * S) (by linarith) (by linarith)
        (fun y hy => by
          have ⟨hm, hv⟩ := hvan false y hy
          have hm0 : ∀ i l, AR y i l = 0 := fun i l => hm i l []
          have hv0 : BR y = 0 := hv []
          ext i; simp [hR0, hm0, hv0])
        (fun u _ y hy => by
          have ⟨hm, hv⟩ := hvan false y hy; ext i
          have hlj : leibnizJet AR (Gsub false) u y i = 0 := by
            dsimp only [leibnizJet]
            have : ∀ L : List (List (Fin 2) × List (Fin 2)),
                (L.map fun q => ∑ l, partialWord q.1 (fun z => AR z i l) y * Gsub false q.2 y l).sum = 0 := by
              intro L; induction L with | nil => simp | cons q qs ih => simp [AR, hm i _ q.1, ih]
            exact this _
          simp [JR0, hlj, BR, hv u]) hJR0_U4
    have hpre_U6 : (fun y : PlaneCoord => plane (6 * S) θ - y) ⁻¹' U6 = U6 := by
      ext y; simp only [mem_preimage, U6, mem_setOf_eq, PiLp.sub_apply, plane_apply_one]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hJR_U6 : HasCovJet U6 0 g.D.k (fun y => hR0 (plane (6 * S) θ - y))
        (fun u y => ((-1 : ℝ) ^ u.length) • JR0 u (plane (6 * S) θ - y)) := by
      simpa only [hpre_U6] using hasCovJet_comp_reflect hU6_open (plane (6 * S) θ) hJR0_U6
    let Jsub : List (Fin 2) → PlaneCoord → I.R := fun u y =>
      JL u y + ((-1 : ℝ) ^ u.length) • JR0 u (plane (6 * S) θ - y)
    have hfp_eq_sum : ∀ y : PlaneCoord, 0 ≤ y 1 → y 1 ≤ 6 * S →
        f_p y - v_n = hL y + hR0 (plane (6 * S) θ - y) := fun y hy0 hy6 => by
      rcases le_or_gt (y 1) (3 * S) with hle | hgt
      · have h1 := neckField_sub_left hg hp hins ha hS4 hy0 (by linarith)
        have ⟨hm, hv⟩ := hvan false (plane (6 * S) θ - y) (by simp [plane]; linarith)
        have hm0 : ∀ i l, AR (plane (6 * S) θ - y) i l = 0 := fun i l => hm i l []
        have hv0 : BR (plane (6 * S) θ - y) = 0 := hv []
        have hR0z : hR0 (plane (6 * S) θ - y) = 0 := by ext i; simp [hR0, hm0, hv0]
        rw [h1, hR0z, add_zero]
      · have h2 := neckField_sub_right hg hp hins ha hS4 (by linarith) hy6
        have ⟨hm, hv⟩ := hvan true y (by linarith)
        have hm0 : ∀ i l, AL y i l = 0 := fun i l => hm i l []
        have hv0 : BL y = 0 := hv []
        have hLz : hL y = 0 := by ext i; simp [hL, hm0, hv0]
        rw [h2, hLz, zero_add]
    have hJsub_U6 : HasCovJet U6 0 g.D.k (fun y => f_p y - v_n) Jsub := by
      have hsum := hasCovJet_add hU6_open hJL_U6 hJR_U6
      have heq : (fun y => hL y + hR0 (plane (6 * S) θ - y)) =ᵐ[volume.restrict U6]
          (fun y => f_p y - v_n) := by
        filter_upwards [ae_restrict_mem hU6_open.measurableSet] with y hy
        exact (hfp_eq_sum y (le_of_lt hy.1) (le_of_lt hy.2)).symm
      exact fun u hu => chartWeakCovWord_congr_ae u heq EventuallyEq.rfl (hsum u hu)
    let Jfull : List (Fin 2) → PlaneCoord → I.R := fun u y => Jsub u y + partialWord u (fun _ => v_n) y
    have hJfull_U6 : HasCovJet (PieceKind.bubbleNeck S).region.strip 0 g.D.k f_p Jfull := by
      have hcnst := hasCovJet_of_contDiffOn hU6_open (contDiffOn_const (c := v_n)) (k := g.D.k)
      simpa only [sub_add_cancel] using hasCovJet_add hU6_open hJsub_U6 hcnst
    have hPL_eq_inter : volume.restrict (CylinderRegion.finite 0 (3 * S)).period =
        volume.restrict ((CylinderRegion.finite 0 (3 * S)).period ∩ (CylinderRegion.positive 0).strip) := by
      have hsub : (CylinderRegion.finite 0 (3 * S)).period ⊆ (CylinderRegion.positive 0).period :=
        fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩
      have hae : ∀ᵐ y ∂(volume.restrict (CylinderRegion.finite 0 (3 * S)).period),
          y ∈ (CylinderRegion.positive 0).strip :=
        ae_restrict_of_ae_restrict_of_subset hsub bubbleEnd_period_ae_mem_strip
      exact (Measure.restrict_eq_self_of_ae_mem hae).symm.trans (by rw [Measure.restrict_restrict (CylinderRegion.positive 0).isOpen_strip.measurableSet, inter_comm])
    have hmeas_G : ∀ b' (u : List (Fin 2)), u.length ≤ g.D.k →
        AEStronglyMeasurable (Gsub b' u) (volume.restrict (CylinderRegion.finite 0 (3 * S)).period) := by
      have hloc_congr : ∀ {f₁ f₂ : PlaneCoord → I.R},
          LocallyIntegrableOn f₁ (CylinderRegion.positive 0).strip volume →
          f₁ =ᵐ[volume.restrict (CylinderRegion.positive 0).strip] f₂ →
          LocallyIntegrableOn f₂ (CylinderRegion.positive 0).strip volume := by
        intro f₁ f₂ h1 heq x hx
        obtain ⟨s, hs, hint⟩ := h1 x hx
        refine ⟨s ∩ (CylinderRegion.positive 0).strip,
          Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
        exact (hint.mono_set inter_subset_left).congr
          (ae_restrict_of_ae_restrict_of_subset inter_subset_right heq)
      intro b' u hu
      have hloc : LocallyIntegrableOn (Gsub b' u) (CylinderRegion.positive 0).strip volume := by
        cases u with
        | nil =>
          have h0 : ContinuousOn (fun y => f₀ b' y - v_n) (CylinderRegion.positive 0).strip := by
            have hc : ContinuousOn (f₀ b') {y | valid ((0 : g.D.P).1 j) (y 1)} := by
              cases b'; exact hF0.1; exact hT0.1
            exact (hc.mono fun y hy => ⟨le_of_lt hy, Or.inl rfl⟩).sub continuousOn_const
          exact hloc_congr (h0.locallyIntegrableOn (CylinderRegion.positive 0).isOpen_strip.measurableSet)
            ((hGsub_jet b') [] (Nat.zero_le _))
        | cons d u' =>
          obtain ⟨_, _, hd, hwd, heq⟩ := (hGsub_jet b') (d :: u') hu
          have hloc_hd : LocallyIntegrableOn hd (CylinderRegion.positive 0).strip volume := by
            intro x hx
            choose s hs hint using fun i => (hwd i).2.1 x hx
            refine ⟨⋂ i, s i, Filter.iInter_mem.mpr hs, ?_⟩
            have heq_sum : hd = fun y => ∑ i : G.UnitFrame, (hd y i) • (Pi.single i (1 : ℝ) : I.R) := by
              funext y; ext j; simp [Finset.sum_apply, Pi.single_apply]
            rw [heq_sum]
            exact integrable_finset_sum _ fun i _ =>
              ((hint i).mono_set (Set.iInter_subset s i)).smul_const (Pi.single i (1 : ℝ) : I.R)
          have heq' : hd =ᵐ[volume.restrict (CylinderRegion.positive 0).strip] Gsub b' (d :: u') := by
            simpa using heq.symm
          exact hloc_congr hloc_hd heq'
      rw [hPL_eq_inter]
      exact hloc.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
    have hG0_ae : ∀ b', (fun y => f₀ b' y - v_n) =ᵐ[volume.restrict (CylinderRegion.finite 0 (3 * S)).period]
        Gsub b' [] := fun b' => by
      rw [hPL_eq_inter]
      exact ae_restrict_of_ae_restrict_of_subset inter_subset_right ((hGsub_jet b') [] (Nat.zero_le _))
    have hPL_sub_T : (CylinderRegion.finite 0 (3 * S)).period ⊆ {y | -εT < y 1} := fun y hy => by
      change -εT < y 1; linarith [hy.2.2.1]
    have hPL_sub_F : (CylinderRegion.finite 0 (3 * S)).period ⊆ {y | -εF < y 1} := fun y hy => by
      change -εF < y 1; linarith [hy.2.2.1]
    have hopenT : IsOpen {y : PlaneCoord | -εT < y 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have hopenF : IsOpen {y : PlaneCoord | -εF < y 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    obtain ⟨hL_int, hL_le⟩ := weighted_leibniz_half_bound hδ1 (by linarith) hMT0 hKT0
      (hGsub_fin true) (hmeas_G true) (hG0_ae true)
      (fun i l u _ => ((partialWord_contDiffOn_open hopenT (hmatT_cd i l) u).continuousOn.mono
        hPL_sub_T).aestronglyMeasurable (measurableSet_period_finite 0 (3 * S)))
      (fun u _ => ((partialWord_contDiffOn_open hopenT hvecT_cd u).continuousOn.mono
        hPL_sub_T).aestronglyMeasurable (measurableSet_period_finite 0 (3 * S)))
      (fun i l u hu y hy => (hbdT_pw u hu y hy.2.2.1).1 i l)
      (fun u hu y hy i => (hbdT_pw u hu y hy.2.2.1).2 i)
      (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    obtain ⟨hR0_int, hR0_le⟩ := weighted_leibniz_half_bound hδ1 (by linarith) hMF0 hKF0
      (hGsub_fin false) (hmeas_G false) (hG0_ae false)
      (fun i l u _ => ((partialWord_contDiffOn_open hopenF (hmatF_cd i l) u).continuousOn.mono
        hPL_sub_F).aestronglyMeasurable (measurableSet_period_finite 0 (3 * S)))
      (fun u _ => ((partialWord_contDiffOn_open hopenF hvecF_cd u).continuousOn.mono
        hPL_sub_F).aestronglyMeasurable (measurableSet_period_finite 0 (3 * S)))
      (fun i l u hu y hy => (hbdF_pw u hu y hy.2.2.1).1 i l)
      (fun u hu y hy i => (hbdF_pw u hu y hy.2.2.1).2 i)
      (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    let hR0c : PlaneCoord → I.R := fun y => if 0 ≤ y 1 then hR0 y else 0
    let JR0c : List (Fin 2) → PlaneCoord → I.R := fun u y => if 0 ≤ y 1 then JR0 u y else 0
    have hR0c_eq : ∀ y ∈ (CylinderRegion.finite 0 (3 * S)).period,
        weightedIntegrand g.D.k g.D.δ (CylinderRegion.positive 0).distance (pieceJets 0 hR0c JR0c) y =
        weightedIntegrand g.D.k g.D.δ (CylinderRegion.positive 0).distance (pieceJets 0 hR0 JR0) y := by
      intro y hy
      simp only [weightedIntegrand]; congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      cases m with
      | zero => simp [pieceJets, hR0c, hy.2.2.1]
      | succ n =>
        simp only [pieceJets, covTensorNormSq]
        congr 2; refine Finset.sum_congr rfl fun u _ => ?_; simp [JR0c, hy.2.2.1]
    have hR0c_int : IntegrableOn
        (weightedIntegrand g.D.k g.D.δ (CylinderRegion.positive 0).distance (pieceJets 0 hR0c JR0c))
        (CylinderRegion.finite 0 (3 * S)).period volume :=
      hR0_int.congr (by
        filter_upwards [ae_restrict_mem (measurableSet_period_finite 0 (3 * S))] with y hy
        exact (hR0c_eq y hy).symm)
    have hR0c_per : ∀ y : PlaneCoord,
        weightedIntegrand g.D.k g.D.δ (CylinderRegion.positive 0).distance (pieceJets 0 hR0c JR0c) (y + planeDir 0) =
        weightedIntegrand g.D.k g.D.δ (CylinderRegion.positive 0).distance (pieceJets 0 hR0c JR0c) y := by
      intro y
      have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      by_cases hy0 : 0 ≤ y 1
      · have hAR_per : ∀ i l, AR (y + planeDir 0) i l = AR y i l := fun i l =>
          (hperF y (by change -εF < y 1; linarith)).1 i l
        have hBR_per : BR (y + planeDir 0) = BR y := (hperF y (by change -εF < y 1; linarith)).2
        have hf_per : ∀ l, f₀ false (y + planeDir 0) l - v_n l = f₀ false y l - v_n l :=
          fun l => congrFun (hf0_per false y hy0) l
        have hhR0_eq : hR0 (y + planeDir 0) = hR0 y := by
          ext i; simp [hR0, hAR_per, hBR_per, hf_per]
        have hpw_per : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
            (F : PlaneCoord → E), (∀ z, -εF < z 1 → F (z + planeDir 0) = F z) →
            ∀ u : List (Fin 2), partialWord u F (y + planeDir 0) = partialWord u F y := by
          intro E _ _ F hFp u
          have hshift_eq : ∀ z : PlaneCoord, -εF < z 1 →
              partialWord u F (z + planeDir 0) = partialWord u F z := by
            induction u with
            | nil => intro z hz; exact hFp z hz
            | cons d u' ih =>
              intro z hz
              have hev : (fun x => partialWord u' F (x + planeDir 0)) =ᶠ[𝓝 z] partialWord u' F := by
                filter_upwards [hopenF.mem_nhds hz] with x hx; exact ih x hx
              have hfd : fderiv ℝ (fun x => partialWord u' F (x + planeDir 0)) z =
                  fderiv ℝ (partialWord u' F) (z + planeDir 0) := by rw [fderiv_comp_add_right]
              simp only [partialWord, ← hfd, hev.fderiv_eq]
          exact hshift_eq y (by change -εF < y 1; linarith)
        have hJR0_eq : ∀ u : List (Fin 2), JR0 u (y + planeDir 0) = JR0 u y := fun u => by
          ext i
          have hlj : leibnizJet AR (Gsub false) u (y + planeDir 0) i = leibnizJet AR (Gsub false) u y i := by
            dsimp only [leibnizJet, AR]
            congr 1; refine List.map_congr_left fun q _ => ?_
            refine Finset.sum_congr rfl fun l _ => ?_
            have hAR_pw := hpw_per (E := ℝ) (fun z => matLeft g j false S z i l)
              (fun z hz => (hperF z hz).1 i l) q.1
            rw [hAR_pw, hGsub_per false q.2 y]
          have hBR_pw := hpw_per (E := I.R) (vecLeft g j false v_n S) (fun z hz => (hperF z hz).2) u
          simp [JR0, BR, hlj, hBR_pw]
        simp only [weightedIntegrand, CylinderRegion.distance, hy1]
        congr 1; refine Finset.sum_congr rfl fun m _ => ?_
        cases m with
        | zero => simp [pieceJets, hR0c, hy1, hy0, hhR0_eq]
        | succ n =>
          simp only [pieceJets, covTensorNormSq]
          congr 2; refine Finset.sum_congr rfl fun u _ => ?_; simp [JR0c, hy1, hy0, hJR0_eq]
      · simp only [weightedIntegrand, CylinderRegion.distance, hy1]
        congr 1; refine Finset.sum_congr rfl fun m _ => ?_
        cases m with
        | zero => simp [pieceJets, hR0c, hy1, hy0]
        | succ n =>
          simp only [pieceJets, covTensorNormSq]
          congr 2; refine Finset.sum_congr rfl fun u _ => ?_; simp [JR0c, hy1, hy0]
    have h_left : ∀ y : PlaneCoord, 0 ≤ y 1 → y 1 < 3 * S →
        f_p y - v_n = hL y ∧ ∀ u : List (Fin 2), u.length ≤ g.D.k → Jsub u y = JL u y := by
      intro y hy0 hy3
      have h1 := neckField_sub_left hg hp hins ha hS4 hy0 (by linarith)
      refine ⟨h1, fun u _ => ?_⟩
      have ⟨hm, hv⟩ := hvan false (plane (6 * S) θ - y) (by simp [plane]; linarith)
      have hJR0z : JR0 u (plane (6 * S) θ - y) = 0 := by
        ext i
        have hlj : leibnizJet AR (Gsub false) u (plane (6 * S) θ - y) i = 0 := by
          dsimp only [leibnizJet]
          have : ∀ L : List (List (Fin 2) × List (Fin 2)),
              (L.map fun q => ∑ l, partialWord q.1 (fun z => AR z i l) (plane (6 * S) θ - y) *
                Gsub false q.2 (plane (6 * S) θ - y) l).sum = 0 := by
            intro L; induction L with | nil => simp | cons q qs ih => simp [AR, hm i _ q.1, ih]
          exact this _
        simp [JR0, hlj, BR, hv u]
      simp only [Jsub, hJR0z, smul_zero, add_zero]
    have h_right : ∀ y : PlaneCoord, 3 * S < y 1 → y 1 ≤ 6 * S →
        f_p y - v_n = hR0c (plane (6 * S) θ - y) ∧ ∀ u : List (Fin 2), u.length ≤ g.D.k →
          Jsub u y = ((-1 : ℝ) ^ u.length) • JR0c u (plane (6 * S) θ - y) := by
      intro y hy3 hy6
      have hy'0 : 0 ≤ (plane (6 * S) θ - y) 1 := by simp [plane]; linarith
      have h2 := neckField_sub_right hg hp hins ha hS4 (by linarith) hy6
      refine ⟨by simp only [hR0c, hy'0, ↓reduceIte]; exact h2, fun u _ => ?_⟩
      have ⟨hm, hv⟩ := hvan true y (by linarith)
      have hJLz : JL u y = 0 := by
        ext i
        have hlj : leibnizJet AL (Gsub true) u y i = 0 := by
          dsimp only [leibnizJet]
          have : ∀ L : List (List (Fin 2) × List (Fin 2)),
              (L.map fun q => ∑ l, partialWord q.1 (fun z => AL z i l) y * Gsub true q.2 y l).sum = 0 := by
            intro L; induction L with | nil => simp | cons q qs ih => simp [AL, hm i _ q.1, ih]
          exact this _
        simp [JL, hlj, BL, hv u]
      simp only [Jsub, hJLz, zero_add, JR0c, hy'0, ↓reduceIte]
    obtain ⟨hP_fin, hP_eq⟩ := bubbleNeck_weighted_bound (k := g.D.k) (δ := g.D.δ) (S := S) (θ := θ)
      (v_n := v_n) (h := f_p) (hL := hL) (hR0 := hR0c) (JL := JL) (JR0 := JR0c) (J := Jsub)
      (by linarith) hR0c_per hL_int hR0c_int h_left h_right
    have hpj_eq : pieceJets v_n f_p Jfull = pieceJets v_n f_p Jsub := by
      funext y m; cases m with
      | zero => rfl
      | succ n =>
        simp only [pieceJets, covTensorNormSq]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        have hne : List.ofFn u ≠ [] := by intro h; have := congrArg List.length h; simp at this
        dsimp only [Jfull]
        rw [partialWord_const_zero v_n _ hne, add_zero]
    have hnorm_our : HasPieceNormSq (PieceKind.bubbleNeck S).region 0 g.D.k g.D.δ v_n f_p
        (frameNormSq v_n + weightedIntegral (volume.restrict (CylinderRegion.finite 0 (6 * S)).period)
          g.D.k g.D.δ (CylinderRegion.finite 0 (6 * S)).distance (pieceJets v_n f_p Jsub)) :=
      ⟨Jfull, hJfull_U6, by rw [hpj_eq]; exact ⟨hP_fin, rfl⟩⟩
    have hr_eq : r = frameNormSq v_n + weightedIntegral (volume.restrict (CylinderRegion.finite 0 (6 * S)).period)
        g.D.k g.D.δ (CylinderRegion.finite 0 (6 * S)).distance (pieceJets v_n f_p Jsub) :=
      hasPieceNormSq_bubbleNeck_unique hr_norm hnorm_our
    have hR0c_int_eq : (∫ y in (CylinderRegion.finite 0 (3 * S)).period,
        weightedIntegrand g.D.k g.D.δ (CylinderRegion.positive 0).distance (pieceJets 0 hR0c JR0c) y) =
        ∫ y in (CylinderRegion.finite 0 (3 * S)).period,
        weightedIntegrand g.D.k g.D.δ (CylinderRegion.positive 0).distance (pieceJets 0 hR0 JR0) y := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_period_finite 0 (3 * S))] with y hy
      exact hR0c_eq y hy
    rw [hr_eq, hP_eq, hR0c_int_eq]
    exact (add_le_add_left (add_le_add hL_le hR0_le) _).trans (le_max_right _ _)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
