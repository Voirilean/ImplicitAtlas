import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.PuncturedMem
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Transition

/-!
# Chart Transport to Cylindrical Coordinates

Proves `neckField_chartSobolev_bound`: on any open relatively compact set `U` whose closure lies
in `wide (p.1 j)` and maps into `coreSurf` and `g.tube.target`, the `W^{k,2}(U)` norm of
`g.neckField p (w.fld p ξ.1) j b` is uniformly controlled by `puncturedSobolevNorm`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (HasSmoothChartInverse)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open MeasureTheory Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 3000

lemma hasSmoothChartInverse_of_transition {W V : Set PlaneCoord} {Φ Ψ : PlaneCoord → PlaneCoord}
    (hT : Transition W V Φ Ψ) : HasSmoothChartInverse W Φ := by
  rcases hT with ⟨_, hV, hΦV, hΨW, hΨΦ, hΦΨ, _, hΨs⟩
  have himg : Φ '' W = V :=
    Subset.antisymm (image_subset_iff.mpr hΦV) fun v hv => ⟨Ψ v, hΨW hv, hΦΨ hv⟩
  unfold HasSmoothChartInverse
  rw [himg]
  exact ⟨hV, Ψ, fun r => hΨs.of_le (by exact_mod_cast le_top), hΨΦ⟩

lemma volume_coord_eq_zero (i : Fin 2) (c : ℝ) :
    volume ({y : PlaneCoord | y i = c}) = 0 := by
  let S : Submodule ℝ PlaneCoord :=
    LinearMap.ker (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : planeDir i ∈ S := htop ▸ Submodule.mem_top
    have h0 : (planeDir i) i = 0 := hmem
    simp [planeDir, EuclideanSpace.single_apply] at h0
  have hS0 : volume (S : Set PlaneCoord) = 0 := Measure.addHaar_submodule volume S hne
  have hpre : {y : PlaneCoord | y i = c} =
      (fun y : PlaneCoord => y + (-c) • planeDir i) ⁻¹' (S : Set PlaneCoord) := by
    ext y
    change y i = c ↔ (y + (-c) • planeDir i) i = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, planeDir, EuclideanSpace.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  rw [hpre, measure_preimage_add_right]
  exact hS0

lemma isOpen_rect (a b c d : ℝ) :
    IsOpen {y : PlaneCoord | a < y 0 ∧ y 0 < b ∧ c < y 1 ∧ y 1 < d} := by
  have h0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))

lemma closure_rect_subset (a b c d : ℝ) :
    closure {y : PlaneCoord | a < y 0 ∧ y 0 < b ∧ c < y 1 ∧ y 1 < d} ⊆
      {y : PlaneCoord | a ≤ y 0 ∧ y 0 ≤ b ∧ c ≤ y 1 ∧ y 1 ≤ d} := by
  have h0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  refine closure_minimal (fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩) ?_
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le h0 continuous_const).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))

lemma isCompact_closure_rect (a b c d : ℝ) :
    IsCompact (closure {y : PlaneCoord | a < y 0 ∧ y 0 < b ∧ c < y 1 ∧ y 1 < d}) := by
  let R : ℝ := max (max |a| |b|) (max |c| |d|) + 1
  have hsub : {y : PlaneCoord | a ≤ y 0 ∧ y 0 ≤ b ∧ c ≤ y 1 ∧ y 1 ≤ d} ⊆
      Metric.closedBall (0 : PlaneCoord) (2 * R) := by
    intro y hy
    rcases hy with ⟨ha, hb, hc, hd⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h0 : |y 0| ≤ R := by
      have : max |a| |b| ≤ R := by dsimp [R]; linarith [le_max_left (max |a| |b|) (max |c| |d|)]
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
        by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    have h1 : |y 1| ≤ R := by
      have : max |c| |d| ≤ R := by dsimp [R]; linarith [le_max_right (max |a| |b|) (max |c| |d|)]
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le c, le_max_left |c| |d|],
        by linarith [le_abs_self d, le_max_right |c| |d|]⟩
    have hR : 0 ≤ R := by
      dsimp [R]
      linarith [abs_nonneg a, le_max_left |a| |b|, le_max_left (max |a| |b|) (max |c| |d|)]
    have h0sq : |y 0| ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg (y 0)]
    have h1sq : |y 1| ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg (y 1)]
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖y i‖ ^ 2 ≤ (2 * R) ^ 2 := by
      rw [Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      nlinarith
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by linarith))
  exact (isCompact_closedBall (0 : PlaneCoord) (2 * R)).of_isClosed_subset isClosed_closure
    ((closure_rect_subset a b c d).trans hsub)

lemma restrict_period_rect_eq (M : ℝ) :
    volume.restrict {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ M} =
    volume.restrict {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < M} := by
  apply Measure.restrict_congr_set
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (t := {y : PlaneCoord | y 0 = 0} ∪
      ({y : PlaneCoord | y 1 = 0} ∪ {y : PlaneCoord | y 1 = M})) ?_ ?_
  · intro y hy
    simp only [Set.mem_setOf_eq] at hy
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hnot
    rcases hnot with ⟨h0, h1, hM⟩
    apply hy
    exact propext ⟨fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2.1,
        lt_of_le_of_ne h.2.2.1 (Ne.symm h1), lt_of_le_of_ne h.2.2.2 hM⟩,
      fun h => ⟨h.1.le, h.2.1, h.2.2.1.le, h.2.2.2.le⟩⟩
  · exact measure_union_null (volume_coord_eq_zero 0 0)
      (measure_union_null (volume_coord_eq_zero 1 0) (volume_coord_eq_zero 1 M))

theorem neckField_chartSobolev_bound {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (j : Fin g.D.N) (b : Bool)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hU_wide : closure U ⊆ wide (p.1 j))
    (hU_core : ∀ y ∈ closure U, g.c.cyl p j b y ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf)
    (hU_tube : ∀ y ∈ closure U, (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target) :
    let A := modelWeightedAtlasData hg hp
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ↥(FrozenSubspace w p),
      IsChartSobolevVec U g.D.k 2 (g.neckField p (w.fld p ξ.1) j b) ∧
      chartSobolevNormVec U g.D.k 2 (g.neckField p (w.fld p ξ.1) j b) ≤
        C * A.dummyData.puncturedSobolevNorm g.D.k 2 (A.srcMap w ξ).1 := by
  classical
  intro A
  letI := I.J.ac.manifold
  have hnode := hg.2.2.1.2 p hp
  have htube := hg.2.2.2.1
  have hpre := hg.2.2.2.2.1
  have hcyl_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) (wide (p.1 j)) :=
    ((hnode.2.2 j).2.2.2 b).1
  have hu_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun z : g.D.Riem p => g.u p ((g.D.norm p).ν z)) :=
    (hpre.2.2 p hp).1
  let U_tube : Set PlaneCoord :=
    wide (p.1 j) ∩ {y | (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target}
  have hU_tube_open : IsOpen U_tube := by
    have hcont : ContinuousOn (fun y => (g.u p (g.c.endPt p j b y), g.node j)) (wide (p.1 j)) :=
      (hu_sm.continuous.comp_continuousOn hcyl_sm.continuousOn).prod continuousOn_const
    exact hcont.isOpen_inter_preimage (wide_isOpen (p.1 j)) htube.2.1
  have hpcore_open : ∀ a : ModelChart g p, IsOpen (A.dummyData.puncturedCore a) := by
    intro a
    have heq : A.dummyData.puncturedCore a =
        A.S.core a ∩ A.dummyData.puncturedTarget a :=
      Subset.antisymm (fun _ hy => ⟨hy.1, (subset_closure.trans (A.S.relCompact_core a).2) hy.1, hy.2⟩)
        (fun _ hy => ⟨hy.1, hy.2.2⟩)
    rw [heq]
    exact (A.S.isOpen_core a).inter
      (A.dummyData.isOpen_puncturedTarget_of_separated A.separatedAtlas a)
  have hloc : ∀ x : closure U,
      ∃ (a : ModelChart g p) (W V : Set PlaneCoord) (Φ Ψ : PlaneCoord → PlaneCoord),
        (x : PlaneCoord) ∈ W ∧ W ⊆ U_tube ∧ V ⊆ A.dummyData.puncturedCore a ∧
        Transition W V Φ Ψ ∧
        (∀ y ∈ W, g.c.cyl p j b y = (modelChart hg hp a).symm (Φ y)) := by
    intro x
    obtain ⟨a, hsrc, hy₀⟩ := A.dummyData.puncturedCore_cover (hU_core x.1 x.2)
    have hpcore_sub : A.dummyData.puncturedCore a ⊆ (modelChart hg hp a).target :=
      fun _ hy => (A.S.relCompact_core a).2 (subset_closure hy.1)
    have hx_ut : (x : PlaneCoord) ∈ U_tube := ⟨hU_wide x.2, hU_tube x.1 x.2⟩
    have hbij_a : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) x.1) :=
      (((hnode.2.2 j).2.2.2 b).2 x.1 (hU_wide x.2)).2.2.1
    have hbij_b : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
        (modelChart hg hp a).symm (modelChart hg hp a (g.c.cyl p j b x.1))) :=
      modelChart_symm_bijective_mfderiv hg hp a (hpcore_sub hy₀)
    have heq_pt : g.c.cyl p j b x.1 =
        (modelChart hg hp a).symm (modelChart hg hp a (g.c.cyl p j b x.1)) :=
      ((modelChart hg hp a).left_inv hsrc).symm
    obtain ⟨W, V, Φ, Ψ, hxW, hWU, hVp, _, hT, hagree, _⟩ := build_transition (g := g)
      hU_tube_open hx_ut (hcyl_sm.mono inter_subset_left) hbij_a
      (hpcore_open a) hy₀ ((modelChart_contMDiffOn_symm hg hp a).mono hpcore_sub) hbij_b heq_pt
    exact ⟨a, W, V, Φ, Ψ, hxW, hWU, hVp, hT, hagree⟩
  choose a W V Φ Ψ hxW hWU hVp hT hagree using hloc
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover (fun x : closure U => W x) (fun x => (hT x).1)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hxW ⟨z, hz⟩⟩)
  let M : t → PlaneCoord → Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
    fun x y => LinearMap.toMatrix'
      ((g.nodeFrame j).toLinearMap.comp
        ((g.tube.pt (g.u p ((g.D.norm p).ν ((modelChart hg hp (a x.1)).symm (Φ x.1 y))))
          (g.node j)).toLinearMap.comp
          (modelSrcTriv hg hp (a x.1) ((modelChart hg hp (a x.1)).symm (Φ x.1 y))).symm.toLinearMap))
  have hM_sm : ∀ (x : t) (r : ℕ),
      ContDiffOn ℝ r (fun y i i' => M x y i i') (W x.1) := by
    intro x r
    have hΦ_inf : ContDiffOn ℝ ∞ (Φ x.1) (W x.1) := (hT x.1).2.2.2.2.2.2.1
    have hΦ_tgt : MapsTo (Φ x.1) (W x.1) (modelChart hg hp (a x.1)).target :=
      fun y hy => (A.S.relCompact_core (a x.1)).2 (subset_closure (hVp x.1 ((hT x.1).2.2.1 hy)).1)
    have hcol : ∀ c : G.UnitFrame (I := I),
        ContDiffOn ℝ ∞ (fun y => fun i => M x y i c) (W x.1) := by
      intro c
      let v : G.UnitFrame (I := I) → ℝ := Pi.single c 1
      have hs : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
          (fun y => (⟨g.u p ((g.D.norm p).ν ((modelChart hg hp (a x.1)).symm (Φ x.1 y))),
            (modelSrcTriv hg hp (a x.1) ((modelChart hg hp (a x.1)).symm (Φ x.1 y))).symm v⟩ : I.TX))
          (W x.1) :=
        (contMDiffOn_srcTriv_symm hg hp (a x.1) v).comp hΦ_inf.contMDiffOn hΦ_tgt
      have hpair : ContMDiffOn 𝓘(ℝ, PlaneCoord) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
          (fun y => ((⟨g.u p ((g.D.norm p).ν ((modelChart hg hp (a x.1)).symm (Φ x.1 y))),
            (modelSrcTriv hg hp (a x.1) ((modelChart hg hp (a x.1)).symm (Φ x.1 y))).symm v⟩ : I.TX),
            g.node j)) (W x.1) :=
        hs.prod_mk contMDiffOn_const
      have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
          (fun y => (⟨g.node j, g.tube.pt
            (g.u p ((g.D.norm p).ν ((modelChart hg hp (a x.1)).symm (Φ x.1 y)))) (g.node j)
            ((modelSrcTriv hg hp (a x.1) ((modelChart hg hp (a x.1)).symm (Φ x.1 y))).symm v)⟩ : I.TX))
          (W x.1) :=
        htube.2.2.2.2.1.comp hpair (fun y hy => by
          show (g.u p ((g.D.norm p).ν ((modelChart hg hp (a x.1)).symm (Φ x.1 y))), g.node j) ∈
            g.tube.target
          rw [← hagree x.1 y hy]
          exact (hWU x.1 hy).2)
      let tr := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V) : I.X → Type _) (g.node j)
      have hx0 : g.node j ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g.node j)
      let L : I.V ≃L[ℝ] I.V := tr.continuousLinearEquivAt ℝ (g.node j) hx0
      have htr : ContDiffOn ℝ ∞ (fun y => L (g.tube.pt
          (g.u p ((g.D.norm p).ν ((modelChart hg hp (a x.1)).symm (Φ x.1 y)))) (g.node j)
          ((modelSrcTriv hg hp (a x.1) ((modelChart hg hp (a x.1)).symm (Φ x.1 y))).symm v)))
          (W x.1) := by
        simpa [L, tr] using contDiffOn_triv (g.node j) hcomp (fun _ _ => hx0)
      haveI : FiniteDimensional ℝ I.V := Module.Finite.equiv (g.nodeFrame j).symm
      haveI : T2Space I.V := ⟨fun x y hxy => by
        refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
          Metric.isOpen_ball, Metric.isOpen_ball,
          Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
          Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
          Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
        have := dist_triangle x z y
        rw [Metric.mem_ball, dist_comm] at hzx
        rw [Metric.mem_ball] at hzy
        linarith⟩
      let nfCLM : I.V →L[ℝ] (G.UnitFrame (I := I) → ℝ) :=
        ⟨(g.nodeFrame j : I.V →ₗ[ℝ] _), LinearMap.continuous_of_finiteDimensional _⟩
      have hlin := (nfCLM.comp L.symm.toContinuousLinearMap).contDiff.comp_contDiffOn htr
      refine hlin.congr fun y _ => ?_
      funext i
      simp only [M, nfCLM, LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        Function.comp_apply, v]
      have hsingle : (fun j' : G.UnitFrame (I := I) => if j' = c then (1 : ℝ) else 0) =
          Pi.single c 1 := by
        ext j'; simp [Pi.single_apply, eq_comm]
      rw [hsingle]
    have hinf : ContDiffOn ℝ ∞ (fun y i i' => M x y i i') (W x.1) :=
      contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun c =>
        (contDiffOn_pi.mp (hcol c)) i
    exact hinf.of_le (by exact_mod_cast le_top)
  have hcov : closure U ⊆ ⋃ x : t, W x.1 := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht hz)
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hzx⟩
  obtain ⟨C₀, hC₀, htr⟩ := transport (ι := G.UnitFrame (I := I)) (κ := t) g.D.k U hU hUc
    (fun x => W x.1) (fun x => (hT x.1).1) hcov
    (fun x => Φ x.1) (fun x r => (hT x.1).2.2.2.2.2.2.1.of_le (by exact_mod_cast le_top))
    (fun x => hasSmoothChartInverse_of_transition (hT x.1))
    (fun x => A.dummyData.puncturedCore (a x.1)) (fun x => hpcore_open (a x.1))
    (fun x y hy => hVp x.1 ((hT x.1).2.2.1 hy)) M hM_sm
  refine ⟨C₀ * (Fintype.card t : ℝ), mul_nonneg hC₀ (Nat.cast_nonneg _), fun ξ => ?_⟩
  have hsob_all := srcMap_isChartSobolevVec_puncturedCore w hg hp hsp ξ
  have hmul : ∀ x : t, ∀ᵐ y ∂volume.restrict (W x.1),
      g.neckField p (w.fld p ξ.1) j b y = (M x y).mulVec ((A.srcMap w ξ).1 (a x.1) (Φ x.1 y)) := by
    intro x
    filter_upwards [ae_restrict_mem (hT x.1).1.measurableSet] with y hy
    change g.neckField p (w.fld p ξ.1) j b y =
      Matrix.toLin' (M x y) ((A.srcMap w ξ).1 (a x.1) (Φ x.1 y))
    simp only [M, Matrix.toLin'_toMatrix', LinearMap.comp_apply, LinearEquiv.coe_coe,
      G.neckField, G.anchored, Cover.endPt]
    change g.nodeFrame j (g.tube.pt (g.u p ((g.D.norm p).ν (g.c.cyl p j b y))) (g.node j)
        (w.fld p ξ.1 ((g.D.norm p).ν (g.c.cyl p j b y)))) =
      g.nodeFrame j (g.tube.pt (g.u p ((g.D.norm p).ν ((modelChart hg hp (a x.1)).symm (Φ x.1 y))))
        (g.node j)
        ((modelSrcTriv hg hp (a x.1) ((modelChart hg hp (a x.1)).symm (Φ x.1 y))).symm
          ((modelSrcTriv hg hp (a x.1) ((modelChart hg hp (a x.1)).symm (Φ x.1 y)))
            (w.fld p ξ.1 ((g.D.norm p).ν ((modelChart hg hp (a x.1)).symm (Φ x.1 y)))))))
    rw [LinearEquiv.symm_apply_apply, hagree x.1 y hy]
  obtain ⟨hsob_U, hbd_U⟩ := htr (fun x => (A.srcMap w ξ).1 (a x.1)) (fun x => hsob_all (a x.1))
    (g.neckField p (w.fld p ξ.1) j b) hmul
  refine ⟨hsob_U, hbd_U.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₀
  have hsingle : ∀ x : t, chartSobolevNormVec (A.dummyData.puncturedCore (a x.1)) g.D.k 2
      ((A.srcMap w ξ).1 (a x.1)) ≤ A.dummyData.puncturedSobolevNorm g.D.k 2 (A.srcMap w ξ).1 :=
    fun x => Finset.single_le_sum
      (f := fun c : ModelChart g p =>
        chartSobolevNormVec (A.dummyData.puncturedCore c) g.D.k 2 ((A.srcMap w ξ).1 c))
      (fun _ _ => cnorm_nonneg _ _ _) (Finset.mem_univ (a x.1))
  calc ∑ x : t, chartSobolevNormVec (A.dummyData.puncturedCore (a x.1)) g.D.k 2
        ((A.srcMap w ξ).1 (a x.1))
      ≤ ∑ _x : t, A.dummyData.puncturedSobolevNorm g.D.k 2 (A.srcMap w ξ).1 :=
        Finset.sum_le_sum fun x _ => hsingle x
    _ = (Fintype.card t : ℝ) * A.dummyData.puncturedSobolevNorm g.D.k 2 (A.srcMap w ξ).1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower
