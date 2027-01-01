import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target.EndWeighted
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Basic

/-! Uniqueness of weighted finite-energy `(0,1)`-forms realizing a Sobolev section `η : Ysp`,
and uniform quadratic energy bound via the Closed Graph Theorem on `TargetFiberSpaces`. -/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.InclusionsParts
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd
  (contMDiff_norm_real contMDiff_norm_symm_real)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator
  (contMDiff_totalSpace_mk)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {I : Context} {g : G I} {p : g.D.P}

/-- Local chart expression of a `(0,1)`-form `h : g.Form p` in the bundle chart `a : B.A`. -/
def chartExpr (B : BundleData I g p) (h : g.Form p) (a : B.A) (y : PlaneCoord) : I.R :=
  (B.e a ((B.bundle.S.chart a).symm y)).symm
    (h (toRiem g p ((B.bundle.S.chart a).symm y)) (chartDir0 B a y))

/-- The regular locus inside `B.bundle.S.core a`. -/
def U_reg (B : BundleData I g p) (a : B.A) : Set PlaneCoord :=
  {y ∈ B.bundle.S.core a |
    ((g.D.norm p).ν (toRiem g p ((B.bundle.S.chart a).symm y))).val ∈ g.D.reg}

/-- The singular points inside `B.bundle.S.core a` form a finite set. -/
lemma core_diff_U_reg_finite (hg : g.Good) (hp : p ∈ g.D.Ω) (B : BundleData I g p) (a : B.A) :
    (B.bundle.S.core a \ U_reg B a).Finite := by
  have hfin := finite_singular_riem hg hp
  have hinj : Set.InjOn (fun y => toRiem g p ((B.bundle.S.chart a).symm y))
      (B.bundle.S.core a \ U_reg B a) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 : y₁ ∈ (B.bundle.S.chart a).target :=
      (B.bundle.S.relCompact_core a).2 (subset_closure hy₁.1)
    have h2 : y₂ ∈ (B.bundle.S.chart a).target :=
      (B.bundle.S.relCompact_core a).2 (subset_closure hy₂.1)
    have hz : (B.bundle.S.chart a).symm y₁ = (B.bundle.S.chart a).symm y₂ :=
      (g.D.S.P.norm (g.D.base p)).injective heq
    have := congrArg (B.bundle.S.chart a) hz
    rwa [(B.bundle.S.chart a).right_inv h1, (B.bundle.S.chart a).right_inv h2] at this
  refine Set.Finite.of_finite_image (hfin.subset ?_) hinj
  rintro _ ⟨y, hy, rfl⟩
  exact fun hreg => hy.2 ⟨hy.1, hreg⟩

lemma isOpen_U_reg (hg : g.Good) (hp : p ∈ g.D.Ω) (B : BundleData I g p) (a : B.A) :
    IsOpen (U_reg B a) := by
  have hfin := core_diff_U_reg_finite hg hp B a
  have heq : U_reg B a = B.bundle.S.core a \ (B.bundle.S.core a \ U_reg B a) := by
    ext y; simp [U_reg]
  rw [heq]
  exact (B.bundle.S.isOpen_core a).sdiff hfin.isClosed

lemma ae_mem_U_reg (hg : g.Good) (hp : p ∈ g.D.Ω) (B : BundleData I g p) (a : B.A) :
    ∀ᵐ y ∂(volume.restrict (B.bundle.S.core a)), y ∈ U_reg B a := by
  have h0 : volume (B.bundle.S.core a \ U_reg B a) = 0 :=
    (core_diff_U_reg_finite hg hp B a).measure_zero volume
  have h0' : volume.restrict (B.bundle.S.core a) (B.bundle.S.core a \ U_reg B a) = 0 := by
    rw [Measure.restrict_apply' (B.bundle.S.isOpen_core a).measurableSet]
    exact measure_mono_null inter_subset_left h0
  have hnb : ∀ᵐ y ∂(volume.restrict (B.bundle.S.core a)), y ∉ B.bundle.S.core a \ U_reg B a :=
    ae_iff.mpr (by simpa only [Classical.not_not] using h0')
  filter_upwards [ae_restrict_mem (B.bundle.S.isOpen_core a).measurableSet, hnb] with y hya hnot
  by_contra hnu
  exact hnot ⟨hya, hnu⟩

/-- Pullback of a `(0,1)`-form `h` on a patch `b : Patch g`. -/
def patchForm (g : G I) (p : g.D.P) (h : g.Form p) :
    Patch g → PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ
  | .inl i => g.coreForm p h i
  | .inr (j, side) => g.neckForm p h j side

/-- Basic smoothness and immersion data of `lift g p b` and `frame g p b` on `inner g p b`. -/
private lemma patch_geom_data (hg : g.Good) (hp : p ∈ g.D.Ω) (b : Patch g) :
    IsOpen (inner g p b) ∧
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (lift g p b) (inner g p b) ∧
    (∀ z ∈ inner g p b, ((g.D.norm p).ν (lift g p b z)).val ∈ g.D.reg) ∧
    (∀ z ∈ inner g p b, Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (lift g p b) z)) ∧
    (letI := I.J.ac.manifold;
      ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
        (fun t : PlaneCoord × I.R =>
          (⟨g.u p ((g.D.norm p).ν (lift g p b t.1)), (frame g p b t.1).symm t.2⟩ : I.TX))
        (inner g p b ×ˢ univ)) := by
  letI := I.J.ac.manifold
  cases b with
  | inl i =>
    have hsub : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
    have hca := (hg.2.1.2 p hp).2.2.2.1 i
    refine ⟨Metric.isOpen_ball, hca.1.mono hsub, fun z hz => (hca.2 z (hsub hz)).1,
      fun z hz => (hca.2 z (hsub hz)).2, ?_⟩
    have hpre := hg.2.2.2.2.1.2.1 i
    have hueq := (hg.2.2.2.2.1.2.2 p hp).2.1 i
    refine (hpre.mono (prod_mono hsub Subset.rfl)).congr fun t ht => ?_
    exact Bundle.TotalSpace.ext (hueq t.1 (hsub ht.1)) (HEq.rfl)
  | inr jb =>
    rcases jb with ⟨j, side⟩
    have hopen : IsOpen (inner g p (.inr (j, side))) := by
      unfold AtlasFamilyFibresPieces.inner
      dsimp only
      have h1 : IsOpen {y : PlaneCoord | p.1 j = 0 ∨ side = true} :=
        if h : p.1 j = 0 ∨ side = true then by simp [h] else by simp [h]
      have h2 : IsOpen {y : PlaneCoord | (0 : ℝ) < y 1} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      have h3 : IsOpen {y : PlaneCoord | p.1 j = 0 ∨ y 1 < 6 * length (p.1 j)} :=
        if h : p.1 j = 0 then by simp [h]
        else by
          simp only [h, false_or]
          exact isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const
      exact h1.inter (h2.inter h3)
    have hvalid : inner g p (.inr (j, side)) ⊆ {y : PlaneCoord | valid (p.1 j) (y 1)} := by
      intro y hy
      rcases hy with ⟨_, hy0, hy1⟩
      change 0 ≤ y 1 ∧ (p.1 j = 0 ∨ y 1 ≤ 6 * length (p.1 j))
      exact ⟨le_of_lt hy0, hy1.imp id le_of_lt⟩
    have hwide : inner g p (.inr (j, side)) ⊆ wide (p.1 j) :=
      fun y hy => valid_mem_wide_local (hvalid hy)
    have hna := (hg.2.2.1.2 p hp).2.2 j
    have hcyl := hna.2.2.2 side
    have hcyl_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j side) (wide (p.1 j)) :=
      hcyl.1
    have hcyl_reg : ∀ y ∈ wide (p.1 j), ((g.D.norm p).ν (g.c.cyl p j side y)).val ∈ g.D.reg :=
      fun y hy => (hcyl.2 y hy).2.1
    have hcyl_bij : ∀ y ∈ wide (p.1 j),
        Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j side) y) :=
      fun y hy => (hcyl.2 y hy).2.2.1
    refine ⟨hopen, hcyl_sm.mono hwide, fun z hz => hcyl_reg z (hwide hz),
      fun z hz => hcyl_bij z (hwide hz), ?_⟩
    -- Smoothness of the parallel-transported node frame on `inner`
    have hUs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun z => g.u p ((g.D.norm p).ν z)) :=
      (hg.2.2.2.2.1.2.2 p hp).1
    have hpre_j := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 side
    have hpair_mem : ∀ y ∈ inner g p (.inr (j, side)),
        (g.node j, g.u p (g.c.endPt p j side y)) ∈ g.tube.target := by
      intro y hy
      have hsrc := (hpre_j y (hvalid hy)).2.1
      have hexp := (hpre_j y (hvalid hy)).1
      have hm := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat p j side (y 1, y 0)⟩ hsrc).1
      rwa [← hexp] at hm
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
        (fun t : PlaneCoord × I.R =>
          ((⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX),
            g.u p ((g.D.norm p).ν (g.c.cyl p j side t.1))))
        (inner g p (.inr (j, side)) ×ˢ univ) := by
      refine ContMDiffOn.prod_mk ?_ ?_
      · have hlin : ContDiff ℝ ∞ (fun t : PlaneCoord × I.R => (g.nodeFrame j).symm t.2) :=
          (LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap).contDiff.comp
            contDiff_snd
        exact ((contMDiff_totalSpace_mk (I := I) (g.node j)).comp hlin.contMDiff).contMDiffOn
      · exact (hUs.comp_contMDiffOn (hcyl_sm.mono hwide)).comp
          contDiffOn_fst.contMDiffOn (fun t ht => ht.1)
    have hpt := hg.2.2.2.1.2.2.2.2.1.comp h1 fun t ht => hpair_mem t.1 ht.1
    refine hpt.congr fun t ht => ?_
    have hsymm : (frame g p (.inr (j, side)) t.1).symm t.2 =
        g.tube.pt (g.node j) (g.u p (g.c.endPt p j side t.1)) ((g.nodeFrame j).symm t.2) := by
      have hinv := ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (hpair_mem t.1 ht.1)).2.2.2
        ((g.nodeFrame j).symm t.2)).1
      apply (frame g p (.inr (j, side)) t.1).injective
      simp only [LinearEquiv.apply_symm_apply, frame, LinearEquiv.trans_apply, hinv]
    simp only [Function.comp_apply, hsymm]
    rfl

/-- Local matrix expression of `chartExpr B h a` in terms of a covering `Patch g` around any
regular point `y₀ ∈ U_reg B a`, with uniform matrix and Jacobian bounds on the shrunken chart. -/
lemma local_patch_expr (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hcover_reg : ∀ x : g.D.Riem p, ((g.D.norm p).ν x).val ∈ g.D.reg →
      ∃ b : Patch g, ∃ z ∈ inner g p b, lift g p b z = x)
    (B : BundleData I g p) (a : B.A) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ U_reg B a) :
    ∃ (b : Patch g) (W V : Set PlaneCoord) (Φ Ψ : PlaneCoord → PlaneCoord)
      (M : PlaneCoord → Matrix (G.UnitFrame (I := I)) (Fin 2 × G.UnitFrame (I := I)) ℝ)
      (C_M C_J : ℝ),
      IsOpen W ∧ IsOpen V ∧ y₀ ∈ W ∧ W ⊆ U_reg B a ∧ V ⊆ inner g p b ∧
      MapsTo Φ W V ∧ MapsTo Ψ V W ∧ LeftInvOn Ψ Φ W ∧ LeftInvOn Φ Ψ V ∧
      ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ V ∧
      ContinuousOn (fun y i j => M y i j) W ∧ 0 ≤ C_M ∧ (∀ y ∈ W, ∀ i j, |M y i j| ≤ C_M) ∧
      0 ≤ C_J ∧ (∀ z ∈ V, |(fderiv ℝ Ψ z).det| ≤ C_J) ∧
      (∀ j side, b = .inr (j, side) → ∃ t₀ : ℝ, ∀ z ∈ V, |z 0 - t₀| < 1 / 4) ∧
      ∀ (h : g.Form p), (∀ q, ∃ l : ℂ →ₗ[ℝ] I.V, h q = ⇑l) →
        ∀ y ∈ W, chartExpr B h a y = (M y).mulVec (patchForm g p h b (Φ y)) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  set n := g.D.S.P.norm (g.D.base p)
  set x₀ : g.D.Riem p := toRiem g p ((B.bundle.S.chart a).symm y₀)
  obtain ⟨b, z₀, hz₀_in, hz₀_eq⟩ := hcover_reg x₀ hy₀.2
  obtain ⟨hinner_open, hlift_sm, hlift_reg, hlift_bij, hframe_sm⟩ := patch_geom_data hg hp b
  -- Map `Ψ : inner g p b → PlaneCoord` given by `chart a ∘ n.symm ∘ lift g p b`
  set Ψ : PlaneCoord → PlaneCoord := fun z => B.bundle.S.chart a (n.symm (lift g p b z))
  have hns_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞
      (fun z => n.symm (lift g p b z)) (inner g p b) :=
    (contMDiff_norm_symm_real (g.D.base p)).comp_contMDiffOn hlift_sm
  have hy₀_tgt : y₀ ∈ (B.bundle.S.chart a).target :=
    (B.bundle.S.relCompact_core a).2 (subset_closure hy₀.1)
  have hz₀_src : n.symm (lift g p b z₀) ∈ (B.bundle.S.chart a).source := by
    rw [hz₀_eq]
    change n.symm (n ((B.bundle.S.chart a).symm y₀)) ∈ (B.bundle.S.chart a).source
    rw [n.symm_apply_apply]
    exact (B.bundle.S.chart a).map_target hy₀_tgt
  have hΨ_z₀ : Ψ z₀ = y₀ := by
    change B.bundle.S.chart a (n.symm (lift g p b z₀)) = y₀
    rw [hz₀_eq]
    change B.bundle.S.chart a (n.symm (n ((B.bundle.S.chart a).symm y₀))) = y₀
    rw [n.symm_apply_apply]
    exact (B.bundle.S.chart a).right_inv hy₀_tgt
  set U₁ : Set PlaneCoord :=
    inner g p b ∩ (fun z => n.symm (lift g p b z)) ⁻¹' (B.bundle.S.chart a).source
  have hU₁_open : IsOpen U₁ :=
    hns_sm.continuousOn.isOpen_inter_preimage hinner_open (B.chart_holo a).1
  have hz₀_U₁ : z₀ ∈ U₁ := ⟨hz₀_in, hz₀_src⟩
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ U₁ :=
    ((chart_contMDiffOn B a).comp (hns_sm.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  have hΨ_bij : ∀ z ∈ U₁, Function.Bijective (fderiv ℝ Ψ z) := by
    intro z hz
    have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (lift g p b) z :=
      (hlift_sm.contMDiffAt (hinner_open.mem_nhds hz.1)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n.symm (lift g p b z) :=
      (contMDiff_norm_symm_real (g.D.base p)).mdifferentiable (by simp) (lift g p b z)
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.bundle.S.chart a)
        (n.symm (lift g p b z)) :=
      ((chart_contMDiffOn B a).contMDiffAt ((B.chart_holo a).1.mem_nhds hz.2)).mdifferentiableAt
        (by simp)
    have hcomp : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Ψ z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.bundle.S.chart a) (n.symm (lift g p b z))).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n.symm (lift g p b z)).comp
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (lift g p b) z)) := by
      have h21 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (n.symm ∘ lift g p b) z :=
        h2.comp z h1
      rw [show Ψ = B.bundle.S.chart a ∘ (n.symm ∘ lift g p b) from rfl,
        mfderiv_comp z h3 h21, mfderiv_comp z h2 h1]; rfl
    rw [← mfderiv_eq_fderiv, hcomp]
    exact (chart_mfderiv_bijective B a hz.2).comp
      ((norm_symm_mfderiv_bijective (lift g p b z)).comp (hlift_bij z hz.1))
  set U₂ : Set PlaneCoord := U₁ ∩ Ψ ⁻¹' U_reg B a
  have hU₂_open : IsOpen U₂ :=
    hΨ_cd.continuousOn.isOpen_inter_preimage hU₁_open (isOpen_U_reg hg hp B a)
  have hz₀_U₂ : z₀ ∈ U₂ := ⟨hz₀_U₁, by rwa [mem_preimage, hΨ_z₀]⟩
  obtain ⟨V₀, W₀, Φ, hV₀_open, hW₀_open, hz₀_V₀, hV₀_U₂, hΦ_cd_nat, hΨ_maps₀, hΦ_maps₀,
    hΦΨ₀, hΨΦ₀⟩ :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.local_inverse hU₂_open
      (fun deg => (contDiffOn_infty.mp (hΨ_cd.mono inter_subset_left)) deg)
      (fun z hz => hΨ_bij z hz.1) hz₀_U₂
  have hΦ_cd₀ : ContDiffOn ℝ ∞ Φ W₀ := contDiffOn_infty.mpr hΦ_cd_nat
  have hV₀_U₁ : V₀ ⊆ U₁ := hV₀_U₂.trans inter_subset_left
  have hV₀_in : V₀ ⊆ inner g p b := hV₀_U₁.trans inter_subset_left
  have hW₀_reg : W₀ ⊆ U_reg B a := fun y hy => by
    have h1 : Φ y ∈ U₂ := hV₀_U₂ (hΦ_maps₀ hy)
    have h2 : Ψ (Φ y) ∈ U_reg B a := h1.2
    rwa [hΨΦ₀ y hy] at h2
  have hy₀_W₀ : y₀ ∈ W₀ := by rw [← hΨ_z₀]; exact hΨ_maps₀ hz₀_V₀
  have hΦ_y₀ : Φ y₀ = z₀ := by rw [← hΨ_z₀]; exact hΦΨ₀ z₀ hz₀_V₀
  -- Smooth frame change matrix `N : V₀ → Matrix` from `B.e a` to `frame g p b`
  let N : PlaneCoord → Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
    fun z i j => frame g p b z (B.e a ((B.bundle.S.chart a).symm (Ψ z)) (Pi.single j 1)) i
  have hN_cd : ∀ i j, ContDiffOn ℝ ∞ (fun z => N z i j) V₀ := by
    intro i j
    have hσ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun z => (⟨g.u p ((g.D.norm p).ν (lift g p b z)),
          B.e a ((B.bundle.S.chart a).symm (Ψ z)) (Pi.single j 1)⟩ : I.TX)) V₀ := by
      have hcomp := (B.e_smooth a (Pi.single j 1)).comp (hns_sm.mono hV₀_in)
        (fun z hz => (hV₀_U₁ hz).2)
      refine hcomp.congr fun z hz => ?_
      have hleft : (B.bundle.S.chart a).symm (Ψ z) = n.symm (lift g p b z) :=
        (B.bundle.S.chart a).left_inv (hV₀_U₁ hz).2
      have hpt : fibMap g p ((fibCurve g p).ν (n.symm (lift g p b z))) =
          g.u p ((g.D.norm p).ν (lift g p b z)) := by
        rw [fibMap_eq_u_norm_nu, toRiem, n.apply_symm_apply]
      exact Bundle.TotalSpace.ext hpt.symm
        (heq_of_eq (congrArg (fun q => B.e a q (Pi.single j 1)) hleft))
    have hfr_V₀ := hframe_sm.mono (prod_mono hV₀_in Subset.rfl)
    exact contDiffOn_pi.1 (frame_read_smooth hV₀_open hfr_V₀ hσ) i
  have hN_det_ne : ∀ z ∈ V₀, (N z).det ≠ 0 := by
    intro z _
    let L : I.R ≃ₗ[ℝ] I.R := (B.e a ((B.bundle.S.chart a).symm (Ψ z))).toLinearEquiv.trans
      (frame g p b z)
    have hNL : ∀ v : I.R, (N z).mulVec v = L v := by
      intro v
      ext i
      have hv : v = ∑ j : G.UnitFrame (I := I), v j • (Pi.single j (1 : ℝ) : I.R) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, _root_.map_smul, Pi.smul_apply,
        smul_eq_mul, N, L, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    let M' : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
      fun i j => L.symm (Pi.single j (1 : ℝ) : I.R) i
    have hmul : (N z) * M' = 1 := by
      ext i j
      change (N z).mulVec (L.symm (Pi.single j (1 : ℝ) : I.R)) i = (1 : Matrix _ _ ℝ) i j
      rw [hNL, L.apply_symm_apply, Pi.single_apply, Matrix.one_apply]
    have hdet_mul : (N z).det * M'.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet_mul
  have hNinv_cont : ∀ i j, ContinuousOn (fun z => (N z)⁻¹ i j) V₀ := by
    intro i j
    have hdet_cont : ContinuousOn (fun z => (N z).det) V₀ := by
      simp_rw [Matrix.det_apply]
      refine continuousOn_finset_sum _ fun σ _ => continuousOn_const.smul ?_
      exact continuousOn_finset_prod _ fun k _ => (hN_cd (σ k) k).continuousOn
    have hadj_cont : ContinuousOn (fun z => (N z).adjugate i j) V₀ := by
      simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine continuousOn_finset_sum _ fun σ _ => continuousOn_const.smul ?_
      refine continuousOn_finset_prod _ fun k _ => ?_
      by_cases hk : σ k = j
      · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
        exact continuousOn_const
      · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
        exact (hN_cd (σ k) k).continuousOn
    have heq : EqOn (fun z => (N z)⁻¹ i j) (fun z => (N z).det⁻¹ * (N z).adjugate i j) V₀ := by
      intro z _
      dsimp only
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact ((hdet_cont.inv₀ hN_det_ne).mul hadj_cont).congr heq
  -- Matrix `M : W₀ → Matrix`
  let M : PlaneCoord → Matrix (G.UnitFrame (I := I)) (Fin 2 × G.UnitFrame (I := I)) ℝ :=
    fun y i l => (fderiv ℝ Φ y (planeDir 0)) l.1 * (N (Φ y))⁻¹ i l.2
  have hM_cont₀ : ContinuousOn (fun y i l => M y i l) W₀ := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun l => ?_
    have hdf : ContinuousOn (fun y => (fderiv ℝ Φ y (planeDir 0)) l.1) W₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) l.1).continuous.comp_continuousOn
        ((hΦ_cd₀.fderiv_of_isOpen hW₀_open (show (0 : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) by simp)).continuousOn.clm_apply
          continuousOn_const)
    exact hdf.mul ((hNinv_cont i l.2).comp hΦ_cd₀.continuousOn hΦ_maps₀)
  -- Shrink `W₀` to a ball `W = ball y₀ ε` with `closedBall y₀ ε ⊆ W₀` and `Φ '' closedBall ⊆ ball z₀ (1/4)`
  have hball_nhds : W₀ ∩ Φ ⁻¹' Metric.ball z₀ (1 / 4) ∈ 𝓝 y₀ := by
    have hopen_inter : IsOpen (W₀ ∩ Φ ⁻¹' Metric.ball z₀ (1 / 4)) :=
      hΦ_cd₀.continuousOn.isOpen_inter_preimage hW₀_open Metric.isOpen_ball
    exact hopen_inter.mem_nhds ⟨hy₀_W₀, by rw [mem_preimage, hΦ_y₀]; exact Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.mp hball_nhds
  set ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := by positivity
  have hcl_sub : Metric.closedBall y₀ ε ⊆ W₀ ∩ Φ ⁻¹' Metric.ball z₀ (1 / 4) :=
    (Metric.closedBall_subset_ball (half_lt_self hε₀_pos)).trans hε₀_sub
  have hcl_W₀ : Metric.closedBall y₀ ε ⊆ W₀ := hcl_sub.trans inter_subset_left
  set W : Set PlaneCoord := Metric.ball y₀ ε
  set V : Set PlaneCoord := Φ '' W
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hy₀_W : y₀ ∈ W := Metric.mem_ball_self hε_pos
  have hW_cl : W ⊆ Metric.closedBall y₀ ε := Metric.ball_subset_closedBall
  have hW_W₀ : W ⊆ W₀ := hW_cl.trans hcl_W₀
  have hV_eq : V = V₀ ∩ Ψ ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨y, hyW, rfl⟩
      exact ⟨hΦ_maps₀ (hW_W₀ hyW), by rwa [mem_preimage, hΨΦ₀ y (hW_W₀ hyW)]⟩
    · rintro ⟨hzV₀, hzW⟩
      exact ⟨Ψ z, hzW, hΦΨ₀ z hzV₀⟩
  have hV_open : IsOpen V := by
    rw [hV_eq]
    exact (hΨ_cd.mono hV₀_U₁).continuousOn.isOpen_inter_preimage hV₀_open hW_open
  have hV_V₀ : V ⊆ V₀ := by rw [hV_eq]; exact inter_subset_left
  -- Uniform bounds on `M` and `|(fderiv ℝ Ψ).det|` from compactness of `closedBall y₀ ε`
  have hcomp_cl : IsCompact (Metric.closedBall y₀ ε) := isCompact_closedBall y₀ ε
  have hne_cl : (Metric.closedBall y₀ ε).Nonempty := ⟨y₀, Metric.mem_closedBall_self hε_pos.le⟩
  have hM_bd_ex : ∃ C_M : ℝ, 0 ≤ C_M ∧ ∀ y ∈ Metric.closedBall y₀ ε, ∀ i l, |M y i l| ≤ C_M := by
    have hcont_sum : ContinuousOn (fun y => ∑ i, ∑ l, |M y i l|) (Metric.closedBall y₀ ε) :=
      continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun l _ =>
        (continuousOn_pi.1 (continuousOn_pi.1 (hM_cont₀.mono hcl_W₀) i) l).abs
    obtain ⟨ym, _, hym⟩ := hcomp_cl.exists_isMaxOn hne_cl hcont_sum
    refine ⟨∑ i, ∑ l, |M ym i l|, Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _, fun y hy i l => ?_⟩
    calc |M y i l| ≤ ∑ l', |M y i l'| :=
          Finset.single_le_sum (f := fun l' => |M y i l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
      _ ≤ ∑ i', ∑ l', |M y i' l'| :=
          Finset.single_le_sum (f := fun i' => ∑ l', |M y i' l'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ ∑ i', ∑ l', |M ym i' l'| := hym hy
  obtain ⟨C_M, hC_M, hM_bd⟩ := hM_bd_ex
  have hJ_bd_ex : ∃ C_J : ℝ, 0 ≤ C_J ∧ ∀ y ∈ Metric.closedBall y₀ ε,
      |(fderiv ℝ Ψ (Φ y)).det| ≤ C_J := by
    have hdf_Ψ : ContinuousOn (fun z => |(fderiv ℝ Ψ z).det|) V₀ := by
      have h1 : ContinuousOn (fderiv ℝ Ψ) V₀ :=
        ((hΨ_cd.mono hV₀_U₁).fderiv_of_isOpen hV₀_open (show (0 : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) by simp)).continuousOn
      exact (ContinuousLinearMap.continuous_det.comp_continuousOn h1).abs
    have hcomp_det : ContinuousOn (fun y => |(fderiv ℝ Ψ (Φ y)).det|) (Metric.closedBall y₀ ε) :=
      hdf_Ψ.comp (hΦ_cd₀.continuousOn.mono hcl_W₀) (fun y hy => hΦ_maps₀ (hcl_W₀ hy))
    obtain ⟨ym, _, hym⟩ := hcomp_cl.exists_isMaxOn hne_cl hcomp_det
    exact ⟨|(fderiv ℝ Ψ (Φ ym)).det|, abs_nonneg _, fun y hy => hym hy⟩
  obtain ⟨C_J, hC_J, hJ_bd⟩ := hJ_bd_ex
  -- Pointwise matrix identity on `W`
  have hM_eq : ∀ (h : g.Form p), (∀ q, ∃ l : ℂ →ₗ[ℝ] I.V, h q = ⇑l) →
      ∀ y ∈ W, chartExpr B h a y = (M y).mulVec (patchForm g p h b (Φ y)) := by
    intro h hlin y hyW
    have hyW₀ : y ∈ W₀ := hW_W₀ hyW
    have hΦy_V₀ : Φ y ∈ V₀ := hΦ_maps₀ hyW₀
    have hΦy_U₁ : Φ y ∈ U₁ := hV₀_U₁ hΦy_V₀
    have hΦy_in : Φ y ∈ inner g p b := hV₀_in hΦy_V₀
    -- Equality of basepoints `lift g p b (Φ y) = toRiem g p ((chart a).symm y)`
    have hbase : lift g p b (Φ y) = toRiem g p ((B.bundle.S.chart a).symm y) := by
      have h1 : (B.bundle.S.chart a).symm (Ψ (Φ y)) = n.symm (lift g p b (Φ y)) :=
        (B.bundle.S.chart a).left_inv hΦy_U₁.2
      rw [hΨΦ₀ y hyW₀] at h1
      have h2 := congrArg n h1
      rw [n.apply_symm_apply] at h2
      exact h2.symm
    -- Chain rule for `chartDir0 B a y`
    have hdir : chartDir0 B a y =
        (fderiv ℝ Φ y (planeDir 0)) 0 • g.deriv p (lift g p b) (Φ y) (planeDir 0) +
        (fderiv ℝ Φ y (planeDir 0)) 1 • g.deriv p (lift g p b) (Φ y) (planeDir 1) := by
      have hloc_eq : (fun w => toRiem g p ((B.bundle.S.chart a).symm w)) =ᶠ[𝓝 y]
          (lift g p b ∘ Φ) := by
        filter_upwards [hW₀_open.mem_nhds hyW₀] with w hw
        have h1 : (B.bundle.S.chart a).symm (Ψ (Φ w)) = n.symm (lift g p b (Φ w)) :=
          (B.bundle.S.chart a).left_inv (hV₀_U₁ (hΦ_maps₀ hw)).2
        rw [hΨΦ₀ w hw] at h1
        have h2 := congrArg n h1
        rw [n.apply_symm_apply] at h2
        exact h2
      have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Φ y :=
        ((hΦ_cd₀.contDiffAt (hW₀_open.mem_nhds hyW₀)).differentiableAt (by simp)).mdifferentiableAt
      have h2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (lift g p b) (Φ y) :=
        (hlift_sm.contMDiffAt (hinner_open.mem_nhds hΦy_in)).mdifferentiableAt (by simp)
      have hmd : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
          (fun w => toRiem g p ((B.bundle.S.chart a).symm w)) y =
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (lift g p b) (Φ y)).comp
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Φ y) := by
        rw [hloc_eq.mfderiv_eq, mfderiv_comp y h2 h1]
      have heval := DFunLike.congr_fun hmd (planeDir 0)
      simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv] at heval
      change chartDir0 B a y =
        g.deriv p (lift g p b) (Φ y) (fderiv ℝ Φ y (planeDir 0)) at heval
      rw [heval]
      have hv : fderiv ℝ Φ y (planeDir 0) =
          (fderiv ℝ Φ y (planeDir 0)) 0 • planeDir 0 +
          (fderiv ℝ Φ y (planeDir 0)) 1 • planeDir 1 := by
        ext k; fin_cases k <;> simp [planeDir, EuclideanSpace.single_apply]
      conv_lhs => rw [hv]
      dsimp only [G.deriv]
      rw [map_add, _root_.map_smul, _root_.map_smul]
    -- Apply `h` and `N⁻¹`
    obtain ⟨lh, hlh⟩ := hlin (lift g p b (Φ y))
    have hN_apply : ∀ v : I.V,
        (B.e a ((B.bundle.S.chart a).symm y)).symm v =
          (N (Φ y))⁻¹.mulVec (frame g p b (Φ y) v) := by
      intro v
      have hmul : (N (Φ y)).mulVec ((B.e a ((B.bundle.S.chart a).symm y)).symm v) =
          frame g p b (Φ y) v := by
        set w : I.R := (B.e a ((B.bundle.S.chart a).symm y)).symm v
        have hw_eq : B.e a ((B.bundle.S.chart a).symm y) w = v :=
          (B.e a ((B.bundle.S.chart a).symm y)).apply_symm_apply v
        have hw_sum : w = ∑ j : G.UnitFrame (I := I), w j • (Pi.single j (1 : ℝ) : I.R) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        ext i
        conv_rhs => rw [← hw_eq, hw_sum, map_sum, map_sum]
        have hψy : Ψ (Φ y) = y := hΨΦ₀ y hyW₀
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, _root_.map_smul, Pi.smul_apply,
          smul_eq_mul, N]
        exact Finset.sum_congr rfl fun j _ => by rw [hψy]; exact mul_comm _ _
      have hinv := congrArg (Matrix.mulVec (N (Φ y))⁻¹) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hN_det_ne (Φ y) hΦy_V₀)),
        Matrix.one_mulVec] at hinv
      exact hinv
    have hpf_eq : ∀ d : Fin 2, ∀ r : G.UnitFrame (I := I),
        frame g p b (Φ y) (h (lift g p b (Φ y)) (g.deriv p (lift g p b) (Φ y) (planeDir d))) r =
          patchForm g p h b (Φ y) (d, r) := by
      intro d r
      cases b with
      | inl i => rfl
      | inr jb => rcases jb with ⟨j, side⟩; rfl
    change (B.e a ((B.bundle.S.chart a).symm y)).symm
      (h (toRiem g p ((B.bundle.S.chart a).symm y)) (chartDir0 B a y)) = _
    rw [← hbase, hdir, hlh, map_add, _root_.map_smul, _root_.map_smul, ← hlh,
      hN_apply, map_add, _root_.map_smul, _root_.map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, M, hpf_eq, Finset.mul_sum]
    congr 1 <;> (refine Finset.sum_congr rfl fun r _ => ?_; ring)
  refine ⟨b, W, V, Φ, Ψ, M, C_M, C_J, hW_open, hV_open, hy₀_W, hW_W₀.trans hW₀_reg,
    hV_V₀.trans hV₀_in, fun y hy => ⟨y, hy, rfl⟩, fun z hz => by rw [hV_eq] at hz; exact hz.2,
    fun y hy => hΨΦ₀ y (hW_W₀ hy), fun z hz => hΦΨ₀ z (hV_V₀ hz),
    hΦ_cd₀.mono hW_W₀, hΨ_cd.mono (hV_V₀.trans hV₀_U₁), hM_cont₀.mono hW_W₀, hC_M,
    fun y hy => hM_bd y (hW_cl hy), hC_J, fun z hz => ?_, fun j side _ => ?_, hM_eq⟩
  · rcases hz with ⟨y, hyW, rfl⟩
    exact hJ_bd y (hW_cl hyW)
  · refine ⟨z₀ 0, fun z hz => ?_⟩
    rcases hz with ⟨y, hyW, rfl⟩
    have hball : Φ y ∈ Metric.ball z₀ (1 / 4) := (hcl_sub (hW_cl hyW)).2
    rw [Metric.mem_ball, dist_eq_norm] at hball
    have hle : |Φ y 0 - z₀ 0| ≤ ‖Φ y - z₀‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.le_sqrt_of_sq_le ?_
      rw [Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs]
      linarith [sq_nonneg |Φ y 1 - z₀ 1|]
    exact hle.trans_lt hball

/-- Any `(0,1)`-form with finite target energy has continuous chart expressions on `U_reg B a`. -/
lemma continuousOn_chartExpr_of_targetSq (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hcover_reg : ∀ x : g.D.Riem p, ((g.D.norm p).ν x).val ∈ g.D.reg →
      ∃ b : Patch g, ∃ z ∈ inner g p b, lift g p b z = x)
    (B : BundleData I g p) (a : B.A) {h : g.Form p} {r : ℝ} (hh : g.TargetSq p h r) :
    ContinuousOn (chartExpr B h a) (U_reg B a) := by
  intro y₀ hy₀
  obtain ⟨b, W, V, Φ, _, M, _, _, hW_open, _, hy₀_W, _, hV_in, hΦ_maps, _, _, _, hΦ_cd, _,
    hM_cont, _, _, _, _, _, hM_eq⟩ := local_patch_expr hg hp hcover_reg B a hy₀
  have hpf_cont : ContinuousOn (patchForm g p h b) (inner g p b) := by
    rcases hh.2 with ⟨af, bf, haf, hbf, _⟩
    cases b with
    | inl i =>
      exact (haf i).1.mono (Metric.ball_subset_ball (by norm_num))
    | inr jb =>
      rcases jb with ⟨j, side⟩
      have hvalid : inner g p (.inr (j, side)) ⊆ {y : PlaneCoord | valid (p.1 j) (y 1)} := by
        intro y hy
        exact ⟨le_of_lt hy.2.1, hy.2.2.imp id le_of_lt⟩
      have hbj := hbf j
      unfold CylSq at hbj
      dsimp only at hbj
      by_cases ha : p.1 j = 0
      · rw [if_pos ha] at hbj
        rcases hbj with ⟨x, y, hx, hy, _⟩
        cases side
        · exact hy.1.mono hvalid
        · exact hx.1.mono hvalid
      · rw [if_neg ha] at hbj
        rcases hbj with ⟨c, hc⟩
        cases side
        · -- `inner g p (.inr (j, false))` is empty when `p.1 j ≠ 0`
          intro z hz
          exact absurd hz.1 (by simp [ha])
        · exact hc.1.mono hvalid
  have hcont_W : ContinuousOn (chartExpr B h a) W := by
    have hmul_cont : ContinuousOn (fun y => (M y).mulVec (patchForm g p h b (Φ y))) W := by
      refine continuousOn_pi.2 fun i => ?_
      change ContinuousOn (fun y => ∑ l, M y i l * patchForm g p h b (Φ y) l) W
      refine continuousOn_finset_sum _ fun l _ => ?_
      have hMil : ContinuousOn (fun y => M y i l) W :=
        continuousOn_pi.1 (continuousOn_pi.1 hM_cont i) l
      have hpl : ContinuousOn (fun y => patchForm g p h b (Φ y) l) W :=
        (continuous_apply l).comp_continuousOn
          (hpf_cont.comp hΦ_cd.continuousOn (hΦ_maps.mono_right hV_in))
      exact hMil.mul hpl
    exact hmul_cont.congr fun y hy => hM_eq h (fun q => (hh.1 q).1) y hy
  exact (hcont_W.continuousAt (hW_open.mem_nhds hy₀_W)).continuousWithinAt

/-- Uniqueness of a finite-energy `(0,1)`-form realizing a given Sobolev section `η : Ysp`. -/
theorem target_form_unique (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hcover_reg : ∀ x : g.D.Riem p, ((g.D.norm p).ν x).val ∈ g.D.reg →
      ∃ b : Patch g, ∃ z ∈ inner g p b, lift g p b z = x)
    (B : BundleData I g p)
    {Ysp : Type} [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp]
    (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp)
    {η : Ysp} {h h' : g.Form p}
    (hr : FormRealizes B RY η h) (hr' : FormRealizes B RY η h')
    (ht : ∃ r, g.TargetSq p h r) (ht' : ∃ r, g.TargetSq p h' r) :
    h' = h := by
  obtain ⟨r, hh⟩ := ht
  obtain ⟨r', hh'⟩ := ht'
  have hchart_eq : ∀ a : B.A, EqOn (chartExpr B h' a) (chartExpr B h a) (U_reg B a) := by
    intro a
    have hae : chartExpr B h' a =ᵐ[volume.restrict (B.bundle.S.core a)] chartExpr B h a :=
      (hr' a).symm.trans (hr a)
    have hae_reg : chartExpr B h' a =ᵐ[volume.restrict (U_reg B a)] chartExpr B h a :=
      ae_restrict_of_ae_restrict_of_subset (fun _ hy => hy.1) hae
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae_reg (isOpen_U_reg hg hp B a)
      (continuousOn_chartExpr_of_targetSq hg hp hcover_reg B a hh')
      (continuousOn_chartExpr_of_targetSq hg hp hcover_reg B a hh)
  funext q v
  by_cases hreg : ((g.D.norm p).ν q).val ∈ g.D.reg
  · set n := g.D.S.P.norm (g.D.base p)
    set z : (fibCurve g p).N := n.symm q
    obtain ⟨a, hza, hya⟩ := B.bundle.S.core_cover z
    set y : PlaneCoord := B.bundle.S.chart a z
    have hsymm : (B.bundle.S.chart a).symm y = z := (B.bundle.S.chart a).left_inv hza
    have hq_eq : toRiem g p ((B.bundle.S.chart a).symm y) = q := by
      rw [hsymm, toRiem, n.apply_symm_apply]
    have hy_reg : y ∈ U_reg B a := ⟨hya, by rwa [hq_eq]⟩
    have hce := hchart_eq a hy_reg
    simp only [chartExpr, hq_eq] at hce
    have hd0 : h' q (chartDir0 B a y) = h q (chartDir0 B a y) :=
      (B.e a ((B.bundle.S.chart a).symm y)).symm.injective hce
    have hne : chartDir0 B a y ≠ 0 :=
      chartDir0_ne_zero B a ((B.bundle.S.relCompact_core a).2 (subset_closure hya))
    -- Express `v = α • d₀ + β • (I * d₀)` with `α, β : ℝ`
    set d₀ : ℂ := chartDir0 B a y
    set c : ℂ := v / d₀
    have hv_eq : v = c.re • d₀ + c.im • (Complex.I * d₀) := by
      have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
      have hvd : v = c * d₀ := (div_mul_cancel₀ v hne).symm
      rw [hvd, hc, add_mul, mul_assoc]
      simp [Complex.real_smul]
    obtain ⟨l, hl⟩ := (hh.1 q).1
    obtain ⟨l', hl'⟩ := (hh'.1 q).1
    have hI : h' q (Complex.I * d₀) = h q (Complex.I * d₀) := by
      rw [(hh'.1 q).2.2 d₀, (hh.1 q).2.2 d₀, hd0]
    rw [hv_eq, hl', hl, map_add, _root_.map_smul, _root_.map_smul, map_add, _root_.map_smul,
      _root_.map_smul, ← hl', ← hl, hd0, hI]
  · rw [(hh'.1 q).2.1 hreg, (hh.1 q).2.1 hreg]

/-! ### Local `L²` energy bounds and Closed Graph Theorem -/

/-- A continuous periodic function on a cylinder strip is invariant under integer horizontal shifts. -/
private lemma periodic_int_shift {ι : Type} {reg : CylinderRegion}
    {f : PlaneCoord → ι → ℝ} (hcont : ContinuousOn f reg.strip) (hper : IsPeriodicIn reg f)
    (k : ℤ) {z : PlaneCoord} (hz : z ∈ reg.strip) :
    f (z + (k : ℝ) • planeDir 0) = f z := by
  have hshift_mem : ∀ (t : ℝ) (w : PlaneCoord), w ∈ reg.strip →
      w + t • planeDir 0 ∈ reg.strip := by
    intro t w hw
    have h1 : (w + t • planeDir 0) 1 = w 1 := by simp [planeDir]
    cases reg <;> simp only [CylinderRegion.strip, mem_setOf_eq, h1] at hw ⊢ <;> exact hw
  have hstep1 : ∀ w ∈ reg.strip, f (w + planeDir 0) = f w := by
    have hopen := CylinderRegion.isOpen_strip reg
    have hcont1 : ContinuousOn (fun w => f (w + planeDir 0)) reg.strip :=
      hcont.comp (continuous_id.add continuous_const).continuousOn
        (fun w hw => by simpa only [one_smul] using hshift_mem 1 w hw)
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hper hopen hcont1 hcont
  induction k using Int.induction_on with
  | hz => simp
  | hp n ih =>
    have hmem : z + (n : ℝ) • planeDir 0 ∈ reg.strip := hshift_mem (n : ℝ) z hz
    have h1 := hstep1 _ hmem
    have heq : (z + (n : ℝ) • planeDir 0) + planeDir 0 = z + ((n : ℝ) + 1) • planeDir 0 := by
      rw [add_assoc, add_smul, one_smul]
    rw [heq] at h1
    simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using h1.trans ih
  | hn n ih =>
    have hmem : z + (-(n : ℝ) - 1) • planeDir 0 ∈ reg.strip := hshift_mem _ z hz
    have h1 := hstep1 _ hmem
    have heq : (z + (-(n : ℝ) - 1) • planeDir 0) + planeDir 0 = z + (-(n : ℝ)) • planeDir 0 := by
      rw [add_assoc, show (-(n : ℝ) - 1) • planeDir 0 + planeDir 0 =
        ((-(n : ℝ) - 1) + 1) • planeDir 0 by rw [add_smul, one_smul], sub_add_cancel]
    rw [heq] at h1
    have ih' : f (z + (-(n : ℝ)) • planeDir 0) = f z := by
      simpa [Int.cast_neg, Int.cast_natCast] using ih
    simpa [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] using h1.symm.trans ih'

/-- Bound `∫ z in V, frameNormSq (patchForm g p h b z) ≤ 2 * r` from `g.TargetSq p h r`. -/
private lemma patch_L2_le (hg : g.Good) (b : Patch g) {V : Set PlaneCoord}
    (hV_open : IsOpen V) (hV_in : V ⊆ inner g p b)
    (hV_t : ∀ j side, b = .inr (j, side) → ∃ t₀ : ℝ, ∀ z ∈ V, |z 0 - t₀| < 1 / 4)
    {h : g.Form p} {r : ℝ} (hh : g.TargetSq p h r) :
    IntegrableOn (fun z => frameNormSq (patchForm g p h b z)) V volume ∧
    ∫ z in V, frameNormSq (patchForm g p h b z) ≤ 2 * r := by
  have hδ : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  rcases hh.2 with ⟨af, bf, haf, hbf, hr_eq⟩
  -- Every `af i ≥ 0` and every `bf j ≥ 0`
  have haf_nn : ∀ i, 0 ≤ af i := by
    intro i
    rcases (haf i).2 with ⟨J, _, _, hval⟩
    rw [hval, zero_add]
    exact MeasureTheory.integral_nonneg fun z => mul_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  have hpiece_nn : ∀ (reg : CylinderRegion) (f : PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ)
      (s : ℝ), HasPieceNormSq reg 0 (g.D.k - 1) g.D.δ 0 f s → 0 ≤ s := by
    intro reg f s ⟨J, _, _, hval⟩
    rw [hval]
    have h0 : frameNormSq (0 : (Fin 2 × G.UnitFrame (I := I)) → ℝ) = 0 := by simp [frameNormSq]
    rw [h0, zero_add]
    exact MeasureTheory.integral_nonneg fun z => mul_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  have hbf_nn : ∀ j, 0 ≤ bf j := by
    intro j
    have hbj := hbf j
    unfold CylSq at hbj; dsimp only at hbj
    by_cases ha : p.1 j = 0
    · rw [if_pos ha] at hbj
      rcases hbj with ⟨x, y, hx, hy, hxy⟩
      rw [hxy]
      exact add_nonneg (hpiece_nn _ _ _ hx.2.2.2) (hpiece_nn _ _ _ hy.2.2.2)
    · rw [if_neg ha] at hbj
      rcases hbj with ⟨c, _, _, hc0, hpn⟩
      subst hc0
      exact hpiece_nn _ _ _ hpn
  have hpiece_zero_le : ∀ {ι : Type} [Fintype ι] (f : PlaneCoord → ι → ℝ)
      (J : List (Fin 2) → PlaneCoord → ι → ℝ) (z : PlaneCoord),
      frameNormSq (f z) ≤
        ∑ m ∈ Finset.range (g.D.k - 1 + 1), (pieceJets 0 f J z m) ^ 2 := by
    intro ι _ f J z
    have h0 : (pieceJets 0 f J z 0) ^ 2 = frameNormSq (f z) := by
      simp only [pieceJets, sub_zero]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [← h0]
    exact Finset.single_le_sum (f := fun m => (pieceJets 0 f J z m) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  cases b with
  | inl i =>
    have hai_le : af i ≤ r := by
      rw [hr_eq]
      calc af i ≤ ∑ i', af i' := Finset.single_le_sum (fun k _ => haf_nn k) (Finset.mem_univ i)
        _ ≤ (∑ i', af i') + ∑ j', bf j' := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hbf_nn k)
    rcases (haf i) with ⟨hcont_d2, J, _, hint, hval⟩
    have hmeas : AEStronglyMeasurable (fun z => frameNormSq (g.coreForm p h i z))
        (volume.restrict (disk 1)) := by
      have hsub : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
      have hc : ContinuousOn (fun z => frameNormSq (g.coreForm p h i z)) (disk 1) :=
        continuousOn_finset_sum _ fun l _ =>
          ((continuous_apply l).comp_continuousOn (hcont_d2.mono hsub)).pow 2
      exact hc.aestronglyMeasurable Metric.isOpen_ball.measurableSet
    have hint_d1 : IntegrableOn (fun z => frameNormSq (g.coreForm p h i z)) (disk 1) volume := by
      refine hint.mono' hmeas (ae_of_all _ fun z => ?_)
      have hnn : 0 ≤ frameNormSq (g.coreForm p h i z) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg hnn]
      simpa using hpiece_zero_le (g.coreForm p h i) J z
    have hle_d1 : ∫ z in disk 1, frameNormSq (g.coreForm p h i z) ≤ af i := by
      rw [hval, zero_add]
      refine MeasureTheory.integral_mono_ae hint_d1 hint (ae_of_all _ fun z => ?_)
      simpa using hpiece_zero_le (g.coreForm p h i) J z
    refine ⟨hint_d1.mono_set hV_in, ?_⟩
    calc ∫ z in V, frameNormSq (g.coreForm p h i z)
        ≤ ∫ z in disk 1, frameNormSq (g.coreForm p h i z) :=
          MeasureTheory.setIntegral_mono_set hint_d1
            (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hV_in.eventuallyLE
      _ ≤ af i := hle_d1
      _ ≤ r := hai_le
      _ ≤ 2 * r := by linarith [haf_nn i]
  | inr jb =>
    rcases jb with ⟨j, side⟩
    obtain ⟨t₀, ht₀⟩ := hV_t j side rfl
    have hbj_le : bf j ≤ r := by
      rw [hr_eq]
      calc bf j ≤ ∑ j', bf j' := Finset.single_le_sum (fun k _ => hbf_nn k) (Finset.mem_univ j)
        _ ≤ (∑ i', af i') + ∑ j', bf j' := le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => haf_nn k)
    have hbj := hbf j
    unfold CylSq at hbj; dsimp only at hbj
    -- Handle empty `V` separately first (covers `p.1 j ≠ 0, side = false` cleanly!)
    by_cases hV_ne : V.Nonempty
    · obtain ⟨z_ex, hz_ex⟩ := hV_ne
      have hside_ok : p.1 j = 0 ∨ side = true := (hV_in hz_ex).1
      have hpiece_ok : ∃ (reg : CylinderRegion) (s : ℝ),
          0 ≤ s ∧ s ≤ bf j ∧ V ⊆ reg.strip ∧
          MeasurableSet reg.period ∧
          (∀ w ∈ reg.period, 0 ≤ reg.distance w) ∧
          (∀ z ∈ reg.strip, ∀ t : ℝ, 0 ≤ z 0 + t → z 0 + t < 1 →
            z + t • planeDir 0 ∈ reg.period) ∧
          ContinuousOn (g.neckForm p h j side) reg.strip ∧
          ContinuousOn (g.neckForm p h j side) reg.period ∧
          IsPeriodicIn reg (g.neckForm p h j side) ∧
          HasPieceNormSq reg 0 (g.D.k - 1) g.D.δ 0 (g.neckForm p h j side) s := by
        by_cases ha : p.1 j = 0
        · rw [if_pos ha] at hbj
          rcases hbj with ⟨x, y, hx, hy, hxy⟩
          have hV_strip : V ⊆ (CylinderRegion.positive 0).strip := fun z hz => (hV_in hz).2.1
          have hstrip_val : (CylinderRegion.positive 0).strip ⊆ {z : PlaneCoord | valid (p.1 j) (z 1)} :=
            fun z (hz : (0 : ℝ) < z 1) => ⟨le_of_lt hz, Or.inl ha⟩
          have hper_val : (CylinderRegion.positive 0).period ⊆ {z : PlaneCoord | valid (p.1 j) (z 1)} :=
            fun w hw => ⟨hw.2.2, Or.inl ha⟩
          have hdist_nn : ∀ w ∈ (CylinderRegion.positive 0).period,
              0 ≤ (CylinderRegion.positive 0).distance w := by
            intro w hw
            simp only [CylinderRegion.distance, CylinderRegion.period, mem_setOf_eq] at hw ⊢
            linarith [hw.2.2]
          have hshift_per : ∀ z ∈ (CylinderRegion.positive 0).strip, ∀ t : ℝ,
              0 ≤ z 0 + t → z 0 + t < 1 →
              z + t • planeDir 0 ∈ (CylinderRegion.positive 0).period := by
            intro z hz t ht0 ht1
            simp only [CylinderRegion.period, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, planeDir, EuclideanSpace.single_apply]
            norm_num
            exact ⟨ht0, ht1, le_of_lt hz⟩
          have hper_meas_pos : MeasurableSet (CylinderRegion.positive 0).period := by
            have heq : (CylinderRegion.positive 0).period =
                ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Ico 0 1) ∩
                ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Ici 0) := by
              ext w; simp [CylinderRegion.period, Set.mem_Ico, Set.mem_Ici, and_assoc]
            rw [heq]
            exact (measurableSet_Ico.preimage
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
              (measurableSet_Ici.preimage
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
          cases side
          · exact ⟨.positive 0, y, hpiece_nn _ _ _ hy.2.2.2, by linarith [hpiece_nn _ _ _ hx.2.2.2],
              hV_strip, hper_meas_pos, hdist_nn, hshift_per,
              hy.1.mono hstrip_val, hy.1.mono hper_val, hy.2.1, hy.2.2.2⟩
          · exact ⟨.positive 0, x, hpiece_nn _ _ _ hx.2.2.2, by linarith [hpiece_nn _ _ _ hy.2.2.2],
              hV_strip, hper_meas_pos, hdist_nn, hshift_per,
              hx.1.mono hstrip_val, hx.1.mono hper_val, hx.2.1, hx.2.2.2⟩
        · have hst : side = true := hside_ok.resolve_left ha
          subst hst
          rw [if_neg ha] at hbj
          rcases hbj with ⟨c, hcont, hper, hc0, hpn⟩
          subst hc0
          have hV_strip : V ⊆ (CylinderRegion.finite 0 (6 * length (p.1 j))).strip := fun z hz =>
            ⟨(hV_in hz).2.1, (hV_in hz).2.2.resolve_left ha⟩
          have hstrip_val : (CylinderRegion.finite 0 (6 * length (p.1 j))).strip ⊆
              {z : PlaneCoord | valid (p.1 j) (z 1)} := fun z hz =>
            ⟨le_of_lt hz.1, Or.inr (le_of_lt hz.2)⟩
          have hper_val : (CylinderRegion.finite 0 (6 * length (p.1 j))).period ⊆
              {z : PlaneCoord | valid (p.1 j) (z 1)} := fun w hw =>
            ⟨hw.2.2.1, Or.inr hw.2.2.2⟩
          have hdist_nn : ∀ w ∈ (CylinderRegion.finite 0 (6 * length (p.1 j))).period,
              0 ≤ (CylinderRegion.finite 0 (6 * length (p.1 j))).distance w := by
            intro w hw
            simp only [CylinderRegion.distance, CylinderRegion.period, mem_setOf_eq] at hw ⊢
            exact le_min (by linarith [hw.2.2.1]) (by linarith [hw.2.2.2])
          have hshift_per : ∀ z ∈ (CylinderRegion.finite 0 (6 * length (p.1 j))).strip, ∀ t : ℝ,
              0 ≤ z 0 + t → z 0 + t < 1 →
              z + t • planeDir 0 ∈ (CylinderRegion.finite 0 (6 * length (p.1 j))).period := by
            intro z hz t ht0 ht1
            simp only [CylinderRegion.period, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, planeDir, EuclideanSpace.single_apply]
            norm_num
            exact ⟨ht0, ht1, le_of_lt hz.1, le_of_lt hz.2⟩
          have hper_meas_fin : MeasurableSet (CylinderRegion.finite 0 (6 * length (p.1 j))).period := by
            have heq : (CylinderRegion.finite 0 (6 * length (p.1 j))).period =
                ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Ico 0 1) ∩
                ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Icc 0 (6 * length (p.1 j))) := by
              ext w; simp [CylinderRegion.period, Set.mem_Ico, Set.mem_Icc, and_assoc]
            rw [heq]
            exact (measurableSet_Ico.preimage
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
              (measurableSet_Icc.preimage
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
          exact ⟨.finite 0 (6 * length (p.1 j)), bf j, hpiece_nn _ _ _ hpn, le_rfl,
            hV_strip, hper_meas_fin, hdist_nn, hshift_per,
            hcont.mono hstrip_val, hcont.mono hper_val, hper, hpn⟩
      obtain ⟨reg, s, hs_nn, hs_le, hV_strip, hper_meas, hdist_nn, hshift_per,
        hcont, hcont_per, hper, J, _, hint, hval⟩ := hpiece_ok
      have hmeas_per : AEStronglyMeasurable (fun w => frameNormSq (g.neckForm p h j side w))
          (volume.restrict reg.period) := by
        have hc : ContinuousOn (fun w => frameNormSq (g.neckForm p h j side w)) reg.period :=
          continuousOn_finset_sum _ fun l _ =>
            ((continuous_apply l).comp_continuousOn hcont_per).pow 2
        exact hc.aestronglyMeasurable hper_meas
      have hint_per : IntegrableOn (fun w => frameNormSq (g.neckForm p h j side w)) reg.period volume := by
        refine hint.mono' hmeas_per ?_
        filter_upwards [ae_restrict_mem hper_meas] with w hw
        have hnn : 0 ≤ frameNormSq (g.neckForm p h j side w) :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.norm_of_nonneg hnn]
        have hexp : 1 ≤ Real.exp (2 * g.D.δ * reg.distance w) :=
          Real.one_le_exp (mul_nonneg (by linarith) (hdist_nn w hw))
        calc frameNormSq (g.neckForm p h j side w)
            ≤ (∑ m ∈ Finset.range (g.D.k - 1 + 1),
                (pieceJets 0 (g.neckForm p h j side) J w m) ^ 2) * 1 := by
              rw [mul_one]; exact hpiece_zero_le _ J w
          _ ≤ (∑ m ∈ Finset.range (g.D.k - 1 + 1),
                (pieceJets 0 (g.neckForm p h j side) J w m) ^ 2) *
                Real.exp (2 * g.D.δ * reg.distance w) :=
              mul_le_mul_of_nonneg_left hexp (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hle_per : ∫ w in reg.period, frameNormSq (g.neckForm p h j side w) ≤ s := by
        rw [hval]
        have h0 : frameNormSq (0 : (Fin 2 × G.UnitFrame (I := I)) → ℝ) = 0 := by simp [frameNormSq]
        rw [h0, zero_add]
        refine MeasureTheory.integral_mono_ae hint_per hint ?_
        filter_upwards [ae_restrict_mem hper_meas] with w hw
        have hexp : 1 ≤ Real.exp (2 * g.D.δ * reg.distance w) :=
          Real.one_le_exp (mul_nonneg (by linarith) (hdist_nn w hw))
        calc frameNormSq (g.neckForm p h j side w)
            ≤ (∑ m ∈ Finset.range (g.D.k - 1 + 1),
                (pieceJets 0 (g.neckForm p h j side) J w m) ^ 2) * 1 := by
              rw [mul_one]; exact hpiece_zero_le _ J w
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      -- Split `V` into two horizontal pieces shifted by `-m` and `-(m+1)` into `reg.period`
      set m : ℤ := ⌊t₀ - 1 / 4⌋
      have hm_le : (m : ℝ) ≤ t₀ - 1 / 4 := Int.floor_le (t₀ - 1 / 4)
      have hm_lt : t₀ - 1 / 4 < (m : ℝ) + 1 := Int.lt_floor_add_one (t₀ - 1 / 4)
      set V₁ : Set PlaneCoord := V ∩ {z | z 0 < (m : ℝ) + 1}
      set V₂ : Set PlaneCoord := V ∩ {z | (m : ℝ) + 1 ≤ z 0}
      have hV₁_meas : MeasurableSet V₁ :=
        hV_open.measurableSet.inter (measurableSet_Iio.preimage
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
      have hV₂_meas : MeasurableSet V₂ :=
        hV_open.measurableSet.inter (measurableSet_Ici.preimage
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
      have hV_split : V = V₁ ∪ V₂ := by
        ext z; simp only [V₁, V₂, mem_union, mem_inter_iff, mem_setOf_eq]
        constructor
        · intro hz; by_cases h : z 0 < (m : ℝ) + 1; exact Or.inl ⟨hz, h⟩; exact Or.inr ⟨hz, not_lt.mp h⟩
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      have hV_disj : Disjoint V₁ V₂ := Set.disjoint_left.mpr fun z h1 h2 =>
        not_lt_of_ge (show (m : ℝ) + 1 ≤ z 0 from h2.2) h1.2
      have hshift_piece : ∀ (k : ℤ) (U : Set PlaneCoord), MeasurableSet U → U ⊆ V →
          (∀ z ∈ U, z + (k : ℝ) • planeDir 0 ∈ reg.period) →
          IntegrableOn (fun z => frameNormSq (g.neckForm p h j side z)) U volume ∧
          ∫ z in U, frameNormSq (g.neckForm p h j side z) ≤
            ∫ w in reg.period, frameNormSq (g.neckForm p h j side w) := by
        intro k U hU_meas hUV hU_per
        set c : PlaneCoord := (k : ℝ) • planeDir 0
        have hsub : (fun z => z + c) '' U ⊆ reg.period := by
          rintro _ ⟨z, hz, rfl⟩; exact hU_per z hz
        have hder : ∀ z ∈ U, HasFDerivWithinAt (fun z : PlaneCoord => z + c)
            (ContinuousLinearMap.id ℝ PlaneCoord) U z := fun z _ =>
          ((hasFDerivAt_id z).add_const c).hasFDerivWithinAt
        have hinj : InjOn (fun z : PlaneCoord => z + c) U := (add_left_injective c).injOn
        have hdet1 : |(ContinuousLinearMap.id ℝ PlaneCoord).det| = 1 := by
          change |(LinearMap.id : PlaneCoord →ₗ[ℝ] PlaneCoord).det| = 1
          rw [LinearMap.det_id, abs_one]
        have hcomp_int : IntegrableOn (fun z => frameNormSq (g.neckForm p h j side (z + c))) U volume := by
          have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
            (f := fun z : PlaneCoord => z + c) (f' := fun _ => ContinuousLinearMap.id ℝ PlaneCoord)
            volume hU_meas hder hinj (fun w => frameNormSq (g.neckForm p h j side w))).mp
            (hint_per.mono_set hsub)
          simpa only [hdet1, one_smul] using h1
        have heq_U : EqOn (fun z => frameNormSq (g.neckForm p h j side z))
            (fun z => frameNormSq (g.neckForm p h j side (z + c))) U := fun z hz => by
          dsimp only
          rw [periodic_int_shift hcont hper k (hV_strip (hUV hz))]
        have hint_U : IntegrableOn (fun z => frameNormSq (g.neckForm p h j side z)) U volume :=
          hcomp_int.congr_fun heq_U.symm hU_meas
        refine ⟨hint_U, ?_⟩
        rw [MeasureTheory.setIntegral_congr_fun hU_meas heq_U]
        have himg_eq : ∫ w in (fun z : PlaneCoord => z + c) '' U,
            frameNormSq (g.neckForm p h j side w) =
            ∫ z in U, frameNormSq (g.neckForm p h j side (z + c)) := by
          rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
            volume hU_meas hder hinj]
          simp only [hdet1, one_smul]
        rw [← himg_eq]
        exact MeasureTheory.setIntegral_mono_set hint_per
          (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hsub.eventuallyLE
      have hV₁_per : ∀ z ∈ V₁, z + ((-m : ℤ) : ℝ) • planeDir 0 ∈ reg.period := by
        intro z ⟨hzV, hzlt⟩
        dsimp only [mem_setOf_eq] at hzlt
        have hzt := abs_lt.mp (ht₀ z hzV)
        exact hshift_per z (hV_strip hzV) ((-m : ℤ) : ℝ)
          (by push_cast; linarith) (by push_cast; linarith)
      have hV₂_per : ∀ z ∈ V₂, z + ((-(m + 1) : ℤ) : ℝ) • planeDir 0 ∈ reg.period := by
        intro z ⟨hzV, hzge⟩
        dsimp only [mem_setOf_eq] at hzge
        have hzt := abs_lt.mp (ht₀ z hzV)
        exact hshift_per z (hV_strip hzV) ((-(m + 1) : ℤ) : ℝ)
          (by push_cast; linarith) (by push_cast; linarith)
      obtain ⟨hint₁, hle₁⟩ := hshift_piece (-m) V₁ hV₁_meas inter_subset_left hV₁_per
      obtain ⟨hint₂, hle₂⟩ := hshift_piece (-(m + 1)) V₂ hV₂_meas inter_subset_left hV₂_per
      refine ⟨by rw [hV_split]; exact hint₁.union hint₂, ?_⟩
      change ∫ z in V, frameNormSq (g.neckForm p h j side z) ≤ 2 * r
      rw [hV_split, MeasureTheory.setIntegral_union hV_disj hV₂_meas hint₁ hint₂]
      linarith [hle₁, hle₂, hle_per, hs_le, hbj_le]
    · rw [Set.not_nonempty_iff_eq_empty.mp hV_ne]
      refine ⟨integrableOn_empty, ?_⟩
      simp only [MeasureTheory.setIntegral_empty]
      have hr_nn : 0 ≤ r := by
        rw [hr_eq]
        exact add_nonneg (Finset.sum_nonneg fun i _ => haf_nn i)
          (Finset.sum_nonneg fun j' _ => hbf_nn j')
      linarith

/-- Local `L²` bound on `chartExpr B h a` over a small neighborhood `W` of `y₀ ∈ U_reg B a`,
uniform over all `h : g.Form p` with `g.TargetSq p h r`. -/
private lemma local_L2_bound_of_targetSq (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hcover_reg : ∀ x : g.D.Riem p, ((g.D.norm p).ν x).val ∈ g.D.reg →
      ∃ b : Patch g, ∃ z ∈ inner g p b, lift g p b z = x)
    (B : BundleData I g p) (a : B.A) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ U_reg B a) :
    ∃ (W : Set PlaneCoord) (C_loc : ℝ),
      IsOpen W ∧ y₀ ∈ W ∧ W ⊆ U_reg B a ∧ 0 ≤ C_loc ∧
      ∀ (h : g.Form p) (r : ℝ), g.TargetSq p h r →
        IntegrableOn (fun y => ‖chartExpr B h a y‖ ^ 2) W volume ∧
        ∫ y in W, ‖chartExpr B h a y‖ ^ 2 ≤ C_loc * r := by
  obtain ⟨b, W, V, Φ, Ψ, M, C_M, C_J, hW_open, hV_open, hy₀_W, hW_reg, hV_in,
    hΦ_maps, hΨ_maps, hΨΦ, hΦΨ, hΦ_cd, hΨ_cd, _, hC_M, hM_bd, hC_J, hJ_bd, hV_t, hM_eq⟩ :=
    local_patch_expr hg hp hcover_reg B a hy₀
  set K : ℝ := (Fintype.card (Fin 2 × G.UnitFrame (I := I)) : ℝ) * C_M ^ 2
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨W, 2 * K * C_J, hW_open, hy₀_W, hW_reg, by positivity, fun h r hh => ?_⟩
  obtain ⟨hint_V, hle_V⟩ := patch_L2_le hg b hV_open hV_in hV_t hh
  -- Pullback of `frameNormSq (patchForm g p h b (Φ y))` from `V` to `W = Ψ '' V`
  have hW_img : Ψ '' V = W := by
    ext y
    constructor
    · rintro ⟨z, hzV, rfl⟩; exact hΨ_maps hzV
    · intro hyW; exact ⟨Φ y, hΦ_maps hyW, hΨΦ hyW⟩
  have hΨ_inj : InjOn Ψ V := hΦΨ.injOn
  have hΨ_der : ∀ z ∈ V, HasFDerivWithinAt Ψ (fderiv ℝ Ψ z) V z := fun z hz =>
    ((hΨ_cd.contDiffAt (hV_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hint_det : IntegrableOn
      (fun z => |(fderiv ℝ Ψ z).det| • frameNormSq (patchForm g p h b (Φ (Ψ z)))) V volume := by
    have hcongr : EqOn (fun z => |(fderiv ℝ Ψ z).det| • frameNormSq (patchForm g p h b (Φ (Ψ z))))
        (fun z => |(fderiv ℝ Ψ z).det| * frameNormSq (patchForm g p h b z)) V := fun z hz => by
      dsimp only
      rw [hΦΨ hz, smul_eq_mul]
    have hmeas_det : AEStronglyMeasurable
        (fun z => |(fderiv ℝ Ψ z).det| * frameNormSq (patchForm g p h b z))
        (volume.restrict V) := by
      have hc : ContinuousOn (fun z => |(fderiv ℝ Ψ z).det|) V :=
        (ContinuousLinearMap.continuous_det.comp_continuousOn
          (hΨ_cd.fderiv_of_isOpen hV_open (show (0 : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) by simp)).continuousOn).abs
      exact (hc.aestronglyMeasurable hV_open.measurableSet).mul hint_V.aestronglyMeasurable
    have hint_mul : IntegrableOn
        (fun z => |(fderiv ℝ Ψ z).det| * frameNormSq (patchForm g p h b z)) V volume := by
      refine (hint_V.const_mul C_J).mono' hmeas_det ?_
      filter_upwards [ae_restrict_mem hV_open.measurableSet] with z hz
      have hnn : 0 ≤ frameNormSq (patchForm g p h b z) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hnn)]
      exact mul_le_mul_of_nonneg_right (hJ_bd z hz) hnn
    exact hint_mul.congr_fun hcongr.symm hV_open.measurableSet
  have hint_W_pf : IntegrableOn (fun y => frameNormSq (patchForm g p h b (Φ y))) W volume := by
    rw [← hW_img]
    exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (f := Ψ) (f' := fderiv ℝ Ψ) volume hV_open.measurableSet hΨ_der hΨ_inj
      (g := fun y => frameNormSq (patchForm g p h b (Φ y)))).mpr hint_det
  have hint_W_pf_le : ∫ y in W, frameNormSq (patchForm g p h b (Φ y)) ≤ 2 * C_J * r := by
    rw [← hW_img, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      volume hV_open.measurableSet hΨ_der hΨ_inj
      (fun y => frameNormSq (patchForm g p h b (Φ y)))]
    have hcongr : ∫ z in V, |(fderiv ℝ Ψ z).det| • frameNormSq (patchForm g p h b (Φ (Ψ z))) =
        ∫ z in V, |(fderiv ℝ Ψ z).det| * frameNormSq (patchForm g p h b z) :=
      MeasureTheory.setIntegral_congr_fun hV_open.measurableSet fun z hz => by
        rw [hΦΨ hz, smul_eq_mul]
    rw [hcongr]
    calc ∫ z in V, |(fderiv ℝ Ψ z).det| * frameNormSq (patchForm g p h b z)
        ≤ ∫ z in V, C_J * frameNormSq (patchForm g p h b z) := by
          refine MeasureTheory.setIntegral_mono_on ?_ (hint_V.const_mul C_J) hV_open.measurableSet
            fun z hz => mul_le_mul_of_nonneg_right (hJ_bd z hz) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact hint_det.congr_fun (fun z hz => by rw [hΦΨ hz, smul_eq_mul]) hV_open.measurableSet
      _ = C_J * ∫ z in V, frameNormSq (patchForm g p h b z) := MeasureTheory.integral_mul_left C_J _
      _ ≤ C_J * (2 * r) := mul_le_mul_of_nonneg_left hle_V hC_J
      _ = 2 * C_J * r := by ring
  -- Pointwise bound `‖chartExpr B h a y‖^2 ≤ K * frameNormSq (patchForm g p h b (Φ y))` on `W`
  have hpt : ∀ y ∈ W, ‖chartExpr B h a y‖ ^ 2 ≤ K * frameNormSq (patchForm g p h b (Φ y)) := by
    intro y hy
    rw [hM_eq h (fun q => (hh.1 q).1) y hy]
    set v := patchForm g p h b (Φ y)
    have hnorm : ‖(M y).mulVec v‖ ≤ ∑ l, C_M * |v l| := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun l _ =>
        mul_nonneg hC_M (abs_nonneg _))).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      calc |((M y).mulVec v) i| = |∑ l, M y i l * v l| := rfl
        _ ≤ ∑ l, |M y i l * v l| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l, |M y i l| * |v l| := Finset.sum_congr rfl fun l _ => abs_mul _ _
        _ ≤ ∑ l, C_M * |v l| := Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_right (hM_bd y hy i l) (abs_nonneg _)
    calc ‖(M y).mulVec v‖ ^ 2
        ≤ (∑ l, C_M * |v l|) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (Fintype.card (Fin 2 × G.UnitFrame (I := I)) : ℝ) * ∑ l, (C_M * |v l|) ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => C_M * |v l|)
      _ = K * frameNormSq v := by
          simp only [K, frameNormSq, mul_pow, sq_abs, ← Finset.mul_sum]
          ring
  have hmeas_ce : AEStronglyMeasurable (fun y => ‖chartExpr B h a y‖ ^ 2) (volume.restrict W) :=
    ((((continuousOn_chartExpr_of_targetSq hg hp hcover_reg B a hh).mono hW_reg).norm).pow 2).aestronglyMeasurable
      hW_open.measurableSet
  have hint_ce : IntegrableOn (fun y => ‖chartExpr B h a y‖ ^ 2) W volume := by
    refine (hint_W_pf.const_mul K).mono' hmeas_ce ?_
    filter_upwards [ae_restrict_mem hW_open.measurableSet] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt y hy
  refine ⟨hint_ce, ?_⟩
  calc ∫ y in W, ‖chartExpr B h a y‖ ^ 2
      ≤ ∫ y in W, K * frameNormSq (patchForm g p h b (Φ y)) :=
        MeasureTheory.setIntegral_mono_on hint_ce (hint_W_pf.const_mul K) hW_open.measurableSet hpt
    _ = K * ∫ y in W, frameNormSq (patchForm g p h b (Φ y)) := MeasureTheory.integral_mul_left K _
    _ ≤ K * (2 * C_J * r) := mul_le_mul_of_nonneg_left hint_W_pf_le hK_nn
    _ = 2 * K * C_J * r := by ring

/-- The `L²` norm squared on a chart core is bounded by the square of `sobolevNorm`. -/
private lemma sobolevNorm_ge_L2 (B : BundleData I g p)
    {s : SectionFamily B.A (G.UnitFrame (I := I))}
    (hs : s ∈ sobolevSections B.bundle.S B.bundle.F (g.D.k - 1) 2) (a : B.A) :
    IntegrableOn (fun y => ‖s a y‖ ^ 2) (B.bundle.S.core a) volume ∧
    ∫ y in B.bundle.S.core a, ‖s a y‖ ^ 2 ≤
      (sobolevNorm B.bundle.S (g.D.k - 1) 2 s) ^ 2 := by
  have hcoord : ∀ i : G.UnitFrame (I := I),
      AEStronglyMeasurable (fun y => s a y i) (volume.restrict (B.bundle.S.core a)) ∧
      IntegrableOn (fun y => (s a y i) ^ 2) (B.bundle.S.core a) volume ∧
      ∫ y in B.bundle.S.core a, (s a y i) ^ 2 ≤
        (chartSobolevNorm (B.bundle.S.core a) (g.D.k - 1) 2 (fun y => s a y i)) ^ 2 := by
    intro i
    set f : PlaneCoord → ℝ := fun y => s a y i
    obtain ⟨G, hG⟩ := hs.2 a i
    have hm0 : (0, 0) ∈ chartMultiIndices (g.D.k - 1) := by simp [chartMultiIndices]
    have h0ae : f =ᵐ[volume.restrict (B.bundle.S.core a)] G (0, 0) := (hG (0, 0) hm0).1
    have hf_lp : Memℒp f 2 (volume.restrict (B.bundle.S.core a)) :=
      (hG (0, 0) hm0).2.ae_eq h0ae.symm
    have hint_f2 : IntegrableOn (fun y => (f y) ^ 2) (B.bundle.S.core a) volume := by
      simpa [IntegrableOn] using hf_lp.integrable_sq
    -- Bound `∫⁻ (‖f y‖₊)^2` by `chartSobolevNormPow`
    have hpow_le : ∫⁻ y in B.bundle.S.core a, (‖f y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
        chartSobolevNormPow (B.bundle.S.core a) (g.D.k - 1) 2 f := by
      unfold chartSobolevNormPow
      refine le_iInf₂ fun G' hG' => ?_
      have h0' : f =ᵐ[volume.restrict (B.bundle.S.core a)] G' (0, 0) := (hG' (0, 0) hm0).1
      have hlin_eq : ∫⁻ y in B.bundle.S.core a, (‖f y‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
          ∫⁻ y in B.bundle.S.core a, (‖G' (0, 0) y‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
        MeasureTheory.lintegral_congr_ae (h0'.mono fun y hy => by dsimp only; rw [hy])
      rw [hlin_eq]
      have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      unfold chartJetNormPow
      rw [h2r]
      exact Finset.single_le_sum
        (f := fun ab => ∫⁻ x in B.bundle.S.core a, (‖G' ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ))
        (fun _ _ => zero_le _) hm0
    have hpow_ne_top : chartSobolevNormPow (B.bundle.S.core a) (g.D.k - 1) 2 f ≠ ⊤ := by
      have hle : chartSobolevNormPow (B.bundle.S.core a) (g.D.k - 1) 2 f ≤
          chartJetNormPow (B.bundle.S.core a) (g.D.k - 1) 2 G :=
        iInf₂_le G hG
      refine ne_top_of_le_ne_top ?_ hle
      unfold chartJetNormPow
      refine ENNReal.sum_ne_top.mpr fun ab hab => ?_
      have hlp := (hG ab hab).2
      have hlt : ∫⁻ y in B.bundle.S.core a, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) < ⊤ := by
        have h1 := hlp.eLpNorm_lt_top
        rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at h1
        have h2 : ((∫⁻ y in B.bundle.S.core a, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) < ⊤ := by
          simpa using h1
        exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp h2
      simpa using hlt.ne
    have htoReal_sq : (chartSobolevNormPow (B.bundle.S.core a) (g.D.k - 1) 2 f).toReal =
        (chartSobolevNorm (B.bundle.S.core a) (g.D.k - 1) 2 f) ^ 2 := by
      unfold chartSobolevNorm chartSobolevENorm
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← ENNReal.toReal_pow,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hint_eq : ∫ y in B.bundle.S.core a, (f y) ^ 2 =
        (∫⁻ y in B.bundle.S.core a, (‖f y‖₊ : ℝ≥0∞) ^ (2 : ℝ)).toReal := by
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
        hint_f2.aestronglyMeasurable]
      congr 1
      refine MeasureTheory.lintegral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← sq_abs (f y), ← Real.norm_eq_abs, ENNReal.ofReal_pow (norm_nonneg _),
        ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
    refine ⟨hf_lp.aestronglyMeasurable, hint_f2, ?_⟩
    rw [hint_eq, ← htoReal_sq]
    exact ENNReal.toReal_mono hpow_ne_top hpow_le
  have hmeas_norm : AEStronglyMeasurable (fun y => ‖s a y‖ ^ 2)
      (volume.restrict (B.bundle.S.core a)) := by
    have h1 : AEStronglyMeasurable (s a) (volume.restrict (B.bundle.S.core a)) := by
      have hsum : s a = fun y => ∑ i : G.UnitFrame (I := I), (s a y i) • (Pi.single i (1 : ℝ) : I.R) := by
        ext y k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum]
      exact Finset.aestronglyMeasurable_sum _ fun i _ => (hcoord i).1.smul_const _
    exact (h1.norm).pow 2
  have hint_sum : IntegrableOn (fun y => ∑ i : G.UnitFrame (I := I), (s a y i) ^ 2)
      (B.bundle.S.core a) volume :=
    integrable_finset_sum _ fun i _ => (hcoord i).2.1
  have hpt_le : ∀ y, ‖s a y‖ ^ 2 ≤ ∑ i : G.UnitFrame (I := I), (s a y i) ^ 2 := by
    intro y
    have hnn : 0 ≤ ∑ i : G.UnitFrame (I := I), (s a y i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn : ‖s a y‖ ≤ Real.sqrt (∑ i : G.UnitFrame (I := I), (s a y i) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun i => (s a y i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    calc ‖s a y‖ ^ 2 ≤ (Real.sqrt (∑ i : G.UnitFrame (I := I), (s a y i) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = ∑ i : G.UnitFrame (I := I), (s a y i) ^ 2 := Real.sq_sqrt hnn
  have hint_norm : IntegrableOn (fun y => ‖s a y‖ ^ 2) (B.bundle.S.core a) volume :=
    hint_sum.mono' hmeas_norm (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le y)
  refine ⟨hint_norm, ?_⟩
  have hcsn_nn : ∀ i, 0 ≤ chartSobolevNorm (B.bundle.S.core a) (g.D.k - 1) 2 (fun y => s a y i) :=
    fun _ => ENNReal.toReal_nonneg
  have hvec_nn : ∀ a', 0 ≤ chartSobolevNormVec (B.bundle.S.core a') (g.D.k - 1) 2 (s a') :=
    fun _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc ∫ y in B.bundle.S.core a, ‖s a y‖ ^ 2
      ≤ ∫ y in B.bundle.S.core a, ∑ i, (s a y i) ^ 2 :=
        MeasureTheory.integral_mono_ae hint_norm hint_sum (ae_of_all _ hpt_le)
    _ = ∑ i, ∫ y in B.bundle.S.core a, (s a y i) ^ 2 :=
        MeasureTheory.integral_finset_sum _ fun i _ => (hcoord i).2.1
    _ ≤ ∑ i, (chartSobolevNorm (B.bundle.S.core a) (g.D.k - 1) 2 (fun y => s a y i)) ^ 2 :=
        Finset.sum_le_sum fun i _ => (hcoord i).2.2
    _ ≤ (∑ i, chartSobolevNorm (B.bundle.S.core a) (g.D.k - 1) 2 (fun y => s a y i)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hcsn_nn i
    _ = (chartSobolevNormVec (B.bundle.S.core a) (g.D.k - 1) 2 (s a)) ^ 2 := rfl
    _ ≤ (sobolevNorm B.bundle.S (g.D.k - 1) 2 s) ^ 2 := by
        refine pow_le_pow_left₀ (hvec_nn a) ?_ 2
        exact Finset.single_le_sum (fun a' _ => hvec_nn a') (Finset.mem_univ a)

/-- Closed Graph Theorem for real Banach spaces, proved directly from the Bounded Inverse Theorem
(`ContinuousLinearEquiv.ofBijective`) on the graph submodule. -/
private lemma closed_graph_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →ₗ[ℝ] F) (hclosed : IsClosed {q : E × F | T q.1 = q.2}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖ := by
  let G : Submodule ℝ (E × F) := T.graph
  have hG_closed : IsClosed (G : Set (E × F)) := by
    convert hclosed using 1
    ext ⟨x, y⟩
    simp [G, LinearMap.mem_graph_iff, eq_comm]
  haveI : CompleteSpace G := hG_closed.completeSpace_coe
  let π₁ : G →L[ℝ] E := (ContinuousLinearMap.fst ℝ E F).comp G.subtypeL
  have hker : LinearMap.ker (π₁ : G →ₗ[ℝ] E) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨⟨x, y⟩, hxy⟩ hx
    have hx0 : x = 0 := hx
    have hy0 : y = 0 := by
      have hy : y = T x := (LinearMap.mem_graph_iff T _).mp hxy
      rw [hy, hx0, map_zero]
    ext <;> simp [hx0, hy0]
  have hran : LinearMap.range (π₁ : G →ₗ[ℝ] E) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    exact ⟨⟨(x, T x), (LinearMap.mem_graph_iff T _).mpr rfl⟩, rfl⟩
  let e : G ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective π₁ hker hran
  let L : E →L[ℝ] F := (ContinuousLinearMap.snd ℝ E F).comp
    (G.subtypeL.comp e.symm.toContinuousLinearMap)
  have hLT : ∀ x : E, L x = T x := by
    intro x
    have hmem : (e.symm x : E × F) ∈ G := (e.symm x).2
    have hfst : (e.symm x : E × F).1 = x := by
      change π₁ (e.symm x) = x
      exact e.apply_symm_apply x
    have hsnd : (e.symm x : E × F).2 = T (e.symm x : E × F).1 :=
      (LinearMap.mem_graph_iff T _).mp hmem
    change (e.symm x : E × F).2 = T x
    rw [hsnd, hfst]
  exact ⟨‖L‖, norm_nonneg L, fun x => by rw [← hLT x]; exact L.le_opNorm x⟩

/-- `chartWeakDerivWord` is invariant under a.e. equality on `U`. -/
private lemma chartWeakDerivWord_of_ae_eq {U : Set PlaneCoord}
    {f₁ f₂ : PlaneCoord → ℝ} (hae : f₁ =ᵐ[volume.restrict U] f₂) :
    ∀ {w : List PlaneCoord} {g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f₁ g → chartWeakDerivWord U w f₂ g
  | [], _, h => hae.symm.trans h
  | _ :: _, _, ⟨h, h1, h2⟩ => ⟨h, chartWeakDerivWord_of_ae_eq hae h1, h2⟩

/-- Helper for bounding an integral by `2 * b₁ + 2 * b₂` without unfolding large integrand terms. -/
private lemma integral_le_two_add {W : Set PlaneCoord} {f₀ f₁ f₂ : PlaneCoord → ℝ} {b₁ b₂ : ℝ}
    (h0 : IntegrableOn f₀ W volume) (h1 : IntegrableOn f₁ W volume) (h2 : IntegrableOn f₂ W volume)
    (hae : f₀ ≤ᵐ[volume.restrict W] fun y => 2 * f₁ y + 2 * f₂ y)
    (hb1 : ∫ y in W, f₁ y ≤ b₁) (hb2 : ∫ y in W, f₂ y ≤ b₂) :
    ∫ y in W, f₀ y ≤ 2 * b₁ + 2 * b₂ := by
  calc ∫ y in W, f₀ y
      ≤ ∫ y in W, (2 * f₁ y + 2 * f₂ y) :=
        MeasureTheory.integral_mono_ae h0 ((h1.const_mul 2).add (h2.const_mul 2)) hae
    _ = 2 * (∫ y in W, f₁ y) + 2 * (∫ y in W, f₂ y) := by
        rw [MeasureTheory.integral_add (h1.const_mul 2) (h2.const_mul 2),
          MeasureTheory.integral_mul_left, MeasureTheory.integral_mul_left]
    _ ≤ 2 * b₁ + 2 * b₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 (by norm_num))
          (mul_le_mul_of_nonneg_left hb2 (by norm_num))

/-- Local a.e. equality on a neighborhood of `y₀ ∈ U_reg B a` along a convergent graph sequence. -/
private lemma local_ae_eq_of_tendsto (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hcover_reg : ∀ x : g.D.Riem p, ((g.D.norm p).ν x).val ∈ g.D.reg →
      ∃ b : Patch g, ∃ z ∈ inner g p b, lift g p b z = x)
    (S : TargetFiberSpaces g) (hS : S.At p)
    (B : BundleData I g p)
    {Ysp : Type} [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp]
    (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp)
    {c₂ : ℝ} (hc₂ : ∀ η : Ysp, sobolevNorm B.bundle.S (g.D.k - 1) 2 (RY.sec η) ≤ c₂ * ‖η‖)
    (T : Ysp →ₗ[ℝ] S.H p)
    (hTfun : ∀ η : Ysp, FormRealizes B RY η (S.form p (T η)))
    {seq : ℕ → Ysp × S.H p} {q : Ysp × S.H p}
    (hseq : ∀ n, T (seq n).1 = (seq n).2)
    (hlim1 : Tendsto (fun n => (seq n).1) atTop (𝓝 q.1))
    (hlim2 : Tendsto (fun n => (seq n).2) atTop (𝓝 q.2))
    (a : B.A) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ U_reg B a) :
    ∃ W : Set PlaneCoord,
      IsOpen W ∧ y₀ ∈ W ∧ W ⊆ U_reg B a ∧
      RY.sec q.1 a =ᵐ[volume.restrict W] chartExpr B (S.form p q.2) a := by
  obtain ⟨W, C_loc, hW_open, hy₀_W, hW_reg, _, hL2⟩ :=
    local_L2_bound_of_targetSq hg hp hcover_reg B a hy₀
  have hW_core : W ⊆ B.bundle.S.core a := hW_reg.trans fun _ hy => hy.1
  have hint_q1 : IntegrableOn (fun y => ‖RY.sec q.1 a y‖ ^ 2) W volume :=
    (sobolevNorm_ge_L2 B (RY.mem q.1) a).1.mono_set hW_core
  have hint_q2 : IntegrableOn (fun y => ‖chartExpr B (S.form p q.2) a y‖ ^ 2) W volume :=
    (hL2 (S.form p q.2) (‖q.2‖ ^ 2) (hS.2.1 q.2)).1
  have hmeas_diff : AEStronglyMeasurable
      (fun y => ‖RY.sec q.1 a y - chartExpr B (S.form p q.2) a y‖ ^ 2) (volume.restrict W) := by
    have hm1 : AEStronglyMeasurable (RY.sec q.1 a) (volume.restrict W) := by
      have hsum : RY.sec q.1 a =
          fun y => ∑ i : G.UnitFrame (I := I), (RY.sec q.1 a y i) • (Pi.single i (1 : ℝ) : I.R) := by
        ext y k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum]
      refine Finset.aestronglyMeasurable_sum _ fun i _ => ?_
      obtain ⟨G, hG⟩ := (RY.mem q.1).2 a i
      have hm0 : (0, 0) ∈ chartMultiIndices (g.D.k - 1) := by simp [chartMultiIndices]
      have hlp := (hG (0, 0) hm0).2.ae_eq (hG (0, 0) hm0).1.symm
      exact (hlp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hW_core le_rfl)).smul_const _
    have hm2 : AEStronglyMeasurable (chartExpr B (S.form p q.2) a) (volume.restrict W) :=
      ((continuousOn_chartExpr_of_targetSq hg hp hcover_reg B a (hS.2.1 q.2)).mono
        hW_reg).aestronglyMeasurable hW_open.measurableSet
    exact ((hm1.sub hm2).norm).pow 2
  have hint_diff : IntegrableOn
      (fun y => ‖RY.sec q.1 a y - chartExpr B (S.form p q.2) a y‖ ^ 2) W volume := by
    refine ((hint_q1.add hint_q2).const_mul 2).mono' hmeas_diff (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖RY.sec q.1 a y - chartExpr B (S.form p q.2) a y‖ ≤
        ‖RY.sec q.1 a y‖ + ‖chartExpr B (S.form p q.2) a y‖ := norm_sub_le _ _
    have hsq : (‖RY.sec q.1 a y‖ + ‖chartExpr B (S.form p q.2) a y‖) ^ 2 ≤
        2 * (‖RY.sec q.1 a y‖ ^ 2 + ‖chartExpr B (S.form p q.2) a y‖ ^ 2) := by
      nlinarith [sq_nonneg (‖RY.sec q.1 a y‖ - ‖chartExpr B (S.form p q.2) a y‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hbound_n : ∀ n : ℕ,
      ∫ y in W, ‖RY.sec q.1 a y - chartExpr B (S.form p q.2) a y‖ ^ 2 ≤
        2 * (c₂ * ‖q.1 - (seq n).1‖) ^ 2 + 2 * (C_loc * ‖(seq n).2 - q.2‖ ^ 2) := by
    intro n
    have hreal_n : RY.sec (seq n).1 a =ᵐ[volume.restrict W]
        chartExpr B (S.form p (seq n).2) a := by
      have h1 := hTfun (seq n).1 a
      have hTn : T (seq n).1 = (seq n).2 := hseq n
      rw [hTn] at h1
      exact ae_restrict_of_ae_restrict_of_subset hW_core h1
    have hint_n1 : IntegrableOn (fun y => ‖RY.sec (q.1 - (seq n).1) a y‖ ^ 2) W volume :=
      (sobolevNorm_ge_L2 B (RY.mem (q.1 - (seq n).1)) a).1.mono_set hW_core
    have hint_n2 : IntegrableOn
        (fun y => ‖chartExpr B (S.form p ((seq n).2 - q.2)) a y‖ ^ 2) W volume :=
      (hL2 (S.form p ((seq n).2 - q.2)) (‖(seq n).2 - q.2‖ ^ 2)
        (hS.2.1 ((seq n).2 - q.2))).1
    have hae_le : (fun y => ‖RY.sec q.1 a y - chartExpr B (S.form p q.2) a y‖ ^ 2) ≤ᵐ[volume.restrict W]
        fun y => 2 * ‖RY.sec (q.1 - (seq n).1) a y‖ ^ 2 +
          2 * ‖chartExpr B (S.form p ((seq n).2 - q.2)) a y‖ ^ 2 := by
      filter_upwards [hreal_n] with y hy
      have hsub1 : RY.sec (q.1 - (seq n).1) a y = RY.sec q.1 a y - RY.sec (seq n).1 a y := by
        rw [map_sub]; rfl
      have hsub2 : chartExpr B (S.form p ((seq n).2 - q.2)) a y =
          chartExpr B (S.form p (seq n).2) a y - chartExpr B (S.form p q.2) a y := by
        simp only [chartExpr, map_sub, Pi.sub_apply]
      have hsplit : RY.sec q.1 a y - chartExpr B (S.form p q.2) a y =
          RY.sec (q.1 - (seq n).1) a y + chartExpr B (S.form p ((seq n).2 - q.2)) a y := by
        rw [hsub1, hsub2, hy]; abel
      rw [hsplit]
      have htri : ‖RY.sec (q.1 - (seq n).1) a y + chartExpr B (S.form p ((seq n).2 - q.2)) a y‖ ≤
          ‖RY.sec (q.1 - (seq n).1) a y‖ + ‖chartExpr B (S.form p ((seq n).2 - q.2)) a y‖ :=
        norm_add_le _ _
      have hsq : (‖RY.sec (q.1 - (seq n).1) a y‖ +
          ‖chartExpr B (S.form p ((seq n).2 - q.2)) a y‖) ^ 2 ≤
          2 * ‖RY.sec (q.1 - (seq n).1) a y‖ ^ 2 +
          2 * ‖chartExpr B (S.form p ((seq n).2 - q.2)) a y‖ ^ 2 := by
        nlinarith [sq_nonneg (‖RY.sec (q.1 - (seq n).1) a y‖ -
          ‖chartExpr B (S.form p ((seq n).2 - q.2)) a y‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    have hI1 : ∫ y in W, ‖RY.sec (q.1 - (seq n).1) a y‖ ^ 2 ≤
        (c₂ * ‖q.1 - (seq n).1‖) ^ 2 := by
      calc ∫ y in W, ‖RY.sec (q.1 - (seq n).1) a y‖ ^ 2
          ≤ ∫ y in B.bundle.S.core a, ‖RY.sec (q.1 - (seq n).1) a y‖ ^ 2 :=
            MeasureTheory.setIntegral_mono_set
              (sobolevNorm_ge_L2 B (RY.mem (q.1 - (seq n).1)) a).1
              (ae_of_all _ fun _ => sq_nonneg _) hW_core.eventuallyLE
        _ ≤ (sobolevNorm B.bundle.S (g.D.k - 1) 2 (RY.sec (q.1 - (seq n).1))) ^ 2 :=
            (sobolevNorm_ge_L2 B (RY.mem (q.1 - (seq n).1)) a).2
        _ ≤ (c₂ * ‖q.1 - (seq n).1‖) ^ 2 := by
            have hnn : 0 ≤ sobolevNorm B.bundle.S (g.D.k - 1) 2 (RY.sec (q.1 - (seq n).1)) :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
            exact pow_le_pow_left₀ hnn (hc₂ (q.1 - (seq n).1)) 2
    have hI2 : ∫ y in W, ‖chartExpr B (S.form p ((seq n).2 - q.2)) a y‖ ^ 2 ≤
        C_loc * ‖(seq n).2 - q.2‖ ^ 2 :=
      (hL2 (S.form p ((seq n).2 - q.2)) (‖(seq n).2 - q.2‖ ^ 2)
        (hS.2.1 ((seq n).2 - q.2))).2
    exact integral_le_two_add hint_diff hint_n1 hint_n2 hae_le hI1 hI2
  have hlim_rhs : Tendsto
      (fun n => 2 * (c₂ * ‖q.1 - (seq n).1‖) ^ 2 + 2 * (C_loc * ‖(seq n).2 - q.2‖ ^ 2))
      atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n => ‖q.1 - (seq n).1‖) atTop (𝓝 0) := by
      simpa [sub_self] using ((tendsto_const_nhds (x := q.1)).sub hlim1).norm
    have ht2 : Tendsto (fun n => ‖(seq n).2 - q.2‖) atTop (𝓝 0) := by
      simpa [sub_self] using (hlim2.sub (tendsto_const_nhds (x := q.2))).norm
    have h0 : (0 : ℝ) = 2 * (c₂ * 0) ^ 2 + 2 * (C_loc * 0 ^ 2) := by ring
    rw [h0]
    exact ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul ht1).pow 2)).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul (ht2.pow 2))))
  have hint_le0 : ∫ y in W, ‖RY.sec q.1 a y - chartExpr B (S.form p q.2) a y‖ ^ 2 ≤ 0 :=
    ge_of_tendsto hlim_rhs (Eventually.of_forall hbound_n)
  have hint_eq0 : ∫ y in W, ‖RY.sec q.1 a y - chartExpr B (S.form p q.2) a y‖ ^ 2 = 0 :=
    le_antisymm hint_le0 (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
  have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) hint_diff).mp hint_eq0
  refine ⟨W, hW_open, hy₀_W, hW_reg, ?_⟩
  filter_upwards [hae0] with y hy
  have hnorm0 : ‖RY.sec q.1 a y - chartExpr B (S.form p q.2) a y‖ = 0 :=
    sq_eq_zero_iff.mp hy
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- The graph of the realizing linear map `T : Ysp →ₗ[ℝ] S.H p` is closed. -/
private lemma closed_graph_of_realizing_map (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hcover_reg : ∀ x : g.D.Riem p, ((g.D.norm p).ν x).val ∈ g.D.reg →
      ∃ b : Patch g, ∃ z ∈ inner g p b, lift g p b z = x)
    (S : TargetFiberSpaces g) (hS : S.At p)
    (B : BundleData I g p)
    {Ysp : Type} [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp]
    (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp)
    (T : Ysp →ₗ[ℝ] S.H p)
    (hTfun : ∀ η : Ysp, FormRealizes B RY η (S.form p (T η))) :
    IsClosed {q : Ysp × S.H p | T q.1 = q.2} := by
  obtain ⟨c₁, c₂, _, _, hnorm_eq⟩ := RY.norm_equiv
  rw [← isSeqClosed_iff_isClosed]
  intro seq q hseq hlim
  have hlim1 : Tendsto (fun n => (seq n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hlim
  have hlim2 : Tendsto (fun n => (seq n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hlim
  have hreal_q : FormRealizes B RY q.1 (S.form p q.2) := by
    intro a
    have hloc_ae : ∀ y₀ ∈ U_reg B a, ∃ W : Set PlaneCoord,
        IsOpen W ∧ y₀ ∈ W ∧ W ⊆ U_reg B a ∧
        RY.sec q.1 a =ᵐ[volume.restrict W] chartExpr B (S.form p q.2) a :=
      fun _ hy₀ => local_ae_eq_of_tendsto hg hp hcover_reg S hS B RY
        (fun η => (hnorm_eq η).2) T hTfun hseq hlim1 hlim2 a hy₀
    choose W_of hW_open hW_mem hW_sub hW_ae using hloc_ae
    have hcov : U_reg B a = ⋃ (y : U_reg B a), W_of y.1 y.2 := by
      ext z
      constructor
      · intro hz; exact mem_iUnion.mpr ⟨⟨z, hz⟩, hW_mem z hz⟩
      · intro hz; rcases mem_iUnion.mp hz with ⟨y, hy⟩; exact hW_sub y.1 y.2 hy
    obtain ⟨s_cnt, hs_cnt, hsub_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun y : U_reg B a => W_of y.1 y.2) (fun y => hW_open y.1 y.2)
    have hae_U : RY.sec q.1 a =ᵐ[volume.restrict (U_reg B a)] chartExpr B (S.form p q.2) a := by
      have hae_union : ∀ᵐ z ∂(volume.restrict (⋃ y ∈ s_cnt, W_of y.1 y.2)),
          RY.sec q.1 a z = chartExpr B (S.form p q.2) a z := by
        rw [ae_restrict_biUnion_iff _ hs_cnt]
        intro y _
        exact hW_ae y.1 y.2
      rwa [hsub_cov, ← hcov] at hae_union
    have hrest_eq : volume.restrict (U_reg B a) = volume.restrict (B.bundle.S.core a) := by
      have h1 : (volume.restrict (B.bundle.S.core a)).restrict (U_reg B a) =
          volume.restrict (B.bundle.S.core a) :=
        Measure.restrict_eq_self_of_ae_mem (ae_mem_U_reg hg hp B a)
      rw [Measure.restrict_restrict (isOpen_U_reg hg hp B a).measurableSet,
        inter_eq_left.mpr (fun _ hy => hy.1)] at h1
      exact h1
    rwa [← hrest_eq]
  apply hS.2.2
  exact target_form_unique hg hp hcover_reg B RY
    hreal_q (hTfun q.1) ⟨‖q.2‖ ^ 2, hS.2.1 q.2⟩ ⟨‖T q.1‖ ^ 2, hS.2.1 (T q.1)⟩

/-- Main fiberwise theorem: for any `p ∈ g.D.Ω` where `Cover` and `TargetFiberSpaces.At p` hold,
every `η : Ysp` is realized by a unique finite-energy `(0,1)`-form `h` with `g.TargetSq p h r`
and uniform quadratic bound `r ≤ C * ‖η‖ ^ 2`. -/
theorem exists_unique_with_bound (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hcover_reg : ∀ x : g.D.Riem p, ((g.D.norm p).ν x).val ∈ g.D.reg →
      ∃ b : Patch g, ∃ z ∈ inner g p b, lift g p b z = x)
    (S : TargetFiberSpaces g) (hS : S.At p)
    (B : BundleData I g p)
    (Ysp : Type) [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp] [CompleteSpace Ysp]
    (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp) :
    ∃ C : ℝ, ∀ η : Ysp, ∃ h : g.Form p,
      (FormRealizes B RY η h ∧ ∃ r, r ≤ C * ‖η‖ ^ 2 ∧ g.TargetSq p h r) ∧
      ∀ h' : g.Form p, FormRealizes B RY η h' → (∃ r, g.TargetSq p h' r) → h' = h := by
  -- Step 1: Existence of a realizing element in `S.H p` for every `η : Ysp`
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hex : ∀ η : Ysp, ∃ x : S.H p, FormRealizes B RY η (S.form p x) := by
    intro η
    obtain ⟨H, hHcd, hHae, hcompat⟩ := exists_c1_reps hk B RY η
    have hHsob : ∀ a, IsChartSobolevVec (B.bundle.S.core a) (g.D.k - 1) 2 (H a) := by
      intro a i
      obtain ⟨G, hG⟩ := (RY.mem η).2 a i
      have hae_i : (fun y => RY.sec η a y i) =ᵐ[volume.restrict (B.bundle.S.core a)]
          (fun y => H a y i) :=
        (hHae a).mono fun y hy => congrFun hy i
      exact ⟨G, fun ab hab => ⟨chartWeakDerivWord_of_ae_eq hae_i (hG ab hab).1, (hG ab hab).2⟩⟩
    have hreal : FormRealizes B RY η (formOfRep B H) :=
      formOfRep_realizes hg hp B RY η H hHae hcompat
    have htsq : ∃ r, g.TargetSq p (formOfRep B H) r :=
      exists_targetSq hg hp B H hHcd hHsob hcompat
    obtain ⟨x, hx⟩ := (hS.1 (formOfRep B H)).mpr htsq
    exact ⟨x, by rwa [hx]⟩
  choose Tfun hTfun using hex
  -- Helper: `FormRealizes` is linear in `(η, h)`
  have hreal_add : ∀ {η₁ η₂ : Ysp} {h₁ h₂ : g.Form p},
      FormRealizes B RY η₁ h₁ → FormRealizes B RY η₂ h₂ →
      FormRealizes B RY (η₁ + η₂) (h₁ + h₂) := by
    intro η₁ η₂ h₁ h₂ hr₁ hr₂ a
    filter_upwards [hr₁ a, hr₂ a] with y hy₁ hy₂
    change (RY.sec (η₁ + η₂) a) y = _
    rw [map_add]
    change RY.sec η₁ a y + RY.sec η₂ a y =
      (B.e a ((B.bundle.S.chart a).symm y)).symm
        (h₁ (toRiem g p ((B.bundle.S.chart a).symm y)) (chartDir0 B a y) +
          h₂ (toRiem g p ((B.bundle.S.chart a).symm y)) (chartDir0 B a y))
    rw [map_add, hy₁, hy₂]; rfl
  have hreal_smul : ∀ {c : ℝ} {η : Ysp} {h : g.Form p},
      FormRealizes B RY η h → FormRealizes B RY (c • η) (c • h) := by
    intro c η h hr a
    filter_upwards [hr a] with y hy
    change (RY.sec (c • η) a) y = _
    rw [_root_.map_smul]
    change c • RY.sec η a y =
      (B.e a ((B.bundle.S.chart a).symm y)).symm
        (c • h (toRiem g p ((B.bundle.S.chart a).symm y)) (chartDir0 B a y))
    rw [_root_.map_smul, hy]; rfl
  -- Step 2: Package `Tfun` as a linear map `T : Ysp →ₗ[ℝ] S.H p`
  let T : Ysp →ₗ[ℝ] S.H p :=
    { toFun := Tfun
      map_add' := fun η₁ η₂ => by
        apply hS.2.2
        rw [map_add]
        exact target_form_unique hg hp hcover_reg B RY
          (hreal_add (hTfun η₁) (hTfun η₂)) (hTfun (η₁ + η₂))
          ⟨‖Tfun η₁ + Tfun η₂‖ ^ 2, by simpa only [map_add] using hS.2.1 (Tfun η₁ + Tfun η₂)⟩
          ⟨‖Tfun (η₁ + η₂)‖ ^ 2, hS.2.1 (Tfun (η₁ + η₂))⟩
      map_smul' := fun c η => by
        apply hS.2.2
        rw [_root_.map_smul]
        exact target_form_unique hg hp hcover_reg B RY
          (hreal_smul (hTfun η)) (hTfun (c • η))
          ⟨‖c • Tfun η‖ ^ 2, by simpa only [_root_.map_smul] using hS.2.1 (c • Tfun η)⟩
          ⟨‖Tfun (c • η)‖ ^ 2, hS.2.1 (Tfun (c • η))⟩ }
  -- Step 3: Prove the graph of `T` is closed
  have hclosed : IsClosed {q : Ysp × S.H p | T q.1 = q.2} :=
    closed_graph_of_realizing_map hg hp hcover_reg S hS B RY T hTfun
  -- Step 4: Apply Closed Graph Theorem to get the uniform quadratic bound
  obtain ⟨C_T, hC_T_nn, hT_bd⟩ := closed_graph_bound T hclosed
  refine ⟨C_T ^ 2, fun η => ?_⟩
  refine ⟨S.form p (T η), ⟨hTfun η, ‖T η‖ ^ 2, ?_, hS.2.1 (T η)⟩, fun h' hr' ht' => ?_⟩
  · calc ‖T η‖ ^ 2 ≤ (C_T * ‖η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hT_bd η) 2
      _ = C_T ^ 2 * ‖η‖ ^ 2 := by ring
  · exact target_form_unique hg hp hcover_reg B RY (hTfun η) hr' ⟨‖T η‖ ^ 2, hS.2.1 (T η)⟩ ht'

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target
end
