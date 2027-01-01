import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedOperatorParts
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression

/-!
# Antilinearity of `locResidual` and Punctured-Overlap Helpers

Packages `locResidual` as an `ℝ`-linear map `ℂ →ₗ[ℝ] I.V`, proves its `ℂ`-antilinearity for small
sections where parallel transport commutes with `J`, and provides small punctured-overlap helpers
(`eqOn_of_ae_eq_open`, `applySmooth_congr_of_eventuallyEq`, `isOpen_puncturedOverlap_of_atlas`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set MeasureTheory Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core

set_option maxHeartbeats 1200000

/-- `NodalPerturbation.pullback` is additive in the tangent vector slot. -/
lemma nodalPerturbation_pullback_add
    {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C] {m : ℕ}
    {F : NodalCurveFamily Mbar C m}
    {EM HM EC HC : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
    [ChartedSpace HM Mbar] [ChartedSpace HC C]
    {G : NodalGeometry F IM IC}
    {EX HX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {J : AlmostComplexStructure IX X}
    {r : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    (L : NodalPerturbation G J r E) (e : E) (s : Mbar) (t : Fin r → C)
    (ht : ∀ i, t i ∈ F.smoothLocus IM IC ∧ F.proj (t i) = s)
    (z : (G.norm s).surface.carrier) (x : X)
    (u v : TangentSpace 𝓘(ℝ, ℂ) z) :
    L.pullback e s t ht z x (u + v) =
      L.pullback e s t ht z x u + L.pullback e s t ht z x v := by
  unfold NodalPerturbation.pullback
  dsimp only
  split
  · rw [← map_add]
    congr 1
    apply Subtype.ext
    exact map_add _ u v
  · simp

/-- `NodalPerturbation.pullback` is `ℝ`-homogeneous in the tangent vector slot. -/
lemma nodalPerturbation_pullback_smul
    {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C] {m : ℕ}
    {F : NodalCurveFamily Mbar C m}
    {EM HM EC HC : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
    [ChartedSpace HM Mbar] [ChartedSpace HC C]
    {G : NodalGeometry F IM IC}
    {EX HX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {J : AlmostComplexStructure IX X}
    {r : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    (L : NodalPerturbation G J r E) (e : E) (s : Mbar) (t : Fin r → C)
    (ht : ∀ i, t i ∈ F.smoothLocus IM IC ∧ F.proj (t i) = s)
    (z : (G.norm s).surface.carrier) (x : X)
    (c : ℝ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    L.pullback e s t ht z x (c • v) = c • L.pullback e s t ht z x v := by
  unfold NodalPerturbation.pullback
  dsimp only
  split
  · rw [← _root_.map_smul]
    congr 1
    apply Subtype.ext
    exact _root_.map_smul _ c v
  · simp

/-- `locResidual p e pts hx h z` packaged as an `ℝ`-linear map `ℂ →ₗ[ℝ] I.V`. -/
def locResidualLinear {I : Context} {g : G I} (p : g.D.P) (e : g.D.S.E)
    (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (h : g.D.Riem p → I.V) (z : g.D.Riem p) : ℂ →ₗ[ℝ] I.V :=
  let q := (g.D.norm p).ν z
  let m := fun l => g.tube.exp (g.u p ((g.D.norm p).ν l)) (h l)
  let du : ℂ →ₗ[ℝ] I.V := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m z).toLinearMap
  let j : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun v => Complex.I * v
      map_add' := fun u v => mul_add _ _ _
      map_smul' := fun r v => by simp [Complex.real_smul]; ring }
  let J : I.V →ₗ[ℝ] I.V := (I.J.ac.endo (m z)).toLinearMap
  let L : ℂ →ₗ[ℝ] I.V :=
    { toFun := fun a => g.D.S.lam.pullback e (g.D.base p) (fun i => (pts i).val)
        (fun i => ⟨hx i, (pts i).property⟩) z (m z) a
      map_add' := fun u v =>
        nodalPerturbation_pullback_add g.D.S.lam e (g.D.base p) (fun i => (pts i).val)
          (fun i => ⟨hx i, (pts i).property⟩) z (m z) u v
      map_smul' := fun r v =>
        nodalPerturbation_pullback_smul g.D.S.lam e (g.D.base p) (fun i => (pts i).val)
          (fun i => ⟨hx i, (pts i).property⟩) z (m z) r v }
  (g.tube.pt (m z) (g.u p q)).toLinearMap.comp
    ((1 / 2 : ℝ) • (du + J.comp (du.comp j)) + L)

lemma locResidualLinear_apply {I : Context} {g : G I} (p : g.D.P) (e : g.D.S.E)
    (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (h : g.D.Riem p → I.V) (z : g.D.Riem p) (v : ℂ) :
    locResidualLinear p e pts hx h z v = locResidual p e pts hx h z v := by
  simp only [locResidualLinear, locResidual, gwResidual, antilinearPart,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe,
    LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- `locResidualLinear` is `ℂ`-antilinear whenever parallel transport commutes with `J`. -/
lemma locResidualLinear_antilinear {I : Context} {g : G I} (hg : g.Good) (p : g.D.P) (e : g.D.S.E)
    (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (h : g.D.Riem p → I.V) (z : g.D.Riem p)
    (ht : (g.tube.exp (g.u p ((g.D.norm p).ν z)) (h z), g.u p ((g.D.norm p).ν z)) ∈ g.tube.target)
    (v : ℂ) :
    locResidualLinear p e pts hx h z (Complex.I * v) =
      -I.J.ac.endo (g.u p ((g.D.norm p).ν z)) (locResidualLinear p e pts hx h z v) := by
  set q := (g.D.norm p).ν z
  set m := fun l => g.tube.exp (g.u p ((g.D.norm p).ν l)) (h l)
  set jz : ℂ → ℂ := (g.D.norm p).surface.j z
  set L : ℂ → I.V := fun a => g.D.S.lam.pullback e (g.D.base p) (fun i => (pts i).val)
    (fun i => ⟨hx i, (pts i).property⟩) z (m z) a
  have hjz : ∀ w : ℂ, jz w = Complex.I * w := fun _ => rfl
  have hanti1 :
      antilinearPart jz (⇑(I.J.ac.endo (m z)))
        (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m z)) (jz v) =
      -I.J.ac.endo (m z)
        (antilinearPart jz (⇑(I.J.ac.endo (m z)))
          (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m z)) v) := by
    refine isAntilinear_antilinearPart (I.J.ac.endo (m z)).toLinearMap (I.J.ac.sq (m z))
      (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m z)) (fun w => ?_) v
    have hjj : jz (jz w) = -w := by
      rw [hjz, hjz, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [hjj, map_neg]
  have hanti2 : L (jz v) = -I.J.ac.endo (m z) (L v) :=
    g.D.S.lam.pullback_antilinear e (g.D.base p) (fun i => (pts i).val)
      (fun i => ⟨hx i, (pts i).property⟩) z (m z) v
  have hgw :
      gwResidual jz (⇑(I.J.ac.endo (m z)))
        (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m z)) L (jz v) =
      -I.J.ac.endo (m z)
        (gwResidual jz (⇑(I.J.ac.endo (m z)))
          (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m z)) L v) := by
    unfold gwResidual
    rw [hanti1, hanti2, map_add, neg_add]
  have hptJ : ∀ w : I.V,
      g.tube.pt (m z) (g.u p q) (I.J.ac.endo (m z) w) =
        I.J.ac.endo (g.u p q) (g.tube.pt (m z) (g.u p q) w) :=
    fun w => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht).2.2.2 w).2
  rw [locResidualLinear_apply, locResidualLinear_apply, ← hjz v]
  show g.tube.pt (m z) (g.u p q)
      (gwResidual jz (⇑(I.J.ac.endo (m z))) (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m z)) L (jz v)) =
    -I.J.ac.endo (g.u p q) (g.tube.pt (m z) (g.u p q)
      (gwResidual jz (⇑(I.J.ac.endo (m z))) (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m z)) L v))
  rw [hgw, map_neg, hptJ]

/-- Two continuous functions on an open set of `PlaneCoord` that agree a.e. agree everywhere. -/
lemma eqOn_of_ae_eq_open {ι : Type*} {U : Set PlaneCoord} (hU : IsOpen U)
    {f g : PlaneCoord → ι → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hae : f =ᵐ[volume.restrict U] g) : ∀ y ∈ U, f y = g y := by
  intro y hy
  by_contra hne
  let V : Set PlaneCoord := U ∩ (fun w => f w - g w) ⁻¹' ({0}ᶜ)
  have hV_open : IsOpen V := (hf.sub hg).isOpen_inter_preimage hU isOpen_compl_singleton
  have hyV : y ∈ V := ⟨hy, sub_ne_zero.mpr hne⟩
  have hpos : 0 < volume V := hV_open.measure_pos volume ⟨y, hyV⟩
  have hsubU : V ⊆ U := fun _ hw => hw.1
  have hsubNe : V ⊆ {w | f w ≠ g w} := fun _ hw => sub_ne_zero.mp hw.2
  have hzero : volume.restrict U {w | f w ≠ g w} = 0 := by
    simpa [ae_iff] using hae
  have hle : volume V ≤ volume.restrict U {w | f w ≠ g w} := by
    rw [← Set.inter_eq_left.mpr hsubU, ← Measure.restrict_apply hV_open.measurableSet]
    exact measure_mono hsubNe
  rw [hzero] at hle
  exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)

/-- `applySmooth` at `y` depends only on the germ of the section at `y`. -/
lemma applySmooth_congr_of_eventuallyEq {ι : Type*} [Fintype ι] (L : ChartFirstOrder ι)
    {u₁ u₂ : PlaneCoord → ι → ℝ} {y : PlaneCoord} (heq : u₁ =ᶠ[𝓝 y] u₂) :
    L.applySmooth u₁ y = L.applySmooth u₂ y := by
  simp only [ChartFirstOrder.applySmooth, heq.eq_of_nhds, heq.fderiv_eq]

/-- `puncturedOverlap a b` is open for a separated atlas with open overlaps. -/
lemma isOpen_puncturedOverlap_of_atlas {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : CylindricalEllipticData ι) (hopen : D.S.HasOpenOverlaps)
    (hsep : D.S.IsSeparatedAtlas) (a b : D.A) :
    IsOpen (D.puncturedOverlap a b) := by
  have hEq : D.puncturedOverlap a b = D.S.overlap a b ∩ D.puncturedTarget a := by
    ext y
    constructor
    · rintro ⟨hyo, hne⟩
      exact ⟨hyo, hyo.1, hne⟩
    · rintro ⟨hyo, _, hne⟩
      exact ⟨hyo, hne⟩
  rw [hEq]
  exact (hopen a b).inter (D.isOpen_puncturedTarget_of_separated hsep a)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core
