import ImplicitAtlas.Specs.Full.GW.SmoothOrientStages
import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreOpStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom.GeomFamily
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.PullbackDiffeo
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT.BanachIFT
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.VarySmoothOne
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Open-Neighborhood Smoothness, Transversality, and Derivative Injectivity

Provides the open-neighborhood lemmas needed to upgrade the center witness in
`XT3_GW_REG_SMOOTH_ORIENT_CHART` to every point `v` in an open neighborhood `O' ∋ 0`:
1. `isClosed_bdry` and `tangent_eq_ker_in_chart` for a codimension-2 incidence divisor `Div`.
2. `exists_open_transverse_vary`: openness of `vary`-transversality to `Div` on compact `N`.
3. `exists_open_exp_deriv_inj`: openness of `mfderiv (c.exp (a.u (ν z))) (M.ξ u (ν z))` injectivity
   and membership in the `C¹` domain `O_exp` of `c.exp`.
4. `exists_open_b0_deriv_inj`: openness of `mfderiv triv.b₀ t` injectivity near `0`.
5. `exists_open_gamma_deriv_inj`: openness of `fderiv ℝ D.γ v` injectivity near `0`.
6. `nodes_empty_of_fibreDiffeo` and `transverse_of_fibreDiffeo`: fiberwise smoothness and
   transversality from `FibreDiffeo`.
7. `deriv_inj_at_point`: full derivative injectivity at every `v ∈ O'`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

private lemma contDiffOn_of_contMDiffOn_prod {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ × E₂ → F} {s : Set (E₁ × E₂)} {n : WithTop ℕ∞}
    (hf : ContMDiffOn (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, F) n f s) :
    ContDiffOn ℝ n f s := by
  have h := (contMDiffOn_iff.mp hf).2 (0 : E₁ × E₂) (0 : F)
  simpa [extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_symm,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, PartialEquiv.refl_source,
    PartialEquiv.refl_target] using h
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.OpenWitness

set_option maxHeartbeats 4000000

section Helpers

/-- On a finite-dimensional real normed space `E`, `L ↦ det L` is continuous on `E →L[ℝ] E`. -/
private theorem continuous_det_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Continuous (fun L : E →L[ℝ] E => LinearMap.det L.toLinearMap) := by
  let b := Module.finBasis ℝ E
  have heq : (fun L : E →L[ℝ] E => LinearMap.det L.toLinearMap) =
      fun L : E →L[ℝ] E =>
        ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i, LinearMap.toMatrix b b L.toLinearMap (σ i) i := by
    funext L
    rw [← LinearMap.det_toMatrix b L.toLinearMap, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine continuous_finset_sum _ fun σ _ =>
    continuous_const.mul (continuous_finset_prod _ fun i _ => ?_)
  let coord : E →ₗ[ℝ] ℝ := (Finsupp.lapply (σ i)).comp b.repr.toLinearMap
  have hentry : (fun L : E →L[ℝ] E => LinearMap.toMatrix b b L.toLinearMap (σ i) i) =
      fun L : E →L[ℝ] E => coord (L (b i)) := by
    funext L
    simp [coord, LinearMap.toMatrix_apply]
  rw [hentry]
  exact coord.continuous_of_finiteDimensional.comp
    (ContinuousLinearMap.apply ℝ E (b i)).continuous

/-- `1 ≤ ∞` in `WithTop ℕ∞`. -/
private lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

/-- On a finite-dimensional real normed space `E`, `det L ≠ 0 ↔ Function.Injective L`. -/
private theorem det_ne_zero_iff_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] E) :
    LinearMap.det L.toLinearMap ≠ 0 ↔ Function.Injective L := by
  let b := Module.finBasis ℝ E
  constructor
  · intro hne v₁ v₂ hv
    let M := LinearMap.toMatrix b b L.toLinearMap
    have hMdet : IsUnit M.det := by
      rw [isUnit_iff_ne_zero, LinearMap.det_toMatrix b L.toLinearMap]
      exact hne
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMdet
    have hrepr : ∀ v : E, ⇑(b.repr v) = M⁻¹.mulVec ⇑(b.repr (L v)) := fun v => by
      have h1 : M.mulVec ⇑(b.repr v) = ⇑(b.repr (L v)) :=
        LinearMap.toMatrix_mulVec_repr b b L.toLinearMap v
      rw [← h1, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    apply b.repr.injective
    ext i
    have h1 := congrFun (hrepr v₁) i
    have h2 := congrFun (hrepr v₂) i
    rw [h1, h2, hv]
  · intro hinj h0
    let e := LinearEquiv.ofBijective L.toLinearMap ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hcomp : e.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
      ext v; exact e.symm_apply_apply v
    have h1 : LinearMap.det (e.symm.toLinearMap.comp L.toLinearMap) = 1 := by
      rw [hcomp, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, mul_zero] at h1
    exact zero_ne_one h1

/-- Trivialization of the tangent bundle at `x₀` acts as the identity on the fiber over `x₀`. -/
private theorem trivAt_self_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    (x₀ : X) (w : V) :
    trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x₀ ⟨x₀, w⟩ = (x₀, w) := by
  change (x₀, tangentCoordChange 𝓘(ℝ, V) x₀ x₀ x₀ w) = (x₀, w)
  rw [tangentCoordChange_self (mem_extChartAt_source x₀)]

end Helpers

section DivisorGeometry

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]

/-- The boundary `Div.bdry` of a compact `IncidenceDivisor` in a Hausdorff target is closed. -/
theorem isClosed_bdry [T2Space X] (Div : IncidenceDivisor V X) : IsClosed Div.bdry := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  by_cases hcar : y ∈ Div.carrier
  · rcases Div.localModel y hcar with ⟨c, _, hyc, _, _, _, _, ⟨_, hno⟩ | ⟨hbd, _⟩⟩
    · exact Filter.mem_of_superset (c.open_source.mem_nhds hyc) fun y' hy' => (hno y' hy').2
    · exact absurd hbd hy
  · exact Filter.mem_of_superset (Div.compact.isClosed.isOpen_compl.mem_nhds hcar)
      fun y' hy' hbd => hy' (Div.bdry_subset hbd)

/-- Inside an interior adapted chart `(c, p)` of `Div`, the tangent space `Div.tangent y`
equals `ker (p ∘ d c_y)` at EVERY point `y ∈ c.source ∩ Div.carrier`, not only at the chart center. -/
theorem tangent_eq_ker_in_chart (Div : IncidenceDivisor V X)
    {c : PartialHomeomorph X V} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    {p : V →L[ℝ] ℝ × ℝ} (hp : Function.Surjective p)
    (hspec : ∀ y ∈ c.source, (y ∈ Div.carrier ↔ p (c y) = 0) ∧ y ∉ Div.bdry)
    {y : X} (hyc : y ∈ c.source) (hycar : y ∈ Div.carrier) :
    Div.tangent y = LinearMap.ker (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y)).toLinearMap := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := Div.manifold
  letI : FiniteDimensional ℝ V := Div.finite
  rcases Div.localModel y hycar with ⟨cy, hcy, hycy, py, hpy, _, htan_eq, hcase⟩
  have hy_nbdry : y ∉ Div.bdry := (hspec y hyc).2
  have hcy_spec : ∀ y' ∈ cy.source, y' ∈ Div.carrier ↔ py (cy y') = 0 := by
    rcases hcase with ⟨_, h1⟩ | ⟨hbd, _⟩
    · exact fun y' hy' => (h1 y' hy').1
    · exact absurd hbd hy_nbdry
  let a : V := cy y
  let g : V → V := fun v => c (cy.symm v)
  let U : Set V := cy.target ∩ cy.symm ⁻¹' (c.source ∩ cy.source)
  have hU_open : IsOpen U :=
    cy.continuousOn_invFun.isOpen_inter_preimage cy.open_target (c.open_source.inter cy.open_source)
  have haU : a ∈ U :=
    ⟨cy.map_source hycy, by simpa [a, cy.left_inv hycy] using ⟨hyc, hycy⟩⟩
  have hgc_contDiff : ContDiffOn ℝ ∞ g U := by
    have hmd : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ g U :=
      (contMDiffOn_of_mem_maximalAtlas hc).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hcy).mono inter_subset_left)
        fun v hv => hv.2.1
    exact contMDiffOn_iff_contDiffOn.mp hmd
  have hg_at : ContDiffAt ℝ ∞ g a := hgc_contDiff.contDiffAt (hU_open.mem_nhds haU)
  have hg_diff : DifferentiableAt ℝ g a := hg_at.differentiableAt one_le_infty
  let ginv : V → V := fun w => cy (c.symm w)
  have hginv_at : ContDiffAt ℝ ∞ ginv (c y) := by
    let V' : Set V := c.target ∩ c.symm ⁻¹' (cy.source ∩ c.source)
    have hV'_open : IsOpen V' :=
      c.continuousOn_invFun.isOpen_inter_preimage c.open_target (cy.open_source.inter c.open_source)
    have hcy_V' : c y ∈ V' :=
      ⟨c.map_source hyc, by simpa [c.left_inv hyc] using ⟨hycy, hyc⟩⟩
    have hmd : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ginv V' :=
      (contMDiffOn_of_mem_maximalAtlas hcy).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left)
        fun w hw => hw.2.1
    exact (contMDiffOn_iff_contDiffOn.mp hmd).contDiffAt (hV'_open.mem_nhds hcy_V')
  have hga : g a = c y := by simp [g, a, cy.left_inv hycy]
  have hcomp_id : (ginv ∘ g) =ᶠ[𝓝 a] id := by
    filter_upwards [hU_open.mem_nhds haU] with v hv
    simp only [Function.comp_apply, ginv, g, id_eq]
    rw [c.left_inv hv.2.1, cy.right_inv hv.1]
  have hdg_inj : Function.Injective (fderiv ℝ g a) := by
    have hcomp_fderiv : HasFDerivAt (ginv ∘ g)
        ((fderiv ℝ ginv (g a)).comp (fderiv ℝ g a)) a := by
      have h1 : DifferentiableAt ℝ ginv (g a) := by
        rw [hga]; exact hginv_at.differentiableAt one_le_infty
      exact h1.hasFDerivAt.comp a hg_diff.hasFDerivAt
    have hid_fderiv : HasFDerivAt (ginv ∘ g) (ContinuousLinearMap.id ℝ V) a :=
      (hasFDerivAt_id a).congr_of_eventuallyEq hcomp_id
    have heq := hcomp_fderiv.unique hid_fderiv
    intro v₁ v₂ h
    have h1 : ((fderiv ℝ ginv (g a)).comp (fderiv ℝ g a)) v₁ =
        ((fderiv ℝ ginv (g a)).comp (fderiv ℝ g a)) v₂ := by
      simp [h]
    rw [heq] at h1
    exact h1
  have hdg_surj : Function.Surjective (fderiv ℝ g a) :=
    LinearMap.injective_iff_surjective.mp hdg_inj
  have hcy_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) cy y := by
    have hsm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ cy cy.source :=
      contMDiffOn_of_mem_maximalAtlas hcy
    exact (hsm.contMDiffAt (cy.open_source.mem_nhds hycy)).mdifferentiableAt one_le_infty
  have hmf_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y =
      (fderiv ℝ g a).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cy y) := by
    have hev : c =ᶠ[𝓝 y] (g ∘ cy) := by
      filter_upwards [cy.open_source.mem_nhds hycy] with y' hy'
      simp [g, cy.left_inv hy']
    have hcomp : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (g ∘ cy) y
        ((fderiv ℝ g a).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cy y)) :=
      hg_diff.hasFDerivAt.hasMFDerivAt.comp y hcy_md.hasMFDerivAt
    exact (hcomp.congr_of_eventuallyEq hev).mfderiv
  have hker_le : LinearMap.ker py.toLinearMap ≤ LinearMap.ker (p.comp (fderiv ℝ g a)).toLinearMap := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change py v = 0 at hv
    have hpy_a : py a = 0 := (hcy_spec y hycy).mp hycar
    have hray_cont : Continuous (fun t : ℝ => a + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0_mem : (fun t : ℝ => a + t • v) 0 ∈ U := by simpa using haU
    have hev0 : (fun t : ℝ => p (g (a + t • v))) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ × ℝ) := by
      filter_upwards [(hU_open.preimage hray_cont).mem_nhds h0_mem] with t ht
      have hpy_t : py (cy (cy.symm (a + t • v))) = 0 := by
        rw [cy.right_inv ht.1, map_add, map_smul, hpy_a, hv, smul_zero, add_zero]
      have hcar_t : cy.symm (a + t • v) ∈ Div.carrier := (hcy_spec _ ht.2.2).mpr hpy_t
      exact (hspec _ ht.2.1).1.mp hcar_t
    have hray_fd : HasFDerivAt (fun t : ℝ => a + t • v)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v) 0 := by
      have hid : HasFDerivAt (fun t : ℝ => t) (ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) :=
        hasFDerivAt_id (0 : ℝ)
      have hconst : HasFDerivAt (fun _ : ℝ => a) (0 : ℝ →L[ℝ] V) (0 : ℝ) :=
        hasFDerivAt_const a (0 : ℝ)
      simpa [zero_add] using hconst.add (hid.smul_const v)
    have hcomp_fd : HasFDerivAt ((p ∘ g) ∘ fun t : ℝ => a + t • v)
        ((p.comp (fderiv ℝ g a)).comp
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v)) 0 := by
      have hp_fd : HasFDerivAt p p (g a) := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) p
      have h1 : HasFDerivAt (p ∘ g) (p.comp (fderiv ℝ g a)) (a + (0 : ℝ) • v) := by
        simpa [zero_smul, add_zero] using hp_fd.comp a hg_diff.hasFDerivAt
      exact h1.comp (0 : ℝ) hray_fd
    have hzero_fd : HasFDerivAt (fun t : ℝ => p (g (a + t • v))) (0 : ℝ →L[ℝ] ℝ × ℝ) 0 := by
      have hc0 : HasFDerivAt (fun _ : ℝ => (0 : ℝ × ℝ)) (0 : ℝ →L[ℝ] ℝ × ℝ) (0 : ℝ) :=
        hasFDerivAt_const (0 : ℝ × ℝ) (0 : ℝ)
      exact hc0.congr_of_eventuallyEq hev0
    have heq := congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => L 1) (hcomp_fd.unique hzero_fd)
    simpa using heq
  have hker_eq : LinearMap.ker py.toLinearMap = LinearMap.ker (p.comp (fderiv ℝ g a)).toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq hker_le
    have h1 := LinearMap.finrank_range_add_finrank_ker py.toLinearMap
    have h2 := LinearMap.finrank_range_add_finrank_ker (p.comp (fderiv ℝ g a)).toLinearMap
    have hr1 : LinearMap.range py.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hpy
    have hr2 : LinearMap.range (p.comp (fderiv ℝ g a)).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr (hp.comp hdg_surj)
    rw [hr1, finrank_top] at h1
    rw [hr2, finrank_top] at h2
    omega
  rw [htan_eq, hmf_eq]
  ext w
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  have hw := SetLike.ext_iff.mp hker_eq (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cy y w)
  simpa [LinearMap.mem_ker] using hw

end DivisorGeometry

section OpennessLemmas

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)}

/-- Openness of `vary`-transversality to `setup.S.stab.D` on the compact normalization `N`. -/
theorem exists_open_transverse_vary (setup : SmoothSliceSetup x)
    {R₁ : Set setup.M.U} (hR₁_open : IsOpen R₁) (h0R₁ : (0 : setup.M.U) ∈ R₁)
    (hvary : letI := J.ac.manifold
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 𝓘(ℝ, V) (1 : ℕ)
        (fun q : setup.a.val.domain.curve.N × setup.M.U =>
          vary setup.ch.toCoordinates q.2 (setup.a.val.domain.curve.ν q.1))
        (Set.univ ×ˢ R₁)) :
    letI := J.ac.manifold
    ∃ U_tr : Set setup.M.U, IsOpen U_tr ∧ (0 : setup.M.U) ∈ U_tr ∧ U_tr ⊆ R₁ ∧
      (∀ u ∈ U_tr, ∀ z : setup.a.val.domain.curve.N,
        vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z) ∉ setup.S.stab.D.bdry) ∧
      (∀ u ∈ U_tr, ∀ z : setup.a.val.domain.curve.N,
        vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z) ∈ setup.S.stab.D.carrier →
        LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
          (fun z' => vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z')) z).toLinearMap ⊔
          setup.S.stab.D.tangent (vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z)) = ⊤) := by
  classical
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : FiniteDimensional ℝ V := J.ac.finite
  letI : T2Space X := W.hausdorff
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ setup.a.val.domain.curve.N :=
    setup.a.val.domain.curve.surface.smooth
  letI : CompactSpace setup.a.val.domain.curve.N :=
    setup.a.val.domain.curve.surface.compact
  let Div := setup.S.stab.D
  let F : setup.a.val.domain.curve.N × setup.M.U → X :=
    fun q => vary setup.ch.toCoordinates q.2 (setup.a.val.domain.curve.ν q.1)
  have hF_c1 : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 𝓘(ℝ, V) 1 F (Set.univ ×ˢ R₁) := by
    exact_mod_cast hvary
  have hF_cont : ContinuousOn F (Set.univ ×ˢ R₁) := hF_c1.continuousOn
  have hbdry_open : IsOpen ((Set.univ ×ˢ R₁) ∩ F ⁻¹' Div.bdryᶜ) :=
    hF_cont.isOpen_inter_preimage (isOpen_univ.prod hR₁_open) (isClosed_bdry Div).isOpen_compl
  have hbdry_sub : (Set.univ : Set setup.a.val.domain.curve.N) ×ˢ ({0} : Set setup.M.U) ⊆
      (Set.univ ×ˢ R₁) ∩ F ⁻¹' Div.bdryᶜ := by
    rintro ⟨z, u⟩ ⟨_, rfl⟩
    refine ⟨⟨mem_univ _, h0R₁⟩, ?_⟩
    show vary setup.ch.toCoordinates 0 (setup.a.val.domain.curve.ν z) ∉ Div.bdry
    rw [vary_zero]
    intro hmem
    have : setup.a.val.domain.curve.ν z ∈ setup.a.val.u ⁻¹' Div.bdry := hmem
    rw [setup.S.stab.transverse.2.1] at this
    exact this
  obtain ⟨W_N, U_bdry, _, hUbdry_open, hWN_sub, h0_Ubdry, htube_bdry⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hbdry_open hbdry_sub
  have hloc : ∀ z₀ : setup.a.val.domain.curve.N,
      ∃ (Wz : Set setup.a.val.domain.curve.N) (Uz : Set setup.M.U),
        IsOpen Wz ∧ z₀ ∈ Wz ∧ IsOpen Uz ∧ (0 : setup.M.U) ∈ Uz ∧ Uz ⊆ R₁ ∧
        ∀ z ∈ Wz, ∀ u ∈ Uz, F (z, u) ∈ Div.carrier →
          LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z' => F (z', u)) z).toLinearMap ⊔
            Div.tangent (F (z, u)) = ⊤ := by
    intro z₀
    by_cases hcar : F (z₀, 0) ∈ Div.carrier
    · have hy₀_eq : F (z₀, 0) = setup.a.val.u (setup.a.val.domain.curve.ν z₀) := by
        show vary setup.ch.toCoordinates 0 (setup.a.val.domain.curve.ν z₀) = _
        rw [vary_zero]
      have hy₀_nbdry : F (z₀, 0) ∉ Div.bdry :=
        (htube_bdry (⟨hWN_sub (mem_univ z₀), h0_Ubdry (mem_singleton 0)⟩ :
          (z₀, (0 : setup.M.U)) ∈ W_N ×ˢ U_bdry)).2
      rcases Div.localModel (F (z₀, 0)) hcar with ⟨c, hc, hy₀c, p, hp, _, _, hcase⟩
      have hcspec : ∀ y ∈ c.source, (y ∈ Div.carrier ↔ p (c y) = 0) ∧ y ∉ Div.bdry := by
        rcases hcase with ⟨_, h1⟩ | ⟨hbd, _⟩
        · exact h1
        · exact absurd hbd hy₀_nbdry
      let eN := chartAt ℂ z₀
      let w₀ : ℂ := eN z₀
      let Ω_NU : Set (setup.a.val.domain.curve.N × setup.M.U) :=
        ((eN.source ×ˢ R₁) ∩ F ⁻¹' c.source)
      have hΩ_open : IsOpen Ω_NU :=
        (hF_cont.mono (prod_mono (subset_univ _) Subset.rfl)).isOpen_inter_preimage
          (eN.open_source.prod hR₁_open) c.open_source
      have hz₀_Ω : (z₀, (0 : setup.M.U)) ∈ Ω_NU :=
        ⟨⟨mem_chart_source ℂ z₀, h0R₁⟩, hy₀c⟩
      let H : ℂ × setup.M.U → ℝ × ℝ := fun q => p (c (F (eN.symm q.1, q.2)))
      let S_wU : Set (ℂ × setup.M.U) :=
        (eN.target ×ˢ R₁) ∩ (fun q : ℂ × setup.M.U => (eN.symm q.1, q.2)) ⁻¹' Ω_NU
      have hSwU_open : IsOpen S_wU := by
        have hcont_symm : ContinuousOn (fun q : ℂ × setup.M.U => (eN.symm q.1, q.2))
            (eN.target ×ˢ R₁) :=
          (eN.continuousOn_invFun.comp continuousOn_fst fun _ h => h.1).prod continuousOn_snd
        exact hcont_symm.isOpen_inter_preimage (eN.open_target.prod hR₁_open) hΩ_open
      have hw₀_SwU : (w₀, (0 : setup.M.U)) ∈ S_wU := by
        refine ⟨⟨mem_chart_target ℂ z₀, h0R₁⟩, ?_⟩
        show (eN.symm (eN z₀), (0 : setup.M.U)) ∈ Ω_NU
        rwa [eN.left_inv (mem_chart_source ℂ z₀)]
      have hH_c1 : ContDiffOn ℝ 1 H S_wU := by
        have heN_inv : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U))
            (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 1
            (fun q : ℂ × setup.M.U => (eN.symm q.1, q.2)) S_wU := by
          have h1 : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 𝓘(ℝ, ℂ) 1
              (fun q : ℂ × setup.M.U => eN.symm q.1) S_wU :=
            ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀) (n := ∞)).of_le one_le_infty).comp
              contMDiffOn_fst fun _ h => h.1.1
          exact h1.prod_mk contMDiffOn_snd
        have hF_comp : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 𝓘(ℝ, V) 1
            (fun q : ℂ × setup.M.U => F (eN.symm q.1, q.2)) S_wU :=
          hF_c1.comp heN_inv fun q hq => ⟨mem_univ _, hq.1.2⟩
        have hc_sm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) 1 c c.source :=
          (contMDiffOn_of_mem_maximalAtlas hc).of_le one_le_infty
        have hc_comp : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 𝓘(ℝ, V) 1
            (fun q : ℂ × setup.M.U => c (F (eN.symm q.1, q.2))) S_wU :=
          hc_sm.comp hF_comp fun q hq => hq.2.2
        exact p.contDiff.contDiffOn.comp (contDiffOn_of_contMDiffOn_prod hc_comp)
          fun _ _ => mem_univ _
      let inl : ℂ →L[ℝ] ℂ × setup.M.U := ContinuousLinearMap.inl ℝ ℂ setup.M.U
      let dw : ℂ × setup.M.U → (ℂ →L[ℝ] ℝ × ℝ) := fun q => (fderiv ℝ H q).comp inl
      have hdw_cont : ContinuousOn dw S_wU := by
        have hfd_cont : ContinuousOn (fderiv ℝ H) S_wU :=
          hH_c1.continuousOn_fderiv_of_isOpen hSwU_open le_rfl
        exact ((ContinuousLinearMap.compL ℝ ℂ (ℂ × setup.M.U) (ℝ × ℝ)).flip inl).continuous.comp_continuousOn
          hfd_cont
      have hdw_at : ∀ q ∈ S_wU,
          dw q = (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (eN.symm q.1, q.2)))).comp
            ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z' => F (z', q.2)) (eN.symm q.1)).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN.symm q.1)) := by
        intro q hq
        have hH_fd : HasFDerivAt H (fderiv ℝ H q) q :=
          ((hH_c1.differentiableOn le_rfl).differentiableAt (hSwU_open.mem_nhds hq)).hasFDerivAt
        have hslice_fd : HasFDerivAt (fun w' : ℂ => H (w', q.2)) (dw q) q.1 := by
          have hpair : HasFDerivAt (fun w' : ℂ => (w', q.2)) inl q.1 :=
            (hasFDerivAt_id q.1).prod (hasFDerivAt_const q.2 q.1)
          exact hH_fd.comp q.1 hpair
        have heN_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN.symm q.1 :=
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀) (n := ∞)).contMDiffAt
            (eN.open_target.mem_nhds hq.1.1)).mdifferentiableAt one_le_infty
        have hFz_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z' => F (z', q.2)) (eN.symm q.1) := by
          have h1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 1
              (fun z' => (z', q.2)) (eN.symm q.1) :=
            contMDiffAt_id.prod_mk contMDiffAt_const
          have h2 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 𝓘(ℝ, V) 1 F (eN.symm q.1, q.2) :=
            hF_c1.contMDiffAt ((isOpen_univ.prod hR₁_open).mem_nhds ⟨mem_univ _, hq.1.2⟩)
          exact (h2.comp (eN.symm q.1) h1).mdifferentiableAt le_rfl
        have hc_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (eN.symm q.1, q.2)) :=
          ((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
            (c.open_source.mem_nhds hq.2.2)).mdifferentiableAt one_le_infty
        have hchain : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (fun w' : ℂ => H (w', q.2)) q.1
            ((p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (eN.symm q.1, q.2)))).comp
              ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z' => F (z', q.2)) (eN.symm q.1)).comp
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN.symm q.1))) := by
          have h1 := hFz_md.hasMFDerivAt.comp q.1 heN_md.hasMFDerivAt
          have h2 := hc_md.hasMFDerivAt.comp q.1 h1
          have h3 := p.hasFDerivAt.hasMFDerivAt.comp q.1 h2
          simpa [Function.comp_def, H, ContinuousLinearMap.comp_assoc] using h3
        have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (fun w' : ℂ => H (w', q.2)) q.1 = dw q :=
          hslice_fd.hasMFDerivAt.mfderiv
        rw [← h1, hchain.mfderiv]
      have hdw0_surj : Function.Surjective (dw (w₀, 0)) := by
        have heN0 : eN.symm w₀ = z₀ := eN.left_inv (mem_chart_source ℂ z₀)
        have heN_surj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN.symm w₀ : ℂ →L[ℝ] ℂ) := by
          have hinv : id =ᶠ[𝓝 w₀] (eN ∘ eN.symm) := by
            filter_upwards [eN.open_target.mem_nhds (mem_chart_target ℂ z₀)] with w hw
            exact (eN.right_inv hw).symm
          have heN_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN (eN.symm w₀) :=
            ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := z₀) (n := ∞)).contMDiffAt
              (eN.open_source.mem_nhds (by rw [heN0]; exact mem_chart_source ℂ z₀))).mdifferentiableAt one_le_infty
          have heNs_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN.symm w₀ :=
            ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀) (n := ∞)).contMDiffAt
              (eN.open_target.mem_nhds (mem_chart_target ℂ z₀))).mdifferentiableAt one_le_infty
          have hcomp := (heN_md.hasMFDerivAt.comp w₀ heNs_md.hasMFDerivAt).congr_of_eventuallyEq hinv
          have heq : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN (eN.symm w₀)).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN.symm w₀) = ContinuousLinearMap.id ℝ ℂ := by
            rw [← hcomp.mfderiv, mfderiv_id]; rfl
          have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN.symm w₀ : ℂ →L[ℝ] ℂ) := by
            intro v₁ v₂ h
            have h1 := congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN (eN.symm w₀)) h
            have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v₁) heq
            have h3 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v₂) heq
            exact h2.symm.trans (h1.trans h3)
          exact (LinearMap.injective_iff_surjective (V := ℂ)
            (f := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN.symm w₀ : ℂ →L[ℝ] ℂ).toLinearMap)).mp hinj
        have htrans0 : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
            (fun z' => F (z', 0)) z₀).toLinearMap ⊔ Div.tangent (F (z₀, 0)) = ⊤ := by
          have htr := (setup.S.stab.transverse.2.2 (setup.a.val.domain.curve.ν z₀)
            (by rwa [← hy₀_eq])).2
          rw [normalDerivative_surjective_iff] at htr
          have hbr : branchAt setup.a.val.domain (setup.a.val.domain.curve.ν z₀) = z₀ :=
            branchAt_unique setup.a.val.domain _
              (setup.S.stab.transverse.2.2 _ (by rwa [← hy₀_eq])).1 z₀ rfl
          have hF0 : (fun z' => F (z', 0)) = setup.a.val.u ∘ setup.a.val.domain.curve.ν := by
            funext z'; show vary setup.ch.toCoordinates 0 (setup.a.val.domain.curve.ν z') = _
            rw [vary_zero]; rfl
          rw [hF0, hy₀_eq]
          have hcd_eq : ∀ (z₁ z₂ : setup.a.val.domain.curve.N) (hz : z₁ = z₂),
              LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
                (setup.a.val.u ∘ setup.a.val.domain.curve.ν) z₁).toLinearMap ⊔
                Div.tangent (setup.a.val.u (setup.a.val.domain.curve.ν z₀)) = ⊤ →
              LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
                (setup.a.val.u ∘ setup.a.val.domain.curve.ν) z₂).toLinearMap ⊔
                Div.tangent (setup.a.val.u (setup.a.val.domain.curve.ν z₀)) = ⊤ := by
            rintro z₁ _ rfl h; exact h
          exact hcd_eq (branchAt setup.a.val.domain (setup.a.val.domain.curve.ν z₀)) z₀ hbr htr
        have htan0 : Div.tangent (F (z₀, 0)) =
            LinearMap.ker (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z₀, 0)))).toLinearMap :=
          tangent_eq_ker_in_chart Div hc hp hcspec hy₀c hcar
        have hpc_surj : Function.Surjective (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z₀, 0)))) := by
          have hmc_surj : Function.Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z₀, 0))) := by
            have hc_sm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c c.source :=
              contMDiffOn_of_mem_maximalAtlas hc
            have hcs_sm : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c.symm c.target :=
              contMDiffOn_symm_of_mem_maximalAtlas hc
            have hmd1 := (hc_sm.contMDiffAt (c.open_source.mem_nhds hy₀c)).mdifferentiableAt one_le_infty
            have hmd2 := (hcs_sm.contMDiffAt (c.open_target.mem_nhds (c.map_source hy₀c))).mdifferentiableAt one_le_infty
            have hinv : id =ᶠ[𝓝 (c (F (z₀, 0)))] (c ∘ c.symm) := by
              filter_upwards [c.open_target.mem_nhds (c.map_source hy₀c)] with w hw
              exact (c.right_inv hw).symm
            have h1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c (c.symm (c (F (z₀, 0)))) := by
              rwa [c.left_inv hy₀c]
            have hcomp := (h1.hasMFDerivAt.comp (c (F (z₀, 0))) hmd2.hasMFDerivAt).congr_of_eventuallyEq hinv
            have heq : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z₀, 0))).comp
                (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c.symm (c (F (z₀, 0)))) = ContinuousLinearMap.id ℝ V := by
              have h := hcomp.mfderiv
              rw [c.left_inv hy₀c, mfderiv_id] at h
              exact h.symm
            intro w
            refine ⟨mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c.symm (c (F (z₀, 0))) w, ?_⟩
            simpa using congrArg (fun L : V →L[ℝ] V => L w) heq
          exact hp.comp hmc_surj
        intro y
        obtain ⟨v, rfl⟩ := hpc_surj y
        obtain ⟨w₁, ⟨t, rfl⟩, w₂, hw₂, hv_eq⟩ := Submodule.mem_sup.mp
          (show v ∈ LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
            (fun z' => F (z', 0)) z₀).toLinearMap ⊔ Div.tangent (F (z₀, 0)) by
            rw [htrans0]; exact Submodule.mem_top)
        rw [htan0, LinearMap.mem_ker] at hw₂
        obtain ⟨s, hs⟩ := heN_surj t
        refine ⟨s, ?_⟩
        have hdw_eval : dw (w₀, 0) s =
            (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z₀, 0))))
              ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z' => F (z', 0)) z₀)
                ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN.symm w₀ : ℂ →L[ℝ] ℂ) s)) := by
          rw [hdw_at (w₀, 0) hw₀_SwU]
          simp only [ContinuousLinearMap.comp_apply]
          have haux : ∀ (z₁ : setup.a.val.domain.curve.N) (hz : z₁ = z₀) (t' : ℂ),
              (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z₁, 0))))
                ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z' => F (z', 0)) z₁) t') =
              (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z₀, 0))))
                ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z' => F (z', 0)) z₀) t') := by
            rintro _ rfl _; rfl
          exact haux (eN.symm w₀) heN0 _
        rw [hdw_eval, hs, ← hv_eq, map_add]
        have hw₂' : (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z₀, 0)))) w₂ = 0 := hw₂
        rw [hw₂', add_zero]
        rfl
      let compE : (ℂ →L[ℝ] ℝ × ℝ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
        (ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) ℂ) Complex.equivRealProdCLM.symm.toContinuousLinearMap
      let detFun : ℂ × setup.M.U → ℝ := fun q => LinearMap.det (compE (dw q)).toLinearMap
      have hdet_cont : ContinuousOn detFun S_wU :=
        continuous_det_clm.comp_continuousOn (compE.continuous.comp_continuousOn hdw_cont)
      have hdet0 : detFun (w₀, 0) ≠ 0 := by
        refine (det_ne_zero_iff_injective (compE (dw (w₀, 0)))).mpr ?_
        have hsurj : Function.Surjective (compE (dw (w₀, 0))) :=
          Complex.equivRealProdCLM.symm.surjective.comp hdw0_surj
        exact LinearMap.injective_iff_surjective.mpr hsurj
      have hdet_open : IsOpen (S_wU ∩ detFun ⁻¹' {0}ᶜ) :=
        hdet_cont.isOpen_inter_preimage hSwU_open isClosed_singleton.isOpen_compl
      obtain ⟨Vw, Uz, hVw_open, hUz_open, hw₀_Vw, h0_Uz, hprod_sub⟩ :=
        isOpen_prod_iff.mp hdet_open w₀ 0 ⟨hw₀_SwU, hdet0⟩
      let Wz : Set setup.a.val.domain.curve.N := eN.source ∩ eN ⁻¹' Vw
      have hWz_open : IsOpen Wz := eN.isOpen_inter_preimage hVw_open
      have hz₀_Wz : z₀ ∈ Wz := ⟨mem_chart_source ℂ z₀, hw₀_Vw⟩
      have hUz_R₁ : Uz ⊆ R₁ := fun u hu =>
        (hprod_sub (⟨hw₀_Vw, hu⟩ : (w₀, u) ∈ Vw ×ˢ Uz)).1.1.2
      refine ⟨Wz, Uz, hWz_open, hz₀_Wz, hUz_open, h0_Uz, hUz_R₁, fun z hz u hu hcar_zu => ?_⟩
      have hq : (eN z, u) ∈ S_wU ∩ detFun ⁻¹' {0}ᶜ := hprod_sub ⟨hz.2, hu⟩
      have hdet_ne : detFun (eN z, u) ≠ 0 := hq.2
      have hdw_surj : Function.Surjective (dw (eN z, u)) := by
        have hcomp_inj : Function.Injective (compE (dw (eN z, u))) :=
          (det_ne_zero_iff_injective (compE (dw (eN z, u)))).mp hdet_ne
        have hcomp_surj : Function.Surjective (compE (dw (eN z, u))) :=
          LinearMap.injective_iff_surjective.mp hcomp_inj
        intro y
        obtain ⟨v, hv⟩ := hcomp_surj (Complex.equivRealProdCLM.symm y)
        exact ⟨v, Complex.equivRealProdCLM.symm.injective hv⟩
      have heNz : eN.symm (eN z) = z := eN.left_inv hz.1
      have hFzu_c : F (z, u) ∈ c.source := by
        have hmem : F (eN.symm (eN z), u) ∈ c.source := hq.1.2.2
        rwa [heNz] at hmem
      have htan_zu : Div.tangent (F (z, u)) =
          LinearMap.ker (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z, u)))).toLinearMap :=
        tangent_eq_ker_in_chart Div hc hp hcspec hFzu_c hcar_zu
      rw [htan_zu]
      apply top_unique
      intro v _
      obtain ⟨s, hs⟩ := hdw_surj ((p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z, u)))) v)
      rw [hdw_at (eN z, u) hq.1] at hs
      simp only [ContinuousLinearMap.comp_apply] at hs
      have hauxz : ∀ (z₁ : setup.a.val.domain.curve.N) (hz₁ : z₁ = z) (t' : ℂ),
          p ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z₁, u)))
            ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z' => F (z', u)) z₁) t')) =
          p ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z, u)))
            ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z' => F (z', u)) z) t')) := by
        rintro _ rfl _; rfl
      let t : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eN.symm (eN z) s
      have hs' : p ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z, u)))
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z' => F (z', u)) z) t)) =
          p ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z, u))) v) :=
        (hauxz (eN.symm (eN z)) heNz t).symm.trans hs
      let w₁ : TangentSpace 𝓘(ℝ, V) (F (z, u)) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z' => F (z', u)) z t
      refine Submodule.mem_sup.mpr ⟨w₁, ⟨t, rfl⟩, v - w₁, ?_, by abel⟩
      rw [LinearMap.mem_ker]
      show (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (F (z, u)))) (v - w₁) = 0
      rw [map_sub, sub_eq_zero]
      exact hs'.symm
    · have hcar_open : IsOpen ((Set.univ ×ˢ R₁) ∩ F ⁻¹' Div.carrierᶜ) :=
        hF_cont.isOpen_inter_preimage (isOpen_univ.prod hR₁_open) Div.compact.isClosed.isOpen_compl
      obtain ⟨Wz, Uz, hWz_open, hUz_open, hz₀_Wz, h0_Uz, hprod_sub⟩ :=
        isOpen_prod_iff.mp hcar_open z₀ 0 ⟨⟨mem_univ z₀, h0R₁⟩, hcar⟩
      have hUz_R₁ : Uz ⊆ R₁ := fun u hu =>
        (hprod_sub (⟨hz₀_Wz, hu⟩ : (z₀, u) ∈ Wz ×ˢ Uz)).1.2
      exact ⟨Wz, Uz, hWz_open, hz₀_Wz, hUz_open, h0_Uz, hUz_R₁, fun z hz u hu hmem =>
        absurd hmem (hprod_sub ⟨hz, hu⟩).2⟩
  choose Wz Uz hWz_open hz_Wz hUz_open h0_Uz hUz_R₁ htr_loc using hloc
  obtain ⟨finN, hcovN⟩ := isCompact_univ.elim_finite_subcover Wz hWz_open
    (fun z _ => mem_iUnion.mpr ⟨z, hz_Wz z⟩)
  let U_tr : Set setup.M.U := R₁ ∩ U_bdry ∩ ⋂ z ∈ finN, Uz z
  have hUtr_open : IsOpen U_tr :=
    (hR₁_open.inter hUbdry_open).inter (isOpen_biInter_finset fun z _ => hUz_open z)
  have h0_Utr : (0 : setup.M.U) ∈ U_tr :=
    ⟨⟨h0R₁, h0_Ubdry (mem_singleton 0)⟩, mem_iInter₂.mpr fun z _ => h0_Uz z⟩
  refine ⟨U_tr, hUtr_open, h0_Utr, fun u hu => hu.1.1,
    fun u hu z => (htube_bdry (⟨hWN_sub (mem_univ z), hu.1.2⟩ : (z, u) ∈ W_N ×ˢ U_bdry)).2,
    fun u hu z hcar => ?_⟩
  obtain ⟨z₀, hz₀_fin, hz_W⟩ := mem_iUnion₂.mp (hcovN (mem_univ z))
  exact htr_loc z₀ z hz_W u (mem_iInter₂.mp hu.2 z₀ hz₀_fin) hcar

/-- Openness of `mfderiv (c.exp (a.u (ν z))) (M.ξ u (ν z))` injectivity AND membership in a `C¹`
neighborhood `O_exp` of the zero section, uniformly for `u` in an open neighborhood `U_exp ∋ 0`. -/
theorem exists_open_exp_deriv_inj (setup : SmoothSliceSetup x) :
    letI := J.ac.manifold
    ∃ (O_exp : Set (TangentBundle 𝓘(ℝ, V) X)) (U_exp : Set setup.M.U),
      IsOpen O_exp ∧
      ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) 1
        (fun p : TangentBundle 𝓘(ℝ, V) X => setup.ch.exp p.1 p.2) O_exp ∧
      IsOpen U_exp ∧ (0 : setup.M.U) ∈ U_exp ∧
      (∀ u ∈ U_exp, ∀ z : setup.a.val.domain.curve.N,
        (⟨setup.a.val.u (setup.a.val.domain.curve.ν z),
          setup.M.ξ u (setup.a.val.domain.curve.ν z)⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O_exp) ∧
      (∀ u ∈ U_exp, ∀ z : setup.a.val.domain.curve.N,
        Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
          (fun v : V => setup.ch.exp (setup.a.val.u (setup.a.val.domain.curve.ν z)) v)
          (setup.M.ξ u (setup.a.val.domain.curve.ν z)))) := by
  classical
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : FiniteDimensional ℝ V := J.ac.finite
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ setup.a.val.domain.curve.N :=
    setup.a.val.domain.curve.surface.smooth
  letI : CompactSpace setup.a.val.domain.curve.N :=
    setup.a.val.domain.curve.surface.compact
  let c := setup.ch.toCoordinates
  obtain ⟨O_exp, hO_exp_open, h0_Oexp, hexp_c1_nat⟩ := exists_exp_open_one setup.M c
  have hexp_c1 : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) 1
      (fun p : TangentBundle 𝓘(ℝ, V) X => c.exp p.1 p.2) O_exp := by
    exact_mod_cast hexp_c1_nat
  let S_inj : Set (TangentBundle 𝓘(ℝ, V) X) :=
    {p | p ∈ O_exp ∧
      Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v : V => c.exp p.1 v) p.2)}
  let O_inj : Set (TangentBundle 𝓘(ℝ, V) X) := interior S_inj
  have hO_open : IsOpen O_inj := isOpen_interior
  have h0_O : ∀ x₀ : X, (⟨x₀, (0 : V)⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O_inj := by
    intro x₀
    rw [mem_interior_iff_mem_nhds]
    let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x₀
    let eX := chartAt V x₀
    have hx₀_e : x₀ ∈ e.baseSet := mem_chart_source V x₀
    have hp₀_e : (⟨x₀, (0 : V)⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ e.source := e.mem_source.2 hx₀_e
    have hp₀_exp : c.exp x₀ 0 = x₀ := c.based x₀
    let U_TB : Set (TangentBundle 𝓘(ℝ, V) X) :=
      (e.source ∩ O_exp) ∩ (fun p : TangentBundle 𝓘(ℝ, V) X => c.exp p.1 p.2) ⁻¹' eX.source
    have hUTB_open : IsOpen U_TB :=
      (hexp_c1.continuousOn.mono inter_subset_right).isOpen_inter_preimage
        (e.open_source.inter hO_exp_open) eX.open_source
    have hp₀_UTB : (⟨x₀, (0 : V)⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ U_TB :=
      ⟨⟨hp₀_e, h0_Oexp x₀⟩, by show c.exp x₀ 0 ∈ eX.source; rw [hp₀_exp]; exact mem_chart_source V x₀⟩
    let G : V × V → V := fun q =>
      let p : TangentBundle 𝓘(ℝ, V) X := e.toPartialHomeomorph.symm (eX.symm q.1, q.2)
      eX (c.exp p.1 p.2)
    let S_VV : Set (V × V) :=
      (eX.target ×ˢ Set.univ) ∩
        (fun q : V × V => e.toPartialHomeomorph.symm (eX.symm q.1, q.2)) ⁻¹' U_TB
    have hsymm_sm : ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent 1
        (fun q : V × V => e.toPartialHomeomorph.symm (eX.symm q.1, q.2))
        (eX.target ×ˢ Set.univ) := by
      have h1 : ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, V)) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 1
          (fun q : V × V => (eX.symm q.1, q.2)) (eX.target ×ˢ Set.univ) :=
        (((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := x₀) (n := ∞)).of_le one_le_infty).comp
          contMDiffOn_fst fun _ h => h.1).prod_mk contMDiffOn_snd
      exact ((Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e).of_le one_le_infty).comp h1
        fun q hq => e.mem_target.2 (eX.map_target hq.1)
    have hSVV_open : IsOpen S_VV :=
      hsymm_sm.continuousOn.isOpen_inter_preimage (eX.open_target.prod isOpen_univ) hUTB_open
    have he_p₀ : e ⟨x₀, (0 : V)⟩ = (x₀, (0 : V)) := trivAt_self_apply x₀ 0
    have hq₀_SVV : (eX x₀, (0 : V)) ∈ S_VV := by
      refine ⟨⟨mem_chart_target V x₀, mem_univ _⟩, ?_⟩
      change e.toPartialHomeomorph.symm (eX.symm (eX x₀), (0 : V)) ∈ U_TB
      rw [eX.left_inv hx₀_e]
      have hinv := e.toPartialHomeomorph.left_inv hp₀_e
      change e.toPartialHomeomorph.symm (e ⟨x₀, (0 : V)⟩) = _ at hinv
      rw [he_p₀] at hinv
      rw [hinv]
      exact hp₀_UTB
    have hG_c1 : ContDiffOn ℝ 1 G S_VV := by
      have h1 : ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) 1
          (fun q : V × V =>
            let p := e.toPartialHomeomorph.symm (eX.symm q.1, q.2)
            c.exp p.1 p.2) S_VV :=
        hexp_c1.comp (hsymm_sm.mono inter_subset_left) fun _ hq => hq.2.1.2
      have h2 : ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) 1 G S_VV :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := x₀) (n := ∞)).of_le one_le_infty).comp h1
          fun _ hq => hq.2.2
      exact contDiffOn_of_contMDiffOn_prod h2
    let inr : V →L[ℝ] V × V := ContinuousLinearMap.inr ℝ V V
    let dw : V × V → (V →L[ℝ] V) := fun q => (fderiv ℝ G q).comp inr
    have hdw_cont : ContinuousOn dw S_VV := by
      have hfd_cont : ContinuousOn (fderiv ℝ G) S_VV :=
        hG_c1.continuousOn_fderiv_of_isOpen hSVV_open le_rfl
      exact ((ContinuousLinearMap.compL ℝ V (V × V) V).flip inr).continuous.comp_continuousOn hfd_cont
    have hdw_rel : ∀ p : TangentBundle 𝓘(ℝ, V) X, p ∈ U_TB →
        let q : V × V := (eX p.1, (e p).2)
        q ∈ S_VV ∧
        dw q = (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eX (c.exp p.1 p.2)).comp
          ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp p.1 w) p.2).comp
            (tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1).toContinuousLinearMap) := by
      intro p hp
      have hp1 : p.1 ∈ eX.source := e.mem_source.1 hp.1.1
      have hp1_ext : p.1 ∈ (extChartAt 𝓘(ℝ, V) x₀).source := by
        simpa [extChartAt_source] using hp1
      have hq_mem : (eX p.1, (e p).2) ∈ S_VV := by
        refine ⟨⟨eX.map_source hp1, mem_univ _⟩, ?_⟩
        change e.toPartialHomeomorph.symm (eX.symm (eX p.1), (e p).2) ∈ U_TB
        rw [eX.left_inv hp1]
        have hfst : (e p).1 = p.1 := e.proj_toFun p hp.1.1
        have hpair : (p.1, (e p).2) = e p := by rw [← hfst]
        rw [hpair]
        have hinv := e.toPartialHomeomorph.left_inv hp.1.1
        change e.toPartialHomeomorph.symm (e p) = p at hinv
        rw [hinv]
        exact hp
      refine ⟨hq_mem, ?_⟩
      let q : V × V := (eX p.1, (e p).2)
      let v_p : V := p.2
      have hG_fd : HasFDerivAt G (fderiv ℝ G q) q :=
        ((hG_c1.differentiableOn le_rfl).differentiableAt (hSVV_open.mem_nhds hq_mem)).hasFDerivAt
      have hslice : HasFDerivAt (fun w' : V => G (q.1, w')) (dw q) q.2 := by
        have hpair : HasFDerivAt (fun w' : V => (q.1, w')) inr q.2 :=
          (hasFDerivAt_const q.1 q.2).prod (hasFDerivAt_id q.2)
        exact hG_fd.comp q.2 hpair
      have hG_eq : (fun w' : V => G (q.1, w')) =
          fun w' : V => eX (c.exp p.1 (tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1 w')) := by
        funext w'
        dsimp only [G, q]
        rw [eX.left_inv hp1]
        have hsymm_eq : e.toPartialHomeomorph.symm (p.1, w') =
            ⟨p.1, tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1 w'⟩ := by
          have hmem : (⟨p.1, tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1 w'⟩ :
              TangentBundle 𝓘(ℝ, V) X) ∈ e.source := e.mem_source.2 hp1
          have hev : e ⟨p.1, tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1 w'⟩ = (p.1, w') := by
            change (p.1, tangentCoordChange 𝓘(ℝ, V) p.1 x₀ p.1
              (tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1 w')) = (p.1, w')
            congr 1
            rw [tangentCoordChange_comp ⟨⟨hp1_ext, mem_extChartAt_source p.1⟩, hp1_ext⟩,
              tangentCoordChange_self hp1_ext]
          have hinv := e.toPartialHomeomorph.left_inv hmem
          change e.toPartialHomeomorph.symm (e ⟨p.1, tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1 w'⟩) = _ at hinv
          rw [hev] at hinv
          exact hinv
        rw [hsymm_eq]
      have hcc_q2 : tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1 q.2 = v_p := by
        have h1 : (e p).2 = tangentCoordChange 𝓘(ℝ, V) p.1 x₀ p.1 v_p := rfl
        change tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1 (e p).2 = v_p
        rw [h1, tangentCoordChange_comp ⟨⟨mem_extChartAt_source p.1, hp1_ext⟩, mem_extChartAt_source p.1⟩,
          tangentCoordChange_self (mem_extChartAt_source p.1)]
      have hexp_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp p.1 w) v_p := by
        let ep := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) p.1
        have hpair : ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 1 (fun w : V => (p.1, w)) v_p :=
          contMDiffAt_const.prod_mk contMDiffAt_id
        have h1 : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent 1
            ep.toPartialHomeomorph.symm (p.1, v_p) :=
          ((Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) ep).of_le one_le_infty).contMDiffAt
            (ep.open_target.mem_nhds (ep.mem_target.2 (mem_chart_source V p.1)))
        have hmk : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent 1
            (fun w : V => (⟨p.1, w⟩ : TangentBundle 𝓘(ℝ, V) X)) v_p := by
          have heq : (fun w : V => (⟨p.1, w⟩ : TangentBundle 𝓘(ℝ, V) X)) =
              fun w => ep.toPartialHomeomorph.symm (p.1, w) := by
            funext w
            have hsrc : (⟨p.1, w⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ ep.source :=
              ep.mem_source.2 (mem_chart_source V p.1)
            have hinv := ep.toPartialHomeomorph.left_inv hsrc
            change ep.toPartialHomeomorph.symm (ep ⟨p.1, w⟩) = _ at hinv
            rw [trivAt_self_apply p.1 w] at hinv
            exact hinv.symm
          rw [heq]
          exact h1.comp v_p hpair
        have hexp_at : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) 1
            (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) ⟨p.1, v_p⟩ :=
          hexp_c1.contMDiffAt (hO_exp_open.mem_nhds hp.1.2)
        exact (hexp_at.comp v_p hmk).mdifferentiableAt le_rfl
      have heX_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) eX (c.exp p.1 v_p) :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := x₀) (n := ∞)).contMDiffAt
          (eX.open_source.mem_nhds hp.2)).mdifferentiableAt one_le_infty
      let Lcc : V →L[ℝ] V := (tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1).toContinuousLinearMap
      have hchain : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w' : V => G (q.1, w')) q.2
          ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eX (c.exp p.1 v_p)).comp
            ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp p.1 w) v_p).comp Lcc)) := by
        rw [hG_eq]
        have h1 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp p.1 w) (Lcc q.2)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp p.1 w) v_p) := by
          change HasMFDerivAt _ _ _ (tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1 q.2) _
          rw [hcc_q2]
          exact hexp_md.hasMFDerivAt
        have h2 := h1.comp q.2 Lcc.hasFDerivAt.hasMFDerivAt
        have h3 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) eX (c.exp p.1 (Lcc q.2))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eX (c.exp p.1 v_p)) := by
          change HasMFDerivAt _ _ _ (c.exp p.1 (tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1 q.2)) _
          rw [hcc_q2]
          exact heX_md.hasMFDerivAt
        simpa [Function.comp_def, ContinuousLinearMap.comp_assoc] using h3.comp q.2 h2
      rw [← hslice.hasMFDerivAt.mfderiv, hchain.mfderiv]
    have hdet_cont : ContinuousOn (fun q => LinearMap.det (dw q).toLinearMap) S_VV :=
      continuous_det_clm.comp_continuousOn hdw_cont
    have hdet0 : LinearMap.det (dw (eX x₀, (0 : V))).toLinearMap ≠ 0 := by
      have hrel0 := (hdw_rel ⟨x₀, (0 : V)⟩ hp₀_UTB).2
      rw [he_p₀] at hrel0
      have hmf_eX_inj : Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eX (c.exp x₀ 0)) := by
        rw [hp₀_exp]
        have h1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) eX x₀ :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := x₀) (n := ∞)).contMDiffAt
            (eX.open_source.mem_nhds (mem_chart_source V x₀))).mdifferentiableAt one_le_infty
        have h2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) eX.symm (eX x₀) :=
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := x₀) (n := ∞)).contMDiffAt
            (eX.open_target.mem_nhds (mem_chart_target V x₀))).mdifferentiableAt one_le_infty
        have hinv : id =ᶠ[𝓝 x₀] (eX.symm ∘ eX) := by
          filter_upwards [eX.open_source.mem_nhds (mem_chart_source V x₀)] with z hz
          exact (eX.left_inv hz).symm
        have hcomp := (h2.hasMFDerivAt.comp x₀ h1.hasMFDerivAt).congr_of_eventuallyEq hinv
        have heq : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eX.symm (eX x₀)).comp
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eX x₀) = ContinuousLinearMap.id ℝ V := by
          rw [← hcomp.mfderiv, mfderiv_id]; rfl
        intro w₁ w₂ h
        have h' := congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eX.symm (eX x₀)) h
        have h2 := congrArg (fun L : V →L[ℝ] V => L w₁) heq
        have h3 := congrArg (fun L : V →L[ℝ] V => L w₂) heq
        exact h2.symm.trans (h'.trans h3)
      have h0_inj : Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp x₀ w) (0 : V)) := by
        intro v₁ v₂ h
        have h1 := c.linearization x₀ v₁
        have h2 := c.linearization x₀ v₂
        rw [← h1, ← h2, h]
      refine (det_ne_zero_iff_injective (dw (eX x₀, (0 : V)))).mpr ?_
      rw [hrel0]
      have hcc_id : (tangentCoordChange 𝓘(ℝ, V) x₀ x₀ x₀).toContinuousLinearMap =
          ContinuousLinearMap.id ℝ V := by
        ext v; exact tangentCoordChange_self (I := 𝓘(ℝ, V)) (mem_extChartAt_source x₀)
      rw [hcc_id, ContinuousLinearMap.comp_id]
      exact hmf_eX_inj.comp h0_inj
    have hmap_cont : ContinuousOn (fun p : TangentBundle 𝓘(ℝ, V) X => (eX p.1, (e p).2)) U_TB := by
      have he_cont : ContinuousOn e U_TB :=
        e.continuousOn_toFun.mono (inter_subset_left.trans inter_subset_left)
      have h1 : ContinuousOn (fun p : TangentBundle 𝓘(ℝ, V) X => eX p.1) U_TB := by
        have h1' : ContinuousOn (fun p : TangentBundle 𝓘(ℝ, V) X => eX (e p).1) U_TB :=
          eX.continuousOn.comp (continuous_fst.comp_continuousOn he_cont) fun p hp => by
            rw [e.coe_fst hp.1.1]; exact e.mem_source.1 hp.1.1
        refine h1'.congr fun p hp => ?_
        exact congrArg eX (e.coe_fst hp.1.1).symm
      have h2 : ContinuousOn (fun p : TangentBundle 𝓘(ℝ, V) X => (e p).2) U_TB :=
        continuous_snd.comp_continuousOn he_cont
      exact h1.prod h2
    have hSdet_open : IsOpen (S_VV ∩ (fun q => LinearMap.det (dw q).toLinearMap) ⁻¹' {0}ᶜ) :=
      hdet_cont.isOpen_inter_preimage hSVV_open isClosed_singleton.isOpen_compl
    have hW_open : IsOpen (U_TB ∩ (fun p : TangentBundle 𝓘(ℝ, V) X => (eX p.1, (e p).2)) ⁻¹'
        (S_VV ∩ (fun q => LinearMap.det (dw q).toLinearMap) ⁻¹' {0}ᶜ)) :=
      hmap_cont.isOpen_inter_preimage hUTB_open hSdet_open
    have hp₀_W : (⟨x₀, (0 : V)⟩ : TangentBundle 𝓘(ℝ, V) X) ∈
        U_TB ∩ (fun p : TangentBundle 𝓘(ℝ, V) X => (eX p.1, (e p).2)) ⁻¹'
          (S_VV ∩ (fun q => LinearMap.det (dw q).toLinearMap) ⁻¹' {0}ᶜ) := by
      refine ⟨hp₀_UTB, ?_⟩
      change (eX x₀, (e ⟨x₀, (0 : V)⟩).2) ∈
        S_VV ∩ (fun q => LinearMap.det (dw q).toLinearMap) ⁻¹' {0}ᶜ
      rw [he_p₀]
      exact ⟨hq₀_SVV, hdet0⟩
    refine Filter.mem_of_superset (hW_open.mem_nhds hp₀_W) ?_
    rintro p ⟨hp_UTB, _, hdet_ne⟩
    refine ⟨hp_UTB.1.2, ?_⟩
    have hp1 : p.1 ∈ eX.source := e.mem_source.1 hp_UTB.1.1
    have hp1_ext : p.1 ∈ (extChartAt 𝓘(ℝ, V) x₀).source := by
      simpa [extChartAt_source] using hp1
    have hrel := (hdw_rel p hp_UTB).2
    have hdw_inj : Function.Injective (dw (eX p.1, (e p).2)) :=
      (det_ne_zero_iff_injective (dw (eX p.1, (e p).2))).mp hdet_ne
    have hcc_surj : Function.Surjective (tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1).toContinuousLinearMap := by
      intro v
      refine ⟨tangentCoordChange 𝓘(ℝ, V) p.1 x₀ p.1 v, ?_⟩
      change tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1 (tangentCoordChange 𝓘(ℝ, V) p.1 x₀ p.1 v) = v
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source p.1, hp1_ext⟩, mem_extChartAt_source p.1⟩,
        tangentCoordChange_self (mem_extChartAt_source p.1)]
    intro v₁ v₂ h
    obtain ⟨w₁, rfl⟩ := hcc_surj v₁
    obtain ⟨w₂, rfl⟩ := hcc_surj v₂
    have hdw_eq : dw (eX p.1, (e p).2) w₁ = dw (eX p.1, (e p).2) w₂ := by
      rw [hrel]
      change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eX (c.exp p.1 p.2))
          ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp p.1 w) p.2)
            ((tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1).toContinuousLinearMap w₁)) =
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) eX (c.exp p.1 p.2))
          ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp p.1 w) p.2)
            ((tangentCoordChange 𝓘(ℝ, V) x₀ p.1 p.1).toContinuousLinearMap w₂))
      rw [h]
    have hw_eq := hdw_inj hdw_eq
    rw [hw_eq]
  let M := setup.M
  have hloc : ∀ z : setup.a.val.domain.curve.N, ∃ i : Fin M.H.count, ∃ r : ℝ, 0 < r ∧
      z ∈ (M.H.coord i).source ∧ closedBall (M.H.coord i z) r ⊆ M.H.core i := fun z => by
    obtain ⟨i, hz, hc⟩ := M.H.covers z
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (M.H.isOpen i) _ hc
    exact ⟨i, ρ / 2, half_pos hρ, hz, (closedBall_subset_ball (half_lt_self hρ)).trans hsub⟩
  choose idx r hr hsrc hball using hloc
  have hsmall : ∀ z : setup.a.val.domain.curve.N, ∃ δ : ℝ, 0 < δ ∧ ∀ t : M.U, ‖t‖ < δ →
      ∀ y ∈ ball (M.H.coord (idx z) z) (r z),
        Coords.liftPoint M (idx z) (y, fun j => M.H.source (M.ξ t) (idx z) j y) ∈ O_inj := by
    intro z
    have hK : IsCompact (closedBall (M.H.coord (idx z) z) (r z)) := isCompact_closedBall _ _
    have hclB : closure (ball (M.H.coord (idx z) z) (r z)) ⊆
        closedBall (M.H.coord (idx z) z) (r z) := closure_ball_subset_closedBall
    have hrc : EL.IsChartRelCompact (ball (M.H.coord (idx z) z) (r z)) (M.H.core (idx z)) :=
      ⟨hK.of_isClosed_subset isClosed_closure hclB, hclB.trans (hball z)⟩
    obtain ⟨C, hC, hC'⟩ :=
      EL.Impl.SobolevChartEmbedding.InteriorEstimate.interiorChartEstimate
        (M.H.core (idx z)) (M.H.isOpen (idx z)) setup.k 0 (ENNReal.ofReal setup.p)
        (Coords.sobolevExponent M) (Coords.pointwise_zero M)
        (ball (M.H.coord (idx z) z) (r z)) isOpen_ball hrc
    obtain ⟨ε, hε, htube⟩ := Coords.exists_tube M (idx z) hO_open h0_O hK (hball z)
    refine ⟨ε / (C + 1), div_pos hε (by linarith), fun t ht y hy => ?_⟩
    refine htube y (ball_subset_closedBall hy) _ ((pi_norm_lt_iff hε).2 fun j => ?_)
    have hs := (M.source (M.ξ t)).1 ⟨t, rfl⟩ (idx z) j
    have hc0 : ContDiffOn ℝ (0 : ℕ) (M.H.source (M.ξ t) (idx z) j) (M.H.core (idx z)) := by
      exact_mod_cast contDiffOn_zero.2 hs.2
    have hb := (hC' _ hs.1 hc0 y (subset_closure hy)).1
    calc ‖M.H.source (M.ξ t) (idx z) j y‖
        ≤ C * EL.chartSobolevNorm (M.H.core (idx z)) setup.k (ENNReal.ofReal setup.p)
            (M.H.source (M.ξ t) (idx z) j) := hb
      _ ≤ C * ‖t‖ := mul_le_mul_of_nonneg_left (Coords.norm_component_le M t (idx z) j) hC.le
      _ ≤ (C + 1) * ‖t‖ := by nlinarith [norm_nonneg t]
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left ht (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith : C + 1 ≠ 0)
  choose δ hδ hin using hsmall
  have hopen : ∀ z : setup.a.val.domain.curve.N, IsOpen ((M.H.coord (idx z)).source ∩
      M.H.coord (idx z) ⁻¹' ball (M.H.coord (idx z) z) (r z)) :=
    fun z => (M.H.coord (idx z)).isOpen_inter_preimage isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen
    (fun z _ => mem_iUnion.2 ⟨z, hsrc z, mem_ball_self (hr z)⟩)
  let U_exp : Set M.U := ⋂ z ∈ s, ball (0 : M.U) (δ z)
  have hUexp_open : IsOpen U_exp := isOpen_biInter_finset fun _ _ => isOpen_ball
  have h0_Uexp : (0 : M.U) ∈ U_exp := mem_iInter₂.2 fun z _ => mem_ball_self (hδ z)
  have hUexp_mem : ∀ u ∈ U_exp, ∀ z : setup.a.val.domain.curve.N,
      (⟨setup.a.val.u (setup.a.val.domain.curve.ν z),
        M.ξ u (setup.a.val.domain.curve.ν z)⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ S_inj := by
    intro u hu z
    obtain ⟨z₀, hz₀, hz_mem⟩ := mem_iUnion₂.1 (hs (mem_univ z))
    have hu_lt : ‖u‖ < δ z₀ := mem_ball_zero_iff.1 (mem_iInter₂.1 hu z₀ hz₀)
    have hmem := hin z₀ u hu_lt (M.H.coord (idx z₀) z) hz_mem.2
    have hlp : Coords.liftPoint M (idx z₀)
        (M.H.coord (idx z₀) z, fun j => M.H.source (M.ξ u) (idx z₀) j (M.H.coord (idx z₀) z)) =
        ⟨setup.a.val.u (setup.a.val.domain.curve.ν z), M.ξ u (setup.a.val.domain.curve.ν z)⟩ :=
      Coords.liftPoint_eq M (idx z₀) (fun w => M.ξ u (setup.a.val.domain.curve.ν w))
        hz_mem.1 (hball z₀ (ball_subset_closedBall hz_mem.2))
    rw [hlp] at hmem
    exact interior_subset hmem
  exact ⟨O_exp, U_exp, hO_exp_open, hexp_c1, hUexp_open, h0_Uexp,
    fun u hu z => (hUexp_mem u hu z).1, fun u hu z => (hUexp_mem u hu z).2⟩

/-- Openness of `mfderiv triv.b₀ t` injectivity near `0`. -/
theorem exists_open_b0_deriv_inj (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup) :
    ∃ Ω_d : Set (BaseModel g (n + setup.S.stab.ℓ)),
      IsOpen Ω_d ∧ (0 : BaseModel g (n + setup.S.stab.ℓ)) ∈ Ω_d ∧ Ω_d ⊆ triv.Ω_B ∧
      ∀ t ∈ Ω_d, Function.Injective
        (mfderiv 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
          𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) triv.b₀ t) := by
  let EB := BaseModel g (n + setup.S.stab.ℓ)
  letI : IsManifold 𝓘(ℝ, EB) ∞ setup.S.P.B := isManifold_real_of_complex
  let eB := chartAt EB setup.S.s
  let Ω₁ : Set EB := triv.Ω_B ∩ triv.b₀ ⁻¹' eB.source
  have hΩ₁_open : IsOpen Ω₁ :=
    triv.contMDiffOn_b₀.continuousOn.isOpen_inter_preimage triv.isOpen_Ω_B eB.open_source
  have h0_Ω₁ : (0 : EB) ∈ Ω₁ :=
    ⟨triv.zero_mem_Ω_B, by show triv.b₀ 0 ∈ eB.source; rw [triv.b₀_zero]; exact mem_chart_source EB _⟩
  let f : EB → EB := fun t => eB (triv.b₀ t)
  have hf_c1 : ContDiffOn ℝ 1 f Ω₁ := by
    have h1 : ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EB) 1 f Ω₁ :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, EB)) (x := setup.S.s) (n := ∞)).of_le one_le_infty).comp
        (triv.contMDiffOn_b₀.mono inter_subset_left) fun _ h => h.2
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hdet_cont : ContinuousOn (fun t => LinearMap.det (fderiv ℝ f t).toLinearMap) Ω₁ :=
    continuous_det_clm.comp_continuousOn (hf_c1.continuousOn_fderiv_of_isOpen hΩ₁_open le_rfl)
  have hrel : ∀ t ∈ Ω₁,
      fderiv ℝ f t = (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) eB (triv.b₀ t)).comp
        (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) triv.b₀ t) := by
    intro t ht
    have hmd_b : MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB) triv.b₀ t :=
      (triv.contMDiffOn_b₀.contMDiffAt (triv.isOpen_Ω_B.mem_nhds ht.1)).mdifferentiableAt le_rfl
    have hmd_e : MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB) eB (triv.b₀ t) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, EB)) (x := setup.S.s) (n := ∞)).contMDiffAt
        (eB.open_source.mem_nhds ht.2)).mdifferentiableAt one_le_infty
    have hfd_f : HasFDerivAt f (fderiv ℝ f t) t :=
      ((hf_c1.differentiableOn le_rfl).differentiableAt (hΩ₁_open.mem_nhds ht)).hasFDerivAt
    have hcomp := hmd_e.hasMFDerivAt.comp t hmd_b.hasMFDerivAt
    exact hfd_f.hasMFDerivAt.mfderiv.symm.trans hcomp.mfderiv
  have hdet0 : LinearMap.det (fderiv ℝ f 0).toLinearMap ≠ 0 := by
    refine (det_ne_zero_iff_injective (fderiv ℝ f 0)).mpr ?_
    rw [hrel 0 h0_Ω₁]
    have hme_inj : Function.Injective (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) eB (triv.b₀ 0)) := by
      have h0e : triv.b₀ 0 ∈ eB.source := h0_Ω₁.2
      have h1 : MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB) eB (triv.b₀ 0) :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, EB)) (x := setup.S.s) (n := ∞)).contMDiffAt
          (eB.open_source.mem_nhds h0e)).mdifferentiableAt one_le_infty
      have h2 : MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB) eB.symm (eB (triv.b₀ 0)) :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EB)) (x := setup.S.s) (n := ∞)).contMDiffAt
          (eB.open_target.mem_nhds (eB.map_source h0e))).mdifferentiableAt one_le_infty
      have hinv : id =ᶠ[𝓝 (triv.b₀ 0)] (eB.symm ∘ eB) := by
        filter_upwards [eB.open_source.mem_nhds h0e] with y hy
        exact (eB.left_inv hy).symm
      have hcomp := (h2.hasMFDerivAt.comp (triv.b₀ 0) h1.hasMFDerivAt).congr_of_eventuallyEq hinv
      have heq : (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) eB.symm (eB (triv.b₀ 0))).comp
          (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) eB (triv.b₀ 0)) = ContinuousLinearMap.id ℝ EB := by
        rw [← hcomp.mfderiv, mfderiv_id]; rfl
      intro v₁ v₂ h
      have h' := congrArg (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) eB.symm (eB (triv.b₀ 0))) h
      have h2' := congrArg (fun L : EB →L[ℝ] EB => L v₁) heq
      have h3' := congrArg (fun L : EB →L[ℝ] EB => L v₂) heq
      exact h2'.symm.trans (h'.trans h3')
    exact hme_inj.comp triv.mfderiv_b₀_inj
  let Ω_d : Set EB := Ω₁ ∩ (fun t => LinearMap.det (fderiv ℝ f t).toLinearMap) ⁻¹' {0}ᶜ
  refine ⟨Ω_d, hdet_cont.isOpen_inter_preimage hΩ₁_open isClosed_singleton.isOpen_compl,
    ⟨h0_Ω₁, hdet0⟩, fun _ ht => ht.1.1, fun t ht v₁ v₂ hv => ?_⟩
  have hf_inj : Function.Injective (fderiv ℝ f t) :=
    (det_ne_zero_iff_injective (fderiv ℝ f t)).mp ht.2
  apply hf_inj
  change (fderiv ℝ f t) v₁ = (fderiv ℝ f t) v₂
  rw [hrel t ht.1]
  exact congrArg (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) eB (triv.b₀ t)) hv

/-- Openness of `fderiv ℝ D.γ v` injectivity near `0` (via a Hahn-Banach left inverse and
continuity of the determinant on `Par m`). -/
theorem exists_open_gamma_deriv_inj {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {B : Set E} {F : E → H} {m : ℕ} (D : BanachIFTData B F m) :
    ∃ O_inj : Set (SmoothOrient.Par m), IsOpen O_inj ∧ (0 : SmoothOrient.Par m) ∈ O_inj ∧
      O_inj ⊆ D.O ∧ ∀ v ∈ O_inj, Function.Injective (fderiv ℝ D.γ v) := by
  let T₀ : SmoothOrient.Par m →L[ℝ] E := fderiv ℝ D.γ 0
  let R : Submodule ℝ E := LinearMap.range T₀.toLinearMap
  let eR : SmoothOrient.Par m ≃ₗ[ℝ] R := LinearEquiv.ofInjective T₀.toLinearMap D.deriv_inj
  haveI : FiniteDimensional ℝ R := Module.Finite.equiv eR
  let invCLM : R →L[ℝ] SmoothOrient.Par m :=
    { toLinearMap := eR.symm.toLinearMap
      cont := eR.symm.toLinearMap.continuous_of_finiteDimensional }
  let b := Module.finBasis ℝ (SmoothOrient.Par m)
  have hext : ∀ i, ∃ g : E →L[ℝ] ℝ,
      ∀ y : R, g y = b.coord i (invCLM y) := by
    intro i
    let fi : R →L[ℝ] ℝ :=
      { toLinearMap := (b.coord i).comp eR.symm.toLinearMap
        cont := ((b.coord i).comp eR.symm.toLinearMap).continuous_of_finiteDimensional }
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq R fi
    exact ⟨g, fun y => hg y⟩
  choose g hg using hext
  let L : E →L[ℝ] SmoothOrient.Par m := ∑ i, (g i).smulRight (b i)
  have hL_left : L.comp T₀ = ContinuousLinearMap.id ℝ (SmoothOrient.Par m) := by
    apply ContinuousLinearMap.ext
    intro δ
    change (∑ i, (g i).smulRight (b i)) (T₀ δ) = δ
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    have hmem : T₀ δ ∈ R := ⟨δ, rfl⟩
    have hterm : ∀ i, g i (T₀ δ) = b.repr δ i := fun i => by
      have h1 := hg i ⟨T₀ δ, hmem⟩
      have h2 : invCLM ⟨T₀ δ, hmem⟩ = δ := eR.symm_apply_apply δ
      rw [h1, h2]; rfl
    simp_rw [hterm]
    exact b.sum_repr δ
  have hfd_cont : ContinuousOn (fderiv ℝ D.γ) D.O :=
    D.contDiffOn_γ.continuousOn_fderiv_of_isOpen D.isOpen_O le_rfl
  let compL : (SmoothOrient.Par m →L[ℝ] E) →L[ℝ] (SmoothOrient.Par m →L[ℝ] SmoothOrient.Par m) :=
    ContinuousLinearMap.compL ℝ (SmoothOrient.Par m) E (SmoothOrient.Par m) L
  let detFun : SmoothOrient.Par m → ℝ :=
    fun v => LinearMap.det (compL (fderiv ℝ D.γ v)).toLinearMap
  have hdet_cont : ContinuousOn detFun D.O :=
    (continuous_det_clm.comp compL.continuous).comp_continuousOn hfd_cont
  have hdet0 : detFun 0 ≠ 0 := by
    change LinearMap.det (L.comp T₀).toLinearMap ≠ 0
    rw [hL_left]
    simp
  let O_inj : Set (SmoothOrient.Par m) := D.O ∩ detFun ⁻¹' {0}ᶜ
  refine ⟨O_inj, hdet_cont.isOpen_inter_preimage D.isOpen_O isClosed_singleton.isOpen_compl,
    ⟨D.zero_mem_O, hdet0⟩, inter_subset_left, fun v hv => ?_⟩
  have hcomp_inj : Function.Injective (L.comp (fderiv ℝ D.γ v)) :=
    (det_ne_zero_iff_injective (L.comp (fderiv ℝ D.γ v))).mp hv.2
  intro δ₁ δ₂ hδ
  exact hcomp_inj (congrArg L hδ)

/-- Every fibre over `b ∈ fd.V_B` has empty nodal set. -/
theorem nodes_empty_of_fibreDiffeo (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup)
    (fd : FibreDiffeo setup triv) {b : setup.S.P.B} (hb : b ∈ fd.V_B)
    (r : StableThickened J β α)
    (h : MarkedCurve.Iso r.val.domain (dropAux (setup.S.P.obj b).val)) :
    r.val.domain.curve.nodes = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨z₁, z₂, hne, hz₁, hz₂⟩
  let q₁ := setup.S.P.norm b (h.lift z₁)
  let q₂ := setup.S.P.norm b (h.lift z₂)
  have hν_eq : (setup.S.P.geom.norm b).ν q₁ = (setup.S.P.geom.norm b).ν q₂ := by
    have h1 : (setup.S.P.geom.norm b).ν q₁ = setup.S.P.realise b (h.hom (r.val.domain.curve.ν z₁)) := by
      rw [h.hom_ν z₁]; exact (setup.S.P.descent b (h.lift z₁)).symm
    have h2 : (setup.S.P.geom.norm b).ν q₂ = setup.S.P.realise b (h.hom (r.val.domain.curve.ν z₂)) := by
      rw [h.hom_ν z₂]; exact (setup.S.P.descent b (h.lift z₂)).symm
    rw [h1, h2, hz₁, hz₂]
  have hsm := (fd.fibre_smooth b hb ((setup.S.P.geom.norm b).ν q₁).val
    ((setup.S.P.geom.norm b).ν q₁).property).1
  have hq_eq : q₁ = q₂ := (setup.S.P.geom.norm b).unique_lift q₁ q₂ hsm hν_eq
  exact hne (h.lift.injective ((setup.S.P.norm b).injective hq_eq))

/-- Transversality `TransverseToDivisor setup.S.stab.D r.val.domain r.val.u` on a smooth fibre
over `w` from `FibreDiffeo` and `vary`-transversality. -/
theorem transverse_of_fibreDiffeo (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup)
    (geom : SmoothBanachOpGeom setup triv) (fd : FibreDiffeo setup triv)
    {w : ParamSpace setup} (hwB : w ∈ geom.B_geom) (hw1 : w.1 ∈ fd.Ω₀)
    (r : StableThickened J β α)
    (h : MarkedCurve.Iso r.val.domain (dropAux (setup.S.P.obj (geom.b w)).val))
    (hr_u : ∀ c, r.val.u c = geom.U (w, (setup.S.P.realise (geom.b w) (h.hom c)).val))
    (hsm_r : r.val.domain.curve.IsSmooth 𝓘(ℝ, V) r.val.u)
    (hbdry : ∀ z : setup.a.val.domain.curve.N,
      vary setup.ch.toCoordinates w.2.1 (setup.a.val.domain.curve.ν z) ∉ setup.S.stab.D.bdry)
    (hmark : ∀ i : Fin n,
      geom.U (w, setup.S.P.F.mark (Fin.castAdd setup.S.stab.ℓ i) (geom.b w)) ∉ setup.S.stab.D.carrier)
    (htrans : letI := J.ac.manifold
      ∀ z : setup.a.val.domain.curve.N,
        vary setup.ch.toCoordinates w.2.1 (setup.a.val.domain.curve.ν z) ∈ setup.S.stab.D.carrier →
        LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
          (fun z' => vary setup.ch.toCoordinates w.2.1 (setup.a.val.domain.curve.ν z')) z).toLinearMap ⊔
          setup.S.stab.D.tangent (vary setup.ch.toCoordinates w.2.1 (setup.a.val.domain.curve.ν z)) = ⊤) :
    TransverseToDivisor setup.S.stab.D r.val.domain r.val.u := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ setup.a.val.domain.curve.N :=
    setup.a.val.domain.curve.surface.smooth
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ r.val.domain.curve.N :=
    r.val.domain.curve.surface.smooth
  letI : IsManifold 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.T :=
    isManifold_real_of_complex
  let b := geom.b w
  have hb_VB : b ∈ fd.V_B := by
    show geom.b w ∈ fd.V_B
    rw [geom.b_def w]
    exact fd.b₀_maps hw1
  have hnodes : r.val.domain.curve.nodes = ∅ :=
    nodes_empty_of_fibreDiffeo setup triv fd hb_VB r h
  refine ⟨hsm_r, ?_, ?_⟩
  · ext c
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    rw [hr_u c, geom.U_def w]
    exact hbdry _
  · intro c hc
    refine ⟨?_, ?_⟩
    · rintro (hnd | ⟨i, rfl⟩)
      · rw [hnodes] at hnd; exact hnd
      · rw [hr_u (r.val.domain.mark i)] at hc
        have hmk : (setup.S.P.realise b (h.hom (r.val.domain.mark i))).val =
            setup.S.P.F.mark (Fin.castAdd setup.S.stab.ℓ i) b := by
          rw [h.hom_mark i]
          exact setup.S.P.mark b (Fin.castAdd setup.S.stab.ℓ i)
        rw [hmk] at hc
        exact hmark i hc
    · rw [normalDerivative_surjective_iff]
      let z_br : r.val.domain.curve.N := branchAt r.val.domain c
      have hz_br : r.val.domain.curve.ν z_br = c := branchAt_spec r.val.domain c
      let emb : r.val.domain.curve.N → setup.S.P.T :=
        fun z => ((setup.S.P.geom.norm b).ν (setup.S.P.norm b (h.lift z))).val
      let Φ : r.val.domain.curve.N → setup.a.val.domain.curve.N :=
        fun z => triv.π_N (emb z)
      have hemb_eq : ∀ z, emb z = (setup.S.P.realise b (h.hom (r.val.domain.curve.ν z))).val := by
        intro z
        simp only [emb, h.hom_ν z]
        exact (congrArg Subtype.val (setup.S.P.descent b (h.lift z))).symm
      have hemb_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ emb := by
        have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
            (fun z : r.val.domain.curve.N => setup.S.P.norm b (h.lift z)) :=
          contMDiff_real_of_complex_gen ((setup.S.P.norm b).contMDiff.comp h.lift.contMDiff)
        exact (setup.S.P.geom.norm b).smooth.comp h1
      have hΦ_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ :=
        triv.smooth_π_N.comp_contMDiff hemb_sm fun z =>
          (fd.fibre_smooth b hb_VB (emb z) ((setup.S.P.geom.norm b).ν _).property).2
      have hψ_comp : (fun y => fd.ψ b y) ∘ Φ = emb := by
        funext z
        exact fd.ψ_π_N b hb_VB (emb z) ((setup.S.P.geom.norm b).ν _).property
      have hψ_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ (fd.ψ b) :=
        fd.ψ_smooth.comp_contMDiff (contMDiff_const.prod_mk contMDiff_id)
          fun _ => ⟨hb_VB, mem_univ _⟩
      have hemb_inj : Function.Injective
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) emb z_br) := by
        let e1 := h.lift.trans (setup.S.P.norm b)
        have he1_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e1 :=
          contMDiff_real_of_complex_gen e1.contMDiff
        have he1_inv_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e1.symm :=
          contMDiff_real_of_complex_gen e1.symm.contMDiff
        have he1_md_inj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e1 z_br) := by
          have hcomp := ((he1_inv_sm (e1 z_br)).mdifferentiableAt one_le_infty).hasMFDerivAt.comp z_br
            ((he1_sm z_br).mdifferentiableAt one_le_infty).hasMFDerivAt
          have hid : (e1.symm ∘ e1) = id := funext fun z => e1.left_inv z
          rw [hid] at hcomp
          have heq : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e1.symm (e1 z_br)).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e1 z_br) = ContinuousLinearMap.id ℝ ℂ := by
            rw [← hcomp.mfderiv, mfderiv_id]; rfl
          intro v₁ v₂ hEq
          have h' := congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e1.symm (e1 z_br)) hEq
          have h2' := congrArg (fun L : ℂ →L[ℝ] ℂ => L v₁) heq
          have h3' := congrArg (fun L : ℂ →L[ℝ] ℂ => L v₂) heq
          exact h2'.symm.trans (h'.trans h3')
        have hcomp := (((setup.S.P.geom.norm b).smooth (e1 z_br)).mdifferentiableAt one_le_infty).hasMFDerivAt.comp
          z_br ((he1_sm z_br).mdifferentiableAt one_le_infty).hasMFDerivAt
        have heq : emb = (fun u => ((setup.S.P.geom.norm b).ν u).val) ∘ e1 := rfl
        rw [heq, hcomp.mfderiv]
        exact ((setup.S.P.geom.norm b).immersion (e1 z_br)).comp he1_md_inj
      have hΦ_surj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z_br : ℂ →L[ℝ] ℂ) := by
        apply (LinearMap.injective_iff_surjective (V := ℂ)
          (f := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z_br : ℂ →L[ℝ] ℂ).toLinearMap)).mp
        have hcomp := ((hψ_sm (Φ z_br)).mdifferentiableAt one_le_infty).hasMFDerivAt.comp z_br
          ((hΦ_sm z_br).mdifferentiableAt one_le_infty).hasMFDerivAt
        rw [hψ_comp] at hcomp
        intro v₁ v₂ hEq
        apply hemb_inj
        rw [hcomp.mfderiv]
        exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) (fd.ψ b) (Φ z_br)) hEq
      let f_u : setup.a.val.domain.curve.N → X :=
        fun z => vary setup.ch.toCoordinates w.2.1 (setup.a.val.domain.curve.ν z)
      have hcomp_u : (r.val.u ∘ r.val.domain.curve.ν) = f_u ∘ Φ := by
        funext z
        simp only [Function.comp_apply, hr_u, geom.U_def, Φ, hemb_eq, f_u]
        rfl
      have hf_u_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f_u (Φ z_br) := by
        obtain ⟨N_ext, G, hmemN, hG_open, hG_c1, hG_eq⟩ :=
          geom.extends_on w hwB (fd.ψ b (Φ z_br)) (fd.proj_ψ b hb_VB (Φ z_br))
        have hpair_sm : ContMDiff 𝓘(ℝ, ℂ)
            (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) ∞
            (fun y => (w, fd.ψ b y)) :=
          contMDiff_const.prod_mk hψ_sm
        have hG_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 1 (fun y => G (w, fd.ψ b y)) (Φ z_br) :=
          (hG_c1.contMDiffAt (hG_open.mem_nhds hmemN)).comp (Φ z_br)
            (hpair_sm.contMDiffAt.of_le one_le_infty)
        have hev : f_u =ᶠ[𝓝 (Φ z_br)] (fun y => G (w, fd.ψ b y)) := by
          filter_upwards [(hG_open.preimage hpair_sm.continuous).mem_nhds hmemN] with y hy
          have h1 := hG_eq (w, fd.ψ b y) hy hwB (fd.proj_ψ b hb_VB y)
          rw [h1, geom.U_def w, fd.π_N_ψ b hb_VB y]
        exact (hG_at.congr_of_eventuallyEq hev).mdifferentiableAt le_rfl
      have hmf_comp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (r.val.u ∘ r.val.domain.curve.ν) z_br =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f_u (Φ z_br)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z_br) := by
        rw [hcomp_u]
        exact (hf_u_md.hasMFDerivAt.comp z_br ((hΦ_sm z_br).mdifferentiableAt one_le_infty).hasMFDerivAt).mfderiv
      have hval_c : f_u (Φ z_br) = r.val.u c := by
        have := congrFun hcomp_u z_br
        simp only [Function.comp_apply, hz_br] at this
        exact this.symm
      have htr_f : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f_u (Φ z_br)).toLinearMap ⊔
          setup.S.stab.D.tangent (f_u (Φ z_br)) = ⊤ :=
        htrans (Φ z_br) (by change f_u (Φ z_br) ∈ _; rwa [hval_c])
      have hrange_eq : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
          (r.val.u ∘ r.val.domain.curve.ν) z_br).toLinearMap =
          LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f_u (Φ z_br)).toLinearMap := by
        rw [hmf_comp]
        ext v
        simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨s, rfl⟩; obtain ⟨t, rfl⟩ := hΦ_surj s; exact ⟨t, rfl⟩
      have hfinal : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
          (r.val.u ∘ r.val.domain.curve.ν) z_br).toLinearMap ⊔
          setup.S.stab.D.tangent (r.val.u c) = ⊤ := by
        rw [hrange_eq, ← hval_c]
        exact htr_f
      exact hfinal

/-- Pointwise evaluation `u ↦ setup.M.ξ u (ν z)` is a continuous linear map `setup.M.U →L[ℝ] V`. -/
private def evalXiCLM (setup : SmoothSliceSetup x) (z : setup.a.val.domain.curve.N) :
    setup.M.U →L[ℝ] V := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  let M := setup.M
  have hcov := M.H.covers z
  let i : Fin M.H.count := hcov.choose
  have hz_src : z ∈ (M.H.coord i).source := hcov.choose_spec.1
  have hz_core : M.H.coord i z ∈ M.H.core i := hcov.choose_spec.2
  let y₀ := M.H.coord i z
  let c := setup.a.val.domain.curve.ν z
  let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (setup.a.val.u c)
  have hcont_pi : Continuous (fun u : M.U =>
      (y₀, fun j : Fin M.H.dim => M.H.source (M.ξ u) i j y₀)) := by
    refine continuous_const.prod_mk (continuous_pi fun j => ?_)
    have hcd := (HighOrder.Lift.contDiffOn_source_joint M.order M i j).continuousOn
    have hpair : Continuous (fun u : M.U => (u, y₀)) := continuous_id.prod_mk continuous_const
    exact hcd.comp_continuous hpair fun u => ⟨mem_univ u, hz_core⟩
  have hcont_lift : Continuous (fun u : M.U =>
      Coords.liftPoint M i (y₀, fun j => M.H.source (M.ξ u) i j y₀)) :=
    (Coords.contMDiffOn_liftPoint M i).continuousOn.comp_continuous hcont_pi
      fun _ => ⟨hz_core, mem_univ _⟩
  have hlp : ∀ u : M.U,
      Coords.liftPoint M i (y₀, fun j => M.H.source (M.ξ u) i j y₀) =
        ⟨setup.a.val.u c, M.ξ u c⟩ := fun u =>
    Coords.liftPoint_eq M i (fun w => M.ξ u (setup.a.val.domain.curve.ν w)) hz_src hz_core
  have hcont_xi : Continuous (fun u : M.U => M.ξ u c) := by
    have h1 : Continuous (fun u : M.U => (e (Coords.liftPoint M i (y₀, fun j => M.H.source (M.ξ u) i j y₀))).2) :=
      continuous_snd.comp (e.continuousOn_toFun.comp_continuous hcont_lift fun u => by
        rw [hlp u]; exact e.mem_source.2 (mem_chart_source V _))
    refine h1.congr fun u => ?_
    rw [hlp u, trivAt_self_apply]
  exact
    { toLinearMap :=
        { toFun := fun u => M.ξ u c
          map_add' := fun u₁ u₂ => congrFun (map_add M.ξ u₁ u₂) c
          map_smul' := fun r u => congrFun (map_smul M.ξ r u) c }
      cont := hcont_xi }

/-- Full derivative injectivity at every point `v ∈ O'` for `SmoothAt`. -/
theorem deriv_inj_at_point {m : ℕ}
    (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup)
    (geom : SmoothBanachOpGeom setup triv) (fd : FibreDiffeo setup triv)
    {B : Set (ParamSpace setup)}
    {F : ParamSpace setup → setup.M.Y × (Fin setup.S.stab.ℓ → Fin 2 → ℝ)}
    (D : BanachIFTData B F m)
    {O' : Set (SmoothOrient.Par m)} (hO'_open : IsOpen O') (hO'_sub : O' ⊆ D.O)
    {B_u : Set (ParamSpace setup)} (_hBu_open : IsOpen B_u)
    (hγ_Bu : ∀ v ∈ O', D.γ v ∈ B_u)
    (hU_sm : letI := J.ac.manifold
      letI : IsManifold 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.T :=
        isManifold_real_of_complex
      ContMDiffOn (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
        𝓘(ℝ, V) 1 geom.U (B_u ×ˢ triv.W_T)) :
    letI := J.ac.manifold
    ∀ {O_exp : Set (TangentBundle 𝓘(ℝ, V) X)}, IsOpen O_exp →
      ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) 1
        (fun p : TangentBundle 𝓘(ℝ, V) X => setup.ch.exp p.1 p.2) O_exp →
      ∀ {v : SmoothOrient.Par m}, v ∈ O' →
      Function.Injective (fderiv ℝ D.γ v) →
      (D.γ v).1 ∈ fd.Ω₀ →
      Function.Injective
        (mfderiv 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
          𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) triv.b₀ (D.γ v).1) →
      (∀ z : setup.a.val.domain.curve.N,
        (⟨setup.a.val.u (setup.a.val.domain.curve.ν z),
          setup.M.ξ (D.γ v).2.1 (setup.a.val.domain.curve.ν z)⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O_exp) →
      (∀ z : setup.a.val.domain.curve.N,
        Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
          (fun u' : V => setup.ch.exp (setup.a.val.u (setup.a.val.domain.curve.ν z)) u')
          (setup.M.ξ (D.γ v).2.1 (setup.a.val.domain.curve.ν z)))) →
      ∀ δ : SmoothOrient.Par m,
      mfderiv 𝓘(ℝ, SmoothOrient.Par m) 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
        (fun v' => geom.b (D.γ v')) v δ = 0 →
      (∀ φ : Coeff α →ₗ[ℝ] ℝ, fderiv ℝ (fun v' => φ (geom.κ (D.γ v'))) v δ = 0) →
      (∀ p : setup.S.P.T, setup.S.P.F.proj p = geom.b (D.γ v) →
        ∀ (N : Set (SmoothOrient.Par m × setup.S.P.T)) (G : SmoothOrient.Par m × setup.S.P.T → X),
          (v, p) ∈ N →
          Extends (V := V) setup.S.P O' (fun v' => geom.b (D.γ v'))
            (fun q => geom.U (D.γ q.1, q.2)) G N →
          mfderiv (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
            𝓘(ℝ, V) G (v, p) ((δ, 0) : SmoothOrient.Par m × TotalModel g (n + setup.S.stab.ℓ)) = 0) →
      δ = 0 := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.B :=
    isManifold_real_of_complex
  letI : IsManifold 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.T :=
    isManifold_real_of_complex
  intro O_exp hO_exp_open hexp_c1 v hv hγ_inj hw1_fd hb0_inj hmem_Oexp hexp_inj δ hb hκ hU
  let w : ParamSpace setup := D.γ v
  let δ_E : ParamSpace setup := fderiv ℝ D.γ v δ
  have hγ_diff : DifferentiableAt ℝ D.γ v :=
    (D.contDiffOn_γ.differentiableOn le_rfl).differentiableAt (D.isOpen_O.mem_nhds (hO'_sub hv))
  -- Step 1: `δ_E.1 = 0`.
  have hδ1 : δ_E.1 = 0 := by
    have hdiff_b₀ : MDifferentiableAt 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
        𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) triv.b₀ w.1 :=
      (triv.contMDiffOn_b₀.contMDiffAt
        (triv.isOpen_Ω_B.mem_nhds (fd.Ω₀_sub hw1_fd))).mdifferentiableAt le_rfl
    let Lfst : ParamSpace setup →L[ℝ] BaseModel g (n + setup.S.stab.ℓ) :=
      ContinuousLinearMap.fst ℝ (BaseModel g (n + setup.S.stab.ℓ)) (setup.M.U × setup.M.E)
    have hfst : HasFDerivAt (fun v' => (D.γ v').1)
        (Lfst.comp (fderiv ℝ D.γ v)) v :=
      (Lfst.hasFDerivAt (x := D.γ v)).comp v hγ_diff.hasFDerivAt
    have hcomp := (hdiff_b₀.hasMFDerivAt.comp v hfst.hasMFDerivAt).mfderiv
    have hbg : (fun v' => geom.b (D.γ v')) = triv.b₀ ∘ (fun v' => (D.γ v').1) := by
      funext v'; exact geom.b_def (D.γ v')
    rw [hbg, hcomp] at hb
    exact hb0_inj (hb.trans (map_zero _).symm)
  -- Step 2: `δ_E.2.2 = 0`.
  have hδE : δ_E.2.2 = 0 := by
    have hcoeff : setup.M.coeff δ_E.2.2 = 0 := by
      by_contra hne
      let bas := Basis.ofVectorSpace ℝ (Coeff α)
      have hrepr : bas.repr (setup.M.coeff δ_E.2.2) ≠ 0 := fun h0 =>
        hne (bas.repr.injective (h0.trans (map_zero _).symm))
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
      let φ : Coeff α →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp bas.repr.toLinearMap
      let L : setup.M.E →L[ℝ] ℝ := (φ.comp setup.M.coeff.toLinearMap).toContinuousLinearMap
      let Lfull : ParamSpace setup →L[ℝ] ℝ :=
        L.comp ((ContinuousLinearMap.snd ℝ setup.M.U setup.M.E).comp
          (ContinuousLinearMap.snd ℝ (BaseModel g (n + setup.S.stab.ℓ)) (setup.M.U × setup.M.E)))
      have hEq : (fun v' => φ (geom.κ (D.γ v'))) = fun v' => φ setup.a.val.param + Lfull (D.γ v') := by
        funext v'
        rw [geom.κ_def (D.γ v'), map_add, map_add, LinearEquiv.apply_symm_apply]
        rfl
      have hfd : HasFDerivAt (fun v' => φ (geom.κ (D.γ v'))) (Lfull.comp (fderiv ℝ D.γ v)) v := by
        rw [hEq]
        simpa using (hasFDerivAt_const (φ setup.a.val.param) v).add
          (Lfull.hasFDerivAt.comp v hγ_diff.hasFDerivAt)
      have h0 := hκ φ
      rw [hfd.fderiv] at h0
      exact hi h0
    exact setup.M.coeff.injective (hcoeff.trans (map_zero _).symm)
  -- Step 3: `δ_E.2.1 = 0`.
  have hδU : δ_E.2.1 = 0 := by
    let Uγ : SmoothOrient.Par m × setup.S.P.T → X := fun q => geom.U (D.γ q.1, q.2)
    have hUγ_sm : ContMDiffOn (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
        𝓘(ℝ, V) 1 Uγ (O' ×ˢ triv.W_T) := by
      have hpair : ContMDiffOn
          (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
          (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) 1
          (fun q : SmoothOrient.Par m × setup.S.P.T => (D.γ q.1, q.2)) (O' ×ˢ triv.W_T) :=
        ((D.contDiffOn_γ.mono hO'_sub).contMDiffOn.comp contMDiffOn_fst fun _ h => h.1).prod_mk
          contMDiffOn_snd
      exact hU_sm.comp hpair fun q hq => ⟨hγ_Bu q.1 hq.1, hq.2⟩
    have hExt : Extends (V := V) setup.S.P O' (fun v' => geom.b (D.γ v')) Uγ Uγ (O' ×ˢ triv.W_T) :=
      ⟨hO'_open.prod triv.isOpen_W_T, hUγ_sm, fun _ _ _ _ => rfl⟩
    have hξ_zero : setup.M.ξ δ_E.2.1 = 0 := by
      funext c
      obtain ⟨z, hz⟩ := setup.a.val.domain.curve.ν_surjective c
      have hb_VB : geom.b w ∈ fd.V_B := by
        rw [geom.b_def w]; exact fd.b₀_maps hw1_fd
      let p : setup.S.P.T := fd.ψ (geom.b w) z
      have hproj : setup.S.P.F.proj p = geom.b w := fd.proj_ψ (geom.b w) hb_VB z
      have hpW : p ∈ triv.W_T := (fd.fibre_smooth (geom.b w) hb_VB p hproj).2
      have hπp : triv.π_N p = z := fd.π_N_ψ (geom.b w) hb_VB z
      have hmf0 : mfderiv (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
          𝓘(ℝ, V) Uγ (v, p) ((δ, 0) : SmoothOrient.Par m × TotalModel g (n + setup.S.stab.ℓ)) = 0 :=
        hU p hproj (O' ×ˢ triv.W_T) Uγ ⟨hv, hpW⟩ hExt
      let ray : ℝ → SmoothOrient.Par m × setup.S.P.T := fun t => (v + t • δ, p)
      let Lray : ℝ →L[ℝ] SmoothOrient.Par m × TotalModel g (n + setup.S.stab.ℓ) :=
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) δ).prod 0
      have hray_has : HasMFDerivAt 𝓘(ℝ, ℝ)
          (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) ray 0 Lray := by
        refine ⟨((continuous_const.add (continuous_id.smul continuous_const)).prod_mk continuous_const).continuousAt, ?_⟩
        have hEq : writtenInExtChartAt 𝓘(ℝ, ℝ)
            (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) 0 ray =
            fun t : ℝ => (v, extChartAt 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) p p) + Lray t := by
          funext t
          simp [writtenInExtChartAt, extChartAt, ray, Lray]
        rw [hEq]
        exact (Lray.hasFDerivAt.const_add _).hasFDerivWithinAt
      have hUγ_md : MDifferentiableAt
          (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
          𝓘(ℝ, V) Uγ (v, p) :=
        (hUγ_sm.contMDiffAt ((hO'_open.prod triv.isOpen_W_T).mem_nhds ⟨hv, hpW⟩)).mdifferentiableAt le_rfl
      have hray0 : ray 0 = (v, p) := by simp [ray]
      have hUγ_has : HasMFDerivAt
          (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
          𝓘(ℝ, V) Uγ (ray 0)
          (mfderiv (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
            𝓘(ℝ, V) Uγ (v, p)) := by
        rw [hray0]; exact hUγ_md.hasMFDerivAt
      have hcomp_lhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (Uγ ∘ ray) 0 (1 : ℝ) = 0 := by
        rw [(hUγ_has.comp (0 : ℝ) hray_has).mfderiv]
        change (mfderiv _ _ Uγ (v, p)) ((1 : ℝ) • δ, 0) = 0
        rw [one_smul]
        exact hmf0
      -- Express `Uγ ∘ ray` as `exp (a.u (ν z)) ∘ (evalXiCLM z ∘ (D.γ ·).2.1 ∘ (v + · • δ))`.
      let Lξ : setup.M.U →L[ℝ] V := evalXiCLM setup z
      let φt : ℝ → V := fun t => Lξ (D.γ (v + t • δ)).2.1
      have hcomp_eq : (Uγ ∘ ray) = fun t : ℝ =>
          setup.ch.exp (setup.a.val.u (setup.a.val.domain.curve.ν z)) (φt t) := by
        funext t
        simp only [Function.comp_apply, Uγ, ray, geom.U_def, vary, φt, Lξ, evalXiCLM]
        rw [hπp]
        rfl
      have hφ_fd : HasFDerivAt φt
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Lξ δ_E.2.1)) 0 := by
        have h1 : HasFDerivAt (fun t : ℝ => v + t • δ)
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) δ) 0 := by
          have hid : HasFDerivAt (fun t : ℝ => t) (ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) :=
            hasFDerivAt_id (0 : ℝ)
          simpa [zero_add] using (hasFDerivAt_const v (0 : ℝ)).add (hid.smul_const δ)
        have h2 : HasFDerivAt D.γ (fderiv ℝ D.γ v) (v + (0 : ℝ) • δ) := by
          simpa using hγ_diff.hasFDerivAt
        have h3 := h2.comp (0 : ℝ) h1
        let Lproj : ParamSpace setup →L[ℝ] V :=
          Lξ.comp ((ContinuousLinearMap.fst ℝ setup.M.U setup.M.E).comp
            (ContinuousLinearMap.snd ℝ (BaseModel g (n + setup.S.stab.ℓ)) (setup.M.U × setup.M.E)))
        have h4 : HasFDerivAt Lproj Lproj (D.γ (v + (0 : ℝ) • δ)) := Lproj.hasFDerivAt
        have h5 := h4.comp (0 : ℝ) h3
        convert h5 using 1
        ext
        simp [δ_E, Lproj]
      have hφ0 : φt 0 = setup.M.ξ w.2.1 (setup.a.val.domain.curve.ν z) := by
        simp [φt, Lξ, evalXiCLM, w]
      have hexp_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V)
          (fun u' : V => setup.ch.exp (setup.a.val.u (setup.a.val.domain.curve.ν z)) u') (φt 0) := by
        let x_z := setup.a.val.u (setup.a.val.domain.curve.ν z)
        let ep := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x_z
        have hpair : ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 1 (fun u' : V => (x_z, u')) (φt 0) :=
          contMDiffAt_const.prod_mk contMDiffAt_id
        have h1 : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent 1
            ep.toPartialHomeomorph.symm (x_z, φt 0) :=
          ((Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) ep).of_le one_le_infty).contMDiffAt
            (ep.open_target.mem_nhds (ep.mem_target.2 (mem_chart_source V x_z)))
        have hmk : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent 1
            (fun u' : V => (⟨x_z, u'⟩ : TangentBundle 𝓘(ℝ, V) X)) (φt 0) := by
          have heq : (fun u' : V => (⟨x_z, u'⟩ : TangentBundle 𝓘(ℝ, V) X)) =
              fun u' => ep.toPartialHomeomorph.symm (x_z, u') := by
            funext u'
            have hsrc : (⟨x_z, u'⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ ep.source :=
              ep.mem_source.2 (mem_chart_source V x_z)
            have hinv := ep.toPartialHomeomorph.left_inv hsrc
            change ep.toPartialHomeomorph.symm (ep ⟨x_z, u'⟩) = _ at hinv
            rw [trivAt_self_apply x_z u'] at hinv
            exact hinv.symm
          rw [heq]
          exact h1.comp (φt 0) hpair
        have hmem_z : (⟨x_z, φt 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O_exp := by
          rw [hφ0]; exact hmem_Oexp z
        have hexp_at : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) 1
            (fun p : TangentBundle 𝓘(ℝ, V) X => setup.ch.exp p.1 p.2) ⟨x_z, φt 0⟩ :=
          hexp_c1.contMDiffAt (hO_exp_open.mem_nhds hmem_z)
        exact (hexp_at.comp (φt 0) hmk).mdifferentiableAt le_rfl
      have hcomp_rhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (Uγ ∘ ray) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
            (fun u' : V => setup.ch.exp (setup.a.val.u (setup.a.val.domain.curve.ν z)) u')
            (setup.M.ξ w.2.1 (setup.a.val.domain.curve.ν z))
            (setup.M.ξ δ_E.2.1 (setup.a.val.domain.curve.ν z)) := by
        rw [hcomp_eq]
        have hd := (hexp_md.hasMFDerivAt.comp (0 : ℝ) hφ_fd.hasMFDerivAt).mfderiv
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V)
          ((fun u' : V => setup.ch.exp (setup.a.val.u (setup.a.val.domain.curve.ν z)) u') ∘ φt) 0 (1 : ℝ) = _
        rw [hd]
        have haux : ∀ (u₁ u₂ : V) (hu : u₁ = u₂) (v' : V),
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
              (fun u' : V => setup.ch.exp (setup.a.val.u (setup.a.val.domain.curve.ν z)) u') u₁ v' =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
              (fun u' : V => setup.ch.exp (setup.a.val.u (setup.a.val.domain.curve.ν z)) u') u₂ v' := by
          rintro _ _ rfl _; rfl
        have h1 : (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Lξ δ_E.2.1)) (1 : ℝ) =
            setup.M.ξ δ_E.2.1 (setup.a.val.domain.curve.ν z) := by
          simp [Lξ, evalXiCLM]
        change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
          (fun u' : V => setup.ch.exp (setup.a.val.u (setup.a.val.domain.curve.ν z)) u') (φt 0)
          ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Lξ δ_E.2.1)) (1 : ℝ)) = _
        rw [h1]
        exact haux _ _ hφ0 _
      have hzero_xi : setup.M.ξ δ_E.2.1 (setup.a.val.domain.curve.ν z) = 0 := by
        apply hexp_inj z
        rw [map_zero, ← hcomp_rhs, hcomp_lhs]
      rwa [hz] at hzero_xi
    apply norm_eq_zero.mp
    rw [setup.M.snorm, hξ_zero]
    simpa [map_zero, norm_zero] using (setup.M.snorm 0).symm
  have hδE_zero : δ_E = 0 := Prod.ext hδ1 (Prod.ext hδU hδE)
  exact hγ_inj (hδE_zero.trans (map_zero _).symm)

end OpennessLemmas

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.OpenWitness
end
