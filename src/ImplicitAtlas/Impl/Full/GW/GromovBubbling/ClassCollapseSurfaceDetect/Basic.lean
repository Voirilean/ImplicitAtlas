import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Specs.Full.HA.RelativeShuffle
import ImplicitAtlas.Impl.Full.WT.StableInput.Homology
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior

/-!
# Detection of second homology classes of a compact Riemann surface

A class in `H₂(S; ℤ)` of a compact Riemann surface, possibly disconnected, vanishes as soon as
its images in the local homology `H₂(S, S ∖ {p}; ℤ)` vanish for points `p` meeting every
component (Hatcher, Lemmas 3.26 and 3.27).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open ImplicitAtlas.Full ImplicitAtlas.Full.AN
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceDetect.Basic

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.WT
open ImplicitAtlas.Full.XP.SheafImages
open ImplicitAtlas.Full.HA.Impl.ReliefConvention

/-- On a compact manifold without boundary, a top-dimensional class which vanishes at points
meeting every connected component vanishes. -/
theorem eq_zero_of_points_compact (R : Type) [CommRing R] (n : ℕ) [NeZero n] (X : Type)
    [TopologicalSpace X] [T2Space X] [CompactSpace X] (hX : EucCharts n X) (P : Set X)
    (hP : ∀ x : X, ∃ p ∈ P, p ∈ connectedComponent x)
    (z : (orientationK R n X).obj ⟨univ, isCompact_univ⟩)
    (hz : ∀ p ∈ P, ((orientationK R n X).res ⟨univ, isCompact_univ⟩ ⟨{p}, isCompact_singleton⟩
      (subset_univ _)).hom z = 0) : z = 0 := by
  let G := orientationK R n X
  let K0 : KSet X := ⟨univ, isCompact_univ⟩
  have htop : K0.1 ⊆ ((⊤ : Opens X) : Set X) := subset_univ _
  obtain ⟨s, hs⟩ := inside_mk G ⊤ (fun K => (G.res K0 K.1 (subset_univ _)).hom z) (fun K L h => by
    exact ConcreteCategory.congr_hom (G.res_comp K0 K.1 L (subset_univ _) h) z)
  have hev : ∀ x : X, evP R n ⊤ x trivial s =
      (G.res K0 ⟨{x}, isCompact_singleton⟩ (subset_univ _)).hom z :=
    fun x => hs ⟨{x}, isCompact_singleton⟩ (singleton_subset_iff.mpr trivial)
  let Z : Set X := {x | evP R n ⊤ x trivial s = 0}
  have key : ∀ x, ∃ W : Opens X, x ∈ W ∧ ∀ y ∈ W, ∀ y' ∈ W, y ∈ Z → y' ∈ Z := by
    intro x
    obtain ⟨W, _, hxW, hgood⟩ := exists_good (R := R) hX x ⊤ trivial
    refine ⟨W, hxW, fun y hy y' hy' h => ?_⟩
    have h0 : (orientationOpen R n X).res ⊤ W le_top s = 0 := by
      apply (hgood y hy).injective
      rw [map_zero]
      exact (evP_res (le_top : W ≤ ⊤) y hy s).trans h
    have h1 := evP_res (le_top : W ≤ ⊤) y' hy' s
    rw [h0, map_zero] at h1
    exact h1.symm
  have hZo : IsOpen Z := isOpen_iff_forall_mem_open.2 (fun x hx => by
    obtain ⟨W, hxW, h⟩ := key x
    exact ⟨W, fun y hy => h x hxW y hy hx, W.2, hxW⟩)
  have hZc : IsClosed Z := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.2 (fun x hx => ?_)
    obtain ⟨W, hxW, h⟩ := key x
    exact ⟨W, fun y hy hyZ => hx (h y hy x hxW hyZ), W.2, hxW⟩
  have hZ : ∀ x, x ∈ Z := by
    intro x
    obtain ⟨p, hp, hpc⟩ := hP x
    have hpZ : p ∈ Z := by
      show evP R n ⊤ p trivial s = 0
      rw [hev]
      exact hz p hp
    have : connectedComponent x ⊆ Z := by
      rw [connectedComponent_eq hpc]
      exact IsClopen.connectedComponent_subset ⟨hZc, hZo⟩ hpZ
    exact this mem_connectedComponent
  have hs0 : s = 0 := section_zero hX ⊤ s (fun y _ => hZ y)
  have hK0 := hs K0 htop
  rw [hs0, map_zero] at hK0
  have e : (G.res K0 K0 (subset_univ _)).hom z = z :=
    ConcreteCategory.congr_hom (G.res_id K0) z
  exact e.symm.trans hK0.symm

/-- Every point of a Riemann surface is the centre of a chart from the real plane. -/
theorem eucCharts_surface (S : AN.NormalizingSurface) : EucCharts 2 S.carrier := by
  intro x
  let c := chartAt ℂ x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 c.open_target (c x) (mem_chart_target ℂ x)
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let b := PartialHomeomorph.univBall (c x) r
  have hbs : b.source = univ := PartialHomeomorph.univBall_source (c x) r
  have hbt : b.target = Metric.ball (c x) r := PartialHomeomorph.univBall_target (c x) hr
  have hmem : ∀ w : ℂ, b w ∈ c.target := fun w => by
    refine hball ?_
    rw [← hbt]
    exact b.map_source (by rw [hbs]; trivial)
  have hcont : Continuous fun v => c.symm (b (e v)) :=
    c.continuousOn_symm.comp_continuous
      ((PartialHomeomorph.continuous_univBall (c x) r).comp e.continuous) (fun v => hmem (e v))
  refine ⟨⟨fun v => c.symm (b (e v)), hcont⟩, ?_, ?_⟩
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont ?_ ?_
    · intro u v h
      have h1 := c.symm.injOn (hmem (e u)) (hmem (e v)) h
      have h2 := b.injOn (by rw [hbs]; trivial) (by rw [hbs]; trivial) h1
      exact e.injective h2
    · intro U hU
      have h1 : IsOpen (b '' (e '' U)) :=
        b.isOpen_image_of_subset_source (e.toHomeomorph.isOpenMap U hU)
          (by rw [hbs]; exact subset_univ _)
      have h2 : b '' (e '' U) ⊆ c.target := by
        rintro _ ⟨w, _, rfl⟩
        exact hmem w
      have h3 := c.symm.isOpen_image_of_subset_source h1 h2
      have h4 : (fun v => c.symm (b (e v))) '' U = c.symm '' (b '' (e '' U)) := by
        rw [image_image, image_image]
      show IsOpen ((fun v => c.symm (b (e v))) '' U)
      rw [h4]
      exact h3
  · show c.symm (b (e 0)) = x
    rw [map_zero]
    show c.symm (PartialHomeomorph.univBall (c x) r 0) = x
    rw [PartialHomeomorph.univBall_apply_zero]
    exact c.left_inv (mem_chart_source ℂ x)

/-! ### Comparison of the two models of singular chains -/

section Chains

variable (X : TopCat.{0})

/-- The inverse of the identification of the two standard simplices. -/
def simplexInv (n : ℕ) :
    C(SimplexCategory.toTopObj (SimplexCategory.mk n), _root_.stdSimplex ℝ (Fin (n + 1))) where
  toFun x := ⟨fun i => ((x.1 i : NNReal) : ℝ), fun i => (x.1 i).2, by
    have h : ∑ i : Fin (n + 1), (x.1 i : NNReal) = 1 := x.2
    rw [← NNReal.coe_sum, h, NNReal.coe_one]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)

theorem simplexMap_simplexInv (n : ℕ) (x : SimplexCategory.toTopObj (SimplexCategory.mk n)) :
    simplexMap n (simplexInv n x) = x := by
  apply Subtype.ext
  funext i
  apply NNReal.coe_injective
  rfl

theorem simplexInv_simplexMap (n : ℕ) (x : _root_.stdSimplex ℝ (Fin (n + 1))) :
    simplexInv n (simplexMap n x) = x := by
  apply Subtype.ext
  funext i
  rfl

/-- An explicit simplex as a simplex of the singular set. -/
def haOf (n : ℕ) (σ : AN.SingHom.Simplex n X) : haSimplex X n :=
  show C(SimplexCategory.toTopObj (SimplexCategory.mk n), X) from σ.comp (simplexInv n)

theorem anSimplex_haOf (n : ℕ) (σ : AN.SingHom.Simplex n X) : anSimplex X n (haOf X n σ) = σ := by
  refine ContinuousMap.ext fun x => ?_
  show σ (simplexInv n (simplexMap n x)) = σ x
  rw [simplexInv_simplexMap]

/-- The inverse chain map. -/
def chainInv (n : ℕ) : AN.SingHom.Chain n X →ₗ[ℤ] (haChains X).X n :=
  show (AN.SingHom.Simplex n X →₀ ℤ) →ₗ[ℤ] (haSimplex X n →₀ ℤ) from
    Finsupp.lmapDomain ℤ ℤ (haOf X n)

theorem chainInv_single (n : ℕ) (σ : AN.SingHom.Simplex n X) (a : ℤ) :
    chainInv X n (Finsupp.single σ a) = Finsupp.single (haOf X n σ) a :=
  Finsupp.mapDomain_single

theorem chainMap_chainInv (n : ℕ) (c : AN.SingHom.Chain n X) :
    chainMap X n (chainInv X n c) = c := by
  show Finsupp.mapDomain (anSimplex X n) (Finsupp.mapDomain (haOf X n) c) = c
  rw [← Finsupp.mapDomain_comp]
  have : anSimplex X n ∘ haOf X n = id := funext (anSimplex_haOf X n)
  rw [this, Finsupp.mapDomain_id]

theorem chainInv_chainMap (n : ℕ) (c : (haChains X).X n) :
    chainInv X n (chainMap X n c) = c := by
  show Finsupp.mapDomain (haOf X n) (Finsupp.mapDomain (anSimplex X n)
    (show haSimplex X n →₀ ℤ from c)) = c
  rw [← Finsupp.mapDomain_comp]
  have : haOf X n ∘ anSimplex X n = id := by
    funext σ
    refine ContinuousMap.ext fun x => ?_
    show (show C(SimplexCategory.toTopObj (SimplexCategory.mk n), X) from σ)
      (simplexMap n (simplexInv n x)) = _
    rw [simplexMap_simplexInv]
    rfl
  rw [this]
  exact Finsupp.mapDomain_id

theorem d_chainInv (n : ℕ) (b : AN.SingHom.Chain (n + 1) X) :
    ((haChains X).d (n + 1) n).hom (chainInv X (n + 1) b) =
      chainInv X n (AN.SingHom.boundaryPos n b) := by
  have h := boundary_chainMap X n (chainInv X (n + 1) b)
  rw [chainMap_chainInv] at h
  rw [h, chainInv_chainMap]

/-- A simplex carried by `A` vanishes in the relative chains of `(X, A)`. -/
theorem proj_chainInv_of_relChains (A : Set X) (n : ℕ) (a : AN.SingHom.Chain n X)
    (ha : a ∈ AN.SingHom.relChains (A : Set X) n) :
    ((singularPairProj ℤ A).f n).hom (chainInv X n a) = 0 := by
  have hs := (Finsupp.mem_supported ℤ a).1 ha
  rw [← Finsupp.sum_single a, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [chainInv_single]
  exact singularPairProj_single_of_mem ℤ A n (haOf X n σ)
    (fun u => hs hσ ⟨simplexInv n u, rfl⟩) (a σ)

end Chains

theorem proved :
    ∀ S : AN.NormalizingSurface,
    ∀ P : Set S.carrier, (∀ x : S.carrier, ∃ p ∈ P, p ∈ connectedComponent x) →
      ∀ c : AN.SingHom.Homology 2 S.carrier,
        (∀ p ∈ P, AN.SingHom.absToRel ({p}ᶜ : Set S.carrier) 2 c = 0) → c = 0 := by
  intro S P hP c hc
  let X : TopCat.{0} := TopCat.of S.carrier
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hz' : z ∈ AN.SingHom.relCycles (∅ : Set S.carrier) 2 := hz
  have hdz : AN.SingHom.boundaryPos 1 z = (0 : AN.SingHom.Chain 1 S.carrier) := by
    have h : AN.SingHom.boundaryPos 1 z ∈ AN.SingHom.relChains (∅ : Set S.carrier) 1 := hz'
    have e : {σ : AN.SingHom.Simplex 1 S.carrier | range σ ⊆ (∅ : Set S.carrier)} = ∅ := by
      refine eq_empty_of_forall_not_mem fun σ hσ => ?_
      exact hσ ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩, rfl⟩
    rw [AN.SingHom.relChains, e, Finsupp.supported_empty] at h
    exact (Submodule.mem_bot ℤ).1 h
  -- the cycle of the HA complex
  let w : (haChains X).X 2 := chainInv X 2 z
  have hw : ((haChains X).d 2 1).hom w = 0 := by
    show ((haChains X).d 2 1).hom (chainInv X 2 z) = 0
    refine (d_chainInv X 1 z).trans ?_
    exact (congrArg (chainInv X 1) hdz).trans (map_zero _)
  let f : ModuleCat.of ℤ ℤ ⟶ (haChains X).X 2 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ((haChains X).X 2) w)
  have hf : f ≫ (haChains X).d 2 1 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    show ((haChains X).d 2 1).hom ((1 : ℤ) • w) = 0
    rw [one_smul, hw]
  obtain ⟨cyc, hcyc⟩ : ∃ cyc : (haChains X).cycles 2, ((haChains X).iCycles 2).hom cyc = w := by
    refine ⟨((haChains X).liftCycles f 1 (by simp) hf).hom (1 : ℤ), ?_⟩
    change ((haChains X).liftCycles f 1 (by simp) hf ≫ (haChains X).iCycles 2).hom (1 : ℤ) = w
    rw [HomologicalComplex.liftCycles_i]
    show (1 : ℤ) • w = w
    rw [one_smul]
  let β := ((haChains X).homologyπ 2).hom cyc
  have hβ : toSingHom X β = AN.SingHom.relClass z hz' := by
    rw [toSingHom_homologyπ]
    show AN.SingHom.relClass (chainMap X 2 (((haChains X).iCycles 2).hom cyc)) _ =
      AN.SingHom.relClass z hz'
    have e : chainMap X 2 (((haChains X).iCycles 2).hom cyc) = z := by
      rw [hcyc]
      exact chainMap_chainInv X 2 z
    congr 1
  -- its images in the local homology vanish
  have hloc : ∀ p ∈ P,
      (HomologicalComplex.homologyMap (singularPairProj ℤ ({p}ᶜ : Set S.carrier)) 2).hom β = 0 := by
    intro p hp
    have hA : z ∈ AN.SingHom.relCycles ({p}ᶜ : Set S.carrier) 2 := by
      show AN.SingHom.boundaryPos 1 z ∈ AN.SingHom.relChains ({p}ᶜ : Set S.carrier) 1
      rw [hdz]
      exact Submodule.zero_mem _
    have h0 : AN.SingHom.relClass z hA = 0 :=
      (AN.SingHom.absToRel_class ({p}ᶜ : Set S.carrier) 2 hz' hA).symm.trans (hc p hp)
    have h1' := (Submodule.Quotient.mk_eq_zero
      ((AN.SingHom.relBoundaries ({p}ᶜ : Set S.carrier) 2).comap
        (AN.SingHom.relCycles ({p}ᶜ : Set S.carrier) 2).subtype)).1 h0
    have h1 : z ∈ AN.SingHom.relBoundaries ({p}ᶜ : Set S.carrier) 2 := h1'
    obtain ⟨_, ⟨b, rfl⟩, a, ha, hsum⟩ := Submodule.mem_sup.1 h1
    have hb : AN.SingHom.boundaryPos 2 b + a = z := hsum
    let π := singularPairProj ℤ ({p}ᶜ : Set S.carrier)
    have hπ : (π.f 2).hom w = (π.f 2).hom (((haChains X).d 3 2).hom (chainInv X 3 b)) := by
      show (π.f 2).hom (chainInv X 2 z) = _
      rw [d_chainInv X 2, ← hb, map_add, map_add]
      have := proj_chainInv_of_relChains X ({p}ᶜ : Set S.carrier) 2 a ha
      rw [show (π.f 2).hom (chainInv X 2 a) = 0 from this, add_zero]
      rfl
    have hcy : (HomologicalComplex.cyclesMap π 2).hom cyc =
        ((singularPair ℤ ({p}ᶜ : Set S.carrier)).toCycles 3 2).hom
          ((π.f 3).hom (chainInv X 3 b)) := by
      apply (ModuleCat.mono_iff_injective
        ((singularPair ℤ ({p}ᶜ : Set S.carrier)).iCycles 2)).1 inferInstance
      change (HomologicalComplex.cyclesMap π 2 ≫
          (singularPair ℤ ({p}ᶜ : Set S.carrier)).iCycles 2).hom cyc =
        ((singularPair ℤ ({p}ᶜ : Set S.carrier)).toCycles 3 2 ≫
          (singularPair ℤ ({p}ᶜ : Set S.carrier)).iCycles 2).hom ((π.f 3).hom (chainInv X 3 b))
      rw [HomologicalComplex.cyclesMap_i, HomologicalComplex.toCycles_i]
      change (π.f 2).hom (((haChains X).iCycles 2).hom cyc) =
        (π.f 3 ≫ (singularPair ℤ ({p}ᶜ : Set S.carrier)).d 3 2).hom (chainInv X 3 b)
      rw [hcyc, π.comm 3 2]
      exact hπ
    change (((haChains X).homologyπ 2) ≫ HomologicalComplex.homologyMap π 2).hom cyc = 0
    rw [HomologicalComplex.homologyπ_naturality]
    change ((singularPair ℤ ({p}ᶜ : Set S.carrier)).homologyπ 2).hom
      ((HomologicalComplex.cyclesMap π 2).hom cyc) = 0
    rw [hcy]
    change ((singularPair ℤ ({p}ᶜ : Set S.carrier)).toCycles 3 2 ≫
      (singularPair ℤ ({p}ᶜ : Set S.carrier)).homologyπ 2).hom ((π.f 3).hom (chainInv X 3 b)) = 0
    rw [HomologicalComplex.toCycles_comp_homologyπ]
    rfl
  -- detection in the orientation sheaf
  let π0 := singularPairProj ℤ ((univ : Set S.carrier)ᶜ)
  have hz0 : (HomologicalComplex.homologyMap π0 2).hom β = 0 := by
    refine eq_zero_of_points_compact ℤ 2 S.carrier (eucCharts_surface S) P hP
      ((HomologicalComplex.homologyMap π0 2).hom β) (fun p hp => ?_)
    have e : HomologicalComplex.homologyMap π0 2 ≫
        (orientationK ℤ 2 S.carrier).res ⟨univ, isCompact_univ⟩ ⟨{p}, isCompact_singleton⟩
          (subset_univ _) =
        HomologicalComplex.homologyMap (singularPairProj ℤ ({p}ᶜ : Set S.carrier)) 2 := by
      show HomologicalComplex.homologyMap π0 2 ≫ HomologicalComplex.homologyMap
        (pairMap ℤ (univ : Set S.carrier)ᶜ ({p}ᶜ : Set S.carrier) (ContinuousMap.id S.carrier)
          _) 2 = _
      rw [← HomologicalComplex.homologyMap_comp]
      congr 1
      rw [pairMap_proj]
      have : (singularFunctor ℤ).map (X := TopCat.of S.carrier) (Y := TopCat.of S.carrier)
          (ContinuousMap.id S.carrier) = 𝟙 _ := (singularFunctor ℤ).map_id (TopCat.of S.carrier)
      rw [this, Category.id_comp]
    exact (ConcreteCategory.congr_hom e β).trans (hloc p hp)
  have hiso : IsIso π0 := by
    have h0 : subspaceChain ℤ ((univ : Set S.carrier)ᶜ) = 0 := by
      refine HomologicalComplex.Hom.ext (funext fun n => ?_)
      refine ModuleCat.hom_ext (Finsupp.lhom_ext fun σ a => ?_)
      have u : SimplexCategory.toTopObj (SimplexCategory.mk n) :=
        simplexMap n ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
      exact absurd (mem_univ _) ((show C(SimplexCategory.toTopObj (SimplexCategory.mk n),
        ((univ : Set S.carrier)ᶜ : Set S.carrier)) from σ) u).2
    have key : ∀ {A B : ChainComplex (ModuleCat.{0} ℤ) ℕ} (g : A ⟶ B), g = 0 →
        IsIso (cokernel.π g) := fun g hg => by
      subst hg
      infer_instance
    exact key _ h0
  have hβ0 : β = 0 := by
    haveI : IsIso (HomologicalComplex.homologyMap π0 2) :=
      inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
        (ComplexShape.down ℕ) 2).map π0))
    apply (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap π0 2)).1
    exact hz0.trans (map_zero (HomologicalComplex.homologyMap π0 2).hom).symm
  show AN.SingHom.relClass z hz' = 0
  rw [← hβ, hβ0]
  exact map_zero (comparisonHom X).hom

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceDetect.Basic
end
