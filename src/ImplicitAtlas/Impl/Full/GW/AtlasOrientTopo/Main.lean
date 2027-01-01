import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.AtlasOrientTopo.Comparison
import ImplicitAtlas.Impl.Full.VA.PartialPurity.ObsLine
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic

/-!
# Local orientability and virtual orientation sheaf for the GW implicit atlas

Pardon, *Implicit atlases and virtual fundamental cycles*, arXiv:1309.2370v6, §9.2
(Theorem 9.2.10), Prop. 9.2.6(iii), Appendix B.13, and Def. 4.1.2–4.1.3.

Given `Vertical.RegularityPackage` and a `Γ_I`-equivariant continuous orientation on each
smooth stratum `Vertical.smoothPart`, we transport the smooth orientation to the model
`(Y₀, e₀)` of `Vertical.OpenOriented`, extend it uniquely across nodal curves via
`Vertical.canonicalExtension`, deduce `Γ_I`-equivariance at every regular point (including
nodal fixed points), transfer to `HA.singularPair` via `anRelEquivHaAny`, and conclude
`GA.LocallyOrientable` using `VA.PartialPurity.obsLine_free`. `GA.OrientationExists` follows
directly from `OrientationExistence.orientationExists`.
-/

open CategoryTheory TopologicalSpace Topology Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HA
open scoped Manifold ContDiff

noncomputable section

set_option synthInstance.maxHeartbeats 1200000
set_option maxHeartbeats 2400000

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientTopo

/-! ## Rank-1 algebraic lemma -/

private theorem rankOne_intertwines {M N : ModuleCat ℤ}
    (e : M ≃+ ℤ) (Φ : M ≃+ N) (α : M ⟶ M) (β : N ⟶ N)
    (hΦ : ∀ v : M, β.hom (Φ v) = Φ (α.hom v)) (g : M ⟶ N) :
    α ≫ g = g ≫ β := by
  apply ModuleCat.hom_ext
  apply DFunLike.ext
  intro v
  change g.hom (α.hom v) = β.hom (g.hom v)
  let u : M := e.symm 1
  have hrep : ∀ w : M, w = e w • u := fun w => by
    apply e.injective
    simp [u]
  let a : ℤ := e (Φ.symm (g.hom u))
  have hgu : g.hom u = a • Φ u := by
    have h1 : Φ.symm (g.hom u) = a • u := hrep (Φ.symm (g.hom u))
    have h2 := congrArg Φ h1
    simpa [map_zsmul] using h2
  have hg : ∀ w : M, g.hom w = a • Φ w := fun w => by
    conv_lhs => rw [hrep w]
    rw [map_zsmul, hgu, ← mul_zsmul, mul_comm (e w) a, mul_zsmul, ← map_zsmul, ← hrep w]
  symm
  rw [hg v, map_zsmul, hΦ v, ← hg (α.hom v)]

/-! ## Transport of `continuousOrientation` along a homeomorphism -/

private theorem mapsTo_compl_of_injective {X Y : Type} {f : X → Y}
    (hf : Function.Injective f) (x : X) :
    ∀ y ∈ ({x}ᶜ : Set X), f y ∈ ({f x}ᶜ : Set Y) := by
  intro y hy hfx
  exact hy (hf hfx)

private theorem mapsTo_compl_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) (x : X) :
    ∀ y ∈ ({x}ᶜ : Set X), φ y ∈ ({φ x}ᶜ : Set Y) :=
  mapsTo_compl_of_injective φ.injective x

private theorem mapsTo_compl_homeo_symm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) (y : Y) :
    ∀ z ∈ ({y}ᶜ : Set Y), φ.symm z ∈ ({φ.symm y}ᶜ : Set X) :=
  mapsTo_compl_of_injective φ.symm.injective y

private theorem mapsTo_compl_homeo_from_symm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) (y : Y) :
    ∀ w ∈ ({φ.symm y}ᶜ : Set X), φ w ∈ ({y}ᶜ : Set Y) := by
  intro w hw hwy
  exact hw (Set.mem_singleton_iff.2 (by rw [← Set.mem_singleton_iff.1 hwy, φ.symm_apply_apply]))

private theorem mapsTo_compl_homeo_symm_from {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) (x : X) :
    ∀ w ∈ ({φ x}ᶜ : Set Y), φ.symm w ∈ ({x}ᶜ : Set X) := by
  intro w hw hwx
  exact hw (Set.mem_singleton_iff.2 (by rw [← Set.mem_singleton_iff.1 hwx, φ.apply_symm_apply]))

private def transportOrient {Y Y₀ L : Type} [TopologicalSpace Y] [TopologicalSpace Y₀]
    [AddCommGroup L] (m : ℕ) (S : Set Y) (ψ : Y ≃ₜ Y₀)
    (f : ∀ x : ↥S, L ≃ₗ[ℤ] Vertical.localLine (Y := Y) m x.val) :
    ∀ z : ↥(ψ '' S), L ≃ₗ[ℤ] Vertical.localLine (Y := Y₀) m z.val := fun z =>
  let hx : ψ.symm z.val ∈ S := by
    rcases z.property with ⟨y, hy, hyz⟩
    rwa [← hyz, ψ.symm_apply_apply]
  (f ⟨ψ.symm z.val, hx⟩).trans
    (relMapHomeo ψ (mapsTo_compl_homeo_from_symm ψ z.val) (mapsTo_compl_homeo_symm ψ z.val) m)

private theorem transportOrient_continuous {Y Y₀ L : Type} [TopologicalSpace Y]
    [TopologicalSpace Y₀] [AddCommGroup L] (m : ℕ) (S : Set Y) (ψ : Y ≃ₜ Y₀)
    (f : ∀ x : ↥S, L ≃ₗ[ℤ] Vertical.localLine (Y := Y) m x.val)
    (hf : Vertical.continuousOrientation m S f) :
    Vertical.continuousOrientation m (ψ '' S) (transportOrient m S ψ f) := by
  intro z v
  have hxz : ψ.symm z.val ∈ S := by
    rcases z.property with ⟨y, hy, hyz⟩
    rwa [← hyz, ψ.symm_apply_apply]
  obtain ⟨U, hU_open, hxzU, hUS, c, hc_cyc, hc_eq⟩ := hf ⟨ψ.symm z.val, hxz⟩ v
  let U' : Set Y₀ := ψ.symm ⁻¹' U
  have hU'_open : IsOpen U' := hU_open.preimage ψ.symm.continuous
  have hzU' : z.val ∈ U' := hxzU
  have hU'S : U' ⊆ ψ '' S := fun w hw => ⟨ψ.symm w, hUS hw, ψ.apply_symm_apply w⟩
  have hU_maps : ∀ a ∈ (Uᶜ : Set Y), ψ a ∈ (U'ᶜ : Set Y₀) := by
    intro a ha ha'
    exact ha (by simpa [U'] using ha')
  refine ⟨U', hU'_open, hzU', hU'S, AN.SingHom.pushChain (ψ : C(Y, Y₀)) m c,
    AN.SingHom.pushChain_relCycles (ψ : C(Y, Y₀)) hU_maps m hc_cyc, ?_⟩
  intro w hw
  have hxw : ψ.symm w.val ∈ S := hUS hw
  obtain ⟨hcw, hrel⟩ := hc_eq ⟨ψ.symm w.val, hxw⟩ hw
  have hAB := mapsTo_compl_homeo_from_symm ψ w.val
  refine ⟨AN.SingHom.pushChain_relCycles (ψ : C(Y, Y₀)) hAB m hcw, ?_⟩
  have := congrArg (AN.SingHom.relMap (ψ : C(Y, Y₀)) hAB m) hrel
  simpa [transportOrient, relMapHomeo, AN.SingHom.relMap_relClass] using this

/-! ## Coordinate and chart homeomorphisms for `gwAtlas` -/

section GWHomeos

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]
  {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W}
  {β : H₂ X} {g n : ℕ} {Idx : Type}
  (data : Idx → ThickeningDatum g n atlas J)

/-- Homeomorphism between `Coeff (FinFam data I)` (with `paramTopology`) and `GA.E (gwLabels data) I`. -/
private def obsHomeo (I : Finset Idx) :
    @Homeomorph (Coeff (FinFam data I)) (GA.E (gwLabels data) I)
      (paramTopology (FinFam data I)) inferInstance :=
  letI : ∀ i : ↥I, TopologicalSpace (data i.val).obstruction.E :=
    fun i => moduleTopology ℝ (data i.val).obstruction.E
  haveI : ∀ i : ↥I, IsModuleTopology ℝ (data i.val).obstruction.E := fun _ => ⟨rfl⟩
  haveI : ∀ i : ↥I, ContinuousAdd (data i.val).obstruction.E :=
    fun _ => IsModuleTopology.toContinuousAdd ℝ _
  haveI : ∀ i : ↥I, ContinuousSMul ℝ (data i.val).obstruction.E :=
    fun _ => IsModuleTopology.toContinuousSMul ℝ _
  haveI : ∀ i : ↥I, ContinuousNeg (data i.val).obstruction.E := fun i =>
    ⟨by
      have h : (fun x : (data i.val).obstruction.E => (-1 : ℝ) • x) = Neg.neg := by
        funext x; exact neg_one_smul ℝ x
      rw [← h]
      exact continuous_const.smul continuous_id⟩
  haveI : ∀ i : ↥I, TopologicalAddGroup (data i.val).obstruction.E := fun _ => {}
  haveI : ∀ i : ↥I, Module.Finite ℝ (data i.val).obstruction.E :=
    fun i => (data i.val).obstruction.finite_real
  Homeomorph.piCongrRight fun i =>
    { toEquiv := (data i.val).obstruction.coords.toEquiv
      continuous_toFun :=
        IsModuleTopology.continuous_of_linearMap (data i.val).obstruction.coords.toLinearMap
      continuous_invFun :=
        LinearMap.continuous_of_finiteDimensional (data i.val).obstruction.coords.symm.toLinearMap }

private theorem obsHomeo_zero (I : Finset Idx) :
    obsHomeo data I 0 = 0 := by
  ext i
  exact map_zero (data i.val).obstruction.coords

private theorem obsHomeo_symm_zero (I : Finset Idx) :
    letI := paramTopology (FinFam data I)
    (obsHomeo data I).symm 0 = 0 := by
  letI := paramTopology (FinFam data I)
  funext i
  exact map_zero (data i.val).obstruction.coords.symm

private theorem finrank_coeff_eq_dimE (I : Finset Idx) :
    Module.finrank ℝ (Coeff (FinFam data I)) = GA.dimE (gwLabels data) I := by
  haveI : ∀ i : ↥I, Module.Finite ℝ (data i.val).obstruction.E :=
    fun i => (data i.val).obstruction.finite_real
  rw [Module.finrank_pi_fintype ℝ]
  unfold GA.dimE GA.Labels.dim gwLabels
  dsimp only
  simp_rw [finrank_euclideanSpace_fin]
  exact Finset.sum_coe_sort I (fun a => Module.finrank ℝ (data a).obstruction.E)

private def regEquiv
    (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
    (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I))
    (I : Finset Idx) :
    @Homeomorph ↥(chartReg data β hs I) ↥(Vertical.locus J β (FinFam data I))
      (@instTopologicalSpaceSubtype _ _ (chartTop data β hs τ I))
      (@instTopologicalSpaceSubtype _ _ (τ I)) :=
  letI := τ I
  letI : TopologicalSpace (ChartSpace data β hs I) := chartTop data β hs τ I
  { toFun := fun y => ⟨chartPt data β hs I y.val, y.property⟩
    invFun := fun z => ⟨(chartPt data β hs I).symm z.val, by
      change chartPt data β hs I ((chartPt data β hs I).symm z.val) ∈
        Vertical.locus J β (FinFam data I)
      rw [Equiv.apply_symm_apply]
      exact z.property⟩
    left_inv := fun y => Subtype.ext ((chartPt data β hs I).symm_apply_apply y.val)
    right_inv := fun z => Subtype.ext ((chartPt data β hs I).apply_symm_apply z.val)
    continuous_toFun := (continuous_induced_dom.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_induced_rng.2 ?_
      have heq : (fun z : ↥(Vertical.locus J β (FinFam data I)) =>
          chartPt data β hs I ((chartPt data β hs I).symm z.val)) = Subtype.val := by
        funext z
        exact (chartPt data β hs I).apply_symm_apply z.val
      change Continuous (fun z : ↥(Vertical.locus J β (FinFam data I)) =>
        chartPt data β hs I ((chartPt data β hs I).symm z.val))
      rw [heq]
      exact continuous_subtype_val }

private theorem smoothPart_smul (I : Finset Idx) (γ : ThickenedMap.Gamma (FinFam data I))
    (z : ↥(Vertical.locus J β (FinFam data I)))
    (hz : z ∈ Vertical.smoothPart J β (FinFam data I))
    (hγz : γ • z.val ∈ Vertical.locus J β (FinFam data I)) :
    (⟨γ • z.val, hγz⟩ : ↥(Vertical.locus J β (FinFam data I))) ∈
      Vertical.smoothPart J β (FinFam data I) := by
  obtain ⟨a, ha, hnodes⟩ := hz
  refine ⟨StableThickened.act γ a, ?_, hnodes⟩
  change (StableThickened.act γ a).classOf = γ • z.val
  rw [← ha]
  rfl

end GWHomeos

/-! ## Equivariance of the canonical extension and bridge to `LocallyOrientable` -/

private theorem equivariant_at_fixed_point
    {Y₀ L : Type} [TopologicalSpace Y₀] [AddCommGroup L]
    {m : ℕ} {S : Set Y₀}
    (hCan : Vertical.canonicalExtension (Y := Y₀) m S L)
    (f₀ : ∀ z : ↥S, L ≃ₗ[ℤ] Vertical.localLine (Y := Y₀) m z.val)
    (hf₀_cont : Vertical.continuousOrientation m S f₀)
    (T : Y₀ ≃ₜ Y₀) (ρ : L ≃ₗ[ℤ] L)
    (hTS : ∀ z : ↥S, T z.val ∈ S)
    (hf₀_eqv : ∀ (z : ↥S) (v : L),
      AN.SingHom.relMap (T : C(Y₀, Y₀)) (mapsTo_compl_homeo T z.val) m (f₀ z v) =
        f₀ ⟨T z.val, hTS z⟩ (ρ v))
    (y₀ : Y₀) (hy₀ : T y₀ = y₀) :
    ∃ F₀ : L ≃ₗ[ℤ] Vertical.localLine (Y := Y₀) m y₀,
      ∀ (hmaps : ∀ w ∈ ({y₀}ᶜ : Set Y₀), T w ∈ ({y₀}ᶜ : Set Y₀)) (v : L),
        AN.SingHom.relMap (T : C(Y₀, Y₀)) hmaps m (F₀ v) = F₀ (ρ v) := by
  obtain ⟨F, ⟨hF_cont, hF_ext⟩, hF_uniq⟩ := hCan.2 f₀ hf₀_cont
  let Fγ : ∀ y : Y₀, L ≃ₗ[ℤ] Vertical.localLine (Y := Y₀) m y := fun y =>
    ρ.trans ((F (T y)).trans
      (relMapHomeo T.symm (mapsTo_compl_homeo_symm_from T y) (mapsTo_compl_homeo T y) m))
  have hFγ_cont : ∀ y : Y₀, ∀ v : L, ∃ U : Set Y₀, IsOpen U ∧ y ∈ U ∧
      ∃ c : AN.SingHom.Chain m Y₀, c ∈ AN.SingHom.relCycles Uᶜ m ∧
        ∀ z ∈ U, ∃ h : c ∈ AN.SingHom.relCycles ({z}ᶜ) m, AN.SingHom.relClass c h = Fγ z v := by
    intro y v
    obtain ⟨U, hU_open, hTyU, c, hc_cyc, hc_eq⟩ := hF_cont (T y) (ρ v)
    let U' : Set Y₀ := T ⁻¹' U
    have hU'_open : IsOpen U' := hU_open.preimage T.continuous
    have hyU' : y ∈ U' := hTyU
    have hU_maps : ∀ a ∈ (Uᶜ : Set Y₀), T.symm a ∈ (U'ᶜ : Set Y₀) := by
      intro a ha ha'
      exact ha (by simpa [U'] using ha')
    refine ⟨U', hU'_open, hyU', AN.SingHom.pushChain (T.symm : C(Y₀, Y₀)) m c,
      AN.SingHom.pushChain_relCycles (T.symm : C(Y₀, Y₀)) hU_maps m hc_cyc, ?_⟩
    intro z hz
    obtain ⟨hcz, hrel⟩ := hc_eq (T z) hz
    have hAB := mapsTo_compl_homeo_symm_from T z
    refine ⟨AN.SingHom.pushChain_relCycles (T.symm : C(Y₀, Y₀)) hAB m hcz, ?_⟩
    have := congrArg (AN.SingHom.relMap (T.symm : C(Y₀, Y₀)) hAB m) hrel
    simpa [Fγ, relMapHomeo, AN.SingHom.relMap_relClass] using this
  have hFγ_ext : ∀ z : ↥S, Fγ z.val = f₀ z := by
    intro z
    ext v
    have hAB := mapsTo_compl_homeo_symm_from T z.val
    change AN.SingHom.relMap (T.symm : C(Y₀, Y₀)) hAB m (F (T z.val) (ρ v)) = f₀ z v
    rw [hF_ext ⟨T z.val, hTS z⟩, ← hf₀_eqv z v, ← relMap_comp]
    have hid : (T.symm : C(Y₀, Y₀)).comp (T : C(Y₀, Y₀)) = ContinuousMap.id Y₀ := by
      ext w; exact T.symm_apply_apply w
    rw [relMap_congr hid _ (fun _ h => h), relMap_id]
  have hFeq : Fγ = F := hF_uniq Fγ ⟨hFγ_cont, hFγ_ext⟩
  refine ⟨F y₀, fun hmaps v => ?_⟩
  have hAB := mapsTo_compl_homeo_symm_from T y₀
  have h0 : AN.SingHom.relMap (T.symm : C(Y₀, Y₀)) hAB m (F (T y₀) (ρ v)) = F y₀ v :=
    congrArg (fun G : ∀ y : Y₀, L ≃ₗ[ℤ] Vertical.localLine (Y := Y₀) m y => G y₀ v) hFeq
  have h1 := congrArg (AN.SingHom.relMap (T : C(Y₀, Y₀)) hmaps m) h0
  rw [← relMap_comp] at h1
  have hid : (T : C(Y₀, Y₀)).comp (T.symm : C(Y₀, Y₀)) = ContinuousMap.id Y₀ := by
    ext w; exact T.apply_symm_apply w
  have h2 : ∀ (y₁ : Y₀) (hy : y₁ = y₀)
      (h12 : ∀ w ∈ ({y₁}ᶜ : Set Y₀),
        ((T : C(Y₀, Y₀)).comp (T.symm : C(Y₀, Y₀))) w ∈ ({y₀}ᶜ : Set Y₀))
      (u : L),
      AN.SingHom.relMap ((T : C(Y₀, Y₀)).comp (T.symm : C(Y₀, Y₀))) h12 m (F y₁ u) = F y₀ u := by
    rintro _ rfl h12 u
    rw [relMap_congr hid _ (fun _ h => h), relMap_id]
  rw [h2 (T y₀) hy₀ _ (ρ v)] at h1
  exact h1.symm

private theorem locallyOrientable_at_point
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
    [ChartedSpace V X] (W : ClosedSymplectic V X)
    (atlas : ThickeningAtlas) (J : TameJ W) (β : H₂ X) (g n : ℕ)
    (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
    (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
    (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I))
    (h : ChartLaws data β hs τ) (hst : ForgetStableStatement data β)
    (hb : ForgetBijection hst) (hf : FootLaws data β hs h hst hb)
    (c : ℤ)
    (hA : AtlasLaws data β hs h (gwFootprints data β hs h hst hb hf)
      (virtualDimension g n (Module.finrank ℝ V) c))
    (hcompact : @CompactSpace _ (chartTop data β hs τ ∅))
    (hc : Covering data β hst)
    (I : Finset Idx)
    (hOpen : Vertical.OpenOriented (α := FinFam data I) (J := J) (β := β) (τ I) c)
    (d₀ m₀ : ℕ)
    (hd₀ : Module.finrank ℝ (Coeff (FinFam data I)) = d₀)
    (hm₀ : (virtualDimension g n (Module.finrank ℝ V) c +
      (Module.finrank ℝ (Coeff (FinFam data I)) : ℤ)).toNat = m₀)
    (hd_eq : d₀ = GA.dimE (gwLabels data) I) :
    letI := chartTop data β hs τ ∅
    haveI := hcompact
    haveI := h.t2 ∅
    let A := gwAtlas data β hs h hst hb hf
      (virtualDimension g n (Module.finrank ℝ V) c) hA hc hcompact
    m₀ = GA.regDim A I →
    ( letI := τ I
      letI := paramTopology (FinFam data I)
      ∃ Y : Type, ∃ _ : TopologicalSpace Y,
        ∃ e : ↥(Vertical.locus J β (FinFam data I)) ≃ₜ Y,
        ∃ f : ∀ x : ↥(e '' Vertical.smoothPart J β (FinFam data I)),
          Vertical.localLine (Y := Coeff (FinFam data I)) d₀ (0 : Coeff (FinFam data I)) ≃ₗ[ℤ]
            Vertical.localLine (Y := Y) m₀ x.val,
          Vertical.continuousOrientation m₀ (e '' Vertical.smoothPart J β (FinFam data I)) f ∧
          ∀ (γ : ThickenedMap.Gamma (FinFam data I))
            (T : C(Y, Y)) (_ : ∀ y : Y, (e.symm (T y)).val = γ • (e.symm y).val)
            (ρ : C(Coeff (FinFam data I), Coeff (FinFam data I)))
            (_ : ∀ u i, ρ u i = (data i.val).obstruction.act (γ i) (u i))
            (x : ↥(e '' Vertical.smoothPart J β (FinFam data I)))
            (hx' : T x.val ∈ e '' Vertical.smoothPart J β (FinFam data I))
            (hmapsY : ∀ y ∈ ({x.val}ᶜ : Set Y), T y ∈ ({T x.val}ᶜ : Set Y))
            (hmapsE : ∀ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))),
              ρ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))))
            (v : Vertical.localLine (Y := Coeff (FinFam data I)) d₀ (0 : Coeff (FinFam data I))),
            AN.SingHom.relMap T hmapsY m₀ (f x v) =
              f ⟨T x.val, hx'⟩ (AN.SingHom.relMap ρ hmapsE d₀ v)) →
    ∀ (x : ↥(A.charts.reg I)) (γ : GA.Gamma (gwLabels data) I)
      (hfix : A.charts.act I γ x.val = x.val)
      (f : GA.ObsLine (gwLabels data) I ℤ ⟶ GA.chartLine A I x ℤ),
      GA.obsLineAction (gwLabels data) I γ ≫ f = f ≫ GA.chartLineAction A I x γ hfix := by
  letI := chartTop data β hs τ ∅
  haveI := hcompact
  haveI := h.t2 ∅
  intro A hm_eq hSmoothI x γ hfix f
  letI := τ I
  letI := paramTopology (FinFam data I)
  obtain ⟨_, _, Y₀, hY₀_top, e₀, _, hCan⟩ := hOpen
  letI := hY₀_top
  rw [hm₀, hd₀] at hCan
  obtain ⟨Y, hY_top, e, fS, hfS_cont, hfS_eqv⟩ := hSmoothI
  letI := hY_top
  let ψ : Y ≃ₜ Y₀ := e.symm.trans e₀
  have hψ_img : ψ '' (e '' Vertical.smoothPart J β (FinFam data I)) =
      e₀ '' Vertical.smoothPart J β (FinFam data I) := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, by simp [ψ]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e w, ⟨w, hw, rfl⟩, by simp [ψ]⟩
  let f₀' := transportOrient m₀ (e '' Vertical.smoothPart J β (FinFam data I)) ψ fS
  have hf₀'_cont := transportOrient_continuous m₀ (e '' Vertical.smoothPart J β (FinFam data I))
    ψ fS hfS_cont
  let f₀ : ∀ z : ↥(e₀ '' Vertical.smoothPart J β (FinFam data I)),
      Vertical.localLine (Y := Coeff (FinFam data I)) d₀ 0 ≃ₗ[ℤ]
        Vertical.localLine (Y := Y₀) m₀ z.val :=
    fun z => f₀' ⟨z.val, hψ_img.symm ▸ z.property⟩
  have hf₀_cont : Vertical.continuousOrientation m₀
      (e₀ '' Vertical.smoothPart J β (FinFam data I)) f₀ := by
    have hgen : ∀ (S₂ : Set Y₀) (hS : ψ '' (e '' Vertical.smoothPart J β (FinFam data I)) = S₂),
        Vertical.continuousOrientation m₀ S₂ (fun z => f₀' ⟨z.val, hS.symm ▸ z.property⟩) := by
      rintro _ rfl
      exact hf₀'_cont
    exact hgen _ hψ_img
  let regH : A.Regular I ≃ₜ Y₀ :=
    @Homeomorph.trans (A.Regular I) ↥(Vertical.locus J β (FinFam data I)) Y₀
      inferInstance (@instTopologicalSpaceSubtype _ _ (τ I)) hY₀_top
      (regEquiv data hs τ I) e₀
  let obsH : Coeff (FinFam data I) ≃ₜ GA.E (gwLabels data) I := obsHomeo data I
  let γ' : ThickenedMap.Gamma (FinFam data I) := γ
  let regActHomeo : A.Regular I ≃ₜ A.Regular I :=
    { toFun := GA.regCont A I γ
      invFun := GA.regCont A I γ⁻¹
      left_inv := fun y => by
        have := congrArg (fun k : C(A.Regular I, A.Regular I) => k y) (GA.regCont_mul A I γ⁻¹ γ)
        simpa [GA.regCont_one] using this.symm
      right_inv := fun y => by
        have := congrArg (fun k : C(A.Regular I, A.Regular I) => k y) (GA.regCont_mul A I γ γ⁻¹)
        simpa [GA.regCont_one] using this.symm
      continuous_toFun := (GA.regCont A I γ).continuous
      continuous_invFun := (GA.regCont A I γ⁻¹).continuous }
  let T_homeo : Y₀ ≃ₜ Y₀ := (regH.symm.trans regActHomeo).trans regH
  have hT_smul : ∀ y : Y₀, (e₀.symm (T_homeo y)).val = γ' • (e₀.symm y).val := fun y => by
    simp only [T_homeo, regH, Homeomorph.trans_apply, Homeomorph.symm_trans_apply,
      Homeomorph.symm_apply_apply]
    change chartPt data β hs I (chartAct data β hs I γ ((chartPt data β hs I).symm (e₀.symm y).val)) =
      γ' • (e₀.symm y).val
    unfold chartAct
    simp only [Equiv.apply_symm_apply]
    rfl
  have hT_smooth : ∀ z : ↥(e₀ '' Vertical.smoothPart J β (FinFam data I)),
      T_homeo z.val ∈ e₀ '' Vertical.smoothPart J β (FinFam data I) := by
    rintro ⟨z, ⟨w, hw, rfl⟩⟩
    refine ⟨e₀.symm (T_homeo (e₀ w)), ?_, e₀.apply_symm_apply _⟩
    have hsm : (e₀.symm (T_homeo (e₀ w))).val = γ' • w.val := by
      simpa using hT_smul (e₀ w)
    have hmem : (⟨γ' • w.val, hsm ▸ (e₀.symm (T_homeo (e₀ w))).property⟩ :
        ↥(Vertical.locus J β (FinFam data I))) ∈ Vertical.smoothPart J β (FinFam data I) :=
      smoothPart_smul data I γ' w hw _
    have heq : e₀.symm (T_homeo (e₀ w)) = ⟨γ' • w.val, hsm ▸ (e₀.symm (T_homeo (e₀ w))).property⟩ :=
      Subtype.ext hsm
    rwa [heq]
  let rhoActHomeo : GA.E (gwLabels data) I ≃ₜ GA.E (gwLabels data) I :=
    { toFun := GA.rhoMap (gwLabels data) I γ
      invFun := GA.rhoMap (gwLabels data) I γ⁻¹
      left_inv := fun u => by
        have := congrArg (fun k : C(GA.E (gwLabels data) I, GA.E (gwLabels data) I) => k u)
          (GA.rhoMap_mul (gwLabels data) I γ⁻¹ γ)
        simpa [GA.rhoMap_one] using this.symm
      right_inv := fun u => by
        have := congrArg (fun k : C(GA.E (gwLabels data) I, GA.E (gwLabels data) I) => k u)
          (GA.rhoMap_mul (gwLabels data) I γ γ⁻¹)
        simpa [GA.rhoMap_one] using this.symm
      continuous_toFun := (GA.rhoMap (gwLabels data) I γ).continuous
      continuous_invFun := (GA.rhoMap (gwLabels data) I γ⁻¹).continuous }
  let ρ_homeo : Coeff (FinFam data I) ≃ₜ Coeff (FinFam data I) :=
    (obsH.trans rhoActHomeo).trans obsH.symm
  have hρ_act : ∀ u i, ρ_homeo u i = (data i.val).obstruction.act (γ' i) (u i) := fun u i => by
    change (data i.val).obstruction.coords.symm
      ((data i.val).obstruction.rho (γ i) ((data i.val).obstruction.coords (u i))) = _
    rw [ObstructionModule.rho_coords, LinearEquiv.symm_apply_apply]
  have hρ_zero : ρ_homeo 0 = 0 := by
    funext i
    rw [hρ_act]
    exact smul_zero _
  have hρ_maps : ∀ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))),
      ρ_homeo u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))) := by
    intro u hu h0
    exact hu (Set.mem_singleton_iff.2 (ρ_homeo.injective ((Set.mem_singleton_iff.1 h0).trans hρ_zero.symm)))
  have hρ_symm_maps : ∀ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))),
      ρ_homeo.symm u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))) := by
    intro u hu h0
    apply hu
    have := congrArg ρ_homeo (Set.mem_singleton_iff.1 h0)
    exact Set.mem_singleton_iff.2 (by simpa [hρ_zero] using this)
  let ρ_lin : Vertical.localLine (Y := Coeff (FinFam data I)) d₀ 0 ≃ₗ[ℤ]
      Vertical.localLine (Y := Coeff (FinFam data I)) d₀ 0 :=
    relMapHomeo ρ_homeo hρ_maps hρ_symm_maps d₀
  have hf₀_eqv : ∀ (z : ↥(e₀ '' Vertical.smoothPart J β (FinFam data I)))
      (v : Vertical.localLine (Y := Coeff (FinFam data I)) d₀ 0),
      AN.SingHom.relMap (T_homeo : C(Y₀, Y₀)) (mapsTo_compl_homeo T_homeo z.val) m₀ (f₀ z v) =
        f₀ ⟨T_homeo z.val, hT_smooth z⟩ (ρ_lin v) := by
    intro z v
    let TY : Y ≃ₜ Y := (ψ.trans T_homeo).trans ψ.symm
    have hTY_smul : ∀ y : Y, (e.symm (TY y)).val = γ' • (e.symm y).val := fun y => by
      simpa [TY, ψ] using hT_smul (ψ y)
    have hy_mem : ψ.symm z.val ∈ e '' Vertical.smoothPart J β (FinFam data I) := by
      rcases z.property with ⟨w, hw, hwz⟩
      exact ⟨w, hw, by rw [← hwz]; simp [ψ]⟩
    have hTY_mem : TY (ψ.symm z.val) ∈ e '' Vertical.smoothPart J β (FinFam data I) := by
      rcases hT_smooth z with ⟨w, hw, hwz⟩
      exact ⟨w, hw, by
        simp only [TY, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
        rw [← hwz]
        simp [ψ]⟩
    have hEqY := hfS_eqv γ' (TY : C(Y, Y)) hTY_smul (ρ_homeo : C(Coeff (FinFam data I), Coeff (FinFam data I)))
      hρ_act ⟨ψ.symm z.val, hy_mem⟩ hTY_mem (mapsTo_compl_homeo TY (ψ.symm z.val)) hρ_maps v
    have hAB1 := mapsTo_compl_homeo_from_symm ψ z.val
    have hAB2 : ∀ w ∈ ({(TY : C(Y, Y)) (ψ.symm z.val)}ᶜ : Set Y), ψ w ∈ ({T_homeo z.val}ᶜ : Set Y₀) := by
      intro w hw hzw
      exact hw (Set.mem_singleton_iff.2 (by
        have := congrArg ψ.symm (Set.mem_singleton_iff.1 hzw)
        simpa [TY] using this))
    have hpush := congrArg (AN.SingHom.relMap (ψ : C(Y, Y₀)) hAB2 m₀) hEqY
    rw [← relMap_comp (ψ : C(Y, Y₀)) (TY : C(Y, Y)) hAB2
      (mapsTo_compl_homeo TY (ψ.symm z.val)) m₀] at hpush
    have hcomp_eq : (ψ : C(Y, Y₀)).comp (TY : C(Y, Y)) =
        (T_homeo : C(Y₀, Y₀)).comp (ψ : C(Y, Y₀)) := by
      ext w; simp [TY]
    have hAB3 : ∀ w ∈ ({ψ.symm z.val}ᶜ : Set Y),
        ((T_homeo : C(Y₀, Y₀)).comp (ψ : C(Y, Y₀))) w ∈ ({T_homeo z.val}ᶜ : Set Y₀) :=
      fun w hw => mapsTo_compl_homeo T_homeo z.val _ (hAB1 w hw)
    rw [relMap_congr hcomp_eq _ hAB3, relMap_comp (T_homeo : C(Y₀, Y₀)) (ψ : C(Y, Y₀))
      (mapsTo_compl_homeo T_homeo z.val) hAB1 m₀] at hpush
    have hTY_eq : TY (ψ.symm z.val) = ψ.symm (T_homeo z.val) := by simp [TY]
    have hRHS_aux : ∀ (a : Y) (h1 : a ∈ e '' Vertical.smoothPart J β (FinFam data I))
        (h2 : ∀ w ∈ ({a}ᶜ : Set Y), ψ w ∈ ({T_homeo z.val}ᶜ : Set Y₀)),
        a = ψ.symm (T_homeo z.val) →
        AN.SingHom.relMap (ψ : C(Y, Y₀)) h2 m₀
          (fS ⟨a, h1⟩
            (AN.SingHom.relMap (ρ_homeo : C(Coeff (FinFam data I), Coeff (FinFam data I)))
              hρ_maps d₀ v)) =
          f₀ ⟨T_homeo z.val, hT_smooth z⟩ (ρ_lin v) := by
      rintro _ h1 h2 rfl
      rfl
    exact hpush.trans (hRHS_aux _ hTY_mem hAB2 hTY_eq)
  have hT_fix : T_homeo (regH x) = regH x := by
    simp only [T_homeo, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    congr 1
    exact Subtype.ext hfix
  obtain ⟨F₀, hF₀_eqv⟩ := equivariant_at_fixed_point hCan f₀ hf₀_cont T_homeo ρ_lin
    hT_smooth hf₀_eqv (regH x) hT_fix
  have hobs_AB : ∀ u ∈ ({(0 : GA.E (gwLabels data) I)}ᶜ : Set (GA.E (gwLabels data) I)),
      obsH.symm u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))) := by
    intro u hu h0
    exact hu (Set.mem_singleton_iff.2 (by
      rw [← obsHomeo_zero data I, ← Set.mem_singleton_iff.1 h0]
      exact (obsH.apply_symm_apply u).symm))
  have hobs_BA : ∀ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))),
      obsH u ∈ ({(0 : GA.E (gwLabels data) I)}ᶜ : Set (GA.E (gwLabels data) I)) := by
    intro u hu h0
    exact hu (Set.mem_singleton_iff.2 (by
      rw [← obsHomeo_symm_zero data I, ← Set.mem_singleton_iff.1 h0]
      exact (obsH.symm_apply_apply u).symm))
  have hreg_AB := mapsTo_compl_homeo_symm_from regH x
  have hreg_BA := mapsTo_compl_homeo regH x
  let e_obs_an : (HA.singularPair ℤ ({0}ᶜ : Set (GA.E (gwLabels data) I))).homology d₀ ≃ₗ[ℤ]
      Vertical.localLine (Y := Coeff (FinFam data I)) d₀ 0 :=
    (anRelEquivHaAny d₀ ({0}ᶜ : Set (GA.E (gwLabels data) I))).symm.trans
      (relMapHomeo obsH.symm hobs_AB hobs_BA d₀)
  let e_reg_an : Vertical.localLine (Y := Y₀) m₀ (regH x) ≃ₗ[ℤ]
      (HA.singularPair ℤ ({x}ᶜ : Set (A.Regular I))).homology m₀ :=
    (relMapHomeo regH.symm hreg_AB hreg_BA m₀).trans
      (anRelEquivHaAny m₀ ({x}ᶜ : Set (A.Regular I)))
  let Φ₀ : (HA.singularPair ℤ ({0}ᶜ : Set (GA.E (gwLabels data) I))).homology d₀ ≃ₗ[ℤ]
      (HA.singularPair ℤ ({x}ᶜ : Set (A.Regular I))).homology m₀ :=
    (e_obs_an.trans F₀).trans e_reg_an
  have hΦ₀_eqv : ∀ v : (HA.singularPair ℤ ({0}ᶜ : Set (GA.E (gwLabels data) I))).homology d₀,
      (HomologicalComplex.homologyMap
        (HA.pairMap ℤ ({x}ᶜ : Set (A.Regular I)) ({x}ᶜ : Set (A.Regular I))
          (GA.regCont A I γ) (GA.regCont_mapsTo A I x γ hfix)) m₀).hom (Φ₀ v) =
      Φ₀ ((HomologicalComplex.homologyMap
        (HA.pairMap ℤ ({0}ᶜ : Set (GA.E (gwLabels data) I)) ({0}ᶜ : Set (GA.E (gwLabels data) I))
          (GA.rhoMap (gwLabels data) I γ) (GA.rhoMap_mapsTo (gwLabels data) I γ)) d₀).hom v) := by
    intro v
    have hT_maps : ∀ w ∈ ({regH x}ᶜ : Set Y₀), T_homeo w ∈ ({regH x}ᶜ : Set Y₀) := by
      intro w hw; simpa [hT_fix] using mapsTo_compl_homeo T_homeo (regH x) w hw
    have hreg_comm : ∀ u : Vertical.localLine (Y := Y₀) m₀ (regH x),
        (HomologicalComplex.homologyMap
          (HA.pairMap ℤ ({x}ᶜ : Set (A.Regular I)) ({x}ᶜ : Set (A.Regular I))
            (GA.regCont A I γ) (GA.regCont_mapsTo A I x γ hfix)) m₀).hom (e_reg_an u) =
        e_reg_an (AN.SingHom.relMap (T_homeo : C(Y₀, Y₀)) hT_maps m₀ u) := by
      intro u
      dsimp only [e_reg_an, LinearEquiv.trans_apply]
      rw [← anRelEquivHaAny_natural m₀ (GA.regCont A I γ) (GA.regCont_mapsTo A I x γ hfix)]
      congr 1
      change AN.SingHom.relMap (GA.regCont A I γ) _ m₀
          (AN.SingHom.relMap (regH.symm : C(Y₀, A.Regular I)) hreg_AB m₀ u) =
        AN.SingHom.relMap (regH.symm : C(Y₀, A.Regular I)) hreg_AB m₀
          (AN.SingHom.relMap (T_homeo : C(Y₀, Y₀)) hT_maps m₀ u)
      rw [← relMap_comp, ← relMap_comp]
      have hc : (GA.regCont A I γ).comp (regH.symm : C(Y₀, A.Regular I)) =
          (regH.symm : C(Y₀, A.Regular I)).comp (T_homeo : C(Y₀, Y₀)) := by
        ext w; simp [T_homeo, regActHomeo]
      exact relMap_congr hc _ _ m₀ u
    have hobs_comm : ∀ w : (HA.singularPair ℤ ({0}ᶜ : Set (GA.E (gwLabels data) I))).homology d₀,
        ρ_lin (e_obs_an w) = e_obs_an ((HomologicalComplex.homologyMap
          (HA.pairMap ℤ ({0}ᶜ : Set (GA.E (gwLabels data) I)) ({0}ᶜ : Set (GA.E (gwLabels data) I))
            (GA.rhoMap (gwLabels data) I γ) (GA.rhoMap_mapsTo (gwLabels data) I γ)) d₀).hom w) := by
      intro w
      obtain ⟨u, rfl⟩ := (anRelEquivHaAny d₀ ({0}ᶜ : Set (GA.E (gwLabels data) I))).surjective w
      rw [← anRelEquivHaAny_natural d₀ (GA.rhoMap (gwLabels data) I γ)
        (GA.rhoMap_mapsTo (gwLabels data) I γ)]
      change AN.SingHom.relMap (ρ_homeo : C(Coeff (FinFam data I), Coeff (FinFam data I))) hρ_maps d₀
          (AN.SingHom.relMap (obsH.symm : C(GA.E (gwLabels data) I, Coeff (FinFam data I))) hobs_AB d₀
            ((anRelEquivHaAny d₀ _).symm (anRelEquivHaAny d₀ _ u))) =
        AN.SingHom.relMap (obsH.symm : C(GA.E (gwLabels data) I, Coeff (FinFam data I))) hobs_AB d₀
          ((anRelEquivHaAny d₀ _).symm (anRelEquivHaAny d₀ _
            (AN.SingHom.relMap (GA.rhoMap (gwLabels data) I γ) _ d₀ u)))
      simp only [LinearEquiv.symm_apply_apply]
      rw [← relMap_comp, ← relMap_comp]
      have hc : (ρ_homeo : C(Coeff (FinFam data I), Coeff (FinFam data I))).comp
            (obsH.symm : C(GA.E (gwLabels data) I, Coeff (FinFam data I))) =
          (obsH.symm : C(GA.E (gwLabels data) I, Coeff (FinFam data I))).comp
            (GA.rhoMap (gwLabels data) I γ) := by
        ext z; simp [ρ_homeo, rhoActHomeo]
      exact relMap_congr hc _ _ d₀ u
    dsimp only [Φ₀, LinearEquiv.trans_apply]
    rw [hreg_comm, hF₀_eqv hT_maps, hobs_comm]
  have hnotbd : x.val ∉ A.charts.bd I := Set.not_mem_empty _
  have hcl : GA.chartLine A I x ℤ = GA.interiorLine A I x ℤ := GA.chartLine_of_not_bd A I x hnotbd ℤ
  have hcla : GA.chartLineAction A I x γ hfix =
      (eqToHom hcl ≫ GA.interiorLineAction A I x γ hfix ≫ eqToHom hcl.symm :
        GA.chartLine A I x ℤ ⟶ GA.chartLine A I x ℤ) := by
    unfold GA.chartLineAction
    exact dif_neg hnotbd
  let g_int : GA.ObsLine (gwLabels data) I ℤ ⟶ GA.interiorLine A I x ℤ := f ≫ eqToHom hcl
  have hmain : GA.obsLineAction (gwLabels data) I γ ≫ g_int =
      g_int ≫ GA.interiorLineAction A I x γ hfix := by
    obtain ⟨e_free⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free (gwLabels data) I ℤ
    cases hd_eq
    cases hm_eq
    rcases e_free with ⟨⟨⟨toF, mapAdd⟩, _⟩, invF, lInv, rInv⟩
    let e_add : GA.ObsLine (gwLabels data) I ℤ ≃+ ℤ :=
      { toFun := toF
        invFun := invF
        left_inv := lInv
        right_inv := rInv
        map_add' := mapAdd }
    let Φ_add : (HA.singularPair ℤ ({0}ᶜ : Set (GA.E (gwLabels data) I))).homology
          (GA.dimE (gwLabels data) I) ≃+
        (HA.singularPair ℤ ({x}ᶜ : Set (A.Regular I))).homology (GA.regDim A I) :=
      { toFun := Φ₀.toFun
        invFun := Φ₀.invFun
        left_inv := Φ₀.left_inv
        right_inv := Φ₀.right_inv
        map_add' := Φ₀.map_add' }
    exact rankOne_intertwines e_add Φ_add
      (GA.obsLineAction (gwLabels data) I γ)
      (GA.interiorLineAction A I x γ hfix)
      hΦ₀_eqv g_int
  rw [hcla]
  have := congrArg (fun k => k ≫ eqToHom hcl.symm) hmain
  simpa [g_int, Category.assoc] using this

/-! ## Main theorem -/

theorem Main.proved :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X)
      (atlas : ThickeningAtlas) (J : TameJ W) (β : H₂ X) (g n : ℕ)
      (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
      (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
      (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
      (∀ I, Vertical.TopologyFor D (τ I)) →
      ∀ (h : ChartLaws data β hs τ) (hst : ForgetStableStatement data β)
        (hb : ForgetBijection hst) (hf : FootLaws data β hs h hst hb)
        (c : ℤ), FirstChernNumber J β c →
        ∀ (hA : AtlasLaws data β hs h (gwFootprints data β hs h hst hb hf)
            (virtualDimension g n (Module.finrank ℝ V) c))
          (hcompact : @CompactSpace _ (chartTop data β hs τ ∅))
          (hc : Covering data β hst),
          Vertical.RegularityPackage data β D →
          (∀ I : Finset Idx,
            letI := τ I
            letI := paramTopology (FinFam data I)
            let d := Module.finrank ℝ (Coeff (FinFam data I))
            let m := virtualDimension g n (Module.finrank ℝ V) c + (d : ℤ)
            ∃ Y : Type, ∃ _ : TopologicalSpace Y,
              ∃ e : ↥(Vertical.locus J β (FinFam data I)) ≃ₜ Y,
              ∃ f : ∀ x : ↥(e '' Vertical.smoothPart J β (FinFam data I)),
                Vertical.localLine (Y := Coeff (FinFam data I)) d (0 : Coeff (FinFam data I)) ≃ₗ[ℤ]
                  Vertical.localLine (Y := Y) m.toNat x.val,
                Vertical.continuousOrientation m.toNat (e '' Vertical.smoothPart J β (FinFam data I)) f ∧
                ∀ (γ : ThickenedMap.Gamma (FinFam data I))
                  (T : C(Y, Y)) (_ : ∀ y : Y, (e.symm (T y)).val = γ • (e.symm y).val)
                  (ρ : C(Coeff (FinFam data I), Coeff (FinFam data I)))
                  (_ : ∀ u i, ρ u i = (data i.val).obstruction.act (γ i) (u i))
                  (x : ↥(e '' Vertical.smoothPart J β (FinFam data I)))
                  (hx' : T x.val ∈ e '' Vertical.smoothPart J β (FinFam data I))
                  (hmapsY : ∀ y ∈ ({x.val}ᶜ : Set Y), T y ∈ ({T x.val}ᶜ : Set Y))
                  (hmapsE : ∀ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))),
                    ρ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))))
                  (v : Vertical.localLine (Y := Coeff (FinFam data I)) d (0 : Coeff (FinFam data I))),
                  AN.SingHom.relMap T hmapsY m.toNat (f x v) =
                    f ⟨T x.val, hx'⟩ (AN.SingHom.relMap ρ hmapsE d v)) →
          letI := chartTop data β hs τ ∅
          haveI := hcompact
          haveI := h.t2 ∅
          GA.LocallyOrientable (gwAtlas data β hs h hst hb hf
            (virtualDimension g n (Module.finrank ℝ V) c) hA hc hcompact) ∧
          ∀ (R : Type) [CommRing R],
            GA.OrientationExists (gwAtlas data β hs h hst hb hf
              (virtualDimension g n (Module.finrank ℝ V) c) hA hc hcompact) R := by
  intro V _ _ X _ _ W D atlas J β g n Idx _ data hs τ hτ h hst hb hf c hc1 hA hcompact hc
    hreg hsmooth
  letI := chartTop data β hs τ ∅
  haveI := hcompact
  haveI := h.t2 ∅
  refine ⟨?_, fun R _ =>
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists
      Idx (ChartSpace data β hs ∅) (virtualDimension g n (Module.finrank ℝ V) c) _ R⟩
  intro I x _ γ hfix f
  have hOpen := (hreg.2 c hc1 τ hτ).1 I
  have hd_eq : Module.finrank ℝ (Coeff (FinFam data I)) = GA.dimE (gwLabels data) I :=
    finrank_coeff_eq_dimE data I
  have hm_eq : (virtualDimension g n (Module.finrank ℝ V) c +
      (Module.finrank ℝ (Coeff (FinFam data I)) : ℤ)).toNat =
      GA.regDim (gwAtlas data β hs h hst hb hf
        (virtualDimension g n (Module.finrank ℝ V) c) hA hc hcompact) I := by
    unfold GA.regDim gwAtlas
    dsimp only
    rw [hd_eq]
  exact locallyOrientable_at_point W atlas J β g n Idx data hs τ h hst hb hf c hA hcompact hc
    I hOpen (Module.finrank ℝ (Coeff (FinFam data I)))
    (virtualDimension g n (Module.finrank ℝ V) c +
      (Module.finrank ℝ (Coeff (FinFam data I)) : ℤ)).toNat
    rfl rfl hd_eq hm_eq (hsmooth I) x γ hfix f

end ImplicitAtlas.Impl.Full.GW.AtlasOrientTopo

end
