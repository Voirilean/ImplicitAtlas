import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.Transport
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.Sections
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm
import ImplicitAtlas.Impl.Full.FA.SystemLift.Main

/-!
Change of coefficients `ℤ → R` of an orientation system and of its identification on the top
closed stratum, together with the value equations of Definition 7.5.3 (iv).
-/

noncomputable section

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient (pullbackOrientation pullbackFiber)
open ImplicitAtlas.Full.GA.Impl.ScalarOrient (Chg chg_unique)
open scoped TensorProduct Classical

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Injectivity of the maps of chart lines -/

section Inj

variable {X X' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  (𝔄 : GA.Atlas X ι d) (𝔅 : GA.Atlas X' κ d') {I : Finset ι} {J : Finset κ}
  {y : 𝔄.Regular I} {y' : 𝔅.Regular J}

theorem interiorLineMap_injective (χ : C(𝔄.Regular I, 𝔅.Regular J))
    (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ) (hb : y.val ∉ 𝔄.charts.bd I) (hb' : y'.val ∉ 𝔅.charts.bd J)
    (hn : GA.regDim 𝔄 I = GA.regDim 𝔅 J) (hχo : Topology.IsOpenEmbedding χ) (hz : χ y = y') :
    Function.Injective (interiorLineMap 𝔄 𝔅 χ hχ hb hb' hn).hom := by
  have h1 : IsIso (HomologicalComplex.homologyMap
      (HA.pairMap ℤ ({y}ᶜ : Set (𝔄.Regular I)) ({y'}ᶜ : Set (𝔅.Regular J)) χ hχ)
      (GA.regDim 𝔄 I)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective ℤ χ hχo y y' hz _ hχ)
  have h2 : IsIso (interiorLineMap 𝔄 𝔅 χ hχ hb hb' hn) := by
    unfold interiorLineMap
    infer_instance
  exact ((ConcreteCategory.isIso_iff_bijective _).mp h2).1

theorem boundaryLineMap_injective (χ : C(GA.BoundaryRegular 𝔄 I, GA.BoundaryRegular 𝔅 J))
    (hb : y.val ∈ 𝔄.charts.bd I) (hb' : y'.val ∈ 𝔅.charts.bd J)
    (hχ : Set.MapsTo χ {(⟨y, hb⟩ : GA.BoundaryRegular 𝔄 I)}ᶜ
      {(⟨y', hb'⟩ : GA.BoundaryRegular 𝔅 J)}ᶜ)
    (hn : GA.regDim 𝔄 I = GA.regDim 𝔅 J) (hχo : Topology.IsOpenEmbedding χ)
    (hz : χ ⟨y, hb⟩ = ⟨y', hb'⟩) :
    Function.Injective (boundaryLineMap 𝔄 𝔅 χ hb hb' hχ hn).hom := by
  have h1 : IsIso (HomologicalComplex.homologyMap
      (HA.pairMap ℤ ({(⟨y, hb⟩ : GA.BoundaryRegular 𝔄 I)}ᶜ : Set (GA.BoundaryRegular 𝔄 I))
        ({(⟨y', hb'⟩ : GA.BoundaryRegular 𝔅 J)}ᶜ : Set (GA.BoundaryRegular 𝔅 J)) χ hχ)
      (GA.regDim 𝔄 I - 1)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective ℤ χ hχo _ _ hz _ hχ)
  have h2 : IsIso (boundaryLineMap 𝔄 𝔅 χ hb hb' hχ hn) := by
    unfold boundaryLineMap
    infer_instance
  exact ((ConcreteCategory.isIso_iff_bijective _).mp h2).1

end Inj

/-! ### The chart maps are homeomorphisms onto the charts of `pA` -/

section Emb

variable {Z S μ κ : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [PartialOrder S]
  [Fintype S] [DecidableEq μ] [Fintype μ] [DecidableEq κ] {d : ℤ}
  (SA : StratifiedAtlas Z S μ d) (hv : ClosedStratumValid SA) (s0 : S)
  (htop : ∀ t : S, t ≤ s0) (hbdry : SA.baseStrata.boundary = {t | t < s0})
  (pA : GA.Atlas Z κ d) (f : μ → κ)
  (hc : ∀ I : Finset μ, SA.atlas.charts.space I ≃ₜ pA.charts.space (I.image f))
  (hr : IsRestriction SA.atlas.toPre pA.toPre f (fun x y => x = y) hc)

def chiTHomeo (I : Finset μ) :
    (closedAtlas SA hv s0).Regular I ≃ₜ pA.Regular (I.image f) where
  toFun := chiT SA hv s0 pA f hc hr I
  invFun z := ⟨⟨(hc I).symm z.val, htop _⟩,
    (hr.2.2.2.2.2.1 I ((hc I).symm z.val)).2
      (Eq.subst (motive := fun w => w ∈ pA.charts.reg (I.image f))
        ((hc I).apply_symm_apply z.val).symm z.property)⟩
  left_inv y := Subtype.ext (Subtype.ext ((hc I).symm_apply_apply y.val.val))
  right_inv z := Subtype.ext ((hc I).apply_symm_apply z.val)
  continuous_toFun := (chiT SA hv s0 pA f hc hr I).continuous
  continuous_invFun :=
    (((hc I).symm.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _

include htop in
theorem chiT_isOpenEmbedding (I : Finset μ) :
    Topology.IsOpenEmbedding (chiT SA hv s0 pA f hc hr I) :=
  (chiTHomeo SA hv s0 htop pA f hc hr I).isOpenEmbedding

def chiBHomeo (I : Finset μ) :
    GA.BoundaryRegular (closedAtlas SA hv s0) I ≃ₜ GA.BoundaryRegular pA (I.image f) where
  toFun := chiB SA hv s0 hbdry pA f hc hr I
  invFun z := ⟨(chiTHomeo SA hv s0 htop pA f hc hr I).symm z.val,
    (bdT SA hv s0 hbdry pA f hc hr I _).2 (by
      change ((chiTHomeo SA hv s0 htop pA f hc hr I)
        ((chiTHomeo SA hv s0 htop pA f hc hr I).symm z.val)).val ∈ pA.charts.bd (I.image f)
      rw [Homeomorph.apply_symm_apply]
      exact z.property)⟩
  left_inv y := Subtype.ext ((chiTHomeo SA hv s0 htop pA f hc hr I).symm_apply_apply y.val)
  right_inv z := Subtype.ext ((chiTHomeo SA hv s0 htop pA f hc hr I).apply_symm_apply z.val)
  continuous_toFun := (chiB SA hv s0 hbdry pA f hc hr I).continuous
  continuous_invFun :=
    ((chiTHomeo SA hv s0 htop pA f hc hr I).symm.continuous.comp
      continuous_subtype_val).subtype_mk _

include htop in
theorem chiB_isOpenEmbedding (I : Finset μ) :
    Topology.IsOpenEmbedding (chiB SA hv s0 hbdry pA f hc hr I) :=
  (chiBHomeo SA hv s0 htop hbdry pA f hc hr I).isOpenEmbedding

end Emb

/-! ### A generator of the fibre of an orientation system, seen through `R ⊗ -` -/

theorem exists_tensor_gen {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (I : Finset ι) (y : A.Regular I) {F : Type} [AddCommGroup F] {mF : Module ℤ F}
    (φ : F ≃+ HomL ℤ A I y) :
    ∃ g0 : F, ∀ t : R ⊗[ℤ] F, ∃ r : R, t = r ⊗ₜ[ℤ] g0 := by
  obtain ⟨h0, uR, cR, h0gen, -⟩ := hom_gen ℤ R A I y
  refine ⟨φ.symm h0, ?_⟩
  have hgen : ∀ g : F, ∃ n : ℤ, g = n • φ.symm h0 := by
    intro g
    obtain ⟨n, hn⟩ := h0gen.surjective (φ g)
    refine ⟨n, φ.injective ?_⟩
    rw [map_zsmul, AddEquiv.apply_symm_apply, ← hn]
    refine DFunLike.ext _ _ fun v => ?_
    exact int_smul_eq_zsmul (GA.chartLine A I y ℤ).isModule n (h0 v)
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
  | tmul r g =>
    obtain ⟨n, rfl⟩ := hgen g
    refine ⟨n • r, ?_⟩
    rw [← int_smul_eq_zsmul mF]
    exact (TensorProduct.smul_tmul n r (φ.symm h0)).symm
  | add a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r + s, (TensorProduct.add_tmul _ _ _).symm⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar (topBase ec compatible_ec
  locallyOrientable_closed regT chiT chiB mapsTo_chiT mapsTo_chiB footT bdT regDimT exists_phi
  interior_value boundary_value psi tcongr thetaO thetaO_tcongr thetaX e_thetaX eAdd bc bc_spec
  bcLin_tmul obs_gen valueAt_phi interiorLineMap_injective boundaryLineMap_injective
  chiT_isOpenEmbedding chiB_isOpenEmbedding exists_tensor_gen)

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000

theorem augConeScalar :
    ∀ {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
    {subB : CornerAtlas D} [∀ t, Finite (subB.index t)]
    {R : Type} [CommRing R] (data : AugmentationData subB R)
    {t : FlowTriple Q} (s : D.X.Strata t)
    {κ : Type} [DecidableEq κ] (pA : GA.Atlas (CornerSpace D t s) κ (cornerDim D t s))
    (O : GA.OrientationSystem (CornerSpace D t s) ℤ)
    (e : GA.OrientationIdentification pA ℤ O)
    (_ : GA.CompatibleIdentification pA ℤ O e) (_ : GA.LocallyOrientable pA)
    (f : cornerIndex D subB.index t s → κ)
    (hc : ∀ I : Finset (cornerIndex D subB.index t s),
      (subB.atlas t s).atlas.charts.space I ≃ₜ pA.charts.space (I.image f))
    (_ : IsRestriction (subB.atlas t s).atlas.toPre pA.toPre f (fun x y => x = y) hc),
    GA.LocallyOrientable (closedA data t (le_refl s)) ∧
    ∃ (O' : GA.OrientationSystem
          ↥(closedStratum (subB.atlas t s).baseStrata ⟨s, le_refl s⟩) R)
      (e' : GA.OrientationIdentification (closedA data t (le_refl s)) R O')
      (_ : GA.CompatibleIdentification (closedA data t (le_refl s)) R O' e')
      (Φ : GA.coeffSections O R ≃ₗ[R]
        ↥((orientationSections O' ∅).obj ⟨Set.univ, isCompact_univ⟩))
      (θ : ∀ x : ↥(closedStratum (subB.atlas t s).baseStrata ⟨s, le_refl s⟩),
        R ⊗[ℤ] O.fiber x.val ≃ₗ[R] O'.fiber x),
      (∀ (σ : GA.coeffSections O R) x,
        valueAt O' ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x) (Φ σ) =
          θ x (GA.sectionValue O R x.val σ)) ∧
      (∀ x (I : Finset (cornerIndex D subB.index t s)) (y : (closedA data t (le_refl s)).Regular I)
        (p : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val ((closedA data t (le_refl s)).base x))
        (hy : y.val ∉ (closedA data t (le_refl s)).charts.bd I) (sx : R ⊗[ℤ] O.fiber x.val)
        (w : GA.ObsLine (closedA data t (le_refl s)).lab I R) (c : GA.interiorLine (closedA data t (le_refl s)) I y R),
        IntValue data s pA O e f (fun I => ⟨fun z => hc I z.val, (hc I).continuous.comp continuous_subtype_val⟩) x sx I y hy w c →
          (eqToHom (GA.chartLine_of_not_bd (closedA data t (le_refl s)) I y hy R)).hom (e' I x y p (θ x sx) w) = c) ∧
      (∀ x (I : Finset (cornerIndex D subB.index t s)) (y : GA.BoundaryRegular (closedA data t (le_refl s)) I)
        (p : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val.val ((closedA data t (le_refl s)).base x))
        (sx : R ⊗[ℤ] O.fiber x.val)
        (w : GA.ObsLine (closedA data t (le_refl s)).lab I R) (c : GA.boundaryLine (closedA data t (le_refl s)) I y.val y.property R),
        BdValue data s pA O e f (fun I => ⟨fun z => hc I z.val, (hc I).continuous.comp continuous_subtype_val⟩) x sx I y w c →
          (eqToHom (GA.chartLine_of_bd (closedA data t (le_refl s)) I y.val y.property R)).hom
            (e' I x y.val p (θ x sx) w) = c) ∧
      (∀ x (I : Finset (cornerIndex D subB.index t s)) (y : (closedA data t (le_refl s)).Regular I)
        (_ : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val ((closedA data t (le_refl s)).base x))
        (hy : y.val ∉ (closedA data t (le_refl s)).charts.bd I),
        ∃ w : GA.ObsLine (closedA data t (le_refl s)).lab I R, Function.Bijective (fun r : R => r • w) ∧
          ∀ sx : R ⊗[ℤ] O.fiber x.val, ∃ c, IntValue data s pA O e f (fun I => ⟨fun z => hc I z.val, (hc I).continuous.comp continuous_subtype_val⟩) x sx I y hy w c) ∧
      (∀ x (I : Finset (cornerIndex D subB.index t s)) (y : GA.BoundaryRegular (closedA data t (le_refl s)) I)
        (_ : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val.val ((closedA data t (le_refl s)).base x)),
        ∃ w : GA.ObsLine (closedA data t (le_refl s)).lab I R, Function.Bijective (fun r : R => r • w) ∧
          ∀ sx : R ⊗[ℤ] O.fiber x.val, ∃ c, BdValue data s pA O e f (fun I => ⟨fun z => hc I z.val, (hc I).continuous.comp continuous_subtype_val⟩) x sx I y w c) := by
  intro Y Q D subB _ R _ data t s κ _ pA O e he hlo f hc hr
  have htop : ∀ u : CornerStrata D t s, u ≤ ⟨s, le_refl s⟩ := fun u => u.2
  have hbdry : (subB.atlas t s).baseStrata.boundary = {u | u < ⟨s, le_refl s⟩} := by
    rw [subB.baseStrata_eq t s]; rfl
  have hdim : (subB.atlas t s).baseStrata.dim ⟨s, le_refl s⟩ = cornerDim D t s := by
    rw [subB.baseStrata_eq t s]
    change (D.stratification t).dim s = cornerDim D t s
    exact D.stratification_dim _ _
  have hloC : GA.LocallyOrientable (closedA data t (le_refl s)) :=
    locallyOrientable_closed (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
      pA f hc hr hlo
  obtain ⟨O', e', he'⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists
      (cornerIndex D subB.index t s) _ _ (closedA data t (le_refl s)) R (data.units t s) hloC
  refine ⟨hloC, O', e', he', ?_⟩
  have he_c := compatible_ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
    pA f hc hr O e he
  refine ⟨AugConeScalar.phi (closedA data t (le_refl s)) R
      (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O
      (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
      O' e' he_c he',
    fun x => thetaO (closedA data t (le_refl s)) R
      (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O
      (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
      O' e' x, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ x
    exact valueAt_phi (closedA data t (le_refl s)) R
      (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O
      (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
      O' e' he_c he' σ x
  · intro x I y p hy sx w c h
    obtain ⟨g0, r, hsx, y', hy'v, hf', hy', φ, hφ0, hφ, hd, χ, hχ0, hχ, hn, wz, cz, cR,
      h1, h2, h3, h4⟩ := h
    obtain ⟨v, rfl⟩ : ∃ v, pullbackFiber
        (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O x v = g0 :=
      ⟨(psi (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O x).symm g0,
        (psi (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O x).apply_symm_apply g0⟩
    have hθ : thetaO (closedA data t (le_refl s)) R
          (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O
          (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
          O' e' x sx =
        thetaX (closedA data t (le_refl s)) R
          (pullbackOrientation (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O)
          (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
          O' e' x (r ⊗ₜ[ℤ] v) := by
      rw [hsx]
      exact thetaO_tcongr (closedA data t (le_refl s)) R
        (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O
        (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
        O' e' x (r ⊗ₜ[ℤ] v)
    have hχ' : χ = chiT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ pA f hc hr I :=
      ContinuousMap.ext fun z => Subtype.ext (hχ0 z)
    have hχy : χ y = y' := Subtype.ext ((hχ0 y).trans hy'v.symm)
    have hχo : Topology.IsOpenEmbedding χ := by
      rw [hχ']
      exact chiT_isOpenEmbedding (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop
        pA f hc hr I
    have hcz : cz = ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
        pA f hc hr O e I x y p v wz := by
      apply interiorLineMap_injective (closedA data t (le_refl s)) pA χ hχ hy hy' hn hχo hχy
      refine h1.trans ?_
      exact interior_value (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
        pA f hc hr O e I x y p y' hy'v hf' hy hy' φ hφ0 hφ hd χ hχ0 hχ hn v wz
    have hbc := bc_spec ℤ R (closedA data t (le_refl s)) I y
      (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
        pA f hc hr O e I x y p v) wz w h2
    rw [hcz] at h3
    change (eqToHom (GA.chartLine_of_not_bd (closedA data t (le_refl s)) I y hy R)).hom
      (e' I x y p (thetaO (closedA data t (le_refl s)) R
        (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O
        (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
        O' e' x sx) w) = c
    rw [hθ, e_thetaX (closedA data t (le_refl s)) R
      (pullbackOrientation (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O)
      (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
      O' e' he_c he' x I y p, bcLin_tmul]
    refine Eq.trans ?_ h4.symm
    change (eqToHom (GA.chartLine_of_not_bd (closedA data t (le_refl s)) I y hy R)).hom
      (r • (bc ℤ R (closedA data t (le_refl s)) I y
        (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
          pA f hc hr O e I x y p v) w)) = r • cR
    rw [map_smul]
    exact congrArg (fun z => r • z) (chg_unique ℤ R _ _ _ _ _ (hbc.2 hy) h3)
  · intro x I y p sx w c h
    obtain ⟨g0, r, hsx, y', hy'v, hf', hy', φ, hφ0, hφ, hd, χ, hχ0, hχ, hn, wz, cz, cR,
      h1, h2, h3, h4⟩ := h
    obtain ⟨v, rfl⟩ : ∃ v, pullbackFiber
        (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O x v = g0 :=
      ⟨(psi (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O x).symm g0,
        (psi (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O x).apply_symm_apply g0⟩
    have hθ : thetaO (closedA data t (le_refl s)) R
          (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O
          (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
          O' e' x sx =
        thetaX (closedA data t (le_refl s)) R
          (pullbackOrientation (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O)
          (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
          O' e' x (r ⊗ₜ[ℤ] v) := by
      rw [hsx]
      exact thetaO_tcongr (closedA data t (le_refl s)) R
        (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O
        (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
        O' e' x (r ⊗ₜ[ℤ] v)
    have hχ' : χ = chiB (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ hbdry pA f hc hr I :=
      ContinuousMap.ext fun z => Subtype.ext (Subtype.ext (hχ0 z))
    have hχy : χ ⟨y.val, y.property⟩ = ⟨y', hy'⟩ :=
      Subtype.ext (Subtype.ext ((hχ0 _).trans hy'v.symm))
    have hχo : Topology.IsOpenEmbedding χ := by
      rw [hχ']
      exact chiB_isOpenEmbedding (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry
        pA f hc hr I
    have hcz : cz = ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
        pA f hc hr O e I x y.val p v wz := by
      apply boundaryLineMap_injective (closedA data t (le_refl s)) pA χ y.property hy' hχ hn hχo
        hχy
      refine h1.trans ?_
      exact boundary_value (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
        pA f hc hr O e I x y.val p y' hy'v hf' y.property hy' φ hφ0 hφ hd χ hχ0 hχ hn v wz
    have hbc := bc_spec ℤ R (closedA data t (le_refl s)) I y.val
      (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
        pA f hc hr O e I x y.val p v) wz w h2
    rw [hcz] at h3
    change (eqToHom (GA.chartLine_of_bd (closedA data t (le_refl s)) I y.val y.property R)).hom
      (e' I x y.val p (thetaO (closedA data t (le_refl s)) R
        (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O
        (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
        O' e' x sx) w) = c
    rw [hθ, e_thetaX (closedA data t (le_refl s)) R
      (pullbackOrientation (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O)
      (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
      O' e' he_c he' x I y.val p, bcLin_tmul]
    refine Eq.trans ?_ h4.symm
    change (eqToHom (GA.chartLine_of_bd (closedA data t (le_refl s)) I y.val y.property R)).hom
      (r • (bc ℤ R (closedA data t (le_refl s)) I y.val
        (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
          pA f hc hr O e I x y.val p v) w)) = r • cR
    rw [map_smul]
    exact congrArg (fun z => r • z) (chg_unique ℤ R _ _ _ _ _ (hbc.1 y.property) h3)
  · intro x I y p hy
    obtain ⟨u, uR, huu, _, huR⟩ := obs_gen ℤ R (closedA data t (le_refl s)).lab I
    refine ⟨uR, huR, fun sx => ?_⟩
    obtain ⟨g0, hall⟩ := exists_tensor_gen (mF := inferInstance) (closedA data t (le_refl s)) R I y
      (eAdd (closedA data t (le_refl s))
        (pullbackOrientation (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O)
        (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
        x I y p)
    obtain ⟨r, hrr⟩ := hall
      ((tcongr R (psi (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O x)).symm sx)
    have hsx : sx = r ⊗ₜ[ℤ]
        pullbackFiber (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O x g0 :=
      (LinearEquiv.symm_apply_eq _).mp hrr
    obtain ⟨φ, hφ0, hφ, hd⟩ := exists_phi (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop
      hbdry hdim pA f hc hr I
    have hy' : (regT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ pA f hc hr I y).val ∉
        pA.charts.bd (I.image f) := fun h =>
      hy ((bdT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ hbdry pA f hc hr I y).2 h)
    have hf' := footT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ pA f hc hr I x y p
    have hbc := bc_spec ℤ R (closedA data t (le_refl s)) I y
      (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
        pA f hc hr O e I x y p g0) u uR huu
    refine ⟨r • (eqToHom (GA.chartLine_of_not_bd (closedA data t (le_refl s)) I y hy R)).hom
        (bc ℤ R (closedA data t (le_refl s)) I y
          (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
            pA f hc hr O e I x y p g0) uR),
      pullbackFiber (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O x g0, r, hsx,
      regT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ pA f hc hr I y, rfl, hf', hy',
      φ, hφ0, hφ, hd,
      chiT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ pA f hc hr I, fun _ => rfl,
      mapsTo_chiT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ pA f hc hr I y,
      regDimT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr I,
      u, ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
        pA f hc hr O e I x y p g0 u, _, ?_, huu, hbc.2 hy, rfl⟩
    exact (interior_value (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
      pA f hc hr O e I x y p _ rfl hf' hy hy' φ hφ0 hφ hd
      (chiT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ pA f hc hr I) (fun _ => rfl)
      (mapsTo_chiT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ pA f hc hr I y)
      (regDimT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr I)
      g0 u).symm
  · intro x I y p
    obtain ⟨u, uR, huu, _, huR⟩ := obs_gen ℤ R (closedA data t (le_refl s)).lab I
    refine ⟨uR, huR, fun sx => ?_⟩
    obtain ⟨g0, hall⟩ := exists_tensor_gen (mF := inferInstance) (closedA data t (le_refl s)) R I y.val
      (eAdd (closedA data t (le_refl s))
        (pullbackOrientation (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O)
        (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr O e)
        x I y.val p)
    obtain ⟨r, hrr⟩ := hall
      ((tcongr R (psi (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O x)).symm sx)
    have hsx : sx = r ⊗ₜ[ℤ]
        pullbackFiber (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O x g0 :=
      (LinearEquiv.symm_apply_eq _).mp hrr
    obtain ⟨φ, hφ0, hφ, hd⟩ := exists_phi (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop
      hbdry hdim pA f hc hr I
    have hy' : (regT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ pA f hc hr I y.val).val ∈
        pA.charts.bd (I.image f) :=
      (bdT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ hbdry pA f hc hr I y.val).1 y.property
    have hf' := footT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ pA f hc hr I x y.val p
    have hbc := bc_spec ℤ R (closedA data t (le_refl s)) I y.val
      (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
        pA f hc hr O e I x y.val p g0) u uR huu
    refine ⟨r • (eqToHom (GA.chartLine_of_bd (closedA data t (le_refl s)) I y.val y.property
          R)).hom
        (bc ℤ R (closedA data t (le_refl s)) I y.val
          (ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
            pA f hc hr O e I x y.val p g0) uR),
      pullbackFiber (topBase (subB.atlas t s) ⟨s, le_refl s⟩ htop) O x g0, r, hsx,
      regT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ pA f hc hr I y.val, rfl, hf', hy',
      φ, hφ0, hφ, hd,
      chiB (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ hbdry pA f hc hr I, fun _ => rfl,
      mapsTo_chiB (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ hbdry pA f hc hr I y.val
        y.property hy',
      regDimT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr I,
      u, ec (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
        pA f hc hr O e I x y.val p g0 u, _, ?_, huu, hbc.1 y.property, rfl⟩
    exact (boundary_value (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim
      pA f hc hr O e I x y.val p _ rfl hf' y.property hy' φ hφ0 hφ hd
      (chiB (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ hbdry pA f hc hr I) (fun _ => rfl)
      (mapsTo_chiB (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ hbdry pA f hc hr I y.val
        y.property hy')
      (regDimT (subB.atlas t s) (data.valid t s) ⟨s, le_refl s⟩ htop hbdry hdim pA f hc hr I)
      g0 u).symm

end ImplicitAtlas.Full.FA.AugmentedCoherence

end
