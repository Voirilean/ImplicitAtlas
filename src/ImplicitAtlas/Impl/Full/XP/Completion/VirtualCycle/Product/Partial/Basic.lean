/-
Pardon, *The implicit atlas theorem*, (4.2.13) and (6.3.2): the geometric exterior product of
invariant twisted chains of the two factors, pushed to the deformation space of the product
atlas, and coefficients in the product of the dual orientation lines.
-/
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.Basic
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Specs.Full.VA.RelativePartial
import ImplicitAtlas.Specs.Full.VA.ExteriorDualLine
import ImplicitAtlas.Impl.Full.VA.ExteriorDeformationProduct.Basic

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Partial

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.RegradedPairing
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}
  {A : GA.Atlas X ι d} {B : GA.Atlas Y κ e} {P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)}
  {chart : ∀ (I : Finset ι) (J : Finset κ),
    P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J}
  (hc : IsProductCharts A B P chart) (R : Type) [CommRing R]

/-! ### The labels of `P` -/

theorem productGammaLeft_inv {L₁ : GA.Labels.{0,0} ι} {L₂ : GA.Labels.{0,0} κ}
    {L : GA.Labels.{0,0} (ι ⊕ κ)} (hl : L = productLabels L₁ L₂) (g : GA.Gamma L Finset.univ) :
    productGammaLeft hl g⁻¹ = (productGammaLeft hl g)⁻¹ := by
  subst hl; rfl

theorem productGammaRight_inv {L₁ : GA.Labels.{0,0} ι} {L₂ : GA.Labels.{0,0} κ}
    {L : GA.Labels.{0,0} (ι ⊕ κ)} (hl : L = productLabels L₁ L₂) (g : GA.Gamma L Finset.univ) :
    productGammaRight hl g⁻¹ = (productGammaRight hl g)⁻¹ := by
  subst hl; rfl

/-! ### The product of the orientation lines -/

include hc in
theorem dimE_product :
    GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ =
      GA.dimE P.lab Finset.univ := by
  rw [← VA.finrank_obstruction A.lab, ← VA.finrank_obstruction B.lab,
    ← VA.finrank_obstruction P.lab, ← Module.finrank_prod]
  exact (obsE hc.lab).toLinearEquiv.finrank_eq

/-- The product of the dual orientation lines of the two factors. -/
def obsDual :
    Module.Dual R (GA.ObsLine A.lab Finset.univ R) →ₗ[R]
      Module.Dual R (GA.ObsLine B.lab Finset.univ R) →ₗ[R]
        Module.Dual R (GA.ObsLine P.lab Finset.univ R) :=
  ExteriorDual.prodDual R (obsE hc.lab) (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
    (GA.dimE P.lab Finset.univ) (dimE_product hc)
    (VA.finrank_obstruction _ _) (VA.finrank_obstruction _ _)

theorem obsDual_action (γ : GA.Gamma P.lab Finset.univ)
    (u : Module.Dual R (GA.ObsLine A.lab Finset.univ R))
    (v : Module.Dual R (GA.ObsLine B.lab Finset.univ R)) :
    dualObs R P.lab Finset.univ γ (obsDual hc R u v) =
      obsDual hc R (dualObs R A.lab Finset.univ (productGammaLeft hc.lab γ) u)
        (dualObs R B.lab Finset.univ (productGammaRight hc.lab γ) v) := by
  apply ExteriorDual.prodDual_unique
  intro x y
  have hΦ : ∀ z : GA.E A.lab Finset.univ × GA.E B.lab Finset.univ,
      GA.rhoMap P.lab Finset.univ γ⁻¹ (obsE hc.lab z) =
        obsE hc.lab (GA.rhoMap A.lab Finset.univ (productGammaLeft hc.lab γ)⁻¹ z.1,
          GA.rhoMap B.lab Finset.univ (productGammaRight hc.lab γ)⁻¹ z.2) := fun z => by
    rw [← productGammaLeft_inv, ← productGammaRight_inv]
    exact rhoI_obsE hc.lab γ⁻¹ z
  have hn := ExteriorDual.prodClass_natural R (obsE hc.lab)
    (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
    (GA.dimE P.lab Finset.univ) (dimE_product hc)
    _ (GA.rhoMap_mapsTo _ _ _) _ (GA.rhoMap_mapsTo _ _ _) _ (GA.rhoMap_mapsTo _ _ _) hΦ x y
  have hu := CategoryTheory.congr_fun (HomologicalComplex.homologyπ_naturality
    (HA.pairMap R _ _ _ (GA.rhoMap_mapsTo A.lab Finset.univ (productGammaLeft hc.lab γ)⁻¹))
    (GA.dimE A.lab Finset.univ)) x
  have hv := CategoryTheory.congr_fun (HomologicalComplex.homologyπ_naturality
    (HA.pairMap R _ _ _ (GA.rhoMap_mapsTo B.lab Finset.univ (productGammaRight hc.lab γ)⁻¹))
    (GA.dimE B.lab Finset.univ)) y
  refine (congrArg (obsDual hc R u v) hn).trans ?_
  refine (ExteriorDual.prodDual_apply R _ _ _ _ _ _ _ u v _ _).trans ?_
  exact congr (congrArg (fun a b => u a * b) hu.symm) (congrArg v hv.symm)

/-! ### The product of twisted chains -/

variable (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y)

/-- `X_{I₁,J₁} × X_{I₂,J₂} → (X × Y)_{I₁ ⊔ I₂, J₁ ⊔ J₂}` as a continuous map. -/
def prodMapD : C(↥(deform A I₁ J₁) × ↥(deform B I₂ J₂),
    ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂))) :=
  ⟨prodDeform hc I₁ J₁ I₂ J₂, (prodDeform hc I₁ J₁ I₂ J₂).continuous⟩

theorem prodMapD_mapsTo : Set.MapsTo (prodMapD hc I₁ J₁ I₂ J₂)
    (HA.relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ)
    (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productSupport K₁ K₂))ᶜ := by
  intro z hz h
  have h' := (prodDeform_supp hc I₁ J₁ I₂ J₂ K₁ K₂ z).1 h
  rcases hz with hz | hz
  · exact hz.1 h'.1
  · exact hz.2 h'.2

/-- The product of relative chains, pushed to the product deformation space. -/
def prodChainMap (n : ℕ) :
    (HA.singularPair R (HA.relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ)).X n →ₗ[R]
      (HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
        (productSupport K₁ K₂))ᶜ).X n :=
  ((HA.pairMap R _ _ (prodMapD hc I₁ J₁ I₂ J₂)
    (prodMapD_mapsTo hc I₁ J₁ I₂ J₂ K₁ K₂)).f n).hom'

/-- The twisted product before taking invariants. -/
def rawPair (p q : ℕ) :
    ((HA.singularPair R (supp A I₁ J₁ K₁)ᶜ).X p ⊗[R]
        Module.Dual R (GA.ObsLine A.lab Finset.univ R)) →ₗ[R]
      ((HA.singularPair R (supp B I₂ J₂ K₂)ᶜ).X q ⊗[R]
        Module.Dual R (GA.ObsLine B.lab Finset.univ R)) →ₗ[R]
      ((HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
          (productSupport K₁ K₂))ᶜ).X (p+q) ⊗[R]
        Module.Dual R (GA.ObsLine P.lab Finset.univ R)) :=
  (TwistedShuffle.tensorPair
    (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q) (obsDual hc R)).compr₂
    (TensorProduct.map (prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+q)) LinearMap.id)

theorem rawPair_invariant (γ : GA.Gamma P.lab Finset.univ) (p q : ℕ)
    (a : (HA.singularPair R (supp A I₁ J₁ K₁)ᶜ).X p ⊗[R]
      Module.Dual R (GA.ObsLine A.lab Finset.univ R))
    (b : (HA.singularPair R (supp B I₂ J₂ K₂)ᶜ).X q ⊗[R]
      Module.Dual R (GA.ObsLine B.lab Finset.univ R))
    (ha : ∀ γ', diagonal R A.lab Finset.univ (HA.singularPair R (supp A I₁ J₁ K₁)ᶜ)
      (deformChainAct A R I₁ J₁ K₁) p γ' a = a)
    (hb : ∀ γ', diagonal R B.lab Finset.univ (HA.singularPair R (supp B I₂ J₂ K₂)ᶜ)
      (deformChainAct B R I₂ J₂ K₂) q γ' b = b) :
    diagonal R P.lab Finset.univ _
        (deformChainAct P R (productIndex I₁ I₂) (productIndex J₁ J₂)
          (productSupport K₁ K₂)) (p+q) γ
        (rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q a b) =
      rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q a b := by
  let α : C(↥(deform A I₁ J₁), ↥(deform A I₁ J₁)) :=
    ⟨deformAct A I₁ J₁ (productGammaLeft hc.lab γ), continuous_deformAct A I₁ J₁ (productGammaLeft hc.lab γ)⟩
  let β : C(↥(deform B I₂ J₂), ↥(deform B I₂ J₂)) :=
    ⟨deformAct B I₂ J₂ (productGammaRight hc.lab γ), continuous_deformAct B I₂ J₂ (productGammaRight hc.lab γ)⟩
  have hα : Set.MapsTo α (supp A I₁ J₁ K₁)ᶜ (supp A I₁ J₁ K₁)ᶜ :=
    fun x hx h => hx ((deformAct_mem_supp_iff A I₁ J₁ _ K₁ x).mp h)
  have hβ : Set.MapsTo β (supp B I₂ J₂ K₂)ᶜ (supp B I₂ J₂ K₂)ᶜ :=
    fun x hx h => hx ((deformAct_mem_supp_iff B I₂ J₂ _ K₂ x).mp h)
  have e : HA.pairMap R _ _ (prodMapD hc I₁ J₁ I₂ J₂)
          (prodMapD_mapsTo hc I₁ J₁ I₂ J₂ K₁ K₂) ≫
        deformChainAct P R (productIndex I₁ I₂) (productIndex J₁ J₂)
          (productSupport K₁ K₂) γ =
      HA.pairMap R _ _ (α.prodMap β) (HA.relativeShuffleSet_mapsTo α β hα hβ) ≫
        HA.pairMap R _ _ (prodMapD hc I₁ J₁ I₂ J₂)
          (prodMapD_mapsTo hc I₁ J₁ I₂ J₂ K₁ K₂) := by
    unfold deformChainAct
    rw [HA.pairMap_comp, HA.pairMap_comp]
    apply RelativePartial.pairCongr
    rintro ⟨x, y⟩
    exact prodDeform_act hc I₁ J₁ I₂ J₂ γ (x, y)
  have e' : ((deformChainAct P R (productIndex I₁ I₂) (productIndex J₁ J₂)
          (productSupport K₁ K₂) γ).f (p+q)).hom' ∘ₗ
        prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+q) =
      prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+q) ∘ₗ
        ((HA.pairMap R _ _ (α.prodMap β) (HA.relativeShuffleSet_mapsTo α β hα hβ)).f (p+q)).hom' :=
    congrArg (fun k => (k.f (p+q)).hom') e
  have h₁ : TensorProduct.map
        ((HA.pairMap R _ _ (α.prodMap β) (HA.relativeShuffleSet_mapsTo α β hα hβ)).f (p+q)).hom'
        (dualObs R P.lab Finset.univ γ)
        (TwistedShuffle.tensorPair
          (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q) (obsDual hc R) a b) =
      TwistedShuffle.tensorPair
        (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q) (obsDual hc R)
        (diagonal R A.lab Finset.univ (HA.singularPair R (supp A I₁ J₁ K₁)ᶜ)
          (deformChainAct A R I₁ J₁ K₁) p (productGammaLeft hc.lab γ) a)
        (diagonal R B.lab Finset.univ (HA.singularPair R (supp B I₂ J₂ K₂)ᶜ)
          (deformChainAct B R I₂ J₂ K₂) q (productGammaRight hc.lab γ) b) :=
    TwistedShuffle.tensorPair_map (R := R)
      (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q) (obsDual hc R)
      (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q) (obsDual hc R)
      _ _ _ _ _ _
      (fun x y => adjoin_pairMap_shuffle R _ _ _ _ α β hα hβ p q x y)
      (fun u v => obsDual_action hc R γ u v) a b
  change TensorProduct.map
      ((deformChainAct P R (productIndex I₁ I₂) (productIndex J₁ J₂)
        (productSupport K₁ K₂) γ).f (p+q)).hom'
      (dualObs R P.lab Finset.univ γ)
      (TensorProduct.map (prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+q)) LinearMap.id
        (TwistedShuffle.tensorPair
          (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q) (obsDual hc R)
          a b)) = _
  refine (DeformationProduct.map_square R _ _ _ _ _ e' _).trans ?_
  rw [h₁, ha, hb]
  rfl

/-- Invariant twisted chains of the first factor. -/
abbrev srcA : ChainComplex (ModuleCat.{0} R) ℕ := twistedChains A R I₁ J₁ K₁

/-- Invariant twisted chains of the second factor. -/
abbrev srcB : ChainComplex (ModuleCat.{0} R) ℕ := twistedChains B R I₂ J₂ K₂

/-- Invariant twisted chains of the product. -/
abbrev tgtP : ChainComplex (ModuleCat.{0} R) ℕ :=
  twistedChains P R (productIndex I₁ I₂) (productIndex J₁ J₂)
    (productSupport K₁ K₂)

/-- The pairing of invariant chains. -/
def pairing : RegradedPairing.Pairing (srcA (A := A) R I₁ J₁ K₁) (srcB (B := B) R I₂ J₂ K₂)
    (tgtP (P := P) R I₁ J₁ I₂ J₂ K₁ K₂) :=
  fun p q => LinearMap.mk₂ R
    (fun x y =>
      (⟨rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p x)
          (fixedVal R B.lab Finset.univ _ _ q y),
        fun γ => rawPair_invariant hc R I₁ J₁ I₂ J₂ K₁ K₂ γ p q _ _
          (fixedVal_invariant R A.lab Finset.univ _ _ p x)
          (fixedVal_invariant R B.lab Finset.univ _ _ q y)⟩ :
        fixedPart R P.lab Finset.univ
          (HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
            (productSupport K₁ K₂))ᶜ)
          (deformChainAct P R (productIndex I₁ I₂) (productIndex J₁ J₂)
            (productSupport K₁ K₂)) (p+q)))
    (fun x x' y => Subtype.ext (by
      change rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p (x + x'))
          (fixedVal R B.lab Finset.univ _ _ q y) =
        rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p x)
            (fixedVal R B.lab Finset.univ _ _ q y) +
          rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p x')
            (fixedVal R B.lab Finset.univ _ _ q y)
      rw [map_add, map_add, LinearMap.add_apply]))
    (fun r x y => Subtype.ext (by
      change rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p (r • x))
          (fixedVal R B.lab Finset.univ _ _ q y) =
        r • rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p x)
          (fixedVal R B.lab Finset.univ _ _ q y)
      rw [map_smul, map_smul, LinearMap.smul_apply]))
    (fun x y y' => Subtype.ext (by
      change rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p x)
          (fixedVal R B.lab Finset.univ _ _ q (y + y')) =
        rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p x)
            (fixedVal R B.lab Finset.univ _ _ q y) +
          rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p x)
            (fixedVal R B.lab Finset.univ _ _ q y')
      rw [map_add, map_add]))
    (fun r x y => Subtype.ext (by
      change rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p x)
          (fixedVal R B.lab Finset.univ _ _ q (r • y)) =
        r • rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p x)
          (fixedVal R B.lab Finset.univ _ _ q y)
      rw [map_smul, map_smul]))

theorem pairing_leibniz (p q : ℕ) (x : (srcA (A := A) R I₁ J₁ K₁).X (p+1))
    (y : (srcB (B := B) R I₂ J₂ K₂).X (q+1)) :
    (tgtP (P := P) R I₁ J₁ I₂ J₂ K₁ K₂).d (p+1+(q+1)) (p+1+q)
        (pairing hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+1) (q+1) x y) =
      HA.relCast R (congrArg (tgtP (P := P) R I₁ J₁ I₂ J₂ K₁ K₂).X
          (show p+(q+1) = p+1+q by omega))
          (pairing hc R I₁ J₁ I₂ J₂ K₁ K₂ p (q+1) ((srcA (A := A) R I₁ J₁ K₁).d (p+1) p x) y) +
        (-1:R)^(p+1) • pairing hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+1) q x
          ((srcB (B := B) R I₂ J₂ K₂).d (q+1) q y) := by
  apply fixedVal_injective R P.lab Finset.univ
    (HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productSupport K₁ K₂))ᶜ)
    (deformChainAct P R (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productSupport K₁ K₂)) (p+1+q)
  rw [map_add, map_smul]
  erw [DeformationProduct.fixedVal_relCast (R := R) (e := show p+(q+1) = p+1+q by omega)]
  have h := TwistedShuffle.tensorPair_leibniz (R := R)
    (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ (p+1) (q+1)) (obsDual hc R)
    (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p (q+1))
    (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ (p+1) q)
    ((HA.singularPair R (supp A I₁ J₁ K₁)ᶜ).d (p+1) p).hom'
    ((HA.singularPair R (supp B I₂ J₂ K₂)ᶜ).d (q+1) q).hom'
    ((HA.singularPair R (HA.relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ
      (supp B I₂ J₂ K₂)ᶜ)).d (p+1+(q+1)) (p+1+q)).hom'
    (HA.relCast R (congrArg (HA.singularPair R (HA.relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ
        (supp B I₂ J₂ K₂)ᶜ)).X
      (show p+(q+1) = p+1+q by omega)))
    LinearMap.id ((-1 : R)^(p+1))
    (fun x y => (adjoin_shuffle_boundary R _ _).1 p q x y)
    (fixedVal R A.lab Finset.univ (HA.singularPair R (supp A I₁ J₁ K₁)ᶜ)
      (deformChainAct A R I₁ J₁ K₁) (p+1) x)
    (fixedVal R B.lab Finset.univ (HA.singularPair R (supp B I₂ J₂ K₂)ᶜ)
      (deformChainAct B R I₂ J₂ K₂) (q+1) y)
  rw [TensorProduct.map_id] at h
  change TensorProduct.map
      ((HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
        (productSupport K₁ K₂))ᶜ).d (p+1+(q+1)) (p+1+q)).hom' LinearMap.id
      (TensorProduct.map (prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+1+(q+1))) LinearMap.id _) =
    TensorProduct.map (HA.relCast R (congrArg (HA.singularPair R
          (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
            (productSupport K₁ K₂))ᶜ).X (show p+(q+1) = p+1+q by omega))) LinearMap.id
        (TensorProduct.map (prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+(q+1))) LinearMap.id _) +
      (-1:R)^(p+1) • TensorProduct.map (prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+1+q))
        LinearMap.id _
  refine (DeformationProduct.map_comm R (HA.pairMap R _ _ (prodMapD hc I₁ J₁ I₂ J₂)
    (prodMapD_mapsTo hc I₁ J₁ I₂ J₂ K₁ K₂)) (p+1+(q+1)) (p+1+q) _).trans ?_
  refine (congrArg _ h).trans ?_
  rw [map_add, map_smul]
  refine congrArg₂ (· + ·) ?_ rfl
  exact DeformationProduct.map_relCast (R := R) (HA.pairMap R _ _ (prodMapD hc I₁ J₁ I₂ J₂)
    (prodMapD_mapsTo hc I₁ J₁ I₂ J₂ K₁ K₂)) (e := show p+(q+1) = p+1+q by omega) _

theorem pairing_leibniz_zero_left (q : ℕ) (x : (srcA (A := A) R I₁ J₁ K₁).X 0)
    (y : (srcB (B := B) R I₂ J₂ K₂).X (q+1)) :
    (tgtP (P := P) R I₁ J₁ I₂ J₂ K₁ K₂).d (0+(q+1)) (0+q)
        (pairing hc R I₁ J₁ I₂ J₂ K₁ K₂ 0 (q+1) x y) =
      pairing hc R I₁ J₁ I₂ J₂ K₁ K₂ 0 q x ((srcB (B := B) R I₂ J₂ K₂).d (q+1) q y) := by
  apply fixedVal_injective R P.lab Finset.univ
    (HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productSupport K₁ K₂))ᶜ)
    (deformChainAct P R (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productSupport K₁ K₂)) (0+q)
  have h := TwistedShuffle.tensorPair_map (R := R)
    (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ 0 (q+1)) (obsDual hc R)
    (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ 0 q) (obsDual hc R)
    LinearMap.id LinearMap.id
    ((HA.singularPair R (supp B I₂ J₂ K₂)ᶜ).d (q+1) q).hom' LinearMap.id
    ((HA.singularPair R (HA.relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ
      (supp B I₂ J₂ K₂)ᶜ)).d (0+(q+1)) (0+q)).hom' LinearMap.id
    (fun x y => (adjoin_shuffle_boundary R _ _).2.1 q x y)
    (fun _ _ => rfl)
    (fixedVal R A.lab Finset.univ (HA.singularPair R (supp A I₁ J₁ K₁)ᶜ)
      (deformChainAct A R I₁ J₁ K₁) 0 x)
    (fixedVal R B.lab Finset.univ (HA.singularPair R (supp B I₂ J₂ K₂)ᶜ)
      (deformChainAct B R I₂ J₂ K₂) (q+1) y)
  rw [TensorProduct.map_id, LinearMap.id_apply] at h
  change TensorProduct.map
      ((HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
        (productSupport K₁ K₂))ᶜ).d (0+(q+1)) (0+q)).hom' LinearMap.id
      (TensorProduct.map (prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (0+(q+1))) LinearMap.id _) =
    TensorProduct.map (prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (0+q)) LinearMap.id _
  refine (DeformationProduct.map_comm R (HA.pairMap R _ _ (prodMapD hc I₁ J₁ I₂ J₂)
    (prodMapD_mapsTo hc I₁ J₁ I₂ J₂ K₁ K₂)) (0+(q+1)) (0+q) _).trans ?_
  exact congrArg _ h

theorem pairing_leibniz_zero_right (p : ℕ) (x : (srcA (A := A) R I₁ J₁ K₁).X (p+1))
    (y : (srcB (B := B) R I₂ J₂ K₂).X 0) :
    (tgtP (P := P) R I₁ J₁ I₂ J₂ K₁ K₂).d (p+1+0) (p+0)
        (pairing hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+1) 0 x y) =
      pairing hc R I₁ J₁ I₂ J₂ K₁ K₂ p 0 ((srcA (A := A) R I₁ J₁ K₁).d (p+1) p x) y := by
  apply fixedVal_injective R P.lab Finset.univ
    (HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productSupport K₁ K₂))ᶜ)
    (deformChainAct P R (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productSupport K₁ K₂)) (p+0)
  have h := TwistedShuffle.tensorPair_map (R := R)
    (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ (p+1) 0) (obsDual hc R)
    ((HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p 0).compr₂
      (HA.relCast R (congrArg (HA.singularPair R (HA.relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ
        (supp B I₂ J₂ K₂)ᶜ)).X (Nat.add_zero p)))) (obsDual hc R)
    ((HA.singularPair R (supp A I₁ J₁ K₁)ᶜ).d (p+1) p).hom' LinearMap.id
    LinearMap.id LinearMap.id
    ((HA.singularPair R (HA.relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ
      (supp B I₂ J₂ K₂)ᶜ)).d (p+1+0) p).hom' LinearMap.id
    (fun x y => (adjoin_shuffle_boundary R _ _).2.2 p x y)
    (fun _ _ => rfl)
    (fixedVal R A.lab Finset.univ (HA.singularPair R (supp A I₁ J₁ K₁)ᶜ)
      (deformChainAct A R I₁ J₁ K₁) (p+1) x)
    (fixedVal R B.lab Finset.univ (HA.singularPair R (supp B I₂ J₂ K₂)ᶜ)
      (deformChainAct B R I₂ J₂ K₂) 0 y)
  rw [TensorProduct.map_id, LinearMap.id_apply] at h
  have e : (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p 0).compr₂
        (HA.relCast R (congrArg (HA.singularPair R (HA.relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ
          (supp B I₂ J₂ K₂)ᶜ)).X (Nat.add_zero p))) =
      HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p 0 :=
    LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  rw [e] at h
  change TensorProduct.map
      ((HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
        (productSupport K₁ K₂))ᶜ).d (p+1+0) (p+0)).hom' LinearMap.id
      (TensorProduct.map (prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+1+0)) LinearMap.id _) =
    TensorProduct.map (prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+0)) LinearMap.id _
  refine (DeformationProduct.map_comm R (HA.pairMap R _ _ (prodMapD hc I₁ J₁ I₂ J₂)
    (prodMapD_mapsTo hc I₁ J₁ I₂ J₂ K₁ K₂)) (p+1+0) (p+0) _).trans ?_
  exact congrArg _ h

/-! ### The chain map (6.3.2) -/

include hc in
theorem degree_product :
    d + e + (GA.dimE P.lab Finset.univ : ℤ) =
      (d + (GA.dimE A.lab Finset.univ : ℤ)) + (e + (GA.dimE B.lab Finset.univ : ℤ)) := by
  rw [← dimE_product hc]
  push_cast
  ring

/-- The pairing of partial virtual cochains with the Koszul sign of the reverse grading only. -/
def partialProductKoszul :
    HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
      (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj
        (productSupport K₁ K₂) :=
  RegradedPairing.build (degree_product hc) (pairing hc R I₁ J₁ I₂ J₂ K₁ K₂)
    (pairing_leibniz hc R I₁ J₁ I₂ J₂ K₁ K₂)
    (pairing_leibniz_zero_left hc R I₁ J₁ I₂ J₂ K₁ K₂)
    (pairing_leibniz_zero_right hc R I₁ J₁ I₂ J₂ K₁ K₂)

theorem partialProductKoszul_component (p q : ℕ) (x : (srcA (A := A) R I₁ J₁ K₁).X p)
    (y : (srcB (B := B) R I₂ J₂ K₂).X q) :
    fixedVal R P.lab Finset.univ _ _ (p+q)
        ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
          (tgtP (P := P) R I₁ J₁ I₂ J₂ K₁ K₂) (p+q)).hom
          ((partialProductKoszul hc R I₁ J₁ I₂ J₂ K₁ K₂).f
            (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p+q : ℕ) : ℤ))
            (HA.tensorIn ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂)
              (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p+q : ℕ) : ℤ))
              (d + (GA.dimE A.lab Finset.univ : ℤ) - (p:ℤ))
              (e + (GA.dimE B.lab Finset.univ : ℤ) - (q:ℤ))
              (by have := degree_product hc; push_cast at this ⊢; omega)
              ((HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
                  (srcA (A := A) R I₁ J₁ K₁) p).inv x ⊗ₜ[R]
                (HA.regradeIso R (e + (GA.dimE B.lab Finset.univ : ℤ))
                  (srcB (B := B) R I₂ J₂ K₂) q).inv y)))) =
      HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
          (e + (GA.dimE B.lab Finset.univ : ℤ) - (q:ℤ))) •
        rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p x)
          (fixedVal R B.lab Finset.univ _ _ q y) := by
  have h := RegradedPairing.total_in (degree_product hc) (pairing hc R I₁ J₁ I₂ J₂ K₁ K₂)
    (i := d + (GA.dimE A.lab Finset.univ : ℤ) - (p:ℤ))
    (j := e + (GA.dimE B.lab Finset.univ : ℤ) - (q:ℤ))
    (t := d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p+q : ℕ) : ℤ))
    (by have := degree_product hc; push_cast at this ⊢; omega) p q rfl rfl x y
  refine (congrArg (fun z => fixedVal R P.lab Finset.univ
    (HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productSupport K₁ K₂))ᶜ)
    (deformChainAct P R (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productSupport K₁ K₂)) (p+q)
    ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
      (tgtP (P := P) R I₁ J₁ I₂ J₂ K₁ K₂) (p+q)).hom z)) h).trans ?_
  rw [map_smul, map_smul]
  refine congrArg (fun z => HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
    (e + (GA.dimE B.lab Finset.univ : ℤ) - (q:ℤ))) • z) ?_
  exact congrArg (fixedVal R P.lab Finset.univ
    (HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productSupport K₁ K₂))ᶜ)
    (deformChainAct P R (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productSupport K₁ K₂)) (p+q))
    (RegradedPairing.unpack (tgtP (P := P) R I₁ J₁ I₂ J₂ K₁ K₂) (p+q) (by omega) _)

/-! ### Naturality -/

theorem partialProductKoszul_natural {I₁' J₁' : Finset ι} {I₂' J₂' : Finset κ} (K₁' : KSet X)
    (K₂' : KSet Y)
    (α : C(↥(deform A I₁ J₁), ↥(deform A I₁' J₁')))
    (hα : Set.MapsTo α (supp A I₁ J₁ K₁)ᶜ (supp A I₁' J₁' K₁')ᶜ)
    (β : C(↥(deform B I₂ J₂), ↥(deform B I₂' J₂')))
    (hβ : Set.MapsTo β (supp B I₂ J₂ K₂)ᶜ (supp B I₂' J₂' K₂')ᶜ)
    (γ : C(↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂)),
      ↥(deform P (productIndex I₁' I₂') (productIndex J₁' J₂'))))
    (hγ : Set.MapsTo γ (supp P (productIndex I₁ I₂) (productIndex J₁ J₂)
        (productSupport K₁ K₂))ᶜ
      (supp P (productIndex I₁' I₂') (productIndex J₁' J₂')
        (productSupport K₁' K₂'))ᶜ)
    (hcomm : ∀ x y, γ (prodDeform hc I₁ J₁ I₂ J₂ (x, y)) =
      prodDeform hc I₁' J₁' I₂' J₂' (α x, β y))
    (f : srcA (A := A) R I₁ J₁ K₁ ⟶ srcA (A := A) R I₁' J₁' K₁')
    (g : srcB (B := B) R I₂ J₂ K₂ ⟶ srcB (B := B) R I₂' J₂' K₂')
    (h : tgtP (P := P) R I₁ J₁ I₂ J₂ K₁ K₂ ⟶ tgtP (P := P) R I₁' J₁' I₂' J₂' K₁' K₂')
    (hf : ∀ (p : ℕ) (x : (srcA (A := A) R I₁ J₁ K₁).X p),
      fixedVal R A.lab Finset.univ _ _ p (f.f p x) =
        TensorProduct.map ((HA.pairMap R _ _ α hα).f p).hom' LinearMap.id
          (fixedVal R A.lab Finset.univ _ _ p x))
    (hg : ∀ (q : ℕ) (y : (srcB (B := B) R I₂ J₂ K₂).X q),
      fixedVal R B.lab Finset.univ _ _ q (g.f q y) =
        TensorProduct.map ((HA.pairMap R _ _ β hβ).f q).hom' LinearMap.id
          (fixedVal R B.lab Finset.univ _ _ q y))
    (hh : ∀ (p : ℕ) (x : (tgtP (P := P) R I₁ J₁ I₂ J₂ K₁ K₂).X p),
      fixedVal R P.lab Finset.univ _ _ p (h.f p x) =
        TensorProduct.map ((HA.pairMap R _ _ γ hγ).f p).hom' LinearMap.id
          (fixedVal R P.lab Finset.univ _ _ p x)) :
    partialProductKoszul hc R I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (HA.regradeFunctor R (d + e + (GA.dimE P.lab Finset.univ : ℤ))).map h =
      HA.tensorMap ((HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map f)
          ((HA.regradeFunctor R (e + (GA.dimE B.lab Finset.univ : ℤ))).map g) ≫
        partialProductKoszul hc R I₁' J₁' I₂' J₂' K₁' K₂' := by
  refine RegradedPairing.natural (degree_product hc) (pairing hc R I₁ J₁ I₂ J₂ K₁ K₂)
    (pairing hc R I₁' J₁' I₂' J₂' K₁' K₂') f g h ?_ _ _ (fun _ => rfl) (fun _ => rfl)
  intro p q x y
  apply fixedVal_injective R P.lab Finset.univ
    (HA.singularPair R (supp P (productIndex I₁' I₂') (productIndex J₁' J₂')
      (productSupport K₁' K₂'))ᶜ)
    (deformChainAct P R (productIndex I₁' I₂') (productIndex J₁' J₂')
      (productSupport K₁' K₂')) (p+q)
  rw [hh]
  have hs : TensorProduct.map
        ((HA.pairMap R _ _ (α.prodMap β) (HA.relativeShuffleSet_mapsTo α β hα hβ)).f (p+q)).hom'
        LinearMap.id
        (TwistedShuffle.tensorPair
          (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q) (obsDual hc R)
          (fixedVal R A.lab Finset.univ (HA.singularPair R (supp A I₁ J₁ K₁)ᶜ)
            (deformChainAct A R I₁ J₁ K₁) p x)
          (fixedVal R B.lab Finset.univ (HA.singularPair R (supp B I₂ J₂ K₂)ᶜ)
            (deformChainAct B R I₂ J₂ K₂) q y)) =
      TwistedShuffle.tensorPair
        (HA.relativeShuffle R (supp A I₁' J₁' K₁')ᶜ (supp B I₂' J₂' K₂')ᶜ p q) (obsDual hc R)
        (TensorProduct.map ((HA.pairMap R _ _ α hα).f p).hom' LinearMap.id
          (fixedVal R A.lab Finset.univ (HA.singularPair R (supp A I₁ J₁ K₁)ᶜ)
            (deformChainAct A R I₁ J₁ K₁) p x))
        (TensorProduct.map ((HA.pairMap R _ _ β hβ).f q).hom' LinearMap.id
          (fixedVal R B.lab Finset.univ (HA.singularPair R (supp B I₂ J₂ K₂)ᶜ)
            (deformChainAct B R I₂ J₂ K₂) q y)) :=
    TwistedShuffle.tensorPair_map (R := R)
      (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q) (obsDual hc R)
      (HA.relativeShuffle R (supp A I₁' J₁' K₁')ᶜ (supp B I₂' J₂' K₂')ᶜ p q) (obsDual hc R)
      _ _ _ _ _ _
      (fun x y => adjoin_pairMap_shuffle R _ _ _ _ α β hα hβ p q x y)
      (fun _ _ => rfl) _ _
  have e : HA.pairMap R _ _ (prodMapD hc I₁ J₁ I₂ J₂)
          (prodMapD_mapsTo hc I₁ J₁ I₂ J₂ K₁ K₂) ≫ HA.pairMap R _ _ γ hγ =
      HA.pairMap R _ _ (α.prodMap β) (HA.relativeShuffleSet_mapsTo α β hα hβ) ≫
        HA.pairMap R _ _ (prodMapD hc I₁' J₁' I₂' J₂')
          (prodMapD_mapsTo hc I₁' J₁' I₂' J₂' K₁' K₂') := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    apply RelativePartial.pairCongr
    rintro ⟨x, y⟩
    exact hcomm x y
  have e' : ((HA.pairMap R _ _ γ hγ).f (p+q)).hom' ∘ₗ
        prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+q) =
      prodChainMap hc R I₁' J₁' I₂' J₂' K₁' K₂' (p+q) ∘ₗ
        ((HA.pairMap R _ _ (α.prodMap β) (HA.relativeShuffleSet_mapsTo α β hα hβ)).f (p+q)).hom' :=
    congrArg (fun k => (k.f (p+q)).hom') e
  change TensorProduct.map ((HA.pairMap R _ _ γ hγ).f (p+q)).hom' LinearMap.id
      (TensorProduct.map (prodChainMap hc R I₁ J₁ I₂ J₂ K₁ K₂ (p+q)) LinearMap.id _) =
    TensorProduct.map (prodChainMap hc R I₁' J₁' I₂' J₂' K₁' K₂' (p+q)) LinearMap.id
      (TwistedShuffle.tensorPair
        (HA.relativeShuffle R (supp A I₁' J₁' K₁')ᶜ (supp B I₂' J₂' K₂')ᶜ p q) (obsDual hc R)
        (fixedVal R A.lab Finset.univ (HA.singularPair R (supp A I₁' J₁' K₁')ᶜ)
          (deformChainAct A R I₁' J₁' K₁') p (f.f p x))
        (fixedVal R B.lab Finset.univ (HA.singularPair R (supp B I₂' J₂' K₂')ᶜ)
          (deformChainAct B R I₂' J₂' K₂') q (g.f q y)))
  rw [hf, hg, ← hs]
  exact DeformationProduct.map_square R _ _ _ _ _ e' _

/-- (6.3.2) commutes with the structure maps (4.2.1). -/
theorem partialProductKoszul_transfer (I₁' J₁' : Finset ι) (I₂' J₂' : Finset κ)
    (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
    (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) :
    HA.tensorMap ((relTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
          ((relTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂) ≫
        partialProductKoszul hc R I₁' J₁' I₂' J₂' K₁ K₂ =
      partialProductKoszul hc R I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (relTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂)
          (productIndex_mono h₁ h₂) (productIndex_mono h₁' h₂')
          (productIndex_mono hj₁ hj₂)).app (productSupport K₁ K₂) := by
  refine (partialProductKoszul_natural hc R I₁ J₁ I₂ J₂ K₁ K₂ K₁ K₂
    (deformMap A I₁ J₁ h₁ h₁' hj₁)
    (fun p hp hx => hp ((deformMap_mem_supp_iff A I₁ J₁ h₁ h₁' hj₁ K₁ p).mp hx))
    (deformMap B I₂ J₂ h₂ h₂' hj₂)
    (fun p hp hx => hp ((deformMap_mem_supp_iff B I₂ J₂ h₂ h₂' hj₂ K₂ p).mp hx))
    (deformMap P (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productIndex_mono h₁ h₂) (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂))
    (fun p hp hx => hp ((deformMap_mem_supp_iff _ _ _ _ _ _ _ p).mp hx))
    (fun x y => prodDeform_map hc I₁ J₁ I₂ J₂ h₁ h₁' hj₁ h₂ h₂' hj₂ (x, y))
    (twistedTransfer A R I₁ J₁ h₁ h₁' hj₁ K₁)
    (twistedTransfer B R I₂ J₂ h₂ h₂' hj₂ K₂)
    (twistedTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productIndex_mono h₁ h₂) (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)
      (productSupport K₁ K₂))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).symm

/-- (6.3.2) commutes with restriction of compact supports. -/
theorem partialProductKoszul_restrict (L₁ : KSet X) (L₂ : KSet Y) (h₁ : L₁.1 ⊆ K₁.1)
    (h₂ : L₂.1 ⊆ K₂.1) :
    HA.tensorMap ((partialRel A R I₁ J₁).res K₁ L₁ h₁) ((partialRel B R I₂ J₂).res K₂ L₂ h₂) ≫
        partialProductKoszul hc R I₁ J₁ I₂ J₂ L₁ L₂ =
      partialProductKoszul hc R I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res
          (productSupport K₁ K₂) (productSupport L₁ L₂) (productSupport_mono h₁ h₂) := by
  refine (partialProductKoszul_natural hc R I₁ J₁ I₂ J₂ K₁ K₂ L₁ L₂
    (ContinuousMap.id _) (fun _ hp hx => hp (supp_mono A I₁ J₁ K₁ L₁ h₁ hx))
    (ContinuousMap.id _) (fun _ hp hx => hp (supp_mono B I₂ J₂ K₂ L₂ h₂ hx))
    (ContinuousMap.id _) (fun _ hp hx => hp (supp_mono P _ _ _ _
      (productSupport_mono h₁ h₂) hx))
    (fun _ _ => rfl)
    (twistedRestrict A R I₁ J₁ K₁ L₁ h₁)
    (twistedRestrict B R I₂ J₂ K₂ L₂ h₂)
    (twistedRestrict P R (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productSupport K₁ K₂) (productSupport L₁ L₂) (productSupport_mono h₁ h₂))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).symm

/-! ### (6.3.2) -/

omit hc in
theorem shiftSign_mul_add (R : Type) [CommRing R] (s t : ℤ) :
    HA.shiftSign R s * HA.shiftSign R t = HA.shiftSign R (s + t) := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  unfold HA.shiftSign HA.parityOf
  rcases h (s : ZMod 2) with hs | hs <;> rcases h (t : ZMod 2) with ht | ht <;>
    simp [Int.cast_add, hs, ht, h1, h2]

/-- (6.3.2): the exterior product of partial virtual cochains. Besides the Koszul sign of the
reverse grading it carries the constant `(-1)^{dim E_𝒜 · e}`, `e` the virtual dimension of the
second atlas. -/
def partialProductMap :
    HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
      (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj
        (productSupport K₁ K₂) :=
  HA.shiftSign R ((GA.dimE A.lab Finset.univ : ℤ) * e) •
    partialProductKoszul hc R I₁ J₁ I₂ J₂ K₁ K₂

theorem partialProductMap_component (p q : ℕ) (x : (srcA (A := A) R I₁ J₁ K₁).X p)
    (y : (srcB (B := B) R I₂ J₂ K₂).X q) :
    fixedVal R P.lab Finset.univ _ _ (p+q)
        ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
          (tgtP (P := P) R I₁ J₁ I₂ J₂ K₁ K₂) (p+q)).hom
          ((partialProductMap hc R I₁ J₁ I₂ J₂ K₁ K₂).f
            (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p+q : ℕ) : ℤ))
            (HA.tensorIn ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂)
              (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p+q : ℕ) : ℤ))
              (d + (GA.dimE A.lab Finset.univ : ℤ) - (p:ℤ))
              (e + (GA.dimE B.lab Finset.univ : ℤ) - (q:ℤ))
              (by have := degree_product hc; push_cast at this ⊢; omega)
              ((HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
                  (srcA (A := A) R I₁ J₁ K₁) p).inv x ⊗ₜ[R]
                (HA.regradeIso R (e + (GA.dimE B.lab Finset.univ : ℤ))
                  (srcB (B := B) R I₂ J₂ K₂) q).inv y)))) =
      HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
            (e + (GA.dimE B.lab Finset.univ : ℤ) - (q:ℤ)) +
          (GA.dimE A.lab Finset.univ : ℤ) * e) •
        rawPair hc R I₁ J₁ I₂ J₂ K₁ K₂ p q (fixedVal R A.lab Finset.univ _ _ p x)
          (fixedVal R B.lab Finset.univ _ _ q y) := by
  rw [← show HA.shiftSign R ((GA.dimE A.lab Finset.univ : ℤ) * e) *
        HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
          (e + (GA.dimE B.lab Finset.univ : ℤ) - (q:ℤ))) =
      HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
          (e + (GA.dimE B.lab Finset.univ : ℤ) - (q:ℤ)) +
        (GA.dimE A.lab Finset.univ : ℤ) * e) by
      rw [shiftSign_mul_add, add_comm ((GA.dimE A.lab Finset.univ : ℤ) * e)],
    mul_smul, ← partialProductKoszul_component hc R I₁ J₁ I₂ J₂ K₁ K₂ p q x y]
  rw [← map_smul]
  exact congrArg (fun z => fixedVal R P.lab Finset.univ _ _ (p+q) z)
    (map_smul (HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
      (tgtP (P := P) R I₁ J₁ I₂ J₂ K₁ K₂) (p+q)).hom.hom
        (HA.shiftSign R ((GA.dimE A.lab Finset.univ : ℤ) * e)) _)

/-- (6.3.2) commutes with the structure maps (4.2.1). -/
theorem partialProductMap_transfer (I₁' J₁' : Finset ι) (I₂' J₂' : Finset κ)
    (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
    (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) :
    HA.tensorMap ((relTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
          ((relTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂) ≫
        partialProductMap hc R I₁' J₁' I₂' J₂' K₁ K₂ =
      partialProductMap hc R I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (relTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂)
          (productIndex_mono h₁ h₂) (productIndex_mono h₁' h₂')
          (productIndex_mono hj₁ hj₂)).app (productSupport K₁ K₂) := by
  unfold partialProductMap
  rw [Linear.comp_smul, Linear.smul_comp,
    partialProductKoszul_transfer hc R I₁ J₁ I₂ J₂ K₁ K₂ I₁' J₁' I₂' J₂' h₁ h₁' hj₁ h₂ h₂' hj₂]

/-- (6.3.2) commutes with restriction of compact supports. -/
theorem partialProductMap_restrict (L₁ : KSet X) (L₂ : KSet Y) (h₁ : L₁.1 ⊆ K₁.1)
    (h₂ : L₂.1 ⊆ K₂.1) :
    HA.tensorMap ((partialRel A R I₁ J₁).res K₁ L₁ h₁) ((partialRel B R I₂ J₂).res K₂ L₂ h₂) ≫
        partialProductMap hc R I₁ J₁ I₂ J₂ L₁ L₂ =
      partialProductMap hc R I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res
          (productSupport K₁ K₂) (productSupport L₁ L₂) (productSupport_mono h₁ h₂) := by
  unfold partialProductMap
  rw [Linear.comp_smul, Linear.smul_comp,
    partialProductKoszul_restrict hc R I₁ J₁ I₂ J₂ K₁ K₂ L₁ L₂ h₁ h₂]

/-! ### Main theorem -/

/-- Pardon Def. 6.3.2: the maps (6.3.2) exist, commute with the maps (4.2.1) and with restriction,
and are given by the twisted shuffle product. -/
theorem proved :
    ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
      [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
      (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
      (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
      (chart : ∀ (I : Finset ι) (J : Finset κ),
        P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
      (_ : P.boundary = productBoundary A.boundary B.boundary)
      (_ : IsProductCharts A B P chart) (hP : GA.UnitsAt P.lab R),
    ∃ partialProduct : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
          (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂),
      (∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
          (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
          (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorMap ((relTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
              ((relTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂) ≫
            partialProduct I₁' J₁' I₂' J₂' K₁ K₂ =
          partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
            (relTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
              (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)).app (productSupport K₁ K₂)) ∧
      (∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val)
          ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((partialRel A R I₁ J₁).res K₁ L₁ h₁) ((partialRel B R I₂ J₂).res K₂ L₂ h₂) ≫
            partialProduct I₁ J₁ I₂ J₂ L₁ L₂ =
          partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
            (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res (productSupport K₁ K₂)
              (productSupport L₁ L₂) (productSupport_mono h₁ h₂)) ∧
      PartialProductFormula A B P chart partialProduct := by
  intro X Y _ _ _ _ _ _ ι κ _ _ _ _ d e A B R _ _ _ P chart _ hc _
  refine ⟨fun I₁ J₁ I₂ J₂ K₁ K₂ => partialProductMap hc R I₁ J₁ I₂ J₂ K₁ K₂, ?_, ?_, ?_⟩
  · intro I₁ I₁' J₁ J₁' I₂ I₂' J₂ J₂' h₁ h₁' hj₁ h₂ h₂' hj₂ K₁ K₂
    exact partialProductMap_transfer hc R I₁ J₁ I₂ J₂ K₁ K₂ I₁' J₁' I₂' J₂' h₁ h₁' hj₁ h₂ h₂' hj₂
  · intro I₁ J₁ I₂ J₂ K₁ L₁ h₁ K₂ L₂ h₂
    exact partialProductMap_restrict hc R I₁ J₁ I₂ J₂ K₁ K₂ L₁ L₂ h₁ h₂
  · intro I₁ J₁ I₂ J₂ K₁ K₂
    refine ⟨obsE hc.lab, prodMapD hc I₁ J₁ I₂ J₂, prodMapD_mapsTo hc I₁ J₁ I₂ J₂ K₁ K₂,
      dimE_product hc, isProductObsEquiv_obsE hc.lab,
      fun z => ⟨rfl, fun _ => rfl, fun _ => rfl, (chart J₁ J₂).apply_symm_apply _⟩,
      fun p q x y => ?_⟩
    exact partialProductMap_component hc R I₁ J₁ I₂ J₂ K₁ K₂ p q x y

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Partial
end

