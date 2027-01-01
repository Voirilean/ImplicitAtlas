import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPair.Helpers
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairVFC.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Basic
import ImplicitAtlas.Impl.Full.DR.CompactDual.Resolution
import ImplicitAtlas.Impl.Full.DR.DerivedHom.Evaluation
import ImplicitAtlas.Impl.Full.HA.CompactCechComparison.Functoriality

/-!
# Nerve pairing: reduction to three statements

`reduction` derives `SectionMatchNervePairingStatement` from the three statements of
`NervePairingParts`.  The universal sign is the product of the two signs, at `n - r`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct DirectSum
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPair

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model
  (IsGenerator kappaIso)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

/-- Reading the top component of a dual cochain does not depend on how the degree is written. -/
theorem degreeRead_cast {P : DR.Cochains ℚ} (d : ℤ)
    (φ : DR.HomFamily P (DR.coefficientZero ℚmod) (-d))
    (x : P.X (- -d)) :
    DR.degreeRead ℚmod d (φ d ((P.XIsoOfEq (neg_neg d)).hom x)) =
      readZero ℚmod (-d) (φ (- -d) x) := by
  have key : ∀ (n : ℤ) (hn : n = d) (e : n + -d = 0) (x : P.X n),
      DR.degreeRead ℚmod d (φ d ((P.XIsoOfEq hn).hom x)) =
        ((HomologicalComplex.XIsoOfEq (DR.coefficientZero ℚmod) e).hom ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            ℚmod).hom).hom (φ n x) := by
    intro n hn e x
    subst hn
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
    rfl
  exact key (- -d) (neg_neg d) (neg_add_cancel (-d)) x

section Coefficients

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The two inclusions of orientation coefficients for equal supports compose to the identity. -/
theorem inclusion_roundtrip (O : GA.OrientationSystem X ℚ) {S T : Set X} (h₁ : T ⊆ S)
    (h₂ : S ⊆ T) :
    HA.alphaToCompactMap (VA.coeffInclusion O h₁) ≫
      HA.alphaToCompactMap (VA.coeffInclusion O h₂) = 𝟙 _ := by
  have e : VA.coeffInclusion O h₁ ≫ VA.coeffInclusion O h₂ = 𝟙 _ := by
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  rw [← HA.alphaToCompactMap_comp, e]
  exact HA.alphaToCompactMap_id _

/-- The maps of one-term complexes induced by the two inclusions compose to the identity. -/
theorem singleMap_inclusion_inverse (O : GA.OrientationSystem X ℚ) {S T : Set X} (h₁ : T ⊆ S)
    (h₂ : S ⊆ T) :
    HA.KArrow.comp (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O h₁)))
      (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O h₂))) = HA.KArrow.id _ := by
  refine HA.KArrow.ext _ _ fun K => ?_
  have h := congrArg (fun k => k.app (op K)) (inclusion_roundtrip O h₁ h₂)
  refine ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map_comp _ _).symm.trans
    ?_
  exact (congrArg (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map h).trans
    ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map_id _)

/-- A coefficient map sends the Čech class of a cocycle on the nerve cover to the class of its
image. -/
theorem coefficient_nerveCechClass (P : Pieces X) {F G : HA.KComplex ℚ X} (u : HA.KArrow F G)
    (q : ℤ) (x : (HA.CompactCech.compactTotal (nerveCover P) F).cycles q) :
    HA.CompactCech.coefficient u q (nerveCechClass P F q x) =
      nerveCechClass P G q
        ((HomologicalComplex.cyclesMap (HA.CompactCech.cechCoeffMap (nerveCover P) u) q).hom x) := by
  unfold nerveCechClass
  refine (HA.CompactCech.cechHMap_in u (nerveCover P) q _).trans ?_
  have h := congrArg (fun f => f x)
    (HomologicalComplex.homologyπ_naturality (HA.CompactCech.cechCoeffMap (nerveCover P) u) q)
  exact congrArg (fun z => (HA.CompactCech.refinementRelations G q).mkQ
    (HA.CompactCech.coverIn G q (nerveCover P) z)) h

/-- The representing condition is preserved by a morphism of coefficients. -/
theorem nerveRepresents_map (P : Pieces X) {G G' : HA.CompactModule ℚ X} (α : G.Hom G')
    (g : G.obj ⟨Set.univ, isCompact_univ⟩) (g' : G'.obj ⟨Set.univ, isCompact_univ⟩)
    (hg : (α.app (op ⟨Set.univ, isCompact_univ⟩)).hom g = g')
    (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (q : ℤ) (hq : q = (d : ℤ))
    (x : (HA.CompactCech.compactTotal (nerveCover P) (HA.CompactCech.moduleKComplex G)).cycles q)
    (hx : NerveRepresents P G g d c q hq
      (((HA.CompactCech.compactTotal (nerveCover P)
        (HA.CompactCech.moduleKComplex G)).iCycles q).hom x)) :
    NerveRepresents P G' g' d c q hq
      (((HA.CompactCech.compactTotal (nerveCover P)
        (HA.CompactCech.moduleKComplex G')).iCycles q).hom
        ((HomologicalComplex.cyclesMap
          (HA.CompactCech.cechCoeffMap (nerveCover P) (singleMap α)) q).hom x)) := by
  intro T
  have hi : ((HA.CompactCech.compactTotal (nerveCover P)
        (HA.CompactCech.moduleKComplex G')).iCycles q).hom
        ((HomologicalComplex.cyclesMap
          (HA.CompactCech.cechCoeffMap (nerveCover P) (singleMap α)) q).hom x) =
      (HA.CompactCech.cechCoeffMap (nerveCover P) (singleMap α)).f q
        (((HA.CompactCech.compactTotal (nerveCover P)
          (HA.CompactCech.moduleKComplex G)).iCycles q).hom x) :=
    congrArg (fun f => f x) (HomologicalComplex.cyclesMap_i
      (HA.CompactCech.cechCoeffMap (nerveCover P) (singleMap α)) q)
  rw [hi]
  refine Eq.trans (HA.CompactCech.cechCoeffMap_apply (nerveCover P) (singleMap α) q _ d T) ?_
  refine Eq.trans (congrArg (fun z => ((singleMap α).app
    ((nerveCover P).overlap T.val)).f (q - (d : ℤ)) z) (hx T)) ?_
  have hnat : ∀ (n : ℤ) (hn : n = 0) {M N : ModuleCat.{0} ℚ} (f : M ⟶ N),
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M n hn).inv ≫
          ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map f).f n =
        f ≫ (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 N n hn).inv := by
    intro n hn M N f
    subst hn
    rw [HomologicalComplex.single_map_f_self]
    exact Iso.inv_hom_id_assoc _ _
  refine Eq.trans (congrArg (fun k => k.hom (cechValue P d c T.val T.property •
      (G.res ⟨Set.univ, isCompact_univ⟩ ((nerveCover P).overlap T.val) (Set.subset_univ _)).hom g))
    (hnat (q - (d : ℤ)) (by omega) (α.app (op ((nerveCover P).overlap T.val))))) ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  refine congrArg _ ?_
  have hres : (α.app (op ((nerveCover P).overlap T.val))).hom
        ((G.res ⟨Set.univ, isCompact_univ⟩ ((nerveCover P).overlap T.val)
          (Set.subset_univ _)).hom g) =
      (G'.res ⟨Set.univ, isCompact_univ⟩ ((nerveCover P).overlap T.val)
        (Set.subset_univ _)).hom g' := by
    rw [← hg]
    exact congrArg (fun f => f g) (α.naturality
      (homOfLE (show (nerveCover P).overlap T.val ≤ ⟨Set.univ, isCompact_univ⟩ from
        Set.subset_univ _)).op)
  rw [map_smul]
  exact congrArg _ hres

/-- A coefficient inclusion between equal supports is injective on compact Čech cohomology. -/
theorem coefficient_cancel (O : GA.OrientationSystem X ℚ) {S T : Set X} (h₁ : T ⊆ S)
    (h₂ : S ⊆ T) (q : ℤ)
    (a b : HA.CompactCech.compactCechH (RigidCech.singleK (VA.orientationSections O S)) q)
    (hab : HA.CompactCech.coefficient
        (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O h₁))) q a =
      HA.CompactCech.coefficient
        (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O h₁))) q b) : a = b := by
  have hid : ∀ z : HA.CompactCech.compactCechH
        (RigidCech.singleK (VA.orientationSections O S)) q,
      HA.CompactCech.coefficient
          (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O h₂))) q
        (HA.CompactCech.coefficient
          (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O h₁))) q z) = z := by
    intro z
    have h1 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
      (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O h₁)))
      (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O h₂))) q) z
    rw [LinearMap.comp_apply] at h1
    rw [← h1, singleMap_inclusion_inverse O h₁ h₂, HA.CompactCech.coefficient_id]
    rfl
  exact (hid a).symm.trans ((congrArg (HA.CompactCech.coefficient
    (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O h₂))) q) hab).trans (hid b))

end Coefficients

/-- A cocycle of the source is a relative cocycle when the target complex vanishes. -/
theorem fiber_cycle {C D : DR.Cochains ℚ} (u : C ⟶ D) (d : ℤ) (hD : ∀ m, Subsingleton (D.X m))
    (b : C.X d) (hb : C.d d (d + 1) b = 0) :
    ∃ az : (DR.relativeFiber u).cycles d, (DR.relativeFiber u).iCycles d az = (b, 0) := by
  refine DR.HomProduct.lift_exists (DR.relativeFiber u) d (b, 0) ?_
  rw [DR.relativeFiber_d]
  exact Prod.ext hb (@Subsingleton.elim _ (hD _) _ _)

/-- A diagram chase in modules, stated once so that no complex has to be unfolded. -/
theorem module_chase {C₁ C₂ C₃ C₄ C₅ C₆ : ModuleCat.{0} ℚ} (p : C₁ ⟶ C₂) (l : C₂ ⟶ C₃)
    (a : C₃ ⟶ C₄) (m : C₁ ⟶ C₅) (j : C₅ ⟶ C₆) (s : C₆ ⟶ C₄)
    (h : p ≫ l ≫ a = m ≫ j ≫ s) (x : C₁) (z : C₂) (hz : p.hom x = z) :
    (l ≫ a).hom z = s.hom (j.hom (m.hom x)) := by
  subst hz
  exact congrArg (fun k => k.hom x) h

section Virtual

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {e : ℤ}
  {A : GA.Atlas X ι e} {h : GA.UnitsAt A.lab ℚ} {O : GA.OrientationSystem X ℚ}
  [CompactSpace ↥A.boundary] {I : VirtualInput A ℚ h O}

/-- Reading the distinguished dual cochain on a relative cycle gives the virtual fundamental class
functional on the compact Čech lift of its degree-zero class. -/
theorem virtual_read (HV : VirtualFunctionalOnCechStatement) (hlo : GA.LocallyOrientable A)
    (W : VirtualResolution I)
    (v : HA.CompactCech.compactCechH (VA.orientationComplex O A.boundary) e →ₗ[ℚ] ℚ)
    (hv : VA.IsVFCWith A ℚ h O I.e v)
    (κ : ∀ (F : HA.KComplex ℚ X) (q : ℤ),
      ((RigidCech.kCech F).homology q) →ₗ[ℚ] HA.CompactCech.compactCechH F q)
    (hκ1 : ∀ (F G : HA.KComplex ℚ X) (u : HA.KArrow F G) (q : ℤ) z,
      HA.CompactCech.coefficient u q (κ F q z) =
        κ G q ((HomologicalComplex.homologyMap (kMap u) q).hom z))
    (hκ2 : ∀ (F : HA.KComplex ℚ X) (q : ℤ) (z : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q),
      κ F q ((HomologicalComplex.homologyMap (kAug F) q).hom z) = HA.CompactCech.augment F q z)
    (az : (DR.relativeFiber W.res).cycles e) :
    DR.readForm W.y ((DR.relativeFiber W.res).iCycles e az) =
      v (HA.CompactCech.coefficient I.j e (κ (HA.degreeZero (VA.virtualRel A ℚ h)) e
        ((HomologicalComplex.homologyMap W.μ₀ e).hom
          (((DR.relativeFiber W.res).homologyπ e).hom az)))) := by
  set c := ((DR.relativeFiber W.res).homologyπ e).hom az with hc
  set m0 := (HomologicalComplex.homologyMap W.μ₀ e).hom c with hm0
  set zv := (HomologicalComplex.homologyMap W.μ e).hom c with hzv
  have haug : HA.CompactCech.coefficient (HA.CompactCech.zeroArrow (VA.virtualRel A ℚ h)) e
        (κ (HA.degreeZero (VA.virtualRel A ℚ h)) e m0) =
      HA.CompactCech.coefficient (HA.CompactCech.truncArrow (VA.virtualRel A ℚ h)) e
        (HA.CompactCech.augment (VA.virtualRel A ℚ h) e zv) := by
    have e1 := congrArg (fun f => f c)
      (DR.CompactDual.Resolution.homologyMap_eq_of_homotopic W.augments e)
    simp only [HomologicalComplex.homologyMap_comp] at e1
    rw [← hκ2]
    refine (hκ1 _ _ (HA.CompactCech.zeroArrow (VA.virtualRel A ℚ h)) e m0).trans
      (Eq.trans ?_ (hκ1 _ _ (HA.CompactCech.truncArrow (VA.virtualRel A ℚ h)) e _).symm)
    exact congrArg _ e1
  have hval : v (HA.CompactCech.coefficient I.j e
        (κ (HA.degreeZero (VA.virtualRel A ℚ h)) e m0)) =
      I.τ (VA.virtualPushClass A ℚ h zv) :=
    HV X ι e A h O I hlo v hv zv _ haug
  have lhs : DR.projectDerivedDual W.model ℚmod e
      (DR.HomProduct.shiftEquiv (DR.relativeFiber W.res)
        (DR.coefficientZero ℚmod) (-e) (DR.KHom.mk W.y))
      (HomologicalComplex.homologyMap W.φ e ((DR.relativeFiber W.res).homologyπ e az)) =
      DR.readForm W.y ((DR.relativeFiber W.res).iCycles e az) := by
    have h1 := DR.projection_formula W.model e ℚmod (DR.HomProduct.cycle W.y) az
    refine h1.trans ?_
    exact congrArg (fun F : DR.HomFamily (DR.relativeFiber W.res)
        (DR.coefficientZero ℚmod) (-e) =>
      DR.degreeRead ℚmod e (F e ((DR.relativeFiber W.res).iCycles e az)))
      (DR.HomProduct.cycle_spec W.y)
  rw [hval, ← lhs]
  exact VirtualClass.projection W az

/-- The distinguished dual class is the image of the Steenrod class under the duality. -/
theorem virtualClass_eq (W : VirtualResolution I)
    (z_loc : (localSteenrod ℚ W.S.B).homology (-e))
    (z_rel : relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) e)
    (hV : IsVirtualClass W z_rel)
    (hlift : steenrodToRelative ℚ (W.T.lift.pushforward ℚ) e z_loc = z_rel) :
    DR.HomProduct.shiftEquiv (DR.relativeFiber W.res)
        (DR.coefficientZero ℚmod) (-e) (DR.KHom.mk W.y) =
      HomologicalComplex.homologyMap
        (W.Θ.hom ≫ DR.dualArrow (DR.fiberProj W.res) ℚmod) (-e) z_loc := by
  have hnat := congrArg (fun f => f z_loc)
    (steenrodToRelative_naturality ℚ (W.T.lift.pushforward ℚ)
      (DR.dualArrow W.res ℚmod) W.ΘY.hom W.Θ.hom W.pushes e)
  have hcone : CochainComplex.mappingCone.inr (DR.dualArrow W.res ℚmod) ≫
        W.t.hom ≫ W.e.hom =
      DR.dualArrow (DR.fiberProj W.res) ℚmod := by
    rw [← Category.assoc, W.identifiesCone.1]
    exact W.coneComparison.2
  have hcomp : HomologicalComplex.homologyMap W.Θ.hom (-e) ≫
        steenrodToRelative ℚ (DR.dualArrow W.res ℚmod) e ≫
        HomologicalComplex.homologyMap (W.t.hom ≫ W.e.hom) (-e) =
      HomologicalComplex.homologyMap
        (W.Θ.hom ≫ DR.dualArrow (DR.fiberProj W.res) ℚmod) (-e) := by
    unfold steenrodToRelative
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hcone]
  rw [← hV, ← hlift, ← hcomp]
  exact congrArg (fun q => HomologicalComplex.homologyMap (W.t.hom ≫ W.e.hom) (-e) q) hnat.symm

/-- The two absolute classes of the resolution agree with the image of the relative cycle. -/
theorem resolution_class (W : VirtualResolution I)
    (az : (DR.relativeFiber W.res).cycles e)
    (zb : (complex917 W.S.B W.S.frames).cycles e)
    (hfst : (DR.fiberProj W.res).f e ((DR.relativeFiber W.res).iCycles e az) =
      (complex917 W.S.B W.S.frames).iCycles e zb) :
    (HomologicalComplex.homologyMap
        (W.lam ≫ alpha (RigidCech.singleK (VA.orientationSections O ∅))) e).hom
        (((complex917 W.S.B W.S.frames).homologyπ e).hom zb) =
      (HomologicalComplex.homologyMap
        (kMap (singleMap (HA.alphaToCompactMap
          (VA.coeffInclusion O (Set.empty_subset A.boundary))))) e).hom
        ((HomologicalComplex.homologyMap (kMap I.j) e).hom
          ((HomologicalComplex.homologyMap W.μ₀ e).hom
            (((DR.relativeFiber W.res).homologyπ e).hom az))) := by
  set sα := singleMap (HA.alphaToCompactMap
    (VA.coeffInclusion O (Set.empty_subset A.boundary))) with hsα
  have e1 := DR.CompactDual.Resolution.homologyMap_eq_of_homotopic W.φ_proj e
  have e2 := DR.CompactDual.Resolution.homologyMap_eq_of_homotopic W.lifts e
  have htf : toFiber (DR.closedRestriction I.pair) (kMap sα) W.vanishes ≫
      DR.fiberProj (DR.closedRestriction I.pair) = kMap sα :=
    HomologicalComplex.hom_ext _ _ fun _ => rfl
  have e3 : HomologicalComplex.homologyMap
        (DR.fiberProj W.res ≫ W.lam ≫
          alpha (RigidCech.singleK (VA.orientationSections O ∅))) e =
      HomologicalComplex.homologyMap (W.μ₀ ≫ kMap I.j ≫ kMap sα) e := by
    rw [← e1, HomologicalComplex.homologyMap_comp, e2, ← HomologicalComplex.homologyMap_comp,
      Category.assoc, Category.assoc, htf]
  have hz : (HomologicalComplex.homologyMap (DR.fiberProj W.res) e).hom
        (((DR.relativeFiber W.res).homologyπ e).hom az) =
      ((complex917 W.S.B W.S.frames).homologyπ e).hom zb := by
    have hcyc : HomologicalComplex.cyclesMap (DR.fiberProj W.res) e az = zb := by
      apply (ModuleCat.mono_iff_injective _).mp
        (inferInstance : Mono ((complex917 W.S.B W.S.frames).iCycles e))
      exact (congrArg (fun f => f az)
        (HomologicalComplex.cyclesMap_i (DR.fiberProj W.res) e)).trans hfst
    rw [← hcyc]
    exact congrArg (fun f => f az)
      (HomologicalComplex.homologyπ_naturality (DR.fiberProj W.res) e)
  have e4 := e3
  simp only [HomologicalComplex.homologyMap_comp] at e4
  rw [HomologicalComplex.homologyMap_comp W.lam]
  exact module_chase _ _ _ _ _ _ e4 _ _ hz

/-- Reading the distinguished dual cochain through the duality on the Steenrod side. -/
theorem dual_read (W : VirtualResolution I)
    (az : (DR.relativeFiber W.res).cycles e)
    (b : (complex917 W.S.B W.S.frames).X (- -e))
    (haz : (DR.relativeFiber W.res).iCycles e az =
      ((((complex917 W.S.B W.S.frames).XIsoOfEq (neg_neg e)).hom b), 0))
    (z0 : (localSteenrod ℚ W.S.B).cycles (-e))
    (hclass : DR.HomProduct.shiftEquiv (DR.relativeFiber W.res)
        (DR.coefficientZero ℚmod) (-e) (DR.KHom.mk W.y) =
      HomologicalComplex.homologyMap
        (W.Θ.hom ≫ DR.dualArrow (DR.fiberProj W.res) ℚmod) (-e)
        ((localSteenrod ℚ W.S.B).homologyπ (-e) z0)) :
    DR.readForm W.y ((DR.relativeFiber W.res).iCycles e az) =
      readZero ℚmod (-e)
        ((show DR.HomFamily (complex917 W.S.B W.S.frames)
            (DR.coefficientZero ℚmod) (-e) from
          (W.Θ.hom.f (-e)).hom (((localSteenrod ℚ W.S.B).iCycles (-e)).hom z0))
          (- -e) b) := by
  set w' := HomologicalComplex.cyclesMap
    (W.Θ.hom ≫ DR.dualArrow (DR.fiberProj W.res) ℚmod) (-e) z0 with hw'
  have hw'π : (DR.derivedDual W.model.source ℚmod).homologyπ (-e) w' =
      DR.HomProduct.shiftEquiv (DR.relativeFiber W.res)
        (DR.coefficientZero ℚmod) (-e) (DR.KHom.mk W.y) := by
    rw [hclass]
    exact (congrArg (fun f => f z0) (HomologicalComplex.homologyπ_naturality
      (W.Θ.hom ≫ DR.dualArrow (DR.fiberProj W.res) ℚmod) (-e))).symm
  have h1 := DR.projection_formula W.model e ℚmod w' az
  have h2 := DR.projection_formula W.model e ℚmod (DR.HomProduct.cycle W.y) az
  have h3 : DR.readForm W.y ((DR.relativeFiber W.res).iCycles e az) =
      DR.degreeRead ℚmod e
        (((DR.derivedDual (DR.relativeFiber W.res) ℚmod).iCycles (-e) w' :
            DR.HomFamily (DR.relativeFiber W.res)
              (DR.coefficientZero ℚmod) (-e)) e
          ((DR.relativeFiber W.res).iCycles e az)) := by
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (congrArg (fun q => DR.cohomologyProjection W.model ℚmod e q
      (DR.modelCohomology W.model e (W.model.source.homologyπ e az))) hw'π).symm
    refine Eq.trans ?_ h2.symm
    exact congrArg (fun F : DR.HomFamily (DR.relativeFiber W.res)
        (DR.coefficientZero ℚmod) (-e) =>
      DR.degreeRead ℚmod e (F e ((DR.relativeFiber W.res).iCycles e az)))
      (DR.HomProduct.cycle_spec W.y).symm
  have h4 : (DR.derivedDual (DR.relativeFiber W.res) ℚmod).iCycles (-e) w' =
      (W.Θ.hom ≫ DR.dualArrow (DR.fiberProj W.res) ℚmod).f (-e)
        ((localSteenrod ℚ W.S.B).iCycles (-e) z0) :=
    congrArg (fun f => f z0) (HomologicalComplex.cyclesMap_i
      (W.Θ.hom ≫ DR.dualArrow (DR.fiberProj W.res) ℚmod) (-e))
  rw [h3, h4, haz]
  exact degreeRead_cast (P := complex917 W.S.B W.S.frames) e
    (show DR.HomFamily (complex917 W.S.B W.S.frames)
        (DR.coefficientZero ℚmod) (-e) from
      (W.Θ.hom.f (-e)).hom (((localSteenrod ℚ W.S.B).iCycles (-e)).hom z0))
    b

/-- The two Čech classes agree over the coefficients of the boundary. -/
theorem cech_read (hsub : A.boundary ⊆ (∅ : Set X)) (W : VirtualResolution I) (P : Pieces X)
    (κ : ∀ (F : HA.KComplex ℚ X) (q : ℤ),
      ((RigidCech.kCech F).homology q) →ₗ[ℚ] HA.CompactCech.compactCechH F q)
    (hκ1 : ∀ (F G : HA.KComplex ℚ X) (u : HA.KArrow F G) (q : ℤ) z,
      HA.CompactCech.coefficient u q (κ F q z) =
        κ G q ((HomologicalComplex.homologyMap (kMap u) q).hom z))
    (k : ℤ)
    (az : (DR.relativeFiber W.res).cycles e)
    (zb : (complex917 W.S.B W.S.frames).cycles e)
    (hfst : (DR.fiberProj W.res).f e ((DR.relativeFiber W.res).iCycles e az) =
      (complex917 W.S.B W.S.frames).iCycles e zb)
    (x : (HA.CompactCech.compactTotal (nerveCover P)
      (HA.CompactCech.moduleKComplex (VA.orientationSections O A.boundary))).cycles e)
    (h3 : κ (RigidCech.singleK (VA.orientationSections O ∅)) e
        ((HomologicalComplex.homologyMap
          (W.lam ≫ alpha (RigidCech.singleK (VA.orientationSections O ∅))) e).hom
          (((complex917 W.S.B W.S.frames).homologyπ e).hom zb)) =
      k • nerveCechClass P (HA.CompactCech.moduleKComplex (VA.orientationSections O ∅)) e
        ((HomologicalComplex.cyclesMap (HA.CompactCech.cechCoeffMap (nerveCover P)
          (singleMap (HA.alphaToCompactMap
            (VA.coeffInclusion O (Set.empty_subset A.boundary))))) e).hom x)) :
    HA.CompactCech.coefficient I.j e (κ (HA.degreeZero (VA.virtualRel A ℚ h)) e
        ((HomologicalComplex.homologyMap W.μ₀ e).hom
          (((DR.relativeFiber W.res).homologyπ e).hom az))) =
      k • nerveCechClass P (VA.orientationComplex O A.boundary) e x := by
  have hproj := resolution_class W az zb hfst
  have hsα := coefficient_nerveCechClass P
    (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O (Set.empty_subset A.boundary)))) e x
  refine coefficient_cancel O (Set.empty_subset A.boundary) hsub e _ _ ?_
  refine Eq.trans ?_
    ((map_zsmul _ k _).trans ((congrArg (fun w => k • w) hsα).trans h3.symm)).symm
  refine (congrArg _ (hκ1 _ _ I.j e _)).trans ((hκ1 _ _ _ e _).trans ?_)
  exact congrArg _ hproj.symm

end Virtual

/-- The reduction on a general atlas with empty boundary. -/
theorem pairing (ε₁ ε₂ : ℕ → ℤˣ) (HV : VirtualFunctionalOnCechStatement)
    (HB : CechComparisonAt ε₁) (HC : DualityOnGeneratorAt ε₂)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] (d : ℕ) (e : ℤ) (he : e = (d : ℤ))
    (A : GA.Atlas X ι e) (h : GA.UnitsAt A.lab ℚ) (O : GA.OrientationSystem X ℚ)
    [CompactSpace ↥A.boundary] (hbd : A.boundary = ∅) (hlo : GA.LocallyOrientable A)
    (I : VirtualInput A ℚ h O) (W : VirtualResolution I)
    (a : (VA.orientationSections O ∅).obj (VA.fullSupport X)) (hgen : IsGenerator a)
    (z_loc : (localSteenrod ℚ W.S.B).homology (-e))
    (z_rel : relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) e)
    (hV : IsVirtualClass W z_rel)
    (hlift : steenrodToRelative ℚ (W.T.lift.pushforward ℚ) e z_loc = z_rel)
    (v : HA.CompactCech.compactCechH (VA.orientationComplex O A.boundary) e →ₗ[ℚ] ℚ)
    (hv : VA.IsVFCWith A ℚ h O I.e v)
    (P : Pieces X) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (hc : c ∘ₗ nerveBoundary ℚ P d = 0)
    (y : (derivedLimit (nerveSystem ℚ X)).cycles (-(d : ℤ)))
    (hy : ((derivedLimit (nerveSystem ℚ X)).homologyπ (-(d : ℤ))).hom y =
      castSteenrodH he ((kappaIso W.S a hgen e).hom.hom z_loc))
    (g : (VA.orientationSections O A.boundary).obj ⟨Set.univ, isCompact_univ⟩)
    (hg : ((HA.alphaToCompactMap (VA.coeffInclusion O (Set.empty_subset A.boundary))).app
        (op ⟨Set.univ, isCompact_univ⟩)).hom g = a)
    (x : (HA.CompactCech.compactTotal (nerveCover P)
      (HA.CompactCech.moduleKComplex (VA.orientationSections O A.boundary))).cycles e)
    (hx : NerveRepresents P (VA.orientationSections O A.boundary) g d c e he
      (((HA.CompactCech.compactTotal (nerveCover P)
        (HA.CompactCech.moduleKComplex (VA.orientationSections O A.boundary))).iCycles e).hom x)) :
    c (evalCoord P d (((derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ))).hom y)) =
      (((ε₁ d * ε₂ d : ℤˣ) : ℤ) : ℚ) *
        v (nerveCechClass P (VA.orientationComplex O A.boundary) e x) := by
  subst he
  have hsub : A.boundary ⊆ (∅ : Set X) := by rw [hbd]
  obtain ⟨P', hP, hsec⟩ := exists_constantRefinement W.S a P
  obtain ⟨hcocycle, heval⟩ := HC X (VA.orientationSections O ∅) W.S a hgen d P c hc P' hP hsec
    W.Θ.hom W.isDual
  -- the cycle of (A.9.17) carried by `c`, and the relative cycle it defines
  obtain ⟨zb, hzb⟩ := DR.HomProduct.lift_exists (complex917 W.S.B W.S.frames) (d : ℤ)
    (bChain W.S a d P c P' hP hsec) hcocycle
  have hempty : IsEmpty ↥I.pair.Y := ⟨fun p => by
    have hp : (p.val : X) ∈ A.boundary := p.property
    rw [hbd] at hp
    exact hp⟩
  have hsubs : ∀ m : ℤ, Subsingleton ((complex917 W.T.sub.B W.T.sub.frames).X m) := fun m =>
    subsingleton_complex917 W.T.sub m
  obtain ⟨az, haz⟩ := fiber_cycle W.res (d : ℤ) hsubs (bChain W.S a d P c P' hP hsec) hcocycle
  obtain ⟨κ, hκ1, hκ2, hκ3⟩ := HB X
  have hread := virtual_read HV hlo W v hv κ hκ1 hκ2 az
  -- the same number computed through the duality
  obtain ⟨z0, hz0⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((localSteenrod ℚ W.S.B).homologyπ (-(d : ℤ)))) z_loc
  have hclass := virtualClass_eq W z_loc z_rel hV hlift
  rw [← hz0] at hclass
  have hread' := dual_read W az (bRaw W.S a d P c P' hP hsec) haz z0 hclass
  have hy' : ((derivedLimit (nerveSystem ℚ X)).homologyπ (-(d : ℤ))).hom y =
      (kappaIso W.S a hgen (d : ℤ)).hom.hom
        (((localSteenrod ℚ W.S.B).homologyπ (-(d : ℤ))).hom z0) := by
    rw [hy]
    exact congrArg (fun q => (kappaIso W.S a hgen (d : ℤ)).hom.hom q) hz0.symm
  have hread'' := hread'.trans (heval z0 y hy')
  -- the resolution identifies the two Čech classes over the absolute coefficients
  have hfst : (DR.fiberProj W.res).f (d : ℤ)
        ((DR.relativeFiber W.res).iCycles (d : ℤ) az) =
      (complex917 W.S.B W.S.frames).iCycles (d : ℤ) zb := by
    rw [haz, hzb]
    rfl
  have hrep := nerveRepresents_map P
    (HA.alphaToCompactMap (VA.coeffInclusion O (Set.empty_subset A.boundary))) g a hg d c
    (d : ℤ) rfl x hx
  have h3 := hκ3 (VA.orientationSections O ∅) I.sheaf W.S W.lam W.isLam a d P c hc P' hP hsec _
    hrep zb hzb
  have hinj := cech_read hsub W P κ hκ1 _ az zb hfst x h3
  -- conclusion
  have hfinal : (((ε₂ d : ℤˣ) : ℤ)) •
        c (evalCoord P d (((derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ))).hom y)) =
      (((ε₁ d : ℤˣ) : ℤ)) •
        v (nerveCechClass P (VA.orientationComplex O A.boundary) (d : ℤ) x) := by
    rw [← hread'', hread, hinj, map_zsmul]
  rcases Int.units_eq_one_or (ε₂ d) with h2 | h2 <;>
    rcases Int.units_eq_one_or (ε₁ d) with h1 | h1 <;>
    simp [h1, h2] at hfinal ⊢ <;> linarith

/-- The nerve pairing follows from the three statements of `NervePairingParts`.  The sign is
`ε₁ (n - r) * ε₂ (n - r)` for the signs of the second and third statements; `n - r` is natural
subtraction, equal to `d` since `d + r = n`.  For `n < r` no `d : ℕ` satisfies `d + r = n`, so the
statement says nothing there. -/
theorem reduction (HV : VirtualFunctionalOnCechStatement) (HB : CechComparisonStatement)
    (HC : DualityOnGeneratorStatement) : SectionMatchNervePairingStatement := by
  obtain ⟨ε₁, HB⟩ := HB
  obtain ⟨ε₂, HC⟩ := HC
  refine ⟨fun n r => ε₁ (n - r) * ε₂ (n - r), ?_⟩
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ oB oE _hor ι _ _ s _ A _ D d hdr hq v hv P c hc y hy x hx
  have hbd : A.toGA.boundary = ∅ := Match.Core.Data.boundary_eq_empty A
  have hlo : GA.LocallyOrientable A.toGA :=
    (CanonicalOrientation.proved (R := ℚ) (B := B) (n := n) (r := r) (E := E) (ι := ι) (s := s)
      (A := A)).1
  have hv' : VA.IsVFCWith A.toGA ℚ D.h' D.O D.I'.e v := by rw [D.hI]; exact hv
  have hgen : IsGenerator (F := VA.orientationSections D.O (∅ : Set ↥(VFC.zeros s))) D.gen :=
    SectionComparisonProof.Model.isGenerator_of_valueAt s D.O D.gen fun z =>
      (Classical.choose_spec (SectionComparisonProof.Frame.proved B n r E oB oE s D.hor D.O D.θ
        D.hst) z).1
  have hsub : A.toGA.boundary ⊆ (∅ : Set ↥(VFC.zeros s)) := by rw [hbd]
  have hg : ((HA.alphaToCompactMap (VA.coeffInclusion D.O
        (Set.empty_subset A.toGA.boundary))).app (op ⟨Set.univ, isCompact_univ⟩)).hom
      (boundaryGen D) = D.gen :=
    congrArg (fun k => (k.app (op ⟨Set.univ, isCompact_univ⟩)).hom D.gen)
      (inclusion_roundtrip D.O hsub (Set.empty_subset A.toGA.boundary))
  have hmain := pairing ε₁ ε₂ HV HB HC d ((n : ℤ) - r) hq A.toGA D.h' D.O hbd hlo D.I' D.W D.gen hgen
    D.z_loc D.z_rel D.hV D.hlift v hv' P c hc y hy (boundaryGen D) hg x hx
  exact hmain.trans (congrArg (fun k : ℕ => (((ε₁ k * ε₂ k : ℤˣ) : ℤ) : ℚ) *
    v (nerveCechClass P (VA.orientationComplex D.O A.toGA.boundary) ((n : ℤ) - r) x))
    (show d = n - r by omega))

/-- The nerve pairing, assembled from the three subgoals. -/
theorem proved : SectionMatchNervePairingStatement :=
  reduction PushPairVFC.proved PushPairCech.proved PushPairDual.proved

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPair
