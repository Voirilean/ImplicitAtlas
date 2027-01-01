import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowRegFundParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.ConstantPartition
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairVFC.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free

/-! # Nerve-cocycle pairing from `RegularZeroRigidFunctionalBridge` -/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct DirectSum
open ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
section Main

private theorem single_map_f_inv {M N : ModuleCat ℚ} (f : M ⟶ N) {j : ℤ} (hj : j = 0) (v : M) :
    (((HomologicalComplex.single (ModuleCat ℚ) (ComplexShape.up ℤ) 0).map f).f j).hom
      ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M j hj).inv.hom v) =
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 N j hj).inv.hom (f.hom v) := by
  subst hj
  have h := HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 f
  have h' : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫
      ((HomologicalComplex.single (ModuleCat ℚ) (ComplexShape.up ℤ) 0).map f).f 0 =
      f ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact h
  exact ConcreteCategory.congr_hom h' v

private theorem nervePairing_aux
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {k : ℤ} {d : ℕ} (hk : k = (d : ℤ))
    {A : GA.Atlas X ι k} (hlo : GA.LocallyOrientable A) (hbd : A.boundary = ∅)
    [CompactSpace ↥A.boundary] {h' : GA.UnitsAt A.lab ℚ} {O : GA.OrientationSystem X ℚ}
    {I' : VirtualInput A ℚ h' O} (W : VirtualResolution I')
    (gen : (VA.orientationSections O (∅ : Set X)).obj (VA.fullSupport X))
    (hgen : IsGenerator gen)
    (z_loc : ↥((localSteenrod ℚ W.S.B).homology (-k)))
    (v : HA.CompactCech.compactCechH (VA.orientationComplex O A.boundary) k →ₗ[ℚ] ℚ)
    (hv : VA.IsVFCWith A ℚ h' O I'.e v)
    (P : Pieces X) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (hc : c ∘ₗ nerveBoundary ℚ P d = 0)
    (y : (derivedLimit (nerveSystem ℚ X)).cycles (-(d : ℤ)))
    (hy : ((derivedLimit (nerveSystem ℚ X)).homologyπ (-(d : ℤ))).hom y =
      castSteenrodH hk ((kappaIso W.S gen hgen k).hom.hom z_loc))
    (x : (HA.CompactCech.compactTotal (nerveCover P) (VA.orientationComplex O A.boundary)).cycles k)
    (hx : NerveRepresents P (VA.orientationSections O A.boundary)
      (((HA.alphaToCompactMap (VA.coeffInclusion O (by rw [hbd]))).app (op ⟨Set.univ, isCompact_univ⟩)).hom gen)
      d c k hk (((HA.CompactCech.compactTotal (nerveCover P) (VA.orientationComplex O A.boundary)).iCycles k).hom x)) :
    ∃ (zb : (complex917 W.S.B W.S.frames).cycles k) (a_rel : (DR.relativeFiber W.res).cycles k),
      HomologicalComplex.homologyMap (W.φ ≫ DR.fiberProj (DR.closedRestriction I'.pair)) k
          ((DR.relativeFiber W.res).homologyπ k a_rel) =
        HomologicalComplex.homologyMap (W.lam ≫ alpha (RigidCech.singleK (VA.orientationSections O ∅))) k
          ((complex917 W.S.B W.S.frames).homologyπ k zb) ∧
      (∀ zc : (localSteenrod ℚ W.S.B).cycles (-k), ((localSteenrod ℚ W.S.B).homologyπ (-k)) zc = z_loc →
        DR.degreeRead ℚmod k ((((DR.derivedDual (complex917 W.S.B W.S.frames) ℚmod).iCycles (-k)).hom
            ((HomologicalComplex.cyclesMap W.Θ.hom (-k)).hom zc) :
              DR.HomFamily (complex917 W.S.B W.S.frames) (DR.coefficientZero ℚmod) (-k)) k
            (((complex917 W.S.B W.S.frames).iCycles k).hom zb)) =
          ((chainSign (-(d : ℤ)) : ℤˣ) : ℚ) *
            c (evalCoord P d (((derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ))).hom y))) ∧
      I'.τ (VA.virtualPushClass A ℚ h' (HomologicalComplex.homologyMap W.μ k ((DR.relativeFiber W.res).homologyπ k a_rel))) =
        v (nerveCechClass P (VA.orientationComplex O A.boundary) k x) := by
  subst hk
  haveI : IsEmpty ↥A.boundary := ⟨fun ⟨b, hb⟩ => by rw [hbd] at hb; exact hb⟩
  obtain ⟨P', hP, hsec⟩ := exists_constantOnPieces W.S gen P
  obtain ⟨hclosed, hdual⟩ := PushPairDual.dualityOnGenerator_at X (VA.orientationSections O ∅) W.S gen hgen d P c hc P' hP hsec W.Θ.hom W.isDual
  obtain ⟨zb, hzb⟩ := DR.HomProduct.lift_exists (complex917 W.S.B W.S.frames) (d : ℤ) (bChain W.S gen d P c P' hP hsec) hclosed
  have hres0 : (DR.relativeFiber W.res).d (d : ℤ) ((d : ℤ) + 1) (((complex917 W.S.B W.S.frames).iCycles (d : ℤ)).hom zb, 0) = 0 := by
    rw [DR.relativeFiber_d]; apply Prod.ext
    · change (complex917 W.S.B W.S.frames).d (d : ℤ) ((d : ℤ) + 1) _ = 0; rw [hzb]; exact hclosed
    · exact @Subsingleton.elim _ (subsingleton_complex917 W.T.sub.B W.T.sub.frames _) _ _
  obtain ⟨a_rel, ha_rel⟩ := DR.HomProduct.lift_exists (DR.relativeFiber W.res) (d : ℤ) (((complex917 W.S.B W.S.frames).iCycles (d : ℤ)).hom zb, 0) hres0
  have hproj_a : HomologicalComplex.homologyMap (DR.fiberProj W.res) (d : ℤ) ((DR.relativeFiber W.res).homologyπ (d : ℤ) a_rel) =
      (complex917 W.S.B W.S.frames).homologyπ (d : ℤ) zb := by
    refine (congrArg (fun f => f a_rel) (HomologicalComplex.homologyπ_naturality (DR.fiberProj W.res) (d : ℤ))).trans
      (congrArg ((complex917 W.S.B W.S.frames).homologyπ (d : ℤ)) ?_)
    apply (ModuleCat.mono_iff_injective ((complex917 W.S.B W.S.frames).iCycles (d : ℤ))).mp inferInstance
    exact (congrArg (fun f => f a_rel) (HomologicalComplex.cyclesMap_i (DR.fiberProj W.res) (d : ℤ))).trans
      (by change (((DR.relativeFiber W.res).iCycles (d : ℤ)).hom a_rel).1 = _; rw [ha_rel])
  have hproj_eq : HomologicalComplex.homologyMap (W.φ ≫ DR.fiberProj (DR.closedRestriction I'.pair)) (d : ℤ)
        ((DR.relativeFiber W.res).homologyπ (d : ℤ) a_rel) =
      HomologicalComplex.homologyMap (W.lam ≫ alpha (RigidCech.singleK (VA.orientationSections O ∅))) (d : ℤ)
        ((complex917 W.S.B W.S.frames).homologyπ (d : ℤ) zb) := by
    rw [DR.CompactDual.Resolution.homologyMap_eq_of_homotopic W.φ_proj (d : ℤ), HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply, hproj_a]
  have hdeg : ∀ zc : (localSteenrod ℚ W.S.B).cycles (-(d : ℤ)), ((localSteenrod ℚ W.S.B).homologyπ (-(d : ℤ))) zc = z_loc →
      DR.degreeRead ℚmod (d : ℤ) ((((DR.derivedDual (complex917 W.S.B W.S.frames) ℚmod).iCycles (-(d : ℤ))).hom
          ((HomologicalComplex.cyclesMap W.Θ.hom (-(d : ℤ))).hom zc) :
            DR.HomFamily (complex917 W.S.B W.S.frames) (DR.coefficientZero ℚmod) (-(d : ℤ))) (d : ℤ)
          (((complex917 W.S.B W.S.frames).iCycles (d : ℤ)).hom zb)) =
        ((chainSign (-(d : ℤ)) : ℤˣ) : ℚ) * c (evalCoord P d (((derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ))).hom y)) := fun zc hzc => by
    have hiΘ : ((DR.derivedDual (complex917 W.S.B W.S.frames) ℚmod).iCycles (-(d : ℤ))) (HomologicalComplex.cyclesMap W.Θ.hom (-(d : ℤ)) zc) =
        (W.Θ.hom.f (-(d : ℤ))).hom (((localSteenrod ℚ W.S.B).iCycles (-(d : ℤ))).hom zc) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i W.Θ.hom (-(d : ℤ))) zc
    rw [hzb, hiΘ]; unfold bChain; rw [degreeRead_bChain, hdual zc y (by simpa [castSteenrodH, hzc] using hy), zsmul_eq_mul]
  obtain ⟨κ, hκ_nat, hκ_aug, hκ_b⟩ := PushPairCech.cechComparisonAt_one X
  let w := κ (HA.degreeZero (VA.virtualRel A ℚ h')) (d : ℤ)
    (HomologicalComplex.homologyMap W.μ₀ (d : ℤ) ((DR.relativeFiber W.res).homologyπ (d : ℤ) a_rel))
  have hw : HA.CompactCech.coefficient (HA.CompactCech.zeroArrow (VA.virtualRel A ℚ h')) (d : ℤ) w =
      HA.CompactCech.coefficient (HA.CompactCech.truncArrow (VA.virtualRel A ℚ h')) (d : ℤ)
        (HA.CompactCech.augment (VA.virtualRel A ℚ h') (d : ℤ) (HomologicalComplex.homologyMap W.μ (d : ℤ) ((DR.relativeFiber W.res).homologyπ (d : ℤ) a_rel))) := by
    have h1 := hκ_nat _ _ (HA.CompactCech.zeroArrow (VA.virtualRel A ℚ h')) (d : ℤ) ((HomologicalComplex.homologyMap W.μ₀ (d : ℤ)).hom ((DR.relativeFiber W.res).homologyπ (d : ℤ) a_rel))
    have h2 := hκ_nat _ _ (HA.CompactCech.truncArrow (VA.virtualRel A ℚ h')) (d : ℤ) ((HomologicalComplex.homologyMap (kAug (VA.virtualRel A ℚ h')) (d : ℤ)).hom (HomologicalComplex.homologyMap W.μ (d : ℤ) ((DR.relativeFiber W.res).homologyπ (d : ℤ) a_rel)))
    have h3 := hκ_aug (VA.virtualRel A ℚ h') (d : ℤ) ((HomologicalComplex.homologyMap W.μ (d : ℤ)).hom ((DR.relativeFiber W.res).homologyπ (d : ℤ) a_rel))
    refine h1.trans (Eq.trans ?_ (h2.symm.trans (congrArg _ h3)))
    congr 1
    change (HomologicalComplex.homologyMap W.μ₀ (d : ℤ) ≫ HomologicalComplex.homologyMap (kMap (HA.CompactCech.zeroArrow (VA.virtualRel A ℚ h'))) (d : ℤ)) _ =
      (HomologicalComplex.homologyMap W.μ (d : ℤ) ≫ HomologicalComplex.homologyMap (kAug _) (d : ℤ) ≫ HomologicalComplex.homologyMap (kMap (HA.CompactCech.truncArrow _)) (d : ℤ)) _
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      DR.CompactDual.Resolution.homologyMap_eq_of_homotopic W.augments (d : ℤ)]
  let ι_bd := HA.alphaToCompactMap (VA.coeffInclusion O (Set.empty_subset A.boundary))
  let ι_inv := HA.alphaToCompactMap (VA.coeffInclusion O (hbd.subset : A.boundary ⊆ ∅))
  let x₀ : (HA.CompactCech.compactTotal (nerveCover P) (VA.orientationComplex O ∅)).cycles (d : ℤ) :=
    HomologicalComplex.cyclesMap (HA.CompactCech.cechCoeffMap (nerveCover P) (singleMap ι_bd)) (d : ℤ) x
  have hι_gen := coeffInclusion_app_cancel (O := O) hbd gen
  have hx₀ : NerveRepresents P (VA.orientationSections O ∅) gen d c (d : ℤ) rfl
      (((HA.CompactCech.compactTotal (nerveCover P) (VA.orientationComplex O ∅)).iCycles (d : ℤ)).hom x₀) := by
    intro T
    have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      (HA.CompactCech.cechCoeffMap (nerveCover P) (singleMap ι_bd)) (d : ℤ)) x
    change ((HA.CompactCech.compactTotal (nerveCover P) (VA.orientationComplex O ∅)).iCycles (d : ℤ)).hom x₀ = _ at hi
    rw [hi]
    have hT := hx T; dsimp only at hT
    change ((HA.CompactCech.cechCoeffMap (nerveCover P) (singleMap ι_bd)).f (d : ℤ)
      (((HA.CompactCech.compactTotal (nerveCover P) (VA.orientationComplex O A.boundary)).iCycles (d : ℤ)).hom x)) d T = _
    rw [HA.CompactCech.cechCoeffMap_apply, hT]
    have hnat := ConcreteCategory.congr_hom
      (ι_bd.naturality (homOfLE (Set.subset_univ ((nerveCover P).overlap T.1).1)).op)
      ((ι_inv.app (op ⟨Set.univ, isCompact_univ⟩)).hom gen)
    exact (single_map_f_inv (ι_bd.app (op ((nerveCover P).overlap T.1))) (sub_self (d : ℤ)) _).trans
      (congrArg _ (by rw [map_smul]; exact congrArg (_ • ·) (hnat.trans (congrArg _ hι_gen))))
  have hjw_push : HA.CompactCech.coefficient (singleMap ι_bd) (d : ℤ) (HA.CompactCech.coefficient I'.j (d : ℤ) w) =
      HA.CompactCech.coefficient (singleMap ι_bd) (d : ℤ) (nerveCechClass P (VA.orientationComplex O A.boundary) (d : ℤ) x) := by
    have hto : toFiber (DR.closedRestriction I'.pair) (kMap (singleMap ι_bd)) W.vanishes ≫
        DR.fiberProj (DR.closedRestriction I'.pair) = kMap (singleMap ι_bd) := rfl
    have hstep1 : HA.CompactCech.coefficient (singleMap ι_bd) (d : ℤ) (HA.CompactCech.coefficient I'.j (d : ℤ) w) =
        κ (RigidCech.singleK (VA.orientationSections O ∅)) (d : ℤ)
          (HomologicalComplex.homologyMap (W.lam ≫ alpha (RigidCech.singleK (VA.orientationSections O ∅))) (d : ℤ)
            ((complex917 W.S.B W.S.frames).homologyπ (d : ℤ) zb)) := by
      refine (congrArg _ (hκ_nat _ _ I'.j (d : ℤ) _)).trans ((hκ_nat _ _ (singleMap ι_bd) (d : ℤ) _).trans (congrArg (κ _ (d : ℤ)) ?_))
      change (HomologicalComplex.homologyMap W.μ₀ (d : ℤ) ≫ HomologicalComplex.homologyMap (kMap I'.j) (d : ℤ) ≫
          HomologicalComplex.homologyMap (kMap (singleMap ι_bd)) (d : ℤ)) _ = _
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, ← hto,
        ← Category.assoc (kMap I'.j), ← Category.assoc W.μ₀,
        HomologicalComplex.homologyMap_comp (W.μ₀ ≫ kMap I'.j ≫ toFiber _ _ W.vanishes)
          (DR.fiberProj (DR.closedRestriction I'.pair)) (d : ℤ),
        ← DR.CompactDual.Resolution.homologyMap_eq_of_homotopic W.lifts (d : ℤ), ← HomologicalComplex.homologyMap_comp,
        DR.CompactDual.Resolution.homologyMap_eq_of_homotopic W.φ_proj (d : ℤ),
        HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply, hproj_a]; rfl
    rw [hstep1, hκ_b (VA.orientationSections O ∅) I'.sheaf W.S W.lam W.isLam gen d P c hc P' hP hsec x₀ hx₀ zb hzb,
      Units.val_one, one_smul]
    symm
    refine (HA.CompactCech.cechHMap_in (singleMap ι_bd) (nerveCover P) (d : ℤ)
      (((HA.CompactCech.compactTotal (nerveCover P) (VA.orientationComplex O A.boundary)).homologyπ (d : ℤ)).hom x)).trans ?_
    unfold nerveCechClass; congr 2
    exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      (HA.CompactCech.cechCoeffMap (nerveCover P) (singleMap ι_bd)) (d : ℤ)) x
  have hjw : HA.CompactCech.coefficient I'.j (d : ℤ) w =
      nerveCechClass P (VA.orientationComplex O A.boundary) (d : ℤ) x := by
    have hinv := congrArg (HA.CompactCech.coefficient (singleMap ι_inv) (d : ℤ)) hjw_push
    have hcancel : ∀ u, HA.CompactCech.coefficient (singleMap ι_inv) (d : ℤ)
        (HA.CompactCech.coefficient (singleMap ι_bd) (d : ℤ) u) = u := fun u => by
      change (HA.CompactCech.coefficient (singleMap ι_inv) (d : ℤ) ∘ₗ HA.CompactCech.coefficient (singleMap ι_bd) (d : ℤ)) u = u
      rw [← HA.CompactCech.coefficient_comp, coeffInclusion_comp_eq (O := O) hbd]
      exact LinearMap.congr_fun (HA.CompactCech.coefficient_id _ (d : ℤ)) u
    rwa [hcancel, hcancel] at hinv
  exact ⟨zb, a_rel, hproj_eq, hdeg,
    (PushPairVFC.proved X ι (d : ℤ) A h' O I' hlo v hv _ w hw).symm.trans (congrArg v hjw)⟩

private theorem evalLoc_eq_degreeRead
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {k : ℤ} {A : GA.Atlas X ι k}
    {h' : GA.UnitsAt A.lab ℚ} {O : GA.OrientationSystem X ℚ} [CompactSpace ↥A.boundary]
    {I' : VirtualInput A ℚ h' O} (W : VirtualResolution I')
    (zc : (localSteenrod ℚ W.S.B).cycles (-k)) (zb : (complex917 W.S.B W.S.frames).cycles k) :
    AgreementParts.evalLoc W ((localSteenrod ℚ W.S.B).homologyπ (-k) zc)
      (HomologicalComplex.homologyMap (W.lam ≫ alpha (RigidCech.singleK (VA.orientationSections O ∅))) k
        ((complex917 W.S.B W.S.frames).homologyπ k zb)) =
      DR.degreeRead ℚmod k ((((DR.derivedDual (complex917 W.S.B W.S.frames) ℚmod).iCycles (-k)).hom
        ((HomologicalComplex.cyclesMap W.Θ.hom (-k)).hom zc) :
          DR.HomFamily (complex917 W.S.B W.S.frames) (DR.coefficientZero ℚmod) (-k)) k
        (((complex917 W.S.B W.S.frames).iCycles k).hom zb)) := by
  have hΘπ : HomologicalComplex.homologyMap W.Θ.hom (-k) ((localSteenrod ℚ W.S.B).homologyπ (-k) zc) =
      (DR.derivedDual (complex917 W.S.B W.S.frames) ℚmod).homologyπ (-k) (HomologicalComplex.cyclesMap W.Θ.hom (-k) zc) :=
    congrArg (fun f => f.hom zc) (HomologicalComplex.homologyπ_naturality W.Θ.hom (-k))
  change DR.cohomologyProjection (AgreementParts.absModel W) ℚmod k _ (DR.modelCohomology (AgreementParts.absModel W) k _) = _
  rw [hΘπ]; exact DR.projection_formula (AgreementParts.absModel W) k ℚmod _ zb

/-- Nerve-cocycle pairing induced by `RegularZeroRigidFunctionalBridge`. -/
theorem nervePairing_of_bridge
    (hBridge : AgreementParts.RegularZeroRigidFunctionalBridge)
    {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    {oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n)}
    {oE : ∀ x : B, Orientation ℝ (E x) (Fin r)} {ι : Type} [DecidableEq ι] [Fintype ι]
    {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)] {A : SectionDataAtlas s ι}
    [CompactSpace ↥A.toGA.boundary] (D : SectionMatchChoice oB oE s A) (d : ℕ) (hdr : d + r = n)
    (v : HA.CompactCech.compactCechH (VA.orientationComplex D.O A.toGA.boundary) ((n : ℤ) - r) →ₗ[ℚ] ℚ)
    (hv : VA.IsVFCWith A.toGA ℚ D.h' D.O D.I'.e v) (P : Pieces ↥(VFC.zeros s))
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (hc : c ∘ₗ nerveBoundary ℚ P d = 0)
    (y : (derivedLimit (nerveSystem ℚ ↥(VFC.zeros s))).cycles (-(d : ℤ)))
    (hy : ((derivedLimit (nerveSystem ℚ ↥(VFC.zeros s))).homologyπ (-(d : ℤ))).hom y = D.z d hdr)
    (x : (HA.CompactCech.compactTotal (nerveCover P)
      (VA.orientationComplex D.O A.toGA.boundary)).cycles ((n : ℤ) - r))
    (hx : NerveRepresents P (VA.orientationSections D.O A.toGA.boundary) (boundaryGen D) d c
      ((n : ℤ) - r) (by omega) (((HA.CompactCech.compactTotal (nerveCover P)
        (VA.orientationComplex D.O A.toGA.boundary)).iCycles ((n : ℤ) - r)).hom x)) :
    ((chainSign (-(d : ℤ)) : ℤˣ) : ℚ) *
        c (evalCoord P d (((derivedLimit (nerveSystem ℚ ↥(VFC.zeros s))).iCycles (-(d : ℤ))).hom y)) =
      v (nerveCechClass P (VA.orientationComplex D.O A.toGA.boundary) ((n : ℤ) - r) x) := by
  have hgen : IsGenerator D.gen := isGenerator_of_valueAt s D.O D.gen fun z =>
    (Classical.choose_spec (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame.proved B n r E oB oE s D.hor D.O D.θ D.hst) z).1
  have hbr := hBridge B n r E oB oE ι s A D
  have hlo : GA.LocallyOrientable A.toGA := GA.locallyOrientableOver_of_subsingleton A.toGA ℤ fun I => (inferInstance : Subsingleton (∀ _ : ↥I, Unit))
  have hbd : A.toGA.boundary = ∅ := Data.boundary_eq_empty A
  have hk : ((n : ℤ) - r) = (d : ℤ) := by omega
  have hz : D.z d hdr = castSteenrodH hk ((kappaIso D.W.S D.gen hgen ((n : ℤ) - r)).hom.hom D.z_loc) := by
    unfold SectionMatchChoice.z SectionMatchChoice.canonical sectionModel; rfl
  obtain ⟨zb, a_rel, hproj_eq, hdeg, hv_eq⟩ := @nervePairing_aux ↥(VFC.zeros s) _ _ _ ι _ _ ((n : ℤ) - r) d hk A.toGA hlo hbd _ D.h' D.O D.I' D.W D.gen hgen D.z_loc v hv P c hc y (hy.trans hz) x hx
  obtain ⟨zc, hzc⟩ := (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi ((localSteenrod ℚ D.W.S.B).homologyπ (-((n : ℤ) - r)))) D.z_loc
  have h1 := evalLoc_eq_degreeRead D.W zc zb
  have h2 : AgreementParts.evalLoc D.W D.z_loc
      (HomologicalComplex.homologyMap (D.W.lam ≫ alpha (RigidCech.singleK (VA.orientationSections D.O ∅))) ((n : ℤ) - r) ((complex917 D.W.S.B D.W.S.frames).homologyπ ((n : ℤ) - r) zb)) =
      ((chainSign (-(d : ℤ)) : ℤˣ) : ℚ) * c (evalCoord P d (((derivedLimit (nerveSystem ℚ ↥(VFC.zeros s))).iCycles (-(d : ℤ))).hom y)) :=
    (congrArg (fun u => AgreementParts.evalLoc D.W u _) hzc.symm).trans (h1.trans (hdeg zc hzc))
  have h_step2 : D.I'.τ (VA.virtualPushClass A.toGA ℚ D.h'
      (HomologicalComplex.homologyMap D.W.μ ((n : ℤ) - r) ((DR.relativeFiber D.W.res).homologyπ ((n : ℤ) - r) a_rel))) =
      v (nerveCechClass P (VA.orientationComplex D.O A.toGA.boundary) ((n : ℤ) - r) x) := hv_eq
  have h_step3 := hbr a_rel
  rw [← h2]
  rw [← h_step2]
  rw [← h_step3]
  congr 1
  refine hproj_eq.symm.trans ?_
  congr 1
  try congr 1

end Main
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
