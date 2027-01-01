import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchNervePairingParts

/-!
# Flat coordinates and cycle transport for nerve pairing

Connects the local Steenrod coordinates at a flat refinement `P'` to the constant-coefficient
nerve coordinates at `P` via `kappaIso` and the `q = 1` cycle equation.
-/

open CategoryTheory TopologicalSpace
open scoped DirectSum
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual

section FlatCoord

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : HA.CompactModule ℚ X} (S : DualSetup F ℚmod)

theorem cast_eq_xIso {C : CochainComplex (ModuleCat.{0} ℚ) ℤ} {a b : ℤ} (hab : a = b)
    (u : C.X a) :
    cast (congrArg (fun t => (C.X t : Type)) hab) u = (C.XIsoOfEq hab).hom.hom u := by
  subst hab; simp

theorem xIso_d_comm {C : CochainComplex (ModuleCat.{0} ℚ) ℤ} {a b a' b' : ℤ}
    (ha : a = a') (hb : b = b') (u : C.X a) :
    (C.XIsoOfEq hb).hom.hom ((C.d a b).hom u) =
      (C.d a' b').hom ((C.XIsoOfEq ha).hom.hom u) := by
  subst ha; subst hb; simp

theorem xIso_map_comm {C D : CochainComplex (ModuleCat.{0} ℚ) ℤ} (φ : C ⟶ D)
    {a b : ℤ} (hab : a = b) (u : C.X a) :
    (D.XIsoOfEq hab).hom.hom ((φ.f a).hom u) =
      (φ.f b).hom ((C.XIsoOfEq hab).hom.hom u) := by
  subst hab; simp

theorem sectionValue_faceRes (a : F.obj (VA.fullSupport X)) (P' : S.B.Refines)
    (T : Finset (PieceLabel P'.val)) (x : X) (hx : x ∈ (pieceFace P'.val T).1) :
    DR.sectionValue F (pieceFace P'.val T) x hx (faceRes S a P' T) = germAt a x := by
  unfold germAt DR.sectionValue faceRes
  have h := congrArg (fun φ => φ.hom a)
    (F.res_comp ⟨Set.univ, isCompact_univ⟩ (pieceFace P'.val T) (DR.pointK x)
      (Set.subset_univ _) (Set.singleton_subset_iff.mpr hx))
  simpa using h

theorem flat_of_constantOnPieces {a : F.obj (VA.fullSupport X)} {P' : S.B.Refines}
    (hsec : ConstantOnPieces S a P') : Flat S a P' := by
  intro v x y hx hy
  have hv : v.val.Nonempty := AdaptedPartition.vertex_nonempty v hx
  let w : PieceLabel P'.val := ⟨v, hv⟩
  have hxw : x ∈ (pieceFace P'.val {w}).1 := by
    rw [mem_pieceFace]; intro u hu; rw [Finset.mem_singleton] at hu; subst hu; exact hx
  have hyw : y ∈ (pieceFace P'.val {w}).1 := by
    rw [mem_pieceFace]; intro u hu; rw [Finset.mem_singleton] at hu; subst hu; exact hy
  refine coeffAt_eq_of_coord S a (S.B.key P' v) x y (S.B.incl P' v hx) (S.B.incl P' v hy) ?_
  have h := hsec w (S.B.key P' v) x y hxw hyw (S.B.incl P' v hx) (S.B.incl P' v hy)
  rw [sectionValue_faceRes S a P' {w} x hxw, sectionValue_faceRes S a P' {w} y hyw] at h
  exact h

theorem levelIso_coord_apply {a : F.obj (VA.fullSupport X)} (hgen : IsGenerator a)
    (P' : FlatRefines S a) (d : ℕ)
    (u : (transportComplex ℚ (S.B.transport P'.val)).X (-(d : ℤ)))
    (U : nerveFaces P'.val.val d) :
    nerveCoordinates ℚ P'.val.val d (((levelIso S a hgen P').hom.f (-(d : ℤ))).hom u) U =
      valueCoeff S a P'.val (transportMin U) (transportCoef (S.B.transport P'.val) d u U) := by
  classical
  have hstep : ∀ (v : transportGroup ℚ (S.B.transport P'.val) d),
      (LocalModels.constantLevel ℚ (constRef P'.val.val) d
        (transportPush ℚ (trivMap S a P') d v)) U =
      valueCoeff S a P'.val (transportMin U) (v U) := by
    intro v
    induction v using DirectSum.induction_on with
    | H_zero => simp
    | H_basic T m =>
      rw [← DirectSum.lof_eq_of ℚ]
      have hk := transportPush_kept ℚ (trivMap S a P') d 1 T m (Set.injOn_id _)
      rw [one_smul, one_mul] at hk
      have hT : (NerveArrow.identity P'.val.val).imageFace T (Set.injOn_id _) = T := by
        apply Subtype.ext
        unfold NerveArrow.imageFace NerveArrow.imageSet NerveArrow.identity
        simp
      have hc : transportPushCoefficient ℚ (trivMap S a P') T (Set.injOn_id _) m =
          valueCoeff S a P'.val (transportMin T) m := by
        unfold transportPushCoefficient
        rw [LinearMap.comp_apply]
        exact LocalModels.constantEdge ℚ (constRef P'.val.val) _ _ _ _
      rw [hk, hc, map_smul]
      erw [LocalModels.constantLevel_lof ℚ (constRef P'.val.val) d _ _]
      rw [hT, Finsupp.smul_apply, Finsupp.single_apply, DirectSum.lof_eq_of, DirectSum.of_apply]
      by_cases hTU : T = U
      · subst hTU
        letI := nerveOrder P'.val.val
        have hinv : inversions (NerveArrow.identity P'.val.val).vertex T.val = 0 := by
          unfold inversions
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ab _ ⟨h1, h2⟩
          dsimp [NerveArrow.identity] at h2
          exact @lt_asymm _ (nerveOrder P'.val.val).toPreorder _ _ h1 h2
        simp [pullSign, hinv]
      · simp [hTU]
    | H_plus v₁ v₂ hv₁ hv₂ =>
      simp only [map_add, Finsupp.add_apply, DirectSum.add_apply, hv₁, hv₂]
  rw [levelIso_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  cases d with
  | zero =>
    have h1 : ((transportChainMap ℚ (trivMap S a P')).f (-(0 : ℕ) : ℤ)).hom u =
        transportPush ℚ (trivMap S a P') 0 u := by
      change ((transportChainMap ℚ (trivMap S a P')).f 0).hom u = _
      rw [transportChainMap_f_zero]; rfl
    rw [h1]
    exact hstep u
  | succ d =>
    have h1 : ((transportChainMap ℚ (trivMap S a P')).f (-((d + 1 : ℕ) : ℤ))).hom u =
        transportPush ℚ (trivMap S a P') (d + 1) u := by
      change ((transportChainMap ℚ (trivMap S a P')).f (Int.negSucc d)).hom u = _
      rw [transportChainMap_f]; rfl
    rw [h1]
    exact hstep u

private theorem exists_boundary_of_homologyπ_eq {C : CochainComplex (ModuleCat.{0} ℚ) ℤ} {i : ℤ}
    {a b : C.cycles i} (h : (C.homologyπ i).hom a = (C.homologyπ i).hom b) :
    ∃ w : C.X (i - 1), (C.d (i - 1) i).hom w = (C.iCycles i).hom a - (C.iCycles i).hom b := by
  let Ssc := C.sc' (i - 1) i (i + 1)
  have hzero : (C.homologyπ i).hom (a - b) = 0 := by rw [map_sub, h, sub_self]
  have hprev : (ComplexShape.up ℤ).prev i = i - 1 :=
    ComplexShape.prev_eq' (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)
  have hnext : (ComplexShape.up ℤ).next i = i + 1 :=
    ComplexShape.next_eq' (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel i (i + 1) by simp)
  let eC : C.cycles i ≅ Ssc.cycles := C.cyclesIsoSc' (i - 1) i (i + 1) hprev hnext
  let eH : C.homology i ≅ Ssc.homology := C.homologyIsoSc' (i - 1) i (i + 1) hprev hnext
  have hpi : (Ssc.leftHomologyπ).hom (eC.hom.hom (a - b)) = 0 := by
    have hcomm : C.homologyπ i ≫ eH.hom = eC.hom ≫ Ssc.homologyπ := by
      simp [eC, eH, HomologicalComplex.cyclesIsoSc', HomologicalComplex.homologyIsoSc',
        HomologicalComplex.homologyπ]; rfl
    have h1 := congrArg (fun f => f.hom (a - b)) hcomm
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    have h2 : (Ssc.homologyπ).hom (eC.hom.hom (a - b)) = 0 := by rw [← h1, hzero, map_zero]
    have h3 : Ssc.homologyπ ≫ Ssc.leftHomologyIso.inv = Ssc.leftHomologyπ := by
      simp [ShortComplex.homologyπ]
    have h4 := congrArg (fun f => f.hom (eC.hom.hom (a - b))) h3
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h4
    rw [← h4, h2, map_zero]
  have hex : (ShortComplex.mk Ssc.toCycles Ssc.leftHomologyπ
      Ssc.toCycles_comp_leftHomologyπ).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ Ssc.leftHomologyData.hπ
  rw [ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨w, hw⟩ := hex (eC.hom.hom (a - b)) hpi
  refine ⟨w, ?_⟩
  have hi : eC.hom ≫ Ssc.iCycles = C.iCycles i := by
    dsimp [eC, HomologicalComplex.cyclesIsoSc', HomologicalComplex.iCycles]
    rw [ShortComplex.cyclesMap_i]
    simp [HomologicalComplex.natIsoSc']
  have h1 := congrArg (fun f => f.hom (a - b)) hi
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  have h2 := congrArg (fun f => f.hom w) Ssc.toCycles_i
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  change (Ssc.f).hom w = _
  rw [← h2, hw, h1, map_sub]; rfl

theorem eval_localToFlat_eq_constToFlat {a : F.obj (VA.fullSupport X)} (hgen : IsGenerator a)
    (d : ℕ) (P : Pieces X) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (hc : c ∘ₗ nerveBoundary ℚ P d = 0)
    (P' : FlatRefines S a) (hP : P ≤ P'.val.val)
    (z : (localSteenrod ℚ S.B).cycles (-(d : ℤ)))
    (y : (derivedLimit (nerveSystem ℚ X)).cycles (-(d : ℤ)))
    (hyz : ((derivedLimit (nerveSystem ℚ X)).homologyπ (-(d : ℤ))).hom y =
      (kappaIso S a hgen (d : ℤ)).hom.hom
        (((localSteenrod ℚ S.B).homologyπ (-(d : ℤ))).hom z)) :
    let xz := ((localSteenrod ℚ S.B).iCycles (-(d : ℤ))).hom z
    let xy := ((derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ))).hom y
    c (nerveMap ℚ (NerveArrow.refine hP) d
      (nerveCoordinates ℚ P'.val.val d
        (((levelIso S a hgen P').hom.f (-(d : ℤ))).hom
          (((localNerveSystem ℚ S.B).obj P'.val).XIsoOfEq
            (show -(d : ℤ) - ((0 : ℕ) : ℤ) = -(d : ℤ) by simp) |>.hom
              ((limitCoordinates (localNerveSystem ℚ S.B) (-(d : ℤ)) xz) 0
                (OrderHom.const (Fin 1) P'.val)))))) =
      c (nerveMap ℚ (NerveArrow.refine hP) d (evalCoord P'.val.val d xy)) := by
  intro xz xy
  let NF := nerveFlat S a
  let z' : (derivedLimit NF).cycles (-(d : ℤ)) :=
    (HomologicalComplex.cyclesMap (localToFlat S a hgen) (-(d : ℤ))).hom z
  let y' : (derivedLimit NF).cycles (-(d : ℤ)) :=
    (HomologicalComplex.cyclesMap (constToFlat S a) (-(d : ℤ))).hom y
  have hpi : ((derivedLimit NF).homologyπ (-(d : ℤ))).hom z' =
      ((derivedLimit NF).homologyπ (-(d : ℤ))).hom y' := by
    have h1 : ((derivedLimit NF).homologyπ (-(d : ℤ))).hom y' =
        (HomologicalComplex.homologyMap (constToFlat S a) (-(d : ℤ))).hom
          (((derivedLimit (nerveSystem ℚ X)).homologyπ (-(d : ℤ))).hom y) := by
      have := HomologicalComplex.homologyπ_naturality (constToFlat S a) (-(d : ℤ))
      simpa only [y', ModuleCat.hom_comp, LinearMap.comp_apply] using
        (congrArg (fun f => f.hom y) this).symm
    have h2 : ((derivedLimit NF).homologyπ (-(d : ℤ))).hom z' =
        (HomologicalComplex.homologyMap (localToFlat S a hgen) (-(d : ℤ))).hom
          (((localSteenrod ℚ S.B).homologyπ (-(d : ℤ))).hom z) := by
      have := HomologicalComplex.homologyπ_naturality (localToFlat S a hgen) (-(d : ℤ))
      simpa only [z', ModuleCat.hom_comp, LinearMap.comp_apply] using
        (congrArg (fun f => f.hom z) this).symm
    rw [h1, h2, hyz]
    have hkc := kappaIso_hom_comp S a hgen (d : ℤ)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      (congrArg (fun f => f.hom (((localSteenrod ℚ S.B).homologyπ (-(d : ℤ))).hom z)) hkc).symm
  obtain ⟨w, hw⟩ := exists_boundary_of_homologyπ_eq hpi
  have hz'i : ((derivedLimit NF).iCycles (-(d : ℤ))).hom z' =
      ((localToFlat S a hgen).f (-(d : ℤ))).hom xz := by
    have := HomologicalComplex.cyclesMap_i (localToFlat S a hgen) (-(d : ℤ))
    simpa only [z', xz, ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun f => f.hom z) this
  have hy'i : ((derivedLimit NF).iCycles (-(d : ℤ))).hom y' =
      ((constToFlat S a).f (-(d : ℤ))).hom xy := by
    have := HomologicalComplex.cyclesMap_i (constToFlat S a) (-(d : ℤ))
    simpa only [y', xy, ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun f => f.hom y) this
  rw [hz'i, hy'i] at hw
  let σ : Fin 1 →o FlatRefines S a := OrderHom.const (Fin 1) P'
  have hw0 := congrArg (fun f : (derivedLimit NF).X (-(d : ℤ)) => f 0 σ) hw
  dsimp only at hw0
  have hd0 : ((derivedLimit NF).d (-(d : ℤ) - 1) (-(d : ℤ))).hom w 0 σ =
      ((nerveComplex ℚ P'.val.val).d (-(d : ℤ) - 1 - ((0 : ℕ) : ℤ)) (-(d : ℤ) - ((0 : ℕ) : ℤ))).hom
        (w 0 σ) := by
    have hsub : ∀ (k : ℤ) (hk : -(d : ℤ) - 1 + 1 = k),
        ((derivedLimit NF).d (-(d : ℤ) - 1) k).hom w 0 σ =
          ((nerveComplex ℚ P'.val.val).d (-(d : ℤ) - 1 - ((0 : ℕ) : ℤ)) (k - ((0 : ℕ) : ℤ))).hom
            (w 0 σ) := by
      rintro k rfl
      rw [derivedLimit_d_zero]
      simp only [pow_zero, one_smul]
      rw [cast_eq_xIso]
      have hd_cast : ∀ (a b : ℤ) (hab : a + 1 = b) (v : (nerveComplex ℚ P'.val.val).X a),
          ((nerveComplex ℚ P'.val.val).XIsoOfEq hab).hom.hom
            (((nerveComplex ℚ P'.val.val).d a (a + 1)).hom v) =
            ((nerveComplex ℚ P'.val.val).d a b).hom v := by
        rintro a _ rfl v; simp
      exact hd_cast _ _ (by omega) (w 0 σ)
    exact hsub (-(d : ℤ)) (by omega)
  rw [hd0] at hw0
  have hdiff : nerveCoordinates ℚ P'.val.val d
        (((nerveComplex ℚ P'.val.val).XIsoOfEq
          (show -(d : ℤ) - ((0 : ℕ) : ℤ) = -(d : ℤ) by simp)).hom.hom
          ((((localToFlat S a hgen).f (-(d : ℤ))).hom xz -
            ((constToFlat S a).f (-(d : ℤ))).hom xy) 0 σ)) =
      nerveBoundary ℚ P'.val.val d
        (nerveCoordinates ℚ P'.val.val (d + 1)
          (((nerveComplex ℚ P'.val.val).XIsoOfEq
            (show -(d : ℤ) - 1 - ((0 : ℕ) : ℤ) = -((d + 1 : ℕ) : ℤ) by push_cast; omega)).hom.hom
            (w 0 σ))) := by
    rw [← hw0, xIso_d_comm (a' := -((d + 1 : ℕ) : ℤ)) (b' := -(d : ℤ)) (by push_cast; omega) (by simp)]
    exact nerveCoordinates_d ℚ P'.val.val d _
  have hzero : c (nerveMap ℚ (NerveArrow.refine hP) d
      (nerveCoordinates ℚ P'.val.val d
        (((nerveComplex ℚ P'.val.val).XIsoOfEq
          (show -(d : ℤ) - ((0 : ℕ) : ℤ) = -(d : ℤ) by simp)).hom.hom
          ((((localToFlat S a hgen).f (-(d : ℤ))).hom xz -
            ((constToFlat S a).f (-(d : ℤ))).hom xy) 0 σ)))) = 0 := by
    rw [hdiff, ← nerveMap_boundary]
    exact LinearMap.congr_fun hc _
  have hsub_apply : ((((localToFlat S a hgen).f (-(d : ℤ))).hom xz -
        ((constToFlat S a).f (-(d : ℤ))).hom xy) 0 σ) =
      (((localToFlat S a hgen).f (-(d : ℤ))).hom xz 0 σ) -
        (((constToFlat S a).f (-(d : ℤ))).hom xy 0 σ) := rfl
  rw [hsub_apply, map_sub, map_sub, map_sub, map_sub, sub_eq_zero] at hzero
  have hnat_iso : ((nerveComplex ℚ P'.val.val).XIsoOfEq
        (show -(d : ℤ) - ((0 : ℕ) : ℤ) = -(d : ℤ) by simp)).hom.hom
        (((localToFlat S a hgen).f (-(d : ℤ))).hom xz 0 σ) =
      (((levelIso S a hgen P').hom.f (-(d : ℤ))).hom
        (((localNerveSystem ℚ S.B).obj P'.val).XIsoOfEq
          (show -(d : ℤ) - ((0 : ℕ) : ℤ) = -(d : ℤ) by simp) |>.hom
            ((limitCoordinates (localNerveSystem ℚ S.B) (-(d : ℤ)) xz) 0
              (OrderHom.const (Fin 1) P'.val)))) :=
    xIso_map_comm (levelIso S a hgen P').hom (by simp) (xz 0 (OrderHom.const (Fin 1) P'.val))
  rw [hnat_iso] at hzero
  exact hzero

end FlatCoord

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual
end
