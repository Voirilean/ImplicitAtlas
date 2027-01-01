import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchNervePairingParts

/-!
# Cocycle property of `bChain`

Proves that for a nerve cocycle `c` on `P`, a global section `a` constant in the frames on a
refinement `P'` of `P`, the (A.9.17) cochain `bChain S a d P c P' hP hsec` is closed in
`complex917 S.B S.frames`.
-/

open CategoryTheory TopologicalSpace
open scoped DirectSum
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual

section Closed

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : HA.CompactModule ℚ X} (S : DualSetup F ℚmod)

private theorem sections_subsingleton_of_empty (P' : S.B.Refines)
    (U : Finset (PieceLabel P'.val)) (hUne : U.Nonempty)
    (hEmpty : ¬ ∃ x : X, x ∈ (pieceFace P'.val U).1) :
    Subsingleton ↥(S.frames.sections (pieceFace P'.val U)) := by
  obtain ⟨v, _⟩ := hUne
  have hsub : (pieceFace P'.val U).1 ⊆ closure (S.B.key P' v.vertex).val := by
    intro x hx
    exact (hEmpty ⟨x, hx⟩).elim
  haveI : IsEmpty ↥(pieceFace P'.val U).1 := ⟨fun x => hEmpty ⟨x.val, x.property⟩⟩
  let e := (S.frames (S.B.key P' v.vertex)).coord (pieceFace P'.val U) hsub
  haveI : Subsingleton
      (LocallyConstant ↥(pieceFace P'.val U).1 (Fin (S.frames (S.B.key P' v.vertex)).rank → ℚ)) :=
    ⟨fun f g => LocallyConstant.ext (fun x => isEmptyElim x)⟩
  haveI : Subsingleton ↥(F.obj (pieceFace P'.val U)) :=
    e.toEquiv.subsingleton
  exact inferInstance

private theorem faceRes_res_eq (a : F.obj (VA.fullSupport X)) (P' : S.B.Refines)
    (hsec : ConstantOnPieces S a P')
    {U V : Finset (PieceLabel P'.val)} (hUV : U ⊆ V) (hU : U.Nonempty) (hV : V.Nonempty) :
    S.frames.res (pieceFace P'.val U) (pieceFace P'.val V) (pieceFace_mono P'.val U V hUV)
        ⟨faceRes S a P' U, faceRes_mem S hsec U hU⟩ =
      ⟨faceRes S a P' V, faceRes_mem S hsec V hV⟩ := by
  apply Subtype.ext
  change (F.res (pieceFace P'.val U) (pieceFace P'.val V) (pieceFace_mono P'.val U V hUV)).hom
      ((F.res ⟨Set.univ, isCompact_univ⟩ (pieceFace P'.val U) (Set.subset_univ _)).hom a) =
    (F.res ⟨Set.univ, isCompact_univ⟩ (pieceFace P'.val V) (Set.subset_univ _)).hom a
  rw [← ModuleCat.comp_apply, F.res_comp]

open Classical in
private theorem faceSign_pieceLabel_eq (P' : Pieces X)
    (U : Finset (PieceLabel P')) (v : PieceLabel P') :
    letI := nerveOrder P'
    faceSign ℚ U v = faceSign ℚ (U.image PieceLabel.vertex) v.vertex := by
  letI := nerveOrder P'
  unfold faceSign
  congr 1
  rw [Finset.filter_image, Finset.card_image_of_injective _ PieceLabel.vertex_injective]
  rfl

open Classical in
private theorem nerveFace_erase_eq (P' : Pieces X) {d : ℕ}
    (U : {U : Finset (PieceLabel P') // U.card = d + 1 + 1})
    (x : X) (hx : x ∈ (pieceFace P' U.val).1)
    (v : ↥U.val) (y : X) (hy : y ∈ (pieceFace P' (U.val.erase v.val)).1) :
    nerveFace P' ⟨U.val.erase v.val, by rw [Finset.card_erase_of_mem v.property, U.property]; rfl⟩ y hy =
      nerveDelete (nerveFace P' U x hx)
        ⟨v.val.vertex, by
          simp only [nerveFace, Finset.mem_image]
          exact ⟨v.val, v.property, rfl⟩⟩ := by
  apply Subtype.ext
  ext w
  simp only [nerveFace, nerveDelete, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨u, ⟨hne, hu⟩, rfl⟩
    exact ⟨fun heq => hne (PieceLabel.vertex_injective heq), ⟨u, hu, rfl⟩⟩
  · rintro ⟨hne, ⟨u, hu, rfl⟩⟩
    exact ⟨u, ⟨fun heq => hne (congrArg PieceLabel.vertex heq), hu⟩, rfl⟩

private theorem sum_faceSign_faceValue_eq_zero (P : Pieces X) (P' : S.B.Refines)
    (hP : P ≤ P'.val) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (hc : c ∘ₗ nerveBoundary ℚ P d = 0)
    (U : {U : Finset (PieceLabel P'.val) // U.card = d + 1 + 1})
    (x : X) (hx : x ∈ (pieceFace P'.val U.val).1) :
    ∑ v : ↥U.val,
        faceSign ℚ U.val v.val *
          faceValue S P P' hP d c
            ⟨U.val.erase v.val, by rw [Finset.card_erase_of_mem v.property, U.property]; rfl⟩ = 0 := by
  letI := nerveOrder P'.val
  let SU : nerveFaces P'.val (d + 1) := nerveFace P'.val U x hx
  have hterm : ∀ v : ↥U.val,
      faceSign ℚ U.val v.val *
        faceValue S P P' hP d c
          ⟨U.val.erase v.val, by rw [Finset.card_erase_of_mem v.property, U.property]; rfl⟩ =
      c (nerveMap ℚ (NerveArrow.refine hP) d
        (Finsupp.single (nerveDelete SU ⟨v.val.vertex, Finset.mem_image_of_mem _ v.property⟩)
          (faceSign ℚ SU.val v.val.vertex))) := by
    intro v
    have hvx : ∃ y : X, y ∈ (pieceFace P'.val (U.val.erase v.val)).1 :=
      ⟨x, pieceFace_mono P'.val (U.val.erase v.val) U.val (Finset.erase_subset _ _) hx⟩
    unfold faceValue
    rw [dif_pos hvx]
    rw [nerveFace_erase_eq P'.val U x hx v hvx.choose hvx.choose_spec]
    have hsign : faceSign ℚ U.val v.val = faceSign ℚ SU.val v.val.vertex := by
      rw [faceSign_pieceLabel_eq P'.val U.val v.val]
      congr 1; ext w; simp [SU, nerveFace]
    rw [hsign]
    have hs : Finsupp.single (nerveDelete SU ⟨v.val.vertex, Finset.mem_image_of_mem _ v.property⟩)
          (faceSign ℚ SU.val v.val.vertex) =
        faceSign ℚ SU.val v.val.vertex •
          Finsupp.single (nerveDelete SU ⟨v.val.vertex, Finset.mem_image_of_mem _ v.property⟩) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, smul_eq_mul]
  simp_rw [hterm]
  rw [← map_sum, ← map_sum]
  have hsum : (∑ v : ↥U.val,
        Finsupp.single (nerveDelete SU ⟨v.val.vertex, Finset.mem_image_of_mem _ v.property⟩)
          (faceSign ℚ SU.val v.val.vertex)) =
      nerveBoundary ℚ P'.val d (Finsupp.single SU 1) := by
    rw [nerveBoundary, Finsupp.linearCombination_single, one_smul]
    refine (Fintype.sum_equiv
      (Equiv.ofBijective
        (fun v : ↥U.val => (⟨v.val.vertex, Finset.mem_image_of_mem _ v.property⟩ : ↥SU.val))
        ⟨fun v w h => Subtype.ext (PieceLabel.vertex_injective (congrArg Subtype.val h)),
         fun w => by
           obtain ⟨u, hu, he⟩ := Finset.mem_image.mp w.property
           exact ⟨⟨u, hu⟩, Subtype.ext he⟩⟩) _ _ (fun _ => rfl))
  rw [hsum, ← nerveMap_boundary ℚ (NerveArrow.refine hP) d (Finsupp.single SU 1)]
  exact LinearMap.congr_fun hc _

private theorem single_d_zero {M : ModuleCat.{0} ℚ} {i j : ℤ} (hj : j ≠ 0)
    (x : ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj M).X i) :
    ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj M).d i j x = 0 := by
  haveI : Subsingleton
      ↥(((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj M).X j) := by
    have hz : Limits.IsZero
        (((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj M).X j) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ hj
    exact ⟨fun u v => by
      have hu : u = 0 := by
        have h1 := congrArg (fun f => f.hom (1 : ℚ))
          (hz.eq_of_tgt (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ u)) 0)
        change (1 : ℚ) • u = 0 at h1
        rwa [one_smul] at h1
      have hv : v = 0 := by
        have h1 := congrArg (fun f => f.hom (1 : ℚ))
          (hz.eq_of_tgt (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ v)) 0)
        change (1 : ℚ) • v = 0 at h1
        rwa [one_smul] at h1
      rw [hu, hv]⟩
  exact Subsingleton.elim _ _

private theorem single_map_inv_apply {M N : ModuleCat.{0} ℚ} (f : M ⟶ N)
    {i : ℤ} (hi : i = 0) (x : M) :
    (((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map f).f i).hom
      ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M i hi).inv.hom x) =
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 N i hi).inv.hom (f.hom x) := by
  subst hi
  rfl

private def xCol917 (a : F.obj (VA.fullSupport X)) (d : ℕ) (P : Pieces X)
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (P' : S.B.Refines) (hP : P ≤ P'.val) (hsec : ConstantOnPieces S a P') :
    (partSys (RigidCech.singleK S.frames.Fpre) P'.val).Column d
      (- -(d : ℤ) + ((0 : ℕ) : ℤ) - (d : ℤ)) := fun T =>
  (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
    (S.frames.Fpre.obj (pieceFace P'.val T.val)) (- -(d : ℤ) + ((0 : ℕ) : ℤ) - (d : ℤ))
    (by omega)).inv
    (faceValue S P P' hP d c T •
      ⟨faceRes S a P' T.val,
        faceRes_mem S hsec T.val (Finset.card_pos.mp (by rw [T.property]; omega))⟩)

private theorem cechD_xCol_eq_zero (a : F.obj (VA.fullSupport X)) (d : ℕ) (P : Pieces X)
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (hc : c ∘ₗ nerveBoundary ℚ P d = 0)
    (P' : S.B.Refines) (hP : P ≤ P'.val) (hsec : ConstantOnPieces S a P') :
    (partSys (RigidCech.singleK S.frames.Fpre) P'.val).cechD (- -(d : ℤ) + ((0 : ℕ) : ℤ))
      (DirectSum.lof ℚ ℕ
        (fun k : ℕ => (partSys (RigidCech.singleK S.frames.Fpre) P'.val).Column k
          (- -(d : ℤ) + ((0 : ℕ) : ℤ) - (k : ℤ)))
        d (xCol917 S a d P c P' hP hsec)) = 0 := by
  let A := partSys (RigidCech.singleK S.frames.Fpre) P'.val
  let m : ℤ := - -(d : ℤ)
  let xCol : A.Column d (m + ((0 : ℕ) : ℤ) - (d : ℤ)) := xCol917 S a d P c P' hP hsec
  change A.cechD (m + ((0 : ℕ) : ℤ))
    (DirectSum.lof ℚ ℕ (fun k : ℕ => A.Column k (m + ((0 : ℕ) : ℤ) - (k : ℤ))) d xCol) = 0
  rw [A.cechD_lof]
  have hv : A.vertical d (m + ((0 : ℕ) : ℤ) - (d : ℤ)) (m + ((0 : ℕ) : ℤ) + 1 - (d : ℤ)) xCol = 0 := by
    funext T
    rw [FaceSystem.vertical_apply, Pi.zero_apply]
    dsimp only [A, partSys, RigidCech.singleK, faceSys]
    rw [single_d_zero (by dsimp [m]; omega), smul_zero]
  have hh : A.hStep d
      (show m + ((0 : ℕ) : ℤ) - (d : ℤ) = m + ((0 : ℕ) : ℤ) + 1 - ((d + 1 : ℕ) : ℤ) by omega)
      xCol = 0 := by
    have hcast : ∀ (i j : ℤ) (e : i = j) (x : A.Column d i),
        A.horizontal d i x = 0 → A.hStep d e x = 0 := by
      rintro i _ rfl x hx
      exact hx
    apply hcast _ _ _ xCol
    funext U
    rw [FaceSystem.horizontal_apply, Pi.zero_apply]
    by_cases hU : ∃ x : X, x ∈ (pieceFace P'.val U.val).1
    · obtain ⟨x, hx⟩ := hU
      have hUne : U.val.Nonempty := Finset.card_pos.mp (by rw [U.property]; omega)
      have hterm : ∀ v : ↥U.val,
          ((-1 : ℚ) ^ (U.val.filter (fun b => b < v.val)).card) •
            (A.map (U.val.erase v.val) U.val (Finset.erase_subset _ _)).f
              (m + ((0 : ℕ) : ℤ) - (d : ℤ))
              (xCol ⟨U.val.erase v.val, by
                rw [Finset.card_erase_of_mem v.property, U.property]; rfl⟩) =
          (faceSign ℚ U.val v.val * faceValue S P P' hP d c
            ⟨U.val.erase v.val, by
              rw [Finset.card_erase_of_mem v.property, U.property]; rfl⟩) •
            (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
              (S.frames.Fpre.obj (pieceFace P'.val U.val)) (m + ((0 : ℕ) : ℤ) - (d : ℤ))
              (by dsimp [m]; omega)).inv
              ⟨faceRes S a P' U.val, faceRes_mem S hsec U.val hUne⟩ := by
        intro v
        have hve : (U.val.erase v.val).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem v.property, U.property]; omega)
        have hnat : (A.map (U.val.erase v.val) U.val (Finset.erase_subset _ _)).f
              (m + ((0 : ℕ) : ℤ) - (d : ℤ))
              ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
                (S.frames.Fpre.obj (pieceFace P'.val (U.val.erase v.val)))
                (m + ((0 : ℕ) : ℤ) - (d : ℤ)) (by dsimp [m]; omega)).inv
                (faceValue S P P' hP d c
                  ⟨U.val.erase v.val, by
                    rw [Finset.card_erase_of_mem v.property, U.property]; rfl⟩ •
                  ⟨faceRes S a P' (U.val.erase v.val), faceRes_mem S hsec _ hve⟩)) =
            (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
              (S.frames.Fpre.obj (pieceFace P'.val U.val))
              (m + ((0 : ℕ) : ℤ) - (d : ℤ)) (by dsimp [m]; omega)).inv
              ((S.frames.Fpre.res (pieceFace P'.val (U.val.erase v.val)) (pieceFace P'.val U.val)
                (pieceFace_mono P'.val _ _ (Finset.erase_subset _ _))).hom
                (faceValue S P P' hP d c
                  ⟨U.val.erase v.val, by
                    rw [Finset.card_erase_of_mem v.property, U.property]; rfl⟩ •
                  ⟨faceRes S a P' (U.val.erase v.val), faceRes_mem S hsec _ hve⟩)) := by
          dsimp only [A, partSys, RigidCech.singleK]
          exact single_map_inv_apply
            (S.frames.Fpre.res (pieceFace P'.val (U.val.erase v.val)) (pieceFace P'.val U.val)
              (pieceFace_mono P'.val _ _ (Finset.erase_subset _ _)))
            (by dsimp [m]; omega) _
        dsimp only [xCol, xCol917]
        rw [hnat, map_smul]
        erw [faceRes_res_eq S a P' hsec (Finset.erase_subset _ _) hve hUne]
        rw [map_smul, smul_smul]
        rfl
      simp_rw [hterm]
      rw [← Finset.sum_smul, sum_faceSign_faceValue_eq_zero S P P' hP d c hc U x hx, zero_smul]
    · have hUne : U.val.Nonempty := Finset.card_pos.mp (by rw [U.property]; omega)
      haveI : Subsingleton (S.frames.Fpre.obj (pieceFace P'.val U.val)) :=
        sections_subsingleton_of_empty S P' U.val hUne hU
      haveI : Subsingleton ↥((A.obj U.val).X (m + ((0 : ℕ) : ℤ) - (d : ℤ))) :=
        ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          (S.frames.Fpre.obj (pieceFace P'.val U.val)) (m + ((0 : ℕ) : ℤ) - (d : ℤ))
          (by dsimp [m]; omega)).toLinearEquiv).toEquiv.subsingleton
      exact Subsingleton.elim _ _
  rw [hh, hv, map_zero, map_zero, add_zero]

private theorem bRaw_eq_tinj (a : F.obj (VA.fullSupport X)) (d : ℕ) (P : Pieces X)
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (P' : S.B.Refines) (hP : P ≤ P'.val) (hsec : ConstantOnPieces S a P') :
    bRaw S a d P c P' hP hsec =
      Hocolim.tinj (frameSystem S.B S.frames) (- -(d : ℤ)) 0
        (Hocolim.inj (frameSystem S.B S.frames) 0 (- -(d : ℤ) + ((0 : ℕ) : ℤ))
          (OrderHom.const (Fin 1) P')
          (DirectSum.lof ℚ ℕ
            (fun k : ℕ => (partSys (RigidCech.singleK S.frames.Fpre) P'.val).Column k
              (- -(d : ℤ) + ((0 : ℕ) : ℤ) - (k : ℤ)))
            d (xCol917 S a d P c P' hP hsec))) := by
  let D := frameSystem S.B S.frames
  let A := partSys (RigidCech.singleK S.frames.Fpre) P'.val
  let m : ℤ := - -(d : ℤ)
  let σ : Fin 1 →o S.B.Refines := OrderHom.const (Fin 1) P'
  letI : Fintype (PieceLabel P'.val) := Fintype.ofFinite _
  unfold bRaw gen917
  rw [← map_sum (Hocolim.tinj D m 0),
    ← map_sum (Hocolim.inj D 0 (m + ((0 : ℕ) : ℤ)) σ)]
  congr 2
  change (∑ T : {T : Finset (PieceLabel P'.val) // T.card = d + 1},
      DirectSum.lof ℚ ℕ (fun k : ℕ => A.Column k (m + ((0 : ℕ) : ℤ) - (k : ℤ))) d
        (Pi.single T (xCol917 S a d P c P' hP hsec T))) =
    DirectSum.lof ℚ ℕ (fun k : ℕ => A.Column k (m + ((0 : ℕ) : ℤ) - (k : ℤ))) d
      (xCol917 S a d P c P' hP hsec)
  rw [← map_sum (DirectSum.lof ℚ ℕ
    (fun k : ℕ => A.Column k (m + ((0 : ℕ) : ℤ) - (k : ℤ))) d)]
  congr 1
  funext T
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

private theorem xIso_d_zero (C : CochainComplex (ModuleCat.{0} ℚ) ℤ)
    {m n : ℤ} (hm : m = n) (x : C.X m) (hx : (C.d m (m + 1)) x = 0) :
    (C.d n (n + 1)) ((C.XIsoOfEq hm).hom x) = 0 := by
  subst hm; simpa using hx

private theorem hocolim_d_tinj_zero {ι : Type} [Preorder ι]
    (D : ι ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ) (m : ℤ) (σ : Fin 1 →o ι)
    (y : (D.obj (σ 0)).X (m + ((0 : ℕ) : ℤ)))
    (hy : ((D.obj (σ 0)).d (m + ((0 : ℕ) : ℤ)) (m + 1 + ((0 : ℕ) : ℤ))) y = 0) :
    ((Hocolim.hocolim D).d m (m + 1))
      (Hocolim.tinj D m 0 (Hocolim.inj D 0 (m + ((0 : ℕ) : ℤ)) σ y)) = 0 := by
  rw [Hocolim.hocolim_d]
  change Hocolim.hoD D m (Hocolim.tinj D m 0 (Hocolim.inj D 0 (m + ((0 : ℕ) : ℤ)) σ y)) = 0
  rw [Hocolim.hoD_tinj, Hocolim.dOn_zero, Hocolim.internal_inj, pow_zero, one_smul,
    hy, map_zero, map_zero]

private theorem cochain_d_zero_of_eq (C : CochainComplex (ModuleCat.{0} ℚ) ℤ)
    {m j : ℤ} (hj : m + 1 = j) (y : C.X m) (hy : (C.d m (m + 1)) y = 0) :
    (C.d m j) y = 0 := by
  subst hj; exact hy

set_option maxHeartbeats 800000 in
/-- `bChain` is a cocycle in `complex917 S.B S.frames`. -/
theorem bChain_closed (a : F.obj (VA.fullSupport X)) (d : ℕ) (P : Pieces X)
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (hc : c ∘ₗ nerveBoundary ℚ P d = 0)
    (P' : S.B.Refines) (hP : P ≤ P'.val) (hsec : ConstantOnPieces S a P') :
    (complex917 S.B S.frames).d (d : ℤ) ((d : ℤ) + 1) (bChain S a d P c P' hP hsec) = 0 := by
  have hb : bChain S a d P c P' hP hsec =
      ((Hocolim.hocolim (frameSystem S.B S.frames)).XIsoOfEq (neg_neg (d : ℤ))).hom
        (bRaw S a d P c P' hP hsec) := rfl
  rw [hb]
  have h2 : ((Hocolim.hocolim (frameSystem S.B S.frames)).d (- -(d : ℤ)) (- -(d : ℤ) + 1))
      (bRaw S a d P c P' hP hsec) = 0 :=
    (congrArg ((Hocolim.hocolim (frameSystem S.B S.frames)).d (- -(d : ℤ)) (- -(d : ℤ) + 1))
      (bRaw_eq_tinj S a d P c P' hP hsec)).trans <|
    hocolim_d_tinj_zero (frameSystem S.B S.frames) (- -(d : ℤ))
      (OrderHom.const (Fin 1) P') _ <|
    cochain_d_zero_of_eq ((partSys (RigidCech.singleK S.frames.Fpre) P'.val).total) (by omega) _ <| by
      rw [(partSys (RigidCech.singleK S.frames.Fpre) P'.val).total_d]
      exact cechD_xCol_eq_zero S a d P c hc P' hP hsec
  exact xIso_d_zero (Hocolim.hocolim (frameSystem S.B S.frames)) (neg_neg (d : ℤ))
    (bRaw S a d P c P' hP hsec) h2

end Closed

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual
end
