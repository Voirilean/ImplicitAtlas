import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchNervePairingParts
import ImplicitAtlas.Impl.Full.DR.CompactDual.Beta

/-!
# Signed pullbacks from rigid Čech cochains to compact Čech cochains

A compact cover `C` refines a rigid cover `V` through labels `f` when `Cⱼ ⊆ closure (V (f j))`.
Such data give a cochain map from the total complex of the rigid Čech system of `V` to the compact
Čech total complex of `C`.  This file records its compatibility with refinements of compact
covers, refinements of rigid covers, coefficient maps and augmentations.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (F G : HA.KComplex ℚ X) {m mE : ℕ} (C : CompactCover X m) (E : CompactCover X mE)

/-- A morphism of face systems acts column by column. -/
theorem homTotal_apply {I : Type} [LinearOrder I] {A B : FaceSystem ℚ I}
    (u : FaceSystem.Hom A B) (q : ℤ) (w : A.Cochains q) (p : ℕ) :
    u.totalMap q w p = u.column p (q - (p : ℤ)) (w p) := by
  induction w using DirectSum.induction_on with
  | H_zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | H_basic p' x =>
    rw [← DirectSum.lof_eq_of ℚ, FaceSystem.Hom.totalMap_lof]
    by_cases h : p' = p
    · subst h
      rw [DirectSum.lof_apply, DirectSum.lof_apply]
    · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_apply, DirectSum.of_apply,
        dif_neg h, dif_neg h, map_zero]
  | H_plus x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add]

/-- The face system `S ↦ F(⋂_{i∈S} Cᵢ)` of a compact cover. -/
def covFaces : FaceSystem ℚ (Fin m) :=
  faceSys F C.overlap (fun _ _ h => C.overlap_antitone h)

/-- The components of a direct-sum cochain of a compact cover. -/
def toCq (q : ℤ) : (covFaces F C).Cochains q →ₗ[ℚ] HA.CompactCech.CechGraded C F q where
  toFun w p := w p
  map_add' x y := funext fun p => DirectSum.add_apply x y p
  map_smul' c x := funext fun p => DFinsupp.smul_apply c x p

theorem toCq_lof_same (q : ℤ) (p : ℕ) (x : (covFaces F C).Column p (q - (p : ℤ))) :
    toCq F C q (DirectSum.lof ℚ ℕ (fun p : ℕ => (covFaces F C).Column p (q - (p : ℤ))) p x) p =
      x := by
  change (DirectSum.lof ℚ ℕ (fun p : ℕ => (covFaces F C).Column p (q - (p : ℤ))) p x) p = x
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]

theorem toCq_lof_ne (q : ℤ) {p p' : ℕ} (h : p ≠ p')
    (x : (covFaces F C).Column p (q - (p : ℤ))) :
    toCq F C q (DirectSum.lof ℚ ℕ (fun p : ℕ => (covFaces F C).Column p (q - (p : ℤ))) p x) p' =
      0 := by
  change (DirectSum.lof ℚ ℕ (fun p : ℕ => (covFaces F C).Column p (q - (p : ℤ))) p x) p' = 0
  rw [DirectSum.lof_eq_of, DirectSum.of_apply, dif_neg h]

theorem cast_col_zero (p : ℕ) {i j : ℤ} (e : i = j) :
    cast (congrArg (HA.CompactCech.CechColumn C F p) e)
      (0 : HA.CompactCech.CechColumn C F p i) = 0 := by
  subst e
  rfl

/-- Components of a compact cochain at equal finsets agree after restriction. -/
theorem res_component {p : ℕ} {i : ℤ} (x : HA.CompactCech.CechColumn C F p i) (K : KSet X)
    {U W : Finset (Fin m)} (hUW : U = W) (eU : U.card = p + 1) (eW : W.card = p + 1)
    (hU : K.1 ⊆ (C.overlap U).1) (hW : K.1 ⊆ (C.overlap W).1) :
    (F.res (C.overlap U) K hU).f i (x ⟨U, eU⟩) =
      (F.res (C.overlap W) K hW).f i (x ⟨W, eW⟩) := by
  subst hUW
  rfl

theorem horizontal_eq (p : ℕ) (i : ℤ) (x : HA.CompactCech.CechColumn C F p i) :
    (covFaces F C).horizontal p i x = HA.CompactCech.cechHorizontal C F p i x := by
  funext T
  rw [FaceSystem.horizontal_apply]
  simp only [HA.CompactCech.cechHorizontal, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact res_component F C x _ (by ext; simp only [Finset.mem_erase]) _ _ _ _

theorem toCq_d (q : ℤ) (w : (covFaces F C).Cochains q) :
    HA.CompactCech.cechD C F q (toCq F C q w) =
      toCq F C (q + 1) ((covFaces F C).cechD q w) := by
  induction w using DirectSum.induction_on with
  | H_zero =>
    rw [(toCq F C q).map_zero, (HA.CompactCech.cechD C F q).map_zero,
      ((covFaces F C).cechD q).map_zero, (toCq F C (q + 1)).map_zero]
  | H_plus x y hx hy =>
    rw [(toCq F C q).map_add, (HA.CompactCech.cechD C F q).map_add,
      ((covFaces F C).cechD q).map_add, (toCq F C (q + 1)).map_add, hx, hy]
  | H_basic p x =>
    rw [← DirectSum.lof_eq_of ℚ, FaceSystem.cechD_lof, map_add]
    funext p'
    rw [Pi.add_apply]
    cases p' with
    | zero =>
      funext T
      rw [HA.CompactCech.cechD_zero, Pi.add_apply,
        toCq_lof_ne F C (q + 1) (Nat.succ_ne_zero p), Pi.zero_apply]
      refine Eq.trans ?_ (zero_add _).symm
      by_cases hp : p = 0
      · subst hp
        rw [toCq_lof_same, toCq_lof_same, FaceSystem.vertical_apply, pow_zero, one_smul]
        rfl
      · rw [toCq_lof_ne F C q hp, toCq_lof_ne F C (q + 1) hp, Pi.zero_apply, Pi.zero_apply,
          map_zero]
    | succ n =>
      rw [HA.CompactCech.cechD_succ]
      by_cases h1 : p = n
      · subst h1
        rw [toCq_lof_same, toCq_lof_same, toCq_lof_ne F C q (Nat.ne_of_lt (Nat.lt_succ_self p)),
          toCq_lof_ne F C (q + 1) (Nat.ne_of_lt (Nat.lt_succ_self p)),
          FaceSystem.hStep_apply, horizontal_eq]
        have h0 : (fun T : {T : Finset (Fin m) // T.card = p + 1 + 1} =>
            ((-1 : ℚ) ^ (p + 1)) • (F.obj (C.overlap T.val)).d (q - ((p + 1 : ℕ) : ℤ))
              (q + 1 - ((p + 1 : ℕ) : ℤ))
              ((0 : HA.CompactCech.CechColumn C F (p + 1) (q - ((p + 1 : ℕ) : ℤ))) T)) = 0 := by
          funext T
          rw [Pi.zero_apply, map_zero, smul_zero, Pi.zero_apply]
        rw [h0]
      by_cases h2 : p = n + 1
      · subst h2
        rw [toCq_lof_ne F C q (Nat.ne_of_gt (Nat.lt_succ_self n)), toCq_lof_same,
          toCq_lof_ne F C (q + 1) (Nat.ne_of_gt (Nat.lt_succ_self (n + 1))), toCq_lof_same,
          map_zero, cast_col_zero F C (n + 1)
            (show q - (n : ℤ) = q + 1 - ((n + 1 : ℕ) : ℤ) by omega)]
        rfl
      · rw [toCq_lof_ne F C q h1, toCq_lof_ne F C q h2,
          toCq_lof_ne F C (q + 1) (show p + 1 ≠ n + 1 by omega), toCq_lof_ne F C (q + 1) h2,
          map_zero, cast_col_zero F C (n + 1)
            (show q - (n : ℤ) = q + 1 - ((n + 1 : ℕ) : ℤ) by omega), add_zero, zero_add]
        funext T
        rw [Pi.zero_apply, map_zero, smul_zero, Pi.zero_apply]

/-- The comparison from the direct-sum complex of a compact cover to `compactTotal`. -/
def toC : (covFaces F C).total ⟶ HA.CompactCech.compactTotal C F where
  f q := ModuleCat.ofHom (toCq F C q)
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [FaceSystem.total_d, HA.CompactCech.cechTotal_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact toCq_d F C i w

/-- Restriction data of a refinement of compact covers. -/
def refineDatum (g : Fin m → Fin mE) (h : E.Refines C g) :
    PullDatum g (covFaces F C) (covFaces F E) :=
  faceDatum F E.overlap (fun _ _ h => E.overlap_antitone h) C.overlap
    (fun _ _ h => C.overlap_antitone h) g (fun S => by convert E.refinement_subset C g h S)

/-- `toC` followed by a refinement is the signed pullback followed by `toC`. -/
theorem toC_refine (g : Fin m → Fin mE) (h : E.Refines C g) :
    toC F E ≫ HA.CompactCech.cechRefine E C g h F =
      (refineDatum F C E g h).pullback ≫ toC F C := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  funext p T
  have hp := ImplicitAtlas.Full.DR.CompactDual.Beta.pullbackMap_apply (refineDatum F C E g h) q w p
  refine (HA.CompactCech.cechRefine_apply E C g h F q (toCq F E q w) p T).trans ?_
  refine Eq.trans ?_ (congrFun hp T).symm
  rw [PullDatum.column_apply]
  have hs : HA.CompactCech.refineSign ℚ g T.val = ((pullSign g T.val : ℤ) : ℚ) := by
    simp [HA.CompactCech.refineSign, pullSign, inversions]
  by_cases e : (Finset.image g T.val).card = p + 1
  · refine Eq.trans (dif_pos ?h1) (Eq.trans ?_ (Eq.symm (dif_pos ?h2)))
    case h1 => convert e
    case h2 => convert e
    rw [hs, Int.cast_smul_eq_zsmul]
    congr 1
    exact res_component F E _ _ (by ext; simp only [Finset.mem_image]) _ _ _ _
  · refine Eq.trans (dif_neg ?h3) (Eq.symm (dif_neg ?h4))
    case h3 => exact fun h' => e (by convert h')
    case h4 => exact fun h' => e (by convert h')

section Pull
variable (V : RigidCover X) (f : Fin m → RigidIndex X)

theorem overlap_sub_rigid (h : ∀ j, (C.piece j).1 ⊆ closure (V.U (f j)))
    (S : Finset (Fin m)) : (C.overlap S).1 ⊆ (rigidFaces V (S.image f)).1 := by
  intro x hx i hi
  simp only [Finset.mem_image] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  exact h j (hx j hj)

/-- Restriction data from the rigid cover `V` to the compact cover `C` along `f`. -/
def pullDatum (h : ∀ j, (C.piece j).1 ⊆ closure (V.U (f j))) :
    PullDatum f (covFaces F C) (RigidCech.kSystem F V) :=
  faceDatum F (rigidFaces V) (rigidFaces_antitone V) C.overlap
    (fun _ _ h => C.overlap_antitone h) f (overlap_sub_rigid C V f h)

/-- The signed pullback from the rigid cover `V` to the compact cover `C` along `f`. -/
def pull (h : ∀ j, (C.piece j).1 ⊆ closure (V.U (f j))) :
    (RigidCech.kSystem F V).total ⟶ (covFaces F C).total :=
  (pullDatum F C V f h).pullback

/-- `pull` into the compact Čech total complex. -/
def pullC (h : ∀ j, (C.piece j).1 ⊆ closure (V.U (f j))) :
    (RigidCech.kSystem F V).total ⟶ HA.CompactCech.compactTotal C F :=
  pull F C V f h ≫ toC F C

theorem pull_apply (h : ∀ j, (C.piece j).1 ⊆ closure (V.U (f j))) (q : ℤ)
    (w : (RigidCech.kSystem F V).Cochains q) (p : ℕ)
    (T : {T : Finset (Fin m) // T.card = p + 1}) :
    (pullDatum F C V f h).pullbackMap q w p T =
      if e : (T.val.image f).card = p + 1 then
        pullSign f T.val • (F.res (rigidFace V (T.val.image f : Finset (RigidIndex X)))
          (C.overlap T.val)
          (overlap_sub_rigid C V f h T.val)).f (q - (p : ℤ)) (w p ⟨T.val.image f, e⟩)
      else 0 := by
  have hp := ImplicitAtlas.Full.DR.CompactDual.Beta.pullbackMap_apply (pullDatum F C V f h) q w p
  refine (congrFun hp T).trans ?_
  rw [PullDatum.column_apply]
  rfl

/-- Refining the rigid cover does not change the pullback. -/
theorem pull_kRefine {W : RigidCover X} (hVW : V ≤ W)
    (h : ∀ j, (C.piece j).1 ⊆ closure (W.U (f j)))
    (h' : ∀ j, (C.piece j).1 ⊆ closure (V.U (f j))) :
    (RigidCech.kRefine F hVW).total ≫ pull F C W f h = pull F C V f h' := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  change (pullDatum F C W f h).pullbackMap q ((RigidCech.kRefine F hVW).totalMap q w) =
    (pullDatum F C V f h').pullbackMap q w
  refine DFinsupp.ext fun p => ?_
  funext T
  rw [pull_apply, pull_apply]
  split_ifs with e
  · congr 1
    have hc := homTotal_apply (RigidCech.kRefine F hVW) q w p
    refine (congrArg (fun z => (F.res (rigidFace W (T.val.image f : Finset (RigidIndex X)))
      (C.overlap T.val) (overlap_sub_rigid C W f h T.val)).f (q - (p : ℤ))
        (z ⟨T.val.image f, e⟩)) hc).trans ?_
    dsimp only
    rw [FaceSystem.Hom.column_apply]
    exact congrArg (fun φ : F.obj (rigidFace V (T.val.image f : Finset (RigidIndex X))) ⟶
        F.obj (C.overlap T.val) =>
      φ.f (q - (p : ℤ))
        ((show (RigidCech.kSystem F V).Cochains q from w) p ⟨T.val.image f, e⟩)) (F.res_comp _ _ _ _ _)
  · rfl

theorem toC_coeff (u : HA.KArrow F G) :
    (faceMap u C.overlap (fun _ _ h => C.overlap_antitone h)).total ≫ toC G C =
      toC F C ≫ HA.CompactCech.cechCoeffMap C u := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  funext p T
  have hc := homTotal_apply (faceMap u C.overlap (fun _ _ h => C.overlap_antitone h)) q w p
  refine (congrFun hc T).trans ?_
  rw [FaceSystem.Hom.column_apply]
  exact (HA.CompactCech.cechCoeffMap_apply C u q (toCq F C q w) p T).symm

theorem pullC_coeff (u : HA.KArrow F G) (h : ∀ j, (C.piece j).1 ⊆ closure (V.U (f j))) :
    (faceMap u (rigidFaces V) (rigidFaces_antitone V)).total ≫ pullC G C V f h =
      pullC F C V f h ≫ HA.CompactCech.cechCoeffMap C u := by
  have h1 : (faceMap u (rigidFaces V) (rigidFaces_antitone V)).total ≫ pull G C V f h =
      pull F C V f h ≫ (faceMap u C.overlap (fun _ _ h => C.overlap_antitone h)).total :=
    faceMap_datum u _ _ _ _ f _
  rw [pullC, pullC, ← Category.assoc, h1, Category.assoc, toC_coeff, ← Category.assoc]

/-- The augmentation of the compact cover, as a direct-sum augmentation. -/
def covAug : F.obj (globalK X) ⟶ (covFaces F C).total :=
  augment (covFaces F C) (fun S => F.res (globalK X) (C.overlap S) (Set.subset_univ _))
    (fun _ _ _ => F.res_comp _ _ _ _ _)

theorem kAugV_pull (h : ∀ j, (C.piece j).1 ⊆ closure (V.U (f j))) :
    kAugV F V ≫ pull F C V f h = covAug F C := by
  unfold kAugV pull covAug
  exact augment_pullback _ _ _ _ _ _ (fun _ => F.res_comp _ _ _ _ _)

theorem covAug_toC : covAug F C ≫ toC F C = HA.CompactCech.cechAugmentation C F := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have key : ∀ (j : ℤ) (e : q = j),
      augColumn (covFaces F C) (fun S => F.res (globalK X) (C.overlap S) (Set.subset_univ _))
        q j e z =
      cast (congrArg (HA.CompactCech.CechColumn C F 0) e)
        (show HA.CompactCech.CechColumn C F 0 q from fun T =>
          (F.res (globalK X) (C.overlap T.val) (Set.subset_univ _)).f q z) := by
    intro j e
    subst e
    rfl
  change toCq F C q ((covAug F C).f q z) = (HA.CompactCech.cechAugmentation C F).f q z
  unfold covAug
  rw [augment_f]
  funext p
  cases p with
  | zero =>
    rw [toCq_lof_same, HA.CompactCech.cechAugmentation_zero]
    exact key _ _
  | succ n =>
    rw [toCq_lof_ne F C q (Nat.succ_ne_zero n).symm, HA.CompactCech.cechAugmentation_succ]

theorem kAugV_pullC (h : ∀ j, (C.piece j).1 ⊆ closure (V.U (f j))) :
    kAugV F V ≫ pullC F C V f h = HA.CompactCech.cechAugmentation C F := by
  rw [pullC, ← Category.assoc, kAugV_pull, covAug_toC]

end Pull

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech
end
