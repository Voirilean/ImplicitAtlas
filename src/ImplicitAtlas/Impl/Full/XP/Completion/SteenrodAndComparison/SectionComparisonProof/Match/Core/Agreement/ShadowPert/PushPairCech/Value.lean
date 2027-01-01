import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech.Kappa

/-!
# The value of the comparison on the chain of a nerve cocycle
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.DR.CompactDual
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (F : HA.CompactModule ℚ X)

/-! ## One-term complexes -/

theorem eq_zero_of_isZero {M : ModuleCat.{0} ℚ} (h : IsZero M) (x : M) : x = 0 := by
  have e : 𝟙 M = 0 := h.eq_of_src _ _
  simpa using ConcreteCategory.congr_hom e x

theorem single_map_inv {A B : ModuleCat.{0} ℚ} (f : A ⟶ B) (i : ℤ) (hi : i = 0) (y : A) :
    (((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map f).f i).hom
      ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i hi).inv.hom y) =
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 B i hi).inv.hom (f.hom y) := by
  subst hi
  have h1 : (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A 0 rfl).inv ≫
      ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map f).f 0 =
      f ≫ (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 B 0 rfl).inv := by
    rw [HomologicalComplex.single_map_f_self]
    exact Iso.inv_hom_id_assoc _ _
  exact ConcreteCategory.congr_hom h1 y

/-- A section placed in the unique degree of the one-term complex. -/
def ofSec (K : KSet X) (i : ℤ) (hi : i = 0) : F.obj K →ₗ[ℚ] ((RigidCech.singleK F).obj K).X i :=
  (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (F.obj K) i hi).inv.hom

theorem ofSec_res (K L : KSet X) (h : L.1 ⊆ K.1) (i : ℤ) (hi : i = 0) (y : F.obj K) :
    (((RigidCech.singleK F).res K L h).f i).hom (ofSec F K i hi y) =
      ofSec F L i hi ((F.res K L h).hom y) :=
  single_map_inv (F.res K L h) i hi y

theorem secRes_comp (K L M : KSet X) (h1 : L.1 ⊆ K.1) (h2 : M.1 ⊆ L.1) (y : F.obj K) :
    (F.res L M h2).hom ((F.res K L h1).hom y) = (F.res K M (h2.trans h1)).hom y := by
  rw [← ModuleCat.comp_apply, F.res_comp]

theorem obj_empty (hF : DR.finiteLocalSheaf F) (K : KSet X) (hK : K.1 = ∅) :
    Subsingleton (F.obj K) := by
  rw [show K = ⟨∅, isCompact_empty⟩ from Subtype.ext hK]
  exact hF.1.1

theorem singleK_empty (hF : DR.finiteLocalSheaf F) (K : KSet X) (hK : K.1 = ∅) (i : ℤ)
    (x : ((RigidCech.singleK F).obj K).X i) : x = 0 := by
  have h0 : IsZero (F.obj K) := by
    haveI := obj_empty F hF K hK
    exact ModuleCat.isZero_of_subsingleton _
  have h1 := (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) i).map_isZero
    ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map_isZero h0)
  exact eq_zero_of_isZero h1 x

theorem singleK_ne (K : KSet X) (i : ℤ) (hi : i ≠ 0) (x : ((RigidCech.singleK F).obj K).X i) :
    x = 0 := by
  exact eq_zero_of_isZero
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (F.obj K) i hi) x

/-! ## Cochains concentrated in one Čech degree -/

section Faces
variable {I : Type} [LinearOrder I] (φ : Finset I → KSet X)
  (hφ : ∀ S T : Finset I, S ⊆ T → (φ T).1 ⊆ (φ S).1)

/-- The total cochain with components `t` in Čech degree `d` and internal degree zero. -/
def elem (d : ℕ) (m : ℤ) (hm : m - (d : ℤ) = 0) :
    ((T : {T : Finset I // T.card = d + 1}) → F.obj (φ T.val)) →ₗ[ℚ]
      (faceSys (RigidCech.singleK F) φ hφ).Cochains m :=
  DirectSum.lof ℚ ℕ (fun p : ℕ => (faceSys (RigidCech.singleK F) φ hφ).Column p (m - (p : ℤ))) d
    ∘ₗ LinearMap.pi (fun T => ofSec F (φ T.val) (m - d) hm ∘ₗ LinearMap.proj T)

theorem elem_same (d : ℕ) (m : ℤ) (hm : m - (d : ℤ) = 0)
    (t : (T : {T : Finset I // T.card = d + 1}) → F.obj (φ T.val)) :
    (elem F φ hφ d m hm t) d = fun T => ofSec F (φ T.val) (m - d) hm (t T) := by
  unfold elem
  rw [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  rfl

theorem elem_ne (d : ℕ) (m : ℤ) (hm : m - (d : ℤ) = 0)
    (t : (T : {T : Finset I // T.card = d + 1}) → F.obj (φ T.val)) {p : ℕ} (h : d ≠ p) :
    (elem F φ hφ d m hm t) p = 0 := by
  unfold elem
  rw [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_apply, dif_neg h]

theorem elem_transport (d : ℕ) {i j : ℤ} (e : i = j) (hi : i - (d : ℤ) = 0)
    (hj : j - (d : ℤ) = 0) (v : (T : {T : Finset I // T.card = d + 1}) → F.obj (φ T.val)) :
    ((faceSys (RigidCech.singleK F) φ hφ).total.XIsoOfEq e).hom.hom (elem F φ hφ d i hi v) =
      elem F φ hφ d j hj v := by
  subst e
  rfl

end Faces

theorem chain_xiso {C D : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : C ⟶ D) {i j : ℤ} (e : i = j)
    (x : C.X i) :
    (f.f j).hom ((C.XIsoOfEq e).hom.hom x) = (D.XIsoOfEq e).hom.hom ((f.f i).hom x) := by
  subst e
  rfl

section Pullback
variable {J : Type} [LinearOrder J] {I : Type} [LinearOrder I]
  (φ : Finset J → KSet X) (hφ : ∀ S T : Finset J, S ⊆ T → (φ T).1 ⊆ (φ S).1)
  (ψ : Finset I → KSet X) (hψ : ∀ S T : Finset I, S ⊆ T → (ψ T).1 ⊆ (ψ S).1)
  (g : I → J) (h : ∀ S : Finset I, (ψ S).1 ⊆ (φ (S.image g)).1)

theorem elem_pullback (d : ℕ) (m : ℤ) (hm : m - (d : ℤ) = 0)
    (t : (T : {T : Finset J // T.card = d + 1}) → F.obj (φ T.val))
    (s : (T : {T : Finset I // T.card = d + 1}) → F.obj (ψ T.val))
    (hs : ∀ T, s T = if e : (T.val.image g).card = d + 1 then
      pullSign g T.val • (F.res (φ (T.val.image g)) (ψ T.val) (h T.val)).hom (t ⟨_, e⟩) else 0) :
    ((faceDatum (RigidCech.singleK F) φ hφ ψ hψ g h).pullback.f m).hom (elem F φ hφ d m hm t) =
      elem F ψ hψ d m hm s := by
  change (faceDatum (RigidCech.singleK F) φ hφ ψ hψ g h).pullbackMap m (elem F φ hφ d m hm t) = _
  refine DFinsupp.ext fun p => ?_
  refine (ImplicitAtlas.Full.DR.CompactDual.Beta.pullbackMap_apply _ m _ p).trans ?_
  funext T
  rw [PullDatum.column_apply]
  by_cases hp : d = p
  · subst hp
    rw [elem_same, elem_same]
    dsimp only
    rw [hs T]
    split_ifs with e
    · rw [map_zsmul]
      congr 1
      exact ofSec_res F _ _ (h T.val) _ hm _
    · rw [map_zero]
  · rw [elem_ne F φ hφ d m hm t hp, elem_ne F ψ hψ d m hm s hp]
    split_ifs with e
    · rw [Pi.zero_apply, map_zero, smul_zero, Pi.zero_apply]
    · rfl

end Pullback

theorem incl_elem {P : Pieces X} (a : DR.Frames F P) {I : Type} [LinearOrder I]
    (φ : Finset I → KSet X) (hφ : ∀ S T : Finset I, S ⊆ T → (φ T).1 ⊆ (φ S).1)
    (d : ℕ) (m : ℤ) (hm : m - (d : ℤ) = 0)
    (t : (T : {T : Finset I // T.card = d + 1}) → a.Fpre.obj (φ T.val)) :
    ((faceMap (singleMap a.inclusion) φ hφ).total.f m).hom (elem a.Fpre φ hφ d m hm t) =
      elem F φ hφ d m hm (fun T => (a.inclusion.app (op (φ T.val))).hom (t T)) := by
  change (faceMap (singleMap a.inclusion) φ hφ).totalMap m _ = _
  unfold elem
  rw [LinearMap.comp_apply, LinearMap.comp_apply, FaceSystem.Hom.totalMap_lof]
  congr 1
  funext T
  rw [FaceSystem.Hom.column_apply]
  exact single_map_inv (a.inclusion.app (op (φ T.val))) _ _ _

/-- `γ` sends the generator of (A.9.17) attached to one partition to the corresponding cochain. -/
theorem gamma_gen {B : AdaptedPartition ℚ X} (a : DR.Frames F B.base) (d : ℕ) (n : ℤ)
    (h : (d : ℤ) = ((0 : ℕ) : ℤ) - n) (hn : -n - (d : ℤ) = 0) (σ : Fin (0 + 1) →o B.Refines)
    (T : {T : Finset (PieceLabel (σ 0).val) // T.card = d + 1})
    (z : ↥(a.sections (pieceFace (σ 0).val T.val))) :
    ((gamma B a).f (-n)).hom (gen917 B a 0 d n h σ T z) =
      ((partIn (RigidCech.singleK F) (σ 0).val).f (-n)).hom
        (elem F (pieceFace (σ 0).val) (pieceFace_mono (σ 0).val) d (-n) hn
          (Pi.single T z.1)) := by
  have hc0 : -n + ((0 : ℕ) : ℤ) = -n := by simp
  have key : ∀ (c : ℤ) (e : c = -n) (hc : c - (d : ℤ) = 0),
      Hocolim.augZero (frameSystem B a) (gammaCocone B a) c (-n) e
        (Hocolim.inj (frameSystem B a) 0 c σ
          (elem a.Fpre (pieceFace (σ 0).val) (pieceFace_mono (σ 0).val) d c hc
            (Pi.single T z))) =
      ((partIn (RigidCech.singleK F) (σ 0).val).f (-n)).hom
        (elem F (pieceFace (σ 0).val) (pieceFace_mono (σ 0).val) d (-n) hn
          (Pi.single T z.1)) := by
    intro c e hc
    subst e
    rw [Hocolim.augZero_inj]
    change ((partMap (singleMap a.inclusion) (σ 0).val ≫
      partIn (RigidCech.singleK F) (σ 0).val).f (-n)).hom _ = _
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
    refine congrArg ((partIn (RigidCech.singleK F) (σ 0).val).f (-n)).hom ?_
    refine (incl_elem F a (pieceFace (σ 0).val) (pieceFace_mono (σ 0).val) d (-n) hc
      (Pi.single T z)).trans ?_
    congr 1
    funext T'
    by_cases hT : T' = T
    · subst hT
      rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hT, Pi.single_eq_of_ne hT]
      exact map_zero _
  have e1 : (DirectSum.lof ℚ ℕ (fun k : ℕ => (faceSys (RigidCech.singleK a.Fpre)
          (pieceFace (σ 0).val) (pieceFace_mono (σ 0).val)).Column k (-n + ((0 : ℕ) : ℤ) - k)) d
        (Pi.single T
          ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
            (a.Fpre.obj (pieceFace (σ 0).val T.val)) (-n + ((0 : ℕ) : ℤ) - d)
              (by push_cast; omega)).inv z) :
          (T : {T : Finset (PieceLabel (σ 0).val) // T.card = d + 1}) →
            ↥(((RigidCech.singleK a.Fpre).obj (pieceFace (σ 0).val T.val)).X
              (-n + ((0 : ℕ) : ℤ) - d)))) =
      elem a.Fpre (pieceFace (σ 0).val) (pieceFace_mono (σ 0).val) d (-n + ((0 : ℕ) : ℤ))
        (by push_cast; omega) (Pi.single T z) := by
    unfold elem
    rw [LinearMap.comp_apply]
    congr 1
    funext T'
    change _ = ofSec a.Fpre (pieceFace (σ 0).val T'.val) (-n + ((0 : ℕ) : ℤ) - d)
      (by push_cast; omega) (Pi.single (f := fun T'' : {T : Finset (PieceLabel (σ 0).val) //
        T.card = d + 1} => a.Fpre.obj (pieceFace (σ 0).val T''.val)) T z T')
    by_cases hT : T' = T
    · subst hT
      rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hT, Pi.single_eq_of_ne hT]
      exact (map_zero _).symm
  unfold gen917 gamma
  refine (Hocolim.aug_tinj _ _ _ _ _).trans ?_
  change Hocolim.augZero (frameSystem B a) (gammaCocone B a) (-n + ((0 : ℕ) : ℤ)) (-n) hc0
      (Hocolim.inj (frameSystem B a) 0 (-n + ((0 : ℕ) : ℤ)) σ _) = _
  refine (congrArg (fun w => Hocolim.augZero (frameSystem B a) (gammaCocone B a)
    (-n + ((0 : ℕ) : ℤ)) (-n) hc0
    (Hocolim.inj (frameSystem B a) 0 (-n + ((0 : ℕ) : ℤ)) σ w)) e1).trans ?_
  exact key _ hc0 _

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech
end
