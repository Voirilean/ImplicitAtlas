import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedSelfComparison.Augment
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence

/-! Pardon A.4.15: degree-zero augmentation of a K-sheaf of modules. -/
noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.XP.SheafImages (compact_glue compact_ext diagram_res_res diagram_res_self)
open scoped Classical
namespace ImplicitAtlas.Full.HA.CompactCech.SelfProof

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (G : CompactModule R X)

abbrev objZeroIso (K : KSet X) : ((moduleKComplex G).obj K).X 0 ≅ G.obj K :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj K)

lemma zero_hom_inv (K : KSet X) (z : G.obj K) :
    (objZeroIso G K).hom.hom ((objZeroIso G K).inv.hom z) = z := by
  exact congrArg (fun f : G.obj K ⟶ G.obj K => f.hom z) (objZeroIso G K).inv_hom_id

lemma zero_inv_hom (K : KSet X) (z : ((moduleKComplex G).obj K).X 0) :
    (objZeroIso G K).inv.hom ((objZeroIso G K).hom.hom z) = z := by
  exact congrArg (fun f : ((moduleKComplex G).obj K).X 0 ⟶ _ => f.hom z) (objZeroIso G K).hom_inv_id

lemma obj_nonzero_deg (K : KSet X) (i : ℤ) (hi : i ≠ 0) :
    Subsingleton (((moduleKComplex G).obj K).X i) := by
  have h := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
    (G.obj K) i hi).eq_of_src (𝟙 _) 0
  have key : ∀ a : ((moduleKComplex G).obj K).X i, a = 0 :=
    fun a => congrArg (fun f : ((moduleKComplex G).obj K).X i ⟶ _ => f.hom a) h
  exact ⟨fun a b => (key a).trans (key b).symm⟩

lemma res_zero (K L : KSet X) (h : L.1 ⊆ K.1) (z : ((moduleKComplex G).obj K).X 0) :
    (objZeroIso G L).hom.hom (((moduleKComplex G).res K L h).f 0 z) =
      (G.res K L h).hom ((objZeroIso G K).hom.hom z) := by
  have e : ((moduleKComplex G).res K L h).f 0 =
      (objZeroIso G K).hom ≫ (G.res K L h) ≫ (objZeroIso G L).inv :=
    HomologicalComplex.single_map_f_self _ _ _
  rw [e]
  change (objZeroIso G L).hom.hom ((objZeroIso G L).inv.hom
    ((G.res K L h).hom ((objZeroIso G K).hom.hom z))) = _
  exact zero_hom_inv G L _

variable {n : ℕ} (C : CompactCover X n)
abbrev F0 := moduleKComplex G
abbrev Z0 := CechColumn C (F0 G) 0 0
abbrev whole : KSet X := ⟨Set.univ, isCompact_univ⟩

lemma col_neg (q : ℤ) (hq : q < 0) (z : CechGraded C (F0 G) q) : z = 0 := by
  funext p T
  have h := obj_nonzero_deg G (C.overlap T.val) (q - (p : ℤ)) (by omega)
  exact @Subsingleton.elim _ h _ _

lemma col_pos (z : CechGraded C (F0 G) 0) (p : ℕ) (hp : 0 < p) : z p = 0 := by
  funext T
  have h := obj_nonzero_deg G (C.overlap T.val) (0 - (p : ℤ)) (by omega)
  exact @Subsingleton.elim _ h _ _

lemma cocycle_horizontal (x : CechGraded C (F0 G) 0)
    (hx : cechD C (F0 G) 0 x = 0) : cechHorizontal C (F0 G) 0 0 (x 0) = 0 := by
  have h := congrFun hx 1
  rw [cechD_succ C (F0 G) 0 x 0] at h
  have hv : (fun (T : {T : Finset (Fin n) // T.card = 0 + 1 + 1}) =>
      ((-1 : R) ^ (0 + 1)) • ((F0 G).obj (C.overlap T.val)).d (0 - ((0+1 : ℕ) : ℤ))
        (0 + 1 - ((0+1 : ℕ) : ℤ)) (x (0 + 1) T)) = 0 := by
    funext T
    rw [col_pos G C x 1 (by omega), Pi.zero_apply, map_zero, smul_zero]
    rfl
  rw [hv, add_zero] at h
  exact h

abbrev localPiece (i : Fin n) : KSet X := C.overlap {i}

def localVal (x : Z0 G C) (i : Fin n) : G.obj (localPiece C i) :=
  (objZeroIso G (localPiece C i)).hom.hom (x ⟨{i}, by simp⟩)

lemma piece_cover (x : X) : ∃ i : Fin n, x ∈ (localPiece C i).1 := by
  obtain ⟨i, hi⟩ := C.cover x
  refine ⟨i, ?_⟩
  change x ∈ (C.overlap {i}).1
  simp [CompactCover.overlap, hi]

lemma pair_mem (i j : Fin n) (M : KSet X)
    (hi : M ≤ localPiece C i) (hj : M ≤ localPiece C j) : M ≤ C.overlap {i,j} := by
  intro x hx
  have hix := hi hx
  have hjx := hj hx
  change x ∈ (C.overlap {i}).1 at hix
  change x ∈ (C.overlap {j}).1 at hjx
  simpa [CompactCover.overlap] using And.intro (by simpa [CompactCover.overlap] using hix : x ∈ (C.piece i).1)
      (by simpa [CompactCover.overlap] using hjx : x ∈ (C.piece j).1)

lemma face_congr (x : Z0 G C) (S U T : Finset (Fin n)) (h : S ⊆ T) (k : U ⊆ T)
    (hs : S.card = 1) (hu : U.card = 1) (e : S = U) :
    (compactFaceRes C (F0 G) S T h).f 0 (x ⟨S, hs⟩) =
      (compactFaceRes C (F0 G) U T k).f 0 (x ⟨U, hu⟩) := by
  subst U
  rfl

lemma pair_face (x : Z0 G C) (hx : cechHorizontal C (F0 G) 0 0 x = 0)
    {i j : Fin n} (hij : i < j) :
    (G.res (localPiece C i) (C.overlap {i,j}) (C.overlap_antitone (by simp))).hom (localVal G C x i) =
      (G.res (localPiece C j) (C.overlap {i,j}) (C.overlap_antitone (by simp))).hom (localVal G C x j) := by
  let T : Finset (Fin n) := {i,j}
  have ne : i ≠ j := ne_of_lt hij
  have hc : T.card = 2 := by simp [T, ne]
  let a : ↥T := ⟨i, by simp [T]⟩
  let b : ↥T := ⟨j, by simp [T]⟩
  have hab : a ≠ b := fun h => ne (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset ↥T) = {a,b} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hv : v.val ∈ ({i,j} : Finset (Fin n)) := v.property
    rcases Finset.mem_insert.mp hv with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h))
  have h := congrFun hx (⟨T, hc⟩ : {T : Finset (Fin n) // T.card = 0 + 1 + 1})
  rw [cechHorizontal_apply', huniv, Finset.sum_pair hab] at h
  have ea : T.erase a.val = {j} := by simp [T,a,ne]
  have eb : T.erase b.val = {i} := by
    change ({i,j} : Finset (Fin n)).erase j = {i}
    rw [Finset.pair_comm i j]
    simp [Ne.symm ne]
  have sa : (T.filter fun c => c < a.val).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext c
    change c ∈ T.filter (fun c => c < i) ↔ c ∈ (∅ : Finset (Fin n))
    simp only [Finset.mem_filter, Finset.not_mem_empty, iff_false]
    rintro ⟨hc,hci⟩
    change c ∈ ({i,j} : Finset (Fin n)) at hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact lt_irrefl _ hci
    · have e := Finset.mem_singleton.mp hc
      subst c
      exact not_lt_of_ge hij.le hci
  have sb : (T.filter fun c => c < b.val).card = 1 := by
    have e : T.filter (fun c => c < b.val) = {i} := by
      ext c
      change c ∈ T.filter (fun c => c < j) ↔ c ∈ ({i} : Finset (Fin n))
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hc,hcj⟩
        change c ∈ ({i,j} : Finset (Fin n)) at hc
        rcases Finset.mem_insert.mp hc with h | hc
        · exact h
        · have e := Finset.mem_singleton.mp hc
          subst c
          exact False.elim (lt_irrefl j hcj)
      · intro e
        subst c
        exact ⟨by simp [T],hij⟩
    rw [e,Finset.card_singleton]
  rw [sa, sb, pow_zero, pow_one, one_smul, neg_one_smul] at h
  rw [face_congr G C x _ {j} T _ (by simp [T]) _ (by simp) ea,
    face_congr G C x _ {i} T _ (by simp [T]) _ (by simp) eb] at h
  have he := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h :
    (compactFaceRes C (F0 G) {j} T (by simp [T])).f 0 (x ⟨{j}, by simp⟩) -
    (compactFaceRes C (F0 G) {i} T (by simp [T])).f 0 (x ⟨{i}, by simp⟩) = 0)
  apply Eq.symm
  exact (res_zero G (localPiece C j) (C.overlap T) _ _).symm.trans
    ((congrArg (objZeroIso G (C.overlap T)).hom.hom he).trans (res_zero G (localPiece C i) (C.overlap T) _ _))

lemma local_compatible (x : Z0 G C) (hx : cechHorizontal C (F0 G) 0 0 x = 0)
    (i j : Fin n) (M : KSet X) (hi : M ≤ localPiece C i) (hj : M ≤ localPiece C j) :
    (G.res (localPiece C i) M hi).hom (localVal G C x i) =
      (G.res (localPiece C j) M hj).hom (localVal G C x j) := by
  rcases lt_trichotomy i j with h | h | h
  · have hh := pair_face G C x hx h
    have hm := pair_mem C i j M hi hj
    have hh' := congrArg (G.res (C.overlap {i,j}) M hm).hom hh
    rw [diagram_res_res, diagram_res_res] at hh'
    exact hh'
  · subst j
    rfl
  · have hh := pair_face G C x hx h
    have hm := pair_mem C j i M hj hi
    have hh' := congrArg (G.res (C.overlap {j,i}) M hm).hom hh
    rw [diagram_res_res, diagram_res_res] at hh'
    exact hh'.symm

lemma univ_cover : (whole : KSet X).1 ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), (localPiece C i).1 := by
  intro x _
  obtain ⟨i, hi⟩ := piece_cover C x
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_univ i, hi⟩⟩

lemma glue_local (h1 : shKOne G) (h2 : shKTwo G) (x : Z0 G C)
    (hx : cechHorizontal C (F0 G) 0 0 x = 0) :
    ∃ z : G.obj (whole : KSet X), ∀ i : Fin n,
      (G.res whole (localPiece C i) (Set.subset_univ _)).hom z = localVal G C x i := by
  classical
  let g (M : KSet X) (_ : M ≤ (whole : KSet X))
    (sM : ∃ i ∈ (Finset.univ : Finset (Fin n)), M.1 ⊆ (localPiece C i).1) : G.obj M :=
      (G.res (localPiece C sM.choose) M sM.choose_spec.2).hom (localVal G C x sM.choose)
  have hg : ∀ (M N : KSet X) (hM : M ≤ (whole : KSet X)) (hN : N ≤ M)
      (sM : ∃ i ∈ (Finset.univ : Finset (Fin n)), M.1 ⊆ (localPiece C i).1)
      (sN : ∃ i ∈ (Finset.univ : Finset (Fin n)), N.1 ⊆ (localPiece C i).1),
      (G.res M N hN).hom (g M hM sM) = g N (hN.trans hM) sN := by
    intro M N hM hN sM sN
    unfold g
    rw [diagram_res_res]
    exact local_compatible G C x hx sM.choose sN.choose N _ _
  obtain ⟨z, hz⟩ := compact_glue h1 h2 (localPiece C) Finset.univ whole (univ_cover C) g hg
  refine ⟨z, fun i => ?_⟩
  have sm : ∃ j ∈ (Finset.univ : Finset (Fin n)), (localPiece C i).1 ⊆ (localPiece C j).1 :=
    ⟨i, Finset.mem_univ _, Set.Subset.rfl⟩
  rw [hz _ _ sm]
  unfold g
  exact (local_compatible G C x hx sm.choose i (localPiece C i) sm.choose_spec.2 le_rfl).trans
    (diagram_res_self G le_rfl _)

lemma aug_local (z : ((F0 G).obj (whole : KSet X)).X 0) (i : Fin n) :
    localVal G C ((cechAugmentation C (F0 G)).f 0 z 0) i =
      (G.res whole (localPiece C i) (Set.subset_univ _)).hom ((objZeroIso G whole).hom.hom z) := by
  unfold localVal
  rw [cechAugmentation_zero]
  exact res_zero G whole (localPiece C i) _ z

lemma aug_eq_zero (h1 : shKOne G) (h2 : shKTwo G) (z : ((F0 G).obj (whole : KSet X)).X 0)
    (hz : (cechAugmentation C (F0 G)).f 0 z = 0) : z = 0 := by
  have h : ∀ i : Fin n, (G.res whole (localPiece C i) (Set.subset_univ _)).hom ((objZeroIso G whole).hom.hom z) = 0 := by
    intro i
    rw [← aug_local G C z i, hz]
    unfold localVal
    change (objZeroIso G (localPiece C i)).hom.hom 0 = 0
    exact map_zero _
  have he : (objZeroIso G whole).hom.hom z = 0 := by
    apply compact_ext h1 h2 (localPiece C) Finset.univ whole (univ_cover C)
    intro M hM hM'
    obtain ⟨i, _, hi⟩ := hM'
    rw [← diagram_res_res G (Set.subset_univ (localPiece C i).1) hi, h i, map_zero, map_zero]
  rw [← zero_inv_hom G whole z, he, map_zero]

lemma aug_surj_cocycle (h1 : shKOne G) (h2 : shKTwo G) (x : CechGraded C (F0 G) 0)
    (hx : cechD C (F0 G) 0 x = 0) :
    ∃ z : ((F0 G).obj (whole : KSet X)).X 0, (cechAugmentation C (F0 G)).f 0 z = x := by
  obtain ⟨z, hz⟩ := glue_local G C h1 h2 (x 0) (cocycle_horizontal G C x hx)
  let y := (objZeroIso G whole).inv.hom z
  refine ⟨y, ?_⟩
  funext p T
  cases p with
  | zero =>
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp T.property
    have hT : T = ⟨{i}, by simp⟩ := Subtype.ext hi
    subst T
    have he := aug_local G C y i
    rw [show (objZeroIso G whole).hom.hom y = z from zero_hom_inv G whole z, hz i] at he
    unfold localVal at he
    exact congrArg (objZeroIso G (localPiece C i)).inv.hom he |>.trans (by rw [zero_inv_hom])
  | succ p => exact @Subsingleton.elim _ (obj_nonzero_deg G (C.overlap T.val) (0 - ((p+1 : ℕ) : ℤ)) (by omega)) _ _

lemma module_augmentation_bijective (h1 : shKOne G) (h2 : shKTwo G) :
    Function.Bijective (HomologicalComplex.homologyMap (cechAugmentation C (F0 G)) 0).hom := by
  apply homologyMap_bijective_of_elements _ (-1) 0 1 (by norm_num) (by norm_num)
  · intro z _ hz
    obtain ⟨x, hx⟩ := hz
    have hzero : x = 0 := col_neg G C (-1) (by norm_num) x
    rw [hzero, map_zero] at hx
    exact ⟨0, by rw [map_zero, aug_eq_zero G C h1 h2 z hx.symm]⟩
  · intro x hx
    have hx' : cechD C (F0 G) 0 x = 0 := by
      change (compactTotal C (F0 G)).d 0 (0+1) x = 0 at hx
      rw [cechTotal_d] at hx
      exact hx
    obtain ⟨z, hz⟩ := aug_surj_cocycle G C h1 h2 x hx'
    refine ⟨z, 0, ?_, by rw [map_zero, zero_add, hz]⟩
    exact @Subsingleton.elim _ (obj_nonzero_deg G whole 1 (by norm_num)) _ _

lemma moduleZero : ModuleZeroStatement R X := by
  intro G h1 h2
  exact augment_bijective (moduleKComplex G) 0 fun _ C => module_augmentation_bijective G C h1 h2

end ImplicitAtlas.Full.HA.CompactCech.SelfProof
