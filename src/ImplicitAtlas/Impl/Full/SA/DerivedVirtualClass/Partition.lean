import ImplicitAtlas.Specs.Full.SA.SteenrodChains
import ImplicitAtlas.Specs.Full.SA.RigidCech
import ImplicitAtlas.Specs.Full.SA.LocalNerveSystem
import ImplicitAtlas.Impl.Full.SA.PullTotalComp

/-!
# Čech complexes of labelled closed covers and of partitions (Pardon, (A.9.13)–(A.9.17))

A labelled closed cover is given by its faces `φ : Finset J → KSet X`.  The rigid covers of
(A.9.2), the partitions of (A.9.14) and the thickened partitions of (A.9.13) are all of this
form, so their comparison maps are signed pullbacks of face systems along maps of labels.
-/

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

/-! ### Face systems given by compact faces -/

section Face
variable {J I L : Type} [LinearOrder J] [LinearOrder I] [LinearOrder L]

/-- The face system `S ↦ G(φ S)` of a family of compact faces, antitone in the label set. -/
def faceSys (G : HA.KComplex R X) (φ : Finset J → KSet X)
    (hφ : ∀ S T : Finset J, S ⊆ T → (φ T).1 ⊆ (φ S).1) : FaceSystem R J where
  obj S := G.obj (φ S)
  map S T h := G.res (φ S) (φ T) (hφ S T h)
  map_id S := G.res_id (φ S)
  map_comp S T U h k := G.res_comp (φ S) (φ T) (φ U) (hφ S T h) (hφ T U k)

variable (G : HA.KComplex R X)
  (φ : Finset J → KSet X) (hφ : ∀ S T : Finset J, S ⊆ T → (φ T).1 ⊆ (φ S).1)
  (ψ : Finset I → KSet X) (hψ : ∀ S T : Finset I, S ⊆ T → (ψ T).1 ⊆ (ψ S).1)
  (χ : Finset L → KSet X) (hχ : ∀ S T : Finset L, S ⊆ T → (χ T).1 ⊆ (χ S).1)

/-- Restriction data along a map of labels `g` with `ψ S ⊆ φ (g S)`. -/
def faceDatum (g : I → J) (h : ∀ S : Finset I, (ψ S).1 ⊆ (φ (S.image g)).1) :
    PullDatum g (faceSys G ψ hψ) (faceSys G φ hφ) where
  app S := G.res (φ (S.image g)) (ψ S) (h S)
  naturality S T k := by
    dsimp only [faceSys]
    rw [G.res_comp, G.res_comp]

/-- The identity of labels and faces induces the identity. -/
theorem faceDatum_id (g : J → J) (hg : g = id)
    (h : ∀ S : Finset J, (φ S).1 ⊆ (φ (S.image g)).1) :
    (faceDatum G φ hφ φ hφ g h).pullback = 𝟙 (faceSys G φ hφ).total := by
  subst hg
  refine PullDatum.pullback_identity _ fun S => ?_
  exact RigidCech.kRes_eq_eqToHom G (congrArg φ Finset.image_id) (h S)

/-- Restriction data compose along composed maps of labels. -/
theorem faceDatum_comp (g : I → J) (g' : J → L) (gc : I → L) (e : g' ∘ g = gc)
    (h : ∀ S : Finset I, (ψ S).1 ⊆ (φ (S.image g)).1)
    (h' : ∀ S : Finset J, (φ S).1 ⊆ (χ (S.image g')).1)
    (hc : ∀ S : Finset I, (ψ S).1 ⊆ (χ (S.image gc)).1) :
    (faceDatum G χ hχ φ hφ g' h').pullback ≫ (faceDatum G φ hφ ψ hψ g h).pullback =
      (faceDatum G χ hχ ψ hψ gc hc).pullback := by
  subst gc
  refine PullDatum.pullback_composite (faceDatum G φ hφ ψ hψ g h) (faceDatum G χ hχ φ hφ g' h')
    (faceDatum G χ hχ ψ hψ (g' ∘ g) hc) fun S => ?_
  have himg : (S.image g).image g' = S.image (g' ∘ g) := Finset.image_image
  refine Eq.trans (G.res_comp _ _ _ _ _) ?_
  exact RigidCech.kRes_cast G (ψ S) (congrArg χ himg) _ (hc S)

end Face

theorem faceHom_ext {I : Type} {A B : FaceSystem R I} (u v : FaceSystem.Hom A B)
    (h : ∀ S, u.app S = v.app S) : u = v := by
  cases u
  cases v
  congr 1
  exact funext h

/-- A change of coefficients acts face by face. -/
def faceMap {J : Type} {F G : HA.KComplex R X} (u : HA.KArrow F G) (φ : Finset J → KSet X)
    (hφ : ∀ S T : Finset J, S ⊆ T → (φ T).1 ⊆ (φ S).1) :
    FaceSystem.Hom (faceSys F φ hφ) (faceSys G φ hφ) where
  app S := u.app (φ S)
  naturality S T h := u.naturality (φ S) (φ T) (hφ S T h)

theorem faceMap_datum {J I : Type} [LinearOrder J] [LinearOrder I] {F G : HA.KComplex R X}
    (u : HA.KArrow F G)
    (φ : Finset J → KSet X) (hφ : ∀ S T : Finset J, S ⊆ T → (φ T).1 ⊆ (φ S).1)
    (ψ : Finset I → KSet X) (hψ : ∀ S T : Finset I, S ⊆ T → (ψ T).1 ⊆ (ψ S).1)
    (g : I → J) (h : ∀ S : Finset I, (ψ S).1 ⊆ (φ (S.image g)).1) :
    (faceMap u φ hφ).total ≫ (faceDatum G φ hφ ψ hψ g h).pullback =
      (faceDatum F φ hφ ψ hψ g h).pullback ≫ (faceMap u ψ hψ).total := by
  apply PullDatum.pullback_natural
  intro S
  exact u.naturality _ _ (h S)

/-! ### The augmentation of a face system from a compatible family -/

section Augment
variable {I : Type} [LinearOrder I] (A : FaceSystem R I) {C : CochainComplex (ModuleCat.{0} R) ℤ}
  (ε : ∀ S : Finset I, C ⟶ A.obj S) (hε : ∀ S T (h : S ⊆ T), ε S ≫ A.map S T h = ε T)

/-- The column of singletons receiving a global cochain. -/
def augColumn (i j : ℤ) (e : i = j) : C.X i →ₗ[R] A.Column 0 j := by
  subst j
  exact
    { toFun := fun z T => (ε T.val).f i z
      map_add' := fun x y => by funext T; simp
      map_smul' := fun c x => by funext T; simp }

theorem augColumn_apply (i : ℤ) (z : C.X i) (T : {T : Finset I // T.card = 0 + 1}) :
    augColumn A ε i i rfl z T = (ε T.val).f i z := rfl

private theorem sum_two_sign (T : Finset I) (hT : T.card = 2) :
    ∑ c ∈ T, (-1 : R) ^ (T.filter (fun d => d < c)).card = 0 := by
  have two : ∀ a b : I, a < b → ∑ c ∈ ({a, b} : Finset I),
      (-1 : R) ^ (({a, b} : Finset I).filter (fun d => d < c)).card = 0 := by
    intro a b hab
    rw [Finset.sum_pair hab.ne]
    have h1 : ({a, b} : Finset I).filter (fun d => d < a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd
      rcases Finset.mem_insert.mp hd with h | h
      · rw [h]
        exact lt_irrefl _
      · rw [Finset.mem_singleton.mp h]
        exact not_lt.mpr hab.le
    have h2 : ({a, b} : Finset I).filter (fun d => d < b) = {a} := by
      ext d
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, hd⟩
        · exact h
        · rw [h] at hd
          exact absurd hd (lt_irrefl _)
      · intro h
        exact ⟨Or.inl h, h ▸ hab⟩
    rw [h1, h2]
    simp
  obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.mp hT
  rcases lt_or_gt_of_ne hab with h' | h'
  · rw [h]
    exact two a b h'
  · rw [h, Finset.pair_comm]
    exact two b a h'

include hε in
theorem horizontal_augColumn (i j : ℤ) (e : i = j) (z : C.X i) :
    A.horizontal 0 j (augColumn A ε i j e z) = 0 := by
  subst j
  funext T
  rw [FaceSystem.horizontal_apply, Pi.zero_apply]
  have key : ∀ a : ↥T.val,
      (A.map (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f i
        (augColumn A ε i i rfl z ⟨T.val.erase a.val, by
          rw [Finset.card_erase_of_mem a.property, T.property]⟩) = (ε T.val).f i z := by
    intro a
    exact congrArg (fun f : C ⟶ A.obj T.val => f.f i z)
      (hε _ _ (Finset.erase_subset a.val T.val))
  simp only [key]
  rw [← Finset.sum_smul,
    Finset.sum_coe_sort T.val (fun a => (-1 : R) ^ (T.val.filter (fun b => b < a)).card),
    sum_two_sign T.val T.property, zero_smul]

include hε in
theorem hStep_augColumn (i j k : ℤ) (e : i = j) (e' : j = k) (z : C.X i) :
    A.hStep 0 e' (augColumn A ε i j e z) = 0 := by
  subst k
  exact horizontal_augColumn A ε hε i j e z

theorem vertical_augColumn (i i' j j' : ℤ) (e : i = i') (e' : j = j') (z : C.X i) :
    A.vertical 0 i' j' (augColumn A ε i i' e z) = augColumn A ε j j' e' (C.d i j z) := by
  subst i' j'
  funext T
  rw [FaceSystem.vertical_apply, pow_zero, one_smul, augColumn_apply, augColumn_apply,
    ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm]

/-- The augmentation into the column of singletons. -/
def augment : C ⟶ A.total where
  f q := ModuleCat.ofHom (DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q - (p : ℤ))) 0 ∘ₗ
    augColumn A ε q (q - ((0 : ℕ) : ℤ)) (by omega))
  comm' := by
    intro i j hij
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [A.total_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change A.cechD i (DirectSum.lof R ℕ (fun p : ℕ => A.Column p (i - (p : ℤ))) 0
        (augColumn A ε i (i - ((0 : ℕ) : ℤ)) (by omega) z)) =
      DirectSum.lof R ℕ (fun p : ℕ => A.Column p (i + 1 - (p : ℤ))) 0
        (augColumn A ε (i + 1) (i + 1 - ((0 : ℕ) : ℤ)) (by omega) (C.d i (i + 1) z))
    rw [A.cechD_lof, hStep_augColumn A ε hε, map_zero, zero_add, vertical_augColumn]

theorem augment_f (q : ℤ) (z : C.X q) :
    (augment A ε hε).f q z =
      DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q - (p : ℤ))) 0
        (augColumn A ε q (q - ((0 : ℕ) : ℤ)) (by omega) z) := rfl

theorem augment_pullback {J : Type} [LinearOrder J] {B : FaceSystem R J} {g : I → J}
    (D : PullDatum g A B) (εB : ∀ S : Finset J, C ⟶ B.obj S)
    (hB : ∀ S T (h : S ⊆ T), εB S ≫ B.map S T h = εB T)
    (h : ∀ S : Finset I, εB (S.image g) ≫ D.app S = ε S) :
    augment B εB hB ≫ D.pullback = augment A ε hε := by
  have col : ∀ (q j : ℤ) (e : q = j) (z : C.X q),
      D.column 0 j (augColumn B εB q j e z) = augColumn A ε q j e z := by
    intro q j e z
    subst j
    funext T
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show T.val.card = 1 from T.property)
    have hc : (T.val.image g).card = 0 + 1 := by
      rw [hv, Finset.image_singleton, Finset.card_singleton]
    have hs : pullSign g T.val = 1 := by
      have h0 : inversions g T.val = 0 := by
        rw [inversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ab hab
        rw [hv, Finset.mem_product, Finset.mem_singleton, Finset.mem_singleton] at hab
        rw [hab.1, hab.2]
        exact fun h => lt_irrefl _ h.1
      rw [pullSign, h0, pow_zero]
    rw [D.column_apply, dif_pos hc, hs, one_smul, augColumn_apply, augColumn_apply]
    exact congrArg (fun f : C ⟶ A.obj T.val => f.f q z) (h T.val)
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change D.pullback.f q ((augment B εB hB).f q z) = (augment A ε hε).f q z
  rw [augment_f, augment_f, D.pullback_lof, col]

theorem augment_total {B : FaceSystem R I} (u : FaceSystem.Hom A B)
    (εB : ∀ S : Finset I, C ⟶ B.obj S)
    (hB : ∀ S T (h : S ⊆ T), εB S ≫ B.map S T h = εB T)
    (h : ∀ S : Finset I, ε S ≫ u.app S = εB S) :
    augment A ε hε ≫ u.total = augment B εB hB := by
  have col : ∀ (q j : ℤ) (e : q = j) (z : C.X q),
      u.column 0 j (augColumn A ε q j e z) = augColumn B εB q j e z := by
    intro q j e z
    subst j
    funext T
    rw [u.column_apply, augColumn_apply, augColumn_apply]
    exact congrArg (fun f : C ⟶ B.obj T.val => f.f q z) (h T.val)
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change u.total.f q ((augment A ε hε).f q z) = (augment B εB hB).f q z
  rw [augment_f, augment_f, FaceSystem.Hom.total_lof, col]

end Augment

/-! ### The rigid Čech complex: coefficient maps and global sections -/

section Rigid
variable [CompactSpace X] {F G : HA.KComplex R X}

/-- The whole space, as a compact set. -/
def globalK (X : Type) [TopologicalSpace X] [CompactSpace X] : KSet X := ⟨Set.univ, isCompact_univ⟩

/-- The faces of a rigid cover, on its own labels. -/
def rigidFaces (V : RigidCover X) : Finset (RigidIndex X) → KSet X := fun S => rigidFace V S

theorem rigidFaces_antitone (V : RigidCover X) (S T : Finset (RigidIndex X)) (h : S ⊆ T) :
    (rigidFaces V T).1 ⊆ (rigidFaces V S).1 := rigidCompactFace_antitone V h

/-- A change of coefficients on the rigid Čech complex. -/
def kMap (u : HA.KArrow F G) : RigidCech.kCech F ⟶ RigidCech.kCech G :=
  colimMap
    { app := fun V => (faceMap u (rigidFaces V) (rigidFaces_antitone V)).total
      naturality := fun V W f => by
        change (RigidCech.kRefine F (leOfHom f)).total ≫
            (faceMap u (rigidFaces W) (rigidFaces_antitone W)).total =
          (faceMap u (rigidFaces V) (rigidFaces_antitone V)).total ≫
            (RigidCech.kRefine G (leOfHom f)).total
        refine (FaceSystem.Hom.total_comp _ _).symm.trans
          (Eq.trans ?_ (FaceSystem.Hom.total_comp _ _))
        exact congrArg FaceSystem.Hom.total (faceHom_ext _ _ fun S =>
          u.naturality _ _ (rigidCompactFace_refine (leOfHom f) S)) }

theorem kCechIn_kMap (u : HA.KArrow F G) (V : RigidCover X) :
    RigidCech.kCechIn F V ≫ kMap u =
      (faceMap u (rigidFaces V) (rigidFaces_antitone V)).total ≫ RigidCech.kCechIn G V :=
  ι_colimMap _ _

/-- Global cochains restricted to the faces of one rigid cover. -/
def kAugV (F : HA.KComplex R X) (V : RigidCover X) :
    F.obj (globalK X) ⟶ (RigidCech.kSystem F V).total :=
  augment (RigidCech.kSystem F V)
    (fun S => F.res (globalK X) (rigidFace V S) (Set.subset_univ _))
    (fun _ _ _ => F.res_comp _ _ _ _ _)

theorem kAugV_refine (F : HA.KComplex R X) {V W : RigidCover X} (h : V ≤ W) :
    kAugV F V ≫ (RigidCech.kRefine F h).total = kAugV F W :=
  augment_total _ _ _ _ _ _ fun _ => F.res_comp _ _ _ _ _

/-- The augmentation from global cochains to the rigid Čech complex. -/
def kAug (F : HA.KComplex R X) : F.obj (globalK X) ⟶ RigidCech.kCech F :=
  kAugV F RigidCover.whole ≫ RigidCech.kCechIn F RigidCover.whole

theorem kAugV_in (F : HA.KComplex R X) (V : RigidCover X) :
    kAugV F V ≫ RigidCech.kCechIn F V = kAug F := by
  have h : (RigidCover.whole : RigidCover X) ≤ V := fun _ => Set.subset_univ _
  rw [← kAugV_refine F h, Category.assoc, RigidCech.kCechIn_refine]
  rfl

end Rigid

/-! ### Partitions -/

/-- The labels of the Čech complex of a partition: its nonempty pieces. -/
structure PieceLabel (P : Pieces X) where
  vertex : ↥P.parts
  nonempty : vertex.val.Nonempty

namespace PieceLabel
variable {P Q T : Pieces X}

theorem vertex_injective : Function.Injective (PieceLabel.vertex (P := P)) := by
  intro v w h
  cases v
  cases w
  subst h
  rfl

/-- The order orients simplices; it is induced by the order of the nerve. -/
instance : LinearOrder (PieceLabel P) :=
  letI := nerveOrder P
  LinearOrder.lift' PieceLabel.vertex vertex_injective

/-- The piece of the coarser partition containing a piece of the finer one. -/
def coarse (h : P ≤ Q) (v : PieceLabel Q) : PieceLabel P :=
  ⟨Pieces.coarseOf h v.vertex, v.nonempty.mono (Pieces.subset_coarseOf h v.vertex)⟩

theorem subset_coarse (h : P ≤ Q) (v : PieceLabel Q) :
    (v.vertex.val : Set X) ⊆ (coarse h v).vertex.val := Pieces.subset_coarseOf h v.vertex

theorem eq_of_mem {v w : PieceLabel P} {x : X} (hv : x ∈ v.vertex.val) (hw : x ∈ w.vertex.val) :
    v = w := by
  apply vertex_injective
  apply Subtype.ext
  by_contra h
  exact Set.disjoint_left.mp (P.pairwiseDisjoint v.vertex.2 w.vertex.2 h) hv hw

theorem coarse_refl (h : P ≤ P) : (coarse h : PieceLabel P → PieceLabel P) = id := by
  funext v
  obtain ⟨x, hx⟩ := v.nonempty
  exact eq_of_mem (subset_coarse h v hx) hx

theorem coarse_coarse (h : P ≤ Q) (k : Q ≤ T) (hk : P ≤ T) :
    (coarse h ∘ coarse k : PieceLabel T → PieceLabel P) = coarse hk := by
  funext v
  obtain ⟨x, hx⟩ := v.nonempty
  exact eq_of_mem (subset_coarse h _ (subset_coarse k v hx)) (subset_coarse hk v hx)

/-- The piece containing a point. -/
def of (P : Pieces X) (x : X) : PieceLabel P :=
  ⟨⟨(P.covers x).choose, (P.covers x).choose_spec.1⟩, x, (P.covers x).choose_spec.2⟩

theorem mem_of (P : Pieces X) (x : X) : x ∈ (of P x).vertex.val := (P.covers x).choose_spec.2

theorem coarse_of (h : P ≤ Q) (x : X) : coarse h (of Q x) = of P x :=
  eq_of_mem (subset_coarse h _ (mem_of Q x)) (mem_of P x)

end PieceLabel

section Partition
variable [CompactSpace X] {P Q T : Pieces X}

/-- The intersection of the closures of a set of pieces. -/
def pieceFace (P : Pieces X) (S : Finset (PieceLabel P)) : KSet X :=
  ⟨⋂ v ∈ S, closure v.vertex.val,
    (isClosed_biInter fun _ _ => isClosed_closure).isCompact⟩

theorem mem_pieceFace (P : Pieces X) (S : Finset (PieceLabel P)) (x : X) :
    x ∈ (pieceFace P S).1 ↔ ∀ v ∈ S, x ∈ closure v.vertex.val := Set.mem_iInter₂

theorem pieceFace_mono (P : Pieces X) (S U : Finset (PieceLabel P)) (h : S ⊆ U) :
    (pieceFace P U).1 ⊆ (pieceFace P S).1 := fun x hx =>
  (mem_pieceFace P S x).mpr fun v hv => (mem_pieceFace P U x).mp hx v (h hv)

theorem pieceFace_coarse (h : P ≤ Q) (S : Finset (PieceLabel Q)) :
    (pieceFace Q S).1 ⊆ (pieceFace P (S.image (PieceLabel.coarse h))).1 := by
  intro x hx
  refine (mem_pieceFace P _ x).mpr fun w hw => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  exact closure_mono (PieceLabel.subset_coarse h v) ((mem_pieceFace Q S x).mp hx v hv)

variable (G : HA.KComplex R X)

/-- The face system of the closed cover of a partition. -/
def partSys (P : Pieces X) : FaceSystem R (PieceLabel P) :=
  faceSys G (pieceFace P) (pieceFace_mono P)

/-- The Čech complex of a partition, (A.9.14) at one partition. -/
def partCech (P : Pieces X) : CochainComplex (ModuleCat.{0} R) ℤ := (partSys G P).total

/-- Refinement: pullback along the map sending a piece to the piece containing it. -/
def partStep (h : P ≤ Q) : partCech G P ⟶ partCech G Q :=
  (faceDatum G (pieceFace P) (pieceFace_mono P) (pieceFace Q) (pieceFace_mono Q)
    (PieceLabel.coarse h) (pieceFace_coarse h)).pullback

theorem partStep_refl (h : P ≤ P) : partStep G h = 𝟙 (partCech G P) :=
  faceDatum_id G _ _ _ (PieceLabel.coarse_refl h) _

theorem partStep_trans (h : P ≤ Q) (k : Q ≤ T) :
    partStep G h ≫ partStep G k = partStep G (h.trans k) :=
  faceDatum_comp G _ _ _ _ _ _ (PieceLabel.coarse k) (PieceLabel.coarse h)
    (PieceLabel.coarse (h.trans k)) (PieceLabel.coarse_coarse h k _) _ _ _

/-- The direct system of the Čech complexes of all partitions. -/
def partFunctor : Pieces X ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj P := partCech G P
  map f := partStep G (leOfHom f)
  map_id _ := partStep_refl G _
  map_comp f g := (partStep_trans G (leOfHom f) (leOfHom g)).symm

/-- The colimit (A.9.14) over all partitions. -/
def partColim : CochainComplex (ModuleCat.{0} R) ℤ := colimit (partFunctor G)

def partIn (P : Pieces X) : partCech G P ⟶ partColim G := colimit.ι (partFunctor G) P

theorem partStep_in (h : P ≤ Q) : partStep G h ≫ partIn G Q = partIn G P :=
  colimit.w (partFunctor G) (homOfLE h)

variable {G} {F : HA.KComplex R X}

/-- Change of coefficients on one partition. -/
def partMap (u : HA.KArrow F G) (P : Pieces X) : partCech F P ⟶ partCech G P :=
  (faceMap u (pieceFace P) (pieceFace_mono P)).total

theorem partMap_step (u : HA.KArrow F G) (h : P ≤ Q) :
    partMap u P ≫ partStep G h = partStep F h ≫ partMap u Q :=
  faceMap_datum u _ _ _ _ _ _

/-- Change of coefficients on the colimit over partitions. -/
def partColimMap (u : HA.KArrow F G) : partColim F ⟶ partColim G :=
  colimMap
    { app := fun P => partMap u P
      naturality := fun P Q f => (partMap_step u (leOfHom f)).symm }

theorem partIn_map (u : HA.KArrow F G) (P : Pieces X) :
    partIn F P ≫ partColimMap u = partMap u P ≫ partIn G P :=
  ι_colimMap _ _

end Partition

end ImplicitAtlas.Full.SA
end
