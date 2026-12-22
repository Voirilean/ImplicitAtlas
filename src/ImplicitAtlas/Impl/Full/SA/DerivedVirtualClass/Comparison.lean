import ImplicitAtlas.Impl.Full.SA.DerivedVirtualClass.Partition
import ImplicitAtlas.Impl.Full.SA.DerivedVirtualClass.Hocolim
import ImplicitAtlas.Impl.Full.DR.RelativePairing.Restriction

/-!
# The zigzag (A.9.13)–(A.9.17) between partition cochains and rigid Čech cochains

Pardon v6, proof of Lemma A.9.12, pp. 133–135.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

instance finitePieceLabel (P : Pieces X) : Finite (PieceLabel P) :=
  Finite.of_injective _ PieceLabel.vertex_injective

/-! ### (A.9.13): partitions thickened by open sets -/

/-- A partition together with an open neighbourhood of the closure of each nonempty piece. -/
structure Thickening (X : Type) [TopologicalSpace X] where
  base : Pieces X
  U : PieceLabel base → Opens X
  sub : ∀ v : PieceLabel base, closure v.vertex.val ⊆ (U v : Set X)

instance : Preorder (Thickening X) where
  le a b := ∃ h : a.base ≤ b.base, ∀ w, b.U w ≤ a.U (PieceLabel.coarse h w)
  le_refl a := ⟨le_refl _, fun w => by rw [PieceLabel.coarse_refl]; exact le_rfl⟩
  le_trans a b c := fun ⟨h, e⟩ ⟨k, f⟩ => ⟨h.trans k, fun w => by
    have hc := congrFun (PieceLabel.coarse_coarse h k (h.trans k)) w
    exact (f w).trans ((e _).trans (le_of_eq (congrArg a.U hc)))⟩

variable [CompactSpace X]

/-- The intersection of the closures of the neighbourhoods. -/
def thickFace (a : Thickening X) (S : Finset (PieceLabel a.base)) : KSet X :=
  ⟨⋂ v ∈ S, closure (a.U v : Set X),
    (isClosed_biInter fun _ _ => isClosed_closure).isCompact⟩

theorem mem_thickFace (a : Thickening X) (S : Finset (PieceLabel a.base)) (x : X) :
    x ∈ (thickFace a S).1 ↔ ∀ v ∈ S, x ∈ closure (a.U v : Set X) := Set.mem_iInter₂

theorem thickFace_mono (a : Thickening X) (S T : Finset (PieceLabel a.base)) (h : S ⊆ T) :
    (thickFace a T).1 ⊆ (thickFace a S).1 := fun x hx =>
  (mem_thickFace a S x).mpr fun v hv => (mem_thickFace a T x).mp hx v (h hv)

theorem thickFace_coarse {a b : Thickening X} (h : a ≤ b) (S : Finset (PieceLabel b.base)) :
    (thickFace b S).1 ⊆ (thickFace a (S.image (PieceLabel.coarse h.choose))).1 := by
  intro x hx
  refine (mem_thickFace a _ x).mpr fun w hw => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  exact closure_mono (show (b.U v : Set X) ⊆ a.U (PieceLabel.coarse h.choose v) from
    h.choose_spec v) ((mem_thickFace b S x).mp hx v hv)

variable (G : HA.KComplex R X)

def thickCech (a : Thickening X) : CochainComplex (ModuleCat.{0} R) ℤ :=
  (faceSys G (thickFace a) (thickFace_mono a)).total

def thickStep {a b : Thickening X} (h : a ≤ b) : thickCech G a ⟶ thickCech G b :=
  (faceDatum G (thickFace a) (thickFace_mono a) (thickFace b) (thickFace_mono b)
    (PieceLabel.coarse h.choose) (thickFace_coarse h)).pullback

def thickFunctor : Thickening X ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj a := thickCech G a
  map f := thickStep G (leOfHom f)
  map_id a := faceDatum_id G _ _ _ (PieceLabel.coarse_refl _) _
  map_comp f g := (faceDatum_comp G _ _ _ _ _ _ (PieceLabel.coarse (leOfHom g).choose)
    (PieceLabel.coarse (leOfHom f).choose) _ (PieceLabel.coarse_coarse _ _ _) _ _ _).symm

/-- The colimit (A.9.13). -/
def thickColim : CochainComplex (ModuleCat.{0} R) ℤ := colimit (thickFunctor G)

def thickIn (a : Thickening X) : thickCech G a ⟶ thickColim G := colimit.ι (thickFunctor G) a

/-! ### The map to rigid Čech cochains -/

/-- The rigid cover `x ↦ U(piece of x)`. -/
def thickCover (a : Thickening X) : RigidCover X where
  U x := a.U (PieceLabel.of a.base x)
  isOpen x := (a.U _).isOpen
  finite_values := (Set.finite_range fun v : PieceLabel a.base => (a.U v : Set X)).subset
    (by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩)
  closedFiber W := by
    have h : {x : X | (a.U (PieceLabel.of a.base x) : Set X) = W} ⊆
        ⋃ v ∈ {v : PieceLabel a.base | (a.U v : Set X) = W}, v.vertex.val := by
      intro x hx
      exact Set.mem_iUnion₂.mpr ⟨_, hx, PieceLabel.mem_of a.base x⟩
    refine (closure_mono h).trans ?_
    rw [(Set.toFinite _).closure_biUnion]
    intro x hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    rw [← (show (a.U v : Set X) = W from hv)]
    exact a.sub v hxv

theorem thickCover_le {a b : Thickening X} (h : a ≤ b) : thickCover a ≤ thickCover b := by
  intro x
  have e := PieceLabel.coarse_of h.choose x
  change (b.U (PieceLabel.of b.base x) : Set X) ⊆ a.U (PieceLabel.of a.base x)
  rw [← e]
  exact h.choose_spec _

def rigidPiece (P : Pieces X) : RigidIndex X → PieceLabel P := fun x => PieceLabel.of P x

/-- The faces of a rigid cover finer than `thickCover a` sit inside the faces of `a`. -/
theorem thick_rigid (a : Thickening X) (V : RigidCover X) (hV : thickCover a ≤ V)
    (S : Finset (RigidIndex X)) :
    (rigidFaces V S).1 ⊆ (thickFace a (S.image (rigidPiece a.base))).1 := by
  intro x hx
  refine (mem_thickFace a _ x).mpr fun w hw => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  exact closure_mono (hV i) (hx i hi)

def alphaDatum (a : Thickening X) (V : RigidCover X) (hV : thickCover a ≤ V) :
    PullDatum (rigidPiece a.base) (faceSys G (rigidFaces V) (rigidFaces_antitone V))
      (faceSys G (thickFace a) (thickFace_mono a)) :=
  faceDatum G (thickFace a) (thickFace_mono a) (rigidFaces V) (rigidFaces_antitone V)
    (rigidPiece a.base) (thick_rigid a V hV)

def alphaAt (a : Thickening X) : thickCech G a ⟶ RigidCech.kCech G :=
  (alphaDatum G a (thickCover a) le_rfl).pullback ≫ RigidCech.kCechIn G (thickCover a)

theorem alphaAt_step {a b : Thickening X} (h : a ≤ b) :
    thickStep G h ≫ alphaAt G b = alphaAt G a := by
  have hle := thickCover_le h
  have h1 : thickStep G h ≫ (alphaDatum G b (thickCover b) le_rfl).pullback =
      (alphaDatum G a (thickCover b) hle).pullback := by
    refine faceDatum_comp G _ _ _ _ _ _ (rigidPiece b.base) (PieceLabel.coarse h.choose)
      (rigidPiece a.base) ?_ _ _ _
    funext x
    exact PieceLabel.coarse_of h.choose x
  have h2 : (alphaDatum G a (thickCover a) le_rfl).pullback ≫
        (RigidCech.kRefine G hle).total =
      (alphaDatum G a (thickCover b) hle).pullback := by
    have n := PullDatum.pullback_natural (alphaDatum G a (thickCover a) le_rfl)
      (alphaDatum G a (thickCover b) hle) (RigidCech.kRefine G hle)
      (FaceSystem.Hom.id (faceSys G (thickFace a) (thickFace_mono a))) (fun S => by
        change G.res _ _ _ ≫ G.res _ _ _ = 𝟙 _ ≫ G.res _ _ _
        rw [G.res_comp, Category.id_comp])
    rw [FaceSystem.Hom.total_id, Category.id_comp] at n
    exact n.symm
  unfold alphaAt
  rw [← Category.assoc, h1, ← h2, Category.assoc, RigidCech.kCechIn_refine]

/-- The comparison `α` from (A.9.13) to rigid Čech cochains. -/
def alpha : thickColim G ⟶ RigidCech.kCech G :=
  colimit.desc (thickFunctor G)
    { pt := RigidCech.kCech G
      ι :=
        { app := fun a => alphaAt G a
          naturality := fun _ _ f => (alphaAt_step G (leOfHom f)).trans (Category.comp_id _).symm } }

theorem thickIn_alpha (a : Thickening X) : thickIn G a ≫ alpha G = alphaAt G a :=
  colimit.ι_desc _ _

/-! ### The map to the colimit over partitions -/

theorem piece_thick (a : Thickening X) (S : Finset (PieceLabel a.base)) :
    (pieceFace a.base S).1 ⊆ (thickFace a (S.image id)).1 := by
  rw [Finset.image_id]
  intro x hx
  exact (mem_thickFace a S x).mpr fun v hv =>
    subset_closure (a.sub v ((mem_pieceFace a.base S x).mp hx v hv))

def betaDatum (a : Thickening X) :
    PullDatum id (faceSys G (pieceFace a.base) (pieceFace_mono a.base))
      (faceSys G (thickFace a) (thickFace_mono a)) :=
  faceDatum G (thickFace a) (thickFace_mono a) (pieceFace a.base) (pieceFace_mono a.base) id
    (piece_thick a)

theorem betaDatum_step {a b : Thickening X} (h : a ≤ b) :
    thickStep G h ≫ (betaDatum G b).pullback =
      (betaDatum G a).pullback ≫ partStep G h.choose := by
  have hc : ∀ S : Finset (PieceLabel b.base),
      (pieceFace b.base S).1 ⊆ (thickFace a (S.image (PieceLabel.coarse h.choose))).1 := by
    intro S x hx
    refine (mem_thickFace a _ x).mpr fun w hw => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact subset_closure (a.sub _ (closure_mono (PieceLabel.subset_coarse h.choose v)
      ((mem_pieceFace b.base S x).mp hx v hv)))
  refine (faceDatum_comp G _ _ _ _ _ _ id (PieceLabel.coarse h.choose)
    (PieceLabel.coarse h.choose) rfl _ _ hc).trans ?_
  exact (faceDatum_comp G _ _ _ _ _ _ (PieceLabel.coarse h.choose) id
    (PieceLabel.coarse h.choose) rfl _ _ hc).symm

/-- The comparison `β` from (A.9.13) to (A.9.14). -/
def beta : thickColim G ⟶ partColim G :=
  colimit.desc (thickFunctor G)
    { pt := partColim G
      ι :=
        { app := fun a => (betaDatum G a).pullback ≫ partIn G a.base
          naturality := fun a b f => by
            change thickStep G (leOfHom f) ≫ (betaDatum G b).pullback ≫ partIn G b.base =
              ((betaDatum G a).pullback ≫ partIn G a.base) ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, betaDatum_step, Category.assoc,
              partStep_in] } }

theorem thickIn_beta (a : Thickening X) :
    thickIn G a ≫ beta G = (betaDatum G a).pullback ≫ partIn G a.base :=
  colimit.ι_desc _ _

/-! ### (A.9.16) for sections locally constant in frames, and the map `γ` -/

/-- A morphism of compact module presheaves, placed in degree zero. -/
def singleMap {G H : HA.CompactModule R X} (u : G.Hom H) :
    HA.KArrow (RigidCech.singleK G) (RigidCech.singleK H) where
  app K := (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
    (u.app (Opposite.op K))
  naturality K L h := by
    dsimp only [RigidCech.singleK]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact u.naturality (homOfLE (show L ≤ K from h)).op

section Frames
variable {F : HA.CompactModule R X} (B : AdaptedPartition R X) (a : DR.Frames F B.base)

/-- The partition Čech complexes of the sections constant in the frames, over the refinements. -/
def frameSystem : B.Refines ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  B.forget.monotone.functor ⋙ partFunctor (RigidCech.singleK a.Fpre)

/-- The complex (A.9.17). -/
def complex917 : CochainComplex (ModuleCat.{0} R) ℤ := Hocolim.hocolim (frameSystem B a)

def gammaCocone : Cocone (frameSystem B a) where
  pt := partColim (RigidCech.singleK F)
  ι :=
    { app := fun P => partMap (singleMap a.inclusion) P.val ≫ partIn (RigidCech.singleK F) P.val
      naturality := fun P Q f => by
        have h : P.val ≤ Q.val := leOfHom f
        change partStep (RigidCech.singleK a.Fpre) h ≫
            partMap (singleMap a.inclusion) Q.val ≫ partIn (RigidCech.singleK F) Q.val =
          (partMap (singleMap a.inclusion) P.val ≫ partIn (RigidCech.singleK F) P.val) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, ← partMap_step, Category.assoc, partStep_in] }

/-- The comparison `γ` from (A.9.17) to (A.9.14). -/
def gamma : complex917 B a ⟶ partColim (RigidCech.singleK F) :=
  Hocolim.aug (frameSystem B a) (gammaCocone B a)

end Frames

/-! ### Restriction of rigid Čech cochains along a map of compact spaces -/

section Along
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space X] (i : C(Y, X))

/-- Images of compact sets. -/
def imageMap : KSet Y →o KSet X where
  toFun K := ⟨i '' K.1, K.2.image i.continuous⟩
  monotone' _ _ h := Set.image_mono h

variable {F : HA.CompactModule R X} {H : HA.CompactModule R Y} (φ : (F.along (imageMap i)).Hom H)

/-- `F(K) → F(i(i⁻¹K)) → H(i⁻¹K)`. -/
def alongArrow : HA.KArrow (RigidCech.singleK F) (RigidCech.kPush i (RigidCech.singleK H)) where
  app K := (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
    (F.res K (imageMap i (inverseCompact i K)) (Set.image_preimage_subset i K.1) ≫
      φ.app (Opposite.op (inverseCompact i K)))
  naturality K L h := by
    change (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
          (F.res K L h) ≫ (HomologicalComplex.single _ _ 0).map _ =
      (HomologicalComplex.single _ _ 0).map _ ≫
        (HomologicalComplex.single _ _ 0).map (H.res (inverseCompact i K) (inverseCompact i L)
          (Set.preimage_mono h))
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    have n : F.res (imageMap i (inverseCompact i K)) (imageMap i (inverseCompact i L))
          (Set.image_mono (Set.preimage_mono h)) ≫ φ.app (Opposite.op (inverseCompact i L)) =
        φ.app (Opposite.op (inverseCompact i K)) ≫
          H.res (inverseCompact i K) (inverseCompact i L) (Set.preimage_mono h) :=
      φ.naturality (homOfLE (show inverseCompact i L ≤ inverseCompact i K from
        Set.preimage_mono h)).op
    rw [Category.assoc, ← n, ← Category.assoc, ← Category.assoc, F.res_comp, F.res_comp]

/-- Restriction of compact Čech cochains along `i`, with the change of coefficients `φ`. -/
def cechAlong : DR.compactCech F ⟶ DR.compactCech H :=
  kMap (alongArrow i φ) ≫ RigidCech.kCechPull i (RigidCech.singleK H)

end Along

end ImplicitAtlas.Full.SA
end
