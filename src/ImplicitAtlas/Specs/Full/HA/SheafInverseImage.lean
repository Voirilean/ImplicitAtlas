import ImplicitAtlas.Specs.Full.HA.RawInverseImage
import ImplicitAtlas.Specs.Full.HA.Sheafification

/-! Pardon, A.1.1–3 and A.3.5(i). The inverse image on open sets
uses neighbourhoods of the whole image, followed by sheafification. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
variable (f : C(X,Y)) {F G H : OpenModule R Y}

/-- Keeping the presheaf interface allows subsequent use on tensors and restrictions. -/
def inverseOpen (F : OpenModule R Y) : OpenModule R X :=
  sheafifyOpen (rawInverseOpen f F)

/-- Sections are locally represented families of germs of the neighbourhood presheaf. -/
theorem inverseOpen_obj (F : OpenModule R Y) (U : Opens X) :
    (inverseOpen f F).obj U = ModuleCat.of R (germSections (rawInverseOpen f F) U) := rfl

def inverseOpenMap (u : F.Hom G) : (inverseOpen f F).Hom (inverseOpen f G) :=
  sheafifyOpenMap (rawInverseOpenMap f u)

theorem inverseOpenMap_id (F : OpenModule R Y) :
    inverseOpenMap f (𝟙 F.diagram) = 𝟙 (inverseOpen f F).diagram := by
  unfold inverseOpenMap
  rw [rawInverseOpenMap_id, sheafifyOpenMap_id]
  rfl

theorem inverseOpenMap_comp (u : F.Hom G) (v : G.Hom H) :
    inverseOpenMap f (u ≫ v) = inverseOpenMap f u ≫ inverseOpenMap f v := by
  unfold inverseOpenMap
  rw [rawInverseOpenMap_comp, sheafifyOpenMap_comp]

/-- The canonical arrow, before and after applying a map of coefficients. -/
def toInverseOpen (F : OpenModule R Y) : (rawInverseOpen f F).Hom (inverseOpen f F) :=
  toSheafification (rawInverseOpen f F)

theorem toInverseOpen_naturality (u : F.Hom G) :
    toInverseOpen f F ≫ inverseOpenMap f u = rawInverseOpenMap f u ≫ toInverseOpen f G :=
  toSheafification_naturality (rawInverseOpenMap f u)

/-- The gluing condition holds for the output even on presheaf inputs. -/
theorem openSheafCondition_inverseOpen (F : OpenModule R Y) :
    OpenSheafCondition (inverseOpen f F) :=
  openSheafCondition_sheafifyOpen (rawInverseOpen f F)

def inverseOpen_preservesSheaves : Prop :=
  ∀ D : OpenModule R Y, OpenSheafCondition D → OpenSheafCondition (inverseOpen f D)

theorem inverseOpen_preservesSheaves_proof : inverseOpen_preservesSheaves (R := R) f :=
  fun D _ => openSheafCondition_inverseOpen f D

/-- The universal property requested of this particular sheafification.
The map in the factorization is fixed, not quantified as additional data. -/
def inverseOpen_universal (F : OpenModule R Y) : Prop :=
  ∀ E : OpenModule R X, OpenSheafCondition E →
    ∀ u : (rawInverseOpen f F).Hom E, ∃! v : (inverseOpen f F).Hom E,
      toInverseOpen f F ≫ v = u

theorem inverseOpen_universal_iff (F : OpenModule R Y) :
    inverseOpen_universal f F ↔ ∀ (E : OpenModule R X) (h : OpenSheafCondition E),
      sheafification_universal (rawInverseOpen f F) E h := Iff.rfl

/-- A section over V pulls back to U whenever f(U) lies in V. -/
def inverseOpenSection (F : OpenModule R Y) (U : Opens X) (V : Opens Y)
    (h : f '' U.1 ⊆ V.1) : F.obj V ⟶ (inverseOpen f F).obj U :=
  colimit.ι (openAroundDiagram F (f '' U.1)) (op ⟨V,h⟩) ≫
    (toInverseOpen f F).app (op U)

theorem inverseOpenSection_naturality (u : F.Hom G) (U : Opens X) (V : Opens Y)
    (h : f '' U.1 ⊆ V.1) :
    inverseOpenSection f F U V h ≫ (inverseOpenMap f u).app (op U) =
      u.app (op V) ≫ inverseOpenSection f G U V h := by
  have e := NatTrans.congr_app (toInverseOpen_naturality f u) (op U)
  simp only [NatTrans.comp_app] at e
  unfold inverseOpenSection
  rw [Category.assoc, e, ← Category.assoc, rawInverseOpenMap_app,
    aroundStalkMap_ι, Category.assoc]

theorem inverseOpenSection_res (F : OpenModule R Y) {U U' : Opens X} (i : U' ≤ U)
    (V : Opens Y) (h : f '' U.1 ⊆ V.1) :
    inverseOpenSection f F U V h ≫ (inverseOpen f F).res U U' i =
      inverseOpenSection f F U' V ((Set.image_mono (show U'.1 ⊆ U.1 from i)).trans h) := by
  have e : (rawInverseOpen f F).res U U' i ≫ (toInverseOpen f F).app (op U') =
      (toInverseOpen f F).app (op U) ≫ (inverseOpen f F).res U U' i :=
    (toInverseOpen f F).naturality (homOfLE i).op
  unfold inverseOpenSection
  rw [Category.assoc, ← e, ← Category.assoc, rawInverseOpen_res, aroundRes_ι]
  rfl

theorem inverseOpenSection_representative (F : OpenModule R Y) (U : Opens X)
    {V V' : Opens Y} (i : V' ≤ V) (h : f '' U.1 ⊆ V'.1) :
    F.res V V' i ≫ inverseOpenSection f F U V' h =
      inverseOpenSection f F U V (h.trans (show V'.1 ⊆ V.1 from i)) := by
  let A : OpenAround (f '' U.1) := ⟨V,h.trans (show V'.1 ⊆ V.1 from i)⟩
  let B : OpenAround (f '' U.1) := ⟨V',h⟩
  unfold inverseOpenSection
  rw [← Category.assoc]
  exact congrArg (fun t => t ≫ (toInverseOpen f F).app (op U))
    (colimit.w (openAroundDiagram F (f '' U.1)) (homOfLE (show B ≤ A from i)).op)

/-- Separatedness for a cover presented as an equality of opens. -/
private theorem separated {E : OpenModule R X} (hE : OpenSheafCondition E)
    {U : Opens X} {I : Type} (V : I → Opens X) (h : ∀ i, V i ≤ U)
    (cover : (⨆ i, V i) = U) (a b : E.obj U)
    (hab : ∀ i, E.res U (V i) (h i) a = E.res U (V i) (h i) b) : a = b := by
  subst U
  let t := fun i => E.res _ (V i) (h i) a
  have compat (i j : I) :
      E.res (V i) (V i ⊓ V j) inf_le_left (t i) =
      E.res (V j) (V i ⊓ V j) inf_le_right (t j) :=
    (ConcreteCategory.congr_hom (E.res_comp _ _ _ (h i) inf_le_left) a).trans
      (ConcreteCategory.congr_hom (E.res_comp _ _ _ (h j) inf_le_right) a).symm
  exact (hE I V t compat).unique (fun _ => rfl) (fun i => (hab i).symm)

/-- Uniqueness in the sheafification universal property, for an arbitrary
presheaf. Each family is in the image of the unit after restriction to a cover. -/
theorem toSheafification_hom_ext {D E : OpenModule R X} (hE : OpenSheafCondition E)
    {u v : (sheafifyOpen D).Hom E}
    (h : toSheafification D ≫ u = toSheafification D ≫ v) : u = v := by
  apply NatTrans.ext
  funext A
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  let U := A.unop
  change (sheafifyOpen D).obj U at s
  choose W hx t ht using s.property
  let V := fun x : U => U ⊓ W x
  have hi (x : U) : V x ≤ U := inf_le_left
  have hv : (⨆ x, V x) = U := by
    refine le_antisymm (iSup_le hi) ?_
    intro x hxu
    exact Opens.mem_iSup.mpr ⟨⟨x,hxu⟩,hxu,hx ⟨x,hxu⟩⟩
  apply separated hE V hi hv
  intro x
  let a := D.res (W x) (V x) inf_le_right (t x)
  have rep : (sheafifyOpen D).res U (V x) (hi x) s =
      (toSheafification D).app (op (V x)) a := by
    apply Subtype.ext
    funext y
    exact (ht x ⟨y.val,y.property.1⟩ y.property.2).trans
      (openGerm_res D (show V x ≤ W x from inf_le_right) y.val y.property (t x)).symm
  have eqn (w : (sheafifyOpen D).Hom E) :
      E.res U (V x) (hi x) (w.app A s) =
        (toSheafification D ≫ w).app (op (V x)) a := by
    exact (ConcreteCategory.congr_hom (w.naturality (homOfLE (hi x)).op) s).symm.trans
      (congrArg (fun z => w.app (op (V x)) z) rep)
  exact (eqn u).trans ((ConcreteCategory.congr_hom (NatTrans.congr_app h (op (V x))) a).trans
    (eqn v).symm)

theorem toInverseOpen_hom_ext {E : OpenModule R X} (hE : OpenSheafCondition E)
    {u v : (inverseOpen f F).Hom E} (h : toInverseOpen f F ≫ u = toInverseOpen f F ≫ v) :
    u = v :=
  toSheafification_hom_ext (D := rawInverseOpen f F) hE h

end ImplicitAtlas.Full.HA
end
