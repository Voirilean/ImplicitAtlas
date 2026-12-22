import ImplicitAtlas.Specs.Full.HA.NeighborhoodRestriction

/-! Pardon A.1.2–3 and A.3.5(i). The associated sheaf is realised by
families of stalk elements locally represented by presheaf sections. -/
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]
variable (F : OpenModule R X)

/-- Structure arrow at an open neighbourhood of a point. -/
def openGerm (U : Opens X) (x : X) (hx : x ∈ U) : F.obj U ⟶ openStalk F x :=
  colimit.ι (openAroundDiagram F {x}) (op ⟨U, Set.singleton_subset_iff.mpr hx⟩)

theorem openGerm_res {U V : Opens X} (h : V ≤ U) (x : X) (hx : x ∈ V)
    (a : F.obj U) : openGerm F V x hx (F.res U V h a) = openGerm F U x (h hx) a := by
  let A : OpenAround ({x} : Set X) := ⟨U, Set.singleton_subset_iff.mpr (h hx)⟩
  let B : OpenAround ({x} : Set X) := ⟨V, Set.singleton_subset_iff.mpr hx⟩
  exact ConcreteCategory.congr_hom
    (colimit.w (openAroundDiagram F {x}) (homOfLE (show B ≤ A from h)).op) a

abbrev GermFamily (U : Opens X) := ∀ x : U, openStalk F x.val

/-- Only agreement on U ∩ V is required. Restricting the witness to
that intersection gives a representative defined inside U. -/
def LocallyRepresented (U : Opens X) (s : GermFamily F U) : Prop :=
  ∀ x : U, ∃ (V : Opens X) (_ : x.val ∈ V) (a : F.obj V),
    ∀ (y : U) (hy : y.val ∈ V), s y = openGerm F V y.val hy a

def germSections (U : Opens X) : Submodule R (GermFamily F U) where
  carrier := {s | LocallyRepresented F U s}
  zero_mem' := by
    intro x
    exact ⟨U, x.property, 0, fun y hy => (map_zero (openGerm F U y.val hy).hom).symm⟩
  add_mem' := by
    intro s t hs ht x
    obtain ⟨V, hx, a, ha⟩ := hs x
    obtain ⟨W, hx', b, hb⟩ := ht x
    refine ⟨V ⊓ W, ⟨hx, hx'⟩, F.res V _ inf_le_left a + F.res W _ inf_le_right b, ?_⟩
    intro y hy
    rw [Pi.add_apply, map_add, openGerm_res, openGerm_res, ha y hy.1, hb y hy.2]
  smul_mem' := by
    intro r s hs x
    obtain ⟨V, hx, a, ha⟩ := hs x
    refine ⟨V, hx, r • a, ?_⟩
    intro y hy
    rw [Pi.smul_apply, map_smul, ha y hy]

def germSectionsRes {U V : Opens X} (h : V ≤ U) :
    germSections F U →ₗ[R] germSections F V where
  toFun s := ⟨fun x => s.val ⟨x.val, h x.property⟩, by
    intro x
    obtain ⟨W, hx, a, ha⟩ := s.property ⟨x.val, h x.property⟩
    exact ⟨W, hx, a, fun y hy => ha ⟨y.val, h y.property⟩ hy⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sheafifyOpen : OpenModule R X where
  obj U := ModuleCat.of R (germSections F U)
  res _ _ h := ModuleCat.ofHom (germSectionsRes F h)
  res_id _ := rfl
  res_comp _ _ _ _ _ := rfl

/-- Send a section to its family of germs. -/
def germFamilyMap (U : Opens X) : F.obj U →ₗ[R] germSections F U where
  toFun a := ⟨fun x => openGerm F U x.val x.property a,
    fun x => ⟨U, x.property, a, fun _ _ => rfl⟩⟩
  map_add' a b := Subtype.ext (funext fun x => map_add (openGerm F U x.val x.property).hom a b)
  map_smul' r a := Subtype.ext (funext fun x => map_smul (openGerm F U x.val x.property).hom r a)

def toSheafification : F.Hom (sheafifyOpen F) where
  app U := ModuleCat.ofHom (germFamilyMap F U.unop)
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext x
    exact openGerm_res F (leOfHom i.unop) x.val x.property a

variable {F} {G H : OpenModule R X}

theorem openGerm_map (u : F.Hom G) (U : Opens X) (x : X) (hx : x ∈ U) (a : F.obj U) :
    aroundStalkMap u {x} (openGerm F U x hx a) =
      openGerm G U x hx (u.app (op U) a) :=
  ConcreteCategory.congr_hom
    (aroundStalkMap_ι u {x} (op ⟨U, Set.singleton_subset_iff.mpr hx⟩)) a

def germSectionsMap (u : F.Hom G) (U : Opens X) :
    germSections F U →ₗ[R] germSections G U where
  toFun s := ⟨fun x => aroundStalkMap u {x.val} (s.val x), by
    intro x
    obtain ⟨V, hx, a, ha⟩ := s.property x
    refine ⟨V, hx, u.app (op V) a, ?_⟩
    intro y hy
    exact (congrArg (fun z => aroundStalkMap u {y.val} z) (ha y hy)).trans
      (openGerm_map u V y.val hy a)⟩
  map_add' a b := Subtype.ext (funext fun x => map_add (aroundStalkMap u {x.val}).hom (a.val x) (b.val x))
  map_smul' r a := Subtype.ext (funext fun x => map_smul (aroundStalkMap u {x.val}).hom r (a.val x))

def sheafifyOpenMap (u : F.Hom G) : (sheafifyOpen F).Hom (sheafifyOpen G) where
  app U := ModuleCat.ofHom (germSectionsMap u U.unop)
  naturality _ _ _ := rfl

theorem sheafifyOpenMap_id (D : OpenModule R X) :
    sheafifyOpenMap (𝟙 D.diagram) = 𝟙 (sheafifyOpen D).diagram := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  funext x
  exact ConcreteCategory.congr_hom (aroundStalkMap_id D {x.val}) (s.val x)

theorem sheafifyOpenMap_comp (u : F.Hom G) (v : G.Hom H) :
    sheafifyOpenMap (u ≫ v) = sheafifyOpenMap u ≫ sheafifyOpenMap v := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  funext x
  exact ConcreteCategory.congr_hom (aroundStalkMap_comp u v {x.val}) (s.val x)

theorem toSheafification_naturality (u : F.Hom G) :
    toSheafification F ≫ sheafifyOpenMap u = u ≫ toSheafification G := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext x
  exact openGerm_map u U.unop x.val x.property a

def sheafifyOpen_isSheaf (D : OpenModule R X) : Prop :=
  OpenSheafCondition (sheafifyOpen D)

def sheafification_universal (D E : OpenModule R X) (_hE : OpenSheafCondition E) : Prop :=
  ∀ u : D.Hom E, ∃! v : (sheafifyOpen D).Hom E, toSheafification D ≫ v = u

/-- Pointwise gluing of germs. The local representative around a point
can be taken from any cover member through that point. -/
theorem openSheafCondition_sheafifyOpen (D : OpenModule R X) :
    OpenSheafCondition (sheafifyOpen D) := by
  intro A U s hs
  let W : Opens X := ⨆ a, U a
  have cover : ∀ x : W, ∃ i, x.val ∈ U i := fun x => Opens.mem_iSup.mp x.property
  choose i hi using cover
  let g : GermFamily D W := fun x => (s (i x)).val ⟨x.val, hi x⟩
  have eqn (x : W) (j : A) (hx : x.val ∈ U j) :
      g x = (s j).val ⟨x.val, hx⟩ := by
    exact congrFun (congrArg Subtype.val (hs (i x) j)) ⟨x.val, hi x, hx⟩
  have localG : LocallyRepresented D W g := by
    intro x
    obtain ⟨V, hx, a, ha⟩ := (s (i x)).property ⟨x.val, hi x⟩
    refine ⟨V ⊓ U (i x), ⟨hx, hi x⟩, D.res V _ inf_le_left a, ?_⟩
    intro y hy
    rw [openGerm_res, eqn y (i x) hy.2]
    exact ha ⟨y.val, hy.2⟩ hy.1
  refine ⟨⟨g, localG⟩, ?_, ?_⟩
  · intro j
    apply Subtype.ext
    funext x
    exact eqn ⟨x.val, le_iSup U j x.property⟩ j x.property
  · intro t ht
    apply Subtype.ext
    funext x
    exact congrFun (congrArg Subtype.val (ht (i x))) ⟨x.val, hi x⟩

end ImplicitAtlas.Full.HA
end
