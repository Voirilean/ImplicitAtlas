import ImplicitAtlas.Specs.Full.SA.RigidOpenCech
import ImplicitAtlas.Specs.Full.SA.SupportedSections
import ImplicitAtlas.Specs.Full.SA.RigidKCech

/-!
# Rigid Čech complexes: sheaf coefficients, K-support, and compact presheaves

Pardon, `arXiv:1309.2370v6`, Definition A.9.2–3 and (A.9.1)–(A.9.2), pp. 130–131.

This module is the single entry point for the three rigid Čech complexes of a space `X`,
built from the rigid covers `RigidCover X` and their finite faces `S : Finset (RigidIndex X)`.
Each is the direct limit over rigid covers of the total complex of a face system.

* Sheaf coefficients, (A.9.1) (`RigidOpenCech`): `(sheafSystem F V).obj S = F(∩_{x∈S} U_x)`
  concentrated in degree zero; `sheafCech F = ⨆_V (sheafSystem F V).total`.
* Sections supported in a compact set `K ⊆ X` (this file): `(supportSystem F K V).obj S` is
  the kernel of `F(∩_{x∈S} U_x) → F(∩_{x∈S} U_x ∖ K)` concentrated in degree zero;
  `supportCech F K = ⨆_V (supportSystem F K V).total`, and `K ⊆ L` induces `supportMono F h`.
  The compactly supported complex is `compactSupportCech F = ⨆_K supportCech F K` over `KSet X`.
* Compact presheaf coefficients, (A.9.2) (`RigidKCech`): `(kSystem F V).obj S =
  F(∩_{x∈S} closure U_x)` and `kCech F = ⨆_V (kSystem F V).total`.

The relation with Pardon's HA is not discussed here.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section
namespace ImplicitAtlas.Full.SA

section Maps
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

/-- Two face-system homomorphisms agreeing on every face are equal. -/
theorem FaceSystem.Hom.ext_app {I : Type} {A B : FaceSystem R I} {u v : FaceSystem.Hom A B}
    (h : ∀ S, u.app S = v.app S) : u = v := by
  cases u
  cases v
  congr
  exact funext h

/-- A natural transformation of presheaves acts on every open in degree zero. -/
def openZeroMap {G H : OpenPresheaf R X} (α : G ⟶ H) :
    openSectionsZero G ⟶ openSectionsZero H where
  app U := (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (α.app U)
  naturality := by
    intro U V f
    change (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (G.map f) ≫
        (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (α.app V) =
      (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (α.app U) ≫
        (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (H.map f)
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, α.naturality]

/-- A natural transformation of presheaves acts facewise on the degree-zero system of `V`. -/
def sheafSystemMap {G H : OpenPresheaf R X} (α : G ⟶ H) (V : RigidCover X) :
    FaceSystem.Hom (sheafSystem G V) (sheafSystem H V) where
  app S := (openZeroMap α).app (op (rigidOpenFace V S))
  naturality S T h :=
    (openZeroMap α).naturality ((homOfLE (rigidOpenFace_antitone V (S := S) (T := T) h)).op)

theorem sheafSystemMap_id (G : OpenPresheaf R X) (V : RigidCover X) :
    sheafSystemMap (𝟙 G) V = FaceSystem.Hom.id (sheafSystem G V) :=
  FaceSystem.Hom.ext_app fun _S =>
    CategoryTheory.Functor.map_id (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0) _

theorem sheafSystemMap_comp {G H I : OpenPresheaf R X} (α : G ⟶ H) (β : H ⟶ I)
    (V : RigidCover X) :
    sheafSystemMap (α ≫ β) V = (sheafSystemMap α V).comp (sheafSystemMap β V) :=
  FaceSystem.Hom.ext_app fun _S =>
    CategoryTheory.Functor.map_comp (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0) _ _

/-- Refinement of rigid covers commutes with the action of a natural transformation. -/
theorem sheafRefine_comp_map {G H : OpenPresheaf R X} (α : G ⟶ H) {V W : RigidCover X}
    (h : V ≤ W) :
    (sheafRefine G h).comp (sheafSystemMap α W) = (sheafSystemMap α V).comp (sheafRefine H h) := by
  apply FaceSystem.Hom.ext_app
  intro S
  change (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
      (G.map (homOfLE (rigidOpenFace_refine h S)).op) ≫
      (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (α.app (op (rigidOpenFace W S))) =
    (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (α.app (op (rigidOpenFace V S))) ≫
      (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (H.map (homOfLE (rigidOpenFace_refine h S)).op)
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, α.naturality]

end Maps

section Support
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
variable [T2Space X]
variable (F : OpenPresheaf R X)

/-- (A.9.1) for sections supported in `K`: the degree-zero face system
`S ↦ ker (F(∩_{x∈S} U_x) → F(∩_{x∈S} U_x ∖ K))` of the rigid cover `V`. -/
def supportSystem (K : KSet X) (V : RigidCover X) : FaceSystem R (RigidIndex X) :=
  sheafSystem (Support.presheaf F K) V

theorem supportSystem_obj (K : KSet X) (V : RigidCover X) (S : Finset (RigidIndex X)) :
    (supportSystem F K V).obj S =
      (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj
        (kernel (F.map (homOfLE (inf_le_left : rigidOpenFace V S ⊓ openCompl K ≤
          rigidOpenFace V S)).op)) := rfl

/-- Restriction of supported sections along a refinement of rigid covers. -/
def supportRefine (K : KSet X) {V W : RigidCover X} (h : V ≤ W) :
    FaceSystem.Hom (supportSystem F K V) (supportSystem F K W) :=
  sheafRefine (Support.presheaf F K) h

/-- (A.9.1) with support in `K`: the diagram of total complexes over rigid covers. -/
def supportCechFunctor (K : KSet X) : RigidCover X ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  sheafCechFunctor (Support.presheaf F K)

/-- The Čech complex of sections supported in the compact set `K`: direct limit over
rigid covers. -/
def supportCech (K : KSet X) : CochainComplex (ModuleCat.{0} R) ℤ :=
  colimit (supportCechFunctor F K)

/-- The canonical map from a rigid cover into the `K`-supported Čech complex. -/
def supportCechIn (K : KSet X) (V : RigidCover X) :
    (supportSystem F K V).total ⟶ supportCech F K :=
  colimit.ι (supportCechFunctor F K) V

/-- Enlarging the support by `K ≤ K` is the identity. -/
theorem supportEnlarge_id (K : KSet X) :
    Support.enlarge F (le_refl K) = 𝟙 (Support.presheaf F K) :=
  (supportedSections F).map_id K

/-- Enlargement of support is functorial in the pair of compact sets. -/
theorem supportEnlarge_comp {K L M : KSet X} (h : K ≤ L) (g : L ≤ M) :
    Support.enlarge F (h.trans g) = Support.enlarge F h ≫ Support.enlarge F g :=
  (supportedSections F).map_comp (homOfLE h) (homOfLE g)

/-- Enlarging the support `K ⊆ L` gives a map of diagrams over rigid covers. -/
def supportNat {K L : KSet X} (h : K ≤ L) : supportCechFunctor F K ⟶ supportCechFunctor F L where
  app V := (sheafSystemMap (Support.enlarge F h) V).total
  naturality V W f := by
    change (sheafRefine (Support.presheaf F K) (leOfHom f)).total ≫
        (sheafSystemMap (Support.enlarge F h) W).total =
      (sheafSystemMap (Support.enlarge F h) V).total ≫
        (sheafRefine (Support.presheaf F L) (leOfHom f)).total
    rw [← FaceSystem.Hom.total_comp, ← FaceSystem.Hom.total_comp,
      sheafRefine_comp_map (Support.enlarge F h) (leOfHom f)]

theorem supportNat_id (K : KSet X) : supportNat F (le_refl K) = 𝟙 (supportCechFunctor F K) := by
  apply NatTrans.ext
  funext V
  change (sheafSystemMap (Support.enlarge F (le_refl K)) V).total =
    𝟙 ((sheafSystem (Support.presheaf F K) V).total)
  exact (congrArg FaceSystem.Hom.total (congrArg (sheafSystemMap · V) (supportEnlarge_id F K))).trans
    ((congrArg FaceSystem.Hom.total (sheafSystemMap_id (Support.presheaf F K) V)).trans
      (FaceSystem.Hom.total_id _))

theorem supportNat_comp {K L M : KSet X} (h : K ≤ L) (g : L ≤ M) :
    supportNat F h ≫ supportNat F g = supportNat F (h.trans g) := by
  apply NatTrans.ext
  funext V
  change (sheafSystemMap (Support.enlarge F h) V).total ≫
      (sheafSystemMap (Support.enlarge F g) V).total =
    (sheafSystemMap (Support.enlarge F (h.trans g)) V).total
  exact ((FaceSystem.Hom.total_comp _ _).symm.trans
      (congrArg FaceSystem.Hom.total
        (sheafSystemMap_comp (Support.enlarge F h) (Support.enlarge F g) V).symm)).trans
    (congrArg FaceSystem.Hom.total (congrArg (sheafSystemMap · V)
      (supportEnlarge_comp F h g).symm))

/-- Enlarging the support `K ⊆ L` induces a map of Čech complexes: on each rigid cover it is
the map of supported sections, extended to the direct limit. -/
def supportMono {K L : KSet X} (h : K ≤ L) : supportCech F K ⟶ supportCech F L :=
  colimit.desc (supportCechFunctor F K)
    { pt := supportCech F L
      ι := supportNat F h ≫ (colimit.cocone (supportCechFunctor F L)).ι }

theorem supportCechIn_supportMono {K L : KSet X} (h : K ≤ L) (V : RigidCover X) :
    supportCechIn F K V ≫ supportMono F h =
      (sheafSystemMap (Support.enlarge F h) V).total ≫ supportCechIn F L V :=
  colimit.ι_desc _ _

theorem supportMono_id (K : KSet X) : supportMono F (le_refl K) = 𝟙 (supportCech F K) := by
  refine colimit.hom_ext fun V => ?_
  calc supportCechIn F K V ≫ supportMono F (le_refl K)
      = (sheafSystemMap (Support.enlarge F (le_refl K)) V).total ≫ supportCechIn F K V :=
        supportCechIn_supportMono F (le_refl K) V
    _ = (sheafSystemMap (𝟙 (Support.presheaf F K)) V).total ≫ supportCechIn F K V :=
        congrArg (· ≫ supportCechIn F K V)
          (congrArg FaceSystem.Hom.total (congrArg (sheafSystemMap · V) (supportEnlarge_id F K)))
    _ = 𝟙 ((sheafSystem (Support.presheaf F K) V).total) ≫ supportCechIn F K V :=
      (congrArg (· ≫ supportCechIn F K V)
        (congrArg FaceSystem.Hom.total (sheafSystemMap_id (Support.presheaf F K) V))).trans
        (congrArg (· ≫ supportCechIn F K V)
          (FaceSystem.Hom.total_id (sheafSystem (Support.presheaf F K) V)))
    _ = supportCechIn F K V := Category.id_comp _
    _ = supportCechIn F K V ≫ 𝟙 (supportCech F K) := (Category.comp_id _).symm

theorem supportMono_comp {K L M : KSet X} (h : K ≤ L) (g : L ≤ M) :
    supportMono F h ≫ supportMono F g = supportMono F (h.trans g) := by
  refine colimit.hom_ext fun V => ?_
  calc supportCechIn F K V ≫ (supportMono F h ≫ supportMono F g)
      = (supportCechIn F K V ≫ supportMono F h) ≫ supportMono F g :=
        (Category.assoc _ _ _).symm
    _ = ((sheafSystemMap (Support.enlarge F h) V).total ≫ supportCechIn F L V) ≫
          supportMono F g :=
        congrArg (· ≫ supportMono F g) (supportCechIn_supportMono F h V)
    _ = (sheafSystemMap (Support.enlarge F h) V).total ≫
          (supportCechIn F L V ≫ supportMono F g) :=
        Category.assoc _ _ _
    _ = (sheafSystemMap (Support.enlarge F h) V).total ≫
          ((sheafSystemMap (Support.enlarge F g) V).total ≫ supportCechIn F M V) :=
        congrArg ((sheafSystemMap (Support.enlarge F h) V).total ≫ ·)
          (supportCechIn_supportMono F g V)
    _ = ((sheafSystemMap (Support.enlarge F h) V).total ≫
          (sheafSystemMap (Support.enlarge F g) V).total) ≫ supportCechIn F M V :=
        (Category.assoc _ _ _).symm
    _ = (sheafSystemMap (Support.enlarge F (h.trans g)) V).total ≫ supportCechIn F M V :=
        by
          have h1 := (FaceSystem.Hom.total_comp (sheafSystemMap (Support.enlarge F h) V)
            (sheafSystemMap (Support.enlarge F g) V)).symm
          have h2 := congrArg FaceSystem.Hom.total
            (sheafSystemMap_comp (Support.enlarge F h) (Support.enlarge F g) V).symm
          have h3 := congrArg FaceSystem.Hom.total
            (congrArg (sheafSystemMap · V) (supportEnlarge_comp F h g).symm)
          exact congrArg (· ≫ supportCechIn F M V) (h1.trans (h2.trans h3))
    _ = supportCechIn F K V ≫ supportMono F (h.trans g) :=
        (supportCechIn_supportMono F (h.trans g) V).symm

/-- `supportMono_comp` restated for composable morphisms of `KSet X`. -/
theorem supportMono_comp_hom {K L M : KSet X} (i : K ⟶ L) (j : L ⟶ M) :
    supportMono F (leOfHom (i ≫ j)) = supportMono F (leOfHom i) ≫ supportMono F (leOfHom j) :=
  (supportMono_comp F (leOfHom i) (leOfHom j)).symm

/-- The transition map of `compactSupportFunctor F` attached to a morphism of compact subsets. -/
def compactSupportMap {K L : KSet X} (i : K ⟶ L) : supportCech F K ⟶ supportCech F L :=
  supportMono F (leOfHom i)

theorem compactSupportMap_id (K : KSet X) : compactSupportMap F (𝟙 K) = 𝟙 (supportCech F K) :=
  supportMono_id F K

theorem compactSupportMap_comp {K L M : KSet X} (i : K ⟶ L) (j : L ⟶ M) :
    compactSupportMap F (i ≫ j) = compactSupportMap F i ≫ compactSupportMap F j :=
  supportMono_comp_hom F i j

/-- (A.9.2) The compactly supported Čech complexes, as a diagram over the compact subsets
of `X`. -/
def compactSupportFunctor : KSet X ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj K := supportCech F K
  map i := compactSupportMap F i
  map_id := compactSupportMap_id F
  map_comp i j := compactSupportMap_comp F i j

/-- (A.9.2) The compactly supported Čech complex: direct limit over the compact subsets. -/
def compactSupportCech : CochainComplex (ModuleCat.{0} R) ℤ :=
  colimit (compactSupportFunctor F)

/-- The canonical map from the `K`-supported Čech complex to the compactly supported one. -/
def compactSupportCechIn (K : KSet X) : supportCech F K ⟶ compactSupportCech F :=
  colimit.ι (compactSupportFunctor F) K

end Support

end ImplicitAtlas.Full.SA
end
