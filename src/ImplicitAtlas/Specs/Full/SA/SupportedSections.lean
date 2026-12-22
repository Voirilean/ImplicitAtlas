import ImplicitAtlas.Specs.Full.SA.RigidCechIndex

/-! The coefficient replacement in Pardon, Definition A.9.2, equation (A.9.1). -/
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [T2Space X]

/-- The open complement of a compact subset of a Hausdorff space. -/
def openCompl (K : KSet X) : Opens X := ⟨K.valᶜ, K.property.isClosed.isOpen_compl⟩

variable (F : OpenPresheaf R X)

namespace Support

/-- Restriction from U to U minus K, expressed in the indexing opposite category. -/
def away (K : KSet X) (U : (Opens X)ᵒᵖ) :
    F.obj U ⟶ F.obj (op (U.unop ⊓ openCompl K)) :=
  F.map (homOfLE (inf_le_left : U.unop ⊓ openCompl K ≤ U.unop)).op

variable {K L : KSet X} {U V : (Opens X)ᵒᵖ}

/-- Simultaneously shrink the open set and enlarge the support. -/
def transport (h : K ≤ L) (f : U ⟶ V) : kernel (away F K U) ⟶ kernel (away F L V) :=
  let g : V.unop ⊓ openCompl L ≤ U.unop ⊓ openCompl K :=
    inf_le_inf (leOfHom f.unop) (fun _ hx hk => hx (h hk))
  kernel.map (away F K U) (away F L V) (F.map f) (F.map (homOfLE g).op) (by
    unfold away
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _))

@[reassoc (attr := simp)]
theorem transport_ι (h : K ≤ L) (f : U ⟶ V) :
    transport F h f ≫ kernel.ι (away F L V) = kernel.ι (away F K U) ≫ F.map f := by
  simp [transport]

/-- Sections supported on a fixed K, contravariant in opens. -/
def presheaf (K : KSet X) : OpenPresheaf R X where
  obj U := kernel (away F K U)
  map f := transport F (le_refl K) f
  map_id U := by
    apply (cancel_mono (kernel.ι (away F K U))).mp
    simp
  map_comp {U V W} f g := by
    apply (cancel_mono (kernel.ι (away F K W))).mp
    simp

/-- Change of support on each open set is induced by the identity of its sections. -/
def enlarge (h : K ≤ L) : presheaf F K ⟶ presheaf F L where
  app U := transport F h (𝟙 U)
  naturality U V f := by
    change transport F (le_refl K) f ≫ _ = _ ≫ transport F (le_refl L) f
    apply (cancel_mono (kernel.ι (away F L V))).mp
    simp

end Support

open Support

/-- Pardon A.9.2, the compact-indexed diagram of presheaves with support. -/
def supportedSections : KSet X ⥤ OpenPresheaf R X where
  obj K := presheaf F K
  map i := enlarge F (leOfHom i)
  map_id K := by
    apply NatTrans.ext
    funext U
    change transport F (le_refl K) (𝟙 U) = 𝟙 (kernel (away F K U))
    apply (cancel_mono (kernel.ι (away F K U))).mp
    simp
  map_comp {K L M} i j := by
    apply NatTrans.ext
    funext U
    change transport F (leOfHom (i ≫ j)) (𝟙 U) = transport F (leOfHom i) (𝟙 U) ≫ transport F (leOfHom j) (𝟙 U)
    apply (cancel_mono (kernel.ι (away F M U))).mp
    simp

/-- Forget the support condition. -/
def supportedInclusion (K : KSet X) : (supportedSections F).obj K ⟶ F where
  app U := kernel.ι (away F K U)
  naturality _ _ f := transport_ι F (le_refl K) f

/-- Enlarging the support does not change the underlying section. -/
theorem supportedInclusion_mono {K L : KSet X} (h : K ≤ L) :
    (supportedSections F).map (homOfLE h) ≫ supportedInclusion F L = supportedInclusion F K := by
  apply NatTrans.ext
  funext U
  change transport F h (𝟙 U) ≫ kernel.ι (away F L U) = kernel.ι (away F K U)
  simp

end ImplicitAtlas.Full.SA
end
