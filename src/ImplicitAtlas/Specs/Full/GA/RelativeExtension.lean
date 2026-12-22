import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.HA.OpenExtensionByZero

/-! Pardon, Definition 4.1.3, (4.4.2) and Definition A.6.2.
Relative orientation coefficients, their sections, and the stalk sequence.
The arrows are parameters here. Their construction needs boundary orientation data. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
variable (A : Atlas X ι d) (O : OrientationSystem X R)

/-- Complement of the atlas boundary, not the interior of X in an ambient space. -/
def interiorOpens : Opens X := ⟨A.boundaryᶜ, A.boundary_closed.isOpen_compl⟩

def interiorInclusion : C(↥(interiorOpens A), X) := HA.openInclusion (interiorOpens A)

theorem interiorInclusion_isOpenEmbedding : Topology.IsOpenEmbedding (interiorInclusion A) :=
  (interiorOpens A).isOpen.isOpenEmbedding_subtypeVal

def boundaryInclusion : C(↥A.boundary, X) := ⟨Subtype.val, continuous_subtype_val⟩

def interiorOpen : HA.OpenModule R (interiorOpens A) :=
  HA.restrictOpen O.openModule (interiorOpens A)

/-- Definition 4.1.3, exceptional pushforward of the restriction to the interior. -/
def relativeOpen : HA.OpenModule R X :=
  HA.extensionByZero (interiorInclusion A) (interiorInclusion_isOpenEmbedding A)
    (interiorOpen A O)

theorem relativeOpen_sheaf : HA.OpenSheafCondition (relativeOpen A O) :=
  HA.openSheafCondition_extensionByZero (interiorInclusion A)
    (interiorInclusion_isOpenEmbedding A)
    (HA.openSheafCondition_restrictOpen O.openModule (interiorOpens A))

/-- The image on each open is exactly the locally represented families
of germs vanishing along the boundary. -/
def RelativeOpenSections (φ : (relativeOpen A O).Hom O.openModule) : Prop :=
  (∀ U : Opens X, ∀ a : (relativeOpen A O).obj U, IsRelativeSection O A.boundary U.1
      (fun x : ↥U.1 => HA.openGerm O.openModule U x.val x.property (φ.app (Opposite.op U) a)))
  ∧ ∀ U : Opens X, ∀ s : ∀ x : ↥U.1, O.fiber x.val,
    IsRelativeSection O A.boundary U.1 s →
    ∃ a : (relativeOpen A O).obj U, ∀ x : ↥U.1,
      HA.openGerm O.openModule U x.val x.property (φ.app (Opposite.op U) a) = s x

/-- Evaluate a section over a compact set by first mapping its neighborhood
class along φ and then taking the germ at the given point. -/
def relativeCompactGerms (φ : (relativeOpen A O).Hom O.openModule) (K : KSet X)
    (a : (HA.alphaToCompact (relativeOpen A O)).obj K) (x : ↥K.1) : O.fiber x.val :=
  HA.aroundRes O.openModule (Set.singleton_subset_iff.mpr x.property)
    (HA.aroundStalkMap φ K.1 a)

/-- The corresponding image description for the compact-set diagram (A.1.6). -/
def RelativeCompactSections (φ : (relativeOpen A O).Hom O.openModule) : Prop :=
  (∀ K : KSet X, ∀ a : (HA.alphaToCompact (relativeOpen A O)).obj K,
    IsRelativeSection O A.boundary K.1 (relativeCompactGerms A O φ K a))
  ∧ ∀ K : KSet X, ∀ s : ∀ x : ↥K.1, O.fiber x.val,
    IsRelativeSection O A.boundary K.1 s →
    ∃ a : (HA.alphaToCompact (relativeOpen A O)).obj K,
      ∀ x : ↥K.1, relativeCompactGerms A O φ K a x = s x

/-- (4.4.2) is short exact on stalks, without requiring right exactness
on sections of an arbitrary open set. -/
def RelativeStalkExact (Obd : OrientationSystem ↥A.boundary R)
    (φ : (relativeOpen A O).Hom O.openModule)
    (ψ : O.openModule.Hom (HA.directOpen (boundaryInclusion A) Obd.openModule)) : Prop :=
  ∀ x : X, Function.Injective ⇑(HA.aroundStalkMap φ {x})
    ∧ Function.Exact ⇑(HA.aroundStalkMap φ {x}) ⇑(HA.aroundStalkMap ψ {x})
    ∧ Function.Surjective ⇑(HA.aroundStalkMap ψ {x})

omit [CompactSpace X] [T2Space X] in
private theorem stalk_zero_of_local_vanishing (F : HA.OpenModule R X) (x : X)
    (h : ∀ (U : Opens X), x ∈ U → ∀ a : F.obj U,
      ∃ (V : Opens X) (_ : x ∈ V) (i : V ≤ U), F.res U V i a = 0) :
    Subsingleton (HA.openStalk F x) := by
  have he : 𝟙 (HA.openStalk F x) = 0 := by
    apply colimit.hom_ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have hx : x ∈ j.unop.val := Set.singleton_subset_iff.mp j.unop.property
    obtain ⟨V,hV,i,hi⟩ := h j.unop.val hx a
    change HA.openGerm F j.unop.val x hx a = 0
    rw [← HA.openGerm_res F i x hV a, hi, map_zero]
  have hz (a : HA.openStalk F x) : a = 0 := ConcreteCategory.congr_hom he a
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- At boundary points the defining neighborhood condition kills every germ. -/
theorem relativeOpen_stalk_boundary {x : X} (hx : x ∈ A.boundary) :
    Subsingleton (HA.openStalk (relativeOpen A O) x) := by
  apply stalk_zero_of_local_vanishing
  intro U hU a
  have ho : x ∉ Set.range (interiorInclusion A) := by
    rintro ⟨y, rfl⟩
    exact y.property hx
  obtain ⟨V,hV,i,hi⟩ := a.property x hU ho
  exact ⟨V,hV,i,Subtype.ext hi⟩

/-- The empty covering forces sections on an empty open to vanish. -/
private theorem sections_empty {Y : Type} [TopologicalSpace Y] (F : HA.OpenModule R Y)
    (h : HA.OpenSheafCondition F) (W : Opens Y) (hw : ∀ y : Y, y ∉ W) :
    Subsingleton (F.obj W) := by
  have e : W = ⨆ _ : Empty, (⊥ : Opens Y) := by
    ext y
    simp [hw y]
  rw [e]
  obtain ⟨t,_,uniq⟩ := h Empty (fun _ => ⊥) (fun a => nomatch a) (fun a => nomatch a)
  exact ⟨fun a b => (uniq a (fun i => nomatch i)).trans (uniq b (fun i => nomatch i)).symm⟩

theorem boundaryDirect_stalk_interior (Obd : OrientationSystem ↥A.boundary R)
    {x : X} (hx : x ∉ A.boundary) :
    Subsingleton (HA.openStalk (HA.directOpen (boundaryInclusion A) Obd.openModule) x) := by
  apply stalk_zero_of_local_vanishing
  intro U hU a
  refine ⟨U ⊓ interiorOpens A, ⟨hU, hx⟩, inf_le_left, ?_⟩
  let W := Opens.comap (boundaryInclusion A) (U ⊓ interiorOpens A)
  haveI : Subsingleton (Obd.openModule.obj W) :=
    sections_empty Obd.openModule Obd.sheaf W (fun y hy => hy.2 y.property)
  exact @Subsingleton.elim (Obd.openModule.obj W) _ _ _

variable {A O} {Obd : OrientationSystem ↥A.boundary R}
  {φ : (relativeOpen A O).Hom O.openModule}
  {ψ : O.openModule.Hom (HA.directOpen (boundaryInclusion A) Obd.openModule)}

/-- The interior stalk of the relative sheaf maps isomorphically to the ordinary one. -/
theorem RelativeStalkExact.interior (h : RelativeStalkExact A O Obd φ ψ)
    {x : X} (hx : x ∉ A.boundary) :
    Function.Bijective ⇑(HA.aroundStalkMap φ {x}) ∧ HA.aroundStalkMap ψ {x} = 0 := by
  haveI : Subsingleton (HA.aroundSections (HA.directOpen (boundaryInclusion A) Obd.openModule)
      {x}) := boundaryDirect_stalk_interior A Obd hx
  refine ⟨⟨(h x).1, fun b => ((h x).2.1 b).mp (Subsingleton.elim _ _)⟩, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  exact Subsingleton.elim _ _

/-- At the boundary the last map in (4.4.2) is an isomorphism on stalks. -/
theorem RelativeStalkExact.boundary (h : RelativeStalkExact A O Obd φ ψ)
    {x : X} (hx : x ∈ A.boundary) :
    Function.Bijective ⇑(HA.aroundStalkMap ψ {x}) := by
  refine ⟨?_, (h x).2.2⟩
  intro b c he
  have hz : HA.aroundStalkMap ψ {x} (b - c) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨a,ha⟩ := ((h x).2.1 _).mp hz
  have ha0 : a = 0 := (relativeOpen_stalk_boundary A O hx).elim _ _
  rw [ha0, map_zero] at ha
  exact sub_eq_zero.mp ha.symm

end ImplicitAtlas.Full.GA
end
