import ImplicitAtlas.Specs.Full.SA.PartitionNerve
import ImplicitAtlas.Specs.Full.SA.PullOrientation
import ImplicitAtlas.Specs.Full.SA.DerivedLimit

/-! Pardon A.9.9–11, pp. 132–133, (A.9.9).
The order chooses a basis, not an order of the partition as geometric data.
All maps below concern closed-cover nerves. Empty pieces give no generators. -/
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {P : Pieces X} {Q : Pieces Y} {U : Pieces Z} {p : ℕ}

def nerveOrder (P : Pieces X) : LinearOrder ↥P.parts :=
  by classical exact linearOrderOfSTO WellOrderingRel

/-- Map of nerves, allowed to collapse a simplex. -/
structure NerveArrow (P : Pieces X) (Q : Pieces Y) where
  vertex : ↥P.parts → ↥Q.parts
  face : ∀ {n : ℕ} (S : nerveFaces P n), ∃ y : Y, ∀ a ∈ S.val, y ∈ closure (vertex a).val

namespace NerveArrow

def identity (P : Pieces X) : NerveArrow P P := ⟨id, fun S => S.2.2⟩

def over (f : C(X,Y)) (v : ↥P.parts → ↥Q.parts)
    (h : ∀ a, Set.MapsTo f a.val (v a).val) : NerveArrow P Q where
  vertex := v
  face S := by
    obtain ⟨x,hx⟩ := S.2.2
    exact ⟨f x, fun a ha => (h a).closure f.continuous (hx a ha)⟩

def refine {P' : Pieces X} (h : P ≤ P') : NerveArrow P' P :=
  ⟨Pieces.coarseOf h, fun S => Pieces.coarseOf_face h S⟩

def pull (f : C(X,Y)) (Q : Pieces Y) : NerveArrow (Pieces.comap f Q) Q :=
  ⟨Pieces.comapVertex f Q, fun S => Pieces.comapVertex_face f.continuous Q S⟩

/-- Agreement only at actual vertices, not at a possible empty piece. -/
def Agree (a b : NerveArrow P Q) : Prop :=
  ∀ v, v.val.Nonempty → a.vertex v = b.vertex v

theorem agree_over (a b : NerveArrow P Q) (f : X → Y)
    (ha : ∀ v, Set.MapsTo f v.val (a.vertex v).val)
    (hb : ∀ v, Set.MapsTo f v.val (b.vertex v).val) : a.Agree b := by
  rintro v ⟨x,hx⟩
  apply Subtype.ext
  by_contra h
  exact Set.disjoint_left.mp (Q.pairwiseDisjoint (a.vertex v).2 (b.vertex v).2 h)
    (ha v hx) (hb v hx)

theorem actual_vertex (S : nerveFaces P p) (v : ↥P.parts) (h : v ∈ S.val) :
    v.val.Nonempty := by
  obtain ⟨x,hx⟩ := S.2.2
  by_contra hv
  have he : v.val = ∅ := Set.not_nonempty_iff_eq_empty.mp hv
  have hm := hx v h
  rw [he, closure_empty] at hm
  exact hm

variable (a : NerveArrow P Q)

def imageSet (S : nerveFaces P p) : Finset ↥Q.parts :=
  letI := nerveOrder Q
  S.val.image a.vertex

theorem image_meets (S : nerveFaces P p) :
    ∃ y : Y, ∀ b ∈ a.imageSet S, y ∈ closure b.val := by
  letI := nerveOrder Q
  obtain ⟨y,hy⟩ := a.face S
  refine ⟨y, fun b hb => ?_⟩
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (show b ∈ S.val.image a.vertex from hb)
  exact hy v hv

theorem image_card (S : nerveFaces P p) (h : Set.InjOn a.vertex S.val) :
    (a.imageSet S).card = p + 1 := by
  letI := nerveOrder Q
  exact (Finset.card_image_of_injOn h).trans S.2.1

def imageFace (S : nerveFaces P p) (h : Set.InjOn a.vertex S.val) : nerveFaces Q p :=
  ⟨a.imageSet S, a.image_card S h, a.image_meets S⟩

def comp (b : NerveArrow Q U) : NerveArrow P U where
  vertex := b.vertex ∘ a.vertex
  face S := by
    letI := nerveOrder Q
    have hn : S.val.Nonempty := Finset.card_pos.mp (by rw [S.2.1]; omega)
    have hp : 0 < (a.imageSet S).card := Finset.card_pos.mpr (hn.image a.vertex)
    let T : nerveFaces Q ((a.imageSet S).card - 1) :=
      ⟨a.imageSet S, by omega, a.image_meets S⟩
    obtain ⟨z,hz⟩ := b.face T
    exact ⟨z, fun v hv => hz (a.vertex v) (Finset.mem_image_of_mem _ hv)⟩

end NerveArrow

def nerveDelete (S : nerveFaces P (p+1)) (a : ↥S.val) : nerveFaces P p := by
  letI := nerveOrder P
  refine ⟨S.val.erase a.val, by rw [Finset.card_erase_of_mem a.2, S.2.1]; rfl, ?_⟩
  obtain ⟨x,hx⟩ := S.2.2
  exact ⟨x, fun v hv => hx v (Finset.mem_of_mem_erase hv)⟩

variable (R : Type) [CommRing R]

abbrev NerveGroup (P : Pieces X) (p : ℕ) := nerveFaces P p →₀ R

def nerveBoundary (P : Pieces X) (p : ℕ) :
    NerveGroup R P (p+1) →ₗ[R] NerveGroup R P p :=
  letI := nerveOrder P
  Finsupp.linearCombination R fun S : nerveFaces P (p+1) =>
    ∑ a : ↥S.val, Finsupp.single (nerveDelete S a) (faceSign R S.val a.val)

def nerveMap (a : NerveArrow P Q) (p : ℕ) :
    NerveGroup R P p →ₗ[R] NerveGroup R Q p := by
  classical
  letI := nerveOrder P
  letI := nerveOrder Q
  exact Finsupp.linearCombination R fun S : nerveFaces P p =>
    if h : Set.InjOn a.vertex S.val then
      Finsupp.single (a.imageFace S h) (pullSign a.vertex S.val : R)
    else 0


open CategoryTheory

/-- A coefficient system on the nerve, specified on vertices and edges.
The triangle rule is required only on simplices, not on all graph cycles. -/
structure NerveTransport (P : Pieces X) where
  fiber : ↥P.parts → ModuleCat.{0} R
  edge : ∀ a b : ↥P.parts, (closure a.val ∩ closure b.val).Nonempty → (fiber a ≅ fiber b)
  unit : ∀ a h, edge a a h = Iso.refl _
  triangle : ∀ (a b c : ↥P.parts) (x : X) (ha : x ∈ closure a.val) (hb : x ∈ closure b.val)
    (hc : x ∈ closure c.val),
    (edge a b ⟨x,ha,hb⟩).hom ≫ (edge b c ⟨x,hb,hc⟩).hom = (edge a c ⟨x,ha,hc⟩).hom

variable {R}

/-- A coefficient change over a map of nerves. -/
structure TransportMap (a : NerveArrow P Q) (F : NerveTransport R P) (G : NerveTransport R Q) where
  app : ∀ v, F.fiber v ⟶ G.fiber (a.vertex v)
  naturality : ∀ v w h k, (F.edge v w h).hom ≫ app w =
    app v ≫ (G.edge (a.vertex v) (a.vertex w) k).hom

end ImplicitAtlas.Full.SA
end
