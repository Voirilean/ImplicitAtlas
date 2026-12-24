import Mathlib
import ImplicitAtlas.Specs.Full.FA.CornerAtlas
import ImplicitAtlas.Impl.Full.FA.PosetOfStrata.Codimension
import ImplicitAtlas.Specs.Full.GA.OrientationDescent

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.2
(pp. 54–57): Definition 7.2.6 — coherent orientations on a flow category diagram with locally
orientable implicit atlas: global sections `ω(σ,p,q) ∈ Ḣ⁰(X(σ,p,q); o_{X(σ,p,q)})`, the
isomorphisms of orientation sheaves covering the product/face maps (7.2.2)–(7.2.3), the
transformation laws (7.2.4) `ω₁ × ω₂ = (−1)^{k+gr(p)} dω` and (7.2.5)
`−ω(σ̂,p,q) = (−1)^{k+gr(p)} dω(σ,p,q)` (the inner face carries one more minus sign than the
product), the boundary orientation `dω`, the Koszul rule of signs for the double boundary
((7.2.6)–(7.2.9)), coherent orientations on `H`-equivariant flow category diagrams (invariance
under `H`), and the pullback `f * ω`. Card FA03C (SPEC). Definitions and statements.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

open CategoryTheory
open scoped TensorProduct
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}

/-- `(−1)^k` (the signs `(−1)^{k+gr(p)}` of (7.2.4)–(7.2.5); it is `HA.shiftSign ℤ k`, see
`Impl/Full/FA/CoherentOrientation/Basic.lean`). -/
def paritySign (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

namespace CornerAtlas

variable {D : FlowCategoryDiagram Z P}

/-- The product map (7.2.2) `X(σ|[0…k],p,q) × X(σ|[k…n],q,r) → ∂X(σ,p,r)`. -/
def prodPoint (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (x : ↥(D.X.obj (t.left k q hl))) (y : ↥(D.X.obj (t.right k q hr))) : ↥(D.X.obj t) :=
  D.X.prod t k q hl hr
    ((TopCat.tensorHomeo (D.X.obj (t.left k q hl)) (D.X.obj (t.right k q hr))).symm (x, y))

/-- The face map (7.2.3) `X(σ|[0…k̂…n],p,q) → ∂X(σ,p,q)`. -/
def facePoint (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (x : ↥(D.X.obj (t.omit k h0 hn))) : ↥(D.X.obj t) := D.X.face t k h0 hn x

theorem level_prodPoint (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (x : ↥(D.X.obj (t.left k q hl))) (y : ↥(D.X.obj (t.right k q hr))) :
    (D.stratification t).level (prodPoint t k q hl hr x y) =
      FModule.Strata.product D.X t k q hl hr ((D.stratification (t.left k q hl)).level x)
        ((D.stratification (t.right k q hr)).level y) :=
  D.level_prod t k q hl hr x y

theorem level_facePoint (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (x : ↥(D.X.obj (t.omit k h0 hn))) :
    (D.stratification t).level (facePoint t k h0 hn x) =
      FModule.Strata.innerFace D.X t k h0 hn ((D.stratification (t.omit k h0 hn)).level x) :=
  D.level_face t k h0 hn x

/-- A genuine codimension-one incidence of supported factor decompositions.
The lower stratum coarsens to the upper one by exactly one product or
omitted-vertex operation, not by a reflexive or arbitrary comparison. -/
def FaceIncidence (t : FlowTriple P) (lower upper : D.X.Strata t) : Prop :=
  lower ≤ upper ∧ IsElementaryStep D lower upper ∧ lower.codim = upper.codim + 1

/-- The two boundary orders remove different actual normals and end at
one and the same supported codimension-two factor decomposition. -/
def BoundaryDiamond (t : FlowTriple P) (s s₁ s₁' s₂ : D.X.Strata t) : Prop :=
  FaceIncidence t s₁ s ∧ FaceIncidence t s₁' s ∧
    FaceIncidence t s₂ s₁ ∧ FaceIncidence t s₂ s₁' ∧ s₁ ≠ s₁'

/-- Top product stratum: its closure includes the deeper corners of
both factors, while the face itself still has codimension one. -/
def productFace (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : D.X.Supp (t.left k q hl)) (h₂ : D.X.Supp (t.right k q hr)) : D.X.Strata t :=
  FModule.Strata.product D.X t k q hl hr (FModule.Strata.top D.X _ h₁)
    (FModule.Strata.top D.X _ h₂)

def omittedFace (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) (h' : D.X.Supp (t.omit k h0 hn)) : D.X.Strata t :=
  FModule.Strata.innerFace D.X t k h0 hn (FModule.Strata.top D.X _ h')

theorem productFace_point_le (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : D.X.Supp (t.left k q hl)) (h₂ : D.X.Supp (t.right k q hr))
    (x : CornerSpace D (t.left k q hl) (FModule.Strata.top D.X _ h₁))
    (y : CornerSpace D (t.right k q hr) (FModule.Strata.top D.X _ h₂)) :
    (D.stratification t).level (prodPoint t k q hl hr x.val y.val) ≤ productFace t k q hl hr h₁ h₂ := by
  rw [level_prodPoint]
  exact FlowFactors.concat_mono x.property y.property

theorem omittedFace_point_le (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) (h' : D.X.Supp (t.omit k h0 hn))
    (x : CornerSpace D (t.omit k h0 hn) (FModule.Strata.top D.X _ h')) :
    (D.stratification t).level (facePoint t k h0 hn x.val) ≤ omittedFace t k h0 hn h' := by
  rw [level_facePoint]
  exact FlowFactors.insertVertex_mono x.property

/-- The actual product operation removes exactly one normal. -/
theorem productFace_incidence (t : FlowTriple P) (h : D.X.Supp t)
    (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : D.X.Supp (t.left k q hl)) (h₂ : D.X.Supp (t.right k q hr)) :
    FaceIncidence t (productFace t k q hl hr h₁ h₂) (FModule.Strata.top D.X t h) := by
  refine ⟨FModule.Strata.le_top D.X t h _, ⟨FlowFactors.toTop _, Or.inl (FModule.Strata.product_top_step D.X t k q hl hr h₁ h₂)⟩, ?_⟩
  unfold productFace
  rw [FModule.Strata.codim_product]
  change (FlowFactors.top _).codim + (FlowFactors.top _).codim + 1 = (FlowFactors.top t).codim + 1
  simp [FlowFactors.codim_top]

theorem omittedFace_incidence (t : FlowTriple P) (h : D.X.Supp t)
    (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h' : D.X.Supp (t.omit k h0 hn)) :
    FaceIncidence t (omittedFace t k h0 hn h') (FModule.Strata.top D.X t h) := by
  refine ⟨FModule.Strata.le_top D.X t h _, ⟨FlowFactors.toTop _, Or.inr (FModule.Strata.innerFace_top_step D.X t k h0 hn h')⟩, ?_⟩
  unfold omittedFace
  rw [FModule.Strata.codim_innerFace]
  change (FlowFactors.top _).codim + 1 = (FlowFactors.top t).codim + 1
  simp [FlowFactors.codim_top]

/-- Definition 7.2.6: a set of coherent orientations on a flow category diagram with locally
orientable implicit atlas `A` (on the closed strata `CornerSpace D t s = X(σ,p,q)_{≤s}`). -/
structure CoherentOrientation (A : CornerAtlas D) where
  /-- The orientation sheaves `o_{X(σ,p,q)_{≤s}}` used as orientation data by the implicit
  atlases `A(σ,p,q)_{≥s}` (Definition 7.2.4); `o_{X(σ,p,q)} := o_{X(σ,p,q)_{≤s_top}}`. -/
  O : ∀ (t : FlowTriple P) (s : D.X.Strata t), GA.OrientationSystem (CornerSpace D t s) ℤ
  /-- The implicit atlas `A(σ,p,q)_{≥s}` uses `o_{X(σ,p,q)_{≤s}}` as its orientation data. -/
  isOrientation : ∀ (t : FlowTriple P) (s : D.X.Strata t),
    GA.OrientationIdentification (A.atlas t s).atlas ℤ (O t s)
  /-- The orientation identification is compatible with the actual chart
  transitions, rather than a collection of unrelated fibre identifications. -/
  orientationCompatible : ∀ (t : FlowTriple P) (s : D.X.Strata t),
    GA.CompatibleIdentification (A.atlas t s).atlas ℤ (O t s) (isOrientation t s)
  /-- The implicit atlas is locally orientable (Definition 7.2.6). -/
  locallyOrientable : ∀ (t : FlowTriple P) (s : D.X.Strata t), GA.LocallyOrientable (A.atlas t s).atlas
  /-- The boundary orientation operator `d`: the orientation induced by a section `ν` of
  `o_{X(σ,p,q)_{≤s}}` on a closed substratum `X(σ,p,q)_{≤s'}` with `s' ≤ s` ("the boundary
  orientation induced by", Definition 7.2.6), canonical from the orientation data of the
  cell-like stratification. -/
  d : ∀ (t : FlowTriple P) (s : D.X.Strata t),
    (∀ x : CornerSpace D t s, ↥((O t s).fiber x)) →
    ∀ (s' : D.X.Strata t), s' ≤ s → ∀ (x' : ↥(D.X.obj t)) (hx' : (D.stratification t).level x' ≤ s'),
      ↥((O t s').fiber ⟨x', hx'⟩)
  /-- At an actual elementary face the induced boundary orientation is
  a fibrewise linear isomorphism: the outward-normal orientation has
  been removed. Arbitrary values of the totalized `d` outside such
  incidences are not part of the boundary laws. -/
  boundaryIso : ∀ (t : FlowTriple P) (s s' : D.X.Strata t) (h : FaceIncidence t s' s)
    (x : D.X.obj t) (hx : (D.stratification t).level x ≤ s'),
    ↥((O t s).fiber ⟨x, hx.trans h.1⟩) ≃ₗ[ℤ] ↥((O t s').fiber ⟨x,hx⟩)
  boundaryReadout : ∀ (t : FlowTriple P) (s s' : D.X.Strata t)
    (h : FaceIncidence t s' s) (ν : ∀ x : CornerSpace D t s, ↥((O t s).fiber x))
    (x : D.X.obj t) (hx : (D.stratification t).level x ≤ s'),
    d t s ν s' h.1 x hx = boundaryIso t s s' h x hx (ν ⟨x,hx.trans h.1⟩)
  /-- The induced orientation of a genuine closed face is again a
  section of its actual orientation sheaf. -/
  boundarySection : ∀ (t : FlowTriple P) (s s' : D.X.Strata t)
    (h : FaceIncidence t s' s) (ν : ∀ x : CornerSpace D t s, ↥((O t s).fiber x)),
    GA.IsSection (O t s) Set.univ (fun x => ν x.val) →
      GA.IsSection (O t s') Set.univ (fun x => d t s ν s' h.1 x.val.val x.val.property)
  /-- The normal-coordinate line data on these same atlases (Def. 7.2.4).
  In particular reordering actual normal factors changes their frame
  by the permutation sign. -/
  normalData : A.OrientationDataStatement
  /-- The global sections `ω(σ,p,q) ∈ Ḣ⁰(X(σ,p,q); o_{X(σ,p,q)})` (for `(σ,p,q) ∈ supp X`;
  outside the support the space is empty, cf. Definition 7.1.6). -/
  ω : ∀ (t : FlowTriple P) (h : D.X.Supp t) (x : CornerSpace D t (FModule.Strata.top D.X t h)),
    ↥((O t (FModule.Strata.top D.X t h)).fiber x)
  /-- `ω(σ,p,q)` is a continuous global section. -/
  ω_section : ∀ (t : FlowTriple P) (h : D.X.Supp t),
    GA.IsSection (O t (FModule.Strata.top D.X t h)) Set.univ (fun x => ω t h x.val)
  /-- The isomorphism of orientation sheaves covering the product map (7.2.2):
  `o_{X(σ|[0…k],p,q)} ⊠ o_{X(σ|[k…n],q,r)} ≅ (prod)^* o_{∂X(σ,p,r)}`. -/
  prodIso : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : D.X.Supp (t.left k q hl)) (h₂ : D.X.Supp (t.right k q hr))
    (x : CornerSpace D (t.left k q hl) (FModule.Strata.top D.X _ h₁))
    (y : CornerSpace D (t.right k q hr) (FModule.Strata.top D.X _ h₂)),
    (↥((O (t.left k q hl) (FModule.Strata.top D.X _ h₁)).fiber x) ⊗[ℤ]
      ↥((O (t.right k q hr) (FModule.Strata.top D.X _ h₂)).fiber y)) ≃ₗ[ℤ]
      ↥((O t (productFace t k q hl hr h₁ h₂)).fiber
        ⟨prodPoint t k q hl hr x.val y.val, productFace_point_le t k q hl hr h₁ h₂ x y⟩)
  /-- The isomorphism of orientation sheaves covering the face map (7.2.3):
  `o_{X(σ|[0…k̂…n],p,q)} ≅ (face)^* o_{∂X(σ,p,q)}`. -/
  faceIso : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h' : D.X.Supp (t.omit k h0 hn))
    (x : CornerSpace D (t.omit k h0 hn) (FModule.Strata.top D.X _ h')),
    ↥((O (t.omit k h0 hn) (FModule.Strata.top D.X _ h')).fiber x) ≃ₗ[ℤ]
      ↥((O t (omittedFace t k h0 hn h')).fiber
        ⟨facePoint t k h0 hn x.val, omittedFace_point_le t k h0 hn h' x⟩)
  /-- (7.2.4): `ω(σ|[0…k],p,q) × ω(σ|[k…n],q,r) = (−1)^{k+gr(p)} dω(σ,p,r)`. -/
  prod_law : ∀ (t : FlowTriple P) (h : D.X.Supp t) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : D.X.Supp (t.left k q hl)) (h₂ : D.X.Supp (t.right k q hr))
    (x : CornerSpace D (t.left k q hl) (FModule.Strata.top D.X _ h₁))
    (y : CornerSpace D (t.right k q hr) (FModule.Strata.top D.X _ h₂)),
    prodIso t k q hl hr h₁ h₂ x y (ω (t.left k q hl) h₁ x ⊗ₜ ω (t.right k q hr) h₂ y) =
      paritySign (((k : ℕ) : ℤ) + P.grade (Z.vertex t.σ) t.p) •
        d t (FModule.Strata.top D.X t h) (ω t h)
          (productFace t k q hl hr h₁ h₂) (productFace_incidence t h k q hl hr h₁ h₂).1
          (prodPoint t k q hl hr x.val y.val) (productFace_point_le t k q hl hr h₁ h₂ x y)
  /-- (7.2.5): `−ω(σ|[0…k̂…n],p,q) = (−1)^{k+gr(p)} dω(σ,p,q)` (one more minus sign than (7.2.4)). -/
  face_law : ∀ (t : FlowTriple P) (h : D.X.Supp t) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) (h' : D.X.Supp (t.omit k h0 hn))
    (x : CornerSpace D (t.omit k h0 hn) (FModule.Strata.top D.X _ h')),
    -(faceIso t k h0 hn h' x (ω (t.omit k h0 hn) h' x)) =
      paritySign (((k : ℕ) : ℤ) + P.grade (Z.vertex t.σ) t.p) •
        d t (FModule.Strata.top D.X t h) (ω t h)
          (omittedFace t k h0 hn h') (omittedFace_incidence t h k h0 hn h').1
          (facePoint t k h0 hn x.val) (omittedFace_point_le t k h0 hn h' x)
  /-- Koszul sign for the two actual different orders of removing the
  normal lines in a codimension-two corner ((7.2.6)–(7.2.9)).
  A reflexive path, the same intermediate twice, or a skipped face is
  not one of the two decompositions. -/
  doubleFace : ∀ (t : FlowTriple P) (s : D.X.Strata t)
    (ν : ∀ x : CornerSpace D t s, ↥((O t s).fiber x))
    (s₁ s₁' s₂ : D.X.Strata t) (h₁ : s₁ ≤ s) (h₁' : s₁' ≤ s) (h₂ : s₂ ≤ s₁) (h₂' : s₂ ≤ s₁')
    (diamond : BoundaryDiamond t s s₁ s₁' s₂)
    (x' : ↥(D.X.obj t)) (hx' : (D.stratification t).level x' ≤ s₂),
    d t s₁ (fun x : CornerSpace D t s₁ => d t s ν s₁ h₁ x.val x.property) s₂ h₂ x' hx' =
      -(d t s₁' (fun x : CornerSpace D t s₁' => d t s ν s₁' h₁' x.val x.property) s₂ h₂' x' hx')

variable {H : Type} [Group H]

/-- Definition 7.2.6 (`H`-equivariant): coherent orientations on an `H`-equivariant flow category
diagram with implicit atlas are coherent orientations which are invariant under the action of
`H`: along the lifted homeomorphisms of the closed strata the orientation sheaves are identified,
and the global sections are carried onto each other. -/
structure EquivariantCoherentOrientation (E : EquivariantFlowCategoryDiagram Z P H)
    (E' : EquivariantCornerAtlas E) extends CoherentOrientation E'.toCornerAtlas where
  /-- The lift of the action to the orientation sheaves `o_{X(σ,p,q)} ≅ (h)^* o_{X(σ,hp,hq)}`. -/
  θ : ∀ (g : H) (t : FlowTriple P) (h : E.X.Supp t)
    (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
    ↥((O t (FModule.Strata.top E.X t h)).fiber x) ≃ₗ[ℤ]
      ↥((O (E.gen.triple g t) (FModule.Strata.top E.X _ (E.suppAct g t h))).fiber
        ⟨E.act g t x.val, by
          show (E.toFlowCategoryDiagram.stratification (E.gen.triple g t)).level
              (E.act g t x.val) ≤
            FModule.Strata.top E.X (E.gen.triple g t) (E.suppAct g t h)
          rw [E.strataAct_level]
          exact FModule.Strata.le_top E.X _ _ _⟩)
  /-- The coherent orientations are invariant under the action of `H`. -/
  invariant : ∀ (g : H) (t : FlowTriple P) (h : E.X.Supp t)
    (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
    θ g t h x (ω t h x) =
      ω (E.gen.triple g t) (E.suppAct g t h)
        ⟨E.act g t x.val, by
          show (E.toFlowCategoryDiagram.stratification (E.gen.triple g t)).level
              (E.act g t x.val) ≤
            FModule.Strata.top E.X (E.gen.triple g t) (E.suppAct g t h)
          rw [E.strataAct_level]
          exact FModule.Strata.le_top E.X _ _ _⟩

/-- Definition 7.2.6 (pullback): given coherent orientations `ω` on `X/Z•` and a map `f : Y• → Z•`,
the pullback coherent orientations `f * ω` on `f * X / Y•`: along the pullback corner atlas
`f^* A` of `CornerAtlas.PullbackStatement` (same hypotheses), the closed strata are identified
with those of `X`, and the sections `f * ω(σ,p,q)` are the sections `ω(fσ,p,q)` under these
identifications. Stated as a proposition (to be proved downstream). -/
def CoherentOrientation.PullbackStatement (A : CornerAtlas D) (c : CoherentOrientation A) : Prop :=
  ∀ (Y : SemiBase.{0}) (f : SemiBase.Hom Y Z) (E : FlowCategoryDiagram Y (Generators.pullback f P)),
    E.X = D.X.pullback f →
    ∀ κ : (∀ t : FlowTriple (Generators.pullback f P), E.X.Strata t ≃o D.X.Strata (t.along f)),
      (∀ t (s : E.X.Strata t), IsPullbackStratum f s.1 (κ t s).1) →
      (∀ t (x : E.X.obj t) (x' : D.X.obj (t.along f)), HEq x x' →
        (D.stratification (t.along f)).level x' = κ t ((E.stratification t).level x)) →
      ∃ (B : CornerAtlas E) (c' : CoherentOrientation B),
        (∀ t : FlowTriple (Generators.pullback f P), B.index t = A.index (t.along f)) ∧
        ∀ (t : FlowTriple (Generators.pullback f P)) (h : E.X.Supp t),
          ∃ (h' : D.X.Supp (t.along f))
            (e : CornerSpace E t (FModule.Strata.top E.X t h) ≃ₜ
              CornerSpace D (t.along f) (FModule.Strata.top D.X (t.along f) h'))
            (θ : ∀ x : CornerSpace E t (FModule.Strata.top E.X t h),
              ↥((c'.O t (FModule.Strata.top E.X t h)).fiber x) ≃ₗ[ℤ]
                ↥((c.O (t.along f) (FModule.Strata.top D.X (t.along f) h')).fiber (e x))),
            ∀ x, θ x (c'.ω t h x) = c.ω (t.along f) h' (e x)

end CornerAtlas

end ImplicitAtlas.Full.FA
end
