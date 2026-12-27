import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.CoreData.Basic
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Main
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Main

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6),
Remark 7.5.4: the canonical pullback `f*ω` of the unpinned coherent orientation data sends the
sections `ω(fσ,p,q)` to `ω(σ,p,q)`, and pulling back twice, the second time along a face
inclusion, is pulling back along the composite.

The two iterated pullbacks live on diagrams and atlases which are equal but not definitionally
so. They are compared through `core_unique`: data satisfying, field by field, the description
of a pullback are the canonical ones.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.CoreData

open CategoryTheory MonoidalCategory FlowFactors
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CornerAtlas
open ImplicitAtlas.Full.FA.ResolutionPullback ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

/-! ### Stalk identifications along a homeomorphism -/

section Fib

variable {X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']

def fib (g : X ≃ₜ X') (O : GA.OrientationSystem X' ℤ) (x : X) :
    ↥((TransportOrient.pullbackOrientation g O).fiber x) ≃ₗ[ℤ] ↥(O.fiber (g x)) :=
  let e := TransportOrient.pullbackFiber g O x
  AddEquiv.toIntLinearEquiv
    { toFun := fun v => e v
      invFun := fun w => e.symm w
      left_inv := fun v => e.symm_apply_apply v
      right_inv := fun w => e.apply_symm_apply w
      map_add' := fun v w => map_add e v w }

/-- The stalk identification of any orientation system presented as a pullback. -/
def Phi (g : X ≃ₜ X') (O'' : GA.OrientationSystem X ℤ) (O : GA.OrientationSystem X' ℤ)
    (h : O'' = TransportOrient.pullbackOrientation g O) (x : X) :
    ↥(O''.fiber x) ≃ₗ[ℤ] ↥(O.fiber (g x)) := by
  subst h
  exact fib g O x

theorem fib_trans (g : X ≃ₜ X') (g' : X' ≃ₜ X'') (O : GA.OrientationSystem X'' ℤ) (x : X)
    (v : ↥((TransportOrient.pullbackOrientation (g.trans g') O).fiber x)) :
    fib (g.trans g') O x v =
      fib g' O (g x) (fib g (TransportOrient.pullbackOrientation g' O) x v) :=
  TransportOrient.pullbackFiber_trans g g' O x v

end Fib

theorem exists_restr {X X' S ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [PartialOrder S] [Fintype S]
    [DecidableEq ι] [DecidableEq κ] {d d' : ℤ} (B T : VA.StratifiedAtlas X S κ d) (e : B = T)
    (A' : GA.Atlas X' ι d') (r : κ ≃ ι) (rel : X → X' → Prop)
    (H₀ : ∀ I, T.atlas.charts.space I ≃ₜ A'.charts.space (I.image r))
    (hR : IsRestriction T.atlas.toPre A'.toPre r rel H₀) (hH : ∀ I y, HEq (H₀ I y) y) :
    ∃ H' : ∀ I, B.atlas.charts.space I ≃ₜ A'.charts.space (I.image r),
      IsRestriction B.atlas.toPre A'.toPre r rel H' ∧ ∀ I y, HEq (H' I y) y := by
  subst e
  exact ⟨H₀, hR, hH⟩

/-! ### Congruences for the data -/

section Cong

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
variable {D : FlowCategoryDiagram Z P} {A : CornerAtlas D} (c : CoherentOrientationCore A)

theorem prodIso_heq {t₁ t₂ : FlowTriple P} (et : t₁ = t₂) {k₁ : Fin (t₁.n + 1)}
    {k₂ : Fin (t₂.n + 1)} (ek : HEq k₁ k₂) {q₁ : P.gen (Z.vertexAt t₁.σ k₁)}
    {q₂ : P.gen (Z.vertexAt t₂.σ k₂)} (eq : HEq q₁ q₂)
    (hl₁ : 0 < k₁.val ∨ P.action _ t₁.p < P.action _ q₁)
    (hr₁ : k₁.val < t₁.n ∨ P.action _ q₁ < P.action _ t₁.q)
    (hl₂ : 0 < k₂.val ∨ P.action _ t₂.p < P.action _ q₂)
    (hr₂ : k₂.val < t₂.n ∨ P.action _ q₂ < P.action _ t₂.q)
    (h₁ : D.X.Supp (t₁.left k₁ q₁ hl₁)) (h₂ : D.X.Supp (t₁.right k₁ q₁ hr₁))
    (h'₁ : D.X.Supp (t₂.left k₂ q₂ hl₂)) (h'₂ : D.X.Supp (t₂.right k₂ q₂ hr₂))
    (x₁ : CornerSpace D (t₁.left k₁ q₁ hl₁) (FModule.Strata.top D.X _ h₁))
    (x₂ : CornerSpace D (t₂.left k₂ q₂ hl₂) (FModule.Strata.top D.X _ h'₁))
    (hx : HEq x₁.val x₂.val)
    (y₁ : CornerSpace D (t₁.right k₁ q₁ hr₁) (FModule.Strata.top D.X _ h₂))
    (y₂ : CornerSpace D (t₂.right k₂ q₂ hr₂) (FModule.Strata.top D.X _ h'₂))
    (hy : HEq y₁.val y₂.val)
    (a₁ : ↥((c.O _ (FModule.Strata.top D.X _ h₁)).fiber x₁))
    (a₂ : ↥((c.O _ (FModule.Strata.top D.X _ h'₁)).fiber x₂)) (ha : HEq a₁ a₂)
    (b₁ : ↥((c.O _ (FModule.Strata.top D.X _ h₂)).fiber y₁))
    (b₂ : ↥((c.O _ (FModule.Strata.top D.X _ h'₂)).fiber y₂)) (hb : HEq b₁ b₂) :
    HEq (c.prodIso t₁ k₁ q₁ hl₁ hr₁ h₁ h₂ x₁ y₁ (a₁ ⊗ₜ b₁))
      (c.prodIso t₂ k₂ q₂ hl₂ hr₂ h'₁ h'₂ x₂ y₂ (a₂ ⊗ₜ b₂)) := by
  subst et
  obtain rfl := eq_of_heq ek
  obtain rfl := eq_of_heq eq
  obtain rfl : x₁ = x₂ := Subtype.ext (eq_of_heq hx)
  obtain rfl : y₁ = y₂ := Subtype.ext (eq_of_heq hy)
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  rfl

theorem faceIso_heq {t₁ t₂ : FlowTriple P} (et : t₁ = t₂) {k₁ : Fin (t₁.n + 1)}
    {k₂ : Fin (t₂.n + 1)} (ek : HEq k₁ k₂) (h0₁ : 0 < k₁.val) (hn₁ : k₁.val < t₁.n)
    (h0₂ : 0 < k₂.val) (hn₂ : k₂.val < t₂.n) (h₁ : D.X.Supp (t₁.omit k₁ h0₁ hn₁))
    (h₂ : D.X.Supp (t₂.omit k₂ h0₂ hn₂))
    (x₁ : CornerSpace D (t₁.omit k₁ h0₁ hn₁) (FModule.Strata.top D.X _ h₁))
    (x₂ : CornerSpace D (t₂.omit k₂ h0₂ hn₂) (FModule.Strata.top D.X _ h₂))
    (hx : HEq x₁.val x₂.val) (a₁ : ↥((c.O _ (FModule.Strata.top D.X _ h₁)).fiber x₁))
    (a₂ : ↥((c.O _ (FModule.Strata.top D.X _ h₂)).fiber x₂)) (ha : HEq a₁ a₂) :
    HEq (c.faceIso t₁ k₁ h0₁ hn₁ h₁ x₁ a₁) (c.faceIso t₂ k₂ h0₂ hn₂ h₂ x₂ a₂) := by
  subst et
  obtain rfl := eq_of_heq ek
  obtain rfl : x₁ = x₂ := Subtype.ext (eq_of_heq hx)
  obtain rfl := eq_of_heq ha
  rfl

end Cong

section Main

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
variable (c : CoherentOrientationCore A.toCornerAtlas)

theorem pnu_apply {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)
    (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (ν : ∀ x : CornerSpace (diagram E f).toFlowCategoryDiagram t s, ↥((pO c f t s).fiber x))
    (z : CornerSpace (diagram E f).toFlowCategoryDiagram t s) :
    pnu c f t s ν (Atlas.cornerHomeo E f t s z) = pfib c f t s z (ν z) := by
  have key : ∀ (z' : CornerSpace (diagram E f).toFlowCategoryDiagram t s), z' = z →
      HEq (pfib c f t s z' (ν z')) (pfib c f t s z (ν z)) := by
    intro z' e
    subst e
    rfl
  exact eq_of_heq (key _ ((Atlas.cornerHomeo E f t s).symm_apply_apply z))

theorem pfib_heq {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)
    {t₁ t₂ : FlowTriple (Generators.pullback f P)} (ht : t₁ = t₂)
    {s₁ : (diagram E f).X.Strata t₁} {s₂ : (diagram E f).X.Strata t₂} (hs : HEq s₁ s₂)
    (z₁ : CornerSpace (diagram E f).toFlowCategoryDiagram t₁ s₁)
    (z₂ : CornerSpace (diagram E f).toFlowCategoryDiagram t₂ s₂) (hz : HEq z₁.val z₂.val)
    (w₁ : ↥((pO c f t₁ s₁).fiber z₁)) (w₂ : ↥((pO c f t₂ s₂).fiber z₂)) (hw : HEq w₁ w₂) :
    HEq (pfib c f t₁ s₁ z₁ w₁) (pfib c f t₂ s₂ z₂ w₂) := by
  subst ht
  obtain rfl := eq_of_heq hs
  obtain rfl : z₁ = z₂ := Subtype.ext (eq_of_heq hz)
  obtain rfl := eq_of_heq hw
  rfl

/-- The image of the product point. -/
def ptProd {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z) (t : FlowTriple (Generators.pullback f P))
    (k : Fin (t.n + 1)) (q : (Generators.pullback f P).gen (Y.vertexAt t.σ k))
    (hl : 0 < k.val ∨ (Generators.pullback f P).action _ t.p <
      (Generators.pullback f P).action _ q)
    (hr : k.val < t.n ∨ (Generators.pullback f P).action _ q <
      (Generators.pullback f P).action _ t.q)
    (h₁ : (diagram E f).X.Supp (t.left k q hl)) (h₂ : (diagram E f).X.Supp (t.right k q hr))
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.left k q hl)
      (FModule.Strata.top (diagram E f).X _ h₁))
    (y : CornerSpace (diagram E f).toFlowCategoryDiagram (t.right k q hr)
      (FModule.Strata.top (diagram E f).X _ h₂)) :
    CornerSpace E.toFlowCategoryDiagram (t.along f)
      (productFace (D := E.toFlowCategoryDiagram) (t.along f) k (castVertexAt f t.σ k q)
        (left_cond_along f t k q hl) (right_cond_along f t k q hr) (suppLeft f t k q hl h₁)
        (suppRight f t k q hr h₂)) :=
  ⟨prodPoint (D := E.toFlowCategoryDiagram) (t.along f) k (castVertexAt f t.σ k q)
      (left_cond_along f t k q hl) (right_cond_along f t k q hr)
      (ptLeft f t k q hl h₁ x).val (ptRight f t k q hr h₂ y).val,
    productFace_point_le (D := E.toFlowCategoryDiagram) (t.along f) k (castVertexAt f t.σ k q)
      (left_cond_along f t k q hl) (right_cond_along f t k q hr) (suppLeft f t k q hl h₁)
      (suppRight f t k q hr h₂) (ptLeft f t k q hl h₁ x) (ptRight f t k q hr h₂ y)⟩

/-- `f*` of the product isomorphism is the product isomorphism on the image. -/
theorem pfib_pprodIso {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)
    (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
    (q : (Generators.pullback f P).gen (Y.vertexAt t.σ k))
    (hl : 0 < k.val ∨ (Generators.pullback f P).action _ t.p <
      (Generators.pullback f P).action _ q)
    (hr : k.val < t.n ∨ (Generators.pullback f P).action _ q <
      (Generators.pullback f P).action _ t.q)
    (h₁ : (diagram E f).X.Supp (t.left k q hl)) (h₂ : (diagram E f).X.Supp (t.right k q hr))
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.left k q hl)
      (FModule.Strata.top (diagram E f).X _ h₁))
    (y : CornerSpace (diagram E f).toFlowCategoryDiagram (t.right k q hr)
      (FModule.Strata.top (diagram E f).X _ h₂))
    (a : ↥((pO c f (t.left k q hl) (FModule.Strata.top (diagram E f).X _ h₁)).fiber x))
    (b : ↥((pO c f (t.right k q hr) (FModule.Strata.top (diagram E f).X _ h₂)).fiber y)) :
    HEq (pfib c f t (productFace (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂)
        ⟨prodPoint (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr x.val y.val,
          productFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂ x y⟩
        (pprodIso c f t k q hl hr h₁ h₂ x y (a ⊗ₜ b)))
      (c.prodIso (t.along f) k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)
        (right_cond_along f t k q hr) (suppLeft f t k q hl h₁) (suppRight f t k q hr h₂)
        (ptLeft f t k q hl h₁ x) (ptRight f t k q hr h₂ y)
        (theta c f _ _ (FlowTriple.along_left f t k q hl) (kappa_left f t k q hl h₁) x
            (ptLeft f t k q hl h₁ x) (ptLeft_heq f t k q hl h₁ x) a ⊗ₜ
          theta c f _ _ (FlowTriple.along_right f t k q hr) (kappa_right f t k q hr h₂) y
            (ptRight f t k q hr h₂ y) (ptRight_heq f t k q hr h₂ y) b)) := by
  refine (theta_heq c f t _ rfl (heq_of_eq (kappa_productFace f t k q hl hr h₁ h₂))
    ⟨prodPoint (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr x.val y.val,
      productFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂ x y⟩
    (ptProd f t k q hl hr h₁ h₂ x y)
    (heq_of_eq (prodPoint_along f t k q hl hr x.val y.val)) _).symm.trans (heq_of_eq ?_)
  simp only [pprodIso, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  exact LinearEquiv.apply_symm_apply _ _

/-- The image of the face point. -/
def ptFace {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z) (t : FlowTriple (Generators.pullback f P))
    (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h' : (diagram E f).X.Supp (t.omit k h0 hn))
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.omit k h0 hn)
      (FModule.Strata.top (diagram E f).X _ h')) :
    CornerSpace E.toFlowCategoryDiagram (t.along f)
      (omittedFace (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn
        (suppOmit f t k h0 hn h')) :=
  ⟨facePoint (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn (ptOmit f t k h0 hn h' x).val,
    omittedFace_point_le (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn
      (suppOmit f t k h0 hn h') (ptOmit f t k h0 hn h' x)⟩

/-- `f*` of the face isomorphism is the face isomorphism on the image. -/
theorem pfib_pfaceIso {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)
    (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) (h' : (diagram E f).X.Supp (t.omit k h0 hn))
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.omit k h0 hn)
      (FModule.Strata.top (diagram E f).X _ h'))
    (a : ↥((pO c f (t.omit k h0 hn) (FModule.Strata.top (diagram E f).X _ h')).fiber x)) :
    HEq (pfib c f t (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h')
        ⟨facePoint (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn x.val,
          omittedFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h' x⟩
        (pfaceIso c f t k h0 hn h' x a))
      (c.faceIso (t.along f) k h0 hn (suppOmit f t k h0 hn h') (ptOmit f t k h0 hn h' x)
        (theta c f _ _ (FlowTriple.along_omit f t k h0 hn) (kappa_omit f t k h0 hn h') x
          (ptOmit f t k h0 hn h' x) (ptOmit_heq f t k h0 hn h' x) a)) := by
  refine (theta_heq c f t _ rfl (heq_of_eq (kappa_omittedFace f t k h0 hn h'))
    ⟨facePoint (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn x.val,
      omittedFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h' x⟩
    (ptFace f t k h0 hn h' x)
    (heq_of_eq (facePoint_along f t k h0 hn x.val)) _).symm.trans (heq_of_eq ?_)
  simp only [pfaceIso, LinearEquiv.trans_apply]
  exact LinearEquiv.apply_symm_apply _ _

/-- Data described, field by field, as the pullback of `c` along `h` are `h*ω`. -/
theorem core_unique {Y : SemiBase.{0}} (h : SemiBase.Hom Y Z)
    (E'' : EquivariantFlowCategoryDiagram Y (Generators.pullback h P) H)
    (hE : E'' = diagram E h) (B : EquivariantCornerAtlas E'')
    (hB : HEq B (ResolutionPullback.atlas A h))
    (c'' : CoherentOrientationCore B.toCornerAtlas)
    (κ : ∀ t : FlowTriple (Generators.pullback h P), E''.X.Strata t ≃o E.X.Strata (t.along h))
    (hκ : ∀ t s, (κ t s).1 = alongF h s.1)
    (g : ∀ (t : FlowTriple (Generators.pullback h P)) (s : E''.X.Strata t),
      CornerSpace E''.toFlowCategoryDiagram t s ≃ₜ
        CornerSpace E.toFlowCategoryDiagram (t.along h) (κ t s))
    (hg : ∀ t s x, HEq x.1 (g t s x).1)
    (hO : ∀ t s, c''.O t s =
      TransportOrient.pullbackOrientation (g t s) (c.O (t.along h) (κ t s)))
    (hI : ∀ (t : FlowTriple (Generators.pullback h P)) (s : E''.X.Strata t),
      ∃ (r : cornerIndex E''.toFlowCategoryDiagram B.index t s ≃
          cornerIndex E.toFlowCategoryDiagram A.index (t.along h) (κ t s))
        (H' : ∀ I, (B.atlas t s).atlas.charts.space I ≃ₜ
          (A.atlas (t.along h) (κ t s)).atlas.charts.space (I.image r))
        (hR : IsRestriction (B.atlas t s).atlas.toPre
          (A.atlas (t.along h) (κ t s)).atlas.toPre r (fun x y => y = g t s x) H')
        (hdim : cornerDim E''.toFlowCategoryDiagram t s =
          cornerDim E.toFlowCategoryDiagram (t.along h) (κ t s)),
        (∀ a, (r a).1.1 = Atlas.toSlot h a.1.1) ∧ (∀ a, HEq (r a).2 a.2) ∧
        (∀ I y, HEq (H' I y) y) ∧
        HEq (c''.isOrientation t s) (TransportOrient.pullbackIdentification hR hdim
          (c.O (t.along h) (κ t s)) (c.isOrientation (t.along h) (κ t s))))
    (hd : ∀ (t : FlowTriple (Generators.pullback h P)) (s : E''.X.Strata t)
      (ν : ∀ x : CornerSpace E''.toFlowCategoryDiagram t s, ↥((c''.O t s).fiber x))
      (s' : E''.X.Strata t) (hs : s' ≤ s) (x : E''.X.obj t)
      (hx : (E''.toFlowCategoryDiagram.stratification t).level x ≤ s')
      (ν₀ : ∀ y : CornerSpace E.toFlowCategoryDiagram (t.along h) (κ t s),
        ↥((c.O (t.along h) (κ t s)).fiber y)),
      (∀ z, ν₀ (g t s z) = Phi (g t s) _ _ (hO t s) z (ν z)) →
      Phi (g t s') _ _ (hO t s') ⟨x, hx⟩ (c''.d t s ν s' hs x hx) =
        c.d (t.along h) (κ t s) ν₀ (κ t s') ((κ t).monotone hs) (g t s' ⟨x, hx⟩).1
          (g t s' ⟨x, hx⟩).2)
    (hb : ∀ (t : FlowTriple (Generators.pullback h P)) (s s' : E''.X.Strata t)
      (hf : FaceIncidence (D := E''.toFlowCategoryDiagram) t s' s)
      (hf' : FaceIncidence (D := E.toFlowCategoryDiagram) (t.along h) (κ t s') (κ t s))
      (x : E''.X.obj t) (hx : (E''.toFlowCategoryDiagram.stratification t).level x ≤ s')
      (v : ↥((c''.O t s).fiber ⟨x, hx.trans hf.1⟩))
      (w : ↥((c.O (t.along h) (κ t s)).fiber
        ⟨(g t s' ⟨x, hx⟩).1, (g t s' ⟨x, hx⟩).2.trans hf'.1⟩)),
      HEq w (Phi (g t s) _ _ (hO t s) ⟨x, hx.trans hf.1⟩ v) →
      Phi (g t s') _ _ (hO t s') ⟨x, hx⟩ (c''.boundaryIso t s s' hf x hx v) =
        c.boundaryIso (t.along h) (κ t s) (κ t s') hf' (g t s' ⟨x, hx⟩).1
          (g t s' ⟨x, hx⟩).2 w)
    (hω : ∀ (t : FlowTriple (Generators.pullback h P)) (hs : E''.X.Supp t)
      (x : CornerSpace E''.toFlowCategoryDiagram t (FModule.Strata.top E''.X t hs))
      (h' : E.X.Supp (t.along h))
      (y : CornerSpace E.toFlowCategoryDiagram (t.along h)
        (FModule.Strata.top E.X (t.along h) h')), HEq x.1 y.1 →
      HEq (Phi (g t (FModule.Strata.top E''.X t hs)) _ _ (hO _ _) x (c''.ω t hs x))
        (c.ω (t.along h) h' y))
    (hp : ∀ (t : FlowTriple (Generators.pullback h P)) (k : Fin (t.n + 1))
      (q : (Generators.pullback h P).gen (Y.vertexAt t.σ k))
      (hl : 0 < k.val ∨ (Generators.pullback h P).action _ t.p <
        (Generators.pullback h P).action _ q)
      (hr : k.val < t.n ∨ (Generators.pullback h P).action _ q <
        (Generators.pullback h P).action _ t.q)
      (h₁ : E''.X.Supp (t.left k q hl)) (h₂ : E''.X.Supp (t.right k q hr))
      (x : CornerSpace E''.toFlowCategoryDiagram (t.left k q hl)
        (FModule.Strata.top E''.X _ h₁))
      (y : CornerSpace E''.toFlowCategoryDiagram (t.right k q hr)
        (FModule.Strata.top E''.X _ h₂))
      (hl' : 0 < k.val ∨ P.action _ (t.along h).p < P.action _ (castVertexAt h t.σ k q))
      (hr' : k.val < t.n ∨ P.action _ (castVertexAt h t.σ k q) < P.action _ (t.along h).q)
      (h'₁ : E.X.Supp ((t.along h).left k (castVertexAt h t.σ k q) hl'))
      (h'₂ : E.X.Supp ((t.along h).right k (castVertexAt h t.σ k q) hr'))
      (X₀ : CornerSpace E.toFlowCategoryDiagram
        ((t.along h).left k (castVertexAt h t.σ k q) hl') (FModule.Strata.top E.X _ h'₁))
      (Y₀ : CornerSpace E.toFlowCategoryDiagram
        ((t.along h).right k (castVertexAt h t.σ k q) hr') (FModule.Strata.top E.X _ h'₂)),
      HEq x.1 X₀.1 → HEq y.1 Y₀.1 →
      ∀ (a : ↥((c''.O _ (FModule.Strata.top E''.X _ h₁)).fiber x))
        (b : ↥((c''.O _ (FModule.Strata.top E''.X _ h₂)).fiber y))
        (a₀ : ↥((c.O _ (FModule.Strata.top E.X _ h'₁)).fiber X₀))
        (b₀ : ↥((c.O _ (FModule.Strata.top E.X _ h'₂)).fiber Y₀)),
        HEq (Phi (g _ (FModule.Strata.top E''.X _ h₁)) _ _ (hO _ _) x a) a₀ →
        HEq (Phi (g _ (FModule.Strata.top E''.X _ h₂)) _ _ (hO _ _) y b) b₀ →
        HEq (Phi (g t (productFace (D := E''.toFlowCategoryDiagram) t k q hl hr h₁ h₂)) _ _
            (hO _ _) ⟨prodPoint (D := E''.toFlowCategoryDiagram) t k q hl hr x.1 y.1,
              productFace_point_le (D := E''.toFlowCategoryDiagram) t k q hl hr h₁ h₂ x y⟩
            (c''.prodIso t k q hl hr h₁ h₂ x y (a ⊗ₜ b)))
          (c.prodIso (t.along h) k (castVertexAt h t.σ k q) hl' hr' h'₁ h'₂ X₀ Y₀
            (a₀ ⊗ₜ b₀)))
    (hf : ∀ (t : FlowTriple (Generators.pullback h P)) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
      (hn : k.val < t.n) (hs : E''.X.Supp (t.omit k h0 hn))
      (x : CornerSpace E''.toFlowCategoryDiagram (t.omit k h0 hn)
        (FModule.Strata.top E''.X _ hs))
      (h' : E.X.Supp ((t.along h).omit k h0 hn))
      (X₀ : CornerSpace E.toFlowCategoryDiagram ((t.along h).omit k h0 hn)
        (FModule.Strata.top E.X _ h')),
      HEq x.1 X₀.1 →
      ∀ (a : ↥((c''.O _ (FModule.Strata.top E''.X _ hs)).fiber x))
        (a₀ : ↥((c.O _ (FModule.Strata.top E.X _ h')).fiber X₀)),
        HEq (Phi (g _ (FModule.Strata.top E''.X _ hs)) _ _ (hO _ _) x a) a₀ →
        HEq (Phi (g t (omittedFace (D := E''.toFlowCategoryDiagram) t k h0 hn hs)) _ _ (hO _ _)
            ⟨facePoint (D := E''.toFlowCategoryDiagram) t k h0 hn x.1,
              omittedFace_point_le (D := E''.toFlowCategoryDiagram) t k h0 hn hs x⟩
            (c''.faceIso t k h0 hn hs x a))
          (c.faceIso (t.along h) k h0 hn h' X₀ a₀)) :
    HEq c'' (ResolutionPullback.orientationCore c h) := by
  subst hE
  obtain rfl := eq_of_heq hB
  obtain rfl : κ = fun t => kappa E h t := by
    funext t
    apply RelIso.ext
    intro s
    exact Subtype.ext (hκ t s)
  obtain rfl : g = fun t s => Atlas.cornerHomeo E h t s := by
    funext t s
    refine Homeomorph.ext fun x => ?_
    exact Subtype.ext (eq_of_heq (hg t s x).symm)
  obtain ⟨O, isOr, compat, locOr, d, bIso, bR, bS, nd, om, oms, pIso, fIso, pl, fl, df⟩ := c''
  obtain rfl : O = pO c h := funext fun t => funext fun s => hO t s
  obtain rfl : isOr = pIdent c h := by
    funext t s
    obtain ⟨r, H', hR, hdim, hr1, hr2, hH, hEq⟩ := hI t s
    obtain rfl : r = Atlas.idxEquiv A h t s := by
      refine Equiv.ext fun a => ?_
      exact Atlas.cornerIndex_ext _ _ (hr1 a) ((hr2 a).trans (Atlas.idxEquiv_heq A h t s a).symm)
    obtain rfl : H' = fun I => Atlas.chartSpace A h t s I := by
      funext I
      refine Homeomorph.ext fun y => ?_
      exact eq_of_heq ((hH I y).trans (Atlas.chartSpace_heq A h t s I y).symm)
    exact eq_of_heq hEq
  obtain rfl : d = pd c h := by
    funext t s ν s' hs x hx
    apply (pfib c h t s' ⟨x, hx⟩).injective
    refine (hd t s ν s' hs x hx (pnu c h t s ν) (fun z => pnu_apply c h t s ν z)).trans ?_
    exact ((pfib c h t s' ⟨x, hx⟩).apply_symm_apply _).symm
  obtain rfl : bIso = pbiso c h := by
    funext t s s' hfi x hx
    refine LinearEquiv.ext fun v => ?_
    apply (pfib c h t s' ⟨x, hx⟩).injective
    refine (hb t s s' hfi (faceIncidence_along h hfi) x hx v
      (pfib c h t s ⟨x, hx.trans hfi.1⟩ v) HEq.rfl).trans ?_
    exact ((pfib c h t s' ⟨x, hx⟩).apply_symm_apply _).symm
  obtain rfl : om = pomega c h := by
    funext t hs x
    apply (pfib c h t _ x).injective
    apply eq_of_heq
    refine (hω t hs x (suppAlong h t hs) ⟨(Atlas.cornerHomeo E h t _ x).1,
      FModule.Strata.le_top E.X _ _ _⟩ HEq.rfl).trans ?_
    exact ((heq_of_eq (pfib_pomega c h t hs x)).trans
      (omegaAt_heq c rfl _ _ _ (kappa_top h t hs) _ _ HEq.rfl)).symm
  obtain rfl : pIso = pprodIso c h := by
    funext t k q hl hr h₁ h₂ x y
    apply LinearEquiv.toLinearMap_injective
    refine TensorProduct.ext' fun a b => ?_
    change pIso t k q hl hr h₁ h₂ x y (a ⊗ₜ b) = pprodIso c h t k q hl hr h₁ h₂ x y (a ⊗ₜ b)
    apply (pfib c h t _ _).injective
    apply eq_of_heq
    refine (hp t k q hl hr h₁ h₂ x y (left_cond_along h t k q hl)
      (right_cond_along h t k q hr) (suppLeft h t k q hl h₁) (suppRight h t k q hr h₂)
      (ptLeft h t k q hl h₁ x) (ptRight h t k q hr h₂ y) (ptLeft_heq h t k q hl h₁ x)
      (ptRight_heq h t k q hr h₂ y) a b _ _
      (theta_heq c h _ _ (FlowTriple.along_left h t k q hl) (kappa_left h t k q hl h₁) x
        (ptLeft h t k q hl h₁ x) (ptLeft_heq h t k q hl h₁ x) a).symm
      (theta_heq c h _ _ (FlowTriple.along_right h t k q hr) (kappa_right h t k q hr h₂) y
        (ptRight h t k q hr h₂ y) (ptRight_heq h t k q hr h₂ y) b).symm).trans ?_
    exact (pfib_pprodIso c h t k q hl hr h₁ h₂ x y a b).symm
  obtain rfl : fIso = pfaceIso c h := by
    funext t k h0 hn hs x
    refine LinearEquiv.ext fun a => ?_
    apply (pfib c h t _ _).injective
    apply eq_of_heq
    refine (hf t k h0 hn hs x (suppOmit h t k h0 hn hs) (ptOmit h t k h0 hn hs x)
      (ptOmit_heq h t k h0 hn hs x) a _
      (theta_heq c h _ _ (FlowTriple.along_omit h t k h0 hn) (kappa_omit h t k h0 hn hs) x
        (ptOmit h t k h0 hn hs x) (ptOmit_heq h t k h0 hn hs x) a).symm).trans ?_
    exact (pfib_pfaceIso c h t k h0 hn hs x a).symm
  exact HEq.rfl

/-! ### The iterated pullback -/

section Comp

variable {m k : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex m) Z)
  (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)

theorem Phi_comp
    (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P)))
    (s : (diagram (diagram E f) (faceHom g hg)).X.Strata t)
    (x : CornerSpace (diagram (diagram E f) (faceHom g hg)).toFlowCategoryDiagram t s)
    (v : ↥((pO (ResolutionPullback.orientationCore c f) (faceHom g hg) t s).fiber x))
    (e : pO (ResolutionPullback.orientationCore c f) (faceHom g hg) t s =
      TransportOrient.pullbackOrientation
        ((Atlas.cornerHomeo (diagram E f) (faceHom g hg) t s).trans
          (Atlas.cornerHomeo E f (t.along (faceHom g hg))
            (kappa (diagram E f) (faceHom g hg) t s)))
        (c.O ((t.along (faceHom g hg)).along f)
          (kappa E f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)))) :
    Phi _ _ _ e x v =
      pfib c f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)
        (Atlas.cornerHomeo (diagram E f) (faceHom g hg) t s x)
        (pfib (ResolutionPullback.orientationCore c f) (faceHom g hg) t s x v) :=
  fib_trans _ _ _ _ _

theorem pfib_omegaAt (u : FlowTriple (Generators.pullback f P)) (h₁ : (diagram E f).X.Supp u)
    (S : (diagram E f).X.Strata u) (hS : S = FModule.Strata.top (diagram E f).X u h₁)
    (z : CornerSpace (diagram E f).toFlowCategoryDiagram u S) (h'' : E.X.Supp (u.along f))
    (y : CornerSpace E.toFlowCategoryDiagram (u.along f)
      (FModule.Strata.top E.X (u.along f) h'')) (hzy : HEq z.val y.val) :
    HEq (pfib c f u S z (omegaAt (ResolutionPullback.orientationCore c f) u h₁ S hS z))
      (c.ω (u.along f) h'' y) := by
  subst hS
  exact (heq_of_eq (pfib_pomega c f u h₁ z)).trans
    (omegaAt_heq c rfl _ _ _ (kappa_top f u h₁) _ y hzy)

theorem core_comp :
    HEq (ResolutionPullback.orientationCore (ResolutionPullback.orientationCore c f)
        (faceHom g hg))
      (ResolutionPullback.orientationCore c (SemiBase.Hom.comp f (faceHom g hg))) := by
  refine core_unique c (SemiBase.Hom.comp f (faceHom g hg)) _ (diagram_comp E f g hg)
    (ResolutionPullback.atlas (ResolutionPullback.atlas A f) (faceHom g hg))
    (Atlas.atlas_comp A f g hg)
    (ResolutionPullback.orientationCore (ResolutionPullback.orientationCore c f) (faceHom g hg))
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) =>
      (kappa (diagram E f) (faceHom g hg) t).trans (kappa E f (t.along (faceHom g hg))))
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s => rfl)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s =>
      (Atlas.cornerHomeo (diagram E f) (faceHom g hg) t s).trans
        (Atlas.cornerHomeo E f (t.along (faceHom g hg))
          (kappa (diagram E f) (faceHom g hg) t s)))
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s x =>
      HEq.rfl)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s => rfl)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s => ?_)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P)))
      s ν s' hs x hx ν₀ hν₀ => ?_)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P)))
      s s' hfi hfi' x hx v w hw => ?_)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P)))
      hs x h' y hxy => ?_)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P)))
      j q hl hr h₁ h₂ x y hl' hr' h'₁ h'₂ X₀ Y₀ hx hy a b a₀ b₀ ha hb => ?_)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P)))
      j h0 hn hs x h' X₀ hx a a₀ ha => ?_)
  · have hatl := ResolutionPullback.tatlas_proved.2.2
      (A.atlas ((t.along (faceHom g hg)).along f)
        (kappa E f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)))
      (Atlas.cornerHomeo E f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s))
      (Atlas.strataEquiv E f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s))
      (Atlas.idxEquiv A f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)) _ rfl
      (Atlas.cornerDim_eq E f (t.along (faceHom g hg))
        (kappa (diagram E f) (faceHom g hg) t s))
      (Atlas.cornerHomeo (diagram E f) (faceHom g hg) t s)
      (Atlas.strataEquiv (diagram E f) (faceHom g hg) t s)
      (Atlas.idxEquiv (ResolutionPullback.atlas A f) (faceHom g hg) t s) _ rfl
      (Atlas.cornerDim_eq (diagram E f) (faceHom g hg) t s) _ rfl
    have h0 := ResolutionPullback.tatlas_proved.1
      (A.atlas ((t.along (faceHom g hg)).along f)
        (kappa E f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)))
      ((Atlas.cornerHomeo (diagram E f) (faceHom g hg) t s).trans
        (Atlas.cornerHomeo E f (t.along (faceHom g hg))
          (kappa (diagram E f) (faceHom g hg) t s)))
      ((Atlas.strataEquiv (diagram E f) (faceHom g hg) t s).trans
        (Atlas.strataEquiv E f (t.along (faceHom g hg))
          (kappa (diagram E f) (faceHom g hg) t s)))
      ((Atlas.idxEquiv (ResolutionPullback.atlas A f) (faceHom g hg) t s).trans
        (Atlas.idxEquiv A f (t.along (faceHom g hg))
          (kappa (diagram E f) (faceHom g hg) t s))) _ rfl
      ((Atlas.cornerDim_eq (diagram E f) (faceHom g hg) t s).trans
        (Atlas.cornerDim_eq E f (t.along (faceHom g hg))
          (kappa (diagram E f) (faceHom g hg) t s)))
    obtain ⟨H', hR, hH⟩ := exists_restr _ _ hatl _ _ _ _ h0.2.2.1 h0.2.1
    refine ⟨(Atlas.idxEquiv (ResolutionPullback.atlas A f) (faceHom g hg) t s).trans
        (Atlas.idxEquiv A f (t.along (faceHom g hg))
          (kappa (diagram E f) (faceHom g hg) t s)), H', hR,
      (Atlas.cornerDim_eq (diagram E f) (faceHom g hg) t s).trans
        (Atlas.cornerDim_eq E f (t.along (faceHom g hg))
          (kappa (diagram E f) (faceHom g hg) t s)),
      fun a => Atlas.toSlot_comp f g hg a.1.1,
      fun a => (Atlas.idxEquiv_heq A f (t.along (faceHom g hg))
          (kappa (diagram E f) (faceHom g hg) t s) _).trans
        (Atlas.idxEquiv_heq (ResolutionPullback.atlas A f) (faceHom g hg) t s a), hH, ?_⟩
    exact (TransportOrient.pullbackIdentification_comp
      (Atlas.chartSpace_isRestriction A f (t.along (faceHom g hg))
        (kappa (diagram E f) (faceHom g hg) t s))
      (Atlas.cornerDim_eq E f (t.along (faceHom g hg))
        (kappa (diagram E f) (faceHom g hg) t s))
      (Atlas.chartSpace_isRestriction (ResolutionPullback.atlas A f) (faceHom g hg) t s)
      (Atlas.cornerDim_eq (diagram E f) (faceHom g hg) t s) hR
      (fun I y => (hH I y).trans
        ((Atlas.chartSpace_heq (ResolutionPullback.atlas A f) (faceHom g hg) t s I y).symm.trans
          (Atlas.chartSpace_heq A f _ _ _ _).symm))
      (c.O _ _) (c.isOrientation _ _)).symm
  · refine (Phi_comp c f g hg t s' _ _ _).trans ?_
    have e1 : pfib (ResolutionPullback.orientationCore c f) (faceHom g hg) t s' ⟨x, hx⟩
          ((ResolutionPullback.orientationCore (ResolutionPullback.orientationCore c f)
            (faceHom g hg)).d t s ν s' hs x hx) =
        (ResolutionPullback.orientationCore c f).d (t.along (faceHom g hg))
          (kappa (diagram E f) (faceHom g hg) t s)
          (pnu (ResolutionPullback.orientationCore c f) (faceHom g hg) t s ν)
          (kappa (diagram E f) (faceHom g hg) t s')
          ((kappa (diagram E f) (faceHom g hg) t).monotone hs) x
          ((level_le_iff (faceHom g hg) t s' x).1 hx) :=
      (pfib (ResolutionPullback.orientationCore c f) (faceHom g hg) t s' ⟨x, hx⟩).apply_symm_apply _
    have e : pnu c f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)
        (pnu (ResolutionPullback.orientationCore c f) (faceHom g hg) t s ν) = ν₀ := by
      funext y
      obtain ⟨z, rfl⟩ := ((Atlas.cornerHomeo (diagram E f) (faceHom g hg) t s).trans
        (Atlas.cornerHomeo E f (t.along (faceHom g hg))
          (kappa (diagram E f) (faceHom g hg) t s))).surjective y
      refine Eq.trans ?_ (hν₀ z).symm
      refine Eq.trans ?_ (Phi_comp c f g hg t s z (ν z) _).symm
      refine (pnu_apply c f _ _ _ (Atlas.cornerHomeo (diagram E f) (faceHom g hg) t s z)).trans ?_
      exact congrArg _ (pnu_apply (ResolutionPullback.orientationCore c f) (faceHom g hg) t s ν z)
    refine (congrArg _ e1).trans ?_
    refine ((pfib c f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s')
      _).apply_symm_apply _).trans ?_
    rw [e]
    rfl
  · refine (Phi_comp c f g hg t s' _ _ _).trans ?_
    have e1 : pfib (ResolutionPullback.orientationCore c f) (faceHom g hg) t s' ⟨x, hx⟩
          ((ResolutionPullback.orientationCore (ResolutionPullback.orientationCore c f)
            (faceHom g hg)).boundaryIso t s s' hfi x hx v) =
        (ResolutionPullback.orientationCore c f).boundaryIso (t.along (faceHom g hg))
          (kappa (diagram E f) (faceHom g hg) t s) (kappa (diagram E f) (faceHom g hg) t s')
          (faceIncidence_along (faceHom g hg) hfi) x ((level_le_iff (faceHom g hg) t s' x).1 hx)
          (pfib (ResolutionPullback.orientationCore c f) (faceHom g hg) t s ⟨x, hx.trans hfi.1⟩ v) :=
      (pfib (ResolutionPullback.orientationCore c f) (faceHom g hg) t s' ⟨x, hx⟩).apply_symm_apply _
    refine (congrArg _ e1).trans ?_
    refine ((pfib c f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s')
      _).apply_symm_apply _).trans ?_
    refine congrArg _ (eq_of_heq ?_)
    exact (hw.trans (heq_of_eq (Phi_comp c f g hg t s _ v _))).symm
  · refine (heq_of_eq (Phi_comp c f g hg t _ x _ _)).trans ?_
    have e1 : pfib (ResolutionPullback.orientationCore c f) (faceHom g hg) t _ x
          ((ResolutionPullback.orientationCore (ResolutionPullback.orientationCore c f)
            (faceHom g hg)).ω t hs x) =
        omegaAt (ResolutionPullback.orientationCore c f) (t.along (faceHom g hg))
          (suppAlong (faceHom g hg) t hs) _ (kappa_top (faceHom g hg) t hs)
          (Atlas.cornerHomeo (diagram E f) (faceHom g hg) t _ x) :=
      pfib_pomega (ResolutionPullback.orientationCore c f) (faceHom g hg) t hs x
    refine (heq_of_eq (congrArg _ e1)).trans ?_
    exact pfib_omegaAt c f (t.along (faceHom g hg)) (suppAlong (faceHom g hg) t hs) _
      (kappa_top (faceHom g hg) t hs) _ h' y hxy
  · refine (heq_of_eq (Phi_comp c f g hg t _ _ _ _)).trans ?_
    refine (pfib_heq c f (t₁ := t.along (faceHom g hg)) (t₂ := t.along (faceHom g hg)) rfl
      (heq_of_eq (kappa_productFace (faceHom g hg) t j q hl hr h₁ h₂))
      (Atlas.cornerHomeo (diagram E f) (faceHom g hg) t _
        ⟨prodPoint (D := (diagram (diagram E f) (faceHom g hg)).toFlowCategoryDiagram)
            t j q hl hr x.val y.val,
          productFace_point_le (D := (diagram (diagram E f) (faceHom g hg)).toFlowCategoryDiagram)
            t j q hl hr h₁ h₂ x y⟩)
      (ptProd (faceHom g hg) t j q hl hr h₁ h₂ x y)
      (heq_of_eq (prodPoint_along (faceHom g hg) t j q hl hr x.val y.val)) _ _
      (pfib_pprodIso (ResolutionPullback.orientationCore c f) (faceHom g hg) t j q hl hr h₁ h₂
        x y a b)).trans ?_
    refine (pfib_pprodIso c f (t.along (faceHom g hg)) j
      (castVertexAt (P := Generators.pullback f P) (faceHom g hg) t.σ j q)
      (left_cond_along (faceHom g hg) t j q hl) (right_cond_along (faceHom g hg) t j q hr)
      (suppLeft (faceHom g hg) t j q hl h₁) (suppRight (faceHom g hg) t j q hr h₂)
      (ptLeft (faceHom g hg) t j q hl h₁ x) (ptRight (faceHom g hg) t j q hr h₂ y) _ _).trans ?_
    refine prodIso_heq c rfl HEq.rfl HEq.rfl _ _ _ _ _ _ _ _ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_
    · exact (ptLeft_heq f _ _ _ _ _ _).symm.trans
        ((ptLeft_heq (faceHom g hg) t j q hl h₁ x).symm.trans hx)
    · exact (ptRight_heq f _ _ _ _ _ _).symm.trans
        ((ptRight_heq (faceHom g hg) t j q hr h₂ y).symm.trans hy)
    · refine (theta_heq c f _ _ _ _ _ _ _ _).trans (HEq.trans ?_ ha)
      refine (pfib_heq c f (FlowTriple.along_left (faceHom g hg) t j q hl).symm
        (kappa_left (faceHom g hg) t j q hl h₁).symm _
        (Atlas.cornerHomeo (diagram E f) (faceHom g hg) _ _ x)
        (ptLeft_heq (faceHom g hg) t j q hl h₁ x).symm _ _
        (theta_heq (ResolutionPullback.orientationCore c f) (faceHom g hg)
          _ _ _ _ _ _ _ a)).trans ?_
      exact heq_of_eq (Phi_comp c f g hg _ _ x a _).symm
    · refine (theta_heq c f _ _ _ _ _ _ _ _).trans (HEq.trans ?_ hb)
      refine (pfib_heq c f (FlowTriple.along_right (faceHom g hg) t j q hr).symm
        (kappa_right (faceHom g hg) t j q hr h₂).symm _
        (Atlas.cornerHomeo (diagram E f) (faceHom g hg) _ _ y)
        (ptRight_heq (faceHom g hg) t j q hr h₂ y).symm _ _
        (theta_heq (ResolutionPullback.orientationCore c f) (faceHom g hg)
          _ _ _ _ _ _ _ b)).trans ?_
      exact heq_of_eq (Phi_comp c f g hg _ _ y b _).symm
  · refine (heq_of_eq (Phi_comp c f g hg t _ _ _ _)).trans ?_
    refine (pfib_heq c f (t₁ := t.along (faceHom g hg)) (t₂ := t.along (faceHom g hg)) rfl
      (heq_of_eq (kappa_omittedFace (faceHom g hg) t j h0 hn hs))
      (Atlas.cornerHomeo (diagram E f) (faceHom g hg) t _
        ⟨facePoint (D := (diagram (diagram E f) (faceHom g hg)).toFlowCategoryDiagram)
            t j h0 hn x.val,
          omittedFace_point_le
            (D := (diagram (diagram E f) (faceHom g hg)).toFlowCategoryDiagram)
            t j h0 hn hs x⟩)
      (ptFace (faceHom g hg) t j h0 hn hs x)
      (heq_of_eq (facePoint_along (faceHom g hg) t j h0 hn x.val)) _ _
      (pfib_pfaceIso (ResolutionPullback.orientationCore c f) (faceHom g hg) t j h0 hn hs
        x a)).trans ?_
    refine (pfib_pfaceIso c f (t.along (faceHom g hg)) j h0 hn
      (suppOmit (faceHom g hg) t j h0 hn hs) (ptOmit (faceHom g hg) t j h0 hn hs x) _).trans ?_
    refine faceIso_heq c rfl HEq.rfl _ _ _ _ _ _ _ _ ?_ _ _ ?_
    · exact (ptOmit_heq f _ _ _ _ _ _).symm.trans
        ((ptOmit_heq (faceHom g hg) t j h0 hn hs x).symm.trans hx)
    · refine (theta_heq c f _ _ _ _ _ _ _ _).trans (HEq.trans ?_ ha)
      refine (pfib_heq c f (FlowTriple.along_omit (faceHom g hg) t j h0 hn).symm
        (kappa_omit (faceHom g hg) t j h0 hn hs).symm _
        (Atlas.cornerHomeo (diagram E f) (faceHom g hg) _ _ x)
        (ptOmit_heq (faceHom g hg) t j h0 hn hs x).symm _ _
        (theta_heq (ResolutionPullback.orientationCore c f) (faceHom g hg)
          _ _ _ _ _ _ _ a)).trans ?_
      exact heq_of_eq (Phi_comp c f g hg _ _ x a _).symm

end Comp

end Main

end ImplicitAtlas.Full.FA.ResolutionPullback.CoreData

namespace ImplicitAtlas.Full.FA.ResolutionPullback

open CoreData Diagram

/-- Remark 7.5.4: `f*ω` sends the sections `ω(fσ,p,q)` to `ω(σ,p,q)`, and `δ*f*ω = (f∘δ)*ω` for
face inclusions `δ`. -/
theorem core_proved :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E)
      (c : CornerAtlas.CoherentOrientationCore A.toCornerAtlas),
      (∀ {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z) (t : FlowTriple (Generators.pullback f P))
          (h : (ResolutionPullback.diagram E f).X.Supp t),
        ∃ (h' : E.X.Supp (t.along f))
          (e : CornerSpace (ResolutionPullback.diagram E f).toFlowCategoryDiagram t
              (FModule.Strata.top (ResolutionPullback.diagram E f).X t h) ≃ₜ
            CornerSpace E.toFlowCategoryDiagram (t.along f)
              (FModule.Strata.top E.X (t.along f) h'))
          (θ : ∀ x, ↥(((ResolutionPullback.orientationCore c f).O t
                (FModule.Strata.top (ResolutionPullback.diagram E f).X t h)).fiber x) ≃ₗ[ℤ]
              ↥((c.O (t.along f) (FModule.Strata.top E.X (t.along f) h')).fiber (e x))),
          (∀ x, HEq x.val (e x).val) ∧
          ∀ x, θ x ((ResolutionPullback.orientationCore c f).ω t h x) =
            c.ω (t.along f) h' (e x)) ∧
      (∀ {m k : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex m) Z) (g : Fin (k + 1) → Fin (m + 1))
          (hg : StrictMono g),
        let δ : SemiBase.Hom (SemiBase.stdSimplex k) (SemiBase.stdSimplex m) :=
          ⟨fun τ => ⟨g ∘ τ.1, hg.comp τ.2⟩, fun _ _ _ => rfl⟩
        HEq (ResolutionPullback.orientationCore (ResolutionPullback.orientationCore c f) δ)
          (ResolutionPullback.orientationCore c (SemiBase.Hom.comp f δ))) := by
  intro Z P H _ E A c
  refine ⟨fun {Y} f t h => ?_, fun {m k} f g hg => core_comp c f g hg⟩
  have key : ∀ (S : E.X.Strata (t.along f))
      (_ : kappa E f t (FModule.Strata.top (diagram E f).X t h) = S)
      (hS' : S = FModule.Strata.top E.X (t.along f) (suppAlong f t h)),
      ∃ (e : CornerSpace (diagram E f).toFlowCategoryDiagram t
          (FModule.Strata.top (diagram E f).X t h) ≃ₜ
            CornerSpace E.toFlowCategoryDiagram (t.along f) S)
        (θ : ∀ x, ↥((pO c f t (FModule.Strata.top (diagram E f).X t h)).fiber x) ≃ₗ[ℤ]
          ↥((c.O (t.along f) S).fiber (e x))),
        (∀ x, HEq x.val (e x).val) ∧
        ∀ x, θ x (pomega c f t h x) =
          omegaAt c (t.along f) (suppAlong f t h) S hS' (e x) := by
    intro S hS hS'
    subst hS
    exact ⟨Atlas.cornerHomeo E f t _, fun x => pfib c f t _ x, fun _ => HEq.rfl,
      fun x => pfib_pomega c f t h x⟩
  obtain ⟨e, θ, h1, h2⟩ := key _ (kappa_top f t h) rfl
  exact ⟨suppAlong f t h, e, θ, h1, h2⟩

end ImplicitAtlas.Full.FA.ResolutionPullback

end
