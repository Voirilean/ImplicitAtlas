import ImplicitAtlas.Specs.Full.EQ.OpenOrientationPieces
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Features

/-! Pardon, arXiv:1309.2370v6, Definitions 6.1.6, 7.2.4, 7.2.6.
The coherent orientation core on the restricted atlas is obtained by conjugating the
original one with the supplied stalk isomorphisms. -/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section
open scoped TensorProduct
open Classical

namespace ImplicitAtlas.Impl.Full.EQ.OpenOrientationCore.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CornerAtlas
open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.OpenOrientation

/-! ## Families on images and graded lines -/

theorem exists_pushfam {X Y : Type} (F : Y → Type) (j : X → Y) (hj : Function.Injective j)
    (K : Set X) (φ : ∀ x : K, F (j x.1)) :
    ∃ μ : ∀ w : ↥(j '' K), F w.1,
      ∀ x : K, μ ⟨j x.1, Set.mem_image_of_mem j x.2⟩ = φ x := by
  have key : ∀ w : ↥(j '' K), ∃ y : F w.1, ∀ x : K, j x.1 = w.1 → HEq y (φ x) := by
    rintro ⟨w, x, hx, rfl⟩
    refine ⟨φ ⟨x, hx⟩, fun x' hx' => ?_⟩
    obtain rfl : x' = ⟨x, hx⟩ := Subtype.ext (hj hx')
    exact HEq.rfl
  choose μ hμ using key
  exact ⟨μ, fun x => eq_of_heq (hμ ⟨_, _⟩ x rfl)⟩

theorem section_mono {X : Type} [TopologicalSpace X] (O : GA.OrientationSystem X ℤ)
    {K : Set X} {s : ∀ x : ↥K, O.fiber x.val} (h : GA.IsSection O K s)
    (K' : Set X) (hK : K' ⊆ K) :
    GA.IsSection O K' (fun x => s ⟨x.1, hK x.2⟩) := by
  intro x
  obtain ⟨V, hV, a, ha⟩ := h ⟨x.1, hK x.2⟩
  exact ⟨V, hV, a, fun y hy => ha ⟨y.1, hK y.2⟩ hy⟩

theorem line_smul {l₁ l₂ : VA.GradedOrientationLine} (h : l₁ = l₂) (x : l₂.carrier) (n : ℤ) :
    cast (congrArg (fun l : VA.GradedOrientationLine => l.carrier) h.symm) (n • x) =
      n • cast (congrArg (fun l : VA.GradedOrientationLine => l.carrier) h.symm) x := by
  subst h; rfl

theorem line_unit {l₁ l₂ : VA.GradedOrientationLine} (h : l₁ = l₂) (x : l₂.carrier)
    (hx : ∃ ε : l₂.carrier ≃ₗ[ℤ] ℤ, ε x = 1) :
    ∃ ε : l₁.carrier ≃ₗ[ℤ] ℤ,
      ε (cast (congrArg (fun l : VA.GradedOrientationLine => l.carrier) h.symm) x) = 1 := by
  subst h; exact hx

theorem line_cob {l₁ l₁' l₂ l₂' : VA.GradedOrientationLine} (h₁ : l₁ = l₁') (h₂ : l₂ = l₂')
    (f : l₁.carrier ≃ₗ[ℤ] l₂.carrier) (g : l₁'.carrier ≃ₗ[ℤ] l₂'.carrier) (hfg : HEq f g)
    (x : l₁'.carrier) (y : l₂'.carrier) (hgx : g x = y) :
    f (cast (congrArg (fun l : VA.GradedOrientationLine => l.carrier) h₁.symm) x) =
      cast (congrArg (fun l : VA.GradedOrientationLine => l.carrier) h₂.symm) y := by
  subst h₁ h₂
  obtain rfl := eq_of_heq hfg
  exact hgx

theorem of_cast_strat {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] {n m : ℤ} (h : n = m)
    (B : VA.StratifiedAtlas X S ι n)
    (Q : ∀ st : VA.Stratification X S, VA.StratumOrientationData S st.dim → Prop)
    (hQ : Q (cast (congrArg (fun k : ℤ => VA.StratifiedAtlas X S ι k) h) B).baseStrata
      (cast (congrArg (fun k : ℤ => VA.StratifiedAtlas X S ι k) h) B).orientData) :
    Q B.baseStrata B.orientData := by
  subst h; exact hQ

/-! ## The original orientation at arbitrary presentations of its strata -/

section Original

variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} (ω : EquivariantCoherentOrientation E A)

def fibCongr {t : FlowTriple P} {a b : E.X.Strata t} (hab : a = b)
    (x : CornerSpace E.toFlowCategoryDiagram t a) (y : CornerSpace E.toFlowCategoryDiagram t b)
    (hxy : x.1 = y.1) : (ω.O t a).fiber x ≃ₗ[ℤ] (ω.O t b).fiber y := by
  subst hab
  obtain rfl : x = y := Subtype.ext hxy
  exact LinearEquiv.refl _ _

theorem fibCongr_heq {t : FlowTriple P} {a b : E.X.Strata t} (hab : a = b)
    (x : CornerSpace E.toFlowCategoryDiagram t a) (y : CornerSpace E.toFlowCategoryDiagram t b)
    (hxy : x.1 = y.1) (v : (ω.O t a).fiber x) : HEq (fibCongr ω hab x y hxy v) v := by
  subst hab
  obtain rfl : x = y := Subtype.ext hxy
  exact HEq.rfl

def omegaAt (t : FlowTriple P) (h : E.X.Supp t) (a : E.X.Strata t)
    (ha : a = FModule.Strata.top E.X t h) (x : CornerSpace E.toFlowCategoryDiagram t a) :
    (ω.O t a).fiber x := by
  subst ha
  exact ω.ω t h x

theorem omegaAt_heq (t : FlowTriple P) (h : E.X.Supp t) (a : E.X.Strata t)
    (ha : a = FModule.Strata.top E.X t h) (x : CornerSpace E.toFlowCategoryDiagram t a)
    (y : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)) (hxy : x.1 = y.1) :
    HEq (omegaAt ω t h a ha x) (ω.ω t h y) := by
  subst ha
  obtain rfl : x = y := Subtype.ext hxy
  exact HEq.rfl

theorem omegaAt_section (t : FlowTriple P) (h : E.X.Supp t) (a : E.X.Strata t)
    (ha : a = FModule.Strata.top E.X t h) :
    GA.IsSection (ω.O t a) Set.univ (fun x => omegaAt ω t h a ha x.1) := by
  subst ha
  exact ω.ω_section t h

def faceAt (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h' : E.X.Supp (t.omit k h0 hn)) (a : E.X.Strata (t.omit k h0 hn))
    (ha : a = FModule.Strata.top E.X _ h') (b : E.X.Strata t)
    (hb : b = omittedFace (D := E.toFlowCategoryDiagram) t k h0 hn h')
    (x : CornerSpace E.toFlowCategoryDiagram (t.omit k h0 hn) a)
    (z : CornerSpace E.toFlowCategoryDiagram t b)
    (hz : z.1 = facePoint (D := E.toFlowCategoryDiagram) t k h0 hn x.1) :
    (ω.O (t.omit k h0 hn) a).fiber x ≃ₗ[ℤ] (ω.O t b).fiber z := by
  subst ha hb
  obtain ⟨z, hz'⟩ := z
  dsimp only at hz
  subst hz
  exact ω.faceIso t k h0 hn h' x

theorem faceAt_heq (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h' : E.X.Supp (t.omit k h0 hn)) (a : E.X.Strata (t.omit k h0 hn))
    (ha : a = FModule.Strata.top E.X _ h') (b : E.X.Strata t)
    (hb : b = omittedFace (D := E.toFlowCategoryDiagram) t k h0 hn h')
    (x : CornerSpace E.toFlowCategoryDiagram (t.omit k h0 hn) a)
    (z : CornerSpace E.toFlowCategoryDiagram t b)
    (hz : z.1 = facePoint (D := E.toFlowCategoryDiagram) t k h0 hn x.1)
    (x₀ : CornerSpace E.toFlowCategoryDiagram (t.omit k h0 hn) (FModule.Strata.top E.X _ h'))
    (hx : x.1 = x₀.1) (v : (ω.O (t.omit k h0 hn) a).fiber x)
    (v₀ : (ω.O (t.omit k h0 hn) (FModule.Strata.top E.X _ h')).fiber x₀) (hv : HEq v v₀) :
    HEq (faceAt ω t k h0 hn h' a ha b hb x z hz v) (ω.faceIso t k h0 hn h' x₀ v₀) := by
  subst ha hb
  obtain rfl : x = x₀ := Subtype.ext hx
  obtain rfl := eq_of_heq hv
  obtain ⟨z, hz'⟩ := z
  dsimp only at hz
  subst hz
  exact HEq.rfl

theorem face_lawAt (t : FlowTriple P) (ht : E.X.Supp t) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) (h' : E.X.Supp (t.omit k h0 hn)) (a : E.X.Strata (t.omit k h0 hn))
    (ha : a = FModule.Strata.top E.X _ h') (b : E.X.Strata t)
    (hb : b = omittedFace (D := E.toFlowCategoryDiagram) t k h0 hn h')
    (c : E.X.Strata t) (hc : c = FModule.Strata.top E.X t ht)
    (hinc : FaceIncidence (D := E.toFlowCategoryDiagram) t b c)
    (x : CornerSpace E.toFlowCategoryDiagram (t.omit k h0 hn) a)
    (z : CornerSpace E.toFlowCategoryDiagram t b)
    (hz : z.1 = facePoint (D := E.toFlowCategoryDiagram) t k h0 hn x.1) :
    -(faceAt ω t k h0 hn h' a ha b hb x z hz (omegaAt ω _ h' a ha x)) =
      paritySign (((k : ℕ) : ℤ) + P.grade (Z.toSemiBase.vertex t.σ) t.p) •
        ω.boundaryIso t c b hinc z.1 z.2 (omegaAt ω t ht c hc ⟨z.1, z.2.trans hinc.1⟩) := by
  subst ha hb hc
  obtain ⟨z, hz'⟩ := z
  dsimp only at hz ⊢
  subst hz
  have key := ω.face_law t ht k h0 hn h' x
  rw [ω.boundaryReadout t _ _ (omittedFace_incidence t ht k h0 hn h')] at key
  exact key

theorem face_sectionAt (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) (h' : E.X.Supp (t.omit k h0 hn)) (a : E.X.Strata (t.omit k h0 hn))
    (ha : a = FModule.Strata.top E.X _ h') (b : E.X.Strata t)
    (hb : b = omittedFace (D := E.toFlowCategoryDiagram) t k h0 hn h')
    (K : Set (CornerSpace E.toFlowCategoryDiagram (t.omit k h0 hn) a))
    (ν : ∀ x : ↥K, (ω.O (t.omit k h0 hn) a).fiber x.1)
    (hν : GA.IsSection (ω.O (t.omit k h0 hn) a) K ν)
    (K' : Set (CornerSpace E.toFlowCategoryDiagram t b))
    (μ : ∀ w : ↥K', (ω.O t b).fiber w.1)
    (hw : ∀ w : ↥K', ∃ x : ↥K,
      ∃ hz : w.1.1 = facePoint (D := E.toFlowCategoryDiagram) t k h0 hn x.1.1,
        HEq (μ w) (faceAt ω t k h0 hn h' a ha b hb x.1 w.1 hz (ν x))) :
    GA.IsSection (ω.O t b) K' μ := by
  have hfa := faceAt_heq ω t k h0 hn h' a ha b hb
  subst ha hb
  refine ω.continuous.face_section t k h0 hn h' K ν hν K' μ (fun w => ?_)
  obtain ⟨x, hz, hμ⟩ := hw w
  exact ⟨x, hz.symm, hμ.trans (hfa x.1 w.1 hz x.1 rfl (ν x) (ν x) HEq.rfl)⟩

def prodAt (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : E.X.Supp (t.left k q hl)) (h₂ : E.X.Supp (t.right k q hr))
    (a : E.X.Strata (t.left k q hl)) (ha : a = FModule.Strata.top E.X _ h₁)
    (b : E.X.Strata (t.right k q hr)) (hb : b = FModule.Strata.top E.X _ h₂)
    (p : E.X.Strata t)
    (hp : p = productFace (D := E.toFlowCategoryDiagram) t k q hl hr h₁ h₂)
    (x : CornerSpace E.toFlowCategoryDiagram (t.left k q hl) a)
    (y : CornerSpace E.toFlowCategoryDiagram (t.right k q hr) b)
    (z : CornerSpace E.toFlowCategoryDiagram t p)
    (hz : z.1 = prodPoint (D := E.toFlowCategoryDiagram) t k q hl hr x.1 y.1) :
    ((ω.O (t.left k q hl) a).fiber x ⊗[ℤ] (ω.O (t.right k q hr) b).fiber y) ≃ₗ[ℤ]
      (ω.O t p).fiber z := by
  subst ha hb hp
  obtain ⟨z, hz'⟩ := z
  dsimp only at hz
  subst hz
  exact ω.prodIso t k q hl hr h₁ h₂ x y

theorem prodAt_heq (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : E.X.Supp (t.left k q hl)) (h₂ : E.X.Supp (t.right k q hr))
    (a : E.X.Strata (t.left k q hl)) (ha : a = FModule.Strata.top E.X _ h₁)
    (b : E.X.Strata (t.right k q hr)) (hb : b = FModule.Strata.top E.X _ h₂)
    (p : E.X.Strata t)
    (hp : p = productFace (D := E.toFlowCategoryDiagram) t k q hl hr h₁ h₂)
    (x : CornerSpace E.toFlowCategoryDiagram (t.left k q hl) a)
    (y : CornerSpace E.toFlowCategoryDiagram (t.right k q hr) b)
    (z : CornerSpace E.toFlowCategoryDiagram t p)
    (hz : z.1 = prodPoint (D := E.toFlowCategoryDiagram) t k q hl hr x.1 y.1)
    (x₀ : CornerSpace E.toFlowCategoryDiagram (t.left k q hl) (FModule.Strata.top E.X _ h₁))
    (y₀ : CornerSpace E.toFlowCategoryDiagram (t.right k q hr) (FModule.Strata.top E.X _ h₂))
    (hx : x.1 = x₀.1) (hy : y.1 = y₀.1)
    (v : (ω.O (t.left k q hl) a).fiber x) (w : (ω.O (t.right k q hr) b).fiber y)
    (v₀ : (ω.O (t.left k q hl) (FModule.Strata.top E.X _ h₁)).fiber x₀)
    (w₀ : (ω.O (t.right k q hr) (FModule.Strata.top E.X _ h₂)).fiber y₀)
    (hv : HEq v v₀) (hw : HEq w w₀) :
    HEq (prodAt ω t k q hl hr h₁ h₂ a ha b hb p hp x y z hz (v ⊗ₜ[ℤ] w))
      (ω.prodIso t k q hl hr h₁ h₂ x₀ y₀ (v₀ ⊗ₜ[ℤ] w₀)) := by
  subst ha hb hp
  obtain rfl : x = x₀ := Subtype.ext hx
  obtain rfl : y = y₀ := Subtype.ext hy
  obtain rfl := eq_of_heq hv
  obtain rfl := eq_of_heq hw
  obtain ⟨z, hz'⟩ := z
  dsimp only at hz
  subst hz
  exact HEq.rfl

theorem prod_lawAt (t : FlowTriple P) (ht : E.X.Supp t) (k : Fin (t.n + 1))
    (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : E.X.Supp (t.left k q hl)) (h₂ : E.X.Supp (t.right k q hr))
    (a : E.X.Strata (t.left k q hl)) (ha : a = FModule.Strata.top E.X _ h₁)
    (b : E.X.Strata (t.right k q hr)) (hb : b = FModule.Strata.top E.X _ h₂)
    (p : E.X.Strata t)
    (hp : p = productFace (D := E.toFlowCategoryDiagram) t k q hl hr h₁ h₂)
    (c : E.X.Strata t) (hc : c = FModule.Strata.top E.X t ht)
    (hinc : FaceIncidence (D := E.toFlowCategoryDiagram) t p c)
    (x : CornerSpace E.toFlowCategoryDiagram (t.left k q hl) a)
    (y : CornerSpace E.toFlowCategoryDiagram (t.right k q hr) b)
    (z : CornerSpace E.toFlowCategoryDiagram t p)
    (hz : z.1 = prodPoint (D := E.toFlowCategoryDiagram) t k q hl hr x.1 y.1) :
    prodAt ω t k q hl hr h₁ h₂ a ha b hb p hp x y z hz
        (omegaAt ω _ h₁ a ha x ⊗ₜ[ℤ] omegaAt ω _ h₂ b hb y) =
      paritySign (((k : ℕ) : ℤ) + P.grade (Z.toSemiBase.vertex t.σ) t.p) •
        ω.boundaryIso t c p hinc z.1 z.2 (omegaAt ω t ht c hc ⟨z.1, z.2.trans hinc.1⟩) := by
  subst ha hb hp hc
  obtain ⟨z, hz'⟩ := z
  dsimp only at hz ⊢
  subst hz
  have key := ω.prod_law t ht k q hl hr h₁ h₂ x y
  rw [ω.boundaryReadout t _ _ (productFace_incidence t ht k q hl hr h₁ h₂)] at key
  exact key

theorem prod_sectionAt (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : E.X.Supp (t.left k q hl)) (h₂ : E.X.Supp (t.right k q hr))
    (a : E.X.Strata (t.left k q hl)) (ha : a = FModule.Strata.top E.X _ h₁)
    (b : E.X.Strata (t.right k q hr)) (hb : b = FModule.Strata.top E.X _ h₂)
    (p : E.X.Strata t)
    (hp : p = productFace (D := E.toFlowCategoryDiagram) t k q hl hr h₁ h₂)
    (K₁ : Set (CornerSpace E.toFlowCategoryDiagram (t.left k q hl) a))
    (K₂ : Set (CornerSpace E.toFlowCategoryDiagram (t.right k q hr) b))
    (ν₁ : ∀ x : ↥K₁, (ω.O (t.left k q hl) a).fiber x.1)
    (ν₂ : ∀ x : ↥K₂, (ω.O (t.right k q hr) b).fiber x.1)
    (hν₁ : GA.IsSection (ω.O (t.left k q hl) a) K₁ ν₁)
    (hν₂ : GA.IsSection (ω.O (t.right k q hr) b) K₂ ν₂)
    (K' : Set (CornerSpace E.toFlowCategoryDiagram t p))
    (μ : ∀ w : ↥K', (ω.O t p).fiber w.1)
    (hw : ∀ w : ↥K', ∃ x : ↥K₁, ∃ y : ↥K₂,
      ∃ hz : w.1.1 = prodPoint (D := E.toFlowCategoryDiagram) t k q hl hr x.1.1 y.1.1,
        HEq (μ w) (prodAt ω t k q hl hr h₁ h₂ a ha b hb p hp x.1 y.1 w.1 hz
          (ν₁ x ⊗ₜ[ℤ] ν₂ y))) :
    GA.IsSection (ω.O t p) K' μ := by
  have hpr := prodAt_heq ω t k q hl hr h₁ h₂ a ha b hb p hp
  subst ha hb hp
  refine ω.continuous.prod_section t k q hl hr h₁ h₂ K₁ K₂ ν₁ ν₂ hν₁ hν₂ K' μ (fun w => ?_)
  obtain ⟨x, y, hz, hμ⟩ := hw w
  exact ⟨x, y, hz.symm, hμ.trans (hpr x.1 y.1 w.1 hz x.1 y.1 rfl rfl (ν₁ x) (ν₂ y) (ν₁ x) (ν₂ y)
    HEq.rfl HEq.rfl)⟩

def thetaAt (g : H) (t : FlowTriple P) (h₁ : E.X.Supp t) (a : E.X.Strata t)
    (ha : a = FModule.Strata.top E.X t h₁) (t' : FlowTriple P) (ht : t' = E.gen.triple g t)
    (a' : E.X.Strata t') (h₂ : E.X.Supp t') (ha' : a' = FModule.Strata.top E.X t' h₂)
    (x : CornerSpace E.toFlowCategoryDiagram t a)
    (y : CornerSpace E.toFlowCategoryDiagram t' a') (hy : HEq y.1 (E.act g t x.1)) :
    (ω.O t a).fiber x ≃ₗ[ℤ] (ω.O t' a').fiber y := by
  subst ht
  subst ha ha'
  obtain ⟨y, hy'⟩ := y
  have e := eq_of_heq hy
  dsimp only at e
  subst e
  exact ω.θ g t h₁ x

theorem thetaAt_heq (g : H) (t : FlowTriple P) (h₁ : E.X.Supp t) (a : E.X.Strata t)
    (ha : a = FModule.Strata.top E.X t h₁) (t' : FlowTriple P) (ht : t' = E.gen.triple g t)
    (a' : E.X.Strata t') (h₂ : E.X.Supp t') (ha' : a' = FModule.Strata.top E.X t' h₂)
    (x : CornerSpace E.toFlowCategoryDiagram t a)
    (y : CornerSpace E.toFlowCategoryDiagram t' a') (hy : HEq y.1 (E.act g t x.1))
    (x₀ : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h₁)) (hx : x.1 = x₀.1)
    (v : (ω.O t a).fiber x) (v₀ : (ω.O t (FModule.Strata.top E.X t h₁)).fiber x₀) (hv : HEq v v₀) :
    HEq (thetaAt ω g t h₁ a ha t' ht a' h₂ ha' x y hy v) (ω.θ g t h₁ x₀ v₀) := by
  subst ht
  subst ha ha'
  obtain rfl : x = x₀ := Subtype.ext hx
  obtain rfl := eq_of_heq hv
  obtain ⟨y, hy'⟩ := y
  have e := eq_of_heq hy
  dsimp only at e
  subst e
  exact HEq.rfl

theorem theta_omegaAt (g : H) (t : FlowTriple P) (h₁ : E.X.Supp t) (a : E.X.Strata t)
    (ha : a = FModule.Strata.top E.X t h₁) (t' : FlowTriple P) (ht : t' = E.gen.triple g t)
    (a' : E.X.Strata t') (h₂ : E.X.Supp t') (ha' : a' = FModule.Strata.top E.X t' h₂)
    (x : CornerSpace E.toFlowCategoryDiagram t a)
    (y : CornerSpace E.toFlowCategoryDiagram t' a') (hy : HEq y.1 (E.act g t x.1)) :
    thetaAt ω g t h₁ a ha t' ht a' h₂ ha' x y hy (omegaAt ω t h₁ a ha x) =
      omegaAt ω t' h₂ a' ha' y := by
  subst ht
  subst ha ha'
  obtain ⟨y, hy'⟩ := y
  have e := eq_of_heq hy
  dsimp only at e
  subst e
  exact ω.invariant g t h₁ x

theorem theta_sectionAt (g : H) (t : FlowTriple P) (h₁ : E.X.Supp t) (a : E.X.Strata t)
    (ha : a = FModule.Strata.top E.X t h₁) (t' : FlowTriple P) (ht : t' = E.gen.triple g t)
    (a' : E.X.Strata t') (h₂ : E.X.Supp t') (ha' : a' = FModule.Strata.top E.X t' h₂)
    (K : Set (CornerSpace E.toFlowCategoryDiagram t a))
    (ν : ∀ x : ↥K, (ω.O t a).fiber x.1) (hν : GA.IsSection (ω.O t a) K ν)
    (K' : Set (CornerSpace E.toFlowCategoryDiagram t' a'))
    (μ : ∀ w : ↥K', (ω.O t' a').fiber w.1)
    (hw : ∀ w : ↥K', ∃ x : ↥K, ∃ hy : HEq w.1.1 (E.act g t x.1.1),
      HEq (μ w) (thetaAt ω g t h₁ a ha t' ht a' h₂ ha' x.1 w.1 hy (ν x))) :
    GA.IsSection (ω.O t' a') K' μ := by
  have hth := thetaAt_heq ω g t h₁ a ha t' ht a' h₂ ha'
  subst ht
  subst ha ha'
  refine ω.theta_pinned.theta_section g t h₁ K ν hν K' μ (fun w => ?_)
  obtain ⟨x, hy, hμ⟩ := hw w
  exact ⟨x, (eq_of_heq hy).symm, hμ.trans (hth x.1 w.1 hy x.1 rfl (ν x) (ν x) HEq.rfl)⟩

theorem anticomm (t : FlowTriple P) (s s₁ s₁' s₂ : E.X.Strata t)
    (i₁ : FaceIncidence (D := E.toFlowCategoryDiagram) t s₁ s)
    (i₁' : FaceIncidence (D := E.toFlowCategoryDiagram) t s₁' s)
    (i₂ : FaceIncidence (D := E.toFlowCategoryDiagram) t s₂ s₁)
    (i₂' : FaceIncidence (D := E.toFlowCategoryDiagram) t s₂ s₁')
    (hne : s₁ ≠ s₁') (x : E.X.obj t) (hx : (E.stratification t).level x ≤ s₂)
    (w : (ω.O t s).fiber ⟨x, (hx.trans i₂.1).trans i₁.1⟩) :
    ω.boundaryIso t s₁ s₂ i₂ x hx (ω.boundaryIso t s s₁ i₁ x (hx.trans i₂.1) w) =
      -(ω.boundaryIso t s₁' s₂ i₂' x hx (ω.boundaryIso t s s₁' i₁' x (hx.trans i₂'.1) w)) := by
  obtain ⟨ν, hν⟩ : ∃ ν : ∀ y : CornerSpace E.toFlowCategoryDiagram t s, (ω.O t s).fiber y,
      ν ⟨x, (hx.trans i₂.1).trans i₁.1⟩ = w :=
    ⟨Function.update (fun y => 0) ⟨x, (hx.trans i₂.1).trans i₁.1⟩ w, Function.update_self _ _ _⟩
  have key := ω.doubleFace t s ν s₁ s₁' s₂ i₁.1 i₁'.1 i₂.1 i₂'.1 ⟨i₁, i₁', i₂, i₂', hne⟩ x hx
  rw [ω.boundaryReadout t s₁ s₂ i₂, ω.boundaryReadout t s₁' s₂ i₂'] at key
  simp only [ω.boundaryReadout t s s₁ i₁, ω.boundaryReadout t s s₁' i₁'] at key
  rw [← hν]
  exact key

end Original

/-! ## The restriction -/

section Lift

variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {V : CornerDomains A}
  (L : EquivariantCornerRestriction B V)

abbrev S (t : FlowTriple P) (s : L.diagram.X.Strata t) : E.X.Strata t := L.inclusion.stratum t s

abbrev J (t : FlowTriple P) (s : L.diagram.X.Strata t)
    (x : CornerSpace L.diagram.toFlowCategoryDiagram t s) :
    CornerSpace E.toFlowCategoryDiagram t (S L t s) :=
  L.inclusion.cornerJ t s x

theorem J_inj (t : FlowTriple P) (s : L.diagram.X.Strata t) : Function.Injective (J L t s) := by
  intro x y h
  have h1 : (L.inclusion.incl t x.1).1 = (L.inclusion.incl t y.1).1 :=
    congrArg (fun z : CornerSpace E.toFlowCategoryDiagram t (S L t s) => z.1) h
  exact Subtype.ext ((L.inclusion.incl t).injective (Subtype.ext h1))

theorem S_val (t : FlowTriple P) (s : L.diagram.X.Strata t) : (S L t s).1 = s.1 :=
  L.inclusion.stratum_factors t s

theorem elem_iff (t : FlowTriple P) (u v : L.diagram.X.Strata t) :
    IsElementaryStep E.toFlowCategoryDiagram (S L t u) (S L t v) ↔
      IsElementaryStep L.diagram.toFlowCategoryDiagram u v := by
  unfold IsElementaryStep
  rw [S_val L t u, S_val L t v]

theorem faceInc {t : FlowTriple P} {u v : L.diagram.X.Strata t}
    (h : FaceIncidence (D := L.diagram.toFlowCategoryDiagram) t u v) :
    FaceIncidence (D := E.toFlowCategoryDiagram) t (S L t u) (S L t v) := by
  refine ⟨(L.inclusion.stratum t).monotone h.1, (elem_iff L t u v).2 h.2.1, ?_⟩
  rw [L.inclusion.codim t u, L.inclusion.codim t v]
  exact h.2.2

theorem upward (t : FlowTriple P) (s : L.diagram.X.Strata t) (c : E.X.Strata t)
    (h : S L t s ≤ c) : ∃ u : L.diagram.X.Strata t, S L t u = c := by
  have h' : s.1 ≤ c.1 := by
    have h2 : (S L t s).1 ≤ c.1 := h
    rwa [S_val] at h2
  refine ⟨⟨c.1, AugBoundaryStratum.supp_factor_of_le L.diagram.X h' s.2⟩, Subtype.ext ?_⟩
  exact S_val L t _

def opsEquiv (t : FlowTriple P) (s s₀ : L.diagram.X.Strata t) :
    cornerOps L.diagram.toFlowCategoryDiagram s₀ s ≃
      cornerOps E.toFlowCategoryDiagram (S L t s₀) (S L t s) :=
  Equiv.ofBijective
    (fun c => ⟨S L t c.1, (elem_iff L t s₀ c.1).2 c.2.1, (L.inclusion.stratum t).monotone c.2.2⟩)
    (by
      constructor
      · intro a b h
        exact Subtype.ext ((L.inclusion.stratum t).injective (congrArg Subtype.val h))
      · rintro ⟨c, hel, hle⟩
        have h0 : S L t s₀ ≤ c := by
          obtain ⟨d, -⟩ := hel
          exact (FlowFactors.le_def _ _).2 ⟨d⟩
        obtain ⟨u, rfl⟩ := upward L t s₀ c h0
        exact ⟨⟨u, (elem_iff L t s₀ u).1 hel, (L.inclusion.stratum t).le_iff_le.1 hle⟩, rfl⟩)

theorem opsEquiv_val (t : FlowTriple P) (s s₀ : L.diagram.X.Strata t)
    (c : cornerOps L.diagram.toFlowCategoryDiagram s₀ s) :
    (opsEquiv L t s s₀ c).1 = S L t c.1 := rfl

theorem suppE {t : FlowTriple P} (h : L.diagram.X.Supp t) : E.X.Supp t :=
  (FModule.Strata.nonempty_iff E.X t).1 ⟨S L t (FModule.Strata.top L.diagram.X t h)⟩

theorem topEq {t : FlowTriple P} (h : L.diagram.X.Supp t) :
    S L t (FModule.Strata.top L.diagram.X t h) = FModule.Strata.top E.X t (suppE L h) :=
  Subtype.ext (by rw [S_val]; rfl)

theorem omEq (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h' : L.diagram.X.Supp (t.omit k h0 hn)) :
    S L t (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h') =
      omittedFace (D := E.toFlowCategoryDiagram) t k h0 hn (suppE L h') :=
  Subtype.ext (by rw [S_val]; rfl)

theorem prEq (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : L.diagram.X.Supp (t.left k q hl)) (h₂ : L.diagram.X.Supp (t.right k q hr)) :
    S L t (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂) =
      productFace (D := E.toFlowCategoryDiagram) t k q hl hr (suppE L h₁) (suppE L h₂) :=
  Subtype.ext (by rw [S_val]; rfl)

theorem genEq (g : H) (t : FlowTriple P) : L.diagram.gen.triple g t = E.gen.triple g t := by
  rw [L.inclusion.gen_eq]

theorem normalData_of (hE : A.toCornerAtlas.OrientationDataStatement) :
    L.atlas.toCornerAtlas.OrientationDataStatement := by
  intro t s
  obtain ⟨hd, hp, hA, hlv, hblv, hbd, hrest⟩ := L.cmp.strat t s
  have key := of_cast_strat hd (L.atlas.atlas t s)
    (fun st od => ∃ hdim : ∀ u : CornerStrata L.diagram.toFlowCategoryDiagram t s,
        st.dim u = (A.atlas t (S L t s)).baseStrata.dim (L.inclusion.cornerPhi t s u),
      (∀ u, od.line u = (A.atlas t (S L t s)).orientData.line (L.inclusion.cornerPhi t s u)) ∧
      ∀ (u v : CornerStrata L.diagram.toFlowCategoryDiagram t s) (huv : u ≤ v)
        (hdd : st.dim v = st.dim u + 1),
        HEq (od.coboundary huv hdd)
          ((A.atlas t (S L t s)).orientData.coboundary
            ((L.inclusion.cornerPhi t s).monotone huv)
            ((hdim v).symm.trans (hdd.trans (congrArg (fun n : ℤ => n + 1) (hdim u))))))
    hrest
  obtain ⟨hdim, hline, hcob⟩ := key
  obtain ⟨bE, h1, h2, h3, h4⟩ := hE t (S L t s)
  refine ⟨fun s₀ n ord =>
    cast (congrArg (fun l : VA.GradedOrientationLine => l.carrier) (hline s₀).symm)
      (bE (L.inclusion.cornerPhi t s s₀) n (ord.trans (opsEquiv L t s s₀.1))), ?_, ?_, ?_, ?_⟩
  · intro s₀ n ord π
    dsimp only
    rw [Equiv.trans_assoc, h1]
    exact line_smul (hline s₀) _ _
  · intro s₀ n ord
    exact line_unit (hline s₀) _ (h2 (L.inclusion.cornerPhi t s s₀) n (ord.trans (opsEquiv L t s s₀.1)))
  · intro s₀ n ord
    rw [hline s₀]
    exact h3 _ n (ord.trans (opsEquiv L t s s₀.1))
  · intro s₀ s₁ hle hdd n ord ord' hfirst hsucc
    refine line_cob (hline s₀) (hline s₁) _ _ (hcob s₀ s₁ hle hdd) _ _ ?_
    refine h4 (L.inclusion.cornerPhi t s s₀) (L.inclusion.cornerPhi t s s₁)
      ((L.inclusion.cornerPhi t s).monotone hle) _ n (ord.trans (opsEquiv L t s s₀.1))
      (ord'.trans (opsEquiv L t s s₁.1)) ?_ ?_
    · exact congrArg (S L t) hfirst
    · intro i
      exact (L.inclusion.stratum t).monotone (hsucc i)

variable (ω : EquivariantCoherentOrientation E A) (D : Layers L ω) (hD : Valid L ω D)

def bdry (t : FlowTriple P) (s s' : L.diagram.X.Strata t)
    (h : FaceIncidence (D := L.diagram.toFlowCategoryDiagram) t s' s)
    (x : L.diagram.X.obj t) (hx : (L.diagram.stratification t).level x ≤ s') :
    (D t s).system.fiber ⟨x, hx.trans h.1⟩ ≃ₗ[ℤ] (D t s').system.fiber ⟨x, hx⟩ :=
  ((D t s).beta ⟨x, hx.trans h.1⟩).trans
    ((ω.boundaryIso t (S L t s) (S L t s') (faceInc L h) (L.inclusion.incl t x).val
      (J L t s' ⟨x, hx⟩).2).trans ((D t s').beta ⟨x, hx⟩).symm)

def dop (t : FlowTriple P) (s : L.diagram.X.Strata t)
    (ν : ∀ x : CornerSpace L.diagram.toFlowCategoryDiagram t s, (D t s).system.fiber x)
    (s' : L.diagram.X.Strata t) (x : L.diagram.X.obj t)
    (hx : (L.diagram.stratification t).level x ≤ s') : (D t s').system.fiber ⟨x, hx⟩ :=
  if h : FaceIncidence (D := L.diagram.toFlowCategoryDiagram) t s' s then
    bdry L ω D t s s' h x hx (ν ⟨x, hx.trans h.1⟩)
  else 0

theorem dop_eq (t : FlowTriple P) (s : L.diagram.X.Strata t)
    (ν : ∀ x : CornerSpace L.diagram.toFlowCategoryDiagram t s, (D t s).system.fiber x)
    (s' : L.diagram.X.Strata t) (h : FaceIncidence (D := L.diagram.toFlowCategoryDiagram) t s' s)
    (x : L.diagram.X.obj t) (hx : (L.diagram.stratification t).level x ≤ s') :
    dop L ω D t s ν s' x hx = bdry L ω D t s s' h x hx (ν ⟨x, hx.trans h.1⟩) :=
  dif_pos h

def omegaL (t : FlowTriple P) (h : L.diagram.X.Supp t)
    (x : CornerSpace L.diagram.toFlowCategoryDiagram t (FModule.Strata.top L.diagram.X t h)) :
    (D t (FModule.Strata.top L.diagram.X t h)).system.fiber x :=
  ((D t _).beta x).symm (omegaAt ω t (suppE L h) _ (topEq L h) (J L t _ x))

def faceL (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h' : L.diagram.X.Supp (t.omit k h0 hn))
    (x : CornerSpace L.diagram.toFlowCategoryDiagram (t.omit k h0 hn)
      (FModule.Strata.top L.diagram.X _ h')) :
    (D (t.omit k h0 hn) (FModule.Strata.top L.diagram.X _ h')).system.fiber x ≃ₗ[ℤ]
      (D t (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h')).system.fiber
        ⟨facePoint (D := L.diagram.toFlowCategoryDiagram) t k h0 hn x.val,
          omittedFace_point_le (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h' x⟩ :=
  ((D _ _).beta x).trans
    ((faceAt ω t k h0 hn (suppE L h') _ (topEq L h') _ (omEq L t k h0 hn h') (J L _ _ x)
      (J L t _ ⟨facePoint (D := L.diagram.toFlowCategoryDiagram) t k h0 hn x.val,
        omittedFace_point_le (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h' x⟩)
      (L.inclusion.face t k h0 hn x.1)).trans ((D t _).beta _).symm)

def prodL (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : L.diagram.X.Supp (t.left k q hl)) (h₂ : L.diagram.X.Supp (t.right k q hr))
    (x : CornerSpace L.diagram.toFlowCategoryDiagram (t.left k q hl)
      (FModule.Strata.top L.diagram.X _ h₁))
    (y : CornerSpace L.diagram.toFlowCategoryDiagram (t.right k q hr)
      (FModule.Strata.top L.diagram.X _ h₂)) :
    ((D (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁)).system.fiber x ⊗[ℤ]
      (D (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂)).system.fiber y) ≃ₗ[ℤ]
      (D t (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂)).system.fiber
        ⟨prodPoint (D := L.diagram.toFlowCategoryDiagram) t k q hl hr x.val y.val,
          productFace_point_le (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂ x y⟩ :=
  (TensorProduct.congr ((D _ _).beta x) ((D _ _).beta y)).trans
    ((prodAt ω t k q hl hr (suppE L h₁) (suppE L h₂) _ (topEq L h₁) _ (topEq L h₂) _
      (prEq L t k q hl hr h₁ h₂) (J L _ _ x) (J L _ _ y)
      (J L t _ ⟨prodPoint (D := L.diagram.toFlowCategoryDiagram) t k q hl hr x.val y.val,
        productFace_point_le (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂ x y⟩)
      (L.inclusion.prod t k q hl hr x.1 y.1)).trans ((D t _).beta _).symm)

def thetaL (g : H) (t : FlowTriple P) (h : L.diagram.X.Supp t)
    (x : CornerSpace L.diagram.toFlowCategoryDiagram t (FModule.Strata.top L.diagram.X t h)) :
    (D t (FModule.Strata.top L.diagram.X t h)).system.fiber x ≃ₗ[ℤ]
      (D (L.diagram.gen.triple g t)
        (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))).system.fiber
        ⟨L.diagram.act g t x.val, FModule.Strata.le_top L.diagram.X _ _ _⟩ :=
  ((D t _).beta x).trans
    ((thetaAt ω g t (suppE L h) _ (topEq L h) (L.diagram.gen.triple g t) (genEq L g t) _
      (suppE L (L.diagram.suppAct g t h)) (topEq L (L.diagram.suppAct g t h)) (J L t _ x)
      (J L (L.diagram.gen.triple g t) _ ⟨L.diagram.act g t x.val,
        FModule.Strata.le_top L.diagram.X _ (L.diagram.suppAct g t h) _⟩)
      (L.inclusion.Hcomm g t x.1)).trans ((D (L.diagram.gen.triple g t) _).beta _).symm)

include hD

theorem sec_push (t : FlowTriple P) (s : L.diagram.X.Strata t)
    (K : Set (CornerSpace L.diagram.toFlowCategoryDiagram t s))
    (ν : ∀ x : ↥K, (D t s).system.fiber x.1) (h : GA.IsSection (D t s).system K ν) :
    ∃ μ : ∀ z : ↥(J L t s '' K), (ω.O t (S L t s)).fiber z.1,
      GA.IsSection (ω.O t (S L t s)) (J L t s '' K) μ ∧
      ∀ x : ↥K, μ ⟨J L t s x.1, Set.mem_image_of_mem _ x.2⟩ = (D t s).beta x.1 (ν x) :=
  ((hD t s).2.2.1 K ν).1 h

theorem sec_pull (t : FlowTriple P) (s : L.diagram.X.Strata t)
    (K : Set (CornerSpace L.diagram.toFlowCategoryDiagram t s))
    (ν : ∀ x : ↥K, (D t s).system.fiber x.1)
    (h : ∀ μ : ∀ z : ↥(J L t s '' K), (ω.O t (S L t s)).fiber z.1,
      (∀ x : ↥K, μ ⟨J L t s x.1, Set.mem_image_of_mem _ x.2⟩ = (D t s).beta x.1 (ν x)) →
      GA.IsSection (ω.O t (S L t s)) (J L t s '' K) μ) :
    GA.IsSection (D t s).system K ν := by
  obtain ⟨μ, hμ⟩ := exists_pushfam (fun z => (ω.O t (S L t s)).fiber z) (J L t s)
    (J_inj L t s) K (fun x => (D t s).beta x.1 (ν x))
  exact ((hD t s).2.2.1 K ν).2 ⟨μ, h μ hμ, hμ⟩

theorem sec_pull' (t : FlowTriple P) (s : L.diagram.X.Strata t)
    (K : Set (CornerSpace L.diagram.toFlowCategoryDiagram t s))
    (ν : ∀ x : ↥K, (D t s).system.fiber x.1)
    (M : Set (CornerSpace E.toFlowCategoryDiagram t (S L t s)))
    (μ : ∀ z : ↥M, (ω.O t (S L t s)).fiber z.1)
    (hμ : GA.IsSection (ω.O t (S L t s)) M μ) (hmem : ∀ x : ↥K, J L t s x.1 ∈ M)
    (heq : ∀ x : ↥K, μ ⟨J L t s x.1, hmem x⟩ = (D t s).beta x.1 (ν x)) :
    GA.IsSection (D t s).system K ν := by
  refine sec_pull L ω D hD t s K ν (fun μ' hμ' => ?_)
  have sub : J L t s '' K ⊆ M := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmem ⟨x, hx⟩
  have key := section_mono _ hμ _ sub
  have e : μ' = fun z : ↥(J L t s '' K) => μ ⟨z.1, sub z.2⟩ := by
    funext z
    obtain ⟨z, x, hx, rfl⟩ := z
    exact (hμ' ⟨x, hx⟩).trans (heq ⟨x, hx⟩).symm
  rw [e]
  exact key

theorem bdry_section (t : FlowTriple P) (s s' : L.diagram.X.Strata t)
    (h : FaceIncidence (D := L.diagram.toFlowCategoryDiagram) t s' s)
    (K : Set (CornerSpace L.diagram.toFlowCategoryDiagram t s))
    (ν : ∀ x : ↥K, (D t s).system.fiber x.1) (hν : GA.IsSection (D t s).system K ν) :
    GA.IsSection (D t s').system
      {x : CornerSpace L.diagram.toFlowCategoryDiagram t s' |
        (⟨x.1, le_trans x.2 h.1⟩ : CornerSpace L.diagram.toFlowCategoryDiagram t s) ∈ K}
      (fun x => bdry L ω D t s s' h x.1.1 x.1.2 (ν ⟨⟨x.1.1, le_trans x.1.2 h.1⟩, x.2⟩)) := by
  obtain ⟨μ, hμ, heq⟩ := sec_push L ω D hD t s K ν hν
  have hb := ω.continuous.boundary_section t (S L t s) (S L t s') (faceInc L h) (J L t s '' K) μ hμ
  refine sec_pull' L ω D hD t s' _ _ _ _ hb
    (fun x => ⟨⟨x.1.1, le_trans x.1.2 h.1⟩, x.2, rfl⟩) (fun x => ?_)
  unfold bdry
  simp only [LinearEquiv.trans_apply]
  refine Eq.trans ?_ (LinearEquiv.apply_symm_apply _ _).symm
  exact congrArg _ (heq ⟨⟨x.1.1, le_trans x.1.2 h.1⟩, x.2⟩)

def core : CoherentOrientationCore L.atlas.toCornerAtlas where
  O t s := (D t s).system
  isOrientation t s := (D t s).ident
  orientationCompatible t s := (hD t s).2.1
  locallyOrientable t s := (hD t s).1
  d t s ν s' _ x hx := dop L ω D t s ν s' x hx
  boundaryIso t s s' h x hx := bdry L ω D t s s' h x hx
  boundaryReadout t s s' h ν x hx := dop_eq L ω D t s ν s' h x hx
  boundarySection t s s' h ν hν := by
    have key := bdry_section L ω D hD t s s' h Set.univ (fun x => ν x.1) hν
    have key' := section_mono _ key Set.univ (fun _ _ => Set.mem_univ _)
    have e : (fun x : ↥(Set.univ : Set (CornerSpace L.diagram.toFlowCategoryDiagram t s')) =>
        dop L ω D t s ν s' x.val.val x.val.property) =
        fun x : ↥(Set.univ : Set (CornerSpace L.diagram.toFlowCategoryDiagram t s')) =>
          bdry L ω D t s s' h x.1.1 x.1.2 (ν ⟨x.1.1, le_trans x.1.2 h.1⟩) := by
      funext x
      exact dop_eq L ω D t s ν s' h _ _
    exact e ▸ key'
  normalData := normalData_of L ω.normalData
  ω t h x := omegaL L ω D t h x
  ω_section t h := by
    refine sec_pull' L ω D hD t _ _ _ Set.univ _
      (omegaAt_section ω t (suppE L h) _ (topEq L h)) (fun _ => Set.mem_univ _) (fun x => ?_)
    exact (LinearEquiv.apply_symm_apply _ _).symm
  prodIso t k q hl hr h₁ h₂ x y := prodL L ω D t k q hl hr h₁ h₂ x y
  faceIso t k h0 hn h' x := faceL L ω D t k h0 hn h' x
  prod_law t h k q hl hr h₁ h₂ x y := by
    dsimp only
    rw [dop_eq L ω D t _ _ _ (productFace_incidence t h k q hl hr h₁ h₂)]
    apply ((D t _).beta _).injective
    rw [map_zsmul]
    unfold prodL bdry omegaL
    simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul]
    repeat erw [LinearEquiv.apply_symm_apply]
    exact prod_lawAt ω t (suppE L h) k q hl hr (suppE L h₁) (suppE L h₂) _ (topEq L h₁) _
      (topEq L h₂) _ (prEq L t k q hl hr h₁ h₂) _ (topEq L h)
      (faceInc L (productFace_incidence t h k q hl hr h₁ h₂)) _ _ _ _
  face_law t h k h0 hn h' x := by
    dsimp only
    rw [dop_eq L ω D t _ _ _ (omittedFace_incidence t h k h0 hn h')]
    apply ((D t _).beta _).injective
    rw [map_zsmul, map_neg]
    unfold faceL bdry omegaL
    simp only [LinearEquiv.trans_apply]
    repeat erw [LinearEquiv.apply_symm_apply]
    exact face_lawAt ω t (suppE L h) k h0 hn (suppE L h') _ (topEq L h') _
      (omEq L t k h0 hn h') _ (topEq L h)
      (faceInc L (omittedFace_incidence t h k h0 hn h')) _ _ _
  doubleFace t s ν s₁ s₁' s₂ h₁ h₁' h₂ h₂' diamond x hx := by
    obtain ⟨i₁, i₁', i₂, i₂', hne⟩ := diamond
    simp only [dop_eq L ω D t s₁ _ s₂ i₂, dop_eq L ω D t s₁' _ s₂ i₂',
      dop_eq L ω D t s _ s₁ i₁, dop_eq L ω D t s _ s₁' i₁']
    unfold bdry
    simp only [LinearEquiv.trans_apply]
    repeat erw [LinearEquiv.apply_symm_apply]
    rw [← map_neg]
    exact congrArg _ (anticomm ω t _ _ _ _ (faceInc L i₁) (faceInc L i₁') (faceInc L i₂)
      (faceInc L i₂') (fun e => hne ((L.inclusion.stratum t).injective e)) _ _ _)

theorem core_continuous : (core L ω D hD).Continuous where
  boundary_section t s s' h K ν hν := bdry_section L ω D hD t s s' h K ν hν
  face_section t k h0 hn h' K ν hν K' μ hw := by
    obtain ⟨μ₁, hμ₁, heq₁⟩ := sec_push L ω D hD _ _ K ν hν
    refine sec_pull L ω D hD t _ K' μ (fun μ₂ hμ₂ => ?_)
    refine face_sectionAt ω t k h0 hn (suppE L h') _ (topEq L h') _ (omEq L t k h0 hn h') _ μ₁ hμ₁
      _ μ₂ (fun w => ?_)
    obtain ⟨w, z, hz, rfl⟩ := w
    obtain ⟨x, hx, hμx⟩ := hw ⟨z, hz⟩
    obtain rfl : z = ⟨facePoint (D := L.diagram.toFlowCategoryDiagram) t k h0 hn x.1.1,
        omittedFace_point_le (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h' x.1⟩ :=
      Subtype.ext hx.symm
    refine ⟨⟨J L _ _ x.1, Set.mem_image_of_mem _ x.2⟩, L.inclusion.face t k h0 hn x.1.1, ?_⟩
    apply heq_of_eq
    rw [hμ₂ ⟨_, hz⟩, heq₁ x, eq_of_heq hμx]
    exact LinearEquiv.apply_symm_apply _ _
  prod_section t k q hl hr h₁ h₂ K₁ K₂ ν₁ ν₂ hν₁ hν₂ K' μ hw := by
    obtain ⟨μ₁, hμ₁, heq₁⟩ := sec_push L ω D hD _ _ K₁ ν₁ hν₁
    obtain ⟨μ₂, hμ₂, heq₂⟩ := sec_push L ω D hD _ _ K₂ ν₂ hν₂
    refine sec_pull L ω D hD t _ K' μ (fun μ₃ hμ₃ => ?_)
    refine prod_sectionAt ω t k q hl hr (suppE L h₁) (suppE L h₂) _ (topEq L h₁) _ (topEq L h₂) _
      (prEq L t k q hl hr h₁ h₂) _ _ μ₁ μ₂ hμ₁ hμ₂ _ μ₃ (fun w => ?_)
    obtain ⟨w, z, hz, rfl⟩ := w
    obtain ⟨x, y, hxy, hμz⟩ := hw ⟨z, hz⟩
    obtain rfl : z = ⟨prodPoint (D := L.diagram.toFlowCategoryDiagram) t k q hl hr x.1.1 y.1.1,
        productFace_point_le (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂ x.1 y.1⟩ :=
      Subtype.ext hxy.symm
    refine ⟨⟨J L _ _ x.1, Set.mem_image_of_mem _ x.2⟩, ⟨J L _ _ y.1, Set.mem_image_of_mem _ y.2⟩,
      L.inclusion.prod t k q hl hr x.1.1 y.1.1, ?_⟩
    apply heq_of_eq
    rw [hμ₃ ⟨_, hz⟩, heq₁ x, heq₂ y, eq_of_heq hμz]
    show (D t _).beta _ (prodL L ω D t k q hl hr h₁ h₂ x.1 y.1 (ν₁ x ⊗ₜ[ℤ] ν₂ y)) = _
    unfold prodL
    simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply]

theorem theta_invariant : Invariant L (core L ω D hD) (thetaL L ω D) := by
  intro g t h x
  show thetaL L ω D g t h x (omegaL L ω D t h x) = omegaL L ω D _ _ _
  unfold thetaL omegaL
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact congrArg _ (theta_omegaAt ω _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem theta_section : ThetaSection L (core L ω D hD) (thetaL L ω D) := by
  intro g t h K ν hν K' μ hw
  obtain ⟨μ₁, hμ₁, heq₁⟩ := sec_push L ω D hD _ _ K ν hν
  refine sec_pull L ω D hD _ _ K' μ (fun μ₂ hμ₂ => ?_)
  refine theta_sectionAt ω g t (suppE L h) _ (topEq L h) _ (genEq L g t) _
    (suppE L (L.diagram.suppAct g t h)) (topEq L (L.diagram.suppAct g t h)) _ μ₁ hμ₁ _ μ₂
    (fun w => ?_)
  obtain ⟨w, z, hz, rfl⟩ := w
  obtain ⟨x, hx, hμz⟩ := hw ⟨z, hz⟩
  obtain rfl : z = ⟨L.diagram.act g t x.1.val,
      FModule.Strata.le_top L.diagram.X _ (L.diagram.suppAct g t h) _⟩ := Subtype.ext hx.symm
  refine ⟨⟨J L _ _ x.1, Set.mem_image_of_mem _ x.2⟩, L.inclusion.Hcomm g t x.1.1, ?_⟩
  apply heq_of_eq
  rw [hμ₂ ⟨_, hz⟩, heq₁ x, eq_of_heq hμz]
  show (D _ _).beta _ (thetaL L ω D g t h x.1 (ν x)) = _
  unfold thetaL
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

theorem values : Values L ω (core L ω D hD) (fun t s x => (D t s).beta x) (thetaL L ω D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t h
    refine ⟨suppE L h, fun x => ?_⟩
    have hx' : (E.stratification t).level (J L t _ x).1 ≤
        FModule.Strata.top E.X t (suppE L h) := by
      rw [← topEq L h]
      exact (J L t _ x).2
    refine ⟨⟨(J L t _ x).1, hx'⟩, rfl, ?_, fun g v => ?_⟩
    · show HEq ((D t _).beta x (omegaL L ω D t h x)) _
      unfold omegaL
      rw [LinearEquiv.apply_symm_apply]
      exact omegaAt_heq ω _ _ _ _ _ _ rfl
    · refine ⟨fibCongr ω (topEq L h) (J L t _ x) ⟨(J L t _ x).1, hx'⟩ rfl ((D t _).beta x v),
        (fibCongr_heq ω _ _ _ _ _).symm, ?_⟩
      show HEq ((D _ _).beta _ (thetaL L ω D g t h x v)) _
      unfold thetaL
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      exact thetaAt_heq ω g t (suppE L h) _ (topEq L h) _ (genEq L g t) _
        (suppE L (L.diagram.suppAct g t h)) (topEq L (L.diagram.suppAct g t h)) (J L t _ x) _
        (L.inclusion.Hcomm g t x.1) ⟨(J L t _ x).1, hx'⟩ rfl ((D t _).beta x v) _
        (fibCongr_heq ω (topEq L h) (J L t _ x) ⟨(J L t _ x).1, hx'⟩ rfl ((D t _).beta x v)).symm
  · intro t s u h
    refine ⟨faceInc L h, fun x hx v => ?_⟩
    show (D t u).beta ⟨x, hx⟩ (bdry L ω D t s u h x hx v) = _
    unfold bdry
    simp only [LinearEquiv.trans_apply]
    exact LinearEquiv.apply_symm_apply _ _
  · intro t k h0 hn h
    refine ⟨suppE L h, fun x v => ?_⟩
    have hx' : (E.stratification (t.omit k h0 hn)).level (J L _ _ x).1 ≤
        FModule.Strata.top E.X _ (suppE L h) := by
      rw [← topEq L h]
      exact (J L _ _ x).2
    refine ⟨⟨(J L _ _ x).1, hx'⟩,
      fibCongr ω (topEq L h) (J L _ _ x) ⟨(J L _ _ x).1, hx'⟩ rfl ((D _ _).beta x v), rfl,
      (fibCongr_heq ω _ _ _ _ _).symm, ?_⟩
    show HEq ((D t _).beta _ (faceL L ω D t k h0 hn h x v)) _
    unfold faceL
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact faceAt_heq ω t k h0 hn (suppE L h) _ (topEq L h) _ (omEq L t k h0 hn h) (J L _ _ x) _
      (L.inclusion.face t k h0 hn x.1) ⟨(J L _ _ x).1, hx'⟩ rfl ((D _ _).beta x v) _
      (fibCongr_heq ω (topEq L h) (J L _ _ x) ⟨(J L _ _ x).1, hx'⟩ rfl ((D _ _).beta x v)).symm
  · intro t k q hl hr h u
    refine ⟨suppE L h, suppE L u, fun x y v w => ?_⟩
    have hx' : (E.stratification (t.left k q hl)).level (J L _ _ x).1 ≤
        FModule.Strata.top E.X _ (suppE L h) := by
      rw [← topEq L h]
      exact (J L _ _ x).2
    have hy' : (E.stratification (t.right k q hr)).level (J L _ _ y).1 ≤
        FModule.Strata.top E.X _ (suppE L u) := by
      rw [← topEq L u]
      exact (J L _ _ y).2
    refine ⟨⟨(J L _ _ x).1, hx'⟩, ⟨(J L _ _ y).1, hy'⟩,
      fibCongr ω (topEq L h) (J L _ _ x) ⟨(J L _ _ x).1, hx'⟩ rfl ((D _ _).beta x v),
      fibCongr ω (topEq L u) (J L _ _ y) ⟨(J L _ _ y).1, hy'⟩ rfl ((D _ _).beta y w),
      rfl, rfl, (fibCongr_heq ω _ _ _ _ _).symm, (fibCongr_heq ω _ _ _ _ _).symm, ?_⟩
    show HEq ((D t _).beta _ (prodL L ω D t k q hl hr h u x y (v ⊗ₜ[ℤ] w))) _
    unfold prodL
    simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply]
    exact prodAt_heq ω t k q hl hr (suppE L h) (suppE L u) _ (topEq L h) _ (topEq L u) _
      (prEq L t k q hl hr h u) (J L _ _ x) (J L _ _ y) _ (L.inclusion.prod t k q hl hr x.1 y.1)
      ⟨(J L _ _ x).1, hx'⟩ ⟨(J L _ _ y).1, hy'⟩ rfl rfl ((D _ _).beta x v) ((D _ _).beta y w) _ _
      (fibCongr_heq ω (topEq L h) (J L _ _ x) ⟨(J L _ _ x).1, hx'⟩ rfl ((D _ _).beta x v)).symm
      (fibCongr_heq ω (topEq L u) (J L _ _ y) ⟨(J L _ _ y).1, hy'⟩ rfl ((D _ _).beta y w)).symm

end Lift

theorem proved : ImplicitAtlas.Full.EQ.OpenOrientation.Core := by
  intro Z P H _ E A C B V L _ ω D hD
  exact ⟨core L ω D hD, fun t s x => (D t s).beta x, thetaL L ω D, rfl,
    core_continuous L ω D hD, theta_invariant L ω D hD, theta_section L ω D hD,
    values L ω D hD⟩

end ImplicitAtlas.Impl.Full.EQ.OpenOrientationCore.Proof
end
