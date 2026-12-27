import Mathlib
import ImplicitAtlas.Specs.Full.FA.CornerAtlas
import ImplicitAtlas.Impl.Full.FA.PosetOfStrata.Codimension
import ImplicitAtlas.Specs.Full.GA.OrientationDescent
import ImplicitAtlas.Specs.Full.HA.LocalHomologyProduct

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

The isomorphisms of (7.2.2)–(7.2.3), the boundary orientation and the action on the orientation
sheaves are those induced by the chart maps of a compatible identification of the atlases
(FIX_FA_COHERENT_ORIENTATION).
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

/-! ### 虚定向的图卡几何比较

零点处的取值 `v : chartLine A I y ℤ` 由 relief cycle 代表 (`ReliefCycle.Represents`)。两个图卡之间的实际映射
是否把一个取值送到另一个, 要在零点附近的**图卡内点**(一般不是零点)上比较代表它们的 cycle 的芽:
零点集可以有孤立的角点, 附近没有任何内点零点。 -/

/-- `φ` 是沿指标嵌入 `f` 的逐坐标障碍空间识别 `E_I ≅ E_{f I}`。 -/
def ObsMatches {ι κ : Type} [DecidableEq κ] (L : GA.Labels.{0, 0} ι) (L' : GA.Labels.{0, 0} κ)
    (f : ι → κ) (I : Finset ι) (φ : C(GA.E L I, GA.E L' (I.image f))) : Prop :=
  Function.Injective φ ∧ φ 0 = 0 ∧
    ∀ (e : GA.E L I) (a : ↥I), HEq (φ e ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (e a)

/-- 积图上的识别 `E_I × E_J ≅ E_{f (I ⊔ J)}`, 左因子在前。 -/
def ObsMatchesProd {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (L : GA.Labels.{0, 0} ι) (L' : GA.Labels.{0, 0} κ) (M : GA.Labels.{0, 0} μ)
    (f : ι ⊕ κ → μ) (I : Finset ι) (J : Finset κ)
    (φ : C(GA.E L I × GA.E L' J, GA.E M ((I.disjSum J).image f))) : Prop :=
  Function.Injective φ ∧ φ (0, 0) = 0 ∧
    (∀ p (a : ↥I), HEq (φ p ⟨f (Sum.inl a.1),
      Finset.mem_image_of_mem f (Finset.inl_mem_disjSum.mpr a.2)⟩) (p.1 a)) ∧
    (∀ p (b : ↥J), HEq (φ p ⟨f (Sum.inr b.1),
      Finset.mem_image_of_mem f (Finset.inr_mem_disjSum.mpr b.2)⟩) (p.2 b))

/-- 点局部同调类的推前 `b = f_* a` (目标点与次数由 `HEq` 对齐)。 -/
def PushesTo {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (f : C(U, V)) (u : U) (v : V)
    {n : ℕ} (a : HA.pointH ℤ u n) {m : ℕ} (b : HA.pointH ℤ v m) : Prop :=
  ∀ h : Set.MapsTo f {u}ᶜ {v}ᶜ, HEq (HA.pointMap ℤ u v n f h a) b

section Germ

variable {X₁ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁] {ι₁ : Type}
  [DecidableEq ι₁] {d₁ : ℤ} {A₁ : GA.Atlas X₁ ι₁ d₁} {I₁ : Finset ι₁}
  {X₂ : Type} [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] {ι₂ : Type}
  [DecidableEq ι₂] {d₂ : ℤ} {A₂ : GA.Atlas X₂ ι₂ d₂} {I₂ : Finset ι₂}
  {X₃ : Type} [TopologicalSpace X₃] [CompactSpace X₃] [T2Space X₃] {ι₃ : Type}
  [DecidableEq ι₃] {d₃ : ℤ} {A₃ : GA.Atlas X₃ ι₃ d₃} {I₃ : Finset ι₃}

/-- 图卡内点处 `chartLine` 的元素, 读作局部同调类。 -/
def intPart (y : A₁.Regular I₁) (h : y.val ∉ A₁.charts.bd I₁) (a : GA.chartLine A₁ I₁ y ℤ) :
    HA.pointH ℤ y (GA.regDim A₁ I₁) :=
  (eqToHom (GA.chartLine_of_not_bd A₁ I₁ y h ℤ)).hom a

/-- 图卡边界点处 `chartLine` 的元素, 读作边界的局部同调类 (外法向在前)。 -/
def bdPart (y : A₁.Regular I₁) (h : y.val ∈ A₁.charts.bd I₁) (a : GA.chartLine A₁ I₁ y ℤ) :
    HA.pointH ℤ (⟨y, h⟩ : GA.BoundaryRegular A₁ I₁) (GA.regDim A₁ I₁ - 1) :=
  (eqToHom (GA.chartLine_of_bd A₁ I₁ y h ℤ)).hom a

/-- 图卡间映射 `f` 沿零点 `y` 把取值 `v₁` 送到 `f y` 处的取值 `v₂`: 任取代表它们的 relief cycle
`c₁`、`c₂`, 在 `y` 附近的内点上 `f` 把 `c₁` 的芽推成 `c₂` 的芽。`y` 可以是边界点或角点。 -/
def GermPush (f : C(A₁.Regular I₁, A₂.Regular I₂)) (y : A₁.Regular I₁)
    (v₁ : GA.chartLine A₁ I₁ y ℤ) (v₂ : GA.chartLine A₂ I₂ (f y) ℤ) : Prop :=
  ∀ (K₁ : KSet (A₁.Regular I₁)) (h₁ : y ∈ interior K₁.1) (c₁ : GA.ReliefCycle A₁ I₁ ℤ K₁),
    c₁.Represents y (interior_subset h₁) v₁ →
  ∀ (K₂ : KSet (A₂.Regular I₂)) (h₂ : f y ∈ interior K₂.1) (c₂ : GA.ReliefCycle A₂ I₂ ℤ K₂),
    c₂.Represents (f y) (interior_subset h₂) v₂ →
  ∀ᶠ y₁ in nhds y, ∀ (m₁ : y₁ ∈ K₁.1) (m₂ : f y₁ ∈ K₂.1)
    (b₁ : y₁.val ∉ A₁.charts.bd I₁) (b₂ : (f y₁).val ∉ A₂.charts.bd I₂)
    (a₁ : GA.chartLine A₁ I₁ y₁ ℤ) (a₂ : GA.chartLine A₂ I₂ (f y₁) ℤ),
    c₁.Represents y₁ m₁ a₁ → c₂.Represents (f y₁) m₂ a₂ →
    PushesTo f y₁ (f y₁) (intPart y₁ b₁ a₁) (intPart (f y₁) b₂ a₂)

/-- 面图卡嵌入另一图卡的边界, `j : X_1^reg → ∂X_2^reg`: 面图卡内点处的芽推成边界芽。 -/
def GermBoundary (j : C(A₁.Regular I₁, GA.BoundaryRegular A₂ I₂)) (y : A₁.Regular I₁)
    (v₁ : GA.chartLine A₁ I₁ y ℤ) (v₂ : GA.chartLine A₂ I₂ (j y).val ℤ) : Prop :=
  ∀ (K₁ : KSet (A₁.Regular I₁)) (h₁ : y ∈ interior K₁.1) (c₁ : GA.ReliefCycle A₁ I₁ ℤ K₁),
    c₁.Represents y (interior_subset h₁) v₁ →
  ∀ (K₂ : KSet (A₂.Regular I₂)) (h₂ : (j y).val ∈ interior K₂.1)
    (c₂ : GA.ReliefCycle A₂ I₂ ℤ K₂), c₂.Represents (j y).val (interior_subset h₂) v₂ →
  ∀ᶠ y₁ in nhds y, ∀ (m₁ : y₁ ∈ K₁.1) (m₂ : (j y₁).val ∈ K₂.1)
    (b₁ : y₁.val ∉ A₁.charts.bd I₁)
    (a₁ : GA.chartLine A₁ I₁ y₁ ℤ) (a₂ : GA.chartLine A₂ I₂ (j y₁).val ℤ),
    c₁.Represents y₁ m₁ a₁ → c₂.Represents (j y₁).val m₂ a₂ →
    PushesTo j y₁ (j y₁) (intPart y₁ b₁ a₁) (bdPart (j y₁).val (j y₁).property a₂)

/-- 积图卡 `f : X_1^reg × X_2^reg → X_3^reg`: 两个内点芽的叉积推成积图卡芽的 `sgn` 倍。 -/
def GermProd (l : HA.RelativeShuffleLeibniz ℤ)
    (f : C(A₁.Regular I₁ × A₂.Regular I₂, A₃.Regular I₃))
    (y : A₁.Regular I₁) (y' : A₂.Regular I₂) (sgn : ℤ)
    (v₁ : GA.chartLine A₁ I₁ y ℤ) (v₂ : GA.chartLine A₂ I₂ y' ℤ)
    (v₃ : GA.chartLine A₃ I₃ (f (y, y')) ℤ) : Prop :=
  ∀ (K₁ : KSet (A₁.Regular I₁)) (h₁ : y ∈ interior K₁.1) (c₁ : GA.ReliefCycle A₁ I₁ ℤ K₁),
    c₁.Represents y (interior_subset h₁) v₁ →
  ∀ (K₂ : KSet (A₂.Regular I₂)) (h₂ : y' ∈ interior K₂.1) (c₂ : GA.ReliefCycle A₂ I₂ ℤ K₂),
    c₂.Represents y' (interior_subset h₂) v₂ →
  ∀ (K₃ : KSet (A₃.Regular I₃)) (h₃ : f (y, y') ∈ interior K₃.1)
    (c₃ : GA.ReliefCycle A₃ I₃ ℤ K₃), c₃.Represents (f (y, y')) (interior_subset h₃) v₃ →
  ∀ᶠ p in nhds (y, y'), ∀ (m₁ : p.1 ∈ K₁.1) (m₂ : p.2 ∈ K₂.1) (m₃ : f p ∈ K₃.1)
    (b₁ : p.1.val ∉ A₁.charts.bd I₁) (b₂ : p.2.val ∉ A₂.charts.bd I₂)
    (b₃ : (f p).val ∉ A₃.charts.bd I₃)
    (a₁ : GA.chartLine A₁ I₁ p.1 ℤ) (a₂ : GA.chartLine A₂ I₂ p.2 ℤ)
    (a₃ : GA.chartLine A₃ I₃ (f p) ℤ),
    c₁.Represents p.1 m₁ a₁ → c₂.Represents p.2 m₂ a₂ → c₃.Represents (f p) m₃ a₃ →
    PushesTo f p (f p)
      (HA.pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I₁) (GA.regDim A₂ I₂)
        (intPart p.1 b₁ a₁) (intPart p.2 b₂ a₂))
      (sgn • intPart (f p) b₃ a₃)

end Germ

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

/-- The data of Definition 7.2.6 on a flow category diagram with locally orientable implicit
atlas `A` (on the closed strata `CornerSpace D t s = X(σ,p,q)_{≤s}`), before the geometric
pinning of the isomorphisms. -/
structure CoherentOrientationCore (A : CornerAtlas D) where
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

/-! ### Def. 7.2.6 的几何钉定

`boundaryIso`、`prodIso`、`faceIso` 必须由图卡上的实际映射诱导: 在**每个**零点处 (含边界点与角点),
把取值经 relief cycle 延拓到图卡内点后比较。 -/

structure CoherentOrientationCore.Pinned {A : CornerAtlas D} (c : CoherentOrientationCore A)
    (ident : CornerIdentification A) : Prop where
  /-- 边界 `dω`: 面图卡嵌入 `∂X_I^reg`, 外法向在前。 -/
  boundary_value : ∀ (t : FlowTriple P) (s s' : D.X.Strata t) (h : FaceIncidence t s' s)
    (x : D.X.obj t) (hx : (D.stratification t).level x ≤ s')
    (I : Finset (cornerIndex D A.index t s))
    (y : (A.atlas t s').atlas.Regular (I.image (restrIdx A.index h.1)))
    (foot : GA.Foot (A.atlas t s').atlas.transitions ∅ (I.image (restrIdx A.index h.1)) y.val
      ((A.atlas t s').atlas.base ⟨x, hx⟩))
    (j : C((A.atlas t s').atlas.Regular (I.image (restrIdx A.index h.1)),
      GA.BoundaryRegular (A.atlas t s).atlas I))
    (_ : Function.Injective j)
    (_ : ∀ y', (j y').val.val = ((ident.restr t s' s h.1 I).symm y'.val).val)
    (foot₂ : GA.Foot (A.atlas t s).atlas.transitions ∅ I (j y).val.val
      ((A.atlas t s).atlas.base ⟨x, hx.trans h.1⟩))
    (φ : C(GA.E (A.atlas t s).atlas.lab I,
      GA.E (A.atlas t s').atlas.lab (I.image (restrIdx A.index h.1))))
    (_ : ObsMatches (A.atlas t s).atlas.lab (A.atlas t s').atlas.lab (restrIdx A.index h.1) I φ)
    (v : ↥((c.O t s).fiber ⟨x, hx.trans h.1⟩))
    (w : ↥(GA.ObsLine (A.atlas t s).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (A.atlas t s').atlas.lab (I.image (restrIdx A.index h.1)) ℤ)),
    PushesTo φ 0 0 (n := GA.dimE (A.atlas t s).atlas.lab I)
        (m := GA.dimE (A.atlas t s').atlas.lab (I.image (restrIdx A.index h.1))) w w' →
    GermBoundary j y
      (c.isOrientation t s' _ ⟨x, hx⟩ y foot (c.boundaryIso t s s' h x hx v) w')
      (c.isOrientation t s I ⟨x, hx.trans h.1⟩ (j y).val foot₂ v w)
  /-- 面映射 (7.2.3): 图卡同胚的推前。 -/
  face_value : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h' : D.X.Supp (t.omit k h0 hn))
    (x : CornerSpace D (t.omit k h0 hn) (FModule.Strata.top D.X _ h'))
    (I : Finset (cornerIndex D A.index (t.omit k h0 hn) (FModule.Strata.top D.X _ h')))
    (y : (A.atlas (t.omit k h0 hn) (FModule.Strata.top D.X _ h')).atlas.Regular I)
    (foot : GA.Foot (A.atlas (t.omit k h0 hn) (FModule.Strata.top D.X _ h')).atlas.transitions ∅ I
      y.val ((A.atlas (t.omit k h0 hn) (FModule.Strata.top D.X _ h')).atlas.base x))
    (f : C((A.atlas (t.omit k h0 hn) (FModule.Strata.top D.X _ h')).atlas.Regular I,
      (A.atlas t (omittedFace t k h0 hn h')).atlas.Regular
        (I.image (faceIdx A.index ⟨k, h0, hn, rfl⟩ (FModule.Strata.top D.X _ h')))))
    (_ : Function.Injective f)
    (_ : ∀ y', (f y').val = ident.face ⟨k, h0, hn, rfl⟩ (FModule.Strata.top D.X _ h') I y'.val)
    (foot₂ : GA.Foot (A.atlas t (omittedFace t k h0 hn h')).atlas.transitions ∅
      (I.image (faceIdx A.index ⟨k, h0, hn, rfl⟩ (FModule.Strata.top D.X _ h'))) (f y).val
      ((A.atlas t (omittedFace t k h0 hn h')).atlas.base
        ⟨facePoint t k h0 hn x.val, omittedFace_point_le t k h0 hn h' x⟩))
    (φ : C(GA.E (A.atlas (t.omit k h0 hn) (FModule.Strata.top D.X _ h')).atlas.lab I,
      GA.E (A.atlas t (omittedFace t k h0 hn h')).atlas.lab
        (I.image (faceIdx A.index ⟨k, h0, hn, rfl⟩ (FModule.Strata.top D.X _ h')))))
    (_ : ObsMatches (A.atlas (t.omit k h0 hn) (FModule.Strata.top D.X _ h')).atlas.lab
      (A.atlas t (omittedFace t k h0 hn h')).atlas.lab
      (faceIdx A.index ⟨k, h0, hn, rfl⟩ (FModule.Strata.top D.X _ h')) I φ)
    (v : ↥((c.O (t.omit k h0 hn) (FModule.Strata.top D.X _ h')).fiber x))
    (w : ↥(GA.ObsLine (A.atlas (t.omit k h0 hn) (FModule.Strata.top D.X _ h')).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (A.atlas t (omittedFace t k h0 hn h')).atlas.lab
      (I.image (faceIdx A.index ⟨k, h0, hn, rfl⟩ (FModule.Strata.top D.X _ h'))) ℤ)),
    PushesTo φ 0 0 (n := GA.dimE (A.atlas (t.omit k h0 hn) (FModule.Strata.top D.X _ h')).atlas.lab I)
        (m := GA.dimE (A.atlas t (omittedFace t k h0 hn h')).atlas.lab
          (I.image (faceIdx A.index ⟨k, h0, hn, rfl⟩ (FModule.Strata.top D.X _ h')))) w w' →
    GermPush f y
      (c.isOrientation (t.omit k h0 hn) _ I x y foot v w)
      (c.isOrientation t (omittedFace t k h0 hn h') _
        ⟨facePoint t k h0 hn x.val, omittedFace_point_le t k h0 hn h' x⟩ (f y) foot₂
        (c.faceIso t k h0 hn h' x v) w')
  /-- 积映射 (7.2.2): 外积, Koszul 号 `(−1)^{dim E_左 · vdim_右}`, 左因子在前。 -/
  prod_value : ∀ (l : HA.RelativeShuffleLeibniz ℤ) (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : D.X.Supp (t.left k q hl)) (h₂ : D.X.Supp (t.right k q hr))
    (x : CornerSpace D (t.left k q hl) (FModule.Strata.top D.X _ h₁))
    (x' : CornerSpace D (t.right k q hr) (FModule.Strata.top D.X _ h₂))
    (I : Finset (cornerIndex D A.index (t.left k q hl) (FModule.Strata.top D.X _ h₁)))
    (J : Finset (cornerIndex D A.index (t.right k q hr) (FModule.Strata.top D.X _ h₂)))
    (y : (A.atlas (t.left k q hl) (FModule.Strata.top D.X _ h₁)).atlas.Regular I)
    (y' : (A.atlas (t.right k q hr) (FModule.Strata.top D.X _ h₂)).atlas.Regular J)
    (foot : GA.Foot (A.atlas (t.left k q hl) (FModule.Strata.top D.X _ h₁)).atlas.transitions ∅ I
      y.val ((A.atlas (t.left k q hl) (FModule.Strata.top D.X _ h₁)).atlas.base x))
    (foot' : GA.Foot (A.atlas (t.right k q hr) (FModule.Strata.top D.X _ h₂)).atlas.transitions ∅ J
      y'.val ((A.atlas (t.right k q hr) (FModule.Strata.top D.X _ h₂)).atlas.base x'))
    (f : C((A.atlas (t.left k q hl) (FModule.Strata.top D.X _ h₁)).atlas.Regular I ×
      (A.atlas (t.right k q hr) (FModule.Strata.top D.X _ h₂)).atlas.Regular J,
      (A.atlas t (productFace t k q hl hr h₁ h₂)).atlas.Regular
        ((I.disjSum J).image (prodIdx A.index ⟨k, q, hl, hr, rfl, rfl⟩
          (FModule.Strata.top D.X _ h₁) (FModule.Strata.top D.X _ h₂)))))
    (_ : Function.Injective f)
    (_ : ∀ p, (f p).val = ident.prod ⟨k, q, hl, hr, rfl, rfl⟩ (FModule.Strata.top D.X _ h₁)
      (FModule.Strata.top D.X _ h₂) I J (p.1.val, p.2.val))
    (foot₃ : GA.Foot (A.atlas t (productFace t k q hl hr h₁ h₂)).atlas.transitions ∅
      ((I.disjSum J).image (prodIdx A.index ⟨k, q, hl, hr, rfl, rfl⟩
        (FModule.Strata.top D.X _ h₁) (FModule.Strata.top D.X _ h₂))) (f (y, y')).val
      ((A.atlas t (productFace t k q hl hr h₁ h₂)).atlas.base
        ⟨prodPoint t k q hl hr x.val x'.val, productFace_point_le t k q hl hr h₁ h₂ x x'⟩))
    (φ : C(GA.E (A.atlas (t.left k q hl) (FModule.Strata.top D.X _ h₁)).atlas.lab I ×
        GA.E (A.atlas (t.right k q hr) (FModule.Strata.top D.X _ h₂)).atlas.lab J,
      GA.E (A.atlas t (productFace t k q hl hr h₁ h₂)).atlas.lab
        ((I.disjSum J).image (prodIdx A.index ⟨k, q, hl, hr, rfl, rfl⟩
          (FModule.Strata.top D.X _ h₁) (FModule.Strata.top D.X _ h₂)))))
    (_ : ObsMatchesProd (A.atlas (t.left k q hl) (FModule.Strata.top D.X _ h₁)).atlas.lab
      (A.atlas (t.right k q hr) (FModule.Strata.top D.X _ h₂)).atlas.lab
      (A.atlas t (productFace t k q hl hr h₁ h₂)).atlas.lab
      (prodIdx A.index ⟨k, q, hl, hr, rfl, rfl⟩
        (FModule.Strata.top D.X _ h₁) (FModule.Strata.top D.X _ h₂)) I J φ)
    (v : ↥((c.O (t.left k q hl) (FModule.Strata.top D.X _ h₁)).fiber x))
    (v' : ↥((c.O (t.right k q hr) (FModule.Strata.top D.X _ h₂)).fiber x'))
    (w : ↥(GA.ObsLine (A.atlas (t.left k q hl) (FModule.Strata.top D.X _ h₁)).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (A.atlas (t.right k q hr) (FModule.Strata.top D.X _ h₂)).atlas.lab J ℤ))
    (W : ↥(GA.ObsLine (A.atlas t (productFace t k q hl hr h₁ h₂)).atlas.lab
      ((I.disjSum J).image (prodIdx A.index ⟨k, q, hl, hr, rfl, rfl⟩
        (FModule.Strata.top D.X _ h₁) (FModule.Strata.top D.X _ h₂))) ℤ)),
    PushesTo φ (0, 0) 0
        (HA.pointCrossBilinear ℤ l (0 : GA.E (A.atlas (t.left k q hl) (FModule.Strata.top D.X _ h₁)).atlas.lab I)
          (0 : GA.E (A.atlas (t.right k q hr) (FModule.Strata.top D.X _ h₂)).atlas.lab J)
          (GA.dimE _ I) (GA.dimE _ J) w w')
        (m := GA.dimE (A.atlas t (productFace t k q hl hr h₁ h₂)).atlas.lab
          ((I.disjSum J).image (prodIdx A.index ⟨k, q, hl, hr, rfl, rfl⟩
            (FModule.Strata.top D.X _ h₁) (FModule.Strata.top D.X _ h₂)))) W →
    GermProd l f y y'
      (paritySign ((GA.dimE (A.atlas (t.left k q hl) (FModule.Strata.top D.X _ h₁)).atlas.lab I : ℤ) *
        cornerDim D (t.right k q hr) (FModule.Strata.top D.X _ h₂)))
      (c.isOrientation (t.left k q hl) _ I x y foot v w)
      (c.isOrientation (t.right k q hr) _ J x' y' foot' v' w')
      (c.isOrientation t (productFace t k q hl hr h₁ h₂) _
        ⟨prodPoint t k q hl hr x.val x'.val, productFace_point_le t k q hl hr h₁ h₂ x x'⟩
        (f (y, y')) foot₃ (c.prodIso t k q hl hr h₁ h₂ x x' (v ⊗ₜ[ℤ] v')) W)

/-! ### 同构保持局部截面 -/

structure CoherentOrientationCore.Continuous {A : CornerAtlas D} (c : CoherentOrientationCore A) : Prop where
  boundary_section : ∀ (t : FlowTriple P) (s s' : D.X.Strata t) (h : FaceIncidence t s' s)
    (K : Set (CornerSpace D t s)) (ν : ∀ x : ↥K, (c.O t s).fiber x.1),
    GA.IsSection (c.O t s) K ν →
    GA.IsSection (c.O t s')
      {x : CornerSpace D t s' | (⟨x.1, le_trans x.2 h.1⟩ : CornerSpace D t s) ∈ K}
      (fun x => c.boundaryIso t s s' h x.1.1 x.1.2 (ν ⟨⟨x.1.1, le_trans x.1.2 h.1⟩, x.2⟩))
  face_section : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h' : D.X.Supp (t.omit k h0 hn))
    (K : Set (CornerSpace D (t.omit k h0 hn) (FModule.Strata.top D.X _ h')))
    (ν : ∀ x : ↥K, (c.O (t.omit k h0 hn) (FModule.Strata.top D.X _ h')).fiber x.1),
    GA.IsSection (c.O (t.omit k h0 hn) (FModule.Strata.top D.X _ h')) K ν →
    ∀ (K' : Set (CornerSpace D t (omittedFace t k h0 hn h')))
      (μ : ∀ z : ↥K', (c.O t (omittedFace t k h0 hn h')).fiber z.1),
      (∀ z : ↥K', ∃ x : ↥K, facePoint t k h0 hn x.1.1 = z.1.1 ∧
        HEq (μ z) (c.faceIso t k h0 hn h' x.1 (ν x))) →
      GA.IsSection (c.O t (omittedFace t k h0 hn h')) K' μ
  prod_section : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : D.X.Supp (t.left k q hl)) (h₂ : D.X.Supp (t.right k q hr))
    (K₁ : Set (CornerSpace D (t.left k q hl) (FModule.Strata.top D.X _ h₁)))
    (K₂ : Set (CornerSpace D (t.right k q hr) (FModule.Strata.top D.X _ h₂)))
    (ν₁ : ∀ x : ↥K₁, (c.O (t.left k q hl) (FModule.Strata.top D.X _ h₁)).fiber x.1)
    (ν₂ : ∀ x : ↥K₂, (c.O (t.right k q hr) (FModule.Strata.top D.X _ h₂)).fiber x.1),
    GA.IsSection (c.O (t.left k q hl) (FModule.Strata.top D.X _ h₁)) K₁ ν₁ →
    GA.IsSection (c.O (t.right k q hr) (FModule.Strata.top D.X _ h₂)) K₂ ν₂ →
    ∀ (K' : Set (CornerSpace D t (productFace t k q hl hr h₁ h₂)))
      (μ : ∀ z : ↥K', (c.O t (productFace t k q hl hr h₁ h₂)).fiber z.1),
      (∀ z : ↥K', ∃ x : ↥K₁, ∃ y : ↥K₂, prodPoint t k q hl hr x.1.1 y.1.1 = z.1.1 ∧
        HEq (μ z) (c.prodIso t k q hl hr h₁ h₂ x.1 y.1 (ν₁ x ⊗ₜ[ℤ] ν₂ y))) →
      GA.IsSection (c.O t (productFace t k q hl hr h₁ h₂)) K' μ

/-- Definition 7.2.6: coherent orientations, whose boundary, product and face isomorphisms are
the geometric ones of the chart maps of a compatible identification of the atlases. -/
structure CoherentOrientation (A : CornerAtlas D) extends CoherentOrientationCore A where
  /-- The identifications (i)–(iii) of Definition 7.2.4 along which the isomorphisms are taken. -/
  identification : CornerIdentification A
  /-- `boundaryIso`, `prodIso`, `faceIso` are induced by the chart maps, at every zero. -/
  pinned : toCoherentOrientationCore.Pinned identification
  /-- They preserve local sections of the orientation sheaves. -/
  continuous : toCoherentOrientationCore.Continuous

variable {H : Type} [Group H]

/-- Definition 7.2.6 (`H`-equivariant): coherent orientations on an `H`-equivariant flow category
diagram with implicit atlas are coherent orientations which are invariant under the action of
`H`: along the lifted homeomorphisms of the closed strata the orientation sheaves are identified,
and the global sections are carried onto each other. -/
structure EquivariantCoherentOrientationCore (E : EquivariantFlowCategoryDiagram Z P H)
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

/-- `θ` 由图卡上的作用 `chartAct` 诱导, 在每个零点处; 并保持局部截面。 -/
structure EquivariantCoherentOrientationCore.ThetaPinned {E : EquivariantFlowCategoryDiagram Z P H}
    {E' : EquivariantCornerAtlas E} (c : EquivariantCoherentOrientationCore E E') : Prop where
  theta_value : ∀ (g : H) (t : FlowTriple P) (h : E.X.Supp t)
    (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h))
    (I : Finset (cornerIndex E.toFlowCategoryDiagram E'.index t (FModule.Strata.top E.X t h)))
    (y : (E'.atlas t (FModule.Strata.top E.X t h)).atlas.Regular I)
    (foot : GA.Foot (E'.atlas t (FModule.Strata.top E.X t h)).atlas.transitions ∅ I y.val
      ((E'.atlas t (FModule.Strata.top E.X t h)).atlas.base x))
    (I' : Finset (cornerIndex E.toFlowCategoryDiagram E'.index (E.gen.triple g t)
      (FModule.Strata.top E.X _ (E.suppAct g t h))))
    (_ : HEq I' (I.image (E'.lift g t (FModule.Strata.top E.X t h))))
    (f : C((E'.atlas t (FModule.Strata.top E.X t h)).atlas.Regular I,
      (E'.atlas (E.gen.triple g t) (FModule.Strata.top E.X _ (E.suppAct g t h))).atlas.Regular I'))
    (_ : Function.Injective f)
    (_ : ∀ y'', HEq (f y'').val (E'.chartAct g t (FModule.Strata.top E.X t h) I y''.val))
    (x' : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g t)
      (FModule.Strata.top E.X _ (E.suppAct g t h)))
    (_ : x'.val = E.act g t x.val)
    (foot' : GA.Foot (E'.atlas (E.gen.triple g t)
      (FModule.Strata.top E.X _ (E.suppAct g t h))).atlas.transitions ∅ I' (f y).val
      ((E'.atlas (E.gen.triple g t) (FModule.Strata.top E.X _ (E.suppAct g t h))).atlas.base x'))
    (φ : C(GA.E (E'.atlas t (FModule.Strata.top E.X t h)).atlas.lab I,
      GA.E (E'.atlas (E.gen.triple g t) (FModule.Strata.top E.X _ (E.suppAct g t h))).atlas.lab I'))
    (_ : Function.Injective φ) (_ : φ 0 = 0)
    (_ : ∀ (e : GA.E (E'.atlas t (FModule.Strata.top E.X t h)).atlas.lab I) (a : ↥I) (b : ↥I'),
      HEq b.val (E'.lift g t (FModule.Strata.top E.X t h) a.val) → HEq (φ e b) (e a))
    (v : ↥((c.O t (FModule.Strata.top E.X t h)).fiber x))
    (v' : ↥((c.O (E.gen.triple g t) (FModule.Strata.top E.X _ (E.suppAct g t h))).fiber x'))
    (_ : HEq (c.θ g t h x v) v')
    (w : ↥(GA.ObsLine (E'.atlas t (FModule.Strata.top E.X t h)).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (E'.atlas (E.gen.triple g t)
      (FModule.Strata.top E.X _ (E.suppAct g t h))).atlas.lab I' ℤ)),
    PushesTo φ 0 0 (n := GA.dimE (E'.atlas t (FModule.Strata.top E.X t h)).atlas.lab I)
      (m := GA.dimE (E'.atlas (E.gen.triple g t)
        (FModule.Strata.top E.X _ (E.suppAct g t h))).atlas.lab I') w w' →
    GermPush f y (c.isOrientation t _ I x y foot v w)
      (c.isOrientation (E.gen.triple g t) _ I' x' (f y) foot' v' w')
  theta_section : ∀ (g : H) (t : FlowTriple P) (h : E.X.Supp t)
    (K : Set (CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)))
    (ν : ∀ x : ↥K, (c.O t (FModule.Strata.top E.X t h)).fiber x.1),
    GA.IsSection (c.O t (FModule.Strata.top E.X t h)) K ν →
    ∀ (K' : Set (CornerSpace E.toFlowCategoryDiagram (E.gen.triple g t)
        (FModule.Strata.top E.X _ (E.suppAct g t h))))
      (μ : ∀ z : ↥K', (c.O (E.gen.triple g t) (FModule.Strata.top E.X _ (E.suppAct g t h))).fiber z.1),
      (∀ z : ↥K', ∃ x : ↥K, E.act g t x.1.val = z.1.val ∧ HEq (μ z) (c.θ g t h x.1 (ν x))) →
      GA.IsSection (c.O (E.gen.triple g t) (FModule.Strata.top E.X _ (E.suppAct g t h))) K' μ

/-- Definition 7.2.6 (`H`-equivariant): the identification is the one of the equivariant atlas and
`θ` is induced by the action on the thickenings. -/
structure EquivariantCoherentOrientation (E : EquivariantFlowCategoryDiagram Z P H)
    (E' : EquivariantCornerAtlas E) extends EquivariantCoherentOrientationCore E E' where
  /-- The boundary, product and face isomorphisms are taken along the identifications of `E'`. -/
  identification_eq : identification = E'.identification
  /-- `θ` is induced by `chartAct`. -/
  theta_pinned : toEquivariantCoherentOrientationCore.ThetaPinned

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
