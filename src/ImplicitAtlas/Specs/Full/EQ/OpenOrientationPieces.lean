import ImplicitAtlas.Impl.Full.EQ.EQOpenRestriction.Basic

/-! Pardon, Definitions 4.1.3, 7.2.4, 7.2.6 and Theorem 8.7.13, Part I.
The given H-equivariant open restriction is fixed throughout. -/

noncomputable section
namespace ImplicitAtlas.Full.EQ.OpenOrientation

open scoped TensorProduct
open FA.CornerAtlas
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- Match the actual local homology values, also at a boundary zero.
The maps here are outputs and are fixed by the given embeddings and labels. -/
def ChartValues {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
    {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d d₀ : ℤ}
    {M : GA.Atlas X ι d} {N : GA.Atlas X₀ ι₀ d₀}
    {r : ι₀ ≃ ι} {j : X₀ → X} {V : ∀ I, Set (M.charts.space I)}
    (R : GA.OpenRestriction M r N.toPre j V)
    {O : GA.OrientationSystem X ℤ} {O₀ : GA.OrientationSystem X₀ ℤ}
    (a : GA.OrientationIdentification M ℤ O) (a₀ : GA.OrientationIdentification N ℤ O₀)
    (β : ∀ x : X₀, ↥(O₀.fiber x) ≃ₗ[ℤ] ↥(O.fiber (j x))) : Prop :=
  ∀ I : Finset ι₀,
    ∃ (e : C(N.Regular I, M.Regular (I.image r)))
      (b : C(GA.BoundaryRegular N I, GA.BoundaryRegular M (I.image r)))
      (φ : C(GA.E N.lab I, GA.E M.lab (I.image r)))
      (ψ : ↥(GA.ObsLine N.lab I ℤ) ≃ₗ[ℤ] ↥(GA.ObsLine M.lab (I.image r) ℤ)),
      (∀ y, (e y).val = R.e I y.val) ∧ (∀ z, (b z).val = e z.val) ∧
      Topology.IsOpenEmbedding e ∧ Topology.IsOpenEmbedding b ∧
      FA.ObsMatches N.lab M.lab r I φ ∧
      (∀ w, FA.PushesTo φ 0 0 (n := GA.dimE N.lab I)
        (m := GA.dimE M.lab (I.image r)) w (ψ w)) ∧
      ∀ (x : X₀) (y : N.Regular I) (p : GA.Foot N.transitions ∅ I y.val (N.base x)),
        ∃ q : GA.Foot M.transitions ∅ (I.image r) (e y).val (M.base (j x)),
        ∀ (v : O₀.fiber x) (w : GA.ObsLine N.lab I ℤ),
          let u := a₀ I x y p v w
          let U := a (I.image r) (j x) (e y) q (β x v) (ψ w)
          (∀ h : y.val ∉ N.charts.bd I, ∃ h' : (e y).val ∉ M.charts.bd (I.image r),
            FA.PushesTo e y (e y) (FA.intPart y h u) (FA.intPart (e y) h' U)) ∧
          (∀ h : y.val ∈ N.charts.bd I, ∃ h' : (e y).val ∈ M.charts.bd (I.image r),
            FA.PushesTo b ⟨y,h⟩ ⟨e y,h'⟩ (FA.bdPart y h u) (FA.bdPart (e y) h' U))


/-! Part I. Only the systems, identifications and stalk maps are data.
The four assertions about them are separate proof obligations. -/

section Charts
variable {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
    {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d d₀ : ℤ}

structure Layer (N : GA.Atlas X₀ ι₀ d₀) (j : X₀ → X) (O : GA.OrientationSystem X ℤ) where
  system : GA.OrientationSystem X₀ ℤ
  ident : GA.OrientationIdentification N ℤ system
  beta : ∀ x : X₀, ↥(system.fiber x) ≃ₗ[ℤ] ↥(O.fiber (j x))

def Layer.Good {M : GA.Atlas X ι d} {N : GA.Atlas X₀ ι₀ d₀}
    {r : ι₀ ≃ ι} {j : X₀ → X} {V : ∀ I, Set (M.charts.space I)}
    {O : GA.OrientationSystem X ℤ} (D : Layer N j O)
    (R : GA.OpenRestriction M r N.toPre j V) (a : GA.OrientationIdentification M ℤ O) : Prop :=
  GA.LocallyOrientable N ∧ GA.CompatibleIdentification N ℤ D.system D.ident ∧
  (∀ (K : Set X₀) (ν : ∀ x : ↥K, D.system.fiber x.val),
    GA.IsSection D.system K ν ↔
      ∃ μ : ∀ z : ↥(j '' K), O.fiber z.val,
        GA.IsSection O (j '' K) μ ∧
        ∀ x : ↥K, μ ⟨j x.val, Set.mem_image_of_mem _ x.property⟩ = D.beta x.val (ν x)) ∧
  ChartValues (M := M) (N := N) (r := r) (j := j) (V := V) R a D.ident D.beta
end Charts

/-- Pardon 4.1.2–3. Reindexing and open restriction, at the same virtual dimension. -/
def Identification : Prop :=
  ∀ {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
    {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d d₀ : ℤ}
    (M : GA.Atlas X ι d) (N : GA.Atlas X₀ ι₀ d₀)
    (r : ι₀ ≃ ι) (j : X₀ → X) (V : ∀ I, Set (M.charts.space I))
    (R : GA.OpenRestriction M r N.toPre j V)
    (O : GA.OrientationSystem X ℤ) (a : GA.OrientationIdentification M ℤ O),
    d₀ = d → Topology.IsOpenEmbedding j → GA.LocallyOrientable M →
    GA.CompatibleIdentification M ℤ O a → ∃ D : Layer N j O, D.Good (r := r) R a

/-! Part II. Three germ implications for arbitrary open chart squares.
Both horizontal maps must be defined and injective on their entire source. -/
section Germs
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d m : ℤ}

structure ChartPair (A : GA.Atlas X ι d) (I : Finset ι)
    (B : GA.Atlas Y κ m) (J : Finset κ) where
  e : C(A.Regular I, B.Regular J)
  b : C(GA.BoundaryRegular A I, GA.BoundaryRegular B J)

variable {A : GA.Atlas X ι d} {I : Finset ι} {B : GA.Atlas Y κ m} {J : Finset κ}
  (p : ChartPair A I B J)

def ChartPair.Open : Prop :=
  Topology.IsOpenEmbedding p.e ∧ Topology.IsOpenEmbedding p.b ∧
  (∀ z, (p.b z).val = p.e z.val) ∧
  (∀ y, y.val ∈ A.charts.bd I ↔ (p.e y).val ∈ B.charts.bd J) ∧
  GA.regDim A I = GA.regDim B J

/-- Comparison at a specified centre, including a possible boundary centre. -/
def ChartPair.At (y : A.Regular I) (z : B.Regular J)
    (u : GA.chartLine A I y ℤ) (v : GA.chartLine B J z ℤ) : Prop :=
  p.e y = z ∧
  (∀ h : y.val ∉ A.charts.bd I, ∃ h' : z.val ∉ B.charts.bd J,
    FA.PushesTo p.e y z (FA.intPart y h u) (FA.intPart z h' v)) ∧
  (∀ h : y.val ∈ A.charts.bd I, ∃ h' : z.val ∈ B.charts.bd J,
    FA.PushesTo p.b ⟨y,h⟩ ⟨z,h'⟩ (FA.bdPart y h u) (FA.bdPart z h' v))
end Germs

def PushTransfer : Prop :=
  ∀ {X₁ Y₁ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
    [TopologicalSpace Y₁] [CompactSpace Y₁] [T2Space Y₁]
    {ι₁ κ₁ : Type} [DecidableEq ι₁] [DecidableEq κ₁] {d₁ m₁ : ℤ}
    {A₁ : GA.Atlas X₁ ι₁ d₁} {I₁ : Finset ι₁}
    {B₁ : GA.Atlas Y₁ κ₁ m₁} {J₁ : Finset κ₁}
    (p₁ : ChartPair A₁ I₁ B₁ J₁)
    {X₂ Y₂ : Type} [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
    [TopologicalSpace Y₂] [CompactSpace Y₂] [T2Space Y₂]
    {ι₂ κ₂ : Type} [DecidableEq ι₂] [DecidableEq κ₂] {d₂ m₂ : ℤ}
    {A₂ : GA.Atlas X₂ ι₂ d₂} {I₂ : Finset ι₂}
    {B₂ : GA.Atlas Y₂ κ₂ m₂} {J₂ : Finset κ₂}
    (p₂ : ChartPair A₂ I₂ B₂ J₂)
    (f : C(A₁.Regular I₁, A₂.Regular I₂)) (F : C(B₁.Regular J₁, B₂.Regular J₂))
    (y : A₁.Regular I₁) (a : GA.chartLine A₁ I₁ y ℤ) (b : GA.chartLine A₂ I₂ (f y) ℤ)
    (u : GA.chartLine B₁ J₁ (p₁.e y) ℤ) (v : GA.chartLine B₂ J₂ (F (p₁.e y)) ℤ),
    p₁.Open → p₂.Open → Function.Injective f → Function.Injective F →
    (∀ x, p₂.e (f x) = F (p₁.e x)) → GA.regDim A₁ I₁ = GA.regDim A₂ I₂ →
    p₁.At y (p₁.e y) a u → p₂.At (f y) (F (p₁.e y)) b v →
    FA.GermPush F (p₁.e y) u v → FA.GermPush f y a b

def BoundaryTransfer : Prop :=
  ∀ {X₁ Y₁ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
    [TopologicalSpace Y₁] [CompactSpace Y₁] [T2Space Y₁]
    {ι₁ κ₁ : Type} [DecidableEq ι₁] [DecidableEq κ₁] {d₁ m₁ : ℤ}
    {A₁ : GA.Atlas X₁ ι₁ d₁} {I₁ : Finset ι₁}
    {B₁ : GA.Atlas Y₁ κ₁ m₁} {J₁ : Finset κ₁}
    (p₁ : ChartPair A₁ I₁ B₁ J₁)
    {X₂ Y₂ : Type} [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
    [TopologicalSpace Y₂] [CompactSpace Y₂] [T2Space Y₂]
    {ι₂ κ₂ : Type} [DecidableEq ι₂] [DecidableEq κ₂] {d₂ m₂ : ℤ}
    {A₂ : GA.Atlas X₂ ι₂ d₂} {I₂ : Finset ι₂}
    {B₂ : GA.Atlas Y₂ κ₂ m₂} {J₂ : Finset κ₂}
    (p₂ : ChartPair A₂ I₂ B₂ J₂)
    (f : C(A₁.Regular I₁, GA.BoundaryRegular A₂ I₂))
    (F : C(B₁.Regular J₁, GA.BoundaryRegular B₂ J₂))
    (y : A₁.Regular I₁) (a : GA.chartLine A₁ I₁ y ℤ) (b : GA.chartLine A₂ I₂ (f y).val ℤ)
    (u : GA.chartLine B₁ J₁ (p₁.e y) ℤ) (v : GA.chartLine B₂ J₂ (F (p₁.e y)).val ℤ),
    p₁.Open → p₂.Open → Function.Injective f → Function.Injective F →
    (∀ x, p₂.b (f x) = F (p₁.e x)) → GA.regDim A₁ I₁ = GA.regDim A₂ I₂ - 1 →
    p₁.At y (p₁.e y) a u → p₂.At (f y).val (F (p₁.e y)).val b v →
    FA.GermBoundary F (p₁.e y) u v → FA.GermBoundary f y a b

def ProductTransfer : Prop :=
  ∀ {X₁ Y₁ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
    [TopologicalSpace Y₁] [CompactSpace Y₁] [T2Space Y₁]
    {ι₁ κ₁ : Type} [DecidableEq ι₁] [DecidableEq κ₁] {d₁ m₁ : ℤ}
    {A₁ : GA.Atlas X₁ ι₁ d₁} {I₁ : Finset ι₁}
    {B₁ : GA.Atlas Y₁ κ₁ m₁} {J₁ : Finset κ₁}
    (p₁ : ChartPair A₁ I₁ B₁ J₁)
    {X₂ Y₂ : Type} [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
    [TopologicalSpace Y₂] [CompactSpace Y₂] [T2Space Y₂]
    {ι₂ κ₂ : Type} [DecidableEq ι₂] [DecidableEq κ₂] {d₂ m₂ : ℤ}
    {A₂ : GA.Atlas X₂ ι₂ d₂} {I₂ : Finset ι₂}
    {B₂ : GA.Atlas Y₂ κ₂ m₂} {J₂ : Finset κ₂}
    (p₂ : ChartPair A₂ I₂ B₂ J₂)
    {X₃ Y₃ : Type} [TopologicalSpace X₃] [CompactSpace X₃] [T2Space X₃]
    [TopologicalSpace Y₃] [CompactSpace Y₃] [T2Space Y₃]
    {ι₃ κ₃ : Type} [DecidableEq ι₃] [DecidableEq κ₃] {d₃ m₃ : ℤ}
    {A₃ : GA.Atlas X₃ ι₃ d₃} {I₃ : Finset ι₃}
    {B₃ : GA.Atlas Y₃ κ₃ m₃} {J₃ : Finset κ₃}
    (p₃ : ChartPair A₃ I₃ B₃ J₃)
    (l : HA.RelativeShuffleLeibniz ℤ) (sgn : ℤ)
    (f : C(A₁.Regular I₁ × A₂.Regular I₂, A₃.Regular I₃))
    (F : C(B₁.Regular J₁ × B₂.Regular J₂, B₃.Regular J₃))
    (x : A₁.Regular I₁) (y : A₂.Regular I₂)
    (a : GA.chartLine A₁ I₁ x ℤ) (b : GA.chartLine A₂ I₂ y ℤ)
    (c : GA.chartLine A₃ I₃ (f (x,y)) ℤ)
    (u : GA.chartLine B₁ J₁ (p₁.e x) ℤ) (v : GA.chartLine B₂ J₂ (p₂.e y) ℤ)
    (w : GA.chartLine B₃ J₃ (F (p₁.e x,p₂.e y)) ℤ),
    p₁.Open → p₂.Open → p₃.Open → Function.Injective f → Function.Injective F →
    (∀ x y, p₃.e (f (x,y)) = F (p₁.e x,p₂.e y)) →
    GA.regDim A₁ I₁ + GA.regDim A₂ I₂ = GA.regDim A₃ I₃ →
    p₁.At x (p₁.e x) a u → p₂.At y (p₂.e y) b v →
    p₃.At (f (x,y)) (F (p₁.e x,p₂.e y)) c w →
    FA.GermProd l F (p₁.e x) (p₂.e y) sgn u v w → FA.GermProd l f x y sgn a b c

/-- Arbitrary relief representatives, with the same shuffle and sign on both sides. -/
def GermTransfer : Prop :=
  HA.PointExcision ℤ → PushTransfer ∧ BoundaryTransfer ∧ ProductTransfer

/-! Parts III and IV. We keep the action separate from geometric pinning:
the latter must first be proved for the given identification. -/
variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {V : CornerDomains A}
  (L : EquivariantCornerRestriction B V)

/-- Exactly the last four conjuncts of the equivariant lift in layer 2d. -/
def ActionSquares : Prop :=
   HEq L.atlas.barAct A.barAct ∧
   (∀ (g : H) t s,
     HEq (L.inclusion.stratum (L.diagram.gen.triple g t) (L.diagram.strataAct g s))
       (E.strataAct g (L.inclusion.stratum t s))) ∧
   (∀ (g : H) t s a,
     HEq (L.cmp.r (L.diagram.gen.triple g t) (L.diagram.strataAct g s)
       (L.atlas.lift g t s a))
       (A.lift g t (L.inclusion.stratum t s) (L.cmp.r t s a))) ∧
   (∀ (g : H) t s I y,
     HEq ((L.cmp.geo (L.diagram.gen.triple g t) (L.diagram.strataAct g s)).e _
       (L.atlas.chartAct g t s I y))
       (A.chartAct g t (L.inclusion.stratum t s) _ ((L.cmp.geo t s).e I y)))


variable (ω : EquivariantCoherentOrientation E A)

abbrev Layers :=
  ∀ t s, Layer (L.atlas.atlas t s).atlas (L.inclusion.cornerJ t s)
    (ω.O t (L.inclusion.stratum t s))

def Valid (D : Layers L ω) : Prop :=
  ∀ t s, (D t s).Good (r := L.cmp.r t s) (L.cmp.geo t s)
    (ω.isOrientation t (L.inclusion.stratum t s))

variable (c : CoherentOrientationCore L.atlas.toCornerAtlas)

abbrev Stalks :=
  ∀ t s (x : FA.CornerSpace L.diagram.toFlowCategoryDiagram t s),
    ↥((c.O t s).fiber x) ≃ₗ[ℤ]
      ↥((ω.O t (L.inclusion.stratum t s)).fiber (L.inclusion.cornerJ t s x))

variable (β : Stalks L ω c)

def coreLayers : Layers L ω :=
  fun t s => ⟨c.O t s, c.isOrientation t s, β t s⟩

open FA

abbrev Action :=
  ∀ (g : H) (t : FlowTriple P) (h : L.diagram.X.Supp t)
    (x : CornerSpace L.diagram.toFlowCategoryDiagram t (FModule.Strata.top L.diagram.X t h)),
    ↥((c.O t (FModule.Strata.top L.diagram.X t h)).fiber x) ≃ₗ[ℤ]
      ↥((c.O (L.diagram.gen.triple g t)
        (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))).fiber
        ⟨L.diagram.act g t x.val, FModule.Strata.le_top L.diagram.X _ _ _⟩)

variable (θ : Action L c)

def Invariant : Prop :=
  ∀ (g : H) (t : FlowTriple P) (h : L.diagram.X.Supp t)
    (x : CornerSpace L.diagram.toFlowCategoryDiagram t (FModule.Strata.top L.diagram.X t h)),
    θ g t h x (c.ω t h x) =
      c.ω (L.diagram.gen.triple g t) (L.diagram.suppAct g t h)
        ⟨L.diagram.act g t x.val, FModule.Strata.le_top L.diagram.X _ _ _⟩

def ThetaValue : Prop :=
  ∀ (g : H) (t : FlowTriple P) (h : L.diagram.X.Supp t)
    (x : CornerSpace L.diagram.toFlowCategoryDiagram t (FModule.Strata.top L.diagram.X t h))
    (I : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index t (FModule.Strata.top L.diagram.X t h)))
    (y : (L.atlas.atlas t (FModule.Strata.top L.diagram.X t h)).atlas.Regular I)
    (foot : GA.Foot (L.atlas.atlas t (FModule.Strata.top L.diagram.X t h)).atlas.transitions ∅ I y.val
      ((L.atlas.atlas t (FModule.Strata.top L.diagram.X t h)).atlas.base x))
    (I' : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index (L.diagram.gen.triple g t)
      (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))))
    (_ : HEq I' (I.image (L.atlas.lift g t (FModule.Strata.top L.diagram.X t h))))
    (f : C((L.atlas.atlas t (FModule.Strata.top L.diagram.X t h)).atlas.Regular I,
      (L.atlas.atlas (L.diagram.gen.triple g t) (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))).atlas.Regular I'))
    (_ : Function.Injective f)
    (_ : ∀ y'', HEq (f y'').val (L.atlas.chartAct g t (FModule.Strata.top L.diagram.X t h) I y''.val))
    (x' : CornerSpace L.diagram.toFlowCategoryDiagram (L.diagram.gen.triple g t)
      (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h)))
    (_ : x'.val = L.diagram.act g t x.val)
    (foot' : GA.Foot (L.atlas.atlas (L.diagram.gen.triple g t)
      (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))).atlas.transitions ∅ I' (f y).val
      ((L.atlas.atlas (L.diagram.gen.triple g t) (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))).atlas.base x'))
    (φ : C(GA.E (L.atlas.atlas t (FModule.Strata.top L.diagram.X t h)).atlas.lab I,
      GA.E (L.atlas.atlas (L.diagram.gen.triple g t) (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))).atlas.lab I'))
    (_ : Function.Injective φ) (_ : φ 0 = 0)
    (_ : ∀ (e : GA.E (L.atlas.atlas t (FModule.Strata.top L.diagram.X t h)).atlas.lab I) (a : ↥I) (b : ↥I'),
      HEq b.val (L.atlas.lift g t (FModule.Strata.top L.diagram.X t h) a.val) → HEq (φ e b) (e a))
    (v : ↥((c.O t (FModule.Strata.top L.diagram.X t h)).fiber x))
    (v' : ↥((c.O (L.diagram.gen.triple g t) (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))).fiber x'))
    (_ : HEq (θ g t h x v) v')
    (w : ↥(GA.ObsLine (L.atlas.atlas t (FModule.Strata.top L.diagram.X t h)).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (L.atlas.atlas (L.diagram.gen.triple g t)
      (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))).atlas.lab I' ℤ)),
    PushesTo φ 0 0 (n := GA.dimE (L.atlas.atlas t (FModule.Strata.top L.diagram.X t h)).atlas.lab I)
      (m := GA.dimE (L.atlas.atlas (L.diagram.gen.triple g t)
        (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))).atlas.lab I') w w' →
    GermPush f y (c.isOrientation t _ I x y foot v w)
      (c.isOrientation (L.diagram.gen.triple g t) _ I' x' (f y) foot' v' w')

def ThetaSection : Prop :=
  ∀ (g : H) (t : FlowTriple P) (h : L.diagram.X.Supp t)
    (K : Set (CornerSpace L.diagram.toFlowCategoryDiagram t (FModule.Strata.top L.diagram.X t h)))
    (ν : ∀ x : ↥K, (c.O t (FModule.Strata.top L.diagram.X t h)).fiber x.1),
    GA.IsSection (c.O t (FModule.Strata.top L.diagram.X t h)) K ν →
    ∀ (K' : Set (CornerSpace L.diagram.toFlowCategoryDiagram (L.diagram.gen.triple g t)
        (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))))
      (μ : ∀ z : ↥K', (c.O (L.diagram.gen.triple g t) (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))).fiber z.1),
      (∀ z : ↥K', ∃ x : ↥K, L.diagram.act g t x.1.val = z.1.val ∧ HEq (μ z) (θ g t h x.1 (ν x))) →
      GA.IsSection (c.O (L.diagram.gen.triple g t) (FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))) K' μ

/-- Identify the global sections and their H-translates on every supported triple. -/
def TopValues : Prop :=
  ∀ t (h : L.diagram.X.Supp t), ∃ h' : E.X.Supp t,
    ∀ x : FA.CornerSpace L.diagram.toFlowCategoryDiagram t (FA.FModule.Strata.top L.diagram.X t h),
      ∃ x' : FA.CornerSpace E.toFlowCategoryDiagram t (FA.FModule.Strata.top E.X t h'),
        x'.val = (L.inclusion.incl t x.val).val ∧
        HEq (β t _ x (c.ω t h x)) (ω.ω t h' x') ∧
        ∀ (g : H) (v : (c.O t (FA.FModule.Strata.top L.diagram.X t h)).fiber x),
          ∃ v' : (ω.O t (FA.FModule.Strata.top E.X t h')).fiber x',
            HEq (β t _ x v) v' ∧
            HEq (β (L.diagram.gen.triple g t)
              (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))
              ⟨L.diagram.act g t x.val, FA.FModule.Strata.le_top L.diagram.X _ (L.diagram.suppAct g t h) _⟩
              (θ g t h x v)) (ω.θ g t h' x' v')

/-- Only elementary incidences have a specified boundary readout. -/
def BoundaryValues : Prop :=
  ∀ t s u (h : FaceIncidence (D := L.diagram.toFlowCategoryDiagram) t u s),
    ∃ h' : FaceIncidence (D := E.toFlowCategoryDiagram) t
        (L.inclusion.stratum t u) (L.inclusion.stratum t s),
    ∀ x (hx : (L.diagram.stratification t).level x ≤ u)
      (v : (c.O t s).fiber ⟨x,hx.trans h.1⟩),
      β t u ⟨x,hx⟩ (c.boundaryIso t s u h x hx v) =
        ω.boundaryIso t _ _ h' (L.inclusion.incl t x).val (L.inclusion.cornerJ t u ⟨x,hx⟩).property
          (β t s ⟨x,hx.trans h.1⟩ v)

/-- The restrictions of (7.2.3) and (7.2.2), on all fibres. -/
def FaceValues : Prop :=
  ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h : L.diagram.X.Supp (t.omit k h0 hn)),
    let X := t.omit k h0 hn
    ∃ h' : E.X.Supp X,
      ∀ (x : FA.CornerSpace L.diagram.toFlowCategoryDiagram X (FA.FModule.Strata.top L.diagram.X X h))
        (v : (c.O X (FA.FModule.Strata.top L.diagram.X X h)).fiber x),
      ∃ (x' : FA.CornerSpace E.toFlowCategoryDiagram X (FA.FModule.Strata.top E.X X h'))
        (v' : (ω.O X (FA.FModule.Strata.top E.X X h')).fiber x'),
        x'.val = (L.inclusion.incl X x.val).val ∧ HEq (β X _ x v) v' ∧
        HEq (β t (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h)
          ⟨facePoint (D := L.diagram.toFlowCategoryDiagram) t k h0 hn x.val,
            omittedFace_point_le (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h x⟩
          (c.faceIso t k h0 hn h x v)) (ω.faceIso t k h0 hn h' x' v')

def ProdValues : Prop :=
  ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h : L.diagram.X.Supp (t.left k q hl)) (u : L.diagram.X.Supp (t.right k q hr)),
    let X := t.left k q hl
    let Y := t.right k q hr
    ∃ (h' : E.X.Supp X) (u' : E.X.Supp Y),
      ∀ (x : FA.CornerSpace L.diagram.toFlowCategoryDiagram X (FA.FModule.Strata.top L.diagram.X X h))
        (y : FA.CornerSpace L.diagram.toFlowCategoryDiagram Y (FA.FModule.Strata.top L.diagram.X Y u))
        (v : (c.O X (FA.FModule.Strata.top L.diagram.X X h)).fiber x)
        (w : (c.O Y (FA.FModule.Strata.top L.diagram.X Y u)).fiber y),
      ∃ (x' : FA.CornerSpace E.toFlowCategoryDiagram X (FA.FModule.Strata.top E.X X h'))
        (y' : FA.CornerSpace E.toFlowCategoryDiagram Y (FA.FModule.Strata.top E.X Y u'))
        (v' : (ω.O X (FA.FModule.Strata.top E.X X h')).fiber x')
        (w' : (ω.O Y (FA.FModule.Strata.top E.X Y u')).fiber y'),
        x'.val = (L.inclusion.incl X x.val).val ∧ y'.val = (L.inclusion.incl Y y.val).val ∧
        HEq (β X _ x v) v' ∧ HEq (β Y _ y w) w' ∧
        HEq (β t (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h u)
          ⟨prodPoint (D := L.diagram.toFlowCategoryDiagram) t k q hl hr x.val y.val,
            productFace_point_le (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h u x y⟩
          (c.prodIso t k q hl hr h u x y (v ⊗ₜ[ℤ] w)))
          (ω.prodIso t k q hl hr h' u' x' y' (v' ⊗ₜ[ℤ] w'))

def Values : Prop :=
  TopValues L ω c β θ ∧ BoundaryValues L ω c β ∧
  FaceValues L ω c β ∧ ProdValues L ω c β

/-- The supplied systems, identifications and stalk maps are used unchanged.
No geometric pinning is assumed or packaged into the input. -/
def Core : Prop :=
  ∀ {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {V : CornerDomains A}
    (L : EquivariantCornerRestriction B V), ActionSquares L →
    ∀ (ω : EquivariantCoherentOrientation E A) (D : Layers L ω), Valid L ω D →
    ∃ (c : CoherentOrientationCore L.atlas.toCornerAtlas) (β : Stalks L ω c) (θ : Action L c),
      coreLayers L ω c β = D ∧ c.Continuous ∧ Invariant L c θ ∧
      ThetaSection L c θ ∧ Values L ω c β θ

/-- Four chart calculations: the three components of Pinned and the action value.
Only the general open-square lemma from Part II is taken as an auxiliary theorem. -/
def Geometry : Prop :=
  GermTransfer →
  ∀ {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {V : CornerDomains A}
    (L : EquivariantCornerRestriction B V), ActionSquares L →
    ∀ (ω : EquivariantCoherentOrientation E A)
      (c : CoherentOrientationCore L.atlas.toCornerAtlas) (β : Stalks L ω c) (θ : Action L c),
    Valid L ω (coreLayers L ω c β) → Values L ω c β θ →
      c.Pinned L.atlas.identification ∧ ThetaValue L c θ

end ImplicitAtlas.Full.EQ.OpenOrientation
end
