import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages

/-! Pardon Appendix B.1–11. Shared choices for the geometric family.
All geometry is imposed on a neighbourhood. The disks of the compact part
extend through the boundary circles into the cylinders. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open Set Topology Filter
namespace ImplicitAtlas.Full.GW.AtlasFamily
open AN EL DM
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- The binders of GeometricFamily, up to and including the incidence model. -/
structure Context where
  V : Type
  [ ngroup : NormedAddCommGroup V]
  [ nsp : NormedSpace ℝ V]
  X : Type
  [ xtop : TopologicalSpace X]
  [ xchart : ChartedSpace V X]
  M : ClosedSymplectic V X
  atlas : ThickeningAtlas
  J : TameJ M
  β : H₂ X
  D : GraphMetrics X
  g : ℕ
  n : ℕ
  dm : D.DMCompatible
  hol : atlas.Holomorphic
  Idx : Type
  [ eq : DecidableEq Idx]
  data : Idx → ThickeningDatum g n atlas J
  charts : ∀ A, ChartObligations J β (FinFam data A)
  inc : Incidence data β D
  c : ℤ
  chern : FirstChernNumber J β c
  τ : Spaces data β
  hτ : ∀ A, TopologyFor D (τ A)
  sep : ∀ A, @T2Space _ (τ A)
  A : Finset Idx
  B : Finset Idx
  ab : A ⊆ B
  stable : ForgetStable (data := data) β A B ab
  x : ThickenedMapSpace J β (FinFam data B)
  zero : x ∈ zeroLocus data β A B
  lower : forget stable x zero ∈ locus J β (FinFam data A)
  localSlice : localModel (τ B) (supported data A B) x

attribute [instance] Context.ngroup Context.nsp Context.xtop Context.xchart Context.eq

variable (I : Context)
abbrev Context.Mod := ThickenedMapSpace I.J I.β (FinFam I.data I.B)
abbrev Context.Z := Coeff (FinFam I.data (I.B \ I.A))
abbrev Context.r := ∑ i, (FinFam I.data I.B i).r
abbrev Context.R := Fin (Module.finrank ℝ I.V) → ℝ
abbrev Context.TX := TangentBundle 𝓘(ℝ, I.V) I.X
local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

/-- One local presentation, with a pointed domain for the readout. -/
structure Presentation where
  a : StableThickened I.J I.β (FinFam I.data I.B)
  S : Slice a.val
  U : Set S.Solutions
  O : Set I.Mod
  e : ↥U ≃ₜ ↥O
  origin : ↥U
  N : ℕ
  b : ℕ
  k : ℕ
  δ : ℝ
  base : GWChartParameters N b → S.P.B
  inv : S.P.B → GWChartParameters N b
  Ω : Set (GWChartParameters N b)

namespace Presentation
variable {I} (D : Presentation I)
abbrev P := GWChartParameters D.N D.b
abbrev C (p : D.P) := ↥(D.S.P.F.fibre (D.base p))
abbrev norm (p : D.P) := D.S.P.geom.norm (D.base p)
abbrev Riem (p : D.P) := (D.norm p).surface.carrier
abbrev reg := D.S.P.F.smoothLocus 𝓘(ℝ, BaseModel I.g (I.n+D.S.stab.ℓ))
  𝓘(ℝ, TotalModel I.g (I.n+D.S.stab.ℓ))
def Good : Prop :=
  D.a.classOf = I.x ∧ D.S.Assembled ∧ D.S.RegularWith (supported I.data I.A I.B) ∧
  IsOpen D.U ∧ IsOpen D.O ∧ D.origin.val.val = D.S.center ∧ (D.e D.origin).val = I.x ∧
  (∀ y, D.S.Same y.val (D.e y).val) ∧
  6 ≤ D.k ∧ 0 < D.δ ∧ D.δ < 1 ∧
  2 * D.N + D.b = 2 * (3 * I.g + (I.n + D.S.stab.ℓ) - 3) ∧
  IsOpen D.Ω ∧ 0 ∈ D.Ω ∧ D.base 0 = D.S.s ∧ IsOpen (D.base '' D.Ω) ∧
  LeftInvOn D.inv D.base D.Ω ∧
  ContMDiffOn 𝓘(ℝ,D.P) 𝓘(ℝ, BaseModel I.g (I.n+D.S.stab.ℓ)) ∞ D.base D.Ω ∧
  ContMDiffOn 𝓘(ℝ, BaseModel I.g (I.n+D.S.stab.ℓ)) 𝓘(ℝ,D.P) ∞ D.inv (D.base '' D.Ω)
end Presentation

def length (a : ℂ) : ℝ := -Real.log ‖a‖ / 6
def twist (a : ℂ) : ℝ := -Complex.arg a / (2 * Real.pi)
def disc (y : PlaneCoord) : ℂ := ⟨endToDisc y 0, endToDisc y 1⟩
def plane (s t : ℝ) : PlaneCoord := !₂[t,s]
def seam (a : ℂ) (y : PlaneCoord) := plane (6 * length a - y 1) (twist a - y 0)
def valid (a : ℂ) (s : ℝ) := 0 ≤ s ∧ (a = 0 ∨ s ≤ 6 * length a)
def wide (a : ℂ) : Set PlaneCoord :=
  {y | -1/4 < y 1 ∧ (a = 0 ∨ y 1 < 6 * length a + 1/4)}
def ann (a : ℂ) (r : ℝ) := {z : ℂ × ℂ | z.1 * z.2 = a ∧ ‖z.1‖ < r ∧ ‖z.2‖ < r}
def box (a : ℂ) (side : Bool) (y : PlaneCoord) : ℂ × ℂ :=
  if side then (disc y, a / disc y) else (a / disc y, disc y)
def disk (r : ℝ) : Set PlaneCoord := Metric.ball 0 r

/-- Normalized charts and their maps to the actual nodal fibres. -/
structure Cover {I : Context} (D : Presentation I) where
  m : ℕ
  patch : ∀ p : D.P, Fin m → PlaneCoord → D.Riem p
  coord : Fin m → D.S.P.T → D.P × PlaneCoord
  pair : ∀ p : D.P, Fin D.N → ℂ × ℂ → D.C p
  xy : Fin D.N → D.S.P.T → ℂ × ℂ
  cyl : ∀ p : D.P, Fin D.N → Bool → PlaneCoord → D.Riem p

namespace Cover
variable {I} {D : Presentation I} (c : Cover D)
abbrev pos (p : D.P) (i : Fin c.m) (z : PlaneCoord) := (D.norm p).ν (c.patch p i z)
abbrev endPt (p : D.P) (j : Fin D.N) (b : Bool) (z : PlaneCoord) :=
  (D.norm p).ν (c.cyl p j b z)
def middle (p : D.P) (r : ℝ) : Set (D.C p) :=
  {q | ∃ j, q ∈ c.pair p j '' ann (p.1 j) r}
/-- The surface with boundary, including the two seam circles. -/
def core (p : D.P) : Set (D.C p) := (c.middle p 1)ᶜ
def disks (p : D.P) (r : ℝ) : Set (D.C p) :=
  {q | ∃ i, q ∈ c.pos p i '' disk r}
abbrev fromDisk (i : Fin c.m) (q : D.P × PlaneCoord) := (c.pos q.1 i q.2).val

/-- Finite overlapping plane disks with a buffer. Disk coordinates are fixed
across the family, including on the overlaps with the plumbing collars. -/
def CoreAtlas : Prop :=
  (∀ i, let U := D.Ω ×ˢ disk 2
        let f := c.fromDisk i
        IsOpen (f '' U) ∧ LeftInvOn (c.coord i) f U ∧
        ContMDiffOn 𝓘(ℝ,D.P × PlaneCoord) 𝓘(ℝ,TotalModel I.g (I.n+D.S.stab.ℓ)) ∞ f U ∧
        ContMDiffOn 𝓘(ℝ,TotalModel I.g (I.n+D.S.stab.ℓ)) 𝓘(ℝ,D.P × PlaneCoord) ∞
          (c.coord i) (f '' U)) ∧
  ∀ p ∈ D.Ω,
    IsCompact (c.core p) ∧ (c.middle p (Real.exp (-1/4)))ᶜ ⊆ c.disks p 1 ∧
    Disjoint (c.disks p 2) (c.middle p (Real.exp (-1))) ∧
    (∀ i, ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (c.patch p i) (disk 2) ∧
      ∀ z ∈ disk 2, (c.pos p i z).val ∈ D.reg ∧
        Function.Bijective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (c.patch p i) z)) ∧
    (∀ i z, z ∈ disk 2 → ∀ l w, w ∈ disk 2 →
      (c.pos p i z = c.pos p l w ↔ c.pos 0 i z = c.pos 0 l w)) ∧
    (∀ i z, z ∈ disk 2 → ∀ j b (y : PlaneCoord), y 1 ∈ Ioo (-(1:ℝ)/4) 1 →
      (c.pos p i z = c.endPt p j b y ↔ c.pos 0 i z = c.endPt 0 j b y)) ∧
    (∀ i z, z ∈ disk 2 → ∀ l,
      ((c.pos p i z).val = D.S.P.F.mark l (D.base p) ↔
        (c.pos 0 i z).val = D.S.P.F.mark l (D.base 0))) ∧
    (∀ l, (⟨D.S.P.F.mark l (D.base p),D.S.P.F.mark_section _ _⟩ : D.C p) ∈ c.core p)

/-- Only the base coordinate is real smooth. The annulus coordinate is
holomorphic in the fibre, including on the buffered collars. -/
def NodeAtlas : Prop :=
  (∀ j, ContMDiffOn 𝓘(ℝ,TotalModel I.g (I.n+D.S.stab.ℓ)) 𝓘(ℝ,ℂ × ℂ) ∞ (c.xy j)
    {q | ∃ p ∈ D.Ω, ∃ z ∈ ann (p.1 j) 2, (c.pair p j z).val = q} ∧
    ContMDiffOn 𝓘(ℝ,D.P × (ℂ × ℂ)) 𝓘(ℝ,TotalModel I.g (I.n+D.S.stab.ℓ)) ∞
      (fun t : D.P × (ℂ × ℂ) => (c.pair t.1 j t.2).val) {t | t.1 ∈ D.Ω ∧ t.2 ∈ ann (t.1.1 j) 2}) ∧
  ∀ p ∈ D.Ω,
    (∀ q : D.C p, q.val ∉ D.reg ↔ ∃ j, p.1 j = 0 ∧ q = c.pair p j 0) ∧
    (∀ j l, j ≠ l → Disjoint (c.pair p j '' ann (p.1 j) 2) (c.pair p l '' ann (p.1 l) 2)) ∧
    ∀ j, let a := p.1 j
         (a ≠ 0 → 4 < length a) ∧
         IsOpen (c.pair p j '' ann a 2) ∧
         (∀ z ∈ ann a 2, c.xy j (c.pair p j z).val = z) ∧
         ∀ b, ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (c.cyl p j b) (wide a) ∧
           ∀ y ∈ wide a, c.endPt p j b y = c.pair p j (box a b y) ∧
             (c.endPt p j b y).val ∈ D.reg ∧
             let d := mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (c.cyl p j b) y
             Function.Bijective d ∧
             d (planeDir 0) = (2 * Real.pi) • (D.norm p).surface.j _ (d (planeDir 1)) ∧
             (a ≠ 0 → c.cyl p j b y = c.cyl p j (!b) (seam a y))

end Cover

/-- A common local addition and transport near the diagonal. Smoothness is
tested in the tangent bundle, never in a set-theoretic identification TX=X×V. -/
structure Tube (I : Context) where
  exp : I.X → I.V → I.X
  log : I.X → I.X → I.V
  pt : I.X → I.X → I.V ≃ₗ[ℝ] I.V
  source : Set I.TX
  target : Set (I.X × I.X)

namespace Tube
variable {I} (T : Tube I)
def Good : Prop :=
  letI := I.J.ac.manifold
  IsOpen T.source ∧ IsOpen T.target ∧
  ContMDiffOn 𝓘(ℝ,I.V).tangent 𝓘(ℝ,I.V) ∞
    (fun t : I.TX => T.exp t.1 t.2) T.source ∧
  ContMDiffOn (𝓘(ℝ,I.V).prod 𝓘(ℝ,I.V)) 𝓘(ℝ,I.V).tangent ∞
    (fun z : I.X × I.X => (⟨z.1, T.log z.1 z.2⟩ : I.TX)) T.target ∧
  ContMDiffOn (𝓘(ℝ,I.V).tangent.prod 𝓘(ℝ,I.V)) 𝓘(ℝ,I.V).tangent ∞
    (fun t : I.TX × I.X => (⟨t.2,T.pt t.1.1 t.2 t.1.2⟩ : I.TX))
    {t | (t.1.1,t.2) ∈ T.target} ∧
  (∀ x, (⟨x,0⟩ : I.TX) ∈ T.source ∧ T.exp x 0 = x ∧
    (∀ v, mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (T.exp x) 0 v = (v : I.V)) ∧
    ∀ v, T.pt x x v = v) ∧
  (∀ t ∈ T.source, (t.1,T.exp t.1 t.2) ∈ T.target ∧ T.log t.1 (T.exp t.1 t.2) = t.2) ∧
  ∀ x y, (x,y) ∈ T.target →
    (y,x) ∈ T.target ∧ (⟨x,T.log x y⟩ : I.TX) ∈ T.source ∧ T.exp x (T.log x y) = y ∧
    ∀ v, T.pt y x (T.pt x y v) = v ∧ T.pt x y (I.J.ac.endo x v) = I.J.ac.endo y (T.pt x y v)
end Tube

/-- B.7 smooth partition, with differentiability order ∞. -/
structure SmoothCutoff where
  b : ℝ → ℝ
  smooth : ContDiff ℝ ∞ b
  range : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1
  left : ∀ x, x ≤ -1 → b x = 1
  right : ∀ x, 1 ≤ x → b x = 0
  partition : ∀ x, b x + b (-x) = 1

structure G (I : Context) where
  D : Presentation I
  c : Cover D
  tube : Tube I
  blend : PregluingCutoff
  cut : SmoothCutoff
  u : ∀ p, D.C p → I.X
  nodeFrame : Fin D.N → I.V ≃ₗ[ℝ] I.R
  frame : Fin c.m → PlaneCoord → I.V ≃ₗ[ℝ] I.R
  branch : Fin I.r → Set D.S.P.T

namespace G
variable {I} (g : G I)
abbrev node (j : Fin g.D.N) := g.u 0 (g.c.pair 0 j 0)
abbrev tip (p : g.D.P) (i : Fin g.D.S.stab.ℓ) : g.D.C p :=
  ⟨g.D.S.P.F.mark (Fin.natAdd I.n i) (g.D.base p),g.D.S.P.F.mark_section _ _⟩
def old (j : Fin g.D.N) (b : Bool) (q : ℝ × ℝ) :=
  g.tube.log (g.node j) (g.u 0 (g.c.endPt 0 j b (plane q.1 q.2)))
def flat (p : g.D.P) (j : Fin g.D.N) (b : Bool) (q : ℝ × ℝ) : I.V :=
  let a := p.1 j
  if a = 0 then g.old j b q else
    pregluedBubbleMap g.blend.χ (length a) (twist a) (g.old j b) (g.old j (!b)) q

def Preglue : Prop :=
  (∀ z : g.D.S.P.F.fibre g.D.S.s, ∀ q : g.D.C 0, z.val = q.val → g.u 0 q = g.D.S.center.map z) ∧
  (∀ i, letI := I.J.ac.manifold
        ContMDiffOn 𝓘(ℝ,PlaneCoord × I.R) 𝓘(ℝ,I.V).tangent ∞
          (fun t : PlaneCoord × I.R =>
            (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX))
          (disk 2 ×ˢ univ)) ∧
  ∀ p ∈ g.D.Ω, (g.D.norm p).IsSmooth 𝓘(ℝ,I.V) (g.u p) ∧
    (∀ i z, z ∈ disk 2 → g.u p (g.c.pos p i z) = g.u 0 (g.c.pos 0 i z)) ∧
    (∀ i, let x := g.u p (g.tip p i)
          ∀ᶠ v : I.V in 𝓝 0, g.tube.exp x v ∈ g.D.S.stab.D.interior ↔ v ∈ g.D.S.stab.D.tangent x) ∧
    ∀ j, (p.1 j = 0 → g.u p (g.c.pair p j 0) = g.node j) ∧
      ∀ b (y : PlaneCoord), valid (p.1 j) (y 1) →
        let q := (y 1,y 0)
        let x := g.u p (g.c.endPt p j b y)
        x = g.tube.exp (g.node j) (g.flat p j b q) ∧
        (⟨g.node j,g.flat p j b q⟩ : I.TX) ∈ g.tube.source ∧
        (g.u 0 (g.c.endPt 0 j b y),x) ∈ g.tube.target

def Labels : Prop :=
  (∀ i, IsOpen (g.branch i) ∧ (g.D.S.center.pts i).val ∈ g.branch i ∧
    ∀ q : g.D.S.P.F.fibre g.D.S.s, q.val ∈ closure (g.branch i) →
      g.D.S.center.map q ∈ (g.D.S.input.Dpt i).carrier → q = g.D.S.center.pts i) ∧
  ∀ p ∈ g.D.Ω,
    (∀ i (q : g.D.C p), q.val ∈ closure (g.branch i) → q ∈ g.c.core p ∧ q.val ∈ g.D.reg) ∧
    (∀ e t x, (g.D.S.lam.value e t x = 0 ∨ t.val.2 ∉ Subtype.val '' g.c.middle p 1)) ∧
    ∀ t : Fin I.r → g.D.S.P.T, (∀ i, t i ∈ g.branch i) →
      (∀ i, (g.D.base p, fun j => t (g.D.S.index ⟨i,j⟩)) ∈ (g.D.S.lift i).domain) ∧
      ∀ e ht z x v, g.D.S.lam.pullback e (g.D.base p) t ht z x v =
        g.D.S.sum t e (g.D.base p) z x v

def Good : Prop :=
  g.D.Good ∧ g.c.CoreAtlas ∧ g.c.NodeAtlas ∧ g.tube.Good ∧ g.Preglue ∧ g.Labels
end G

/-- Jets are taken on the larger open disk. The norm integrates on the
unit disk only. The unit disks and open cylinders already cover. -/
def CompactSq {ι : Type} [Fintype ι] (k : ℕ) (f : PlaneCoord → ι → ℝ) (r : ℝ) : Prop :=
  ContinuousOn f (disk 2) ∧
  ∃ J, HasCovJet (disk 2) 0 k f J ∧
    HasWeightedNormSq (MeasureTheory.volume.restrict (disk 1)) k 0 (fun _ => 0) 0 (pieceJets 0 f J) r

/- One neck or two ends. The two copies of the constant term are
intentional on the nodal fibre. Continuity is required on the closed cylinder
only: the transport to the node is controlled there and not on the collars of
`wide`, where the compact disks already give continuity. -/
open Classical in
def CylSq {ι : Type} [Fintype ι] (src : Bool) (k : ℕ) (δ : ℝ) (a : ℂ)
    (f : Bool → PlaneCoord → ι → ℝ) (v : ι → ℝ) (r : ℝ) : Prop :=
  let piece := fun (kind : PieceKind) (b : Bool) (c : ι → ℝ) (s : ℝ) =>
    ContinuousOn (f b) {y | valid a (y 1)} ∧ IsPeriodicIn kind.region (f b) ∧
    (if src then kind.IsConstant (f b) c else c = 0) ∧
    HasPieceNormSq kind.region 0 k δ c (f b) s
  if a = 0 then ∃ x y, piece .bubbleEnd true v x ∧ piece .bubbleEnd false v y ∧ r = x + y
  else ∃ c, piece (.bubbleNeck (length a)) true c r

namespace G
variable {I} (g : G I)
abbrev Field (p : g.D.P) := g.D.C p → I.V
abbrev Form (p : g.D.P) := g.D.Riem p → ℂ → I.V
abbrev UnitFrame := Fin (Module.finrank ℝ I.V)
def anchored (p : g.D.P) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) (v : I.V) :=
  g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j) v)
def coreField (p : g.D.P) (w : g.Field p) (i : Fin g.c.m) (z : PlaneCoord) :=
  g.frame i z (w (g.c.pos p i z))
def neckField (p : g.D.P) (w : g.Field p) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) :=
  g.anchored p j b y (w (g.c.endPt p j b y))
def deriv (p : g.D.P) (f : PlaneCoord → g.D.Riem p) (z : PlaneCoord) (v : PlaneCoord) : ℂ :=
  mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) f z v
def coreForm (p : g.D.P) (h : g.Form p) (i : Fin g.c.m) (z : PlaneCoord)
    (l : Fin 2 × UnitFrame (I := I)) :=
  g.frame i z (h (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir l.1))) l.2
def neckForm (p : g.D.P) (h : g.Form p) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord)
    (l : Fin 2 × UnitFrame (I := I)) :=
  g.anchored p j b y
    (h (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir l.1))) l.2

def SourceSq (p : g.D.P) (w : g.Field p) (e : g.D.S.E) (r : ℝ) : Prop :=
  (∀ i, w (g.tip p i) ∈ g.D.S.stab.D.tangent (g.u p (g.tip p i))) ∧
  ∃ a : Fin g.c.m → ℝ, ∃ b : Fin g.D.N → ℝ,
    (∀ i, CompactSq g.D.k (g.coreField p w i) (a i)) ∧
    (∀ j, CylSq true g.D.k g.D.δ (p.1 j) (g.neckField p w j)
      (g.nodeFrame j (w (g.c.pair p j 0))) (b j)) ∧
    r = ‖e‖ ^ 2 + (∑ i, a i) + ∑ j, b j

/-- A representative on the punctured normalization, set to zero over
singular points. No extension of a weighted one-form across a node is assumed. -/
def TargetSq (p : g.D.P) (h : g.Form p) (r : ℝ) : Prop :=
  (∀ z, let q := (g.D.norm p).ν z
        (∃ l : ℂ →ₗ[ℝ] I.V, h z = ⇑l) ∧
        (q.val ∉ g.D.reg → h z = 0) ∧
        ∀ v : ℂ, h z (Complex.I * v) = -I.J.ac.endo (g.u p q) (h z v)) ∧
  ∃ a : Fin g.c.m → ℝ, ∃ b : Fin g.D.N → ℝ,
    (∀ i, CompactSq (g.D.k-1) (g.coreForm p h i) (a i)) ∧
    (∀ j, CylSq false (g.D.k-1) g.D.δ (p.1 j) (g.neckForm p h j) 0 (b j)) ∧
    r = (∑ i, a i) + ∑ j, b j
end G

/-- Linear realizations of fields and forms, using the actual admissible
coefficients. Nonlinear point choices are specified separately on the domain. -/
structure W {I : Context} (g : G I) where
  f : g.D.P → GluingFiber
  fld : ∀ p, (f p).X →ₗ[ℝ] g.Field p
  coeff : ∀ p, (f p).X →L[ℝ] g.D.S.E
  form : ∀ p, (f p).H →ₗ[ℝ] g.Form p
  pts : ∀ p, (f p).X → Fin I.r → g.D.C p
  radius : ℝ
  pre : ∀ p, BasedDirections (f 0).F → (f p).X
  back : ∀ p, (f p).H →L[ℝ] (f 0).H
  forward : ∀ p, (f 0).X →L[ℝ] (f p).X

namespace W
variable {I} {g : G I} (w : W g)
abbrev K := ↥(BasedDirections (w.f 0).F)
def tuple (p : g.D.P) (ξ : (w.f p).X) : GWTuple g.D.S.input where
  base := g.D.base p
  map q := g.tube.exp (g.u p q) (w.fld p ξ q)
  pts := w.pts p ξ
  param := g.D.S.center.param + w.coeff p ξ
def dom (p : g.D.P) : Set (w.f p).X :=
  {ξ | p ∈ g.D.Ω ∧ ‖ξ‖ < w.radius ∧
    (∀ q, (⟨g.u p q,w.fld p ξ q⟩ : I.TX) ∈ g.tube.source) ∧
    ∀ i, ∃! q : g.D.C p, q.val ∈ g.branch i ∧
      (w.tuple p ξ).map q ∈ (g.D.S.input.Dpt i).interior}
open Classical in
def read (p : g.D.P) (ξ : (w.f p).X) : ↥g.D.U :=
  if h : ∃ y : ↥g.D.U, y.val.val = w.tuple p ξ then h.choose else g.D.origin

/-- The ranges are exactly the indicated Sobolev spaces. The equalities
of norms fix their scale separately on every fibre. -/
def SpacesAt (p : g.D.P) : Prop :=
  (∀ v e, (∃ ξ, w.fld p ξ = v ∧ w.coeff p ξ = e) ↔ ∃ r, g.SourceSq p v e r) ∧
  (∀ h, h ∈ range (w.form p) ↔ ∃ r, g.TargetSq p h r) ∧
  (∀ ξ, g.SourceSq p (w.fld p ξ) (w.coeff p ξ) (‖ξ‖ ^ 2)) ∧
  (∀ η, g.TargetSq p (w.form p η) (‖η‖ ^ 2)) ∧
  Function.Injective (fun ξ => (w.fld p ξ,w.coeff p ξ)) ∧ Function.Injective (w.form p)

/-- Full moving residual on the smooth locus. Values over a node are
set to zero by TargetSq. The derivative below differentiates every slot. -/
def ResidueAt (p : g.D.P) (ξ : (w.f p).X) (η : (w.f p).H) : Prop :=
  let t := w.tuple p ξ
  ∃ hx : (∀ i, (w.pts p ξ i).val ∈ g.D.reg),
    (∀ i, (w.pts p ξ i).val ∈ g.branch i ∧ t.map (w.pts p ξ i) ∈ (g.D.S.input.Dpt i).interior ∧
      ∃ z, (g.D.norm p).ν z = w.pts p ξ i ∧
        IsTransverseAt 𝓘(ℝ,ℂ) (fun q => t.map ((g.D.norm p).ν q)) z (g.D.S.input.Dpt i)) ∧
    ∀ z, let q := (g.D.norm p).ν z
         q.val ∈ g.D.reg → ∀ v : ℂ,
           w.form p η z v = g.tube.pt (t.map q) (g.u p q)
             (gwResidual ((g.D.norm p).surface.j z) (⇑(I.J.ac.endo (t.map q)))
               (⇑(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) (fun l => t.map ((g.D.norm p).ν l)) z))
               (fun a => g.D.S.lam.pullback t.param (g.D.base p) (fun i => (w.pts p ξ i).val)
                 (fun i => ⟨hx i,(w.pts p ξ i).property⟩) z (t.map q) a) v)

def EquationAt (p : g.D.P) : Prop :=
  (∀ ξ ∈ w.dom p, w.ResidueAt p ξ ((w.f p).F ξ)) ∧
  (∀ ξ, ξ ∉ w.dom p → (w.f p).F ξ = 0) ∧
  HasFDerivAt (w.f p).F (w.f p).D 0 ∧
  (∀ ξ, ∀ z, ((g.D.norm p).ν z).val ∈ g.D.reg → ∀ v,
    HasDerivAt (fun s : ℝ => w.form p ((w.f p).F (s • ξ)) z v)
      (w.form p ((w.f p).D ξ) z v) 0)

/-- Both paths preserve the coefficients and core. The node frame is the
one used for the weighted norm. -/
def Insert (p : g.D.P) (blendEarly : Bool) (ξ : (w.f 0).X) (ζ : (w.f p).X) : Prop :=
  w.coeff p ζ = w.coeff 0 ξ ∧
  (∀ i z, z ∈ disk 2 → g.coreField p (w.fld p ζ) i z = g.coreField 0 (w.fld 0 ξ) i z) ∧
  ∀ j, let a := p.1 j
       let n := w.fld 0 ξ (g.c.pair 0 j 0)
       let field := fun (b : Bool) (q : ℝ × ℝ) => w.fld 0 ξ (g.c.endPt 0 j b (plane q.1 q.2))
       let PT := fun (_ : ℝ) (x y : I.V) =>
         (g.tube.pt (g.tube.exp (g.node j) x) (g.tube.exp (g.node j) y)).toLinearMap
       (a = 0 → w.fld p ζ (g.c.pair p j 0) = n) ∧
       ∀ b (y : PlaneCoord), valid a (y 1) →
         let q := (y 1,y 0)
         w.fld p ζ (g.c.endPt p j b y) =
           if a = 0 then field b q
           else if blendEarly then
             pregluedBubbleField g.blend.χ (length a) (twist a) PT (g.old j b) (g.old j (!b))
               (field b) (field (!b)) n (g.flat p j b) q
           else
             let pushed := fun (d : Bool) (l : ℝ × ℝ) =>
               PT l.2 (g.old j d l) (g.flat p j d l) (field d l)
             glueBubble g.blend (length a) (twist a) (pushed b) (pushed (!b)) n q

/-- On the core use the complex-linear part (dφ - j_p dφ j₀)/2. On the
ends use the B.7 partition and extend by zero beyond the moving neck. -/
def Return (p : g.D.P) (h : (w.f p).H) : Prop :=
  let f := w.form 0 (w.back p h)
  let e := w.form p h
  (∀ i z, z ∈ disk 2 → ∀ v u,
    let d := g.deriv 0 (g.c.patch 0 i) z
    let d' := g.deriv p (g.c.patch p i) z
    d u = Complex.I * d v →
      f (g.c.patch 0 i z) (d v) = e (g.c.patch p i z) ((d' v - Complex.I * d' u)/2)) ∧
  ∀ j b (y : PlaneCoord), 0 ≤ y 1 → ∀ v,
    let a := p.1 j
    let d := g.deriv 0 (g.c.cyl 0 j b) y
    let d' := g.deriv p (g.c.cyl p j b) y
    let pt := g.tube.pt (g.u p (g.c.endPt p j b y)) (g.u 0 (g.c.endPt 0 j b y))
    f (g.c.cyl 0 j b y) (d v) =
      if a ≠ 0 ∧ 6 * length a < y 1 then 0 else
        let η := pt (e (g.c.cyl p j b y) (d' v))
        if a = 0 then η else g.cut.b (y 1 - 3 * length a) • η

def Embedded : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X,
    (‖ξ‖ ≤ r → ξ ∈ w.dom p) ∧ ‖w.coeff p ξ‖ ≤ C * ‖ξ‖ ∧
    (∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (g.coreField p (w.fld p ξ) i) z‖ ≤ C * ‖ξ‖) ∧
    ∀ j, let a := p.1 j
         let f := g.neckField p (w.fld p ξ) j
         let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
         ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C * ‖ξ‖ ∧
           ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
             ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
               C * Real.exp (-g.D.δ * kind.region.distance y) * ‖ξ‖

def Good : Prop :=
  (∀ p, CompleteSpace (w.f p).X) ∧ (w.f 0).F 0 = 0 ∧ (∀ p, w.pre p 0 = 0) ∧
  0 < w.radius ∧ w.Embedded ∧
  ∀ᶠ p in 𝓝 (0 : g.D.P), w.SpacesAt p ∧ w.EquationAt p ∧
    (∀ κ : w.K, w.Insert p true κ.val (w.pre p κ)) ∧
    (∀ ξ, w.Insert p false ξ (w.forward p ξ)) ∧ ∀ h, w.Return p h

end W

namespace G
variable {I} (g : G I)
def fixed : Set (Fin g.c.m × PlaneCoord) :=
  {z | z.2 ∈ disk 1 ∧ g.c.pos 0 z.1 z.2 ∈ g.c.core 0}
def E' : Submodule ℝ g.D.S.E := (supported I.data I.A I.B).comap g.D.S.coeff.toLinearMap
abbrev Sites := EvaluationSites g.fixed g.E' I.V
abbrev Obs (s : g.Sites) :=
  ((i : Fin s.h) → I.V ⧸ s.sub i) × (g.D.S.E ⧸ s.small)
def q (e : g.D.S.E) : I.Z :=
  remainder I.data I.A I.B ((supported I.data I.A I.B).mkQ (g.D.S.coeff e))
end G

/-- The normalization is data. The fact that it inverts site evaluation
on the kernel is a conclusion of the Fredholm step. -/
structure Sites {I : Context} {g : G I} (w : W g) where
  s : g.Sites
  unpack : g.Obs s →ₗ[ℝ] w.K
  ev : ∀ p, ↥g.fixed → (w.f p).X →L[ℝ] I.V
  L : ∀ p, (w.f p).X →L[ℝ] w.K

namespace Sites
variable {I} {g : G I} {w : W g} (σ : Sites w)
local instance vfinite (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite
def obs (p : g.D.P) (ξ : (w.f p).X) : g.Obs σ.s :=
  siteEvaluation σ.s (σ.ev p) (w.coeff p) ξ

def Good : Prop :=
  Set.LeftInvOn σ.unpack (fun κ : w.K => σ.obs 0 κ.val) univ ∧
  Set.RightInvOn σ.unpack (fun κ : w.K => σ.obs 0 κ.val) univ ∧
  ∀ᶠ p in 𝓝 (0 : g.D.P),
    (∀ z ξ, σ.ev p z ξ = w.fld p ξ (g.c.pos p z.val.1 z.val.2)) ∧
    ∀ ξ, σ.L p ξ = σ.unpack (σ.obs p ξ)

open Classical in
def trace (y : ↥g.D.U) : g.D.P × w.K :=
  let t := y.val.val
  let p := g.D.inv t.base
  if h : g.D.base p = t.base ∧ p ∈ g.D.Ω then
    let v := fun i =>
      let z := (σ.s.q i).val
      let q := g.c.pos p z.1 z.2
      let r : g.D.S.P.F.fibre t.base := ⟨q.val, Eq.trans q.property h.1⟩
      (σ.s.sub i).mkQ (g.tube.log (g.u p q) (t.map r))
    (p,σ.unpack (v,σ.s.small.mkQ (t.param - g.D.S.center.param)))
  else 0
end Sites

def family (g : G I) (w : W g) (σ : Sites w) : Neck.Family I.Mod I.Z where
  U := g.D.O
  Y := ↥g.D.U
  e := g.D.e.symm
  nodes := g.D.N
  stratum := g.D.b
  δ := g.D.δ
  f := w.f
  dom := w.dom
  pre := w.pre
  L := σ.L
  read := w.read
  trace := σ.trace
  proj κ := g.q (w.coeff 0 κ.val)
  back := w.back
  forward := w.forward

abbrev Context.d := Module.finrank ℝ I.Z
def Context.m : ℤ :=
  virtualDimension I.g I.n (Module.finrank ℝ I.V) I.c +
    Module.finrank ℝ (Coeff (FinFam I.data I.A))
def Context.smooth : Set I.Mod :=
  {y | ∃ a : StableThickened I.J I.β (FinFam I.data I.B), a.classOf = y ∧ a.val.domain.curve.nodes = ∅}
abbrev Context.regular := locus I.J I.β (FinFam I.data I.B)
abbrev Context.projection := sectionDiff (β := I.β) I.data I.A I.B

section LocalResults
variable {I} {g : G I} {w : W g} (σ : Sites w)

def LinearAnalysis (w : W g) : Prop :=
  (letI := I.J.ac.manifold
   ∀ κ : w.K, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V).tangent ∞
     (fun z : g.D.Riem 0 => let q := (g.D.norm 0).ν z;
                             (⟨g.u 0 q,w.fld 0 κ.val q⟩ : I.TX))) ∧
  Function.Surjective (fun ξ => ((w.f 0).D ξ, g.q (w.coeff 0 ξ))) ∧
  (∀ᶠ p in 𝓝 (0 : g.D.P), IsFredholmOperator (w.f p).D ∧
    operatorIndex (w.f p).D = (1 - (I.g : ℤ)) * Module.finrank ℝ I.V + 2 * I.c +
      Module.finrank ℝ g.D.S.E - 2 * g.D.S.stab.ℓ) ∧
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
    ξ ∈ w.dom p → (w.f p).F ξ = 0 → ∀ y : ↥g.D.U, y.val.val = w.tuple p ξ →
    Function.Surjective (fderiv ℝ (w.f p).F ξ) →
    ∃ a : StableThickened I.J I.β (FinFam I.data I.B), a.classOf = (g.D.e y).val ∧
      ∃ k p', ∃ (M : Model a.val k p') (b : Chart M), Function.Surjective (fderiv ℝ b.F b.center)

def Indexed : Prop :=
  σ.Good ∧ LinearAnalysis w ∧ (family I g w σ).Index I.d I.m

def Estimates : Prop :=
  let s := family I g w σ
  GWPregluingBounds (𝓝 0) w.f (w.f 0).F w.pre g.D.δ Prod.fst Prod.snd ∧
    Tendsto s.rate (𝓝 0) (𝓝 0) ∧ PregluedSmall (𝓝 0) w.f (w.f 0).F w.pre ∧ s.Differential

def Identified : Prop :=
  let s := family I g w σ
  TopologicalSpace.MetrizableSpace s.Y ∧
  (∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
    s.normalized p ξ → (w.read p ξ).val.val = w.tuple p ξ) ∧
  s.Readout I.regular I.smooth I.projection I.x

def tubeSet (r : ℝ) : Set ((family I g w σ).Q × ↥g.D.U) :=
  {t | ‖t.1.1‖ ≤ r ∧ ∃ ξ : (w.f t.1.1).X, ‖ξ‖ ≤ r ∧
    (family I g w σ).normalized t.1.1 ξ ∧ σ.L t.1.1 ξ = t.1.2 ∧ w.read t.1.1 ξ = t.2}

/-- Simultaneous partial degeneration. In particular no smoothing pattern
of the sequence or of its limit is prescribed. -/
def LimitsAt : Prop :=
  let s := family I g w σ
  (∃ C r₀ : ℝ, 1 ≤ C ∧ 0 < r₀ ∧ ∀ ρ : ℝ, 0 < ρ → C * ρ ≤ r₀ →
    ∀ z : ℕ → s.Q × s.Y, (∀ i, z i ∈ tubeSet σ ρ) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t ∈ tubeSet σ (C * ρ), Tendsto (z ∘ φ) atTop (𝓝 t)) ∧
  s.CompactSolutions

end LocalResults

/-- 1. Choose the incidence slice and all auxiliary geometry once. -/
def Plumbing : Prop := ∀ I : Context, ∃ g : G I, g.Good

/-- 2. Uses 1. -/
def Fibres : Prop := ∀ (I : Context) (g : G I), g.Good → ∃ w : W g, w.Good

/-- 3. Uses 1,2. -/
def Fredholm : Prop := ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
  ∃ σ : Sites w, Indexed σ

/-- 4. Uses 1,2,3. -/
def Residual : Prop := ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
  g.Good → w.Good → Indexed σ → Estimates σ

/-- 5. Uses 1,2,3. -/
def TwoPaths : Prop := ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
  g.Good → w.Good → Indexed σ → (family I g w σ).Transport

/-- 6. Uses 1,2,3. -/
def Decode : Prop := ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
  g.Good → w.Good → Indexed σ → Identified σ

/-- 7. Uses 1,2,3,6. -/
def Limits : Prop := ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
  g.Good → w.Good → Indexed σ → Identified σ → LimitsAt σ

/-- 8. Uses 1,2,3,6. -/
def Tails : Prop := ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
  g.Good → w.Good → Indexed σ → Identified σ → (family I g w σ).CoreTail

/-- Conditional reduction. The three existential choices are eliminated once. -/
theorem reduce (h₁ : Plumbing) (h₂ : Fibres) (h₃ : Fredholm) (h₄ : Residual)
    (h₅ : TwoPaths) (h₆ : Decode) (h₇ : Limits) (h₈ : Tails) : GeometricFamily := by
  intro V X vn vs xt xc M atlas J β D genus n dm hol Idx eq data charts inc
    c chern τ hτ sep A B ab stable x zero lower localSlice
  let I : Context := @Context.mk V vn vs X xt xc M atlas J β D genus n dm hol Idx eq data charts 
    inc c chern τ hτ sep A B ab stable x zero lower localSlice
  obtain ⟨g,hg⟩ := h₁ I
  obtain ⟨w,hw⟩ := h₂ I g hg
  obtain ⟨σ,hi⟩ := h₃ I g w hg hw
  have he := h₄ I g w σ hg hw hi
  have ht := h₅ I g w σ hg hw hi
  have hd := h₆ I g w σ hg hw hi
  have hl := h₇ I g w σ hg hw hi hd
  have ha := h₈ I g w σ hg hw hi hd
  have hδ : 0 < g.D.δ ∧ g.D.δ < 1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,a,b,_⟩ := hg.1
    exact ⟨a,b⟩
  exact ⟨family I g w σ,hw.1,hδ.1,hδ.2,hw.2.1,hw.2.2.1,he.1,he.2.1,he.2.2.1,
    hi.2.2,hd.2.2,ht,he.2.2.2,hl.2,ha⟩

end ImplicitAtlas.Full.GW.AtlasFamily
