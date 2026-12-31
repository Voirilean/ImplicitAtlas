import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresSpaces

/-! Pardon, Appendix B.2 and B.4, Definitions B.4.1–3.
Local analysis is on open sets. The original period measure, tensor sums and
constant terms are unchanged. No constant is asserted uniform in the parameters. -/

noncomputable section
open scoped ContDiff Manifold
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open Set Topology Filter AN EL DM MeasureTheory

namespace ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces

variable {ι : Type} [Fintype ι]

/-- Exact continuous evaluation on U and of the constant mode, with no
information retained from outside U. One can take the evaluations zero off U. -/
def Realization (U : Set PlaneCoord)
    (P : (PlaneCoord → ι → ℝ) → (ι → ℝ) → ℝ → Prop) : Prop :=
  ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B)
    (ev : PlaneCoord → B →L[ℝ] (ι → ℝ)) (mode : B →L[ℝ] (ι → ℝ)),
    (∀ f c r, P f c r ↔ ∃ x : B, EqOn f (fun z => ev z x) U ∧ mode x = c ∧ r = ‖x‖ ^ 2) ∧
    ∀ x y : B, EqOn (fun z => ev z x) (fun z => ev z y) U → mode x = mode y → x = y

def InnerSq (k : ℕ) (f : PlaneCoord → ι → ℝ) (c : ι → ℝ) (r : ℝ) : Prop :=
  c = 0 ∧ ContinuousOn f (disk 1) ∧
  ∃ J, HasCovJet (disk 1) 0 k f J ∧
    HasWeightedNormSq (volume.restrict (disk 1)) k 0 (fun _ => 0) 0 (pieceJets 0 f J) r

/-- One end or one neck. Two ends are matched by equating the two mode
evaluations in the source assembly, keeping both summands. -/
def OpenPiece (src : Bool) (k : ℕ) (δ : ℝ) (kind : PieceKind)
    (f : PlaneCoord → ι → ℝ) (c : ι → ℝ) (r : ℝ) : Prop :=
  ContinuousOn f kind.region.strip ∧ IsPeriodicIn kind.region f ∧
  (if src then kind.IsConstant f c else c = 0) ∧
  HasPieceNormSq kind.region 0 k δ c f r

/-- The change of variables need only be a diffeomorphism on a neighbourhood. -/
def Transition (W V : Set PlaneCoord) (Φ Ψ : PlaneCoord → PlaneCoord) : Prop :=
  IsOpen W ∧ IsOpen V ∧ MapsTo Φ W V ∧ MapsTo Ψ V W ∧
  LeftInvOn Ψ Φ W ∧ LeftInvOn Φ Ψ V ∧
  ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ V

def Recover (ι : Type) [Fintype ι] (k : ℕ) : Prop :=
  ∀ (U : Set PlaneCoord) (f : PlaneCoord → ι → ℝ), IsOpen U →
    (∀ z ∈ U, ∃ (W V : Set PlaneCoord) (Φ Ψ : PlaneCoord → PlaneCoord)
      (M : PlaneCoord → Matrix ι ι ℝ) (h : PlaneCoord → ι → ℝ),
      z ∈ W ∧ W ⊆ U ∧ Transition W V Φ Ψ ∧
      ContDiffOn ℝ ∞ (fun y i j => M y i j) W ∧
      IsChartSobolevLocVec V k 2 h ∧ EqOn f (fun y => (M y).mulVec (h (Φ y))) W) →
    ∀ (D : Set PlaneCoord), IsOpen D → D ⊆ U → ∀ J, HasCovJet D 0 k f J →
      ∃ J', HasCovJet U 0 k f J' ∧ ∀ w, w.length ≤ k → EqOn (J' w) (J w) D

def Pieces : Prop :=
  ∀ (ι : Type) [Fintype ι] (k : ℕ), 2 ≤ k →
    Realization (ι := ι) (disk 1) (InnerSq k) ∧
    (∀ (src : Bool) (δ : ℝ), 0 < δ →
      Realization (ι := ι) PieceKind.bubbleEnd.region.strip (OpenPiece src k δ .bubbleEnd) ∧
      ∀ S : ℝ, 0 < S → Realization (ι := ι) (PieceKind.bubbleNeck S).region.strip
        (OpenPiece src k δ (.bubbleNeck S))) ∧
    (∀ (f : PlaneCoord → ι → ℝ) c r, InnerSq k f c r →
      IsChartSobolevLocVec (disk 1) k 2 f) ∧
    (∀ (src : Bool) (δ : ℝ), 0 < δ → ∀ kind : PieceKind,
      (kind = .bubbleEnd ∨ ∃ S : ℝ, 0 < S ∧ kind = .bubbleNeck S) →
      ∀ (f : PlaneCoord → ι → ℝ) c r, OpenPiece src k δ kind f c r →
      IsChartSobolevLocVec kind.region.strip k 2 f) ∧
    Recover ι k

variable {I : Context} (g : G I)

/-- Compact disks and the two parametrizations at each node. -/
abbrev Patch := Fin g.c.m ⊕ (Fin g.D.N × Bool)

def lift (p : g.D.P) : Patch g → PlaneCoord → g.D.Riem p
  | .inl i => g.c.patch p i
  | .inr (j,b) => g.c.cyl p j b

def frame (p : g.D.P) : Patch g → PlaneCoord → I.V ≃ₗ[ℝ] I.R
  | .inl i => g.frame i
  | .inr (j,b) => fun y =>
      (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).trans (g.nodeFrame j)

/-- Slot domain for a local norm. A finite neck uses just its true side. -/
def inner (p : g.D.P) : Patch g → Set PlaneCoord
  | .inl _ => disk 1
  | .inr (j,b) => {y | (p.1 j = 0 ∨ b = true) ∧ 0 < y 1 ∧
      (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j))}

/-- Points requiring recovery. At a cylindrical boundary both sides can
be used, even though only one side is integrated on a finite neck. -/
def buffer (p : g.D.P) : Patch g → Set PlaneCoord
  | .inl _ => disk 2
  | .inr (j,_) => {y | valid (p.1 j) (y 1)}

abbrev Component (I : Context) := Fin (Module.finrank ℝ I.V)

/-- The pullback matrix on one-form components includes the Jacobian. -/
def formMatrix (Φ : PlaneCoord → PlaneCoord)
    (M : PlaneCoord → Matrix (Component I) (Component I) ℝ) (y : PlaneCoord) :
    Matrix (Fin 2 × Component I) (Fin 2 × Component I) ℝ :=
  Matrix.of fun i j => (fderiv ℝ Φ y (planeDir i.1)) j.1 * M y i.2 j.2

/-- The transition is written in the direction old chart → new coordinates.
Frames map new component vectors to old ones. The equality of lifts is on
the normalized surface itself, before applying the normalization map. -/
def Changes (p : g.D.P) (a b : Patch g) (z : PlaneCoord) : Prop :=
  ∃ (W V : Set PlaneCoord) (Φ Ψ : PlaneCoord → PlaneCoord)
    (M : PlaneCoord → Matrix (Component I) (Component I) ℝ),
    z ∈ W ∧ V ⊆ inner g p b ∧ Transition W V Φ Ψ ∧
    ContDiffOn ℝ ∞ (fun y i j => M y i j) W ∧
    ContDiffOn ℝ ∞ (fun y i j => formMatrix (I := I) Φ M y i j) W ∧
    ∀ y ∈ W, lift g p a y = lift g p b (Φ y) ∧
      (∀ v, frame g p a y v = (M y).mulVec (frame g p b (Φ y) v)) ∧
      ∀ v, g.deriv p (lift g p a) y v =
        g.deriv p (lift g p b) (Φ y) (fderiv ℝ Φ y v)

def Cover : Prop :=
  ∀ (I : Context) (g : G I), g.Good → ∀ᶠ p in 𝓝 (0 : g.D.P),
    p ∈ g.D.Ω ∧
    (∀ x : g.D.Riem p, ((g.D.norm p).ν x).val ∈ g.D.reg →
      ∃ b, ∃ y ∈ inner g p b, lift g p b y = x) ∧
    (∀ a, ∀ z ∈ buffer g p a, ∃ b, Changes g p a b z)

def SourceAssemble : Prop := Pieces → Cover → AtlasFamilyFibresSpaces.SourceSpacesExist

end ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
