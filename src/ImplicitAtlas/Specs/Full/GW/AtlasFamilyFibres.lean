import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-!
# Split Interface for `AtlasFamily.Fibres` (Pardon B.3–5, B.7.7–12)

Decomposes `ImplicitAtlas.Full.GW.AtlasFamily.Fibres` into four independent sub-problems:
1. `SpacesExist`: weighted Sobolev Banach spaces `X p`, `H p`, `SpacesAt`, and `SobolevBound`.
2. `ResidualExist`: domain radius, moving intersection points `pts`, nonlinear residual `F`,
   small-ball inclusion, `F 0 0 = 0`, and `EquationAt` (with full moving-point derivative).
3. `InsertExist`: pregluing insertion `preRaw` (`preRaw p 0 = 0`) and bounded linear `forward`.
4. `ReturnExist`: bounded linear pullback `back` satisfying `Return`.
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open Set Topology Filter AN EL DM

namespace ImplicitAtlas.Full.GW.AtlasFamilyFibres

/-- Linear weighted Sobolev fibre data before specifying the nonlinear residual or transport. -/
structure FiberSpaces {I : Context} (g : G I) : Type 1 where
  X : g.D.P → Type
  H : g.D.P → Type
  [normX : ∀ p, NormedAddCommGroup (X p)]
  [spaceX : ∀ p, NormedSpace ℝ (X p)]
  [completeX : ∀ p, CompleteSpace (X p)]
  [normH : ∀ p, NormedAddCommGroup (H p)]
  [spaceH : ∀ p, NormedSpace ℝ (H p)]
  [completeH : ∀ p, CompleteSpace (H p)]
  fld : ∀ p, X p →ₗ[ℝ] g.Field p
  coeff : ∀ p, X p →L[ℝ] g.D.S.E
  form : ∀ p, H p →ₗ[ℝ] g.Form p

attribute [instance] FiberSpaces.normX FiberSpaces.spaceX FiberSpaces.completeX
  FiberSpaces.normH FiberSpaces.spaceH FiberSpaces.completeH

namespace FiberSpaces

variable {I : Context} {g : G I} (S : FiberSpaces g)

/-- Exact Sobolev ranges, norm equalities, and faithfulness at parameter `p`. -/
def SpacesAt (p : g.D.P) : Prop :=
  (∀ v e, (∃ ξ, S.fld p ξ = v ∧ S.coeff p ξ = e) ↔ ∃ r, g.SourceSq p v e r) ∧
  (∀ h, h ∈ range (S.form p) ↔ ∃ r, g.TargetSq p h r) ∧
  (∀ ξ, g.SourceSq p (S.fld p ξ) (S.coeff p ξ) (‖ξ‖ ^ 2)) ∧
  (∀ η, g.TargetSq p (S.form p η) (‖η‖ ^ 2)) ∧
  Function.Injective (fun ξ => (S.fld p ξ, S.coeff p ξ)) ∧ Function.Injective (S.form p)

/-- Uniform Sobolev embedding and exponential neck decay near `0`. -/
def SobolevBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : S.X p,
    ‖S.coeff p ξ‖ ≤ C * ‖ξ‖ ∧
    (∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (g.coreField p (S.fld p ξ) i) z‖ ≤ C * ‖ξ‖) ∧
    ∀ j, let a := p.1 j
         let f := g.neckField p (S.fld p ξ) j
         let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
         ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C * ‖ξ‖ ∧
           ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
             ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
               C * Real.exp (-g.D.δ * kind.region.distance y) * ‖ξ‖

/-- Standing validity of the linear weighted Sobolev spaces near `0`. -/
def Good : Prop :=
  S.SobolevBound ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), S.SpacesAt p

/-- Tuple determined by `ξ` and a moving intersection-point map `pts`. -/
def tuple (pts : ∀ p, S.X p → Fin I.r → g.D.C p) (p : g.D.P) (ξ : S.X p) :
    GWTuple g.D.S.input where
  base := g.D.base p
  map q := g.tube.exp (g.u p q) (S.fld p ξ q)
  pts := pts p ξ
  param := g.D.S.center.param + S.coeff p ξ

/-- Domain of the nonlinear map at parameter `p`. -/
def dom (radius : ℝ) (p : g.D.P) : Set (S.X p) :=
  {ξ | p ∈ g.D.Ω ∧ ‖ξ‖ < radius ∧
    (∀ q, (⟨g.u p q, S.fld p ξ q⟩ : I.TX) ∈ g.tube.source) ∧
    ∀ i, ∃! q : g.D.C p, q.val ∈ g.branch i ∧
      g.tube.exp (g.u p q) (S.fld p ξ q) ∈ (g.D.S.input.Dpt i).interior}

/-- Full moving residual on the smooth locus. -/
def ResidueAt (pts : ∀ p, S.X p → Fin I.r → g.D.C p)
    (p : g.D.P) (ξ : S.X p) (η : S.H p) : Prop :=
  let t := S.tuple pts p ξ
  ∃ hx : (∀ i, (pts p ξ i).val ∈ g.D.reg),
    (∀ i, (pts p ξ i).val ∈ g.branch i ∧ t.map (pts p ξ i) ∈ (g.D.S.input.Dpt i).interior ∧
      ∃ z, (g.D.norm p).ν z = pts p ξ i ∧
        IsTransverseAt 𝓘(ℝ,ℂ) (fun q => t.map ((g.D.norm p).ν q)) z (g.D.S.input.Dpt i)) ∧
    ∀ z, let q := (g.D.norm p).ν z
         q.val ∈ g.D.reg → ∀ v : ℂ,
           S.form p η z v = g.tube.pt (t.map q) (g.u p q)
             (gwResidual ((g.D.norm p).surface.j z) (⇑(I.J.ac.endo (t.map q)))
               (⇑(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) (fun l => t.map ((g.D.norm p).ν l)) z))
               (fun a => g.D.S.lam.pullback t.param (g.D.base p) (fun i => (pts p ξ i).val)
                 (fun i => ⟨hx i, (pts p ξ i).property⟩) z (t.map q) a) v)

/-- Nonlinear residual equation and Fréchet/pointwise differentiability at `0`. -/
def EquationAt (F : ∀ p, S.X p → S.H p) (pts : ∀ p, S.X p → Fin I.r → g.D.C p)
    (radius : ℝ) (p : g.D.P) : Prop :=
  (∀ ξ ∈ S.dom radius p, S.ResidueAt pts p ξ (F p ξ)) ∧
  (∀ ξ, ξ ∉ S.dom radius p → F p ξ = 0) ∧
  HasFDerivAt (F p) (fderiv ℝ (F p) 0) 0 ∧
  (∀ ξ, ∀ z, ((g.D.norm p).ν z).val ∈ g.D.reg → ∀ v,
    HasDerivAt (fun s : ℝ => S.form p (F p (s • ξ)) z v)
      (S.form p (fderiv ℝ (F p) 0 ξ) z v) 0)

/-- Insertion formula for `pre` (`blendEarly = true`) and `forward` (`blendEarly = false`). -/
def Insert (p : g.D.P) (blendEarly : Bool) (ξ : S.X 0) (ζ : S.X p) : Prop :=
  S.coeff p ζ = S.coeff 0 ξ ∧
  (∀ i z, z ∈ disk 2 → g.coreField p (S.fld p ζ) i z = g.coreField 0 (S.fld 0 ξ) i z) ∧
  ∀ j, let a := p.1 j
       let n := S.fld 0 ξ (g.c.pair 0 j 0)
       let field := fun (b : Bool) (q : ℝ × ℝ) => S.fld 0 ξ (g.c.endPt 0 j b (plane q.1 q.2))
       let PT := fun (_ : ℝ) (x y : I.V) =>
         (g.tube.pt (g.tube.exp (g.node j) x) (g.tube.exp (g.node j) y)).toLinearMap
       (a = 0 → S.fld p ζ (g.c.pair p j 0) = n) ∧
       ∀ b (y : PlaneCoord), valid a (y 1) →
         let q := (y 1, y 0)
         S.fld p ζ (g.c.endPt p j b y) =
           if a = 0 then field b q
           else if blendEarly then
             pregluedBubbleField g.blend.χ (length a) (twist a) PT (g.old j b) (g.old j (!b))
               (field b) (field (!b)) n (g.flat p j b) q
           else
             let pushed := fun (d : Bool) (l : ℝ × ℝ) =>
               PT l.2 (g.old j d l) (g.flat p j d l) (field d l)
             glueBubble g.blend (length a) (twist a) (pushed b) (pushed (!b)) n q

/-- Return formula for `back : S.H p →L[ℝ] S.H 0`. -/
def Return (p : g.D.P) (h : S.H p) (h₀ : S.H 0) : Prop :=
  let f := S.form 0 h₀
  let e := S.form p h
  (∀ i z, z ∈ disk 2 → ∀ v u,
    let d := g.deriv 0 (g.c.patch 0 i) z
    let d' := g.deriv p (g.c.patch p i) z
    d u = Complex.I * d v →
      f (g.c.patch 0 i z) (d v) = e (g.c.patch p i z) ((d' v - Complex.I * d' u) / 2)) ∧
  ∀ j b (y : PlaneCoord), 0 ≤ y 1 → ∀ v,
    let a := p.1 j
    let d := g.deriv 0 (g.c.cyl 0 j b) y
    let d' := g.deriv p (g.c.cyl p j b) y
    let pt := g.tube.pt (g.u p (g.c.endPt p j b y)) (g.u 0 (g.c.endPt 0 j b y))
    f (g.c.cyl 0 j b y) (d v) =
      if a ≠ 0 ∧ 6 * length a < y 1 then 0 else
        let η := pt (e (g.c.cyl p j b y) (d' v))
        if a = 0 then η else g.cut.b (y 1 - 3 * length a) • η

end FiberSpaces

/-- Sub-card 1: existence of complete weighted Sobolev spaces with `SpacesAt` and `SobolevBound`. -/
def SpacesExist : Prop :=
  ∀ (I : Context) (g : G I), g.Good → ∃ S : FiberSpaces g, S.Good

/-- Sub-card 2: nonlinear residual, moving intersection points, small-ball domain, and derivatives. -/
def ResidualExist : Prop :=
  ∀ (I : Context) (g : G I) (S : FiberSpaces g), g.Good → S.Good →
    ∃ (F : ∀ p, S.X p → S.H p) (pts : ∀ p, S.X p → Fin I.r → g.D.C p) (radius : ℝ),
      0 < radius ∧ F 0 0 = 0 ∧
      (∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : S.X p, ‖ξ‖ ≤ r → ξ ∈ S.dom radius p) ∧
      ∀ᶠ p in 𝓝 (0 : g.D.P), S.EquationAt F pts radius p

/-- Sub-card 3: pregluing insertion `preRaw` (preserving `0`) and bounded linear `forward`. -/
def InsertExist : Prop :=
  ∀ (I : Context) (g : G I) (S : FiberSpaces g), g.Good → S.Good →
    ∃ (preRaw : ∀ p, S.X 0 → S.X p) (forward : ∀ p, S.X 0 →L[ℝ] S.X p),
      (∀ p, preRaw p 0 = 0) ∧
      ∀ᶠ p in 𝓝 (0 : g.D.P),
        (∀ ξ : S.X 0, S.Insert p true ξ (preRaw p ξ)) ∧
        (∀ ξ : S.X 0, S.Insert p false ξ (forward p ξ))

/-- Sub-card 4: bounded linear target pullback `back` satisfying `Return`. -/
def ReturnExist : Prop :=
  ∀ (I : Context) (g : G I) (S : FiberSpaces g), g.Good → S.Good →
    ∃ back : ∀ p, S.H p →L[ℝ] S.H 0,
      ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ h : S.H p, S.Return p h (back p h)

end ImplicitAtlas.Full.GW.AtlasFamilyFibres
