import ImplicitAtlas.Specs.Full.GW.AtlasFamilyTwoPaths

/-!
Pardon, Appendix B, (B.6.2), (B.7.7)–(B.7.12), Lemmas B.7.2–4.
All comparisons below take place on the open cylinder. The norm relations
still integrate over a full period, with the original boundary convention.
-/
noncomputable section
open scoped ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open AN EL Filter Topology Set
namespace ImplicitAtlas.Full.GW.AtlasFamilyNeck

variable {I : Context} {g : G I}

abbrev Row (I : Context) := Fin 2 × Fin (Module.finrank ℝ I.V)
abbrev Values (I : Context) := Row I → ℝ
abbrev Mat (I : Context) := I.R →L[ℝ] Values I
abbrev Coeff (I : Context) := (I.V × (PlaneCoord →L[ℝ] I.V)) → Mat I

def interior (a : ℂ) : Set PlaneCoord :=
  {y | 0 < y 1 ∧ (a = 0 ∨ y 1 < 6 * length a)}

def position (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) :=
  g.flat p j b (y 1, y 0)

/-- The fixed symbol in the node frame, with the period-one t coordinate. -/
def symbol (g : G I) (j : Fin g.D.N) (L : PlaneCoord →L[ℝ] I.R) : Values I :=
  fun i =>
    let v := if i.1 = 0 then (-(2 * Real.pi)) • planeDir 1
      else (2 * Real.pi)⁻¹ • planeDir 0
    ((1/2 : ℝ) • (L (planeDir i.1) +
      g.nodeFrame j (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm (L v))))) i.2

/-- The lower-order coefficient depends on the 1-jet of the preglued map.
Only a neighbourhood of the constant map is needed for derivative estimates. -/
def Formula (w : W g) (R : Fin g.D.N → Coeff I) : Prop :=
  (∀ j, R j 0 = 0 ∧ ∃ U ∈ 𝓝 (0 : I.V × (PlaneCoord →L[ℝ] I.V)),
    ContDiffOn ℝ ∞ (R j) U) ∧
  ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (ξ : (w.f p).X) j b, ∀ y ∈ interior (p.1 j),
    let f := g.neckField p (w.fld p ξ) j b
    let x := position g p j b
    DifferentiableAt ℝ f y ∧
    g.neckForm p (w.form p ((w.f p).D ξ)) j b y =
      symbol g j (fderiv ℝ f y) + R j (x y, fderiv ℝ x y) (f y)

def TransportBound (w : W g) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ‖w.back p‖ ≤ C ∧ ‖w.forward p‖ ≤ C

def Linearization : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ → TransportBound w →
      ∃ R, Formula w R

/-- Each branch supplies a decaying coefficient of the full field and a
cutoff derivative acting only on the difference from the node value. -/
def Bounds (I : Context) (k : ℕ) (C : ℝ) (a : ℂ)
    (M K : Bool → PlaneCoord → Mat I) : Prop :=
  ∀ b, ContDiffOn ℝ ∞ (M b) (interior a) ∧ ContDiffOn ℝ ∞ (K b) (interior a) ∧
    ∀ y ∈ interior a, ∀ l : ℕ, l ≤ k →
      (y 1 < length a - 1 → iteratedFDeriv ℝ l (M b) y = 0) ∧
      ‖iteratedFDeriv ℝ l (M b) y‖ ≤ C * Real.exp (-y 1) ∧
      (y 1 ∉ Icc (4 * length a - 1) (4 * length a) → iteratedFDeriv ℝ l (K b) y = 0) ∧
      ‖iteratedFDeriv ℝ l (K b) y‖ ≤ C

def expansion (a : ℂ) (M K : Bool → PlaneCoord → Mat I)
    (f : Bool → PlaneCoord → I.R) (v : I.R) (y : PlaneCoord) : Values I :=
  let term := fun b z => M b z (f b z) + K b z (f b z - v)
  term true y - term false (seam a y)

/-- Matrix identity, with the minus sign of the seam pullback on forms.
The matrices must work for every pair satisfying the right-inverse equation. -/
def Commutator : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ → TransportBound w →
    ∀ R, Formula w R →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ j, p.1 j ≠ 0 →
      ∃ M K, Bounds I (g.D.k - 1) C (p.1 j) M K ∧
      ∀ (ξ : (w.f 0).X) (η : (w.f p).H), (w.f 0).D ξ = w.back p η →
        ∀ y ∈ interior (p.1 j),
          g.neckForm p (w.form p ((w.f p).D (w.forward p ξ) - η)) j true y =
          expansion (p.1 j) M K (g.neckField 0 (w.fld 0 ξ) j)
            (g.nodeFrame j (w.fld 0 ξ (g.c.pair 0 j 0))) y

/-- Weighted multiplication and reflection on one neck, no operators on
the curve, no inverse, no assumption on how the other nodes degenerate. -/
def Multipliers : Prop :=
  ∀ (I : Context) (g : G I), g.Good →
    ∀ C : ℝ, 0 < C → ∀ τ : ℝ, 0 < τ →
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ j, p.1 j ≠ 0 →
      ∀ M K, Bounds I (g.D.k - 1) C (p.1 j) M K →
      ∀ (f : Bool → PlaneCoord → I.R) (v : I.R) (h : Bool → PlaneCoord → Values I) (r t : ℝ),
        CylSq true g.D.k g.D.δ 0 f v r →
        CylSq false (g.D.k - 1) g.D.δ (p.1 j) h 0 t →
        (∀ y ∈ interior (p.1 j), h true y = expansion (p.1 j) M K f v y) →
        t ≤ τ * r

end ImplicitAtlas.Full.GW.AtlasFamilyNeck
end
