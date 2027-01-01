import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.PointwiseFormula

/-!
# Pointwise Difference Formula for `diffForm w p ξ ζ - w.form p ((w.f p).D ζ)` (`PointwiseDiff`)

Identifies `g.neckForm p (w.form p ((w.f p).D ζ)) j b` with `g.neckForm p (diffForm w p 0 ζ) j b`
on `{y | valid (p.1 j) (y 1)}` and expresses the neck difference
`g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j b y (a, i)`
explicitly via `dnform2SubZero`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set Filter
open scoped Topology BigOperators

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip

variable {I : Context}

/-- Explicit 6-term difference `dnform2 (v, dv) - dnform2 (0, 0)`. -/
def dnform2SubZero (g : G I) (j : Fin g.D.N) (c : ℝ) (i : G.UnitFrame (I := I))
    (x : I.V) (v w : I.R) (dx₁ dx₂ : I.V) (dv₁ dv₂ dw₁ dw₂ : I.R) : ℝ :=
  (∑ α, ∑ γ, (d2 (coeffU g j i α) (x, v) γ - d2 (coeffU g j i α) (x, 0) γ) * w γ * g.nodeFrame j dx₁ α) +
  (∑ β, ∑ γ, d2 (coeffV g j i β) (x, v) γ * w γ * dv₁ β) +
  (∑ α, ∑ γ, (d2 (coeffU' g j c i α) (x, v) γ - d2 (coeffU' g j c i α) (x, 0) γ) * w γ * g.nodeFrame j dx₂ α) +
  (∑ β, ∑ γ, d2 (coeffV' g j c i β) (x, v) γ * w γ * dv₂ β) +
  (∑ β, (coeffV g j i β (x, v) - coeffV g j i β (x, 0)) * dw₁ β) +
  (∑ β, (coeffV' g j c i β (x, v) - coeffV' g j c i β (x, 0)) * dw₂ β)

lemma dnform2_sub_zero (g : G I) (j : Fin g.D.N) (c : ℝ) (i : G.UnitFrame (I := I))
    (x : I.V) (v w : I.R) (dx₁ dx₂ : I.V) (dv₁ dv₂ dw₁ dw₂ : I.R) :
    dnform2 g j c i x v w dx₁ dx₂ dv₁ dv₂ dw₁ dw₂ -
      dnform2 g j c i x 0 w dx₁ dx₂ 0 0 dw₁ dw₂ =
    dnform2SubZero g j c i x v w dx₁ dx₂ dv₁ dv₂ dw₁ dw₂ := by
  unfold dnform2 dnform2SubZero
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have h1 :
      (∑ α, ∑ γ, d2 (coeffU g j i α) (x, v) γ * w γ * g.nodeFrame j dx₁ α) -
      (∑ α, ∑ γ, d2 (coeffU g j i α) (x, 0) γ * w γ * g.nodeFrame j dx₁ α) =
      ∑ α, ∑ γ, (d2 (coeffU g j i α) (x, v) γ - d2 (coeffU g j i α) (x, 0) γ) * w γ * g.nodeFrame j dx₁ α := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => by ring
  have h3 :
      (∑ α, ∑ γ, d2 (coeffU' g j c i α) (x, v) γ * w γ * g.nodeFrame j dx₂ α) -
      (∑ α, ∑ γ, d2 (coeffU' g j c i α) (x, 0) γ * w γ * g.nodeFrame j dx₂ α) =
      ∑ α, ∑ γ, (d2 (coeffU' g j c i α) (x, v) γ - d2 (coeffU' g j c i α) (x, 0) γ) * w γ * g.nodeFrame j dx₂ α := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => by ring
  have h5 :
      (∑ β, coeffV g j i β (x, v) * dw₁ β) -
      (∑ β, coeffV g j i β (x, 0) * dw₁ β) =
      ∑ β, (coeffV g j i β (x, v) - coeffV g j i β (x, 0)) * dw₁ β := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => by ring
  have h6 :
      (∑ β, coeffV' g j c i β (x, v) * dw₂ β) -
      (∑ β, coeffV' g j c i β (x, 0) * dw₂ β) =
      ∑ β, (coeffV' g j c i β (x, v) - coeffV' g j c i β (x, 0)) * dw₂ β := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => by ring
  linarith

lemma neckForm_sub {g : G I} (p : g.D.P) (F₁ F₂ : g.Form p) (j : Fin g.D.N) (b : Bool)
    (y : PlaneCoord) (l : Fin 2 × G.UnitFrame (I := I)) :
    g.neckForm p (fun z v => F₁ z v - F₂ z v) j b y l =
      g.neckForm p F₁ j b y l - g.neckForm p F₂ j b y l := by
  simp only [G.neckForm, G.anchored, _root_.map_sub, Pi.sub_apply]

lemma neckField_zero {g : G I} {w : W g} (p : g.D.P) (j : Fin g.D.N) (b : Bool) :
    g.neckField p (w.fld p (0 : (w.f p).X)) j b = 0 := by
  funext y
  simp only [G.neckField, G.anchored, _root_.map_zero, Pi.zero_apply]

/-- On `{y | valid (p.1 j) (y 1)}`, `diffForm w p 0 ζ` agrees with `w.form p ((w.f p).D ζ)`. -/
lemma neckForm_diffForm_zero_eq_D {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (heq : w.EquationAt p) (ζ : (w.f p).X) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hval : valid (p.1 j) (y 1)) :
    g.neckForm p (diffForm w p 0 ζ) j b y = g.neckForm p (w.form p ((w.f p).D ζ)) j b y := by
  have hwide : y ∈ wide (p.1 j) := valid_mem_wide_pf hval
  have hreg : ((g.D.norm p).ν (g.c.cyl p j b y)).val ∈ g.D.reg :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hwide).2.1
  funext ⟨a, i⟩
  unfold G.neckForm G.anchored diffForm
  simp only [zero_add, (heq.2.2.2 ζ (g.c.cyl p j b y) hreg _).deriv]

/-- Pointwise formula for `g.neckForm p (diffForm w p ξ ζ - w.form p ((w.f p).D ζ)) j b` on `valid`. -/
lemma neckForm_diff_sub_D_eq {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (heq : w.EquationAt p)
    {ξ ζ : (w.f p).X}
    (hdom_ξ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ξ + t • ζ ∈ w.dom p)
    (hdom_0 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (0 : (w.f p).X) + t • ζ ∈ w.dom p)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    {y : PlaneCoord} (hval : valid (p.1 j) (y 1))
    (a : Fin 2) (i : G.UnitFrame (I := I)) :
    g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j b y (a, i) =
      dnform2SubZero g j (cst a) i
        (flatPlane g p j b y) (g.neckField p (w.fld p ξ) j b y) (g.neckField p (w.fld p ζ) j b y)
        (fderiv ℝ (flatPlane g p j b) y (planeDir a))
        (fderiv ℝ (flatPlane g p j b) y (planeDir (1 - a)))
        (fderiv ℝ (g.neckField p (w.fld p ξ) j b) y (planeDir a))
        (fderiv ℝ (g.neckField p (w.fld p ξ) j b) y (planeDir (1 - a)))
        (fderiv ℝ (g.neckField p (w.fld p ζ) j b) y (planeDir a))
        (fderiv ℝ (g.neckField p (w.fld p ζ) j b) y (planeDir (1 - a))) := by
  rw [neckForm_sub, ← congrFun (neckForm_diffForm_zero_eq_D hg hp heq ζ j b hval) (a, i)]
  rw [neckForm_diffForm_eq hg hp hsp heq hdom_ξ j b hb hval a i,
      neckForm_diffForm_eq hg hp hsp heq hdom_0 j b hb hval a i]
  have hf0 : g.neckField p (w.fld p (0 : (w.f p).X)) j b = 0 := neckField_zero p j b
  have hfd0 : ∀ e : PlaneCoord, fderiv ℝ (0 : PlaneCoord → I.R) y e = 0 := fun e => by
    change fderiv ℝ (fun _ : PlaneCoord => (0 : I.R)) y e = 0
    simp [fderiv_const]
  rw [hf0, Pi.zero_apply, hfd0, hfd0]
  exact dnform2_sub_zero g j (cst a) i _ _ _ _ _ _ _ _ _

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip
