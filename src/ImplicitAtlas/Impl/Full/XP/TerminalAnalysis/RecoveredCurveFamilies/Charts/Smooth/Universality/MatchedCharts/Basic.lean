import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.MatchedCharts.LocalPair.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.MatchedCharts.FiniteCover.Basic

/-!
# Finitely many matched product charts over the compact central fibre (assembly)

This is the assembly step of the cover / transition part of Kodaira–Spencer completeness
(UNIV-EXIST).  Pardon, Appendix B.1.3.

* `existsMatchedPair` (`MatchedCharts/LocalPair/Basic.lean`): at every point `x` of the
  (smooth, nodal-free) central fibre `(F.obj b).val.curve`, the adapted product chart of radius one
  at `x` (UNIV-PCH, `exists_product_chart`) and the one at `e x` for the isomorphic central fibre
  of `Q` are glued through the single-variable biholomorphic coordinate change `h` of the central
  coordinates (`centralCoordinateChange`), rescaled to the unit disc; the two charts then have
  matched central coordinates and the marks different from `x` stay outside both chart domains.
* `finiteMatchedCharts` (`MatchedCharts/FiniteCover/Basic.lean`): the central fibre
  `F.F.proj ⁻¹' {b}` is compact (the projection is proper), so the radius `1/2` discs of these
  matched charts admit a finite subcover; the finitely many centres are enlarged by all the
  marked points, and the base domains are intersected into common open neighbourhoods `V ∋ b`,
  `V' ∋ c`.

The two statements compose verbatim; nothing new is proved here.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

/-- Finitely many matched unit product charts of `F` and `Q` over common base neighbourhoods of
`b` and `c`, whose radius `1/2` discs cover the central fibre, with matched central coordinates. -/
theorem exists_matched_charts :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∃ (m : ℕ) (V : Set F.B) (V' : Set Q.B) (W : Fin m → Set F.T) (W' : Fin m → Set Q.T)
      (φ : Fin m → F.T → ℂ) (φ' : Fin m → Q.T → ℂ)
      (ψ : Fin m → ℂ → F.B → F.T) (ψ' : Fin m → ℂ → Q.B → Q.T),
    IsOpen V ∧ b ∈ V ∧ IsOpen V' ∧ c ∈ V' ∧
    (∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
        ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
      (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)) ∧
    (∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
        ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
      (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) ∧
    (∀ y : F.T, F.F.proj y = b → ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) ∧
    (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
      (F.realise b x).val = ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) ∧
    (∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧ (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
      ∀ j, j ≠ i → (∀ t ∈ V, F.F.mark k t ∉ W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) :=
  fun g n hst F b hb Q c e =>
    finiteMatchedCharts g n hst F b hb Q c e (existsMatchedPair g n hst F b hb Q c e)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

end
