import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Linear.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Nonlinear.Basic

/-!
# Solving the nonlinear Cousin problem on matched unit-product charts: existence of `(f, uᵢ)`

Thin assembly of the two sibling cards (no new mathematics is proved here):

* `linear_cousin` (COUSIN-LINEAR, `Cousin.Linear.Basic`): on the shrunken discs `|z| < r` with
  `3/4 ≤ r < 1`, the linearised operator `KS + δ` (Kodaira–Spencer map plus Čech coboundary) is a
  bounded isomorphism: every bounded cocycle `θ` splits as `KS v + δ w` with `‖v‖, ‖w‖ ≤ C ‖θ‖,
  and `KS v + δ w = 0` forces `v = 0`, `w = 0`.
* `nonlinear_cousin` (COUSIN-NONLINEAR, `Cousin.Nonlinear.Basic`): from exactly that linear statement,
  supplied as the hypothesis `hlin`, the nonlinear Cousin problem on the matched charts has a solution
  `(U, f, u)` near `c`.

The only step performed here is to feed `linear_cousin` into `hlin`.  The mark hypothesis of
`linear_cousin` is the `F`-side projection of the two-sided mark hypothesis of the goal: from
`∀ t ∈ V, ψ i 0 t = F.F.mark k t` and `∀ j ≠ i, ∀ t ∈ V, F.F.mark k t ∉ W j` (the second conjunct
paired with the `Q`-side one) one keeps precisely those two `F`-side components.

Paper alignment: this is the coordinate form, on the matched unit-product charts, of the
Kodaira–Spencer completeness theorem (Kodaira–Spencer, Acta Math. 100 (1958) 281–294; statement in
Manetti, *Deformations of complex manifolds*, Thm. I.50; Deligne–Mumford 1969 §1 Lem. (1.3), (1.4)).
It is not stronger than the classical theorem. -/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

/-- Solution of the nonlinear Cousin problem on the matched unit-product charts: an open neighbourhood `U ∋ c`,
a holomorphic base change `f : U → F.B` with `f c = b`, and holomorphic corrections `u i` on the discs
`|z| < 3/4` with `u i z c = z`, preserving the marked points and every overlap relation of the `Q`-charts. -/
theorem exists_cousin_solution :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
    (h1 : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (g n : ℕ), stableRange g n →
      Module.finrank ℂ (diffSpace M 1 0) = g →
      ∀ (s : Fin n → M), Function.Injective s →
      ∀ (ι : Type) [Finite ι] (U : ι → Set M), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      let Cocycle : (ι → ι → M → ℂ) → Prop := fun θ =>
        (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝 (chartAt ℂ p p), θ i j ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
          (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
        (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)
      ∃ κ : Fin (3*g+n-3) → ι → ι → M → ℂ, (∀ a, Cocycle (κ a)) ∧
        ∀ θ, Cocycle θ → ∃ (t : Fin (3*g+n-3) → ℂ) (w : ι → M → ℂ),
          (∀ i, ((∀ p ∈ (U i), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝 (chartAt ℂ p p), w i ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
          (∀ k, s k ∈ (U i) → w i (s k) = 0))) ∧
          ∀ i j, ∀ x ∈ U i ∩ U j, θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x)) →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∀ (m : ℕ) (V : Set F.B) (V' : Set Q.B) (W : Fin m → Set F.T) (W' : Fin m → Set Q.T)
      (φ : Fin m → F.T → ℂ) (φ' : Fin m → Q.T → ℂ)
      (ψ : Fin m → ℂ → F.B → F.T) (ψ' : Fin m → ℂ → Q.B → Q.T),
    IsOpen V → b ∈ V → IsOpen V' → c ∈ V' →
    (∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
        ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
      (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)) →
    (∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
        ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
      (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) →
    (∀ y : F.T, F.F.proj y = b → ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) →
    (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
      (F.realise b x).val = ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) →
    (∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧ (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
      ∀ j, j ≠ i → (∀ t ∈ V, F.F.mark k t ∉ W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) →
    ∃ (U : Set Q.B) (f : Q.B → F.B) (u : Fin m → ℂ → Q.B → ℂ),
      IsOpen U ∧
      c ∈ U ∧
      U ⊆ V' ∧
      f c = b ∧
      Set.MapsTo f U V ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f U ∧
      (∀ i, ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
        (fun p : ℂ × Q.B => u i p.1 p.2) (Metric.ball (0 : ℂ) (3/4) ×ˢ U)) ∧
      (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), ∀ t ∈ U, u i z t ∈ Metric.ball (0 : ℂ) 1) ∧
      (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), u i z c = z) ∧
      (∀ (k : Fin n) (i : Fin m), (∀ t ∈ V, ψ i 0 t = F.F.mark k t) →
        (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) → ∀ t ∈ U, u i 0 t = 0) ∧
      (∀ i j, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), ∀ z' ∈ Metric.ball (0 : ℂ) (3/4), ∀ t ∈ U,
        ψ' i z t = ψ' j z' t → ψ i (u i z t) (f t) = ψ j (u j z' t) (f t)) := by
  intro g n hst F b hb hks h1 Q c e m V V' W W' φ φ' ψ ψ' hV hbV hV' hcV' hW hW' hcov hreal hmarks
  have hmk : ∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧
      ∀ j, j ≠ i → ∀ t ∈ V, F.F.mark k t ∉ W j := by
    intro k
    obtain ⟨i, hi, -, hj⟩ := hmarks k
    exact ⟨i, hi, fun j hj' => (hj j hj').1⟩
  exact nonlinear_cousin g n hst F b hb hks h1 Q c e m V V' W W' φ φ' ψ ψ' hV hbV hV' hcV' hW hW'
    hcov hreal hmarks (linear_cousin g n hst F b hb hks h1 m V W φ ψ hV hbV hW hcov hmk)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
