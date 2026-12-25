import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.NodeCharts.Enumeration.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.NodeCharts.Finite.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.NodeCharts.Matching.Basic

/-!
# Matched node charts for two families with isomorphic central fibres

The nodes of the central fibre are enumerated, matched local node charts are chosen at each node
inside prescribed neighbourhoods, and finitely many of them are shrunk to common base
neighbourhoods and a common radius.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

/-- Matched node charts at all nodes of the central fibre. -/
theorem exists_node_charts :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes.Nonempty →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      ∃ (δ : ℕ) (q : Fin δ → (F.obj b).val.curve.C)
        (Vn : Set F.B) (Vn' : Set Q.B) (δr : ℝ)
        (O : Fin δ → Set F.T) (O' : Fin δ → Set Q.T)
        (X Y : Fin δ → F.T → ℂ) (X' Y' : Fin δ → Q.T → ℂ)
        (τ : Fin δ → F.B → ℂ) (τ' : Fin δ → Q.B → ℂ)
        (Z : Fin δ → F.B → ℂ → ℂ → F.T),
      (Function.Injective q) ∧
        (∀ j, q j ∈ (F.obj b).val.curve.nodes) ∧
        (∀ x, x ∈ (F.obj b).val.curve.nodes → ∃ j, q j = x) ∧
        (δ ≤ 3 * g + n - 3) ∧
        (IsOpen Vn) ∧
        (b ∈ Vn) ∧
        (0 < δr) ∧
        (∀ j, IsOpen (O j)) ∧
        (∀ j, (F.realise b (q j)).val ∈ O j) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X j) (O j)) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y j) (O j)) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ j) Vn) ∧
        (∀ j, X j (F.realise b (q j)).val = 0) ∧
        (∀ j, Y j (F.realise b (q j)).val = 0) ∧
        (∀ j, τ j b = 0) ∧
        (∀ j, ∀ z ∈ O j, F.F.proj z ∈ Vn) ∧
        (∀ j, ∀ z ∈ O j, ‖X j z‖ < δr ∧ ‖Y j z‖ < δr) ∧
        (∀ j, ∀ z ∈ O j, X j z * Y j z = τ j (F.F.proj z)) ∧
        (∀ j, ∀ z ∈ O j, ∀ z' ∈ O j, F.F.proj z = F.F.proj z' →
        X j z = X j z' → Y j z = Y j z' → z = z') ∧
        (∀ j, ∀ z ∈ O j, (z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        X j z = 0 ∧ Y j z = 0)) ∧
        (∀ j, ∀ a ∈ Vn, ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ j a →
        ∃ z ∈ O j, F.F.proj z = a ∧ X j z = x ∧ Y j z = y) ∧
        (∀ j, ∀ a ∈ Vn, ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ j a →
        Z j a x y ∈ O j ∧ F.F.proj (Z j a x y) = a ∧
          X j (Z j a x y) = x ∧ Y j (Z j a x y) = y) ∧
        (∀ j, ContMDiffOn ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
          𝓘(ℂ, TotalModel g n) ω
          (fun p : (F.B × ℂ) × ℂ => Z j p.1.1 p.1.2 p.2)
          {p | p.1.1 ∈ Vn ∧ ‖p.1.2‖ < δr ∧ ‖p.2‖ < δr ∧ p.1.2 * p.2 = τ j p.1.1}) ∧
        (∀ j j', j ≠ j' → ∀ a ∈ Vn, ∀ z ∈ O j, F.F.proj z = a →
        ∀ z' ∈ O j', F.F.proj z' = a → z ≠ z') ∧
        (IsOpen Vn') ∧
        (c ∈ Vn') ∧
        (∀ j, IsOpen (O' j)) ∧
        (∀ j, (Q.realise c (e.hom (q j))).val ∈ O' j) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X' j) (O' j)) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y' j) (O' j)) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ' j) Vn') ∧
        (∀ j, X' j (Q.realise c (e.hom (q j))).val = 0) ∧
        (∀ j, Y' j (Q.realise c (e.hom (q j))).val = 0) ∧
        (∀ j, τ' j c = 0) ∧
        (∀ j, ∀ z ∈ O' j, Q.F.proj z ∈ Vn') ∧
        (∀ j, ∀ z ∈ O' j, ‖X' j z‖ < δr ∧ ‖Y' j z‖ < δr) ∧
        (∀ j, ∀ z ∈ O' j, X' j z * Y' j z = τ' j (Q.F.proj z)) ∧
        (∀ j, ∀ z ∈ O' j, ∀ z' ∈ O' j, Q.F.proj z = Q.F.proj z' →
        X' j z = X' j z' → Y' j z = Y' j z' → z = z') ∧
        (∀ j, ∀ z ∈ O' j, (z ∉ Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        X' j z = 0 ∧ Y' j z = 0)) ∧
        (∀ j, ∀ a ∈ Vn', ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ' j a →
        ∃ z ∈ O' j, Q.F.proj z = a ∧ X' j z = x ∧ Y' j z = y) ∧
        (∀ j, ∀ x : (F.obj b).val.curve.C,
        ((F.realise b x).val ∈ O j ↔ (Q.realise c (e.hom x)).val ∈ O' j)) ∧
        (∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ O j →
        X j (F.realise b x).val = X' j (Q.realise c (e.hom x)).val ∧
        Y j (F.realise b x).val = Y' j (Q.realise c (e.hom x)).val) ∧
        (∀ j j', j ≠ j' → ∀ a ∈ Vn', ∀ z ∈ O' j, Q.F.proj z = a →
        ∀ z' ∈ O' j', Q.F.proj z' = a → z ≠ z') ∧
        (∀ x : (F.obj b).val.curve.C,
          (F.realise b x).val ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
          ∃ j, (F.realise b x).val ∈ O j) ∧
        (∀ j k, F.F.mark k b ∉ O j) ∧
        (∀ j k, Q.F.mark k c ∉ O' j) := by
  intro g n hg F b hne Q c e
  obtain ⟨δ, q, hinj, hmem, hsurj, hδ, hiff⟩ := node_enumeration g n hg F b hne
  obtain ⟨Vn, Vn', δr, O, O', X, Y, X', Y', τ, τ', Z, h⟩ :=
    finite_matched_node_charts g n hg F b Q c e δ q hinj hmem hsurj hδ hiff
      (fun j W W' hW hW' hq hq' =>
        exists_matched_local_node g n hg F b Q c e (q j) (hmem j) W W' hW hW' hq hq')
  exact ⟨δ, q, Vn, Vn', δr, O, O', X, Y, X', Y', τ, τ', Z, h⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
