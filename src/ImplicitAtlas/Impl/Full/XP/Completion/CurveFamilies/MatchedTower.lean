import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.RealSource
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Formal

/-! Given any centre isomorphism to any second family, choose one
matching atlas on which every analytic arc in the second base admits
a compatible system of solutions at all finite orders. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
local notation "E" => BaseModel g n

theorem matched_tower (hg : stableRange g n) (F : CurveFamilyData g n) (b : F.B)
    (hne : (F.obj b).val.curve.nodes.Nonempty) (hks : KSInjective F b)
    (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val) :
    ∃ (D : WorkingCover F b) (Vn' : Set Q.B) (O' : Fin D.δ → Set Q.T)
      (X' Y' : Fin D.δ → Q.T → ℂ) (τ' : Fin D.δ → Q.B → ℂ),
        (IsOpen Vn') ∧
        (c ∈ Vn') ∧
        (∀ j, IsOpen (O' j)) ∧
        (∀ j, (Q.realise c (e.hom (D.q j))).val ∈ O' j) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X' j) (O' j)) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y' j) (O' j)) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ' j) Vn') ∧
        (∀ j, X' j (Q.realise c (e.hom (D.q j))).val = 0) ∧
        (∀ j, Y' j (Q.realise c (e.hom (D.q j))).val = 0) ∧
        (∀ j, τ' j c = 0) ∧
        (∀ j, ∀ z ∈ O' j, Q.F.proj z ∈ Vn') ∧
        (∀ j, ∀ z ∈ O' j, ‖X' j z‖ < D.δrPlus ∧ ‖Y' j z‖ < D.δrPlus) ∧
        (∀ j, ∀ z ∈ O' j, X' j z * Y' j z = τ' j (Q.F.proj z)) ∧
        (∀ j, ∀ z ∈ O' j, ∀ z' ∈ O' j, Q.F.proj z = Q.F.proj z' →
        X' j z = X' j z' → Y' j z = Y' j z' → z = z') ∧
        (∀ j, ∀ z ∈ O' j, (z ∉ Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        X' j z = 0 ∧ Y' j z = 0)) ∧
        (∀ j, ∀ a ∈ Vn', ∀ x y : ℂ, ‖x‖ < D.δrPlus → ‖y‖ < D.δrPlus → x * y = τ' j a →
        ∃ z ∈ O' j, Q.F.proj z = a ∧ X' j z = x ∧ Y' j z = y) ∧
        (∀ j, ∀ x : (F.obj b).val.curve.C,
        ((F.realise b x).val ∈ D.Oplus j ↔ (Q.realise c (e.hom x)).val ∈ O' j)) ∧
        (∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ D.Oplus j →
        D.X j (F.realise b x).val = X' j (Q.realise c (e.hom x)).val ∧
        D.Y j (F.realise b x).val = Y' j (Q.realise c (e.hom x)).val) ∧
        (∀ j j', j ≠ j' → ∀ a ∈ Vn', ∀ z ∈ O' j, Q.F.proj z = a →
        ∀ z' ∈ O' j', Q.F.proj z' = a → z ≠ z') ∧
        (∀ j k, Q.F.mark k c ∉ O' j) ∧
        ∃ (V' : Set Q.B) (W' : Fin D.m → Set Q.T) (φ' : Fin D.m → Q.T → ℂ)
          (ψ' : Fin D.m → ℂ → Q.B → Q.T), IsOpen V' ∧ c ∈ V' ∧
          (∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
            ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
            ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
              (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
            (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
              ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
            (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) ∧
          (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
            (F.realise b x).val = D.ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) ∧
          (∀ k : Fin n, ∃ i, (∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) ∧
            (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
            ∀ j, j ≠ i → (∀ t ∈ D.V, F.F.mark k t ∉ D.W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) ∧
          ∀ γ : ℂ → BaseModel g n, AnalyticAt ℂ γ 0 → γ 0 = 0 →
            ∃ (a : ℕ → ℂ → BaseModel g n) (U : ℕ → Fin D.m → ℂ × ℂ → ℂ)
              (A B : ℕ → Fin D.δ → ℂ × ℂ → ℂ) (x : ℕ → Sol D),
              (a 0 = 0 ∧ U 0 = (fun _ p => p.1) ∧ A 0 = 0 ∧ B 0 = 0) ∧
              ∀ d, stage D (arc D Q c ψ' γ) φ' (a d) (U d) X' Y' (A d) (B d)
              (fun j t => τ' j (coord Q c (γ t))) (d+1) ∧ D.Adm (x d) ∧
                D.Solves (x d) (data D (arc D Q c ψ' γ) φ' (a d) (U d) X' Y' (A d) (B d)
              (fun j t => τ' j (coord Q c (γ t))) (d+1)) ∧
                a (d+1) = baseStep D (a d) (d+1) (x d) ∧ U (d+1) = discStep D (U d) (d+1) (x d) ∧
                A (d+1) = axisStep D (A d) (d+1) (x d).u ∧ B (d+1) = axisStep D (B d) (d+1) (x d).uy := by
  obtain ⟨D,U,O,X,Y,τ,hU,hc,hO,hp,hX,hY,hτ,hX0,hY0,h0,hpr,hbound,hprod,hinj,hns,
    hsurj,hmatch,hcoord,hdisj,hm,V',W',φ',ψ',hV',hcV',hW',hψ,hmarks⟩ :=
    Smoothing.paired hg F b hne Q c e
  refine ⟨D,U,O,X,Y,τ,hU,hc,hO,hp,hX,hY,hτ,hX0,hY0,h0,hpr,hbound,hprod,hinj,hns,
    hsurj,hmatch,hcoord,hdisj,hm,V',W',φ',ψ',hV',hcV',hW',hψ,hmarks,?_⟩
  intro γ hγ hγ0
  have hp' := arc_source D Q c e hO hX hY hmatch hcoord hV' hcV' hW' hψ γ hγ hγ0
  have hτ' := analyticAt_τ'_component Q c hU hc hτ
  refine tower D _ _ X Y (fun j t => τ j (coord Q c (γ t))) hg hks hp' ?_ ?_
  · intro j
    have h : AnalyticAt ℂ (τ j ∘ coord Q c) (γ 0) := by rw [hγ0];exact hτ' j
    exact h.comp (f := γ) hγ
  intro j
  simp only [hγ0,coord_zero,h0]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
