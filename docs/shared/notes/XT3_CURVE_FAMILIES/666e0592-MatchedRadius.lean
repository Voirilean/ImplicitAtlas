import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Contraction

/-! One system of paired charts and one common positive scale
for the formal solutions in all unit directions. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
open Higher Buffer

set_option maxHeartbeats 900000 in
theorem matched_radius (hg : stableRange g n) (F : CurveFamilyData g n) (b : F.B)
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
          joint (outer (outer D)) (Ψ' Q c ψ') φ' X' Y' ∧
          ∃ r : ℝ, 0 < r ∧ ∃ x, bounded (outer D) x r ∧
            ∀ v, formal (outer D) (along (outer D) (Ψ' Q c ψ') r v) φ' X' Y'
              (parameter (outer D) (fun j => τ' j ∘ coord Q c) r v) (x v) := by
  obtain ⟨D,U,O,X,Y,τ,hU,hc,hO,hp,hX,hY,hτ,hX0,hY0,h0,hpr,hbound,hprod,hinj,hns,
    hsurj,hmatch,hcoord,hdisj,hm,V',W',φ',ψ',hV',hcV',hW',hψ,hmarks⟩ :=
    Smoothing.paired hg F b hne Q c e
  refine ⟨D,U,O,X,Y,τ,hU,hc,hO,hp,hX,hY,hτ,hX0,hY0,h0,hpr,hbound,hprod,hinj,hns,
    hsurj,hmatch,hcoord,hdisj,hm,V',W',φ',ψ',hV',hcV',hW',hψ,hmarks,?_⟩
  have hj := source_joint (outer (outer D)) Q c e hO hX hY hmatch hcoord hV' hcV' hW' hψ
  refine ⟨hj,common_radius D _ _ X Y (fun j => τ j ∘ coord Q c) hg hks hj ?_
    (analyticAt_τ'_component Q c hU hc hτ) ?_⟩
  · intro r v
    exact arc_source (outer D) Q c e hO hX hY hmatch hcoord hV' hcV' hW' hψ
      (line r v) (line_an _ _ _) (by simp [line])
  intro j
  simp only [Function.comp_apply,coord_zero,h0]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
