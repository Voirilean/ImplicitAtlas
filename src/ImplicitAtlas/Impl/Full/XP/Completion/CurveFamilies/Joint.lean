import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.RealSource

/-! Joint analyticity of the source transitions in the base model,
as opposed to the restriction of each transition to a single line. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

def joint {W : Type*} (P : Fin D.m → ℂ × BaseModel g n → W) (φ : Fin D.m → W → ℂ)
    (X Y : Fin D.δ → W → ℂ) :=
  (∀ i j, ∀ z ∈ D.Ov i j,
    AnalyticAt ℂ (φ j ∘ P i) (z,0) ∧ φ j (P i (z,0)) = D.G i j z) ∧
  (∀ i j, ∀ z ∈ D.Dom i j,
    AnalyticAt ℂ (X j ∘ P i) (z,0) ∧ X j (P i (z,0)) = D.Xb i j z ∧
    AnalyticAt ℂ (Y j ∘ P i) (z,0) ∧ Y j (P i (z,0)) = D.Yb i j z)

theorem source_joint (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val)
    {O : Fin D.δ → Set Q.T} {X Y : Fin D.δ → Q.T → ℂ}
    (hO : ∀ j, IsOpen (O j))
    (hX : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X j) (O j))
    (hY : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y j) (O j))
    (hmatch : ∀ j, ∀ x : (F.obj b).val.curve.C,
      ((F.realise b x).val ∈ D.Oplus j ↔ (Q.realise c (e.hom x)).val ∈ O j))
    (hcoord : ∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ D.Oplus j →
      D.X j (F.realise b x).val = X j (Q.realise c (e.hom x)).val ∧
      D.Y j (F.realise b x).val = Y j (Q.realise c (e.hom x)).val)
    {V' : Set Q.B} {W' : Fin D.m → Set Q.T} {φ' : Fin D.m → Q.T → ℂ}
    {ψ' : Fin D.m → ℂ → Q.B → Q.T} (hV' : IsOpen V') (hcV' : c ∈ V')
    (hW' : ∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
        ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
      (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y))
    (hψ : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
      (F.realise b x).val = D.ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) :
    joint D (Ψ' Q c ψ') φ' X Y := by
  have hn : ∀ i j, ∀ z ∈ D.Dom i j, ψ' i z c ∈ O j ∧
      X j (ψ' i z c) = D.Xb i j z ∧ Y j (ψ' i z c) = D.Yb i j z := by
    intro i j z hz
    have hz1 := D.ball_sub hz.1
    obtain ⟨x,hx⟩ := exists_realise _ (D.psi_mem i hz1).2.1
    have hxo : (F.realise b x).val ∈ D.Oplus j := by rw [hx];exact D.O_subset _ hz.2
    have h1 := (hmatch j x).mp hxo
    have h2 := hcoord j x hxo
    rw [hψ i z hz1 x hx] at h1 h2
    rw [hx] at h2
    exact ⟨h1,h2.1.symm,h2.2.symm⟩
  constructor
  · intro i j z hz
    have hz1 := D.ball_sub hz.1
    obtain ⟨h1,h2⟩ := matched_forward D (Q := Q) (e := e) hV' hcV' hW' hψ hz1 (D.Ov_spec hz).1
    exact ⟨analyticAt_compQ (Q := Q) (c := c) (ψ' := ψ') (i := i) hV' hcV'
      (hW' i).2.2.2.1 (hW' j).1 (hW' j).2.2.1 hz1 h1,
      by simpa only [Function.comp_apply,Ψ'_apply,coord_zero] using h2⟩
  intro i j z hz
  have h := hn _ _ _ hz
  exact ⟨analyticAt_compQ (Q := Q) (c := c) (ψ' := ψ') (i := i) hV' hcV'
      (hW' i).2.2.2.1 (hO j) (hX j) (D.ball_sub hz.1) h.1,
    by simpa only [Function.comp_apply,Ψ'_apply,coord_zero] using h.2.1,
    analyticAt_compQ (Q := Q) (c := c) (ψ' := ψ') (i := i) hV' hcV'
      (hW' i).2.2.2.1 (hO j) (hY j) (D.ball_sub hz.1) h.1,
    by simpa only [Function.comp_apply,Ψ'_apply,coord_zero] using h.2.2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
