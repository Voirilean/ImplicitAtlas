import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.FirstTransport
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.FirstSystem

/-! Given any centre isomorphism to any second family, choose one
matching atlas which realizes every tangent direction to first order.
The corrected smoothing identity holds exactly on the parameter germ. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
local notation "E" => BaseModel g n

theorem match_given (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val)
    {O : Fin D.δ → Set Q.T} {X Y : Fin D.δ → Q.T → ℂ} (τ : Fin D.δ → Q.B → ℂ)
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
      (F.realise b x).val = D.ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c)
    (hg : stableRange g n) (hks : KSInjective F b)
    (hτ : ∀ j, AnalyticAt ℂ (τ j ∘ coord Q c) 0) (hτ0 : ∀ j, τ j c = 0)
    (v : E) :
    ∃ x a, firstMatch D (fun i j => φ' j ∘ Ψ' Q c ψ' i) (fun i j => X j ∘ Ψ' Q c ψ' i)
      (fun i j => Y j ∘ Ψ' Q c ψ' i) (fun j => τ j ∘ coord Q c) v x a := by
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
  refine first_order D hg hks _ _ _ _ _ hτ (fun j => by simp [coord_zero,hτ0]) ?_ ?_ ?_
    (read_ok D Q c e τ hO hX hY hmatch hcoord hV' hcV' hW' hψ v)
  · intro i j z hz
    have hz1 := D.ball_sub hz.1
    obtain ⟨h1,h2⟩ := matched_forward D (Q := Q) (e := e) hV' hcV' hW' hψ hz1 (D.Ov_spec hz).1
    exact ⟨analyticAt_compQ (Q := Q) (c := c) (ψ' := ψ') (i := i) hV' hcV'
      (hW' i).2.2.2.1 (hW' j).1 (hW' j).2.2.1 hz1 h1,
      by simpa only [Function.comp_apply,Ψ'_apply,coord_zero] using h2⟩
  · intro i j z hz
    have h := hn _ _ _ hz
    exact ⟨analyticAt_compQ (Q := Q) (c := c) (ψ' := ψ') (i := i) hV' hcV'
      (hW' i).2.2.2.1 (hO j) (hX j) (D.ball_sub hz.1) h.1,
      by simpa only [Function.comp_apply,Ψ'_apply,coord_zero] using h.2.1⟩
  · intro i j z hz
    have h := hn _ _ _ hz
    exact ⟨analyticAt_compQ (Q := Q) (c := c) (ψ' := ψ') (i := i) hV' hcV'
      (hW' i).2.2.2.1 (hO j) (hY j) (D.ball_sub hz.1) h.1,
      by simpa only [Function.comp_apply,Ψ'_apply,coord_zero] using h.2.2⟩

theorem matched_jets (hg : stableRange g n) (F : CurveFamilyData g n) (b : F.B)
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
          ∀ v : BaseModel g n, ∃ x a,
            firstMatch D (fun i j => φ' j ∘ Ψ' Q c ψ' i) (fun i j => X' j ∘ Ψ' Q c ψ' i)
              (fun i j => Y' j ∘ Ψ' Q c ψ' i) (fun j => τ' j ∘ coord Q c) v x a := by
  obtain ⟨D,U,O,X,Y,τ,hU,hc,hO,hp,hX,hY,hτ,hX0,hY0,h0,hpr,hbound,hprod,hinj,hns,
    hsurj,hmatch,hcoord,hdisj,hm,V',W',φ',ψ',hV',hcV',hW',hψ,hmarks⟩ :=
    Smoothing.paired hg F b hne Q c e
  refine ⟨D,U,O,X,Y,τ,hU,hc,hO,hp,hX,hY,hτ,hX0,hY0,h0,hpr,hbound,hprod,hinj,hns,
    hsurj,hmatch,hcoord,hdisj,hm,V',W',φ',ψ',hV',hcV',hW',hψ,hmarks,?_⟩
  exact match_given D Q c e τ hO hX hY hmatch hcoord hV' hcV' hW' hψ hg hks
    (analyticAt_τ'_component Q c hU hc hτ) h0

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
