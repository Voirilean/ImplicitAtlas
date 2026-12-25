import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.Glue.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_pr_analysis_dm2_charts_node_univ_exist_solve_glue :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes.Nonempty →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∀ (δ : ℕ) (q : Fin δ → (F.obj b).val.curve.C),
      (hq_inj : Function.Injective q) →
      (hq_nodes : ∀ j, q j ∈ (F.obj b).val.curve.nodes) →
      (hq_all : ∀ x, x ∈ (F.obj b).val.curve.nodes → ∃ j, q j = x) →
      (hδle : δ ≤ 3 * g + n - 3) →
      
    ∀ (Vn : Set F.B) (δr : ℝ) (O : Fin δ → Set F.T) (X Y : Fin δ → F.T → ℂ)
      (τ : Fin δ → F.B → ℂ) (Z : Fin δ → F.B → ℂ → ℂ → F.T),
      (hVn : IsOpen Vn) →
      (hbVn : b ∈ Vn) →
      (hδr : 0 < δr) →
      (hO : ∀ j, IsOpen (O j)) →
      (hpO : ∀ j, (F.realise b (q j)).val ∈ O j) →
      (hX : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X j) (O j)) →
      (hY : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y j) (O j)) →
      (hτ : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ j) Vn) →
      (hX0 : ∀ j, X j (F.realise b (q j)).val = 0) →
      (hY0 : ∀ j, Y j (F.realise b (q j)).val = 0) →
      (hτb : ∀ j, τ j b = 0) →
      (hproj : ∀ j, ∀ z ∈ O j, F.F.proj z ∈ Vn) →
      (hbound : ∀ j, ∀ z ∈ O j, ‖X j z‖ < δr ∧ ‖Y j z‖ < δr) →
      (hprod : ∀ j, ∀ z ∈ O j, X j z * Y j z = τ j (F.F.proj z)) →
      (hinj : ∀ j, ∀ z ∈ O j, ∀ z' ∈ O j, F.F.proj z = F.F.proj z' →
        X j z = X j z' → Y j z = Y j z' → z = z') →
      (hns : ∀ j, ∀ z ∈ O j, (z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        X j z = 0 ∧ Y j z = 0)) →
      (hsurj : ∀ j, ∀ a ∈ Vn, ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ j a →
        ∃ z ∈ O j, F.F.proj z = a ∧ X j z = x ∧ Y j z = y) →
      (hZ : ∀ j, ∀ a ∈ Vn, ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ j a →
        Z j a x y ∈ O j ∧ F.F.proj (Z j a x y) = a ∧
          X j (Z j a x y) = x ∧ Y j (Z j a x y) = y) →
      (hZhol : ∀ j, ContMDiffOn ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
          𝓘(ℂ, TotalModel g n) ω
          (fun p : (F.B × ℂ) × ℂ => Z j p.1.1 p.1.2 p.2)
          {p | p.1.1 ∈ Vn ∧ ‖p.1.2‖ < δr ∧ ‖p.2‖ < δr ∧ p.1.2 * p.2 = τ j p.1.1}) →
      (hjm : ∀ j j', j ≠ j' → ∀ a ∈ Vn, ∀ z ∈ O j, F.F.proj z = a →
        ∀ z' ∈ O j', F.F.proj z' = a → z ≠ z') →
      
    ∀ (Vn' : Set Q.B) (O' : Fin δ → Set Q.T) (X' Y' : Fin δ → Q.T → ℂ)
      (τ' : Fin δ → Q.B → ℂ),
      (hVn' : IsOpen Vn') →
      (hcVn' : c ∈ Vn') →
      (hO' : ∀ j, IsOpen (O' j)) →
      (hpO' : ∀ j, (Q.realise c (e.hom (q j))).val ∈ O' j) →
      (hX' : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X' j) (O' j)) →
      (hY' : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y' j) (O' j)) →
      (hτ' : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ' j) Vn') →
      (hX0' : ∀ j, X' j (Q.realise c (e.hom (q j))).val = 0) →
      (hY0' : ∀ j, Y' j (Q.realise c (e.hom (q j))).val = 0) →
      (hτc : ∀ j, τ' j c = 0) →
      (hproj' : ∀ j, ∀ z ∈ O' j, Q.F.proj z ∈ Vn') →
      (hbound' : ∀ j, ∀ z ∈ O' j, ‖X' j z‖ < δr ∧ ‖Y' j z‖ < δr) →
      (hprod' : ∀ j, ∀ z ∈ O' j, X' j z * Y' j z = τ' j (Q.F.proj z)) →
      (hinj' : ∀ j, ∀ z ∈ O' j, ∀ z' ∈ O' j, Q.F.proj z = Q.F.proj z' →
        X' j z = X' j z' → Y' j z = Y' j z' → z = z') →
      (hns' : ∀ j, ∀ z ∈ O' j, (z ∉ Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        X' j z = 0 ∧ Y' j z = 0)) →
      (hsurj' : ∀ j, ∀ a ∈ Vn', ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ' j a →
        ∃ z ∈ O' j, Q.F.proj z = a ∧ X' j z = x ∧ Y' j z = y) →
      (hmatch : ∀ j, ∀ x : (F.obj b).val.curve.C,
        ((F.realise b x).val ∈ O j ↔ (Q.realise c (e.hom x)).val ∈ O' j)) →
      (hmatchX : ∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ O j →
        X j (F.realise b x).val = X' j (Q.realise c (e.hom x)).val ∧
        Y j (F.realise b x).val = Y' j (Q.realise c (e.hom x)).val) →
      (hjm' : ∀ j j', j ≠ j' → ∀ a ∈ Vn', ∀ z ∈ O' j, Q.F.proj z = a →
        ∀ z' ∈ O' j', Q.F.proj z' = a → z ≠ z') →
      
    ∀ (m : ℕ) (V : Set F.B) (V' : Set Q.B) (W : Fin m → Set F.T) (W' : Fin m → Set Q.T)
      (φ : Fin m → F.T → ℂ) (φ' : Fin m → Q.T → ℂ)
      (ψ : Fin m → ℂ → F.B → F.T) (ψ' : Fin m → ℂ → Q.B → Q.T),
      (hV : IsOpen V) →
      (hbV : b ∈ V) →
      (hW : ∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
        ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
          ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
        (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)) →
      (hV' : IsOpen V') →
      (hcV' : c ∈ V') →
      (hW' : ∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
        ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
          ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
        (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) →
      (hcover : ∀ x : (F.obj b).val.curve.C,
        (∃ j, (F.realise b x).val ∈ O j) ∨
          ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = (F.realise b x).val) →
      (hcover' : ∀ x : (Q.obj c).val.curve.C,
        (∃ j, (Q.realise c x).val ∈ O' j) ∨
          ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ' i z c = (Q.realise c x).val) →
      (hmatchψ : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
        (F.realise b x).val = ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) →
      (hmarks : ∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧
        (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
        ∀ j, j ≠ i → (∀ t ∈ V, F.F.mark k t ∉ W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) →
      
      ∀ (U : Set Q.B) (f : Q.B → F.B) (u : Fin m → ℂ → Q.B → ℂ),
      (hUo : IsOpen U) →
      (hcU : c ∈ U) →
      (hUV' : U ⊆ V') →
      (hUVn' : U ⊆ Vn') →
      (hfc : f c = b) →
      (hfV : Set.MapsTo f U (V ∩ Vn)) →
      (hf : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f U) →
      (hτeq : ∀ j, ∀ t ∈ U, τ j (f t) = τ' j t) →
      (hu : ∀ i, ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
        (fun p : ℂ × Q.B => u i p.1 p.2) (Metric.ball (0 : ℂ) (3/4) ×ˢ U)) →
      (hu1 : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), ∀ t ∈ U, u i z t ∈ Metric.ball (0 : ℂ) 1) →
      (huc : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), u i z c = z) →
      (hu0 : ∀ (k : Fin n) (i : Fin m), (∀ t ∈ V, ψ i 0 t = F.F.mark k t) →
        (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) → ∀ t ∈ U, u i 0 t = 0) →
      (hcompat : ∀ i j, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), ∀ z' ∈ Metric.ball (0 : ℂ) (3/4),
        ∀ t ∈ U, ψ' i z t = ψ' j z' t → ψ i (u i z t) (f t) = ψ j (u j z' t) (f t)) →
      (hnodecompat : ∀ j i, ∀ z ∈ W' i, φ' i z ∈ Metric.ball (0 : ℂ) (3/4) →
        Q.F.proj z ∈ U → z ∈ O' j →
        ψ i (u i (φ' i z) (Q.F.proj z)) (f (Q.F.proj z)) =
          Z j (f (Q.F.proj z)) (X' j z) (Y' j z)) →
      
      Nonempty (LocalClassification F Q b c e) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.classification_of_nodal_cousin_solution
