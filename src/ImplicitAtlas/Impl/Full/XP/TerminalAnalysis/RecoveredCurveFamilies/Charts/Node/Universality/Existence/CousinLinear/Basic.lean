import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Unique
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Decompose
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Solve

/-!
# The linearised nodal Cousin problem (Kodaira–Spencer plus Čech coboundary and node smoothing)

The assembly of the linear part of the nodal deformation problem: the hypotheses give a buffered
working cover of the central fibre, the homogeneous problem has only the zero solution
(`homogeneous_unique`), every datum decomposes into `3g - 3 + n - δ` classes and a coboundary
(`decompose_buffered`), so the linear problem is solvable (`solve`) with a uniform bound
(`solve_bounded`).

Kodaira–Spencer, Acta Math. 100 (1958); Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

theorem nodal_linear_cousin :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes.Nonempty → KSInjective F b →
    (∀ (g' n' : ℕ), stableRange g' n' → ∀ (A : StableMarked g' n'),
    A.val.curve.numNodes ≤ 3 * g' + n' - 3 →
    ∀ (s : Fin (n' + 2 * A.val.curve.numNodes) → A.val.curve.N), Function.Injective s →
      Set.range s = (A.val.curve.ν ⁻¹' Set.range A.val.mark) ∪ A.val.curve.branchPoints →
      ∀ (ι : Type) [Finite ι] (U : ι → Set A.val.curve.N), (∀ i, IsOpen (U i)) →
        (∀ x, ∃ i, x ∈ U i) →
        let Cocycle : (ι → ι → A.val.curve.N → ℂ) → Prop := fun θ =>
          (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
              ∀ᶠ z in 𝓝 (chartAt ℂ p p),
                θ i j ((chartAt ℂ p).symm z) = h z * chartFactor A.val.curve.N p z) ∧
            (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
          (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)
        ∃ κ : Fin (3 * g' + n' - 3 - A.val.curve.numNodes) → ι → ι → A.val.curve.N → ℂ,
          (∀ a, Cocycle (κ a)) ∧
          ∀ θ, Cocycle θ →
            ∃ (t : Fin (3 * g' + n' - 3 - A.val.curve.numNodes) → ℂ)
              (w : ι → A.val.curve.N → ℂ),
              (∀ i, ((∀ p ∈ (U i), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
                ∀ᶠ z in 𝓝 (chartAt ℂ p p),
                  w i ((chartAt ℂ p).symm z) = h z * chartFactor A.val.curve.N p z) ∧
                (∀ k, s k ∈ (U i) → w i (s k) = 0))) ∧
              ∀ i j, ∀ x ∈ U i ∩ U j, θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x)) →
    ∀ (δ : ℕ) (q : Fin δ → (F.obj b).val.curve.C),
      (hq_inj : Function.Injective q) →
      (hq_nodes : ∀ j, q j ∈ (F.obj b).val.curve.nodes) →
      (hq_all : ∀ x, x ∈ (F.obj b).val.curve.nodes → ∃ j, q j = x) →
      (hδle : δ ≤ 3 * g + n - 3) →
      
    ∀ (Vn : Set F.B) (δr δrPlus : ℝ) (Oplus O : Fin δ → Set F.T)
      (X Y : Fin δ → F.T → ℂ) (τ : Fin δ → F.B → ℂ)
      (Z : Fin δ → F.B → ℂ → ℂ → F.T),
      (hVn : IsOpen Vn) →
      (hbVn : b ∈ Vn) →
      (hδr : 0 < δr) →
      (hδr_lt : δr < δrPlus) →
      (hOplus : ∀ j, IsOpen (Oplus j)) →
      (hO : ∀ j, IsOpen (O j)) →
      (hO_eq : ∀ j, O j = {z | z ∈ Oplus j ∧ ‖X j z‖ < δr ∧ ‖Y j z‖ < δr}) →
      (hpO : ∀ j, (F.realise b (q j)).val ∈ O j) →
      (hX : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X j) (Oplus j)) →
      (hY : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y j) (Oplus j)) →
      (hτ : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ j) Vn) →
      (hZ : ∀ j, ContMDiffOn ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
        𝓘(ℂ, TotalModel g n) ω
        (fun p : (F.B × ℂ) × ℂ => Z j p.1.1 p.1.2 p.2)
        {p | p.1.1 ∈ Vn ∧ ‖p.1.2‖ < δrPlus ∧ ‖p.2‖ < δrPlus ∧ p.1.2 * p.2 = τ j p.1.1}) →
      (hX0 : ∀ j, X j (F.realise b (q j)).val = 0) →
      (hY0 : ∀ j, Y j (F.realise b (q j)).val = 0) →
      (hτb : ∀ j, τ j b = 0) →
      (hproj : ∀ j, ∀ z ∈ Oplus j, F.F.proj z ∈ Vn) →
      (hbound : ∀ j, ∀ z ∈ Oplus j, ‖X j z‖ < δrPlus ∧ ‖Y j z‖ < δrPlus) →
      (hprod : ∀ j, ∀ z ∈ Oplus j, X j z * Y j z = τ j (F.F.proj z)) →
      (hinj : ∀ j, ∀ z ∈ Oplus j, ∀ z' ∈ Oplus j, F.F.proj z = F.F.proj z' →
        X j z = X j z' → Y j z = Y j z' → z = z') →
      (hns : ∀ j, ∀ z ∈ Oplus j, (z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        X j z = 0 ∧ Y j z = 0)) →
      (hinverse : ∀ j, ∀ a ∈ Vn, ∀ x y : ℂ, ‖x‖ < δrPlus → ‖y‖ < δrPlus → x * y = τ j a →
        Z j a x y ∈ Oplus j ∧ F.F.proj (Z j a x y) = a ∧
          X j (Z j a x y) = x ∧ Y j (Z j a x y) = y) →
      (hdisj : ∀ j j', j ≠ j' → Disjoint (Oplus j) (Oplus j')) →
      (hmark_node : ∀ j k, F.F.mark k b ∉ Oplus j) →
      
    ∀ (m : ℕ) (V : Set F.B) (W : Fin m → Set F.T) (φ : Fin m → F.T → ℂ)
      (ψ : Fin m → ℂ → F.B → F.T),
      IsOpen V → b ∈ V → V ⊆ Vn →
      (∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
        ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
          ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
        (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)) →
      (∀ y : F.T, F.F.proj y = b →
        (∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) ∨
          ∃ j, y ∈ O j ∧ ‖X j y‖ < δr / 2 ∧ ‖Y j y‖ < δr / 2) →
      (∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧
        ∀ j', j' ≠ i → ∀ t ∈ V, F.F.mark k t ∉ W j') →
      ∀ r : ℝ, 3/4 ≤ r → r < 1 →
        let Ov : Fin m → Fin m → Set ℂ := fun i j =>
          {z | z ∈ Metric.ball (0 : ℂ) r ∧ ∃ z' ∈ Metric.ball (0 : ℂ) r, ψ j z' b = ψ i z b}
        let G : Fin m → Fin m → ℂ → ℂ := fun i j z => φ j (ψ i z b)
        let KS : Fin m → Fin m → BaseModel g n → ℂ → ℂ := fun i j v z =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => φ j (ψ i z s)) b v) /
            deriv (G i j) z
        let δw : (Fin m → ℂ → ℂ) → Fin m → Fin m → ℂ → ℂ := fun w i j z =>
          w j (G i j z) / deriv (G i j) z - w i z
        let VF : (Fin m → ℂ → ℂ) → Prop := fun w =>
          (∀ i, DifferentiableOn ℂ (w i) (Metric.ball (0 : ℂ) r)) ∧
          (∀ i, (∃ k : Fin n, ∀ t ∈ V, ψ i 0 t = F.F.mark k t) → w i 0 = 0)
        let dτ : BaseModel g n → Fin δ → ℂ := fun v j =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (τ j) b v)
        let Xb : Fin m → Fin δ → ℂ → ℂ := fun i j z => X j (ψ i z b)
        let Yb : Fin m → Fin δ → ℂ → ℂ := fun i j z => Y j (ψ i z b)
        let Ax : Fin m → Fin δ → Set ℂ := fun i j =>
          {z | z ∈ Metric.ball (0 : ℂ) r ∧ ψ i z b ∈ O j ∧ X j (ψ i z b) ≠ 0}
        let Ay : Fin m → Fin δ → Set ℂ := fun i j =>
          {z | z ∈ Metric.ball (0 : ℂ) r ∧ ψ i z b ∈ O j ∧ Y j (ψ i z b) ≠ 0}
        let KSx : Fin m → Fin δ → BaseModel g n → ℂ → ℂ := fun i j v z =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => X j (ψ i z s)) b v) /
            deriv (Xb i j) z
        let KSy : Fin m → Fin δ → BaseModel g n → ℂ → ℂ := fun i j v z =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => Y j (ψ i z s)) b v) /
            deriv (Yb i j) z
        let δx : (Fin m → ℂ → ℂ) → (Fin δ → ℂ → ℂ) → Fin m → Fin δ → ℂ → ℂ := fun w u i j z =>
          u j (Xb i j z) / deriv (Xb i j) z - w i z
        let δy : (Fin m → ℂ → ℂ) → (Fin δ → ℂ → ℂ) → Fin m → Fin δ → ℂ → ℂ := fun w u i j z =>
          u j (Yb i j z) / deriv (Yb i j) z - w i z
        let VFB : (Fin δ → ℂ → ℂ) → Prop := fun u =>
          ∀ j, DifferentiableOn ℂ (u j) (Metric.ball (0 : ℂ) δr) ∧ u j 0 = 0
        ∃ C : ℝ, 0 < C ∧
          (∀ (M : ℝ) (θ : Fin m → Fin m → ℂ → ℂ) (θx θy : Fin m → Fin δ → ℂ → ℂ)
              (s : Fin δ → ℂ),
            (∀ i j, DifferentiableOn ℂ (θ i j) (Ov i j)) →
            (∀ i j, ∀ z ∈ Ov i j, ‖θ i j z‖ ≤ M) →
            (∀ i j k, ∀ z ∈ Ov i j, z ∈ Ov i k →
              θ i k z = θ i j z + θ j k (G i j z) / deriv (G i j) z) →
            (∀ i j, DifferentiableOn ℂ (θx i j) (Ax i j) ∧ DifferentiableOn ℂ (θy i j) (Ay i j)) →
            (∀ i j, ∀ z ∈ Ax i j, ‖θx i j z‖ ≤ M) →
            (∀ i j, ∀ z ∈ Ay i j, ‖θy i j z‖ ≤ M) →
            (∀ i j k, ∀ z ∈ Ov i j, z ∈ Ax i k →
              θ i j z = θx i k z - θx j k (G i j z) / deriv (G i j) z) →
            (∀ i j k, ∀ z ∈ Ov i j, z ∈ Ay i k →
              θ i j z = θy i k z - θy j k (G i j z) / deriv (G i j) z) →
            (∀ j, ‖s j‖ ≤ M) →
            ∃ (v : BaseModel g n) (w : Fin m → ℂ → ℂ) (u uy : Fin δ → ℂ → ℂ),
              VF w ∧ VFB u ∧ VFB uy ∧ ‖v‖ ≤ C * M ∧
              (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖w i z‖ ≤ C * M) ∧
              (∀ j, ∀ ζ ∈ Metric.ball (0 : ℂ) δr, ‖u j ζ‖ ≤ C * M ∧ ‖uy j ζ‖ ≤ C * M) ∧
              (∀ i j, ∀ z ∈ Ov i j, θ i j z = KS i j v z + δw w i j z) ∧
              (∀ i j, ∀ z ∈ Ax i j, θx i j z = KSx i j v z + δx w u i j z) ∧
              (∀ i j, ∀ z ∈ Ay i j, θy i j z = KSy i j v z + δy w uy i j z) ∧
              (∀ j, dτ v j = s j)) ∧
          (∀ (v : BaseModel g n) (w : Fin m → ℂ → ℂ) (u uy : Fin δ → ℂ → ℂ),
            VF w → VFB u → VFB uy →
            (∀ i j, ∀ z ∈ Ov i j, KS i j v z + δw w i j z = 0) →
            (∀ i j, ∀ z ∈ Ax i j, KSx i j v z + δx w u i j z = 0) →
            (∀ i j, ∀ z ∈ Ay i j, KSy i j v z + δy w uy i j z = 0) →
            (∀ j, dτ v j = 0) →
            v = 0 ∧ (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, w i z = 0) ∧
              (∀ j, ∀ ζ ∈ Metric.ball (0 : ℂ) δr, u j ζ = 0 ∧ uy j ζ = 0)) := by
  intro g n hg F b _hne hks _h1 δ q hq_inj hq_nodes hq_all hδle Vn δr δrPlus Oplus O X Y τ Z hVn
    hbVn hδr hδr_lt hOplus hO hO_eq hpO hX hY hτ hZ hX0 hY0 hτb hproj hbound hprod hinj hns
    hinverse hdisj hmark_node m V W φ ψ hV hbV hVVn hW hcov hmark r hr1 hr2
  intro Ov G KS δw VF dτ Xb Yb Ax Ay KSx KSy δx δy VFB
  let D : BufferedCousin.WorkingCover F b :=
    { δ := δ, q := q, hq_inj := hq_inj, hq_nodes := hq_nodes, hq_all := hq_all, hδle := hδle,
      Vn := Vn, hVn := hVn, hbVn := hbVn, δr := δr, δrPlus := δrPlus, hδr := hδr,
      hδr_lt := hδr_lt, Oplus := Oplus, O := O, X := X, Y := Y, τ := τ, Z := Z,
      hOplus := hOplus, hO := hO, hO_eq := hO_eq, hpO := hpO, hX := hX, hY := hY, hτ := hτ,
      hZ := hZ, hX0 := hX0, hY0 := hY0, hτb := hτb, hproj := hproj, hbound := hbound,
      hprod := hprod, hinj := hinj, hns := hns, hinverse := hinverse, hdisj := hdisj,
      hmark_node := hmark_node, m := m, V := V, W := W, φ := φ, ψ := ψ, hV := hV, hbV := hbV,
      hVVn := hVVn, hW := hW, hcov := hcov, hmark := hmark, r := r, r_lo := hr1, r_hi := hr2 }
  have huniq : ∀ x : BufferedCousin.Sol D, D.Adm x → D.Hom x → D.ZeroSol x := fun x hx hh =>
    BufferedCousin.homogeneous_unique D hg hks x hx hh
  have hsolve : ∀ z : BufferedCousin.Dat D, D.DatOk z →
      ∃ x : BufferedCousin.Sol D, D.Adm x ∧ D.Solves x z := fun z hz =>
    CousinLinear.NodalLinear.solve D huniq (BufferedCousin.decompose_buffered D hg) z hz
  obtain ⟨C, hC, hb⟩ := CousinLinear.NodalLinear.solve_bounded D huniq hsolve
  refine ⟨C, hC, ?_, ?_⟩
  · intro M θ θx θy s h1 h2 h3 h4 h5 h6 h7 h8 h9
    obtain ⟨x, hx, hv, hw, hu, hs⟩ := hb M ⟨θ, θx, θy, s⟩ ⟨h1, h3, h4, h7, h8⟩ h2 h5 h6 h9
    exact ⟨x.v, x.w, x.u, x.uy, hx.1, hx.2.1, hx.2.2, hv, hw, hu, hs.1, hs.2.1, hs.2.2.1,
      hs.2.2.2⟩
  · intro v w u uy hw hu huy h1 h2 h3 h4
    exact huniq ⟨v, w, u, uy⟩ ⟨hw, hu, huy⟩ ⟨h1, h2, h3, h4⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

end
