import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Coordinate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Branch

/-!
# The nodal Cousin datum and its coordinate facts

`NodalCover F b` bundles the hypotheses of the linearised nodal Cousin problem which come after
`KSInjective` and the `H¹` bound: the enumeration of the nodes of the central fibre, the node
coordinates `(X j, Y j, τ j)` and a finite cover of the smooth part by product charts `ψ i`.
The derived objects (overlaps, transition functions, the Kodaira–Spencer cochain, the branch
discs) and the data types of the linear problem are defined here, and `cover_basic` records the
facts which follow from the chart axioms alone.

Kodaira–Spencer, Acta Math. 100 (1958); Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

namespace NodalLinear

variable {g n : ℕ}

/-- Node coordinates and product charts around the central fibre `b`. -/
structure NodalCover (F : CurveFamilyData g n) (b : F.B) where
  δ : ℕ
  q : Fin δ → (F.obj b).val.curve.C
  hq_inj : Function.Injective q
  hq_nodes : ∀ j, q j ∈ (F.obj b).val.curve.nodes
  hq_all : ∀ x, x ∈ (F.obj b).val.curve.nodes → ∃ j, q j = x
  hδle : δ ≤ 3 * g + n - 3
  Vn : Set F.B
  δr : ℝ
  O : Fin δ → Set F.T
  X : Fin δ → F.T → ℂ
  Y : Fin δ → F.T → ℂ
  τ : Fin δ → F.B → ℂ
  hVn : IsOpen Vn
  hbVn : b ∈ Vn
  hδr : 0 < δr
  hO : ∀ j, IsOpen (O j)
  hpO : ∀ j, (F.realise b (q j)).val ∈ O j
  hX : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X j) (O j)
  hY : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y j) (O j)
  hτ : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ j) Vn
  hX0 : ∀ j, X j (F.realise b (q j)).val = 0
  hY0 : ∀ j, Y j (F.realise b (q j)).val = 0
  hτb : ∀ j, τ j b = 0
  hproj : ∀ j, ∀ z ∈ O j, F.F.proj z ∈ Vn
  hbound : ∀ j, ∀ z ∈ O j, ‖X j z‖ < δr ∧ ‖Y j z‖ < δr
  hprod : ∀ j, ∀ z ∈ O j, X j z * Y j z = τ j (F.F.proj z)
  hinj : ∀ j, ∀ z ∈ O j, ∀ z' ∈ O j, F.F.proj z = F.F.proj z' →
    X j z = X j z' → Y j z = Y j z' → z = z'
  hns : ∀ j, ∀ z ∈ O j, (z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
    X j z = 0 ∧ Y j z = 0)
  hsurj : ∀ j, ∀ a ∈ Vn, ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ j a →
    ∃ z ∈ O j, F.F.proj z = a ∧ X j z = x ∧ Y j z = y
  m : ℕ
  V : Set F.B
  W : Fin m → Set F.T
  φ : Fin m → F.T → ℂ
  ψ : Fin m → ℂ → F.B → F.T
  hV : IsOpen V
  hbV : b ∈ V
  hVVn : V ⊆ Vn
  hW : ∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
    ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
    ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
      (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
      ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
    (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)
  hcov : ∀ y : F.T, F.F.proj y = b →
    y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
    ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y
  hmark : ∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧
    ∀ j', j' ≠ i → ∀ t ∈ V, F.F.mark k t ∉ W j'
  r : ℝ
  r_lo : 3/4 ≤ r
  r_hi : r < 1

namespace NodalCover

variable {F : CurveFamilyData g n} {b : F.B} (D : NodalCover F b)

/-! ## Derived objects -/

/-- The overlap of the two central discs, in the coordinate of the first. -/
def Ov (i j : Fin D.m) : Set ℂ :=
  {z | z ∈ Metric.ball (0 : ℂ) D.r ∧ ∃ z' ∈ Metric.ball (0 : ℂ) D.r, D.ψ j z' b = D.ψ i z b}

/-- The transition function on the central fibre. -/
def G (i j : Fin D.m) (z : ℂ) : ℂ := D.φ j (D.ψ i z b)

/-- The Kodaira–Spencer cochain. -/
def KS (i j : Fin D.m) (v : BaseModel g n) (z : ℂ) : ℂ :=
  (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.φ j (D.ψ i z s)) b v) /
    deriv (D.G i j) z

/-- The Čech coboundary of a vertical cochain. -/
def δw (w : Fin D.m → ℂ → ℂ) (i j : Fin D.m) (z : ℂ) : ℂ :=
  w j (D.G i j z) / deriv (D.G i j) z - w i z

/-- Holomorphic vertical cochains vanishing at the marks. -/
def VF (w : Fin D.m → ℂ → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (w i) (Metric.ball (0 : ℂ) D.r)) ∧
  (∀ i, (∃ k : Fin n, ∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) → w i 0 = 0)

/-- The smoothing functionals of the nodes. -/
def dτ (v : BaseModel g n) (j : Fin D.δ) : ℂ :=
  (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ j) b v)

/-- The first node coordinate read on the central disc `i`. -/
def Xb (i : Fin D.m) (j : Fin D.δ) (z : ℂ) : ℂ := D.X j (D.ψ i z b)

/-- The second node coordinate read on the central disc `i`. -/
def Yb (i : Fin D.m) (j : Fin D.δ) (z : ℂ) : ℂ := D.Y j (D.ψ i z b)

/-- The part of the central disc `i` on the `X`-branch of the node `j`. -/
def Ax (i : Fin D.m) (j : Fin D.δ) : Set ℂ :=
  {z | z ∈ Metric.ball (0 : ℂ) D.r ∧ D.ψ i z b ∈ D.O j ∧ D.X j (D.ψ i z b) ≠ 0}

/-- The part of the central disc `i` on the `Y`-branch of the node `j`. -/
def Ay (i : Fin D.m) (j : Fin D.δ) : Set ℂ :=
  {z | z ∈ Metric.ball (0 : ℂ) D.r ∧ D.ψ i z b ∈ D.O j ∧ D.Y j (D.ψ i z b) ≠ 0}

/-- The Kodaira–Spencer term of the `X`-branch. -/
def KSx (i : Fin D.m) (j : Fin D.δ) (v : BaseModel g n) (z : ℂ) : ℂ :=
  (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.X j (D.ψ i z s)) b v) /
    deriv (D.Xb i j) z

/-- The Kodaira–Spencer term of the `Y`-branch. -/
def KSy (i : Fin D.m) (j : Fin D.δ) (v : BaseModel g n) (z : ℂ) : ℂ :=
  (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.Y j (D.ψ i z s)) b v) /
    deriv (D.Yb i j) z

/-- The coboundary between a product chart and the `X`-branch. -/
def δx (w : Fin D.m → ℂ → ℂ) (u : Fin D.δ → ℂ → ℂ) (i : Fin D.m) (j : Fin D.δ) (z : ℂ) : ℂ :=
  u j (D.Xb i j z) / deriv (D.Xb i j) z - w i z

/-- The coboundary between a product chart and the `Y`-branch. -/
def δy (w : Fin D.m → ℂ → ℂ) (u : Fin D.δ → ℂ → ℂ) (i : Fin D.m) (j : Fin D.δ) (z : ℂ) : ℂ :=
  u j (D.Yb i j z) / deriv (D.Yb i j) z - w i z

/-- Holomorphic branch fields vanishing at the node. -/
def VFB (u : Fin D.δ → ℂ → ℂ) : Prop :=
  ∀ j, DifferentiableOn ℂ (u j) (Metric.ball (0 : ℂ) D.δr) ∧ u j 0 = 0

/-- The part of the central disc `i` lying in the node chart `j`. -/
def Dom (i : Fin D.m) (j : Fin D.δ) : Set ℂ :=
  {z | z ∈ Metric.ball (0 : ℂ) D.r ∧ D.ψ i z b ∈ D.O j}

end NodalCover

variable {F : CurveFamilyData g n} {b : F.B}

/-- The data of the linear problem. -/
structure Dat (D : NodalCover F b) where
  θ : Fin D.m → Fin D.m → ℂ → ℂ
  θx : Fin D.m → Fin D.δ → ℂ → ℂ
  θy : Fin D.m → Fin D.δ → ℂ → ℂ
  s : Fin D.δ → ℂ

/-- The unknowns of the linear problem. -/
structure Sol (D : NodalCover F b) where
  v : BaseModel g n
  w : Fin D.m → ℂ → ℂ
  u : Fin D.δ → ℂ → ℂ
  uy : Fin D.δ → ℂ → ℂ

namespace NodalCover

variable (D : NodalCover F b)

/-- Holomorphic, compatible data. -/
def DatOk (z : Dat D) : Prop :=
  (∀ i j, DifferentiableOn ℂ (z.θ i j) (D.Ov i j)) ∧
  (∀ i j k, ∀ z' ∈ D.Ov i j, z' ∈ D.Ov i k →
    z.θ i k z' = z.θ i j z' + z.θ j k (D.G i j z') / deriv (D.G i j) z') ∧
  (∀ i j, DifferentiableOn ℂ (z.θx i j) (D.Ax i j) ∧ DifferentiableOn ℂ (z.θy i j) (D.Ay i j)) ∧
  (∀ i j k, ∀ z' ∈ D.Ov i j, z' ∈ D.Ax i k →
    z.θ i j z' = z.θx i k z' - z.θx j k (D.G i j z') / deriv (D.G i j) z') ∧
  (∀ i j k, ∀ z' ∈ D.Ov i j, z' ∈ D.Ay i k →
    z.θ i j z' = z.θy i k z' - z.θy j k (D.G i j z') / deriv (D.G i j) z')

/-- `x` solves the linear problem with data `z`. -/
def Solves (x : Sol D) (z : Dat D) : Prop :=
  (∀ i j, ∀ z' ∈ D.Ov i j, z.θ i j z' = D.KS i j x.v z' + D.δw x.w i j z') ∧
  (∀ i j, ∀ z' ∈ D.Ax i j, z.θx i j z' = D.KSx i j x.v z' + D.δx x.w x.u i j z') ∧
  (∀ i j, ∀ z' ∈ D.Ay i j, z.θy i j z' = D.KSy i j x.v z' + D.δy x.w x.uy i j z') ∧
  (∀ j, D.dτ x.v j = z.s j)

/-- `x` solves the homogeneous problem. -/
def Hom (x : Sol D) : Prop :=
  (∀ i j, ∀ z' ∈ D.Ov i j, D.KS i j x.v z' + D.δw x.w i j z' = 0) ∧
  (∀ i j, ∀ z' ∈ D.Ax i j, D.KSx i j x.v z' + D.δx x.w x.u i j z' = 0) ∧
  (∀ i j, ∀ z' ∈ D.Ay i j, D.KSy i j x.v z' + D.δy x.w x.uy i j z' = 0) ∧
  (∀ j, D.dτ x.v j = 0)

/-- The unknowns are holomorphic and vanish where required. -/
def Adm (x : Sol D) : Prop := D.VF x.w ∧ D.VFB x.u ∧ D.VFB x.uy

/-- The unknowns vanish on their domains. -/
def ZeroSol (x : Sol D) : Prop :=
  x.v = 0 ∧ (∀ i, ∀ z' ∈ Metric.ball (0 : ℂ) D.r, x.w i z' = 0) ∧
    (∀ j, ∀ ζ ∈ Metric.ball (0 : ℂ) D.δr, x.u j ζ = 0 ∧ x.uy j ζ = 0)

/-! ## Coordinate facts -/

theorem ball_sub : Metric.ball (0 : ℂ) D.r ⊆ Metric.ball (0 : ℂ) 1 :=
  Metric.ball_subset_ball D.r_hi.le

theorem psi_mem (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    D.ψ i z b ∈ D.W i ∧ F.F.proj (D.ψ i z b) = b ∧ D.φ i (D.ψ i z b) = z :=
  (D.hW i).2.2.2.2.1 z hz b D.hbV

theorem chart_mem (i : Fin D.m) {y : F.T} (hy : y ∈ D.W i) :
    D.φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ D.ψ i (D.φ i y) (F.F.proj y) = y :=
  (D.hW i).2.2.2.2.2 y hy

/-- The central disc `i` is holomorphic. -/
theorem psi_smooth (i : Fin D.m) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun z => D.ψ i z b)
      (Metric.ball (0 : ℂ) 1) := by
  have h1 : ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) ω
      (fun z : ℂ => (z, b)) (Metric.ball (0 : ℂ) 1) :=
    contMDiffOn_id.prod_mk contMDiffOn_const
  exact (D.hW i).2.2.2.1.comp h1 (fun z hz => ⟨hz, D.hbV⟩)

theorem psi_cont (i : Fin D.m) : ContinuousOn (fun z => D.ψ i z b) (Metric.ball (0 : ℂ) 1) :=
  (D.psi_smooth i).continuousOn

/-- Holomorphic functions on an open set of the total space are holomorphic on the discs. -/
theorem differentiableOn_comp {f : F.T → ℂ} {U : Set F.T}
    (hf : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω f U) (i : Fin D.m) {S : Set ℂ}
    (hS : S ⊆ Metric.ball (0 : ℂ) 1) (hSU : ∀ z ∈ S, D.ψ i z b ∈ U) :
    DifferentiableOn ℂ (fun z => f (D.ψ i z b)) S := by
  have h : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => f (D.ψ i z b)) S :=
    hf.comp ((D.psi_smooth i).mono hS) hSU
  exact (contMDiffOn_iff_contDiffOn.1 h).differentiableOn le_top

theorem mem_Ov_iff {i j : Fin D.m} {z : ℂ} :
    z ∈ D.Ov i j ↔ z ∈ Metric.ball (0 : ℂ) D.r ∧ D.ψ i z b ∈ D.W j ∧
      D.G i j z ∈ Metric.ball (0 : ℂ) D.r := by
  constructor
  · rintro ⟨hz, z', hz', h⟩
    have hz'1 := D.ball_sub hz'
    refine ⟨hz, h ▸ (D.psi_mem j hz'1).1, ?_⟩
    show D.φ j (D.ψ i z b) ∈ _
    rw [← h, (D.psi_mem j hz'1).2.2]
    exact hz'
  · rintro ⟨hz, hW, hG⟩
    refine ⟨hz, D.G i j z, hG, ?_⟩
    have h := (D.chart_mem j hW).2
    rw [(D.psi_mem i (D.ball_sub hz)).2.1] at h
    exact h

/-- Facts about a point of an overlap. -/
theorem Ov_spec {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j) :
    D.ψ i z b ∈ D.W j ∧ D.G i j z ∈ Metric.ball (0 : ℂ) D.r ∧
      D.ψ j (D.G i j z) b = D.ψ i z b ∧ D.G j i (D.G i j z) = z := by
  obtain ⟨hz1, hW, hG⟩ := D.mem_Ov_iff.1 hz
  have h := (D.chart_mem j hW).2
  rw [(D.psi_mem i (D.ball_sub hz1)).2.1] at h
  have h' : D.ψ j (D.G i j z) b = D.ψ i z b := h
  refine ⟨hW, hG, h', ?_⟩
  show D.φ i (D.ψ j (D.G i j z) b) = z
  rw [h']
  exact (D.psi_mem i (D.ball_sub hz1)).2.2

theorem Ov_symm {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j) : D.G i j z ∈ D.Ov j i :=
  ⟨(D.Ov_spec hz).2.1, z, hz.1, (D.Ov_spec hz).2.2.1.symm⟩

theorem isOpen_Ov (i j : Fin D.m) : IsOpen (D.Ov i j) := by
  have h1 : IsOpen (Metric.ball (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹' D.W j) :=
    ((D.psi_cont i).mono D.ball_sub).isOpen_inter_preimage Metric.isOpen_ball (D.hW j).1
  have hc : ContinuousOn (D.G i j)
      (Metric.ball (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹' D.W j) :=
    (D.differentiableOn_comp (D.hW j).2.2.1 i (fun z hz => D.ball_sub hz.1)
      (fun z hz => hz.2)).continuousOn
  have h2 := hc.isOpen_inter_preimage h1 (Metric.isOpen_ball (x := (0 : ℂ)) (ε := D.r))
  have he : D.Ov i j = Metric.ball (0 : ℂ) D.r ∩ (fun z => D.ψ i z b) ⁻¹' D.W j ∩
      D.G i j ⁻¹' Metric.ball (0 : ℂ) D.r := by
    ext z
    rw [D.mem_Ov_iff]
    constructor
    · rintro ⟨a, c, d⟩
      exact ⟨⟨a, c⟩, d⟩
    · rintro ⟨⟨a, c⟩, d⟩
      exact ⟨a, c, d⟩
  rw [he]
  exact h2

theorem G_differentiableOn (i j : Fin D.m) : DifferentiableOn ℂ (D.G i j) (D.Ov i j) :=
  D.differentiableOn_comp (D.hW j).2.2.1 i (fun _ hz => D.ball_sub hz.1)
    (fun _ hz => (D.Ov_spec hz).1)

theorem G_deriv_ne {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j) : deriv (D.G i j) z ≠ 0 := by
  have h1 : DifferentiableAt ℂ (D.G i j) z :=
    (D.G_differentiableOn i j).differentiableAt ((D.isOpen_Ov i j).mem_nhds hz)
  have h2 : DifferentiableAt ℂ (D.G j i) (D.G i j z) :=
    (D.G_differentiableOn j i).differentiableAt ((D.isOpen_Ov j i).mem_nhds (D.Ov_symm hz))
  have h3 : D.G j i ∘ D.G i j =ᶠ[𝓝 z] id := by
    filter_upwards [(D.isOpen_Ov i j).mem_nhds hz] with y hy
    exact (D.Ov_spec hy).2.2.2
  have h4 := deriv.comp z h2 h1
  rw [h3.deriv_eq, deriv_id] at h4
  intro h0
  rw [h0, mul_zero] at h4
  exact one_ne_zero h4

theorem G_cocycle {i j : Fin D.m} (k : Fin D.m) {z : ℂ} (hz : z ∈ D.Ov i j) :
    D.G i k z = D.G j k (D.G i j z) := by
  show D.φ k (D.ψ i z b) = D.φ k (D.ψ j (D.G i j z) b)
  rw [(D.Ov_spec hz).2.2.1]

theorem isOpen_Dom (i : Fin D.m) (j : Fin D.δ) : IsOpen (D.Dom i j) :=
  ((D.psi_cont i).mono D.ball_sub).isOpen_inter_preimage Metric.isOpen_ball (D.hO j)

theorem Xb_differentiableOn (i : Fin D.m) (j : Fin D.δ) :
    DifferentiableOn ℂ (D.Xb i j) (D.Dom i j) :=
  D.differentiableOn_comp (D.hX j) i (fun _ hz => D.ball_sub hz.1) (fun _ hz => hz.2)

theorem Yb_differentiableOn (i : Fin D.m) (j : Fin D.δ) :
    DifferentiableOn ℂ (D.Yb i j) (D.Dom i j) :=
  D.differentiableOn_comp (D.hY j) i (fun _ hz => D.ball_sub hz.1) (fun _ hz => hz.2)

theorem Ax_eq (i : Fin D.m) (j : Fin D.δ) : D.Ax i j = D.Dom i j ∩ D.Xb i j ⁻¹' {0}ᶜ := by
  ext z
  constructor
  · rintro ⟨a, c, d⟩
    exact ⟨⟨a, c⟩, d⟩
  · rintro ⟨⟨a, c⟩, d⟩
    exact ⟨a, c, d⟩

theorem Ay_eq (i : Fin D.m) (j : Fin D.δ) : D.Ay i j = D.Dom i j ∩ D.Yb i j ⁻¹' {0}ᶜ := by
  ext z
  constructor
  · rintro ⟨a, c, d⟩
    exact ⟨⟨a, c⟩, d⟩
  · rintro ⟨⟨a, c⟩, d⟩
    exact ⟨a, c, d⟩

theorem isOpen_Ax (i : Fin D.m) (j : Fin D.δ) : IsOpen (D.Ax i j) := by
  rw [D.Ax_eq]
  exact (D.Xb_differentiableOn i j).continuousOn.isOpen_inter_preimage (D.isOpen_Dom i j)
    isOpen_compl_singleton

theorem isOpen_Ay (i : Fin D.m) (j : Fin D.δ) : IsOpen (D.Ay i j) := by
  rw [D.Ay_eq]
  exact (D.Yb_differentiableOn i j).continuousOn.isOpen_inter_preimage (D.isOpen_Dom i j)
    isOpen_compl_singleton

theorem Ax_sub (i : Fin D.m) (j : Fin D.δ) : D.Ax i j ⊆ D.Dom i j := fun _ h => ⟨h.1, h.2.1⟩

theorem Ay_sub (i : Fin D.m) (j : Fin D.δ) : D.Ay i j ⊆ D.Dom i j := fun _ h => ⟨h.1, h.2.1⟩

/-- On the central fibre the two node coordinates have vanishing product. -/
theorem Xb_mul_Yb {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Dom i j) :
    D.Xb i j z * D.Yb i j z = 0 := by
  have h := D.hprod j _ hz.2
  rw [(D.psi_mem i (D.ball_sub hz.1)).2.1, D.hτb j] at h
  exact h

theorem Ax_inter_Ay (i : Fin D.m) (j : Fin D.δ) : D.Ax i j ∩ D.Ay i j = ∅ := by
  rw [Set.eq_empty_iff_forall_not_mem]
  rintro z ⟨hx, hy⟩
  rcases mul_eq_zero.1 (D.Xb_mul_Yb (D.Ax_sub i j hx)) with h | h
  · exact hx.2.2 h
  · exact hy.2.2 h

end NodalCover

/-- The facts which follow from the chart axioms alone. -/
theorem cover_basic (D : NodalCover F b) :
    (∀ i j, IsOpen (D.Ov i j)) ∧
    (∀ i j, IsOpen (D.Ax i j) ∧ IsOpen (D.Ay i j) ∧ IsOpen (D.Dom i j)) ∧
    (∀ i j, D.Ax i j ⊆ D.Dom i j ∧ D.Ay i j ⊆ D.Dom i j ∧ D.Ax i j ∩ D.Ay i j = ∅) ∧
    (∀ i j, ∀ z' ∈ D.Dom i j, D.Xb i j z' * D.Yb i j z' = 0) ∧
    (∀ i j, DifferentiableOn ℂ (D.Xb i j) (D.Dom i j) ∧
      DifferentiableOn ℂ (D.Yb i j) (D.Dom i j)) ∧
    (∀ i j, DifferentiableOn ℂ (D.G i j) (D.Ov i j)) ∧
    (∀ i j, ∀ z' ∈ D.Ov i j, D.ψ i z' b ∈ D.W j ∧ D.G i j z' ∈ Metric.ball (0 : ℂ) D.r ∧
      D.ψ j (D.G i j z') b = D.ψ i z' b ∧ D.G j i (D.G i j z') = z' ∧ deriv (D.G i j) z' ≠ 0) ∧
    (∀ i j k, ∀ z' ∈ D.Ov i j, D.G i k z' = D.G j k (D.G i j z')) ∧
    (∀ i j, ∀ z' ∈ Metric.ball (0 : ℂ) D.r, D.ψ i z' b ∈ D.W j →
      D.G i j z' ∈ Metric.ball (0 : ℂ) D.r → z' ∈ D.Ov i j) := by
  refine ⟨D.isOpen_Ov, fun i j => ⟨D.isOpen_Ax i j, D.isOpen_Ay i j, D.isOpen_Dom i j⟩,
    fun i j => ⟨D.Ax_sub i j, D.Ay_sub i j, D.Ax_inter_Ay i j⟩,
    fun _ _ _ hz => D.Xb_mul_Yb hz,
    fun i j => ⟨D.Xb_differentiableOn i j, D.Yb_differentiableOn i j⟩,
    D.G_differentiableOn, ?_, fun _ _ k _ hz => D.G_cocycle k hz, ?_⟩
  · intro i j z hz
    obtain ⟨h1, h2, h3, h4⟩ := D.Ov_spec hz
    exact ⟨h1, h2, h3, h4, D.G_deriv_ne hz⟩
  · intro i j z hz hW hG
    exact D.mem_Ov_iff.2 ⟨hz, hW, hG⟩

/-! ## Repaired buffered nodal cover interface

The legacy `NodalCover` above is retained solely for backward compatibility with already completed
modules (`Branch`, `Lift`, `Unique`, `Decompose`). Its `hcov` axiom—requiring finitely many product
chart half-discs to cover the entire smooth locus of a nodal central fibre—is unsatisfiable whenever
the central fibre has a node (see `CoverBufferRegression.old_nodalCover_empty_of_node`), and it
lacks a holomorphic radius buffer `δr < δrPlus` for the node charts.

`BufferedNodalCover` and `BufferedCover` (= `BufferedCousin.WorkingCover`) provide the repaired
contract used by `SOLVE`, `PR_ANALYSIS_DM2-CHARTS-NODE-UNIV-EXIST-SOLVE-LINEAR`, and
`PR_ANALYSIS_DM2-CHARTS-NODE-UNIV-EXIST-SOLVE-NONLINEAR`:
* node charts defined with holomorphic local inverse `Z` on a strictly larger radius `δrPlus > δr`,
  pairwise disjoint and avoiding all marked points;
* working node domains `O j = {z ∈ Oplus j | ‖X j z‖ < δr ∧ ‖Y j z‖ < δr}`;
* true normalization cover `hcov`: every central-fibre point lies either in a product chart
  half-disc `ψ i (ball 0 (1/2)) b` or in an inner nodal disc `y ∈ O j ∧ ‖X j y‖ < δr/2 ∧ ‖Y j y‖ < δr/2`;
* product charts on `ball 0 1` with working radius `3/4 ≤ r < 1`.
-/

/-- Repaired nodal cover with holomorphic radius buffer `δr < δrPlus` and true normalization cover. -/
abbrev BufferedNodalCover (F : CurveFamilyData g n) (b : F.B) : Type :=
  BufferedCousin.BufferedNodalCover F b

/-- Repaired buffered nodal cover equipped with working disc radius `3/4 ≤ r < 1`. -/
abbrev BufferedCover (F : CurveFamilyData g n) (b : F.B) : Type :=
  BufferedCousin.WorkingCover F b

/-- Linearised Cousin data on a repaired buffered cover. -/
abbrev BufferedDat {F : CurveFamilyData g n} {b : F.B} (D : BufferedCover F b) : Type :=
  BufferedCousin.Dat D

/-- Linearised Cousin unknowns on a repaired buffered cover. -/
abbrev BufferedSol {F : CurveFamilyData g n} {b : F.B} (D : BufferedCover F b) : Type :=
  BufferedCousin.Sol D

/-- Basic coordinate facts for a repaired buffered cover. -/
theorem buffered_cover_basic (D : BufferedCover F b) :
    (∀ i j, IsOpen (D.Ov i j)) ∧
    (∀ i j, IsOpen (D.Ax i j) ∧ IsOpen (D.Ay i j) ∧ IsOpen (D.Dom i j)) ∧
    (∀ i j, D.Ax i j ⊆ D.Dom i j ∧ D.Ay i j ⊆ D.Dom i j ∧ D.Ax i j ∩ D.Ay i j = ∅) ∧
    (∀ i j, ∀ z' ∈ D.Dom i j, D.Xb i j z' * D.Yb i j z' = 0) ∧
    (∀ i j, DifferentiableOn ℂ (D.Xb i j) (D.Dom i j) ∧
      DifferentiableOn ℂ (D.Yb i j) (D.Dom i j)) ∧
    (∀ i j, DifferentiableOn ℂ (D.G i j) (D.Ov i j)) ∧
    (∀ i j, ∀ z' ∈ D.Ov i j, D.ψ i z' b ∈ D.W j ∧ D.G i j z' ∈ Metric.ball (0 : ℂ) D.r ∧
      D.ψ j (D.G i j z') b = D.ψ i z' b ∧ D.G j i (D.G i j z') = z' ∧ deriv (D.G i j) z' ≠ 0) ∧
    (∀ i j k, ∀ z' ∈ D.Ov i j, D.G i k z' = D.G j k (D.G i j z')) ∧
    (∀ i j, ∀ z' ∈ Metric.ball (0 : ℂ) D.r, D.ψ i z' b ∈ D.W j →
      D.G i j z' ∈ Metric.ball (0 : ℂ) D.r → z' ∈ D.Ov i j) :=
  BufferedCousin.cover_basic D

/-- Branch nondegeneracy and outer-annulus product chart covering on a repaired buffered cover. -/
theorem buffered_branch_facts (D : BufferedCover F b) :
    (∀ i j, Set.InjOn (D.Xb i j) (D.Ax i j) ∧ Set.InjOn (D.Yb i j) (D.Ay i j)) ∧
    (∀ i j, ∀ z ∈ D.Ax i j, deriv (D.Xb i j) z ≠ 0 ∧ D.Yb i j z = 0) ∧
    (∀ i j, ∀ z ∈ D.Ay i j, deriv (D.Yb i j) z ≠ 0 ∧ D.Xb i j z = 0) ∧
    (∀ (j : Fin D.δ) (ζ : ℂ), D.δr / 2 ≤ ‖ζ‖ → ‖ζ‖ < D.δr →
      (∃ i z, z ∈ D.Ax i j ∧ D.Xb i j z = ζ ∧ D.ψ i z b = D.Z j b ζ 0) ∧
      (∃ i z, z ∈ D.Ay i j ∧ D.Yb i j z = ζ ∧ D.ψ i z b = D.Z j b 0 ζ)) ∧
    (∀ j, (∃ i, (D.Ax i j).Nonempty) ∧ (∃ i, (D.Ay i j).Nonempty)) :=
  BufferedCousin.branch_facts D

end NodalLinear

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

end
