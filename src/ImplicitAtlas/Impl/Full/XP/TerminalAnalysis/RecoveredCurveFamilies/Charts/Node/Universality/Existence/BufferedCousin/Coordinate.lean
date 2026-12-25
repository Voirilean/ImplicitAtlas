import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Datum

/-!
# Working cover for the buffered nodal Cousin problem

`WorkingCover F b` adds to a `BufferedNodalCover` a radius `3/4 ≤ r < 1` for the central discs.
The node branches are read on the working domains `O j ⊆ Oplus j`; the exact inverse of the node
coordinates on the open working bidisc is the restriction of the inverse on the larger one.  The
central discs cover every point of the central fibre outside all inner nodal discs of radius
`δr / 2`; nothing is claimed about covering the whole smooth locus.

The derived objects (overlaps, transition functions, the Kodaira–Spencer cochain, the branch
discs) and the data types of the linear problem are defined here.

Kodaira–Spencer, Acta Math. 100 (1958); Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

variable {g n : ℕ}

/-- A buffered nodal cover together with the radius of the central discs. -/
structure WorkingCover (F : CurveFamilyData g n) (b : F.B) extends BufferedNodalCover F b where
  r : ℝ
  r_lo : 3/4 ≤ r
  r_hi : r < 1

namespace WorkingCover

variable {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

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

end WorkingCover

variable {F : CurveFamilyData g n} {b : F.B}

/-- The data of the linear problem. -/
structure Dat (D : WorkingCover F b) where
  θ : Fin D.m → Fin D.m → ℂ → ℂ
  θx : Fin D.m → Fin D.δ → ℂ → ℂ
  θy : Fin D.m → Fin D.δ → ℂ → ℂ
  s : Fin D.δ → ℂ

/-- The unknowns of the linear problem. -/
structure Sol (D : WorkingCover F b) where
  v : BaseModel g n
  w : Fin D.m → ℂ → ℂ
  u : Fin D.δ → ℂ → ℂ
  uy : Fin D.δ → ℂ → ℂ

namespace WorkingCover

variable (D : WorkingCover F b)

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

/-! ## Restriction to the working domains -/

theorem O_subset (j : Fin D.δ) : D.O j ⊆ D.Oplus j := by
  intro z hz
  rw [D.hO_eq j] at hz
  exact hz.1

theorem work_bound {j : Fin D.δ} {z : F.T} (hz : z ∈ D.O j) :
    ‖D.X j z‖ < D.δr ∧ ‖D.Y j z‖ < D.δr := by
  rw [D.hO_eq j] at hz
  exact hz.2

/-- The exact inverse of the node coordinates on the open working bidisc. -/
theorem work_inverse (j : Fin D.δ) (a : F.B) (ha : a ∈ D.Vn) (x y : ℂ) (hx : ‖x‖ < D.δr)
    (hy : ‖y‖ < D.δr) (hxy : x * y = D.τ j a) :
    D.Z j a x y ∈ D.O j ∧ F.F.proj (D.Z j a x y) = a ∧
      D.X j (D.Z j a x y) = x ∧ D.Y j (D.Z j a x y) = y := by
  obtain ⟨hmem, hp, hX, hY⟩ :=
    D.hinverse j a ha x y (hx.trans D.hδr_lt) (hy.trans D.hδr_lt) hxy
  refine ⟨?_, hp, hX, hY⟩
  rw [D.hO_eq j]
  exact ⟨hmem, by rw [hX]; exact hx, by rw [hY]; exact hy⟩

/-- A point of the central fibre outside all inner nodal discs lies on a central disc. -/
theorem exists_exterior_disc (y : F.T) (hy : F.F.proj y = b)
    (hout : ∀ j, ¬ (y ∈ D.O j ∧ ‖D.X j y‖ < D.δr / 2 ∧ ‖D.Y j y‖ < D.δr / 2)) :
    ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) D.r, D.ψ i z b = y := by
  rcases D.hcov y hy with ⟨i, z, hz, h⟩ | ⟨j, hj⟩
  · have hr := D.r_lo
    exact ⟨i, z, Metric.ball_subset_ball (by linarith) hz, h⟩
  · exact absurd hj (hout j)

/-- The working inverse on overlaps of node coordinates is the identity. -/
theorem work_inverse_left {j : Fin D.δ} {z : F.T} (hz : z ∈ D.O j) :
    D.Z j (F.F.proj z) (D.X j z) (D.Y j z) = z := by
  have hzp := D.O_subset j hz
  have hb := D.work_bound hz
  have h := D.work_inverse j (F.F.proj z) (D.hproj j z hzp) (D.X j z) (D.Y j z) hb.1 hb.2
    (D.hprod j z hzp)
  exact D.hinj j _ (D.O_subset j h.1) z hzp h.2.1 h.2.2.1 h.2.2.2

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
  D.differentiableOn_comp ((D.hX j).mono (D.O_subset j)) i (fun _ hz => D.ball_sub hz.1) (fun _ hz => hz.2)

theorem Yb_differentiableOn (i : Fin D.m) (j : Fin D.δ) :
    DifferentiableOn ℂ (D.Yb i j) (D.Dom i j) :=
  D.differentiableOn_comp ((D.hY j).mono (D.O_subset j)) i (fun _ hz => D.ball_sub hz.1) (fun _ hz => hz.2)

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
  have h := D.hprod j _ (D.O_subset j hz.2)
  rw [(D.psi_mem i (D.ball_sub hz.1)).2.1, D.hτb j] at h
  exact h

theorem Ax_inter_Ay (i : Fin D.m) (j : Fin D.δ) : D.Ax i j ∩ D.Ay i j = ∅ := by
  rw [Set.eq_empty_iff_forall_not_mem]
  rintro z ⟨hx, hy⟩
  rcases mul_eq_zero.1 (D.Xb_mul_Yb (D.Ax_sub i j hx)) with h | h
  · exact hx.2.2 h
  · exact hy.2.2 h

end WorkingCover

/-- The facts which follow from the chart axioms alone. -/
theorem cover_basic (D : WorkingCover F b) :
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


/-- Every stable nodal fibre admits a working cover. -/
theorem exists_working_cover (hg : stableRange g n) (F : CurveFamilyData g n) (b : F.B)
    (hne : (F.obj b).val.curve.nodes.Nonempty) (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val) : Nonempty (WorkingCover F b) := by
  obtain ⟨D, -⟩ := exists_buffered_nodal_cover g n hg F b hne Q c e
  exact ⟨{ toBufferedNodalCover := D, r := 3/4, r_lo := le_refl _, r_hi := by norm_num }⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

end
