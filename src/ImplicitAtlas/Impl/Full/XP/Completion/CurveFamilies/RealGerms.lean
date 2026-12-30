import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Recenter
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Turn

/-! Overlap identities expressed in the actual source and target charts. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
open Buffer Interpolation Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

variable (Q : CurveFamilyData g n) (c : Q.B)
    {a : BaseModel g n → BaseModel g n}
    {U : Fin D.m → ℂ × BaseModel g n → ℂ} {A B : Fin D.δ → ℂ × BaseModel g n → ℂ}
    {X Y : Fin D.δ → Q.T → ℂ} {τ : Fin D.δ → Q.B → ℂ}
    {φ : Fin D.m → Q.T → ℂ} {ψ : Fin D.m → ℂ → Q.B → Q.T}

def imagePoint (a : BaseModel g n → BaseModel g n) (U : Fin D.m → ℂ × BaseModel g n → ℂ)
    (i : Fin D.m) (z : ℂ) (t : Q.B) := D.ψ i (smoothMap Q c (U i) z t) (baseMap D Q c a t)

theorem image_central (h : analyticSolution D (Ψ' Q c ψ) φ X Y (fun j => τ j ∘ coord Q c) a U A B)
    (i : Fin D.m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r) :
    imagePoint D Q c a U i z c = D.ψ i z b := by
  rw [imagePoint,base_centre D Q c h.1.2,smoothMap,param_zero,(h.2.1 i z hz).2]

theorem image_cont (h : analyticSolution D (Ψ' Q c ψ) φ X Y (fun j => τ j ∘ coord Q c) a U A B)
    (i : Fin D.m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r) :
    ContinuousAt (fun p : ℂ × Q.B => imagePoint D Q c a U i p.1 p.2) (z,c) := by
  have hz' := D.ball_sub hz
  have ht : Tendsto (fun p : ℂ × Q.B => smoothMap Q c (U i) p.1 p.2) (𝓝 (z,c)) (𝓝 z) := by
    simpa only [(h.2.1 i z hz).2] using
      (h.2.1 i z hz).1.continuousAt.tendsto.comp (along_param Q c z)
  have hf : Tendsto (baseMap D Q c a) (𝓝 c) (𝓝 b) := by
    simpa only [base_centre D Q c h.1.2] using
      (base_near D Q c h.1.1 h.1.2).self_of_nhds.1.continuousAt.tendsto
  have hc := (D.hW i).2.2.2.1.continuousOn.continuousAt
    ((isOpen_ball.prod D.hV).mem_nhds (mk_mem_prod hz' D.hbV))
  simp only [ContinuousAt,image_central D Q c h i hz]
  exact hc.tendsto.comp (ht.prod_mk_nhds (hf.comp continuousAt_snd.tendsto))

theorem smooth_read (h : analyticSolution D (Ψ' Q c ψ) φ X Y (fun j => τ j ∘ coord Q c) a U A B)
    (i j : Fin D.m) {z : ℂ} (hz : z ∈ D.Ov i j) :
    ∀ᶠ p in 𝓝 (z,c), D.φ j (imagePoint D Q c a U i p.1 p.2) =
      smoothMap Q c (U j) (φ j (ψ i p.1 p.2)) p.2 := by
  have he := h.2.2.2.2.2.2.1 i j z hz
  filter_upwards [(along_param Q c z).eventually he,
    (show ContinuousAt Prod.snd (z,c) from continuousAt_snd).eventually (param_near Q c)]
    with p hp ht
  simp only [Ψ',ht.2] at hp
  exact hp

theorem axis_read (h : analyticSolution D (Ψ' Q c ψ) φ X Y (fun j => τ j ∘ coord Q c) a U A B)
    (i : Fin D.m) (j : Fin D.δ) {z : ℂ} (hz : z ∈ D.Ax i j) :
    ∀ᶠ p in 𝓝 (z,c), D.X j (imagePoint D Q c a U i p.1 p.2) =
      action (A j) (B j) (X j (ψ i p.1 p.2)) (Y j (ψ i p.1 p.2)) (param Q c p.2) := by
  have he := h.2.2.2.2.2.2.2.1 i j z hz
  filter_upwards [(along_param Q c z).eventually he,
    (show ContinuousAt Prod.snd (z,c) from continuousAt_snd).eventually (param_near Q c)]
    with p hp ht
  simp only [Ψ',ht.2] at hp
  exact hp

theorem other_read (h : analyticSolution D (Ψ' Q c ψ) φ X Y (fun j => τ j ∘ coord Q c) a U A B)
    (i : Fin D.m) (j : Fin D.δ) {z : ℂ} (hz : z ∈ D.Ay i j) :
    ∀ᶠ p in 𝓝 (z,c), D.Y j (imagePoint D Q c a U i p.1 p.2) =
      action (B j) (A j) (Y j (ψ i p.1 p.2)) (X j (ψ i p.1 p.2)) (param Q c p.2) := by
  have he := h.2.2.2.2.2.2.2.2 i j z hz
  filter_upwards [(along_param Q c z).eventually he,
    (show ContinuousAt Prod.snd (z,c) from continuousAt_snd).eventually (param_near Q c)]
    with p hp ht
  simp only [Ψ',ht.2] at hp
  exact hp

def newParameter (τ : Q.B → ℂ) (A B : ℂ × BaseModel g n → ℂ) (t : Q.B) :=
  τ t * multiplier A B (param Q c t)

theorem parameter_read (h : analyticSolution D (Ψ' Q c ψ) φ X Y (fun j => τ j ∘ coord Q c) a U A B) (j : Fin D.δ) :
    ∀ᶠ t in 𝓝 c, D.τ j (baseMap D Q c a t) = newParameter Q c (τ j) (A j) (B j) t := by
  have he := h.2.2.2.2.2.1 j
  filter_upwards [(param_tendsto Q c).eventually he,param_near Q c] with t ht hp
  simp only [Function.comp_apply,hp.2] at ht
  exact ht

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
