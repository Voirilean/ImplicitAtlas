import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.RealGerms

/-! Smooth disc coordinates on a uniform open base neighbourhood. -/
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
    {V : Set Q.B} {W : Fin D.m → Set Q.T}
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val)

def discs (V : Set Q.B) (W : Fin D.m → Set Q.T)
    (φ : Fin D.m → Q.T → ℂ) (ψ : Fin D.m → ℂ → Q.B → Q.T) :=
  IsOpen V ∧ c ∈ V ∧ ∀ i, IsOpen (W i) ∧ W i ⊆ Q.F.proj ⁻¹' V ∧
    ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
    ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
      (fun p : ℂ × Q.B => ψ i p.1 p.2) (ball (0 : ℂ) 1 ×ˢ V) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ∀ t ∈ V,
      ψ i z t ∈ W i ∧ Q.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
    ∀ y ∈ W i, φ i y ∈ ball (0 : ℂ) 1 ∧ ψ i (φ i y) (Q.F.proj y) = y

def matched (ψ : Fin D.m → ℂ → Q.B → Q.T) :=
  ∀ i, ∀ z ∈ ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
    (F.realise b x).val = D.ψ i z b → (Q.realise c (e.hom x)).val = ψ i z c

theorem disc_cont (hc : discs D Q c V W φ ψ)
    (i : Fin D.m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContinuousAt (fun p : ℂ × Q.B => ψ i p.1 p.2) (z,c) :=
  (hc.2.2 i).2.2.2.1.continuousOn.continuousAt
    ((isOpen_ball.prod hc.1).mem_nhds (mk_mem_prod hz hc.2.1))

theorem central_injective (he : matched D Q c e ψ)
    (i j : Fin D.m) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1)
    (h : ψ i z c = ψ j w c) : D.ψ i z b = D.ψ j w b := by
  obtain ⟨x,hx⟩ := exists_realise (F := F) (b := b) (D.ψ i z b) (D.psi_mem i hz).2.1
  obtain ⟨y,hy⟩ := exists_realise (F := F) (b := b) (D.ψ j w b) (D.psi_mem j hw).2.1
  have heq : x = y := e.hom.injective ((Q.realise c).injective
    (Subtype.ext ((he i z hz x hx).trans (h.trans (he j w hw y hy).symm))))
  rw [← hx,← hy,heq]

theorem image_proj (h : analyticSolution D (Ψ' Q c ψ) φ X Y (fun j => τ j ∘ coord Q c) a U A B)
    (i : Fin D.m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r) :
    ∀ᶠ p in 𝓝 (z,c), F.F.proj (imagePoint D Q c a U i p.1 p.2) = baseMap D Q c a p.2 := by
  have ht : Tendsto (fun p : ℂ × Q.B => smoothMap Q c (U i) p.1 p.2) (𝓝 (z,c)) (𝓝 z) := by
    simpa only [(h.2.1 i z hz).2] using
      (h.2.1 i z hz).1.continuousAt.tendsto.comp (along_param Q c z)
  filter_upwards [ht (isOpen_ball.mem_nhds (D.ball_sub hz)),
    (show ContinuousAt Prod.snd (z,c) from continuousAt_snd).eventually
      (base_near D Q c h.1.1 h.1.2)] with p hp hq
  exact ((D.hW i).2.2.2.2.1 _ hp _ hq.2.1).2.1

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
