import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.GlueSource

/-! One neighbourhood for the transformed charts, the base map and all the overlap identities. -/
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

    {O : Fin D.δ → Set Q.T} {N : Set Q.B} {s : ℝ}

def works (O : Fin D.δ → Set Q.T) (ψ : Fin D.m → ℂ → Q.B → Q.T)
    (X Y : Fin D.δ → Q.T → ℂ) (τ : Fin D.δ → Q.B → ℂ)
    (a : BaseModel g n → BaseModel g n)
    (U : Fin D.m → ℂ × BaseModel g n → ℂ) (A B : Fin D.δ → ℂ × BaseModel g n → ℂ)
    (r s : ℝ) (t : Q.B) :=
  onBase D Q (baseMap D Q c a) t ∧
  (∀ i, onDisc Q (smoothMap Q c (U i)) t) ∧
  (∀ j, D.τ j (baseMap D Q c a t) = newParameter Q c (τ j) (A j) (B j) t) ∧
  (ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (param Q c) t ∧
    ∀ j, usable r s (A j) (B j) (param Q c t)) ∧
  (∀ i j, discEq D Q ψ (baseMap D Q c a) (fun i => smoothMap Q c (U i)) i j t) ∧
  ∀ i j, ∀ z ∈ closedBall (0 : ℂ) (3/4), ψ i z t ∈ O j →
    ‖X j (ψ i z t)‖ < s → ‖Y j (ψ i z t)‖ < s →
    reads D j (imagePoint D Q c a U i z t) (baseMap D Q c a t)
        (change Q c (X j) (Y j) (A j) (B j) (ψ i z t))
        (change Q c (Y j) (X j) (B j) (A j) (ψ i z t))

set_option maxHeartbeats 1000000 in
theorem works_near (h : analyticSolution D (Ψ' Q c ψ) φ X Y (fun j => τ j ∘ coord Q c) a U A B)
    (hc : discs D Q c V W φ ψ) (he : matched D Q c e ψ)
    (hl : linked D Q c e O X Y)
    (hN : IsOpen N) (hcN : c ∈ N)
    (hi : Smoothing.inverseData Q N D.δrPlus O X Y τ)
    (hτ : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ j) N)
    (ho : ∀ j, raw Q (O j) (X j) (Y j) (τ j))
    {r : ℝ} (hr : 3/4 < D.r) (hd : 0 < r) (hrs : r < s) (hs : s < D.δr) :
    ∀ᶠ t in 𝓝 c, works D Q c O ψ X Y τ a U A B r s t := by
  have hd₁ : ∀ᶠ t in 𝓝 c, ∀ i, onDisc Q (smoothMap Q c (U i)) t :=
    eventually_all.mpr (fun i => smooth_near Q c hr (h.2.1 i))
  have hd₂ : ∀ᶠ t in 𝓝 c, ∀ j, D.τ j (baseMap D Q c a t) =
      newParameter Q c (τ j) (A j) (B j) t :=
    eventually_all.mpr (fun j => parameter_read D Q c h j)
  have hd₃ : ∀ᶠ t in 𝓝 c, ∀ j, usable r s (A j) (B j) (param Q c t) :=
    eventually_all.mpr (fun j => (param_tendsto Q c).eventually
      (eventually_usable (h.2.2.1 j) (h.2.2.2.1 j) (hd.trans hrs) hrs hs))
  have hd₄ : ∀ᶠ t in 𝓝 c, ∀ i j,
      discEq D Q ψ (baseMap D Q c a) (fun i => smoothMap Q c (U i)) i j t :=
    eventually_all.mpr (fun i => eventually_all.mpr
      (fun j => disc_agreement D Q c e h hc he hr i j))
  have hd₅ : ∀ᶠ t in 𝓝 c, ∀ i j, ∀ z ∈ closedBall (0 : ℂ) (3/4), ψ i z t ∈ O j →
      ‖X j (ψ i z t)‖ < s → ‖Y j (ψ i z t)‖ < s →
      reads D j (imagePoint D Q c a U i z t) (baseMap D Q c a t)
        (change Q c (X j) (Y j) (A j) (B j) (ψ i z t))
        (change Q c (Y j) (X j) (B j) (A j) (ψ i z t)) :=
    eventually_all.mpr (fun i => eventually_all.mpr
      (fun j => node_read D Q c e h hc he hl hN hcN hi hr hs i j
        ((hτ j).continuousOn.continuousAt (hN.mem_nhds hcN)) (ho j)))
  filter_upwards [base_near D Q c h.1.1 h.1.2,hd₁,hd₂,param_near Q c,hd₃,hd₄,hd₅]
    with t ht h₁ h₂ hp h₃ h₄ h₅
  exact ⟨ht,h₁,h₂,⟨hp.1,h₃⟩,h₄,h₅⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
