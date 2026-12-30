import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Turn
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Recenter

/-! Reparametrizing an actual plumbing chart on the source total space. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
open Buffer Interpolation Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

variable (Q : CurveFamilyData g n) (c : Q.B)
    {O : Set Q.T} {X Y : Q.T → ℂ} {τ : Q.B → ℂ} {V : Set Q.B}
    {A B : ℂ × BaseModel g n → ℂ} {R r s : ℝ}

def change (X Y : Q.T → ℂ) (A B : ℂ × BaseModel g n → ℂ) (y : Q.T) :=
  action A B (X y) (Y y) (param Q c (Q.F.proj y))

def raw (O : Set Q.T) (X Y : Q.T → ℂ) (τ : Q.B → ℂ) :=
  IsOpen O ∧
  ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω X O ∧
  ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Y O ∧
  (∀ y ∈ O, X y * Y y = τ (Q.F.proj y)) ∧
  (∀ y ∈ O, ∀ z ∈ O, Q.F.proj y = Q.F.proj z → X y = X z → Y y = Y z → y = z) ∧
  ∀ y ∈ O, (y ∉ Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔ X y = 0 ∧ Y y = 0)

def domain (O : Set Q.T) (V : Set Q.B) (s : ℝ) (X Y : Q.T → ℂ) :=
  {y | y ∈ O ∧ Q.F.proj y ∈ V ∧ ‖X y‖ < s ∧ ‖Y y‖ < s}

def patch (O : Set Q.T) (V : Set Q.B) (s r : ℝ) (X Y : Q.T → ℂ)
    (A B : ℂ × BaseModel g n → ℂ) :=
  {y | y ∈ domain Q O V s X Y ∧ ‖change Q c X Y A B y‖ < r ∧ ‖change Q c Y X B A y‖ < r}

def good (r s : ℝ) (A B : ℂ × BaseModel g n → ℂ) (V : Set Q.B) :=
  ∀ t ∈ V, ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (param Q c) t ∧
    usable r s A B (param Q c t)

theorem domain_open (ho : IsOpen O) (hv : IsOpen V)
    (hx : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω X O)
    (hy : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Y O) :
    IsOpen (domain Q O V s X Y) := by
  have hh : IsOpen (O ∩ (fun z => (X z,Y z)) ⁻¹' (ball 0 s ×ˢ ball 0 s)) :=
    (hx.continuousOn.prod hy.continuousOn).isOpen_inter_preimage ho (isOpen_ball.prod isOpen_ball)
  have he : domain Q O V s X Y =
      (O ∩ (fun z => (X z,Y z)) ⁻¹' (ball 0 s ×ˢ ball 0 s)) ∩ Q.F.proj ⁻¹' V := by
    ext y
    simp only [domain,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_prod,mem_ball_zero_iff]
    tauto
  rw [he]
  exact hh.inter (hv.preimage Q.F.proj_continuous)

theorem change_hol (ho : IsOpen O) (hs : 0 < s)
    (hx : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω X O)
    (hy : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Y O)
    (hg : good Q c r s A B V) {y : Q.T} (hm : y ∈ domain Q O V s X Y) :
    ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (change Q c X Y A B) y ∧
    ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (change Q c Y X B A) y := by
  obtain ⟨hp,ha,hb,_⟩ := hg _ hm.2.1
  have h := turn_an ha hb hs (p := (X y,Y y))
    (ball_pair.mpr ⟨mem_ball_zero_iff.mpr hm.2.2.1,mem_ball_zero_iff.mpr hm.2.2.2⟩)
  have hd : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, (ℂ × ℂ) × BaseModel g n) ω
      (fun z => ((X z,Y z),param Q c (Q.F.proj z))) y :=
    ((hx.contMDiffAt (ho.mem_nhds hm.1)).prod_mk_space
      (hy.contMDiffAt (ho.mem_nhds hm.1))).prod_mk_space (hp.comp y (Q.hol y))
  exact ⟨(analyticAt_fst.comp h).contDiffAt.contMDiffAt.comp y hd,
    (analyticAt_snd.comp h).contDiffAt.contMDiffAt.comp y hd⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
