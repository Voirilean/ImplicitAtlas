import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Plumbing
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.RealGerms

/-! The new charts satisfy the original geometric requirements. -/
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

def onto (V : Set Q.B) (R : ℝ) (O : Set Q.T) (X Y : Q.T → ℂ) (τ : Q.B → ℂ) :=
  ∀ t ∈ V, ∀ x y : ℂ, ‖x‖ < R → ‖y‖ < R → x*y = τ t →
    ∃ z ∈ O, Q.F.proj z = t ∧ X z = x ∧ Y z = y

theorem rechart_onto (hs : 0 < s) (hR : s < R)
    (hg : good Q c r s A B V) (ho : onto Q V R O X Y τ) :
    onto Q V r (patch Q c O V s r X Y A B) (change Q c X Y A B) (change Q c Y X B A)
      (newParameter Q c τ A B) := by
  intro t ht x y hx hy he
  obtain ⟨u,w,hu,hw,huw,h₁,h₂⟩ := (hg t ht).2.onto hs hx hy (t := τ t) he
  obtain ⟨z,hz,hp,hx',hy'⟩ := ho _ ht u w (hu.trans hR) (hw.trans hR) huw
  have hx0 : change Q c X Y A B z = x := by rw [change,hx',hy',hp,h₁]
  have hy0 : change Q c Y X B A z = y := by rw [change,hy',hx',hp,h₂]
  refine ⟨z,⟨⟨hz,hp.symm ▸ ht,?_,?_⟩,?_,?_⟩,hp,hx0,hy0⟩
  · rwa [hx']
  · rwa [hy']
  · rwa [hx0]
  · rwa [hy0]

theorem rechart (hs : 0 < s) (hv : IsOpen V)
    (hg : good Q c r s A B V) (ho : raw Q O X Y τ) :
    raw Q (patch Q c O V s r X Y A B) (change Q c X Y A B) (change Q c Y X B A)
      (newParameter Q c τ A B) := by
  obtain ⟨ho,hx,hy,hp,hi,hn⟩ := ho
  have hh := fun y (hm : y ∈ domain Q O V s X Y) => change_hol Q c ho hs hx hy hg hm
  refine ⟨?_,fun y hy => (hh y hy.1).1.contMDiffWithinAt,
    fun y hy => (hh y hy.1).2.contMDiffWithinAt,?_,?_,?_⟩
  · have h : ContinuousOn (fun y => (change Q c X Y A B y,change Q c Y X B A y))
        (domain Q O V s X Y) := fun y hm =>
      ((hh y hm).1.continuousAt.prod (hh y hm).2.continuousAt).continuousWithinAt
    have he : patch Q c O V s r X Y A B = domain Q O V s X Y ∩
        (fun y => (change Q c X Y A B y,change Q c Y X B A y)) ⁻¹' (ball 0 r ×ˢ ball 0 r) := by
      ext y
      simp only [patch,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_prod,mem_ball_zero_iff]
    rw [he]
    exact h.isOpen_inter_preimage (domain_open Q ho hv hx hy) (isOpen_ball.prod isOpen_ball)
  · rintro y ⟨⟨hy,hv,hx,hy'⟩,_⟩
    have hu := (hg _ hv).2
    rw [change,change,turn_product hu.1 hu.2.1 hx hy',hp y hy,newParameter,factor,multiplier]
  · rintro y ⟨⟨hy,hv,hx,hy'⟩,_⟩ z ⟨⟨hz,_,hu,hw⟩,_⟩ he h₁ h₂
    unfold change at h₁ h₂
    rw [← he] at h₁ h₂
    obtain ⟨h₁,h₂⟩ := (hg _ hv).2.inj hx hy' hu hw h₁ h₂
    exact hi y hy z hz he h₁ h₂
  rintro y ⟨⟨hy,hv,hx,hy'⟩,_⟩
  have hu := (hg _ hv).2
  rw [hn y hy,change,change,action_zero hu.1 hu.2.1 hs hx hy',action_zero hu.2.1 hu.1 hs hy' hx]

theorem newParameter_hol (hs : 0 < s) (hv : IsOpen V)
    (hg : good Q c r s A B V)
    (hτ : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω τ V) :
    ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (newParameter Q c τ A B) V := by
  intro t ht
  obtain ⟨hp,ha,hb,_⟩ := hg _ ht
  have h : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × BaseModel g n) ω
      (fun t => ((0 : ℂ),param Q c t)) t := contMDiffAt_const.prod_mk_space hp
  have hA := (ha _ (mem_ball_self hs)).1.contDiffAt.contMDiffAt.comp t h
  have hB := (hb _ (mem_ball_self hs)).1.contDiffAt.contMDiffAt.comp t h
  exact ((hτ.contMDiffAt (hv.mem_nhds ht)).mul
    ((contMDiffAt_const.sub hA).mul (contMDiffAt_const.sub hB))).contMDiffWithinAt

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
