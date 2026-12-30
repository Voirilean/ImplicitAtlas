import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Normalized
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.UniformInverse

/-! Uniform coordinates on a plumbing bidisc with smaller working radius. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink

open Interpolation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A B : ℂ × V → ℂ} {R r s : ℝ} {v : V}

def regular (R : ℝ) (A : ℂ × V → ℂ) :=
  ∀ x ∈ ball (0 : ℂ) R, AnalyticAt ℂ A (x,0) ∧ A (x,0) = 0

def unitOn (r : ℝ) (A : ℂ × V → ℂ) (v : V) :=
  ∀ x ∈ ball (0 : ℂ) r, AnalyticAt ℂ A (x,v) ∧ A (x,v) ≠ 1

def turn (A B : ℂ × V → ℂ) (p : (ℂ × ℂ) × V) :=
  (action A B p.1.1 p.1.2 p.2,action B A p.1.2 p.1.1 p.2)

def usable (r s : ℝ) (A B : ℂ × V → ℂ) (v : V) :=
  unitOn s A v ∧ unitOn s B v ∧
  InjOn (fun z => turn A B (z,v)) (ball (0 : ℂ × ℂ) s) ∧
  ∀ z ∈ ball (0 : ℂ × ℂ) r, ∃ w ∈ ball (0 : ℂ × ℂ) s, turn A B (w,v) = z

theorem eventually_unit (h : regular R A) (hr : s < R) :
    ∀ᶠ v in 𝓝 (0 : V), unitOn s A v := by
  have hs : ∀ᶠ v in 𝓝 (0 : V), ∀ x ∈ closedBall (0 : ℂ) s,
      AnalyticAt ℂ A (x,v) ∧ A (x,v) ≠ 1 := by
    refine uniform (isCompact_closedBall _ _) (fun x v => AnalyticAt ℂ A (x,v) ∧ A (x,v) ≠ 1) ?_
    intro x hx
    obtain ⟨ha,h0⟩ := h x (closedBall_subset_ball hr hx)
    exact ha.eventually_analyticAt.and (ha.continuousAt.eventually_ne (by rw [h0];exact zero_ne_one))
  exact hs.mono fun _ hv _ hx => hv _ (ball_subset_closedBall hx)

theorem ball_pair {p : ℂ × ℂ} : p ∈ ball (0 : ℂ × ℂ) R ↔
    p.1 ∈ ball (0 : ℂ) R ∧ p.2 ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,mem_ball_zero_iff,mem_ball_zero_iff]

theorem fixed (ha : regular R A) (hb : regular R B) (hr : 0 < R)
    {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) R) : turn A B (p,0) = p := by
  obtain ⟨hx,hy⟩ := ball_pair.mp hp
  simp only [turn,action,BranchUnit.X,(ha _ hx).2,(hb _ hy).2,
    (ha _ (mem_ball_self hr)).2,(hb _ (mem_ball_self hr)).2,sub_zero,mul_one,div_one,Prod.mk.eta]

theorem component {X Y : (ℂ × ℂ) × V → ℂ} {p : (ℂ × ℂ) × V}
    (hx : AnalyticAt ℂ X p) (hy : AnalyticAt ℂ Y p)
    (ha : AnalyticAt ℂ A (X p,p.2)) (hb : AnalyticAt ℂ B (Y p,p.2))
    (h0 : AnalyticAt ℂ B (0,p.2)) (hne : B (Y p,p.2) ≠ 1) :
    AnalyticAt ℂ (fun q => action A B (X q) (Y q) q.2) p := by
  have h₁ := ha.comp (f := fun q => (X q,q.2)) (hx.prod analyticAt_snd)
  have h₂ := hb.comp (f := fun q => (Y q,q.2)) (hy.prod analyticAt_snd)
  have h₃ := h0.comp (f := fun q : (ℂ × ℂ) × V => (0,q.2)) (analyticAt_const.prod analyticAt_snd)
  exact hx.mul (((analyticAt_const.sub h₁).mul (analyticAt_const.sub h₃)).div
    (analyticAt_const.sub h₂) (sub_ne_zero.mpr hne.symm))

theorem turn_an (ha : unitOn s A v) (hb : unitOn s B v) (hs : 0 < s)
    {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) s) : AnalyticAt ℂ (turn A B) (p,v) := by
  obtain ⟨hx,hy⟩ := ball_pair.mp hp
  have h₁ : AnalyticAt ℂ (fun q : (ℂ × ℂ) × V => q.1.1) (p,v) := analyticAt_fst.comp analyticAt_fst
  have h₂ : AnalyticAt ℂ (fun q : (ℂ × ℂ) × V => q.1.2) (p,v) := analyticAt_snd.comp analyticAt_fst
  exact (component h₁ h₂ (ha _ hx).1 (hb _ hy).1 (hb _ (mem_ball_self hs)).1 (hb _ hy).2).prod
    (component h₂ h₁ (hb _ hy).1 (ha _ hx).1 (ha _ (mem_ball_self hs)).1 (ha _ hx).2)

theorem eventually_usable [FiniteDimensional ℂ V] (ha : regular R A) (hb : regular R B) (hs : 0 < s)
    (hr : r < s) (hR : s < R) : ∀ᶠ v in 𝓝 (0 : V), usable r s A B v := by
  have h₁ : unitOn R A 0 := fun x hx => ⟨(ha x hx).1,by rw [(ha x hx).2];exact zero_ne_one⟩
  have h₂ : unitOn R B 0 := fun x hx => ⟨(hb x hx).1,by rw [(hb x hx).2];exact zero_ne_one⟩
  have h : ∀ p ∈ closedBall (0 : ℂ × ℂ) s, AnalyticAt ℂ (turn A B) (p,0) :=
    fun _ hp => turn_an h₁ h₂ (hs.trans hR) (closedBall_subset_ball hR hp)
  have he : ∀ p ∈ closedBall (0 : ℂ × ℂ) s, ∀ᶠ q in 𝓝 p, turn A B (q,0) = q := by
    intro p hp
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hR hp)] with q hq
    exact fixed ha hb (hs.trans hR) hq
  have hi := injective (isCompact_closedBall _ _) h he
  have hu := covers (G := turn A B) (isCompact_closedBall _ _) isOpen_ball
    (show closedBall (0 : ℂ × ℂ) r ⊆ ball 0 s from closedBall_subset_ball hr)
    (fun _ hp => h _ (closedBall_subset_closedBall hr.le hp))
    (fun _ hp => he _ (closedBall_subset_closedBall hr.le hp))
  filter_upwards [eventually_unit ha hR,eventually_unit hb hR,hi,hu] with v hA hB hinj hu'
  exact ⟨hA,hB,hinj.mono ball_subset_closedBall,fun _ hp => hu' _ (ball_subset_closedBall hp)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
