import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JetSum
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LineHomogeneity

/-! Holomorphic sums on discs and both branches of the node. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

def controlled (x : BaseModel g n → ℕ → Sol D) (C : ℝ) :=
  bounded D x C ∧ (∀ v k, D.Adm (x v k)) ∧
    ∀ k, homogeneousSolution D (k+1) (fun v => x v k)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {r C : ℝ} {a : V → ℕ → ℂ → ℂ}

def regularSum (r : ℝ) (a : V → ℕ → ℂ → ℂ) :=
  (∀ k, regularField (k+1) r (fun v => a v k)) ∧
  ∃ C : ℝ, ∀ k, ∀ z ∈ ball (0 : ℂ) r, ∀ v ∈ closedBall (0 : V) 1, ‖a v k z‖ ≤ C

theorem regularSum.sum (ha : regularSum r a) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    AnalyticAt ℂ (sumField a) (z,0) ∧ sumField a (z,0) = 0 := by
  obtain ⟨hu,C,hb⟩ := ha
  exact ⟨sum_field_an hu hb _ ⟨hz,mem_ball_self (by norm_num)⟩,sum_field_origin hu hz⟩

theorem regularSum.agree (ha : regularSum r a)
    {v : V} (hv : v ∈ closedBall (0 : V) 1) (m : ℕ)
    {w : ℂ → ℂ} (hw : AnalyticAt ℂ w 0) (hw0 : w 0 ∈ ball (0 : ℂ) r) :
    jet m (fun t : ℂ => sumField a (w t,t • v)) (fun t => poly m (fun k => a v k (w t)) t) 0 := by
  obtain ⟨hu,C,hb⟩ := ha
  exact jet_field hu hb hv m hw hw0

def origin (x : BaseModel g n → ℕ → Sol D) := sum (fun v k => (x v k).v)
def chart (x : BaseModel g n → ℕ → Sol D) (i : Fin D.m) (p : ℂ × BaseModel g n) :=
  p.1 - sumField (fun v k => (x v k).w i) p
def slope (a : V → ℕ → ℂ → ℂ) := sumField (fun v k => dslope (a v k) 0)
def first (x : BaseModel g n → ℕ → Sol D) (j : Fin D.δ) := slope (fun v k => (x v k).u j)
def second (x : BaseModel g n → ℕ → Sol D) (j : Fin D.δ) := slope (fun v k => (x v k).uy j)

variable {x : BaseModel g n → ℕ → Sol D}
theorem controlled.w (h : controlled D x C) (i : Fin D.m) :
    regularSum D.r (fun v k => (x v k).w i) :=
  ⟨fun k => (h.2.2 k).2.1 i,C,fun k z hz v hv => (h.1 v hv k).2.1 i z hz⟩

theorem controlled.l (h : controlled D x C) (j : Fin D.δ) :
    regularSum D.δr (fun v k => dslope ((x v k).u j) 0) := by
  refine ⟨fun k => (h.2.2 k).2.2.1 j,C / D.δr,fun k z hz v hv => ?_⟩
  exact BranchUnit.slope_bound ((h.2.1 v k).2.1 j).2 ((h.2.1 v k).2.1 j).1
    (fun w hw => ((h.1 v hv k).2.2 j w hw).1) hz

theorem controlled.rightAxis (h : controlled D x C) (j : Fin D.δ) :
    regularSum D.δr (fun v k => dslope ((x v k).uy j) 0) := by
  refine ⟨fun k => (h.2.2 k).2.2.2 j,C / D.δr,fun k z hz v hv => ?_⟩
  exact BranchUnit.slope_bound ((h.2.1 v k).2.2 j).2 ((h.2.1 v k).2.2 j).1
    (fun w hw => ((h.1 v hv k).2.2 j w hw).2) hz

theorem controlled.base (h : controlled D x C) :
    AnalyticAt ℂ (origin D x) 0 ∧ origin D x 0 = 0 := by
  have hu := fun k => (h.2.2 k).1
  exact ⟨sum_an (u := fun v k => (x v k).v) hu (fun k v hv => (h.1 v hv k).1)
    _ (mem_ball_self (by norm_num)),sum_origin (u := fun v k => (x v k).v) hu⟩

theorem controlled.smooth (h : controlled D x C) (i : Fin D.m)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r) :
    AnalyticAt ℂ (chart D x i) (z,0) ∧ chart D x i (z,0) = z := by
  obtain ⟨ha,h0⟩ := (controlled.w D h i).sum hz
  exact ⟨analyticAt_fst.sub ha,by unfold chart;rw [h0,sub_zero]⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
