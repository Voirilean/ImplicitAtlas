import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothParameters

/-! Nested buffered covers. The outer fields need not satisfy any
uniform bound near the edge of their domains in order to solve the
linearized problem on the entire outer open sets. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

def r (D : WorkingCover F b) := (D.r + 1)/2

def d (D : WorkingCover F b) := (D.δr + D.δrPlus)/2

theorem r_lt : D.r < r D := by unfold r; linarith [D.r_hi]
theorem d_lt : D.δr < d D := by unfold d; linarith [D.hδr_lt]
theorem d_pos : 0 < d D := D.hδr.trans (d_lt D)

def region (i : Fin D.δ) : Set F.T :=
  {y | y ∈ D.Oplus i ∧ ‖D.X i y‖ < d D ∧ ‖D.Y i y‖ < d D}

theorem sub_region (i : Fin D.δ) : D.O i ⊆ region D i :=
  fun _ h => ⟨D.O_subset _ h,(D.work_bound h).1.trans (d_lt D),(D.work_bound h).2.trans (d_lt D)⟩

def outer : WorkingCover F b := enlarge D

theorem ov (i j : Fin D.m) : D.Ov i j ⊆ (outer D).Ov i j := by
  rintro z ⟨hz,w,hw,he⟩
  exact ⟨ball_subset_ball (r_lt D).le hz,w,ball_subset_ball (r_lt D).le hw,he⟩

theorem ax (i : Fin D.m) (j : Fin D.δ) : D.Ax i j ⊆ (outer D).Ax i j :=
  fun _ h => ⟨ball_subset_ball (r_lt D).le h.1,sub_region D j h.2.1,h.2.2⟩

theorem ay (i : Fin D.m) (j : Fin D.δ) : D.Ay i j ⊆ (outer D).Ay i j :=
  fun _ h => ⟨ball_subset_ball (r_lt D).le h.1,sub_region D j h.2.1,h.2.2⟩

def restrict (z : Dat (outer D)) : Dat D := ⟨z.θ,z.θx,z.θy,z.s⟩
def shrink (x : Sol (outer D)) : Sol D := ⟨x.v,x.w,x.u,x.uy⟩

theorem compatible {z : Dat (outer D)} (h : (outer D).DatOk z) : D.DatOk (restrict D z) :=
  ⟨fun i j => (h.1 i j).mono (ov D i j),
    fun i j k p hp hq => h.2.1 i j k p (ov D i j hp) (ov D i k hq),
    fun i j => ⟨(h.2.2.1 i j).1.mono (ax D i j),(h.2.2.1 i j).2.mono (ay D i j)⟩,
    fun i j k p hp hq => h.2.2.2.1 i j k p (ov D i j hp) (ax D i k hq),
    fun i j k p hp hq => h.2.2.2.2 i j k p (ov D i j hp) (ay D i k hq)⟩

theorem admissible {x : Sol (outer D)} (h : (outer D).Adm x) : D.Adm (shrink D x) :=
  ⟨⟨fun i => (h.1.1 i).mono (ball_subset_ball (r_lt D).le),h.1.2⟩,
    fun i => ⟨(h.2.1 i).1.mono (ball_subset_ball (d_lt D).le),(h.2.1 i).2⟩,
    fun i => ⟨(h.2.2 i).1.mono (ball_subset_ball (d_lt D).le),(h.2.2 i).2⟩⟩

theorem solution {x : Sol (outer D)} {z : Dat (outer D)} (h : (outer D).Solves x z) :
    D.Solves (shrink D x) (restrict D z) :=
  ⟨fun i j p hp => h.1 i j p (ov D i j hp),
   fun i j p hp => h.2.1 i j p (ax D i j hp),
   fun i j p hp => h.2.2.1 i j p (ay D i j hp),h.2.2.2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Buffer
