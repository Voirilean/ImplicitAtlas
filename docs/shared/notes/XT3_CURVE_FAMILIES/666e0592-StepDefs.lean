import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Stage
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CancelParameter

/-! One homogeneous step of the nodal Cousin iteration,
with the smoothing coordinates and the same variable base. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
open Transport Principal
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {S : Type*} (P : Fin D.m → ℂ × ℂ → S) (φ : Fin D.m → S → ℂ)
    (a : ℂ → BaseModel g n) (U : Fin D.m → ℂ × ℂ → ℂ)

variable (X Y : Fin D.δ → S → ℂ) (A B : Fin D.δ → ℂ × ℂ → ℂ)

open Smoothing
variable (σ : Fin D.δ → ℂ → ℂ)

def equation (j : Fin D.δ) := smoothing (fun v => centred D v j) (σ j) a (A j) (B j)

def stage (d : ℕ) : Prop :=
  fields D a U A B ∧ fitted D P φ a U X Y A B d ∧
  ∀ j, flat d (equation D a A B σ j)

def data (d : ℕ) := cochain D P φ a U (readAxis D X Y A B) (readAxis D Y X B A) d
  (fun j => -cf d (equation D a A B σ j))

def baseStep (d : ℕ) (x : Sol D) (t : ℂ) := a t + t^d • x.v
def discStep (d : ℕ) (x : Sol D) (i : Fin D.m) (p : ℂ × ℂ) := U i p - p.2^d * x.w i p.1
def axisStep (d : ℕ) (p : Fin D.δ → ℂ → ℂ) (j : Fin D.δ) := insertField (A j) (p j) d

theorem fields_step {x : Sol D} {d : ℕ} (hd : 0 < d) (hx : D.Adm x)
    (h : fields D a U A B) :
    fields D (baseStep D a d x) (discStep D U d x)
      (axisStep D A d x.u) (axisStep D B d x.uy) := by
  obtain ⟨ha,ha0,hu,hA,hB⟩ := h
  refine ⟨ha.add ((analyticAt_id.pow d).smul analyticAt_const),
    by simp [baseStep,zero_pow hd.ne',ha0],?_,
    fun j => insert_axis D.hδr (hA j) (hx.2.1 j).1 hd,
    fun j => insert_axis D.hδr (hB j) (hx.2.2 j).1 hd⟩
  intro i z hz
  have hw := (hx.1.1 i).analyticAt (isOpen_ball.mem_nhds hz)
  exact ⟨(hu i z hz).1.sub ((analyticAt_snd.pow d).mul (hw.comp (f := Prod.fst) analyticAt_fst)),
    by simp [discStep,zero_pow hd.ne',(hu i z hz).2]⟩

theorem smooth_step {x : Sol D} {d : ℕ} (hd : 0 < d)
    (hσ : ∀ j, AnalyticAt ℂ (σ j) 0) (hσ0 : ∀ j, σ j 0 = 0)
    (h : fields D a U A B) (h0 : ∀ j, flat d (equation D a A B σ j))
    (he : ∀ j, D.dτ x.v j = -cf d (equation D a A B σ j)) :
    ∀ j, flat (d+1) (equation D (baseStep D a d x)
      (axisStep D A d x.u) (axisStep D B d x.uy) σ j) := by
  intro j
  let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin D.δ => ℂ) j
  have ha : AnalyticAt ℂ (fun v => centred D v j) 0 :=
    (L.analyticAt _).comp (f := centred D) (hol D).analyticAt
  refine cancel_parameter (f := fun v => centred D v j) hd ha (hσ j) (hσ0 j) h.1 h.2.1
    (h.2.2.2.1 j _ (mem_ball_self D.hδr)).1 (h.2.2.2.2 j _ (mem_ball_self D.hδr)).1
    (x.u j) (x.uy j) x.v (h0 j) ?_
  have hp := L.hasFDerivAt.comp (0 : BaseModel g n) ((hol D).differentiableAt le_top).hasFDerivAt
  exact (congrArg (fun H : BaseModel g n →L[ℂ] ℂ => H x.v) hp.fderiv).trans
    ((centred_deriv D x.v j).trans (he j))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
