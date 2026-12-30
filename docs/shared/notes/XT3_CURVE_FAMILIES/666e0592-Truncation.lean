import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Formal
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TransitionEstimate

/-! Writing the formal tower as partial sums of one sequence of
linear solutions. These formulae fix the signs on both axes. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {S : Type*} (P : Fin D.m → ℂ × ℂ → S) (φ : Fin D.m → S → ℂ)
    (X Y : Fin D.δ → S → ℂ) (σ : Fin D.δ → ℂ → ℂ)

def base (x : ℕ → Sol D) (m : ℕ) := poly m (fun k => (x k).v)
def disc (x : ℕ → Sol D) (m : ℕ) (i : Fin D.m) (p : ℂ × ℂ) :=
  displaced m (fun k => (x k).w i) p.1 p.2
def left (x : ℕ → Sol D) (m : ℕ) (j : Fin D.δ) (p : ℂ × ℂ) :=
  slopeSum m (fun k => (x k).u j) p.1 p.2
def right (x : ℕ → Sol D) (m : ℕ) (j : Fin D.δ) (p : ℂ × ℂ) :=
  slopeSum m (fun k => (x k).uy j) p.1 p.2

def datum (x : ℕ → Sol D) (m : ℕ) :=
  data D P φ (base D x m) (disc D x m) X Y (left D x m) (right D x m) σ (m+1)

def formal (x : ℕ → Sol D) : Prop :=
  ∀ m, stage D P φ (base D x m) (disc D x m) X Y (left D x m) (right D x m) σ (m+1) ∧
    D.Adm (x m) ∧ D.Solves (x m) (datum D P φ X Y σ x m)

theorem exists_formal (hg : stableRange g n) (hks : KSInjective F b) (hp : source D P φ X Y)
    (hs : ∀ j, AnalyticAt ℂ (σ j) 0) (hs0 : ∀ j, σ j 0 = 0) :
    ∃ x, formal D P φ X Y σ x := by
  obtain ⟨a,U,A,B,x,⟨ha,hu,hA,hB⟩,h⟩ := tower D P φ X Y σ hg hks hp hs hs0
  have eq : ∀ m, a m = base D x m ∧ U m = disc D x m ∧ A m = left D x m ∧
      B m = right D x m := by
    intro m
    induction m with
    | zero =>
      rw [ha,hu,hA,hB]
      refine ⟨?_,?_,?_,?_⟩
      · funext t
        simp [base,poly]
      · funext i p
        simp [disc,displaced,poly]
      · funext j p
        simp [left,slopeSum,poly]
      · funext j p
        simp [right,slopeSum,poly]
    | succ m ih =>
      obtain ⟨_,_,_,ha',hu',hA',hB'⟩ := h m
      rw [ha',hu',hA',hB',ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
      refine ⟨?_,?_,?_,?_⟩
      · funext t
        simp only [baseStep,base,poly,Finset.sum_range_succ]
      · funext i p
        simp only [discStep,disc,displaced,poly,smul_eq_mul,Finset.sum_range_succ,sub_add_eq_sub_sub]
      · funext j p
        simp only [axisStep,insertField,left,slopeSum,poly,smul_eq_mul,Finset.sum_range_succ]
      · funext j p
        simp only [axisStep,insertField,right,slopeSum,poly,smul_eq_mul,Finset.sum_range_succ]
  refine ⟨x,fun m => ?_⟩
  unfold datum
  rw [← (eq m).1,← (eq m).2.1,← (eq m).2.2.1,← (eq m).2.2.2]
  exact ⟨(h m).1,(h m).2.1,(h m).2.2.1⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
