import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver.SetupDefs

/-! Holomorphic changes of nodal coordinates allowing independent vertical
fields on both axes, while preserving a base-dependent product. -/
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodeUnit

open Complex

/-- Logarithms of the branch units are functions of one variable.
The recentering of the unit on the opposite branch makes the infinitesimal
fields on the two branches independent. -/
def change (A B : ℂ → ℂ) (x y : ℂ) : ℂ :=
  x * exp (A x - B y + B 0)

def factor (A B : ℂ → ℂ) : ℂ := exp (A 0 + B 0)

theorem prod (A B : ℂ → ℂ) (x y : ℂ) :
    change A B x y * change B A y x = x * y * factor A B := by
  unfold change factor
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  ring

theorem axis (A B : ℂ → ℂ) (x : ℂ) : change A B x 0 = x * exp (A x) := by
  simp [change]

theorem zero (A B : ℂ → ℂ) (x y : ℂ) : change A B x y = 0 ↔ x = 0 := by
  simp [change, Complex.exp_ne_zero]

theorem central (x y : ℂ) : change (fun _ => 0) (fun _ => 0) x y = x := by
  simp [change]

theorem along_axis (A B : ℂ → ℂ → ℂ) (x a : ℂ)
    (h0 : A 0 x = 0) (ha : HasDerivAt (fun t => A t x) a 0) :
    HasDerivAt (fun t => change (A t) (B t) x 0) (x*a) 0 := by
  simp only [axis]
  simpa [h0] using ha.cexp.const_mul x

theorem along_smoothing (A B : ℂ → ℂ → ℂ) (s : ℂ → ℂ) (a b v : ℂ)
    (ha : HasDerivAt (fun t => A t 0) a 0) (hb : HasDerivAt (fun t => B t 0) b 0)
    (hs : HasDerivAt s v 0) (ha0 : A 0 0 = 0) (hb0 : B 0 0 = 0) (hs0 : s 0 = 0) :
    HasDerivAt (fun t => s t * factor (A t) (B t)) v 0 := by
  simpa [factor,ha0,hb0,hs0] using hs.mul (ha.add hb).cexp

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodeUnit

#print axioms ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodeUnit.along_axis
#print axioms ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodeUnit.along_smoothing
