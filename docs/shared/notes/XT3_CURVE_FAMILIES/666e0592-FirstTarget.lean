import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.FirstDatum

/-! The target family's infinitesimal data in centred base coordinates. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
local notation "E" => BaseModel g n

def shift (f : ℂ × E → ℂ) (p : ℂ × E) := f (p.1,D.s0 + p.2)

theorem shift_partial {f : ℂ × E → ℂ} {z : ℂ} (h : AnalyticAt ℂ f (z,D.s0)) (v : E) :
    partialBase (shift D f) z v = fderiv ℂ f (z,D.s0) (0,v) := by
  let k := fun p : ℂ × E => (p.1,D.s0 + p.2)
  have hk : HasFDerivAt k (ContinuousLinearMap.id ℂ (ℂ × E)) (z,0) := by
    have ha : HasFDerivAt (fun p : ℂ × E => D.s0 + p.2) (ContinuousLinearMap.snd ℂ ℂ E)
        (z,0) := hasFDerivAt_snd.const_add _
    exact hasFDerivAt_fst.prod ha
  have hk0 : k (z,0) = (z,D.s0) := by simp [k]
  have ha : DifferentiableAt ℂ f (k (z,0)) := by rw [hk0];exact h.differentiableAt
  have he := DFunLike.congr_fun (ha.hasFDerivAt.comp _ hk).fderiv (0,v)
  rw [hk0] at he
  exact he

theorem coeff_G {i : Fin D.m} {j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j) (v : E) :
    coefficient (shift D (D.Φ i j)) (D.G i j) v z = D.KS i j v z := by
  unfold coefficient
  rw [shift_partial D (D.Φ_analytic hz), D.KS_eq hz v]

theorem centre_G (i : Fin D.m) (j : Fin D.m) (z : ℂ) :
    shift D (D.Φ i j) (z,0) = D.G i j z := by
  unfold shift
  rw [add_zero]
  exact D.Φ_s0 i j z

theorem coeff_Xb {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Dom i j) (v : E) :
    coefficient (shift D (Ξx D i j)) (D.Xb i j) v z = D.KSx i j v z := by
  unfold coefficient
  rw [shift_partial D (Ξx_analytic D hz), KSx_eq D hz v]

theorem centre_Xb (i : Fin D.m) (j : Fin D.δ) (z : ℂ) :
    shift D (Ξx D i j) (z,0) = D.Xb i j z := by
  unfold shift
  rw [add_zero]
  exact Ξx_s0 D i j z

theorem coeff_Yb {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Dom i j) (v : E) :
    coefficient (shift D (Ξy D i j)) (D.Yb i j) v z = D.KSy i j v z := by
  unfold coefficient
  rw [shift_partial D (Ξy_analytic D hz), KSy_eq D hz v]

theorem centre_Yb (i : Fin D.m) (j : Fin D.δ) (z : ℂ) :
    shift D (Ξy D i j) (z,0) = D.Yb i j z := by
  unfold shift
  rw [add_zero]
  exact Ξy_s0 D i j z

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
