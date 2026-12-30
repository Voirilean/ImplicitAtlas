import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.FirstCocycle
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothParameters

/-! Transport of a source-family tangent vector to a compatible
Cousin datum on a working cover for the first family. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
local notation "E" => BaseModel g n
local notation "R" => ℂ × E → ℂ

def datum (G : Fin D.m → Fin D.m → R) (X Y : Fin D.m → Fin D.δ → R)
    (s : Fin D.δ → ℂ) (v : E) : Dat D where
  θ i j := coefficient (G i j) (D.G i j) v
  θx i j := coefficient (X i j) (D.Xb i j) v
  θy i j := coefficient (Y i j) (D.Yb i j) v
  s := s

theorem admissible (G : Fin D.m → Fin D.m → R) (X Y : Fin D.m → Fin D.δ → R)
    (s : Fin D.δ → ℂ) (v : E)
    (hg : ∀ i j, ∀ z ∈ D.Ov i j, AnalyticAt ℂ (G i j) (z,0) ∧ G i j (z,0) = D.G i j z)
    (hx : ∀ i j, ∀ z ∈ D.Ax i j, AnalyticAt ℂ (X i j) (z,0) ∧ X i j (z,0) = D.Xb i j z)
    (hy : ∀ i j, ∀ z ∈ D.Ay i j, AnalyticAt ℂ (Y i j) (z,0) ∧ Y i j (z,0) = D.Yb i j z)
    (hc : ∀ i j, ∀ z ∈ D.Ov i j, ∀ᶠ p in 𝓝 (z,(0 : E)),
      (∀ k, G i k p = G j k (G i j p,p.2)) ∧
      (∀ k, X i k p = X j k (G i j p,p.2)) ∧
      ∀ k, Y i k p = Y j k (G i j p,p.2)) :
    D.DatOk (datum D G X Y s v) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    exact coefficient_hol v (fun z hz => (hg i j z hz).1)
      (fun _ h => (D.G_differentiableOn i j).analyticAt ((D.isOpen_Ov i j).mem_nhds h))
      (fun _ h => D.G_deriv_ne h)
  · intro i j k z hij hik
    have hjk := Ov_trans D hij hik
    exact cocycle v (hg i j z hij).1 (hg j k _ hjk).1 (hg i j z hij).2
      (by filter_upwards [(D.isOpen_Ov j k).mem_nhds hjk] with y h; exact (hg j k _ h).2)
      ((hc i j z hij).mono (fun _ h => h.1 k))
      (deriv_G_cocycle D hij hik) (D.G_deriv_ne hij) (D.G_deriv_ne hjk)
  · intro i j
    constructor
    · exact coefficient_hol v (fun z hz => (hx i j z hz).1)
        (fun _ h => (D.Xb_differentiableOn i j).analyticAt
          ((D.isOpen_Dom i j).mem_nhds (D.Ax_sub i j h))) (fun _ h => D.deriv_Xb_ne h)
    exact coefficient_hol v (fun z hz => (hy i j z hz).1)
      (fun _ h => (D.Yb_differentiableOn i j).analyticAt
        ((D.isOpen_Dom i j).mem_nhds (D.Ay_sub i j h))) (fun _ h => D.deriv_Yb_ne h)
  · intro i j k z hij hik
    have hjk := Ax_trans D hij hik
    apply eq_sub_iff_add_eq.mpr
    exact (cocycle (f := X i k) (a := D.Xb i k) v
      (hg i j z hij).1 (hx j k _ hjk).1 (hg i j z hij).2
      (by filter_upwards [(D.isOpen_Ax j k).mem_nhds hjk] with y h; exact (hx j k _ h).2)
      ((hc i j z hij).mono (fun _ h => h.2.1 k))
      (deriv_Xb_cocycle D hij (D.Ax_sub _ _ hik)) (D.G_deriv_ne hij) (D.deriv_Xb_ne hjk)).symm
  intro i j k z hij hik
  have hjk := Ay_trans D hij hik
  apply eq_sub_iff_add_eq.mpr
  exact (cocycle (f := Y i k) (a := D.Yb i k) v
    (hg i j z hij).1 (hy j k _ hjk).1 (hg i j z hij).2
    (by filter_upwards [(D.isOpen_Ay j k).mem_nhds hjk] with y h; exact (hy j k _ h).2)
    ((hc i j z hij).mono (fun _ h => h.2.2 k))
    (deriv_Yb_cocycle D hij (D.Ay_sub _ _ hik)) (D.G_deriv_ne hij) (D.deriv_Yb_ne hjk)).symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
