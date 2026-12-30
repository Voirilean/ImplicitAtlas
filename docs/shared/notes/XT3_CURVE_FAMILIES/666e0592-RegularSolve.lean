import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Homogeneous
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Superposition

/-! Homogeneous dependence is preserved by solving the linear
problem. This uses uniqueness of the linear solution, without
postulating any parameter dependence of the solution operator. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {d : ℕ}

def homogeneous (d : ℕ) (u : V → ℂ) :=
  ∃ A : Form V d, ∀ v, u v = A (fun _ => v)

def homogeneousData (d : ℕ) (z : V → Dat D) :=
  (∀ i j, ∀ p ∈ D.Ov i j, homogeneous d (fun v => (z v).θ i j p)) ∧
  (∀ i j, ∀ p ∈ D.Ax i j, homogeneous d (fun v => (z v).θx i j p)) ∧
  (∀ i j, ∀ p ∈ D.Ay i j, homogeneous d (fun v => (z v).θy i j p)) ∧
  (∀ j, homogeneous d (fun v => (z v).s j))

def homogeneousSolution (d : ℕ) (x : V → Sol D) :=
  regular d (fun v => (x v).v) ∧
  (∀ i, regularField d D.r (fun v => (x v).w i)) ∧
  (∀ j, regularField d D.δr (fun v => dslope ((x v).u j) 0)) ∧
  (∀ j, regularField d D.δr (fun v => dslope ((x v).uy j) 0))

set_option maxHeartbeats 750000 in
theorem preserve (hg : stableRange g n) (hks : KSInjective F b)
    {x : V → Sol D} {z : V → Dat D} (hx : ∀ v, D.Adm (x v))
    (hs : ∀ v, D.Solves (x v) (z v)) (hz : homogeneousData D d z) :
    homogeneousSolution D d x := by
  obtain ⟨J,s,a,L,h⟩ := sampling V d
  have lift : ∀ f : V → ℂ, homogeneous d f → ∀ v,
      f v = ∑ k ∈ s, L k (fun _ => v) * f (a k) := by
    rintro f ⟨A,hA⟩ v
    simp only [hA,h A v]
  have hu := fun v => transfer D (fun j => L j (fun _ => v)) (x ∘ a) (z ∘ a) hg hks
    (hx v) (hs v) (fun j => hx (a j)) (fun j => hs (a j)) s
    (fun i j p hp => lift _ (hz.1 i j p hp) v)
    (fun i j p hp => lift _ (hz.2.1 i j p hp) v)
    (fun i j p hp => lift _ (hz.2.2.1 i j p hp) v)
    (fun j => lift _ (hz.2.2.2 j) v)
  exact ⟨of_identity s a L (fun v => (hu v).1),
    fun i => field_of_identity s a L (fun v _ hp =>
      ((hx v).1.1 i).analyticAt (isOpen_ball.mem_nhds hp)) (fun v => (hu v).2.1 i),
    fun j => slope_of_identity s a L D.hδr (fun v => ((hx v).2.1 j).1)
      (fun v => ((hx v).2.1 j).2) (fun v => (hu v).2.2.1 j),
    fun j => slope_of_identity s a L D.hδr (fun v => ((hx v).2.2 j).1)
      (fun v => ((hx v).2.2 j).2) (fun v => (hu v).2.2.2 j)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
