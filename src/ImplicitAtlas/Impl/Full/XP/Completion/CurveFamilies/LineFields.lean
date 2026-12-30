import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Truncation
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Absorption
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Drift

/-! Uniform analytic and size estimates on the coefficients of
the line restrictions of the formal solutions. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Higher Buffer
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {I : Type} {l : Filter I} {δ : I → ℝ} {N : I → ℕ} {β : I → ℕ → ℝ}
variable {W : Type*} (P : Fin D.m → ℂ × (BaseModel g n) → W) (φ : Fin D.m → W → ℂ)
    (X Y : Fin D.δ → W → ℂ) (σ : Fin D.δ → (BaseModel g n) → ℂ)

def along (r : ℝ) (v : (BaseModel g n)) (i : Fin D.m) (p : ℂ × ℂ) := P i (p.1,line r v p.2)
def parameter (r : ℝ) (v : (BaseModel g n)) (j : Fin D.δ) := σ j ∘ line r v

def family (δ : I → ℝ) (x : I → (BaseModel g n) → ℕ → Sol D) :=
  ∀ i v, formal D (along D P (δ i) v) φ X Y (parameter D σ (δ i) v) (x i v)

def rhs (δ : I → ℝ) (x : I → (BaseModel g n) → ℕ → Sol D) (i : I) (k : ℕ) (v : (BaseModel g n)) :=
  datum D (along D P (δ i) v) φ X Y (parameter D σ (δ i) v) (x i v) k

def restricted (l : Filter I) (N : I → ℕ) (β : I → ℕ → ℝ) (x : I → (BaseModel g n) → ℕ → Sol D) :=
  ∀ᶠ i in l, ∀ k < N i, ∀ v ∈ closedBall (0 : (BaseModel g n)) 1,
    D.Adm (x i v k) ∧ field_bound D (x i v k) (β i k)

variable {J : Type} {S : Set J} {v : J → (BaseModel g n)} {x : I → (BaseModel g n) → ℕ → Sol D}

theorem on_base (h : restricted D l N β x) (hv : ∀ p ∈ S, ‖v p‖ ≤ 1) :
    ∀ᶠ i in l, ∀ p ∈ S, ∀ k < N i, ‖(x i (v p) k).v‖ ≤ β i k := by
  filter_upwards [h] with i hi
  exact fun p hp k hk => (hi k hk _ (mem_closedBall_zero_iff.mpr (hv p hp))).2.1

theorem on_disc (h : restricted D l N β x) (hv : ∀ p ∈ S, ‖v p‖ ≤ 1) (j : Fin D.m) :
    boundedField l S D.r N β (fun i p k => (x i (v p) k).w j) := by
  filter_upwards [h] with i hi
  intro p hp k hk
  obtain ⟨ha,hb⟩ := hi k hk _ (mem_closedBall_zero_iff.mpr (hv p hp))
  exact ⟨ha.1.1 j,hb.2.1 j⟩

theorem on_axes (h : restricted D l N β x) (hv : ∀ p ∈ S, ‖v p‖ ≤ 1) (j : Fin D.δ) :
    branchField l S D.δr N β (fun i p k => (x i (v p) k).u j) ∧
    branchField l S D.δr N β (fun i p k => (x i (v p) k).uy j) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> filter_upwards [h] with i hi <;> intro p hp k hk <;>
    obtain ⟨ha,hb⟩ := hi k hk _ (mem_closedBall_zero_iff.mpr (hv p hp))
  · exact ⟨(ha.2.1 j).1,fun z hz => (hb.2.2 j z hz).1⟩
  · exact (ha.2.1 j).2
  · exact ⟨(ha.2.2 j).1,fun z hz => (hb.2.2 j z hz).2⟩
  · exact (ha.2.2 j).2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
