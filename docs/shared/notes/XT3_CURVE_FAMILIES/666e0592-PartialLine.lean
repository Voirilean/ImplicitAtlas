import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.RegularSolve
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LineFields

/-! Reassembling the line polynomials in the base variables. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}

def total (m : ℕ) (u : V → ℕ → E) (v : V) :=
  ∑ k ∈ Finset.range m, u v k

def partialField (m : ℕ) (u : V → ℕ → ℂ → ℂ) (p : ℂ × V) :=
  ∑ k ∈ Finset.range m, u p.2 k p.1

theorem total_spec {u : V → ℕ → E}
    (hu : ∀ k < m, regular (k+1) (fun v => u v k)) :
    AnalyticAt ℂ (total m u) 0 ∧ total m u 0 = 0 ∧
      ∀ v (t : ℂ), total m u (t • v) = poly m (u v) t := by
  have he : ∀ v (t : ℂ), total m u (t • v) = poly m (u v) t :=
    fun v t => Finset.sum_congr rfl fun k hk => (hu k (Finset.mem_range.mp hk)).2 v t
  refine ⟨Finset.analyticAt_sum (f := fun k v => u v k) _
    (fun k hk => (hu k (Finset.mem_range.mp hk)).1 0),?_,he⟩
  simpa [poly] using he 0 0

theorem partial_spec {u : V → ℕ → ℂ → ℂ} {r : ℝ}
    (hu : ∀ k < m, regularField (k+1) r (fun v => u v k)) :
    ∀ z ∈ ball (0 : ℂ) r, AnalyticAt ℂ (partialField m u) (z,0) ∧ partialField m u (z,0) = 0 ∧
      ∀ v (t : ℂ), partialField m u (z,t • v) = poly m (fun k => u v k z) t := by
  intro z hz
  have he : ∀ v (t : ℂ), partialField m u (z,t • v) = poly m (fun k => u v k z) t :=
    fun v t => Finset.sum_congr rfl fun k hk => (hu k (Finset.mem_range.mp hk)).2 z hz v t
  refine ⟨Finset.analyticAt_sum (f := fun k (p : ℂ × V) => u p.2 k p.1) _
    (fun k hk => (hu k (Finset.mem_range.mp hk)).1 z hz 0),?_,he⟩
  simpa [poly] using he 0 0

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
