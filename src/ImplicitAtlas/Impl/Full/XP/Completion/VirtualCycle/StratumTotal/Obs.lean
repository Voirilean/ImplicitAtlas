import Mathlib
import ImplicitAtlas.Specs.Full.GA.Labels

/-! Coordinates on obstruction spaces and on products of a half space with a Euclidean space. -/

open ImplicitAtlas.Full

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

/-- The obstruction space of a set of labels is Hausdorff. -/
theorem obs_t2 {ι : Type} (L : GA.Labels ι) (J : Finset ι) : T2Space (GA.E L J) := by
  have h : ∀ a : ↥J, T2Space (L.E a.val) := fun a =>
    ⟨fun x y hxy => ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos (dist_pos.2 hxy)),
      Metric.mem_ball_self (half_pos (dist_pos.2 hxy)),
      Metric.ball_disjoint_ball (by linarith)⟩⟩
  exact @Pi.t2Space ↥J (fun a => L.E a.val) _ h

/-- A linear identification of the obstruction space with Euclidean space. -/
theorem obs_homeo {ι : Type} (L : GA.Labels ι) (J : Finset ι) :
    Nonempty (GA.E L J ≃ₜ EuclideanSpace ℝ (Fin (GA.dimE L J))) := by
  have h : Module.finrank ℝ (GA.E L J) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (GA.dimE L J))) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_pi_fintype]
    exact Finset.sum_coe_sort _ (fun a => L.dim a)
  exact ⟨(ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) h).toHomeomorph⟩

/-- Appending Euclidean coordinates to a half space. -/
theorem half_prod (m k : ℕ) : Nonempty
    {g : (Set.Ici (0:ℝ) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin k) ≃ₜ
        Set.Ici (0:ℝ) × EuclideanSpace ℝ (Fin (m+k)) // ∀ w, (g w).1 = w.1.1} := by
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  exact ⟨⟨(Homeomorph.prodAssoc (Set.Ici (0:ℝ)) (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin k))).trans ((Homeomorph.refl (Set.Ici (0:ℝ))).prodCongr
        (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) h).toHomeomorph), fun _ => rfl⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
