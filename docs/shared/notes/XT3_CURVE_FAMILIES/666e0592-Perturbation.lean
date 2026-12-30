import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Scale

/-! Stability of uniform quadratic estimates under composition. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {I P : Type} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {l : Filter I} {δ : I → ℝ} {S : Set P}

def approx (l : Filter I) (δ : I → ℝ) (S : Set P) (x : P → E) (u v : I → P → ℂ → E) : Prop :=
  small l δ 1 S u ∧ small l δ 2 S (fun i p t => v i p t - x p - u i p t)

namespace approx
variable {x : P → E} {u v : I → P → ℂ → E}

theorem pair {y : P → F} {w r : I → P → ℂ → F}
    (h : approx l δ S x u v) (h' : approx l δ S y w r) :
    approx l δ S (fun p => (x p,y p)) (fun i p t => (u i p t,w i p t))
      (fun i p t => (v i p t,r i p t)) := by
  exact ⟨h.1.pair h'.1,h.2.pair h'.2⟩

theorem comp {K : Set E} {f : E → F} (h : approx l δ S x u v)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hk : IsCompact K) (hx : MapsTo x S K) (hf : AnalyticOnNhd ℂ f K) :
    approx l δ S (fun p => f (x p)) (fun i p t => fderiv ℂ f (x p) (u i p t))
      (fun i p t => f (v i p t)) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.fderiv.continuousOn
  have hL : ∀ p ∈ S, ‖fderiv ℂ f (x p)‖ ≤ |C| :=
    fun p hp => (hC _ (hx hp)).trans (le_abs_self _)
  refine ⟨h.1.apply (L := fun p => fderiv ℂ f (x p)) (abs_nonneg _) hL,?_⟩
  have h₁ : small l δ 1 S (fun i p t => v i p t - x p) := by
    apply ((h.2.lower hδ hn).add h.1).congr
    exact Eventually.of_forall fun _ _ _ _ => sub_add_cancel _ _
  have h₂ := h₁.second hδ hk hx hf
  have h₃ := h.2.apply (L := fun p => fderiv ℂ f (x p)) (abs_nonneg _) hL
  apply (h₂.add h₃).congr
  refine Eventually.of_forall fun i p _ t => ?_
  dsimp only
  rw [map_sub (fderiv ℂ f (x p)) (v i p t - x p),show x p + (v i p t - x p) = v i p t by abel]
  abel

theorem sub {y : P → E} {w r : I → P → ℂ → E}
    (h : approx l δ S x u v) (h' : approx l δ S y w r) :
    approx l δ S (fun p => x p - y p) (fun i p t => u i p t - w i p t)
      (fun i p t => v i p t - r i p t) := by
  refine ⟨h.1.sub h'.1,(h.2.sub h'.2).congr ?_⟩
  refine Eventually.of_forall fun i p _ t => ?_
  dsimp only
  abel

end approx
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
