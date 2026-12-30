import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchEstimate

/-! Subtracting the linear part of a target transition. The source
coordinate may move provided it stays in a strict inner disc. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {I P : Type} {l : Filter I} {δ : I → ℝ} {S : Set P}
    {N : I → ℕ} {β : I → ℕ → ℝ} {x : P → ℂ} {y : I → P → ℂ → ℂ} {r : ℝ}

def displaced (n : ℕ) (u : ℕ → ℂ → ℂ) (z t : ℂ) :=
  z - poly n (fun k => u k z) t

theorem disc_estimate {u : I → P → ℕ → ℂ → ℂ}
    (h : buffered l δ S r x y) (hb : budget l δ N β)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hu : boundedField l S r N β u) :
    approx l δ S x (fun i p t => -poly (N i) (fun k => u i p k (x p)) t)
      (fun i p t => displaced (N i) (u i p) (y i p t) t) := by
  have h' := h.poly hb hδ hn zero_le_one (u := u) (by simpa only [one_mul] using hu)
  simpa only [Pi.zero_apply,zero_sub,sub_zero,displaced] using h.1.approx.sub h'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem error_estimate {f : ℂ × E → ℂ} {K : Set (ℂ × E)}
    (hk : IsCompact K) (hx : MapsTo (fun p => (x p,(0 : E))) S K) (hf : AnalyticOnNhd ℂ f K)
    {u : I → P → ℕ → ℂ → ℂ} {a : I → P → ℂ → E} {v z : I → P → ℂ → ℂ}
    (h : buffered l δ S r x y) (hb : budget l δ N β)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hu : boundedField l S r N β u) (ha : small l δ 1 S a)
    (hz : small l δ 2 S (fun i p t => z i p t - f (x p,0) + v i p t)) :
    small l δ 2 S (fun i p t =>
      (f (displaced (N i) (u i p) (y i p t) t,a i p t) - z i p t) -
      (fderiv ℂ f (x p,0) (-poly (N i) (fun k => u i p k (x p)) t,a i p t) + v i p t)) := by
  have hh := ((disc_estimate h hb hδ hn hu).pair (approx.fixed ha)).comp hδ hn hk hx hf
  apply (hh.2.sub hz).congr
  refine Eventually.of_forall fun i p _ t => ?_
  simp only [Pi.zero_apply]
  ring

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
