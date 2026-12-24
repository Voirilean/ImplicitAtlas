import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Openness.Neck

noncomputable section
open scoped Topology
open Filter Metric

theorem verify_PRC02A1_SCHIFFER_OPEN_NECK (r M : ℝ) (hr : 0 < r) (t τ : ℕ → ℂ) (τ₀ : ℂ)
    (ht : Tendsto t atTop (𝓝 0)) (hτ : Tendsto τ atTop (𝓝 τ₀))
    (hsmall : ∀ k, ‖t k‖ < r ^ 2) (a b : ℕ → ℂ → ℂ)
    (ha : ∀ k, DifferentiableOn ℂ (a k) {x | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r})
    (hb : ∀ k, DifferentiableOn ℂ (b k) {x | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r})
    (haM : ∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ‖a k x‖ ≤ M)
    (hbM : ∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ‖b k x‖ ≤ M)
    (hrel : ∀ k, t k ≠ 0 → ∀ x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r →
      a k x * (t k / x) + x * b k (t k / x) = τ k)
    (hnode : ∀ k, t k = 0 → τ k = 0 ∧ Tendsto (a k) (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (b k) (𝓝[≠] 0) (𝓝 0)) :
    τ₀ = 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A B : ℂ → ℂ,
      DifferentiableOn ℂ A (ball 0 r) ∧ DifferentiableOn ℂ B (ball 0 r) ∧ A 0 = 0 ∧ B 0 = 0 ∧
      TendstoLocallyUniformlyOn (fun k => a (φ k)) A atTop (ball 0 r \ {0}) ∧
      TendstoLocallyUniformlyOn (fun k => b (φ k)) B atTop (ball 0 r \ {0}) :=
  ImplicitAtlas.Full.DM.Impl.Deformation.neck_compactness r M hr t τ τ₀ ht hτ hsmall a b ha hb haM hbM hrel hnode

end
