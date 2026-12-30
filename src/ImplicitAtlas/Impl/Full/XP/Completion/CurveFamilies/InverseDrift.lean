import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Drift
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MovingInverse

/-! Holomorphic changes to the input point have uniform quadratic
size on the scaled line. In the collar these changes freeze one
branch, while the opposite branch is still free to move. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {K : Set ℂ} {I P : Type} {S : Set P} {l : Filter I} {δ : I → ℝ}
    {x y : P → ℂ} {v : P → E} {X Y : ℂ × E → ℂ}

theorem drift_direct (hk : IsCompact K) (hx : MapsTo x S K)
    (hX : ∀ z ∈ K, AnalyticAt ℂ X (z,0))
    (hδ : Tendsto δ l (𝓝 0)) (hv : ∀ p ∈ S, ‖v p‖ ≤ 1)
    (he : ∀ p ∈ S, X (x p,0) = y p) :
    drift l δ S y (fun i p t => X (x p,line (δ i) (v p) t)) := by
  obtain ⟨C,r,hC,hr,h⟩ := pick hk (fun z u => u = fun w => X (z,w))
    (fun z hz => ⟨X,hX z hz,Eventually.of_forall fun _ => rfl⟩)
  apply drift_apply (u := fun p w => X (x p,w)) hδ hv hC hr _ he
  intro p hp
  obtain ⟨u,rfl,h⟩ := h _ (hx hp)
  exact h

theorem drift_base {σ : E → ℂ} (hσ : AnalyticAt ℂ σ 0) (h0 : σ 0 = 0)
    (hδ : Tendsto δ l (𝓝 0)) (hv : ∀ p ∈ S, ‖v p‖ ≤ 1) :
    drift l δ S 0 (fun i p t => σ (line (δ i) (v p) t)) :=
  drift_direct (x := 0) (X := fun z => σ z.2) (isCompact_singleton (x := (0 : ℂ)))
    (fun _ _ => rfl) (fun _ _ => hσ.comp (f := Prod.snd) analyticAt_snd) hδ hv (fun _ _ => h0)

theorem drift_inverse [FiniteDimensional ℂ E] (hk : IsCompact K) (hx : MapsTo x S K)
    (hX : ∀ z ∈ K, AnalyticAt ℂ X (z,0)) (hY : ∀ z ∈ K, AnalyticAt ℂ Y (z,0))
    (hd : ∀ z ∈ K, deriv (fun w => X (w,0)) z ≠ 0)
    (hδ : Tendsto δ l (𝓝 0)) (hv : ∀ p ∈ S, ‖v p‖ ≤ 1)
    (he : ∀ p ∈ S, Y (x p,0) = 0) :
    ∃ u : I → P → ℂ → ℂ, drift l δ S x u ∧
      drift l δ S 0 (fun i p t => Y (u i p t,line (δ i) (v p) t)) ∧
      ∀ i, ∀ p ∈ S, u i p 0 = x p ∧ ∀ᶠ t in 𝓝 (0 : ℂ),
        X (u i p t,line (δ i) (v p) t) = X (x p,0) := by
  obtain ⟨C,r,hC,hr,h⟩ := pick hk (fun z (u : E → ℂ × ℂ) => (u 0).1 = z ∧
    (∀ᶠ a in 𝓝 (0 : E), X ((u a).1,a) = X (z,0)) ∧ ∀ a, (u a).2 = Y ((u a).1,a))
    (fun z hz => moving_inverse (hX z hz) (hY z hz) (hd z hz))
  choose! U hU hb using fun p (hp : p ∈ S) => h _ (hx hp)
  let u := fun p a => (U p a).1
  refine ⟨fun i p t => u p (line (δ i) (v p) t),
    drift_apply (u := u) hδ hv hC hr ?_ (fun p hp => (hU p hp).1),
    drift_apply (u := fun p a => Y (u p a,a)) hδ hv hC hr ?_ ?_,?_⟩
  · intro p hp a ha
    obtain ⟨ha',hb'⟩ := hb p hp a ha
    exact ⟨analyticAt_fst.comp (f := U p) ha',(norm_fst_le (U p a - U p 0)).trans hb'⟩
  · intro p hp a ha
    have eq : (fun p b => Y (u p b,b)) p = fun b => (U p b).2 := funext fun b => ((hU p hp).2.2 b).symm
    rw [eq]
    obtain ⟨ha',hb'⟩ := hb p hp a ha
    exact ⟨analyticAt_snd.comp (f := U p) ha',(norm_snd_le (U p a - U p 0)).trans hb'⟩
  · intro p hp
    simpa only [u,(hU p hp).1,Pi.zero_apply] using he p hp
  intro i p hp
  have hl : line (δ i) (v p) 0 = 0 := by simp [line]
  have ht : Tendsto (line (δ i) (v p)) (𝓝 0) (𝓝 0) := hl ▸ (line_an (δ i) (v p) 0).continuousAt.tendsto
  exact ⟨by dsimp only;rw [hl];exact (hU p hp).1,ht.eventually (hU p hp).2.1⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
