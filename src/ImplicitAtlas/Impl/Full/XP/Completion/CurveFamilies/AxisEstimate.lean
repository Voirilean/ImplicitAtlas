import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Perturbation

/-! The rational modification of the two axes preserves uniform
majorants for the second order error. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {I P : Type} {l : Filter I} {δ : I → ℝ} {S : Set P}
local notation "Z" => ℂ × ℂ × ℂ × ℂ

def unitMap (p : Z) := p.1 * ((1-p.2.1)*(1-p.2.2.1)/(1-p.2.2.2))

theorem unitMap_an (x : ℂ) : AnalyticAt ℂ unitMap (x,0,0,0) := by
  have h : AnalyticAt ℂ (fun p : Z => p.2) (x,0,0,0) := analyticAt_snd
  have h₁ := analyticAt_fst.comp h
  have h₂ := analyticAt_snd.comp h
  exact analyticAt_fst.mul (((analyticAt_const.sub h₁).mul
    (analyticAt_const.sub (analyticAt_fst.comp h₂))).div
      (analyticAt_const.sub (analyticAt_snd.comp h₂)) (by simp))

theorem unitMap_slope (x p q : ℂ) :
    fderiv ℂ unitMap (x,0,0,0) (0,p,q,q) = -(x*p) := by
  let u : ℂ → Z := fun s => (x,s*p,s*q,s*q)
  have h : HasDerivAt u (0,p,q,q) 0 := by
    have hp : HasDerivAt (fun s : ℂ => s*p) p 0 := by simpa using (hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).mul_const p
    have hq : HasDerivAt (fun s : ℂ => s*q) q 0 := by simpa using (hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).mul_const q
    exact (hasDerivAt_const _ x).prod (hp.prod (hq.prod hq))
  have he : u 0 = (x,0,0,0) := by simp [u]
  have hf : AnalyticAt ℂ unitMap (u 0) := by rw [he]; exact unitMap_an x
  have hd : HasDerivAt (fun s : ℂ => x * (1 - s*p)) (-(x*p)) 0 := by
    simpa using (((hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).mul_const p).const_sub 1).const_mul x
  have hm : HasDerivAt (unitMap ∘ u) (-(x*p)) 0 := by
    apply hd.congr_of_eventuallyEq
    have hq : ∀ᶠ s in 𝓝 (0 : ℂ), 1 - s*q ≠ 0 :=
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).eventually_ne (by simp)
    filter_upwards [hq] with s hs
    exact congrArg (x * ·) (mul_div_cancel_right₀ _ hs)
  have h' := (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt _ h).unique hm
  rwa [he] at h'

theorem axis_estimate {x : P → ℂ} {z a b c p q : I → P → ℂ → ℂ}
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    {r : ℝ} (hx : ∀ p ∈ S, ‖x p‖ ≤ r)
    (hz : approx l δ S x 0 z) (ha : approx l δ S 0 p a)
    (hb : approx l δ S 0 q b) (hc : approx l δ S 0 q c) :
    approx l δ S x (fun i j t => -(x j * p i j t))
      (fun i j t => unitMap (z i j t,a i j t,b i j t,c i j t)) := by
  let lift : ℂ → Z := fun y => (y,0,0,0)
  have hk := (isCompact_closedBall (0 : ℂ) r).image (show Continuous lift by unfold lift;fun_prop)
  have h : MapsTo (fun j => (x j,(0 : ℂ),(0 : ℂ),(0 : ℂ))) S (lift '' closedBall 0 r) :=
    fun j hj => ⟨x j,mem_closedBall_zero_iff.mpr (hx j hj),rfl⟩
  have hf : AnalyticOnNhd ℂ unitMap (lift '' closedBall 0 r) := by
    rintro _ ⟨y,_,rfl⟩
    exact unitMap_an y
  have hu := (hz.pair (ha.pair (hb.pair hc))).comp hδ hn hk h hf
  have e (x : ℂ) : unitMap (x,0,0,0) = x := by simp [unitMap]
  simpa only [Pi.zero_apply,e,unitMap_slope] using hu

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
