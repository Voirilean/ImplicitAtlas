import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.InverseTest
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Implicit

/-! Smooth dependence of the fibrewise inverse along a prescribed section. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.SmoothOrient
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

variable {g k l m : ℕ} (P : CurvePatch g k) (Q : CurvePatch g l)

set_option maxHeartbeats 2000000 in
theorem inverse_along
    (hP : CurvePatchHolomorphic P) (hQ : CurvePatchHolomorphic Q)
    (b : Par m → P.B) (a : Par m → Q.B) (x : Par m)
    (hb : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g k) 1 b x)
    (ha : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g l) 1 a x)
    (hn : (P.obj (b x)).val.curve.nodes = ∅) (hn' : (Q.obj (a x)).val.curve.nodes = ∅)
    (F : Par m × P.T → Q.T) (ρ : Par m → Q.T → P.T)
    (hF : ∀ p, P.F.proj p = b x →
      ContMDiffAt (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g k)) 𝓘(ℝ, TotalModel g l) 1 F (x,p))
    (hmap : ∀ᶠ v in 𝓝 x, ∀ p, P.F.proj p = b v →
      Q.F.proj (F (v,p)) = a v ∧ ρ v (F (v,p)) = p)
    (t : Par m → Q.T) (ht : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g l) 1 t x)
    (hπ : ∀ᶠ v in 𝓝 x, Q.F.proj (t v) = a v)
    {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N] (z : N) (r : N → Q.T) (s : N → P.T)
    (hr : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g l) r z))
    (hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k) 1 s z)
    (hsπ : ∀ y, P.F.proj (s y) = b x)
    (hr0 : r z = t x) (he : ∀ y, F (x,s y) = r y) :
    ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g k) 1 (fun v => ρ v (t v)) x := by
  obtain ⟨D,w,hD0,hw0,hD,hw,hDπ,hcoord⟩ := pullback_disc P hP b x hb hn (s z) (hsπ z)
  obtain ⟨R,q,hR0,hq0,hR,hq,hRπ,hcoord'⟩ := pullback_disc Q hQ a x ha hn' (t x) hπ.self_of_nhds
  let K : Par m × ℂ → Q.T := fun v => F (v.1,D v)
  have hK : ContMDiffAt 𝓘(ℝ, Par m × ℂ) 𝓘(ℝ, TotalModel g l) 1 K (x,0) := by
    have hf := hF _ (hsπ z)
    rw [← hD0] at hf
    have h : ContMDiffAt 𝓘(ℝ, Par m × ℂ)
        (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g k)) 1 (fun v => (v.1,D v)) (x,0) :=
      contDiffAt_fst.contMDiffAt.prod_mk hD
    exact hf.comp (x,(0 : ℂ)) (f := fun v => (v.1,D v)) h
  have hK0 : K (x,0) = t x := by change F (x,D (x,0)) = _; rw [hD0,he,hr0]
  let G : Par m × ℂ → ℂ := fun v => q (K v) - q (t v.1)
  have hG0 : G (x,0) = 0 := by change q (K (x,0)) - q (t x) = 0; rw [hK0,sub_self]
  have hG : ContDiffAt ℝ 1 G (x,0) := by
    have hq' := hq
    rw [← hK0] at hq'
    have h1 : ContDiffAt ℝ 1 (q ∘ K) (x,0) := (hq'.comp (x,0) hK).contDiffAt
    have h2 : ContDiffAt ℝ 1 (q ∘ t) x := (hq.comp x ht).contDiffAt
    exact h1.sub (h2.comp (x,(0 : ℂ)) (f := Prod.fst) contDiffAt_fst)
  let f : ℂ → ℂ := fun y => G (x,y)
  have hf : ContDiffAt ℝ 1 f 0 := hG.comp 0 (contDiffAt_const.prod contDiffAt_id)
  have hψ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g l) 1 (fun y => R (x,y)) 0 :=
    hR.comp 0 (contDiffAt_const.prod contDiffAt_id).contMDiffAt
  have htest : r =ᶠ[𝓝 z] (fun y => R (x,y)) ∘ (f ∘ (w ∘ s)) := by
    have hrc : Tendsto r (𝓝 z) (𝓝 (t x)) := by
      rw [← hr0]
      have hc : ContinuousAt (fun y => F (x,s y)) z :=
        Tendsto.comp (hF _ (hsπ z)).continuousAt (tendsto_const_nhds.prod_mk_nhds hs.continuousAt)
      exact (hc.congr (Eventually.of_forall he)).tendsto
    filter_upwards [hs.continuousAt.eventually hcoord, hrc.eventually hcoord'] with y hy hy'
    change r y = R (x,q (F (x,D (x,w (s y)))) - q (t x))
    rw [hy _ (hsπ y),he,hq0,sub_zero]
    exact (hy' x (by rw [← he]; exact (hmap.self_of_nhds _ (hsπ y)).1)).symm
  have hbij := inverse_test hr (hw.comp z hs) hw0 hf hG0 hψ htest
  obtain ⟨u,hu0,hu,hsol,_⟩ := implicit_disc G x 0 hG0 hG hbij
  let σ : Par m → Par m × ℂ := fun v => (v,u v)
  have hσ : ContDiffAt ℝ 1 σ x := contDiffAt_id.prod hu
  have hσ0 : σ x = (x,0) := Prod.ext rfl hu0
  have hσt : Tendsto σ (𝓝 x) (𝓝 (x,0)) := by rw [← hσ0]; exact hσ.continuousAt
  have hKt : Tendsto (K ∘ σ) (𝓝 x) (𝓝 (t x)) := by
    rw [← hK0]; exact Tendsto.comp hK.continuousAt hσt
  rw [← hσ0] at hD
  refine (hD.comp x hσ.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hσt.eventually hDπ,hπ,hmap,hsol,hKt.eventually hcoord',
    ht.continuousAt.eventually hcoord'] with v hπD hπt hm hsol' hK' ht'
  have hd := hm _ hπD.1
  have heq : q (K (σ v)) = q (t v) := sub_eq_zero.mp hsol'
  have hv : K (σ v) = t v := by
    have h1 : R (v,q (K (σ v))) = K (σ v) := hK' v hd.1
    rw [heq] at h1
    exact h1.symm.trans (ht' v hπt)
  exact (congrArg (ρ v) hv.symm).trans hd.2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
