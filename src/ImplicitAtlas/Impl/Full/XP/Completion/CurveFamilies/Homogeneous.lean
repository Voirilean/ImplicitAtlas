import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Directional
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchUnit

/-! Finite interpolation identities imply homogeneity and joint
holomorphy. The identity also passes to slopes at the node. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {J : Type} (s : Finset J) (a : J → V) (L : J → Form V d)
    {r : ℝ}

def regular (d : ℕ) (u : V → E) :=
  (∀ v, AnalyticAt ℂ u v) ∧ ∀ v (t : ℂ), u (t • v) = t^d • u v

def regularField (d : ℕ) (r : ℝ) (u : V → ℂ → ℂ) :=
  (∀ z ∈ ball (0 : ℂ) r, ∀ v, AnalyticAt ℂ (fun p : ℂ × V => u p.2 p.1) (z,v)) ∧
    (∀ z ∈ ball (0 : ℂ) r, ∀ v (t : ℂ), u (t • v) z = t^d * u v z)

theorem of_identity {u : V → E}
    (hu : ∀ v, u v = ∑ j ∈ s, L j (fun _ => v) • u (a j)) :
    regular d u := by
  constructor
  · intro v
    have h := Finset.analyticAt_sum (f := fun j w => L j (fun _ => w) • u (a j)) s
      (fun j _ => (diagonal (L j) v).smul analyticAt_const)
    exact h.congr (Eventually.of_forall fun w => (hu w).symm)
  intro v t
  rw [hu (t • v),hu v,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [scale,mul_smul]

theorem field_of_identity {u : V → ℂ → ℂ}
    (ha : ∀ v, AnalyticOnNhd ℂ (u v) (ball 0 r))
    (hu : ∀ v, ∀ z ∈ ball (0 : ℂ) r, u v z = ∑ j ∈ s, L j (fun _ => v) * u (a j) z) :
    regularField d r u := by
  constructor
  · intro z hz v
    let C : (ℂ × V) →L[ℂ] (Fin d → V) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.snd ℂ ℂ V)
    have hL (j : J) : AnalyticAt ℂ (fun p : ℂ × V => L j (fun _ => p.2)) (z,v) :=
      (L j).analyticAt.comp (f := C) (C.analyticAt (z,v))
    have hf (j : J) : AnalyticAt ℂ (fun p : ℂ × V => u (a j) p.1) (z,v) :=
      (ha (a j) z hz).comp (f := Prod.fst) analyticAt_fst
    have h := Finset.analyticAt_sum (𝕜 := ℂ)
      (f := fun j (p : ℂ × V) => L j (fun _ => p.2) * u (a j) p.1) s
      (c := (z,v)) (fun j _ => (hL j).mul (hf j))
    apply h.congr
    filter_upwards [continuousAt_fst (isOpen_ball.mem_nhds hz)] with p hp
    exact (hu _ _ hp).symm
  intro z hz v t
  rw [hu _ _ hz,hu v z hz,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [scale,mul_assoc]

theorem slope_of_identity {u : V → ℂ → ℂ}
    (hr : 0 < r) (ha : ∀ v, DifferentiableOn ℂ (u v) (ball 0 r))
    (h0 : ∀ v, u v 0 = 0)
    (hu : ∀ v, ∀ z ∈ ball (0 : ℂ) r, u v z = ∑ j ∈ s, L j (fun _ => v) * u (a j) z) :
    regularField d r (fun v => dslope (u v) 0) := by
  have hs := fun v => BranchUnit.slope_analytic hr (ha v)
  apply field_of_identity s a L hs
  intro v z hz
  have h : ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 →
      dslope (u v) 0 w = ∑ j ∈ s, L j (fun _ => v) * dslope (u (a j)) 0 w := by
    intro w hw hn
    apply mul_left_cancel₀ hn
    rw [BranchUnit.factor _ (h0 v),hu _ _ hw,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm,BranchUnit.factor _ (h0 (a j))]
  by_cases he : z = 0
  · subst z
    have h1 := (hs v 0 hz).continuousAt.continuousWithinAt (s := {0}ᶜ)
    have h2 := (Finset.analyticAt_sum
      (f := fun j w => L j (fun _ => v) * dslope (u (a j)) 0 w) s
      (fun j _ => analyticAt_const.mul (hs (a j) 0 hz))).continuousAt.continuousWithinAt
      (s := {0}ᶜ)
    apply tendsto_nhds_unique h1
    apply h2.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)] with w hw hm
    exact (h _ hm hw).symm
  exact h _ hz he

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
