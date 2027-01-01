import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Roots of a one-parameter family of equations with invertible derivative. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.FamilyRoot

open Set Filter Topology

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem family_root (Φ : ℝ × E → G) (x₀ : E) (D : ℝ × E →L[ℝ] G)
    (hstrict : HasStrictFDerivAt Φ D (0, x₀))
    (h0 : Φ (0, x₀) = 0) (e : E ≃L[ℝ] G) (he : HasFDerivAt (fun x => Φ (0, x)) (e : E →L[ℝ] G) x₀)
    (g' : G) (hg : HasDerivAt (fun s => Φ (s, x₀)) g' 0) :
    ∃ x_path : ℝ → E, x_path 0 = x₀ ∧ HasDerivAt x_path (-e.symm g') 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), Φ (s, x_path s) = 0) ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ), x₀), Φ q = 0 → q.2 = x_path q.1 := by
  set u₀ : E := e.symm g' with hu₀
  have hDx : ∀ dx : E, D (0, dx) = e dx := by
    intro dx
    have h1 : HasFDerivAt (fun x => Φ (0, x)) (D.comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ :=
      hstrict.hasFDerivAt.comp x₀ (hasFDerivAt_prod_mk_right (0 : ℝ) x₀)
    have h2 := h1.unique he
    exact congrArg (fun L => L dx) h2
  have hDt : D (1, 0) = g' := by
    have h1 : HasFDerivAt (fun s => Φ (s, x₀)) (D.comp (ContinuousLinearMap.inl ℝ ℝ E)) 0 :=
      hstrict.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prod_mk_left (0 : ℝ) x₀)
    exact h1.hasDerivAt.unique hg
  let ψ : ℝ × E → ℝ × E := fun q => (q.1, e.symm (Φ q))
  let L : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    { toFun := fun q => (q.1, q.1 • u₀ + q.2)
      invFun := fun q => (q.1, q.2 - q.1 • u₀)
      left_inv := fun ⟨t, x⟩ => by ext <;> simp
      right_inv := fun ⟨t, y⟩ => by ext <;> simp
      map_add' := fun ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ => by
        refine Prod.ext rfl ?_
        show (t₁ + t₂) • u₀ + (x₁ + x₂) = t₁ • u₀ + x₁ + (t₂ • u₀ + x₂)
        rw [add_smul]
        abel
      map_smul' := fun c ⟨t, x⟩ => by
        refine Prod.ext rfl ?_
        show (c * t) • u₀ + c • x = c • (t • u₀ + x)
        rw [smul_add, mul_smul]
      continuous_toFun := continuous_fst.prod_mk
        ((continuous_fst.smul continuous_const).add continuous_snd)
      continuous_invFun := continuous_fst.prod_mk
        (continuous_snd.sub (continuous_fst.smul continuous_const)) }
  have hψ : HasStrictFDerivAt ψ (L : ℝ × E →L[ℝ] ℝ × E) (0, x₀) := by
    have h2 := e.symm.hasStrictFDerivAt.comp (0, x₀) hstrict
    refine (hasStrictFDerivAt_fst.prod h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ => Prod.ext rfl ?_
    show e.symm (D (dt, dx)) = dt • u₀ + dx
    have hsplit : (dt, dx) = dt • ((1 : ℝ), (0 : E)) + ((0 : ℝ), dx) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [hsplit, map_add, map_smul, hDt, hDx, map_add, map_smul, e.symm_apply_apply]
  have hψ0 : ψ (0, x₀) = (0, 0) := by
    simp [ψ, h0]
  let Ψ := hψ.localInverse ψ L (0, x₀)
  let x_path : ℝ → E := fun t => (Ψ (t, 0)).2
  have hx0 : x_path 0 = x₀ := by
    have h := hψ.localInverse_apply_image (f := ψ) (f' := L) (a := (0, x₀))
    rw [hψ0] at h
    exact congrArg Prod.snd h
  have hx_deriv : HasDerivAt x_path (-u₀) 0 := by
    have hΨ := hψ.to_localInverse
    rw [hψ0] at hΨ
    have hcomp := (hasStrictFDerivAt_snd.comp ((0 : ℝ), (0 : E)) hΨ).hasFDerivAt.comp (0 : ℝ)
      (hasFDerivAt_prod_mk_left (𝕜 := ℝ) (0 : ℝ) (0 : E))
    have h1 := hcomp.hasDerivAt
    have hval : (L.symm (1, 0)).2 = -u₀ := by
      show (0 : E) - (1 : ℝ) • u₀ = -u₀
      simp
    exact hval ▸ h1
  refine ⟨x_path, hx0, hx_deriv, ?_, ?_⟩
  swap
  · filter_upwards [hψ.eventually_left_inverse] with q hq hq0
    have h1 : ψ q = (q.1, 0) := by simp [ψ, hq0]
    have h2 : Ψ (q.1, 0) = q := by
      rw [← h1]
      exact hq
    exact (congrArg Prod.snd h2).symm
  have h_right := hψ.eventually_right_inverse
  rw [hψ0] at h_right
  have hpair : ContinuousAt (fun t : ℝ => (t, (0 : E))) 0 :=
    continuousAt_id.prod continuousAt_const
  filter_upwards [hpair.eventually h_right] with t ht
  have h1 : (Ψ (t, 0)).1 = t := congrArg Prod.fst ht
  have h2 : e.symm (Φ (Ψ (t, 0))) = 0 := congrArg Prod.snd ht
  have h3 : Ψ (t, 0) = (t, x_path t) := Prod.ext h1 rfl
  rw [h3] at h2
  exact e.symm.map_eq_zero_iff.1 h2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.FamilyRoot
