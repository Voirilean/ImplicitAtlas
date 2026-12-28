import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.IFT

/-!
# Solving a half space equation in a fixed affine slice

`G` is smooth on `U ∩ {t ≥ 0}`, vanishes at `(q₀, 0)` and its derivative in `q` there is onto.
For a right inverse `N` of this derivative, `Ψ v (q, t)` is the solution of `G (q', t) = v` with
`q' ∈ q + im N`.  The solution is found with the inverse function theorem for the extension of `G`
across `t = 0` used in `IFT`.
-/

open scoped Topology ContDiff
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas

theorem exists_slice_solver {Q R : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (U : Set (Q × ℝ)) (hU : IsOpen U) (G : Q × ℝ → R)
    (hG : ContDiffOn ℝ ∞ G (U ∩ {z | 0 ≤ z.2})) (q₀ : Q) (h₀U : (q₀, (0:ℝ)) ∈ U)
    (h₀ : G (q₀, 0) = 0)
    (hsurj : ∀ w : R, ∃ v : Q, fderivWithin ℝ G (U ∩ {z | 0 ≤ z.2}) (q₀, 0) (v, 0) = w) :
    ∃ (Gt : Q × ℝ → R) (N : R →L[ℝ] Q) (Ψ : R → Q × ℝ → Q) (δ : ℝ), 0 < δ ∧
      (∀ z : Q × ℝ, 0 ≤ z.2 → Gt z = G z) ∧
      ContinuousOn (fun a : R × (Q × ℝ) => Ψ a.1 a.2)
        (Metric.ball (0 : R) δ ×ˢ Metric.ball ((q₀, 0) : Q × ℝ) δ) ∧
      (∀ (v : R) (p : Q × ℝ), ‖v‖ < δ → dist p (q₀, 0) < δ → ∃ ν : R, Ψ v p = p.1 + N ν) ∧
      (∀ (v : R) (p : Q × ℝ), ‖v‖ < δ → dist p (q₀, 0) < δ → Gt (Ψ v p, p.2) = v) ∧
      (∀ (v : R) (p : Q × ℝ) (ν : R), ‖v‖ < δ → dist p (q₀, 0) < δ → dist (p.1 + N ν) q₀ < δ →
        Gt (p.1 + N ν, p.2) = v → Ψ v p = p.1 + N ν) := by
  have hext := IFT.hasStrictFDerivAt_extend hU hG q₀ h₀U
  set L : Q × ℝ →L[ℝ] R := fderivWithin ℝ G (U ∩ {z | 0 ≤ z.2}) (q₀, 0) with hL
  let L₁ : Q →ₗ[ℝ] R := (L : Q × ℝ →ₗ[ℝ] R).comp (LinearMap.inl ℝ Q ℝ)
  have hL₁ : LinearMap.range L₁ = ⊤ := LinearMap.range_eq_top.2 fun w => hsurj w
  obtain ⟨N₀, hN₀⟩ := L₁.exists_rightInverse_of_surjective hL₁
  let N : R →L[ℝ] Q := LinearMap.toContinuousLinearMap N₀
  have hLN : ∀ ν : R, L (N ν, 0) = ν := fun ν => LinearMap.congr_fun hN₀ ν
  let Gt : Q × ℝ → R := IFT.extend G L
  have hGt : ∀ z : Q × ℝ, 0 ≤ z.2 → Gt z = G z := fun z hz => IFT.extend_of_nonneg G L z hz
  let A : (Q × ℝ) × R →L[ℝ] Q × ℝ :=
    ((ContinuousLinearMap.fst ℝ Q ℝ).comp (ContinuousLinearMap.fst ℝ (Q × ℝ) R) +
        N.comp (ContinuousLinearMap.snd ℝ (Q × ℝ) R)).prod
      ((ContinuousLinearMap.snd ℝ Q ℝ).comp (ContinuousLinearMap.fst ℝ (Q × ℝ) R))
  have hA : ∀ x : (Q × ℝ) × R, A x = (x.1.1 + N x.2, x.1.2) := fun x => rfl
  have hLA : ∀ x : (Q × ℝ) × R, L (A x) = L x.1 + x.2 := by
    intro x
    have e : A x = x.1 + (N x.2, 0) := by
      rw [hA]
      exact Prod.ext rfl (add_zero _).symm
    rw [e, map_add, hLN]
  let Φ : (Q × ℝ) × R → (Q × ℝ) × R := fun x => (x.1, Gt (A x))
  let x₀ : (Q × ℝ) × R := ((q₀, 0), 0)
  have hAx₀ : A x₀ = (q₀, 0) := by
    rw [hA]
    show (q₀ + N 0, (0 : ℝ)) = (q₀, 0)
    rw [map_zero, add_zero]
  let E : ((Q × ℝ) × R) ≃L[ℝ] (Q × ℝ) × R :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ (Q × ℝ) R).prod (L.comp A))
      ((ContinuousLinearMap.fst ℝ (Q × ℝ) R).prod
        (ContinuousLinearMap.snd ℝ (Q × ℝ) R - L.comp (ContinuousLinearMap.fst ℝ (Q × ℝ) R)))
      (fun x => by
        refine Prod.ext rfl ?_
        show L (A x) - L x.1 = x.2
        rw [hLA, add_sub_cancel_left])
      (fun x => by
        refine Prod.ext rfl ?_
        show L (A (x.1, x.2 - L x.1)) = x.2
        rw [hLA]
        show L x.1 + (x.2 - L x.1) = x.2
        rw [add_sub_cancel])
  have hΦ : HasStrictFDerivAt Φ (E : (Q × ℝ) × R →L[ℝ] (Q × ℝ) × R) x₀ := by
    have h1 : HasStrictFDerivAt Gt L (A x₀) := by
      rw [hAx₀]
      exact hext
    exact hasStrictFDerivAt_fst.prod (h1.comp x₀ A.hasStrictFDerivAt)
  let Ph := hΦ.toPartialHomeomorph Φ
  have hPh : ∀ x, Ph x = Φ x := fun x => congrFun hΦ.toPartialHomeomorph_coe x
  have hx₀ : x₀ ∈ Ph.source := hΦ.mem_toPartialHomeomorph_source
  have hΦx₀ : Φ x₀ = ((q₀, 0), 0) := by
    refine Prod.ext rfl ?_
    show Gt (A x₀) = 0
    rw [hAx₀, hGt _ (le_refl (0 : ℝ)), h₀]
  have hΦx₀t : Φ x₀ ∈ Ph.target := hΦ.image_mem_toPartialHomeomorph_target
  obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 Ph.open_source x₀ hx₀
  have hsymm : ∀ᶠ y in 𝓝 (Φ x₀), y ∈ Ph.target ∧ Ph.symm y ∈ Metric.ball x₀ ρ := by
    refine Filter.Eventually.and (Ph.open_target.mem_nhds hΦx₀t) ?_
    refine (Ph.continuousAt_symm hΦx₀t).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
    rw [← hPh, Ph.left_inv hx₀]
    exact Metric.mem_ball_self hρ
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 hsymm
  have hL1 : 0 < ‖L‖ + 1 := by positivity
  set δ : ℝ := min δ₁ (min ρ (ρ / (2 * (‖L‖ + 1)))) with hδdef
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hρ (by positivity))
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ2 : δ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ ρ / (2 * (‖L‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have htarget : ∀ (v : R) (p : Q × ℝ), ‖v‖ < δ → dist p (q₀, 0) < δ →
      (p, v) ∈ Ph.target ∧ Ph.symm (p, v) ∈ Metric.ball x₀ ρ := by
    intro v p hv hp
    refine h₁ ?_
    rw [hΦx₀, Prod.dist_eq]
    refine max_lt (lt_of_lt_of_le hp hδ1) ?_
    show dist v 0 < δ₁
    rw [dist_zero_right]
    exact lt_of_lt_of_le hv hδ1
  let Ψ : R → Q × ℝ → Q := fun v p => p.1 + N (Ph.symm (p, v)).2
  refine ⟨Gt, N, Ψ, δ, hδ, hGt, ?_, fun v p _ _ => ⟨_, rfl⟩, ?_, ?_⟩
  · have hc : ContinuousOn (fun a : R × (Q × ℝ) => Ph.symm (a.2, a.1))
        (Metric.ball (0 : R) δ ×ˢ Metric.ball ((q₀, 0) : Q × ℝ) δ) := by
      refine Ph.continuousOn_symm.comp (continuous_snd.prod_mk continuous_fst).continuousOn ?_
      rintro ⟨v, p⟩ ⟨hv, hp⟩
      exact (htarget v p (by simpa using hv) hp).1
    exact (continuous_fst.comp continuous_snd).continuousOn.add
      (N.continuous.comp_continuousOn hc.snd)
  · intro v p hv hp
    obtain ⟨ht, _⟩ := htarget v p hv hp
    have h := Ph.right_inv ht
    rw [hPh] at h
    have h1 : (Ph.symm (p, v)).1 = p := congrArg Prod.fst h
    have h2 : Gt (A (Ph.symm (p, v))) = v := congrArg Prod.snd h
    rw [hA, h1] at h2
    exact h2
  · intro v p ν hv hp hq hGq
    have hpq : dist p.1 q₀ < δ := lt_of_le_of_lt (le_max_left _ _) hp
    have hNν : ‖N ν‖ < 2 * δ := by
      have h : ‖N ν‖ = dist (p.1 + N ν) p.1 := by rw [dist_eq_norm, add_sub_cancel_left]
      rw [h, two_mul]
      exact lt_of_le_of_lt (dist_triangle_right _ _ q₀) (add_lt_add hq hpq)
    have hν : ‖ν‖ < ρ := by
      have h1 : ‖ν‖ ≤ ‖L‖ * ‖N ν‖ := by
        have h := L.le_opNorm (N ν, (0 : ℝ))
        rw [hLN] at h
        have e : ‖((N ν, 0) : Q × ℝ)‖ = ‖N ν‖ := by
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        rwa [e] at h
      have h2 : (‖L‖ + 1) * (2 * δ) ≤ ρ := by
        have h := mul_le_mul_of_nonneg_left hδ3 (le_of_lt (by positivity : 0 < 2 * (‖L‖ + 1)))
        rw [mul_div_cancel₀ _ (by positivity : (2 * (‖L‖ + 1)) ≠ 0)] at h
        linarith
      have h3 : ‖L‖ * ‖N ν‖ < (‖L‖ + 1) * (2 * δ) := by
        have h4 : ‖L‖ * ‖N ν‖ ≤ ‖L‖ * (2 * δ) :=
          mul_le_mul_of_nonneg_left hNν.le (norm_nonneg _)
        have h5 : ‖L‖ * (2 * δ) < (‖L‖ + 1) * (2 * δ) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
        exact lt_of_le_of_lt h4 h5
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h2)
    have hsrc : ((p, ν) : (Q × ℝ) × R) ∈ Ph.source := by
      refine hρs ?_
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt (lt_of_lt_of_le hp hδ2) ?_
      show dist ν 0 < ρ
      rwa [dist_zero_right]
    have hΦp : Ph (p, ν) = (p, v) := by
      rw [hPh]
      refine Prod.ext rfl ?_
      show Gt (A (p, ν)) = v
      rw [hA]
      exact hGq
    have h := Ph.left_inv hsrc
    rw [hΦp] at h
    show p.1 + N (Ph.symm (p, v)).2 = p.1 + N ν
    rw [h]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
