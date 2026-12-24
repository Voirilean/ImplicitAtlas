import ImplicitAtlas.Specs.Full.EL.SectionExpTransport

/-!
# Tangent geometry of embedded constraint sets (Pardon B.1.5, C.3 p. 171)

* `trueTangentSpaceIsKernel`: the tangent cone of the zero set of a `C^r` submersion is the kernel
  of its differential.
* `localGeodesicConverse`: if the exponential map sends small tangent vectors of `D` into `D`, then
  conversely a small vector whose exponential lies in `D` is tangent.  The argument only uses that
  `g ∘ exp_x` is strictly differentiable at `0` with derivative `dg_x`.
-/

open Filter
open scoped Topology ContDiff

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.TangentGeometryExp

open ImplicitAtlas.Full.EL.ExpSections

private theorem cone_subset_kernel {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D N : Set E} {a : E} {g : E → F} {L : E →L[ℝ] F}
    (ha : a ∈ D) (hN : N ∈ 𝓝 a) (hd : HasFDerivAt g L a)
    (hz : ∀ y ∈ N, y ∈ D ↔ g y = 0) :
    tangentConeAt ℝ D a ⊆ (LinearMap.ker L.toLinearMap : Set E) := by
  rintro v ⟨c, d, hD, hc, hv⟩
  have hcn : ∀ᶠ n in atTop, c n ≠ 0 := by
    filter_upwards [hc.eventually_ge_atTop (1 : ℝ)] with n hn
    intro he
    rw [he, norm_zero] at hn
    exact (not_le_of_gt zero_lt_one) hn
  have hi : Tendsto (fun n => (c n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv] using tendsto_inv_atTop_zero.comp hc
  have hd0 : Tendsto d atTop (𝓝 (0 : E)) := by
    have hh := hi.smul hv
    rw [zero_smul] at hh
    refine hh.congr' ?_
    filter_upwards [hcn] with n hn
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hnear : Tendsto (fun n => a + d n) atTop (𝓝 a) := by
    simpa only [add_zero] using tendsto_const_nhds.add hd0
  have hza := (hz a (mem_of_mem_nhds hN)).mp ha
  have hlim := hd.hasFDerivWithinAt (s := Set.univ) |>.lim atTop
    (Eventually.of_forall fun _ => Set.mem_univ _) hc hv
  have hzero : (fun n => c n • (g (a + d n) - g a)) =ᶠ[atTop] fun _ => (0 : F) := by
    filter_upwards [hD, hnear hN] with n hn hnN
    rw [(hz _ hnN).mp hn, hza, sub_self, smul_zero]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)

private theorem curve_mem_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {a v : E} {γ : ℝ → E}
    (h0 : γ 0 = a) (hγ : HasDerivAt γ v 0)
    (hD : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ D) :
    v ∈ tangentConeAt ℝ D a := by
  have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := tendsto_inv_atTop_zero.comp hc
  have he : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 := by
    filter_upwards [hc.eventually_ge_atTop (1 : ℝ)] with n hn
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
  have huv : Tendsto (fun n : ℕ => (n : ℝ) • (n : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with n hn
    simp [smul_eq_mul, hn]
  refine ⟨fun n : ℕ => (n : ℝ), fun n => γ (n : ℝ)⁻¹ - a, ?_, ?_, ?_⟩
  · filter_upwards [ht.eventually hD] with n hn
    change γ ((n : ℝ)⁻¹) ∈ D at hn
    rw [add_comm a, sub_add_cancel]
    exact hn
  · simpa only [Real.norm_natCast] using hc
  · have hl := hγ.hasFDerivAt.hasFDerivWithinAt (s := Set.univ) |>.lim atTop
      (c := fun n : ℕ => (n : ℝ)) (d := fun n => (n : ℝ)⁻¹)
      (Eventually.of_forall fun _ => Set.mem_univ _)
      (by simpa only [Real.norm_natCast] using hc) huv
    simpa [h0] using hl

/-- Pardon B.1.5: the intrinsic tangent space of an embedded constraint set. -/
theorem trueTangentSpaceIsKernel (ι : Type) [Fintype ι] (r : ℕ) (κ : Type) [Fintype κ]
    (D : Set (ι → ℝ)) (a : ι → ℝ) : TrueTangentSpaceIsKernel r κ D a := by
  intro hr ha N g hN haN hg hz hsurj
  let E := ι → ℝ
  let F := κ → ℝ
  let L : E →L[ℝ] F := fderiv ℝ g a
  let K := LinearMap.ker L.toLinearMap
  have haN' := hN.mem_nhds haN
  have hg1 : ContDiffAt ℝ 1 g a :=
    (hg.contDiffAt haN').of_le (by exact_mod_cast hr)
  have hd : HasFDerivAt g L a := (hg1.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨R, hR⟩ := L.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hsurj a haN))
  have hRL (y : F) : L (R y) = y := LinearMap.congr_fun hR y
  let P : E →ₗ[ℝ] K :=
    (LinearMap.id - R.comp L.toLinearMap).codRestrict K fun x => by
      change L (x - R (L x)) = 0
      rw [map_sub, hRL, sub_self]
  let A := P.toContinuousLinearMap
  let B := A.prod L
  have hB : Function.Bijective B := by
    have hrecover (x : E) : (A x : E) + R (L x) = x := by
      change x - R (L x) + R (L x) = x
      exact sub_add_cancel _ _
    constructor
    · intro x y hxy
      have h1 : A x = A y := congrArg Prod.fst hxy
      have h2 : L x = L y := congrArg Prod.snd hxy
      rw [← hrecover x, ← hrecover y, h1, h2]
    · rintro ⟨k, y⟩
      have hk : L k = 0 := k.property
      have h2 : L ((k : E) + R y) = y := by rw [map_add, hk, hRL, zero_add]
      refine ⟨(k : E) + R y, Prod.ext ?_ h2⟩
      apply Subtype.ext
      change (k : E) + R y - R (L ((k : E) + R y)) = k
      rw [h2, add_sub_cancel_right]
  let e := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hB.1)
    (LinearMap.range_eq_top.mpr hB.2)
  let G := fun x => (A x, g x)
  have hG : ContDiffAt ℝ 1 G a := A.contDiff.contDiffAt.prod hg1
  have hDG : HasFDerivAt G (e : E →L[ℝ] (K × F)) a := A.hasFDerivAt.prod hd
  let T := hG.toPartialHomeomorph G hDG (by simp)
  have hs : a ∈ T.source := hG.mem_toPartialHomeomorph_source hDG (by simp)
  have ht : G a ∈ T.target := T.map_source hs
  have hback : T.symm (G a) = a := T.left_inv hs
  have hInv : HasFDerivAt T.symm (e.symm : (K × F) →L[ℝ] E) (G a) := by
    apply T.hasFDerivAt_symm ht
    rw [hback]
    exact hDG
  have hc : tangentConeAt ℝ D a = (K : Set E) := by
    apply Set.Subset.antisymm (cone_subset_kernel ha haN' hd hz)
    intro v hv
    let w : K := ⟨v, hv⟩
    let J : ℝ →L[ℝ] (K × F) := ContinuousLinearMap.smulRight
      (ContinuousLinearMap.id ℝ ℝ) (A v, 0)
    let line := fun t : ℝ => G a + J t
    have hl0 : line 0 = G a := by simp [line]
    have hl : HasFDerivAt line J 0 := J.hasFDerivAt.const_add _
    let γ := T.symm ∘ line
    have hg0 : γ 0 = a := by rw [show γ 0 = T.symm (line 0) from rfl, hl0, hback]
    have hig : HasFDerivAt T.symm (e.symm : (K × F) →L[ℝ] E) (line 0) := hl0 ▸ hInv
    have hγ := hig.comp 0 hl
    have hγ' : HasDerivAt γ v 0 := by
      convert hγ.hasDerivAt using 1
      symm
      change e.symm ((1 : ℝ) • (A v, (0 : F))) = v
      rw [one_smul]
      apply e.injective
      rw [e.apply_symm_apply]
      exact Prod.ext rfl (show L v = 0 from w.property).symm
    apply curve_mem_cone hg0 hγ'
    have hline : Tendsto line (𝓝 0) (𝓝 (G a)) := hl0 ▸ hl.continuousAt.tendsto
    have hnear : Tendsto γ (𝓝 0) (𝓝 a) := hg0 ▸ hγ.continuousAt.tendsto
    filter_upwards [hline (T.open_target.mem_nhds ht), hnear haN'] with t ht' hnt
    apply (hz _ hnt).mpr
    have heq := congrArg Prod.snd (T.right_inv ht')
    change g (γ t) = (line t).2 at heq
    simpa [line, G, J, (hz a haN).mp ha] using heq
  have hspan : trueTangentSpace D a = K := by
    rw [trueTangentSpace, hc, Submodule.span_eq]
  exact ⟨hc.trans (congrArg (fun S : Submodule ℝ E => (S : Set E)) hspan).symm,
    congrArg (fun S : Submodule ℝ E => (S : Set E)) hspan⟩

/-- Pardon C.3 p. 171: near `x` the exponential preimage of `D` is exactly `T_x D`. -/
theorem localGeodesicConverse (ι : Type) [Fintype ι] [DecidableEq ι] (E : ExpTransportData ι)
    (hE : SmoothExpTransport E) : LocalGeodesicConverse E := by
  rintro D x ⟨hx, ⟨d, hemb⟩, ε₀, hε₀, hball⟩
  obtain ⟨-, N, g, hN, hxN, hg, hz, hsurj⟩ := hemb 1 le_rfl
  have hker := trueTangentSpaceIsKernel ι 1 (Fin d) D x le_rfl hx N g hN hxN hg hz hsurj
  let L : (ι → ℝ) →L[ℝ] (Fin d → ℝ) := fderiv ℝ g x
  have mem_T : ∀ v, v ∈ trueTangentSpace D x ↔ L v = 0 := fun v => Set.ext_iff.mp hker.2 v
  obtain ⟨R₀, hR⟩ := L.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hsurj x hxN))
  let R : (Fin d → ℝ) →L[ℝ] (ι → ℝ) := R₀.toContinuousLinearMap
  have hLR : ∀ y, L (R y) = y := fun y => LinearMap.congr_fun hR y
  -- `g ∘ exp_x` is strictly differentiable at `0` with derivative `L`
  have hexpC : ContDiffAt ℝ 1 (fun v => E.exp x v) 0 := by
    have h1 := (hE.2.2 1).1
    have h2 : ContDiffAt ℝ 1 (fun q : (ι → ℝ) × (ι → ℝ) => E.exp q.1 q.2) (x, 0) := by
      have := h1.contDiffAt (E.isOpen_expDom.mem_nhds (E.zero_mem x))
      exact_mod_cast this
    exact h2.comp (0 : ι → ℝ) (contDiffAt_const.prod contDiffAt_id)
  have hexp : HasStrictFDerivAt (fun v => E.exp x v)
      (ContinuousLinearMap.id ℝ (ι → ℝ)) 0 :=
    hexpC.hasStrictFDerivAt' (E.hasFDerivAt_exp x) le_rfl
  have hgC : ContDiffAt ℝ 1 g x := by
    have := hg.contDiffAt (hN.mem_nhds hxN)
    exact_mod_cast this
  have hgx : HasStrictFDerivAt g L (E.exp x 0) := by
    rw [E.exp_zero]
    exact hgC.hasStrictFDerivAt le_rfl
  have hh : HasStrictFDerivAt (fun v => g (E.exp x v)) L 0 := by
    have := hgx.comp (0 : ι → ℝ) hexp
    rwa [ContinuousLinearMap.comp_id] at this
  -- the projection onto `ker L`
  let τ : (ι → ℝ) → (ι → ℝ) := fun v => v - R (L v)
  have hτL : ∀ v, L (τ v) = 0 := fun v => by
    change L (v - R (L v)) = 0
    rw [map_sub, hLR, sub_self]
  have hτ : Tendsto τ (𝓝 0) (𝓝 0) := by
    have hc : Continuous τ := continuous_id.sub (R.continuous.comp L.continuous)
    have h0 : τ 0 = 0 := by simp [τ]
    have := hc.tendsto 0
    rwa [h0] at this
  have hball0 : ∀ᶠ v in 𝓝 (0 : ι → ℝ), v ∈ Metric.ball (0 : ι → ℝ) ε₀ :=
    Metric.ball_mem_nhds 0 hε₀
  have hexpN : ∀ᶠ v in 𝓝 (0 : ι → ℝ), E.exp x v ∈ N := by
    have hc : Tendsto (fun v => E.exp x v) (𝓝 0) (𝓝 x) := by
      have := hexp.hasFDerivAt.continuousAt.tendsto
      rwa [E.exp_zero] at this
    exact hc (hN.mem_nhds hxN)
  let c : ℝ := (‖R‖ + 1)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hest : ∀ᶠ v in 𝓝 (0 : ι → ℝ),
      ‖g (E.exp x v) - g (E.exp x (τ v)) - L (v - τ v)‖ ≤ c * ‖v - τ v‖ := by
    have hpair : Tendsto (fun v => (v, τ v)) (𝓝 0) (𝓝 ((0 : ι → ℝ), (0 : ι → ℝ))) := by
      rw [nhds_prod_eq]
      exact Filter.Tendsto.prod_mk tendsto_id hτ
    exact hpair.eventually (hh.isLittleO.def hc)
  have all := hball0.and (hexpN.and ((hτ.eventually hball0).and ((hτ.eventually hexpN).and hest)))
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp all
  refine ⟨δ, hδ, fun v hv => ?_⟩
  obtain ⟨hv0, hvN, htb, htN, hv_est⟩ := H (Metric.mem_ball.mp hv)
  refine ⟨(hball v hv0).1, fun hD => ?_, (hball v hv0).2⟩
  have htD : E.exp x (τ v) ∈ D := (hball _ htb).2 ((mem_T _).mpr (hτL v))
  have e1 : g (E.exp x v) = 0 := (hz _ hvN).mp hD
  have e2 : g (E.exp x (τ v)) = 0 := (hz _ htN).mp htD
  have e3 : v - τ v = R (L v) := by
    change v - (v - R (L v)) = R (L v)
    exact sub_sub_cancel _ _
  rw [e1, e2, e3, hLR, sub_self, zero_sub, norm_neg] at hv_est
  have hle : ‖L v‖ ≤ c * (‖R‖ * ‖L v‖) :=
    hv_est.trans (mul_le_mul_of_nonneg_left (R.le_opNorm _) hc.le)
  have hzero : ‖L v‖ = 0 := by
    have hpos : 0 < ‖R‖ + 1 := by positivity
    have h2 : (‖R‖ + 1) * ‖L v‖ ≤ ‖R‖ * ‖L v‖ := by
      have := mul_le_mul_of_nonneg_left hle hpos.le
      rwa [show (‖R‖ + 1) * (c * (‖R‖ * ‖L v‖)) = ‖R‖ * ‖L v‖ by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]] at this
    have h3 := norm_nonneg (L v)
    rw [add_mul, one_mul] at h2
    linarith
  exact (mem_T v).mpr (norm_eq_zero.mp hzero)

/-- The two tangent-geometry facts required by card PRA01-TG. -/
theorem tangentCone_kernel_and_localGeodesicConverse :
    (∀ (ι : Type) [Fintype ι] (r : ℕ) (κ : Type) [Fintype κ] (D : Set (ι → ℝ)) (x : ι → ℝ),
      TrueTangentSpaceIsKernel r κ D x) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : ExpTransportData ι), SmoothExpTransport E →
      LocalGeodesicConverse E :=
  ⟨trueTangentSpaceIsKernel, localGeodesicConverse⟩

end ImplicitAtlas.Full.EL.Impl.TangentGeometryExp

end
