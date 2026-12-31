import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Transverse
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

/-!
# Local Existence and Uniqueness of Transverse Intersections on Holomorphic Curve Patches

Combines rescaled `PerturbedC1Close` (`F = F₀ = 0`), `ChartPDE.jhol_chart_pde`,
`ChartPDE.hausdorff_implies_c0_close`, and `Transverse.exists_unique_transverse_zero` to prove
that for any `J`-holomorphic map `u₀` intersecting a local codimension-2 submanifold transversely
at a smooth point `p₀ ∈ Q.F.fibre b₀`, every Hausdorff-close `J`-holomorphic map `u` on a nearby
fibre `b` has a unique intersection point in a small neighborhood `W_p` of `p₀`, with preserved
interior membership and transversality.
-/
noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.SliceHomeoBwdStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Transverse
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartSolve

section Rescale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Rescaling `PerturbedC1Close` (with zero inhomogeneity `F = F₀ = 0`) from `ball 0 R₁` to
`ball 0 1` yields `C⁰`-to-`C¹` stability on any smaller disc `ball 0 R₂` (`0 < R₂ < R₁`). -/
lemma rescaled_c1_close (hC1 : PerturbedC1Close)
    (A : E → E →L[ℝ] E) (V : Set E) (hV_open : IsOpen V)
    (hA_smooth : ContDiffOn ℝ ∞ A V)
    (hA_sq : ∀ y ∈ V, ∀ w : E, A y (A y w) = -w)
    (v₀ : ℂ → E) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₂_lt : R₂ < R₁)
    (hv₀_maps : Set.MapsTo v₀ (ball 0 R₁) V)
    (hv₀_smooth : ContDiffOn ℝ ∞ v₀ (ball 0 R₁))
    (hv₀_pde : ∀ z ∈ ball (0 : ℂ) R₁, fderiv ℝ v₀ z Complex.I - A (v₀ z) (fderiv ℝ v₀ z 1) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ v : ℂ → E,
        Set.MapsTo v (ball 0 R₁) V → ContDiffOn ℝ ∞ v (ball 0 R₁) →
        (∀ z ∈ ball (0 : ℂ) R₁, fderiv ℝ v z Complex.I - A (v z) (fderiv ℝ v z 1) = 0) →
        (∀ z ∈ ball (0 : ℂ) R₁, ‖v z - v₀ z‖ < δ) →
        ∀ z ∈ ball (0 : ℂ) R₂, ‖fderiv ℝ v z - fderiv ℝ v₀ z‖ < ε := by
  let s : ℂ →L[ℝ] ℂ := R₁ • ContinuousLinearMap.id ℝ ℂ
  have hs_apply : ∀ w : ℂ, s w = R₁ • w := fun _ => rfl
  have hs_maps : Set.MapsTo s (ball (0 : ℂ) 1) (ball (0 : ℂ) R₁) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [hs_apply, norm_smul, Real.norm_of_nonneg (le_of_lt hR₁)]
    nlinarith
  have hfderiv_comp : ∀ (v : ℂ → E), ContDiffOn ℝ ∞ v (ball 0 R₁) →
      ∀ w ∈ ball (0 : ℂ) 1, fderiv ℝ (v ∘ s) w = R₁ • fderiv ℝ v (s w) := by
    intro v hv w hw
    have hdv : DifferentiableAt ℝ v (s w) :=
      (hv.differentiableOn (by simp) (s w) (hs_maps hw)).differentiableAt
        (isOpen_ball.mem_nhds (hs_maps hw))
    have h1 := (hdv.hasFDerivAt.comp w s.hasFDerivAt).fderiv
    rw [h1]
    ext u
    simp [s, map_smul]
  have hpde_rescale : ∀ (v : ℂ → E), ContDiffOn ℝ ∞ v (ball 0 R₁) →
      (∀ z ∈ ball (0 : ℂ) R₁, fderiv ℝ v z Complex.I - A (v z) (fderiv ℝ v z 1) = 0) →
      ∀ w ∈ ball (0 : ℂ) 1,
        fderiv ℝ (v ∘ s) w Complex.I - A ((v ∘ s) w) (fderiv ℝ (v ∘ s) w 1) = (0 : ℂ × E → E) (w, (v ∘ s) w) := by
    intro v hv hpde w hw
    rw [hfderiv_comp v hv w hw]
    simp only [ContinuousLinearMap.smul_apply, map_smul, ← smul_sub, Function.comp_apply,
      Pi.zero_apply]
    rw [hpde (s w) (hs_maps hw), smul_zero]
  have hF0 : ContDiffOn ℝ ∞ (0 : ℂ × E → E) (ball (0 : ℂ) 1 ×ˢ V) := contDiffOn_const
  obtain ⟨δ, hδ_pos, hδ⟩ := hC1 E A V hV_open hA_smooth hA_sq (v₀ ∘ s) 0
    (fun w hw => hv₀_maps (hs_maps hw))
    (hv₀_smooth.comp s.contDiff.contDiffOn hs_maps)
    hF0 (hpde_rescale v₀ hv₀_smooth hv₀_pde)
    (R₂ / R₁) (div_pos hR₂ hR₁) ((div_lt_one hR₁).mpr hR₂_lt)
    (R₁ * ε) (mul_pos hR₁ hε)
  refine ⟨δ, hδ_pos, fun v hv_maps hv_smooth hv_pde hC0 z hz => ?_⟩
  let w : ℂ := R₁⁻¹ • z
  have hw_ball : w ∈ ball (0 : ℂ) (R₂ / R₁) := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hR₁))]
    calc R₁⁻¹ * ‖z‖ < R₁⁻¹ * R₂ := mul_lt_mul_of_pos_left hz (inv_pos.mpr hR₁)
      _ = R₂ / R₁ := by rw [div_eq_inv_mul]
  have hw_unit : w ∈ ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball ((div_lt_one hR₁).mpr hR₂_lt).le hw_ball
  have hsw : s w = z := by
    rw [hs_apply]; simp only [w, smul_smul]; rw [mul_inv_cancel₀ (ne_of_gt hR₁), one_smul]
  have hbound := hδ (v ∘ s) 0
    (fun u hu => hv_maps (hs_maps hu))
    (hv_smooth.comp s.contDiff.contDiffOn hs_maps)
    hF0 (hpde_rescale v hv_smooth hv_pde)
    (fun u hu => hC0 (s u) (hs_maps hu))
    (fun _ _ _ _ _ => by simp [hδ_pos])
    w hw_ball
  rw [hfderiv_comp v hv_smooth w hw_unit, hfderiv_comp v₀ hv₀_smooth w hw_unit, hsw,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hR₁)] at hbound
  exact lt_of_mul_lt_mul_left hbound (le_of_lt hR₁)

end Rescale

section Intersection

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}

/-- Local existence and uniqueness of a transverse intersection with a local codimension-2
submanifold `(V_int, S_car, c, p_lin)` for `J`-holomorphic maps Hausdorff-close to `u₀`. -/
theorem exists_unique_transverse_intersection
    {g k : ℕ} {Q : CurvePatch g k} (hQ : CurvePatchHolomorphic Q)
    (J : TameJ M) (hC1 : PerturbedC1Close)
    (gm : AN.GraphMetric Q.T X)
    {b₀ : Q.B} {p₀ : Q.T}
    (hp₀_proj : Q.F.proj p₀ = b₀)
    (hp₀_smooth : p₀ ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k))
    (W_req : Set Q.T) (hW_req_open : IsOpen W_req) (hp₀_Wreq : p₀ ∈ W_req)
    (u₀ : Q.F.fibre b₀ → X)
    (hu₀ : IsHolomorphicOnNormalization J (Q.geom.norm b₀).surface (Q.geom.norm b₀).ν u₀)
    (c : PartialHomeomorph X E)
    (hc : letI := J.ac.manifold; c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (p_lin : E →L[ℝ] ℝ × ℝ)
    (V_int S_car : Set X) (hV_open : IsOpen V_int) (hV_sub : V_int ⊆ c.source)
    (hu₀_mem : u₀ ⟨p₀, hp₀_proj⟩ ∈ V_int)
    (hu₀_zero : p_lin (c (u₀ ⟨p₀, hp₀_proj⟩)) = 0)
    (hchar : ∀ x ∈ V_int, x ∈ S_car ↔ p_lin (c x) = 0)
    (htrans : ∀ w₀ : (Q.geom.norm b₀).surface.carrier,
      ((Q.geom.norm b₀).ν w₀).val = p₀ →
      Function.Surjective (p_lin.comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u₀ ((Q.geom.norm b₀).ν w₀))).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u₀ ∘ (Q.geom.norm b₀).ν) w₀)))) :
    ∃ (W_p : Set Q.T) (U_B : Set Q.B) (δ : ℝ),
      IsOpen W_p ∧ p₀ ∈ W_p ∧ W_p ⊆ W_req ∧
      IsOpen U_B ∧ b₀ ∈ U_B ∧ 0 < δ ∧
      ∀ (b : Q.B), b ∈ U_B → ∀ (u : Q.F.fibre b → X),
        IsHolomorphicOnNormalization J (Q.geom.norm b).surface (Q.geom.norm b).ν u →
        gm.hausdorffEdist (Set.range fun w : Q.F.fibre b => (w.1, u w))
          (Set.range fun w : Q.F.fibre b₀ => (w.1, u₀ w)) < ENNReal.ofReal δ →
        ∃ w : Q.F.fibre b, w.1 ∈ W_p ∧ u w ∈ S_car ∧
          u w ∈ V_int ∧
          (∀ w_n : (Q.geom.norm b).surface.carrier, ((Q.geom.norm b).ν w_n).val = w.1 →
            Function.Surjective (p_lin.comp
              ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u ((Q.geom.norm b).ν w_n))).comp
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ (Q.geom.norm b).ν) w_n)))) ∧
          ∀ w' : Q.F.fibre b, w'.1 ∈ W_p → u w' ∈ S_car → w' = w := by
  letI := J.ac.manifold
  letI : FiniteDimensional ℝ E := J.ac.finite
  letI : CompactSpace X := M.compact
  obtain ⟨triv⟩ := exists_localFibreTriv Q b₀ p₀ hp₀_proj hp₀_smooth
  have hu₀_cont : Continuous u₀ := continuous_fibre_of_isSmooth hu₀.1
  -- Shrink radius to R₁ < triv.R so Φ(b₀, closedBall 0 R₁) maps into c.source
  let f₀ : ℂ → X := fun z =>
    if hz : z ∈ ball (0 : ℂ) triv.R then
      u₀ ⟨triv.Φ (b₀, z), triv.Φ_proj b₀ triv.b₀_mem z hz⟩
    else u₀ ⟨p₀, hp₀_proj⟩
  have hf₀_cont : ContinuousOn f₀ (ball (0 : ℂ) triv.R) := by
    have h1 : ContinuousOn (fun z : ℂ => triv.Φ (b₀, z)) (ball (0 : ℂ) triv.R) :=
      triv.Φ_cont.comp (continuousOn_const.prod continuousOn_id) (fun z hz => ⟨triv.b₀_mem, hz⟩)
    have h2 : Continuous (fun z : ball (0 : ℂ) triv.R =>
        (⟨triv.Φ (b₀, z.1), triv.Φ_proj b₀ triv.b₀_mem z.1 z.2⟩ : Q.F.fibre b₀)) :=
      Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp h1) _
    rw [continuousOn_iff_continuous_restrict]
    refine (hu₀_cont.comp h2).congr fun z => ?_
    simp only [Set.restrict_apply, f₀, dif_pos z.2, Function.comp_apply]
  have h0_mem_c : u₀ ⟨triv.Φ (b₀, 0), triv.Φ_proj b₀ triv.b₀_mem 0 (mem_ball_self triv.R_pos)⟩ ∈ V_int := by
    convert hu₀_mem using 2
    exact Subtype.ext triv.Φ_center
  have hpre_V : f₀ ⁻¹' V_int ∈ 𝓝 (0 : ℂ) := by
    have hcont0 : ContinuousAt f₀ 0 :=
      hf₀_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self triv.R_pos))
    exact hcont0.preimage_mem_nhds (by
      simp only [f₀, dif_pos (mem_ball_self triv.R_pos)]
      exact hV_open.mem_nhds h0_mem_c)
  obtain ⟨r_V, hr_V_pos, hr_V_sub⟩ := Metric.mem_nhds_iff.mp hpre_V
  let R₁ : ℝ := min (triv.R / 2) (r_V / 2)
  have hR₁_pos : 0 < R₁ := lt_min (half_pos triv.R_pos) (half_pos hr_V_pos)
  have hR₁_lt_triv : R₁ < triv.R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self triv.R_pos)
  have hR₁_lt_rV : R₁ < r_V := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_V_pos)
  have hmaps₀_cb : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R₁),
      u₀ ⟨triv.Φ (b₀, z), triv.Φ_proj b₀ triv.b₀_mem z (closedBall_subset_ball hR₁_lt_triv hz)⟩ ∈ V_int := by
    intro z hz
    have hz_rV : z ∈ ball (0 : ℂ) r_V := closedBall_subset_ball hR₁_lt_rV hz
    have hz_triv : z ∈ ball (0 : ℂ) triv.R := closedBall_subset_ball hR₁_lt_triv hz
    have hmem : f₀ z ∈ V_int := hr_V_sub hz_rV
    simpa only [f₀, dif_pos hz_triv] using hmem
  -- Pull back u₀ into chart c on ball 0 R₁
  let v₀ : ℂ → E := fun z =>
    if hz : z ∈ ball (0 : ℂ) triv.R then
      c (u₀ ⟨triv.Φ (b₀, z), triv.Φ_proj b₀ triv.b₀_mem z hz⟩)
    else 0
  have hv₀_pde_all := jhol_chart_pde hQ J triv triv.b₀_mem (le_of_lt hR₁_lt_triv) c hc u₀ hu₀
    (fun z hz => hV_sub (hmaps₀_cb z (ball_subset_closedBall hz)))
  rcases hv₀_pde_all with ⟨hv₀_smooth, hv₀_pde, ⟨ψ₀, hψ₀_val, hψ₀_deriv⟩⟩
  have hv₀_0 : v₀ 0 = c (u₀ ⟨p₀, hp₀_proj⟩) := by
    simp only [v₀, dif_pos (mem_ball_self triv.R_pos)]
    congr 2; exact Subtype.ext triv.Φ_center
  have hp_v₀_0 : p_lin (v₀ 0) = 0 := by rw [hv₀_0]; exact hu₀_zero
  have hv₀_surj : Function.Surjective (p_lin.comp (fderiv ℝ v₀ 0)) := by
    obtain ⟨hfd0, hψ0_surj⟩ := hψ₀_deriv 0 (mem_ball_self hR₁_pos)
    have hν0 : ((Q.geom.norm b₀).ν (ψ₀ 0)).val = p₀ :=
      (hψ₀_val 0 (mem_ball_self triv.R_pos)).trans triv.Φ_center
    have ht0 := htrans (ψ₀ 0) hν0
    rw [hfd0]
    intro y
    obtain ⟨w, hw⟩ := ht0 y
    obtain ⟨z, hz⟩ := hψ0_surj w
    exact ⟨z, by
      change p_lin ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u₀ ((Q.geom.norm b₀).ν (ψ₀ 0))))
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u₀ ∘ (Q.geom.norm b₀).ν) (ψ₀ 0))
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₀ 0) z))) = y
      rw [hz]
      exact hw⟩
  -- Pick R₂ = R₁ / 2 and apply Transverse.exists_unique_transverse_zero on ball 0 R₂
  let R₂ : ℝ := R₁ / 2
  have hR₂_pos : 0 < R₂ := half_pos hR₁_pos
  have hR₂_lt : R₂ < R₁ := half_lt_self hR₁_pos
  have hv₀_c1 : ContDiffOn ℝ 1 v₀ (ball 0 R₂) :=
    (hv₀_smooth.mono (Metric.ball_subset_ball (le_of_lt hR₂_lt))).of_le (by simp)
  obtain ⟨r₀, η, C, hr₀_pos, hr₀_lt_R₂, hη_pos, hC_pos, htrans_solve⟩ :=
    exists_unique_transverse_zero p_lin v₀ hR₂_pos hv₀_c1 hp_v₀_0 hv₀_surj
  -- Shrink r_int ≤ r₀ so that a C⁰ neighborhood of v₀ on closedBall 0 r_int stays inside c '' V_int
  have hcV_open : IsOpen (c '' V_int) := by
    have : c '' V_int = c.target ∩ c.symm ⁻¹' V_int := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨c.map_source (hV_sub hx), by simpa [c.left_inv (hV_sub hx)] using hx⟩
      · rintro ⟨hy1, hy2⟩; exact ⟨c.symm y, hy2, c.right_inv hy1⟩
    rw [this]
    exact c.continuousOn_symm.isOpen_inter_preimage c.open_target hV_open
  have hv₀_0_cV : v₀ 0 ∈ c '' V_int := ⟨u₀ ⟨p₀, hp₀_proj⟩, hu₀_mem, hv₀_0.symm⟩
  obtain ⟨ε_int, hε_int_pos, hε_int_sub⟩ := Metric.isOpen_iff.mp hcV_open (v₀ 0) hv₀_0_cV
  have hv₀_cont0 : ContinuousAt v₀ 0 :=
    (hv₀_smooth.continuousOn).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR₁_pos))
  obtain ⟨r_int, hr_int_pos, hr_int_sub⟩ :=
    Metric.continuousAt_iff.mp hv₀_cont0 (ε_int / 2) (half_pos hε_int_pos)
  -- Pick r_final < min r₀ r_int and shrink U_B_req so Φ(U_B_req ×ˢ ball 0 r_final) ⊆ W_req
  have hΦ_Wreq : IsOpen ((triv.U_B ×ˢ ball (0 : ℂ) triv.R) ∩ triv.Φ ⁻¹' W_req) :=
    triv.Φ_cont.isOpen_inter_preimage (triv.U_B_open.prod isOpen_ball) hW_req_open
  obtain ⟨U_req, B_req, hUreq_open, hBreq_open, hb₀_Ureq, h0_Breq, hUB_req⟩ :=
    isOpen_prod_iff.mp hΦ_Wreq b₀ 0 ⟨⟨triv.b₀_mem, mem_ball_self triv.R_pos⟩, by
      show triv.Φ (b₀, 0) ∈ W_req; rw [triv.Φ_center]; exact hp₀_Wreq⟩
  obtain ⟨r_req, hr_req_pos, hr_req_sub⟩ := Metric.isOpen_iff.mp hBreq_open 0 h0_Breq
  let r_use : ℝ := min (min r₀ (r_int / 2)) (r_req / 2)
  have hr_use_pos : 0 < r_use := lt_min (lt_min hr₀_pos (half_pos hr_int_pos)) (half_pos hr_req_pos)
  have hr_use_le_r₀ : r_use ≤ r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_use_lt_r_int : r_use < r_int :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hr_int_pos)
  have hr_use_lt_r_req : r_use < r_req := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_req_pos)
  have hr_use_lt_R₂ : r_use < R₂ := lt_of_le_of_lt hr_use_le_r₀ hr₀_lt_R₂
  have hr_use_lt_triv : r_use < triv.R := lt_trans (lt_trans hr_use_lt_R₂ hR₂_lt) hR₁_lt_triv
  -- Apply rescaled_c1_close with ε = η to get δ_c1
  have hv₀_maps_tgt : Set.MapsTo v₀ (ball 0 R₁) c.target := fun z hz => by
    have hz' : z ∈ ball (0 : ℂ) triv.R := Metric.ball_subset_ball (le_of_lt hR₁_lt_triv) hz
    simp only [v₀, dif_pos hz']
    exact c.map_source (hV_sub (hmaps₀_cb z (ball_subset_closedBall hz)))
  obtain ⟨δ_c1, hδ_c1_pos, hδ_c1⟩ := rescaled_c1_close hC1 (chartJ J c) c.target c.open_target
    (chartJ_contDiffOn J c hc) (fun y hy w => chartJ_sq J c hc hy w)
    v₀ hR₁_pos hR₂_pos hR₂_lt hv₀_maps_tgt hv₀_smooth hv₀_pde hη_pos
  -- Choose combined C⁰ tolerance ε_c0
  let Pnorm : ℝ := ‖p_lin‖ + 1
  have hPnorm_pos : 0 < Pnorm := by positivity
  let ε_c0 : ℝ := min (min δ_c1 η) (min (ε_int / 2) (r_use / (2 * C * Pnorm)))
  have hε_c0_pos : 0 < ε_c0 :=
    lt_min (lt_min hδ_c1_pos hη_pos) (lt_min (half_pos hε_int_pos) (by positivity))
  -- Apply hausdorff_implies_c0_close on closedBall 0 R₁ with ε = ε_c0
  obtain ⟨U_B', hU_B'_sub, hU_B'_open, hb₀_UB', δ, hδ_pos, hhd_c0⟩ :=
    hausdorff_implies_c0_close gm triv c u₀ hu₀_cont hR₁_pos hR₁_lt_triv
      (fun z hz => hV_sub (hmaps₀_cb z hz)) hε_c0_pos
  let U_B : Set Q.B := U_B' ∩ U_req
  have hU_B_open : IsOpen U_B := hU_B'_open.inter hUreq_open
  have hb₀_UB : b₀ ∈ U_B := ⟨hb₀_UB', hb₀_Ureq⟩
  let W_p : Set Q.T := triv.W_T ∩ triv.coord ⁻¹' ball (0 : ℂ) r_use ∩ W_req
  have hW_p_open : IsOpen W_p :=
    (triv.coord_cont.isOpen_inter_preimage triv.W_T_open isOpen_ball).inter hW_req_open
  have hp₀_Wp : p₀ ∈ W_p := by
    refine ⟨⟨triv.p_mem, ?_⟩, hp₀_Wreq⟩
    have hcoord0 : triv.coord p₀ = 0 := by
      have h := triv.coord_Φ b₀ triv.b₀_mem 0 (mem_ball_self triv.R_pos)
      rwa [triv.Φ_center] at h
    rw [mem_preimage, hcoord0]
    exact mem_ball_self hr_use_pos
  refine ⟨W_p, U_B, δ, hW_p_open, hp₀_Wp, inter_subset_right, hU_B_open, hb₀_UB, hδ_pos, ?_⟩
  intro b hb u hu hhd
  have hb_triv : b ∈ triv.U_B := hU_B'_sub hb.1
  have hC0_all := hhd_c0 b hb.1 u hhd
  let v : ℂ → E := fun z =>
    if hz : z ∈ ball (0 : ℂ) triv.R then
      c (u ⟨triv.Φ (b, z), triv.Φ_proj b hb_triv z hz⟩)
    else 0
  have hv_maps_src : ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) R₁),
      u ⟨triv.Φ (b, z), triv.Φ_proj b hb_triv z (Metric.ball_subset_ball (le_of_lt hR₁_lt_triv) hz)⟩ ∈ c.source :=
    fun z hz => (hC0_all z (ball_subset_closedBall hz)).1
  have hv_pde_all := jhol_chart_pde hQ J triv hb_triv (le_of_lt hR₁_lt_triv) c hc u hu hv_maps_src
  rcases hv_pde_all with ⟨hv_smooth, hv_pde, ⟨ψ, hψ_val, hψ_deriv⟩⟩
  have hv_maps_tgt : Set.MapsTo v (ball 0 R₁) c.target := fun z hz => by
    have hz' : z ∈ ball (0 : ℂ) triv.R := Metric.ball_subset_ball (le_of_lt hR₁_lt_triv) hz
    simp only [v, dif_pos hz']
    exact c.map_source (hv_maps_src z hz)
  have hv_C0_R1 : ∀ z ∈ ball (0 : ℂ) R₁, ‖v z - v₀ z‖ < ε_c0 := fun z hz => by
    have hz' : z ∈ ball (0 : ℂ) triv.R := Metric.ball_subset_ball (le_of_lt hR₁_lt_triv) hz
    simpa only [v, v₀, dif_pos hz'] using (hC0_all z (ball_subset_closedBall hz)).2
  have hv_C0_δc1 : ∀ z ∈ ball (0 : ℂ) R₁, ‖v z - v₀ z‖ < δ_c1 := fun z hz =>
    lt_of_lt_of_le (hv_C0_R1 z hz) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hv_C0_η : ∀ z ∈ ball (0 : ℂ) R₂, ‖v z - v₀ z‖ < η := fun z hz =>
    lt_of_lt_of_le (hv_C0_R1 z (Metric.ball_subset_ball (le_of_lt hR₂_lt) hz))
      (le_trans (min_le_left _ _) (min_le_right _ _))
  have hv_C1_η : ∀ z ∈ ball (0 : ℂ) R₂, ‖fderiv ℝ v z - fderiv ℝ v₀ z‖ < η :=
    hδ_c1 v hv_maps_tgt hv_smooth hv_pde hv_C0_δc1
  have hv_c1 : ContDiffOn ℝ 1 v (ball 0 R₂) :=
    (hv_smooth.mono (Metric.ball_subset_ball (le_of_lt hR₂_lt))).of_le (by simp)
  obtain ⟨z_fix, hz_cb, hz_zero, hz_norm, hz_surj, hz_uniq⟩ :=
    htrans_solve v hv_c1 hv_C0_η hv_C1_η
  -- Show z_fix ∈ ball 0 r_use
  have hz_lt_ruse : ‖z_fix‖ < r_use := by
    have hp0 : p_lin (v 0) = p_lin (v 0 - v₀ 0) := by rw [map_sub, hp_v₀_0, sub_zero]
    have h0_R1 : (0 : ℂ) ∈ ball (0 : ℂ) R₁ := mem_ball_self hR₁_pos
    calc ‖z_fix‖ ≤ C * ‖p_lin (v 0)‖ := hz_norm
      _ = C * ‖p_lin (v 0 - v₀ 0)‖ := by rw [hp0]
      _ ≤ C * (‖p_lin‖ * ‖v 0 - v₀ 0‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (le_of_lt hC_pos)
      _ ≤ C * (Pnorm * ε_c0) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_pos)
          exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_of_lt (hv_C0_R1 0 h0_R1))
            (norm_nonneg _) (le_of_lt hPnorm_pos)
      _ ≤ C * (Pnorm * (r_use / (2 * C * Pnorm))) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_pos)
          exact mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _))
            (le_of_lt hPnorm_pos)
      _ = r_use / 2 := by field_simp; ring
      _ < r_use := half_lt_self hr_use_pos
  have hz_ball_ruse : z_fix ∈ ball (0 : ℂ) r_use := mem_ball_zero_iff.mpr hz_lt_ruse
  -- Helper: any z ∈ ball 0 r_use maps u(Φ(b, z)) into V_int
  have hmaps_Vint : ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) r_use),
      u ⟨triv.Φ (b, z), triv.Φ_proj b hb_triv z (Metric.ball_subset_ball (le_of_lt hr_use_lt_triv) hz)⟩ ∈ V_int := by
    intro z hz
    have hz_R1 : z ∈ ball (0 : ℂ) R₁ :=
      Metric.ball_subset_ball (le_of_lt (lt_trans hr_use_lt_R₂ hR₂_lt)) hz
    have hz_triv : z ∈ ball (0 : ℂ) triv.R := Metric.ball_subset_ball (le_of_lt hr_use_lt_triv) hz
    have hz_rint : dist z 0 < r_int := by
      rw [dist_zero_right]; exact lt_trans (mem_ball_zero_iff.mp hz) hr_use_lt_r_int
    have h1 : dist (v z) (v₀ z) < ε_int / 2 := by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le (hv_C0_R1 z hz_R1) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : dist (v₀ z) (v₀ 0) < ε_int / 2 := hr_int_sub hz_rint
    have hv_cV : v z ∈ c '' V_int := hε_int_sub (by
      rw [mem_ball]
      calc dist (v z) (v₀ 0) ≤ dist (v z) (v₀ z) + dist (v₀ z) (v₀ 0) := dist_triangle _ _ _
        _ < ε_int / 2 + ε_int / 2 := add_lt_add h1 h2
        _ = ε_int := add_halves ε_int)
    rcases hv_cV with ⟨x, hxV, hcx⟩
    have hux_src := hv_maps_src z hz_R1
    have hceq : c x = c (u ⟨triv.Φ (b, z), triv.Φ_proj b hb_triv z hz_triv⟩) := by
      simpa only [v, dif_pos hz_triv] using hcx
    have hux : x = u ⟨triv.Φ (b, z), triv.Φ_proj b hb_triv z hz_triv⟩ :=
      c.injOn (hV_sub hxV) hux_src hceq
    exact hux ▸ hxV
  have hz_triv : z_fix ∈ ball (0 : ℂ) triv.R := Metric.ball_subset_ball (le_of_lt hr_use_lt_triv) hz_ball_ruse
  let w_fix : Q.F.fibre b := ⟨triv.Φ (b, z_fix), triv.Φ_proj b hb_triv z_fix hz_triv⟩
  have hw_fix_Wp : w_fix.1 ∈ W_p := by
    refine ⟨⟨triv.Φ_mem b hb_triv z_fix hz_triv, ?_⟩, ?_⟩
    · rw [mem_preimage, triv.coord_Φ b hb_triv z_fix hz_triv]; exact hz_ball_ruse
    · have hz_Breq : z_fix ∈ B_req := hr_req_sub (Metric.ball_subset_ball (le_of_lt hr_use_lt_r_req) hz_ball_ruse)
      exact (hUB_req (show (b, z_fix) ∈ U_req ×ˢ B_req from ⟨hb.2, hz_Breq⟩)).2
  have hw_fix_Vint : u w_fix ∈ V_int := hmaps_Vint z_fix hz_ball_ruse
  have hw_fix_Scar : u w_fix ∈ S_car := by
    rw [hchar (u w_fix) hw_fix_Vint]
    simpa only [v, dif_pos hz_triv] using hz_zero
  have hw_fix_surj : ∀ w_n : (Q.geom.norm b).surface.carrier,
      ((Q.geom.norm b).ν w_n).val = w_fix.1 →
      Function.Surjective (p_lin.comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u ((Q.geom.norm b).ν w_n))).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ (Q.geom.norm b).ν) w_n))) := by
    intro w_n hw_n
    have hz_R1 : z_fix ∈ ball (0 : ℂ) R₁ :=
      Metric.ball_subset_ball (le_of_lt (lt_trans hr_use_lt_R₂ hR₂_lt)) hz_ball_ruse
    obtain ⟨hfd, _⟩ := hψ_deriv z_fix hz_R1
    have hwn_smooth : ((Q.geom.norm b).ν w_n).val ∈
        Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) := by
      rw [hw_n]
      exact triv.W_T_smooth (triv.Φ_mem b hb_triv z_fix hz_triv)
    have hwn_eq : w_n = ψ z_fix :=
      (Q.geom.norm b).unique_lift w_n (ψ z_fix) hwn_smooth
        (Subtype.ext (hw_n.trans (hψ_val z_fix hz_triv).symm))
    subst hwn_eq
    rw [hfd] at hz_surj
    intro y
    obtain ⟨z, hz⟩ := hz_surj y
    exact ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z_fix z, by simpa [ContinuousLinearMap.comp_apply] using hz⟩
  refine ⟨w_fix, hw_fix_Wp, hw_fix_Scar, hw_fix_Vint, hw_fix_surj, ?_⟩
  intro w hw_Wp hw_Scar
  let z' : ℂ := triv.coord w.1
  have hz'_ruse : z' ∈ ball (0 : ℂ) r_use := hw_Wp.1.2
  have hz'_cb : z' ∈ closedBall (0 : ℂ) r₀ :=
    ball_subset_closedBall (Metric.ball_subset_ball hr_use_le_r₀ hz'_ruse)
  have hz'_triv : z' ∈ ball (0 : ℂ) triv.R := Metric.ball_subset_ball (le_of_lt hr_use_lt_triv) hz'_ruse
  have hΦ_z' : triv.Φ (b, z') = w.1 := by
    have := triv.Φ_coord w.1 hw_Wp.1.1
    rwa [w.2] at this
  have hw_eq : (⟨triv.Φ (b, z'), triv.Φ_proj b hb_triv z' hz'_triv⟩ : Q.F.fibre b) = w :=
    Subtype.ext hΦ_z'
  have hw_Vint : u w ∈ V_int := by rw [← hw_eq]; exact hmaps_Vint z' hz'_ruse
  have hp_z' : p_lin (v z') = 0 := by
    simp only [v, dif_pos hz'_triv, hw_eq]
    exact (hchar (u w) hw_Vint).mp hw_Scar
  have hz'_eq : z' = z_fix := hz_uniq z' hz'_cb hp_z'
  exact Subtype.ext (hΦ_z'.symm.trans (congrArg (fun z => triv.Φ (b, z)) hz'_eq))

end Intersection

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartSolve
end
