import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node.NodeChartBranches

/-!
# Node Neck Oscillation Control, Branch Matching, and Convergence at Nodes

Given a globally holomorphic extension `g : (P.obj b₀).val.curve.N → AN.RiemannSphere` of the
smooth-locus limit `f_sm`, proves at every node `q ∈ P.F.fibre b₀ \ P.F.smoothLocus`:
1. `g` takes the SAME value on both branch lifts `b₁, b₂` over `q` (`g b₁ = g b₂`);
2. For every sequence `z : ℕ → P.T` with `∀ k, P.F.proj (z k) = b k` and `z k → q`,
   `canonicalCrossRatioPt hEU n hn t (P.total (z k)) → g b₁`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit
open ImplicitAtlas.Full.HF.TrajDMUniqueContSplit
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node

/-- Uniform convergence of `canonicalCrossRatioPt` on a compact circle in a node chart to a
point within chordal distance `< η` of `p₀`. -/
private lemma eventually_circle_bound {hEU : ThreeMarkMapExistsUnique} {n d : ℕ} (hn : 3 ≤ n)
    {P : DM.CurvePatch 0 n} {t : MarkTriple n} {b₀ : P.B} {b : ℕ → P.B}
    (hb : Tendsto b atTop (𝓝 b₀)) {f_sm : P.F.fibre b₀ → AN.RiemannSphere}
    (hSm : SmoothLocusLimit hEU n hn P t b₀ b f_sm)
    {a : PartialHomeomorph P.T (ℂ × ℂ × (Fin d → ℂ))}
    {bc : PartialHomeomorph P.B (ℂ × (Fin d → ℂ))}
    (hmaps : Set.MapsTo P.F.proj a.source bc.source)
    (hmodel : ∀ y ∈ a.source, bc (P.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2))
    (hb0_bc : b₀ ∈ bc.source) (hbc0 : bc b₀ = (0, 0))
    {δ r : ℝ} (hr : 0 < r) (hrδ : r < δ)
    (hδ_tgt : Metric.closedBall (0 : ℂ) δ ×ˢ Metric.closedBall (0 : ℂ) δ ×ˢ
      Metric.closedBall (0 : Fin d → ℂ) δ ⊆ a.target)
    (haxis_sm : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      P.F.proj (a.symm (z, 0, 0)) = b₀ ∧
      a.symm (z, 0, 0) ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n))
    {p₀ : R3} {η : ℝ} (hη : 0 < η)
    (hlim_bd : ∀ z ∈ Metric.sphere (0 : ℂ) r, ∀ (hzp : P.F.proj (a.symm (z, 0, 0)) = b₀),
      ‖stSphere (f_sm ⟨a.symm (z, 0, 0), hzp⟩) - p₀‖ < η / 2) :
    ∀ᶠ k in atTop, ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖stSphere (canonicalCrossRatioPt hEU n hn t
        (P.total (a.symm (z, (bc (b k)).1 / z, (bc (b k)).2)))) - p₀‖ < η := by
  have hbc_lim : Tendsto (fun k => bc (b k)) atTop (𝓝 (0, 0)) := by
    rw [← hbc0]
    exact (bc.continuousOn_toFun.continuousAt (bc.open_source.mem_nhds hb0_bc)).tendsto.comp hb
  have hs_lim : Tendsto (fun k => (bc (b k)).1) atTop (𝓝 (0 : ℂ)) :=
    continuous_fst.continuousAt.tendsto.comp hbc_lim
  have ht_lim : Tendsto (fun k => (bc (b k)).2) atTop (𝓝 (0 : Fin d → ℂ)) :=
    continuous_snd.continuousAt.tendsto.comp hbc_lim
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ k in atTop, ∃ z ∈ Metric.sphere (0 : ℂ) r,
      η ≤ ‖stSphere (canonicalCrossRatioPt hEU n hn t
        (P.total (a.symm (z, (bc (b k)).1 / z, (bc (b k)).2)))) - p₀‖ :=
    hnot.mono fun k hk => by push_neg at hk; exact hk
  haveI : FirstCountableTopology ℂ := firstCountableTopology_C
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose z hz_sph hz_ge using hφ_prop
  obtain ⟨z₀, hz₀_sph, ψ, hψ_mono, hz_lim⟩ := (isCompact_sphere (0 : ℂ) r).tendsto_subseq hz_sph
  set θ : ℕ → ℕ := φ ∘ ψ
  have hθ_mono : StrictMono θ := hφ_mono.comp hψ_mono
  have hz₀_norm : ‖z₀‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz₀_sph
  have hz₀_ne : z₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hz₀_norm; linarith
  -- Build a full sequence `y : ℕ → P.T` with `P.F.proj (y k) = b k` converging to `a.symm (z₀, 0, 0)`!
  have hgood_ev : ∀ᶠ k in atTop, b k ∈ bc.source ∧ ‖(bc (b k)).1‖ < r ^ 2 ∧ ‖(bc (b k)).2‖ < δ :=
    Filter.eventually_and.2 ⟨hb.eventually (bc.open_source.mem_nhds hb0_bc),
      Filter.eventually_and.2 ⟨(continuous_norm.continuousAt.tendsto.comp hs_lim).eventually
        (by rw [norm_zero]; exact gt_mem_nhds (sq_pos_of_pos hr)),
        (continuous_norm.continuousAt.tendsto.comp ht_lim).eventually
          (by rw [norm_zero]; exact gt_mem_nhds (hr.trans hrδ))⟩⟩
  have hpt_proj : ∀ (k : ℕ) (u : ℂ), b k ∈ bc.source → ‖(bc (b k)).1‖ < r ^ 2 →
      ‖(bc (b k)).2‖ < δ → u ∈ Metric.sphere (0 : ℂ) r →
      P.F.proj (a.symm (u, (bc (b k)).1 / u, (bc (b k)).2)) = b k := by
    intro k u hbk hs_lt ht_lt hu_sph
    have hun : ‖u‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hun; linarith
    have hdiv_le : ‖(bc (b k)).1 / u‖ ≤ δ := by
      rw [norm_div, hun]
      have : ‖(bc (b k)).1‖ / r < r := (div_lt_iff₀ hr).2 (by simpa [sq] using hs_lt)
      linarith
    have htgt : (u, (bc (b k)).1 / u, (bc (b k)).2) ∈ a.target :=
      hδ_tgt ⟨by simpa [Metric.mem_closedBall, dist_zero_right, hun] using hrδ.le,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hdiv_le,
        by simpa [Metric.mem_closedBall, dist_zero_right] using ht_lt.le⟩
    have hsrc : a.symm (u, (bc (b k)).1 / u, (bc (b k)).2) ∈ a.source := a.map_target htgt
    have hm := hmodel _ hsrc
    rw [a.right_inv htgt, mul_div_cancel₀ _ hu0] at hm
    exact bc.injOn (hmaps hsrc) hbk hm
  let y : ℕ → P.T := fun k =>
    @dite _ (∃ m, θ m = k ∧ b k ∈ bc.source ∧ ‖(bc (b k)).1‖ < r ^ 2 ∧ ‖(bc (b k)).2‖ < δ)
      (Classical.propDecidable _)
      (fun h1 => a.symm (z (ψ (Classical.choose h1)), (bc (b k)).1 / z (ψ (Classical.choose h1)), (bc (b k)).2))
      (fun _ => @dite _ (b k ∈ bc.source ∧ ‖(bc (b k)).1‖ < r ^ 2 ∧ ‖(bc (b k)).2‖ < δ)
        (Classical.propDecidable _)
        (fun _ => a.symm (z₀, (bc (b k)).1 / z₀, (bc (b k)).2))
        (fun _ => P.F.mark t.1.1 (b k)))
  have hy_proj : ∀ k, P.F.proj (y k) = b k := by
    intro k
    dsimp only [y]
    rcases Classical.em (∃ m, θ m = k ∧ b k ∈ bc.source ∧ ‖(bc (b k)).1‖ < r ^ 2 ∧ ‖(bc (b k)).2‖ < δ) with h1 | h1
    · rw [dif_pos h1]
      obtain ⟨_, hbk, hs, ht⟩ := Classical.choose_spec h1
      exact hpt_proj k _ hbk hs ht (hz_sph _)
    · rw [dif_neg h1]
      rcases Classical.em (b k ∈ bc.source ∧ ‖(bc (b k)).1‖ < r ^ 2 ∧ ‖(bc (b k)).2‖ < δ) with h2 | h2
      · rw [dif_pos h2]; exact hpt_proj k z₀ h2.1 h2.2.1 h2.2.2 hz₀_sph
      · rw [dif_neg h2]; exact P.F.mark_section t.1.1 (b k)
  have hy_lim : Tendsto y atTop (𝓝 (a.symm (z₀, 0, 0))) := by
    have hz₀_tgt : (z₀, (0 : ℂ), (0 : Fin d → ℂ)) ∈ a.target :=
      hδ_tgt ⟨by simpa [Metric.mem_closedBall, dist_zero_right, hz₀_norm] using hrδ.le,
        Metric.mem_closedBall_self (hr.trans hrδ).le, Metric.mem_closedBall_self (hr.trans hrδ).le⟩
    have ha_cont : ContinuousAt a.symm (z₀, (0 : ℂ), (0 : Fin d → ℂ)) :=
      a.continuousOn_symm.continuousAt (a.open_target.mem_nhds hz₀_tgt)
    rw [_root_.tendsto_nhds]
    intro V hVo hVz
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 (ha_cont.preimage_mem_nhds (hVo.mem_nhds hVz))
    rw [Metric.tendsto_nhds] at hz_lim
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hz_lim ε hε)
    have hst_ev : ∀ᶠ k in atTop, b k ∈ bc.source ∧ ‖(bc (b k)).1‖ < r ^ 2 ∧
        ‖(bc (b k)).2‖ < δ ∧ ‖(bc (b k)).1‖ < r * ε ∧ ‖(bc (b k)).2‖ < ε := by
      filter_upwards [hgood_ev,
        (continuous_norm.continuousAt.tendsto.comp hs_lim).eventually
          (by rw [norm_zero]; exact gt_mem_nhds (mul_pos hr hε)),
        (continuous_norm.continuousAt.tendsto.comp ht_lim).eventually
          (by rw [norm_zero]; exact gt_mem_nhds hε)] with k h1 h2 h3
      exact ⟨h1.1, h1.2.1, h1.2.2, h2, h3⟩
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hst_ev
    filter_upwards [Filter.eventually_ge_atTop (max K (θ M))] with k hk
    have hkK : K ≤ k := le_trans (le_max_left _ _) hk
    have hkM : θ M ≤ k := le_trans (le_max_right _ _) hk
    obtain ⟨hbk, hs_lt, ht_lt, hs_ε, ht_ε⟩ := hK k hkK
    change y k ∈ V
    dsimp only [y]
    rcases Classical.em (∃ m, θ m = k ∧ b k ∈ bc.source ∧ ‖(bc (b k)).1‖ < r ^ 2 ∧ ‖(bc (b k)).2‖ < δ) with h1 | h1
    · rw [dif_pos h1]
      have hm_eq : θ (Classical.choose h1) = k := (Classical.choose_spec h1).1
      have hM_le : M ≤ Classical.choose h1 := by
        by_contra hlt
        have hlt' : Classical.choose h1 < M := Nat.lt_of_not_ge hlt
        have : θ (Classical.choose h1) < θ M := hθ_mono hlt'
        exact absurd (hm_eq ▸ this) (Nat.not_lt.2 hkM)
      set u := z (ψ (Classical.choose h1))
      have hun : ‖u‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz_sph (ψ (Classical.choose h1))
      have hdu : dist u z₀ < ε := hM _ hM_le
      have hdiv : dist ((bc (b k)).1 / u) 0 < ε := by
        rw [dist_zero_right, norm_div, hun, div_lt_iff₀ hr]; linarith
      have ht' : dist (bc (b k)).2 0 < ε := by simpa [dist_zero_right] using ht_ε
      exact hεsub (by simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hdu, hdiv, ht'⟩)
    · rw [dif_neg h1, dif_pos ⟨hbk, hs_lt, ht_lt⟩]
      have hdiv : dist ((bc (b k)).1 / z₀) 0 < ε := by
        rw [dist_zero_right, norm_div, hz₀_norm, div_lt_iff₀ hr]; linarith
      have ht' : dist (bc (b k)).2 0 < ε := by simpa [dist_zero_right] using ht_ε
      exact hεsub (by simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hε, hdiv, ht'⟩)
  have hcr := hSm.1 y (a.symm (z₀, 0, 0)) (haxis_sm z₀ hz₀_sph).1 (haxis_sm z₀ hz₀_sph).2 hy_proj hy_lim
  have hdist_lim : Tendsto (fun m => ‖stSphere (canonicalCrossRatioPt hEU n hn t (P.total (y (θ m)))) - p₀‖)
      atTop (𝓝 ‖stSphere (f_sm ⟨a.symm (z₀, 0, 0), (haxis_sm z₀ hz₀_sph).1⟩) - p₀‖) :=
    (continuous_norm.comp (continuous_stSphere.sub continuous_const)).continuousAt.tendsto.comp
      (hcr.comp hθ_mono.tendsto_atTop)
  have hlt := hlim_bd z₀ hz₀_sph (haxis_sm z₀ hz₀_sph).1
  have hev_lt : ∀ᶠ m in atTop,
      ‖stSphere (canonicalCrossRatioPt hEU n hn t (P.total (y (θ m)))) - p₀‖ < η :=
    hdist_lim.eventually (gt_mem_nhds (by linarith))
  have hev_good_θ : ∀ᶠ m in atTop, b (θ m) ∈ bc.source ∧ ‖(bc (b (θ m))).1‖ < r ^ 2 ∧
      ‖(bc (b (θ m))).2‖ < δ := hθ_mono.tendsto_atTop.eventually hgood_ev
  obtain ⟨m, hm_lt, hm_good⟩ := (hev_lt.and hev_good_θ).exists
  have h1 : ∃ m', θ m' = θ m ∧ b (θ m) ∈ bc.source ∧ ‖(bc (b (θ m))).1‖ < r ^ 2 ∧
      ‖(bc (b (θ m))).2‖ < δ := ⟨m, rfl, hm_good⟩
  have hch : Classical.choose h1 = m := hθ_mono.injective (Classical.choose_spec h1).1
  have hy_eq : y (θ m) = a.symm (z (ψ m), (bc (b (θ m))).1 / z (ψ m), (bc (b (θ m))).2) := by
    dsimp only [y]
    rw [dif_pos h1, hch]
  rw [hy_eq] at hm_lt
  exact not_le.2 hm_lt (hz_ge (ψ m))

/-- Symmetric version for the second coordinate circle `(s / w, w, t)`. -/
private lemma eventually_circle_bound_snd {hEU : ThreeMarkMapExistsUnique} {n d : ℕ} (hn : 3 ≤ n)
    {P : DM.CurvePatch 0 n} {t : MarkTriple n} {b₀ : P.B} {b : ℕ → P.B}
    (hb : Tendsto b atTop (𝓝 b₀)) {f_sm : P.F.fibre b₀ → AN.RiemannSphere}
    (hSm : SmoothLocusLimit hEU n hn P t b₀ b f_sm)
    {a : PartialHomeomorph P.T (ℂ × ℂ × (Fin d → ℂ))}
    {bc : PartialHomeomorph P.B (ℂ × (Fin d → ℂ))}
    (hmaps : Set.MapsTo P.F.proj a.source bc.source)
    (hmodel : ∀ y ∈ a.source, bc (P.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2))
    (hb0_bc : b₀ ∈ bc.source) (hbc0 : bc b₀ = (0, 0))
    {δ r : ℝ} (hr : 0 < r) (hrδ : r < δ)
    (hδ_tgt : Metric.closedBall (0 : ℂ) δ ×ˢ Metric.closedBall (0 : ℂ) δ ×ˢ
      Metric.closedBall (0 : Fin d → ℂ) δ ⊆ a.target)
    (haxis_sm : ∀ w ∈ Metric.sphere (0 : ℂ) r,
      P.F.proj (a.symm (0, w, 0)) = b₀ ∧
      a.symm (0, w, 0) ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n))
    {p₀ : R3} {η : ℝ} (hη : 0 < η)
    (hlim_bd : ∀ w ∈ Metric.sphere (0 : ℂ) r, ∀ (hwp : P.F.proj (a.symm (0, w, 0)) = b₀),
      ‖stSphere (f_sm ⟨a.symm (0, w, 0), hwp⟩) - p₀‖ < η / 2) :
    ∀ᶠ k in atTop, ∀ w ∈ Metric.sphere (0 : ℂ) r,
      ‖stSphere (canonicalCrossRatioPt hEU n hn t
        (P.total (a.symm ((bc (b k)).1 / w, w, (bc (b k)).2)))) - p₀‖ < η := by
  let sw : (ℂ × ℂ × (Fin d → ℂ)) ≃ₜ (ℂ × ℂ × (Fin d → ℂ)) :=
    { toFun := fun p => (p.2.1, p.1, p.2.2)
      invFun := fun p => (p.2.1, p.1, p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.comp continuous_snd).prod_mk
        (continuous_fst.prod_mk (continuous_snd.comp continuous_snd))
      continuous_invFun := (continuous_fst.comp continuous_snd).prod_mk
        (continuous_fst.prod_mk (continuous_snd.comp continuous_snd)) }
  let a' : PartialHomeomorph P.T (ℂ × ℂ × (Fin d → ℂ)) := a.transHomeomorph sw
  have hδ_tgt' : Metric.closedBall (0 : ℂ) δ ×ˢ Metric.closedBall (0 : ℂ) δ ×ˢ
      Metric.closedBall (0 : Fin d → ℂ) δ ⊆ a'.target := by
    rintro ⟨z, w, u⟩ ⟨hz, hw, hu⟩
    exact hδ_tgt ⟨hw, hz, hu⟩
  exact eventually_circle_bound (a := a') (bc := bc) hn hb hSm hmaps
    (fun y hy => by simpa [a', sw, mul_comm] using hmodel y hy)
    hb0_bc hbc0 hr hrδ hδ_tgt' haxis_sm hη hlim_bd

/-- **Main node-neck theorem**: at every node `q ∈ P.F.fibre b₀ \ P.F.smoothLocus`, the globally
holomorphic extension `g : (P.obj b₀).val.curve.N → AN.RiemannSphere` takes equal values on the
two branches over `q`, and `canonicalCrossRatioPt ∘ P.total` converges to that common value along
every sequence `z k → q` with `P.F.proj (z k) = b k`. -/
theorem node_neck_match_and_limit {hEU : ThreeMarkMapExistsUnique} {n : ℕ} (hn : 3 ≤ n)
    {P : DM.CurvePatch 0 n} {t : MarkTriple n} {b₀ : P.B} {b : ℕ → P.B}
    (hb : Tendsto b atTop (𝓝 b₀)) {f_sm : P.F.fibre b₀ → AN.RiemannSphere}
    (hSm : SmoothLocusLimit hEU n hn P t b₀ b f_sm)
    {g : (P.obj b₀).val.curve.N → AN.RiemannSphere} (hg_cont : Continuous g)
    (hg_agree : ∀ x : (P.obj b₀).val.curve.N, x ∉ (P.obj b₀).val.curve.branchPoints →
      g x = f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν x)))
    {q : P.T} (hq_proj : P.F.proj q = b₀)
    (hq_nsm : q ∉ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)) :
    (∀ x y : (P.obj b₀).val.curve.N,
      (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val = q →
      (P.realise b₀ ((P.obj b₀).val.curve.ν y)).val = q → g x = g y) ∧
    (∀ x : (P.obj b₀).val.curve.N, (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val = q →
      ∀ (z : ℕ → P.T), (∀ k, P.F.proj (z k) = b k) → Tendsto z atTop (𝓝 q) →
        Tendsto (fun k => canonicalCrossRatioPt hEU n hn t (P.total (z k))) atTop (𝓝 (g x))) := by
  letI : T2Space P.T := P.geom.total_hausdorff
  letI : T1Space P.T := @T2Space.t1Space _ _ P.geom.total_hausdorff
  obtain ⟨d, a, bc, hq_src, haq, hmaps, _, has_sm, hb_sm, hbs_sm, hmodel⟩ := P.geom.nodes q hq_nsm
  have hb0_bc : b₀ ∈ bc.source := hq_proj ▸ hmaps hq_src
  have hbc0 : bc b₀ = (0, 0) := by
    have hm := hmodel q hq_src; rw [hq_proj, haq] at hm; simpa using hm
  -- Choose `δ > 0` so `K_δ = a.symm '' (closedBall 0 δ)^3 ⊆ a.source` misses all 3 marks at `b₀`.
  have h0_tgt : (0 : ℂ × ℂ × (Fin d → ℂ)) ∈ a.target := haq ▸ a.map_source hq_src
  have ha0 : a.symm (0 : ℂ × ℂ × (Fin d → ℂ)) = q := by rw [← haq, a.left_inv hq_src]
  have hq_ne_mark : ∀ i : Fin n, q ≠ P.F.mark i b₀ := fun i h =>
    hq_nsm (h ▸ P.geom.marked_smooth i b₀)
  have ha_symm_cont : ContinuousAt a.symm (0 : ℂ × ℂ × (Fin d → ℂ)) :=
    a.continuousOn_symm.continuousAt (a.open_target.mem_nhds h0_tgt)
  have hmem0 : {p : ℂ × ℂ × (Fin d → ℂ) | p ∈ a.target ∧
      a.symm p ≠ P.F.mark t.1.1 b₀ ∧ a.symm p ≠ P.F.mark t.1.2.1 b₀ ∧
      a.symm p ≠ P.F.mark t.1.2.2 b₀} ∈ 𝓝 (0 : ℂ × ℂ × (Fin d → ℂ)) := by
    filter_upwards [a.open_target.mem_nhds h0_tgt,
      ha_symm_cont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (ha0.symm ▸ hq_ne_mark t.1.1)),
      ha_symm_cont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (ha0.symm ▸ hq_ne_mark t.1.2.1)),
      ha_symm_cont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (ha0.symm ▸ hq_ne_mark t.1.2.2))]
      with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ₀, hδ₀, hδ₀sub⟩ := Metric.mem_nhds_iff.1 hmem0
  set δ : ℝ := δ₀ / 2
  have hδ_def : δ = δ₀ / 2 := rfl
  have hδ : 0 < δ := by positivity
  let K_box : Set (ℂ × ℂ × (Fin d → ℂ)) :=
    Metric.closedBall (0 : ℂ) δ ×ˢ Metric.closedBall (0 : ℂ) δ ×ˢ Metric.closedBall (0 : Fin d → ℂ) δ
  have hbox_sub : K_box ⊆ Metric.ball (0 : ℂ × ℂ × (Fin d → ℂ)) δ₀ := by
    rintro ⟨z, w, u⟩ ⟨hz, hw, hu⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hz hw hu
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨by linarith [hδ_def], by linarith [hδ_def], by linarith [hδ_def]⟩
  have hδ_tgt : K_box ⊆ a.target := fun p hp => (hδ₀sub (hbox_sub hp)).1
  let K_δ : Set P.T := a.symm '' K_box
  have hKδ_closed : IsClosed K_δ :=
    (((isCompact_closedBall (0 : ℂ) δ).prod ((isCompact_closedBall (0 : ℂ) δ).prod
      (isCompact_closedBall (0 : Fin d → ℂ) δ))).image_of_continuousOn
      (a.continuousOn_symm.mono hδ_tgt)).isClosed
  have hmarks_out_ev : ∀ᶠ k in atTop,
      P.F.mark t.1.1 (b k) ∉ K_δ ∧ P.F.mark t.1.2.1 (b k) ∉ K_δ ∧ P.F.mark t.1.2.2 (b k) ∉ K_δ := by
    have hnot0 : ∀ i ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin n)), P.F.mark i b₀ ∉ K_δ := by
      rintro i (rfl | rfl | rfl) ⟨p, hp, hpeq⟩
      · exact (hδ₀sub (hbox_sub hp)).2.1 hpeq
      · exact (hδ₀sub (hbox_sub hp)).2.2.1 hpeq
      · exact (hδ₀sub (hbox_sub hp)).2.2.2 hpeq
    have hev : ∀ i ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin n)), ∀ᶠ k in atTop, P.F.mark i (b k) ∉ K_δ :=
      fun i hi => ((P.F.mark_continuous i).continuousAt.tendsto.comp hb).eventually
        (hKδ_closed.isOpen_compl.mem_nhds (hnot0 i hi))
    exact Filter.eventually_and.2 ⟨hev t.1.1 (Or.inl rfl),
      Filter.eventually_and.2 ⟨hev t.1.2.1 (Or.inr (Or.inl rfl)), hev t.1.2.2 (Or.inr (Or.inr rfl))⟩⟩
  -- Branch convergence on the two coordinate axes.
  obtain ⟨b₁, b₂, hb12, hfib_b, hax1, hax2, hbranch_lim⟩ :=
    nodeChart_branches_tendsto P b₀ hq_proj hq_nsm hq_src haq hmaps has_sm hb_sm hbs_sm hmodel hδ hδ_tgt
  set p₁ : R3 := stSphere (g b₁)
  set p₂ : R3 := stSphere (g b₂)
  have hp₁ : ‖p₁‖ = 1 := stSphere_norm _
  have hp₂ : ‖p₂‖ = 1 := stSphere_norm _
  -- Core neck bound for any `0 < η < 1 / 4`.
  have hneck_bound : ∀ {η : ℝ}, 0 < η → η < 1 / 4 →
      ∃ r ∈ Set.Ioo (0 : ℝ) δ, ∀ᶠ k in atTop,
        b k ∈ bc.source ∧ ‖(bc (b k)).1‖ < r ^ 2 ∧ ‖(bc (b k)).2‖ < δ ∧
        (∀ y ∈ a.symm '' (Metric.closedBall (0 : ℂ) r ×ˢ Metric.closedBall (0 : ℂ) r ×ˢ {(bc (b k)).2}),
          P.F.proj y = b k →
          ‖stSphere (canonicalCrossRatioPt hEU n hn t (P.total y)) - p₁‖ ≤ η ∨
          ‖stSphere (canonicalCrossRatioPt hEU n hn t (P.total y)) - p₂‖ ≤ η) ∧
        ‖stSphere (canonicalCrossRatioPt hEU n hn t
          (P.total (a.symm ((r : ℂ), (bc (b k)).1 / (r : ℂ), (bc (b k)).2)))) - p₁‖ < η ∧
        ‖stSphere (canonicalCrossRatioPt hEU n hn t
          (P.total (a.symm ((bc (b k)).1 / (r : ℂ), (r : ℂ), (bc (b k)).2)))) - p₂‖ < η := by
    intro η hη0 hη14
    obtain ⟨r, ⟨hr0, hrδ⟩, hbd1, hbd2⟩ := hbranch_lim g hg_cont f_sm hg_agree (half_pos hη0)
    have hsph_in_r : ∀ u ∈ Metric.sphere (0 : ℂ) r, u ∈ Metric.closedBall (0 : ℂ) r \ {0} := by
      intro u hu
      have hun : ‖u‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hu
      exact ⟨by simp [Metric.mem_closedBall, dist_zero_right, hun],
        fun h0 => by rw [h0, norm_zero] at hun; linarith⟩
    have hsph_in_δ : ∀ u ∈ Metric.sphere (0 : ℂ) r, u ∈ Metric.closedBall (0 : ℂ) δ \ {0} := fun u hu =>
      ⟨Metric.closedBall_subset_closedBall hrδ.le (hsph_in_r u hu).1, (hsph_in_r u hu).2⟩
    have hcirc1 := eventually_circle_bound hn hb hSm hmaps hmodel hb0_bc hbc0 hr0 hrδ hδ_tgt
      (fun z hz => hax1 z (hsph_in_δ z hz)) hη0 (fun z hz hzp => hbd1 z (hsph_in_r z hz) hzp)
    have hcirc2 := eventually_circle_bound_snd hn hb hSm hmaps hmodel hb0_bc hbc0 hr0 hrδ hδ_tgt
      (fun w hw => hax2 w (hsph_in_δ w hw)) hη0 (fun w hw hwp => hbd2 w (hsph_in_r w hw) hwp)
    have hbc_lim : Tendsto (fun k => bc (b k)) atTop (𝓝 (0, 0)) := by
      rw [← hbc0]
      exact (bc.continuousOn_toFun.continuousAt (bc.open_source.mem_nhds hb0_bc)).tendsto.comp hb
    have hst_ev : ∀ᶠ k in atTop, b k ∈ bc.source ∧ ‖(bc (b k)).1‖ < r ^ 2 ∧ ‖(bc (b k)).2‖ < δ :=
      Filter.eventually_and.2 ⟨hb.eventually (bc.open_source.mem_nhds hb0_bc),
        Filter.eventually_and.2 ⟨(continuous_norm.continuousAt.tendsto.comp
          (continuous_fst.continuousAt.tendsto.comp hbc_lim)).eventually
            (by rw [norm_zero]; exact gt_mem_nhds (sq_pos_of_pos hr0)),
          (continuous_norm.continuousAt.tendsto.comp
            (continuous_snd.continuousAt.tendsto.comp hbc_lim)).eventually
              (by rw [norm_zero]; exact gt_mem_nhds hδ)⟩⟩
    refine ⟨r, ⟨hr0, hrδ⟩, ?_⟩
    filter_upwards [hst_ev, hmarks_out_ev, hcirc1, hcirc2] with k ⟨hbk, hs_lt, ht_lt⟩ hmk hc1 hc2
    have hr_sph : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
      simp [Metric.mem_sphere, dist_zero_right, abs_of_pos hr0]
    refine ⟨hbk, hs_lt, ht_lt, ?_, hc1 (r : ℂ) hr_sph, hc2 (r : ℂ) hr_sph⟩
    -- Monotonicity + `sphere_compl_two_balls_isConnected` + 3-mark pigeonhole!
    let D : Set AN.RiemannSphere := {x | η < ‖stSphere x - p₁‖ ∧ η < ‖stSphere x - p₂‖}
    have hD_conn : IsConnected D := isConnected_stSphere_preimage_compl_two_balls hp₁ hp₂ hη0 hη14
    let uk : (P.obj (b k)).val.curve.C → AN.RiemannSphere :=
      canonicalThreeMarkMap hEU hn (P.obj (b k)) t
    have huk_spec := canonicalThreeMarkMap_spec hEU hn (P.obj (b k)) t
    have hE_conn : IsConnected (uk ⁻¹' D) := isThreeMarkMap_preimage_isConnected huk_spec hD_conn
    set s_k := (bc (b k)).1
    set t_k := (bc (b k)).2
    let K_k : Set P.T := a.symm '' (Metric.closedBall (0 : ℂ) r ×ˢ Metric.closedBall (0 : ℂ) r ×ˢ {t_k})
    have hKk_sub_Kδ : K_k ⊆ K_δ := by
      rintro _ ⟨⟨z, w, u⟩, ⟨hz, hw, rfl⟩, rfl⟩
      exact ⟨(z, w, t_k), ⟨Metric.closedBall_subset_closedBall hrδ.le hz,
        Metric.closedBall_subset_closedBall hrδ.le hw,
        by simpa [Metric.mem_closedBall, dist_zero_right] using ht_lt.le⟩, rfl⟩
    have hKk_closed : IsClosed K_k := by
      have hsub_tgt : Metric.closedBall (0 : ℂ) r ×ˢ Metric.closedBall (0 : ℂ) r ×ˢ {t_k} ⊆ a.target := by
        rintro ⟨z, w, u⟩ ⟨hz, hw, rfl⟩
        exact hδ_tgt ⟨Metric.closedBall_subset_closedBall hrδ.le hz,
          Metric.closedBall_subset_closedBall hrδ.le hw,
          by simpa [Metric.mem_closedBall, dist_zero_right] using ht_lt.le⟩
      exact (((isCompact_closedBall (0 : ℂ) r).prod ((isCompact_closedBall (0 : ℂ) r).prod
        isCompact_singleton)).image_of_continuousOn (a.continuousOn_symm.mono hsub_tgt)).isClosed
    let O_k : Set P.T := a.source ∩ a ⁻¹' (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r ×ˢ
      Metric.ball (0 : Fin d → ℂ) δ)
    have hOk_open : IsOpen O_k := a.continuousOn_toFun.isOpen_inter_preimage a.open_source
      (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball))
    let ιk : (P.obj (b k)).val.curve.C → P.T := fun x => (P.realise (b k) x).val
    have hιk_cont : Continuous ιk := continuous_subtype_val.comp (P.realise (b k)).continuous
    let Ω_in : Set (P.obj (b k)).val.curve.C := ιk ⁻¹' O_k
    let Ω_out : Set (P.obj (b k)).val.curve.C := ιk ⁻¹' K_kᶜ
    have hΩin_open : IsOpen Ω_in := hOk_open.preimage hιk_cont
    have hΩout_open : IsOpen Ω_out := hKk_closed.isOpen_compl.preimage hιk_cont
    have hΩ_disj : Disjoint Ω_in Ω_out := by
      rw [Set.disjoint_left]
      intro x hxin hxout
      apply hxout
      have hproj : P.F.proj (ιk x) = b k := (P.realise (b k) x).property
      have hm := hmodel (ιk x) hxin.1
      rw [hproj] at hm
      have hu_eq : (a (ιk x)).2.2 = t_k := by
        have h2 := congrArg Prod.snd hm.symm
        exact h2
      refine ⟨a (ιk x), ⟨Metric.ball_subset_closedBall hxin.2.1,
        Metric.ball_subset_closedBall hxin.2.2.1, hu_eq⟩, a.left_inv hxin.1⟩
    have hE_cov : uk ⁻¹' D ⊆ Ω_in ∪ Ω_out := by
      intro x hxD
      by_cases hxK : ιk x ∈ K_k
      · left
        by_contra hxnot
        obtain ⟨⟨z, w, u⟩, ⟨hz, hw, rfl⟩, hyeq⟩ := hxK
        have hbox : (z, w, t_k) ∈ a.target := hδ_tgt ⟨Metric.closedBall_subset_closedBall hrδ.le hz,
          Metric.closedBall_subset_closedBall hrδ.le hw,
          by simpa [Metric.mem_closedBall, dist_zero_right] using ht_lt.le⟩
        have hsrc : ιk x ∈ a.source := hyeq ▸ a.map_target hbox
        have hay : a (ιk x) = (z, w, t_k) := by rw [← hyeq, a.right_inv hbox]
        have hm := hmodel (ιk x) hsrc
        rw [(P.realise (b k) x).property, hay] at hm
        have hzw : z * w = s_k := congrArg Prod.fst hm.symm
        have hzle : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have hwle : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have hnotboth : ¬ (‖z‖ < r ∧ ‖w‖ < r) := fun ⟨h1, h2⟩ =>
          hxnot ⟨hsrc, by
            change a (ιk x) ∈ Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : Fin d → ℂ) δ
            rw [hay]
            exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using h1,
              by simpa [Metric.mem_ball, dist_zero_right] using h2,
              by simpa [Metric.mem_ball, dist_zero_right] using ht_lt⟩⟩
        have hcr_eq : canonicalCrossRatioPt hEU n hn t (P.total (ιk x)) = uk x :=
          canonicalCrossRatioPt_total_realise hEU hn P t (b k) x
        rcases lt_or_eq_of_le hzle with hzlt | hzeq
        · have hweq : ‖w‖ = r := (lt_or_eq_of_le hwle).resolve_left fun hwlt => hnotboth ⟨hzlt, hwlt⟩
          have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hweq; linarith
          have hz_div : z = s_k / w := eq_div_of_mul_eq hw0 hzw
          have hbd := hc2 w (by simpa [Metric.mem_sphere, dist_zero_right] using hweq)
          rw [← hz_div, hyeq, hcr_eq] at hbd
          exact not_lt.2 hbd.le hxD.2
        · have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hzeq; linarith
          have hw_div : w = s_k / z := eq_div_of_mul_eq hz0 (by rwa [mul_comm])
          have hbd := hc1 z (by simpa [Metric.mem_sphere, dist_zero_right] using hzeq)
          rw [← hw_div, hyeq, hcr_eq] at hbd
          exact not_lt.2 hbd.le hxD.1
      · exact Or.inr hxK
    -- Pigeonhole on the 3 marks `{t.1.1, t.1.2.1, t.1.2.2}`: all 3 lie in `Ω_out` and at least one lies in `uk ⁻¹' D`!
    have hex_mark : ∃ x_m : (P.obj (b k)).val.curve.C, x_m ∈ uk ⁻¹' D ∧ x_m ∈ Ω_out := by
      have hsep := stSphere_zero_one_infty_sep
      set x0 := (P.obj (b k)).val.mark t.1.1
      set x1 := (P.obj (b k)).val.mark t.1.2.1
      set xinf := (P.obj (b k)).val.mark t.1.2.2
      have hx0_out : x0 ∈ Ω_out := fun h => hmk.1 (P.mark (b k) t.1.1 ▸ hKk_sub_Kδ h)
      have hx1_out : x1 ∈ Ω_out := fun h => hmk.2.1 (P.mark (b k) t.1.2.1 ▸ hKk_sub_Kδ h)
      have hxinf_out : xinf ∈ Ω_out := fun h => hmk.2.2 (P.mark (b k) t.1.2.2 ▸ hKk_sub_Kδ h)
      have hv0 : uk x0 = OnePoint.some 0 := huk_spec.2.2.1
      have hv1 : uk x1 = OnePoint.some 1 := huk_spec.2.2.2.1
      have hvinf : uk xinf = OnePoint.infty := huk_spec.2.2.2.2.1
      have hno2 : ∀ (p : R3) (a b : AN.RiemannSphere), 1 < ‖stSphere a - stSphere b‖ →
          ¬ (‖stSphere a - p‖ ≤ η ∧ ‖stSphere b - p‖ ≤ η) := by
        intro p sa sb hgt ⟨h1, h2⟩
        have htri : ‖stSphere sa - stSphere sb‖ ≤ ‖stSphere sa - p‖ + ‖stSphere sb - p‖ := by
          have : stSphere sa - stSphere sb = (stSphere sa - p) - (stSphere sb - p) := by abel
          rw [this]
          exact norm_sub_le _ _
        linarith
      by_contra hall
      push_neg at hall
      have h0 := hall x0
      have h1 := hall x1
      have hinf := hall xinf
      have h0' : ‖stSphere (OnePoint.some 0) - p₁‖ ≤ η ∨ ‖stSphere (OnePoint.some 0) - p₂‖ ≤ η := by
        by_contra hc; push_neg at hc; exact h0 (by rw [Set.mem_preimage, hv0]; exact hc) hx0_out
      have h1' : ‖stSphere (OnePoint.some 1) - p₁‖ ≤ η ∨ ‖stSphere (OnePoint.some 1) - p₂‖ ≤ η := by
        by_contra hc; push_neg at hc; exact h1 (by rw [Set.mem_preimage, hv1]; exact hc) hx1_out
      have hinf' : ‖stSphere OnePoint.infty - p₁‖ ≤ η ∨ ‖stSphere OnePoint.infty - p₂‖ ≤ η := by
        by_contra hc; push_neg at hc; exact hinf (by rw [Set.mem_preimage, hvinf]; exact hc) hxinf_out
      rcases h0' with h01 | h02 <;> rcases h1' with h11 | h12 <;> rcases hinf' with hi1 | hi2
      · exact hno2 p₁ _ _ hsep.1 ⟨h01, h11⟩
      · exact hno2 p₁ _ _ hsep.1 ⟨h01, h11⟩
      · exact hno2 p₁ _ _ hsep.2.1 ⟨h01, hi1⟩
      · exact hno2 p₂ _ _ hsep.2.2 ⟨h12, hi2⟩
      · exact hno2 p₁ _ _ hsep.2.2 ⟨h11, hi1⟩
      · exact hno2 p₂ _ _ hsep.2.1 ⟨h02, hi2⟩
      · exact hno2 p₂ _ _ hsep.1 ⟨h02, h12⟩
      · exact hno2 p₂ _ _ hsep.1 ⟨h02, h12⟩
    have hE_in_out : uk ⁻¹' D ⊆ Ω_out := by
      rcases hE_conn.isPreconnected.subset_or_subset hΩin_open hΩout_open hΩ_disj hE_cov with hA | hB
      · exfalso
        obtain ⟨x_m, hxmD, hxmO⟩ := hex_mark
        exact Set.disjoint_left.1 hΩ_disj (hA hxmD) hxmO
      · exact hB
    -- Now every `y ∈ K_k` with `P.F.proj y = b k` cannot map into `D`!
    intro y hyK hyproj
    set x : (P.obj (b k)).val.curve.C := (P.realise (b k)).symm ⟨y, hyproj⟩
    have hιx : ιk x = y := congrArg Subtype.val ((P.realise (b k)).apply_symm_apply ⟨y, hyproj⟩)
    have hcr_eq : canonicalCrossRatioPt hEU n hn t (P.total y) = uk x := by
      rw [← hιx, canonicalCrossRatioPt_total_realise]
    rw [hcr_eq]
    by_contra hnot_or
    push_neg at hnot_or
    have hxD : x ∈ uk ⁻¹' D := hnot_or
    exact (hE_in_out hxD) (hιx.symm ▸ hyK)
  -- Step 1: Prove `p₁ = p₂` (hence `g b₁ = g b₂`) using connectedness of the model neck!
  have hp12_eq : p₁ = p₂ := by
    have hnorm_le : ∀ {η : ℝ}, 0 < η → η < 1 / 4 → ‖p₁ - p₂‖ ≤ 2 * η := by
      intro η hη0 hη14
      obtain ⟨r, ⟨hr0, hrδ⟩, hev⟩ := hneck_bound hη0 hη14
      obtain ⟨k, hbk, hs_lt, ht_lt, hneck_or, hy1_bd, hy2_bd⟩ := hev.exists
      set s_k := (bc (b k)).1
      set t_k := (bc (b k)).2
      let S_k : Set (ℂ × ℂ) := {p : ℂ × ℂ | ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ r ∧ p.1 * p.2 = s_k}
      have hSk_conn : IsConnected S_k := isConnected_neck_model hr0 hs_lt
      let Fk : ℂ × ℂ → R3 := fun p =>
        stSphere (canonicalCrossRatioPt hEU n hn t (P.total (a.symm (p.1, p.2, t_k))))
      have hSk_proj : ∀ p ∈ S_k, P.F.proj (a.symm (p.1, p.2, t_k)) = b k := by
        intro p ⟨hp1, hp2, hpmul⟩
        have htgt : (p.1, p.2, t_k) ∈ a.target := hδ_tgt ⟨
          by simpa [Metric.mem_closedBall, dist_zero_right] using hp1.trans hrδ.le,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hp2.trans hrδ.le,
          by simpa [Metric.mem_closedBall, dist_zero_right] using ht_lt.le⟩
        have hsrc : a.symm (p.1, p.2, t_k) ∈ a.source := a.map_target htgt
        have hm := hmodel _ hsrc
        rw [a.right_inv htgt, hpmul] at hm
        exact bc.injOn (hmaps hsrc) hbk hm
      have hFk_cont : ContinuousOn Fk S_k := by
        let uk := canonicalThreeMarkMap hEU hn (P.obj (b k)) t
        have hcont_sub : ContinuousOn (fun p : ℂ × ℂ => a.symm (p.1, p.2, t_k)) S_k :=
          a.continuousOn_symm.comp
            (continuous_fst.prod_mk (continuous_snd.prod_mk continuous_const)).continuousOn
            (fun p ⟨hp1, hp2, _⟩ => hδ_tgt ⟨
              by simpa [Metric.mem_closedBall, dist_zero_right] using hp1.trans hrδ.le,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hp2.trans hrδ.le,
              by simpa [Metric.mem_closedBall, dist_zero_right] using ht_lt.le⟩)
        let φ_fib : S_k → P.F.fibre (b k) := fun p => ⟨a.symm (p.1.1, p.1.2, t_k), hSk_proj p.1 p.2⟩
        have hφ_cont : Continuous φ_fib :=
          Continuous.subtype_mk (continuousOn_iff_continuous_restrict.1 hcont_sub) _
        have hcomp := (continuous_stSphere.comp
          ((canonicalThreeMarkMap_spec hEU hn (P.obj (b k)) t).1.comp
            (P.realise (b k)).symm.continuous)).comp hφ_cont
        rw [continuousOn_iff_continuous_restrict]
        refine hcomp.congr fun p => ?_
        simp only [Function.comp_apply, Set.restrict_apply, φ_fib, Fk]
        have heq_r : a.symm (p.1.1, p.1.2, t_k) =
            (P.realise (b k) ((P.realise (b k)).symm ⟨a.symm (p.1.1, p.1.2, t_k), hSk_proj p.1 p.2⟩)).val := by
          rw [(P.realise (b k)).apply_symm_apply]
        conv_rhs => rw [heq_r]
        rw [canonicalCrossRatioPt_total_realise]
      have him_conn : IsConnected (Fk '' S_k) := hSk_conn.image Fk hFk_cont
      have hcov : Fk '' S_k ⊆ Metric.closedBall p₁ η ∪ Metric.closedBall p₂ η := by
        rintro _ ⟨p, hp, rfl⟩
        have hK : a.symm (p.1, p.2, t_k) ∈ a.symm ''
            (Metric.closedBall (0 : ℂ) r ×ˢ Metric.closedBall (0 : ℂ) r ×ˢ {t_k}) :=
          ⟨(p.1, p.2, t_k), ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1,
            by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.1, rfl⟩, rfl⟩
        rcases hneck_or _ hK (hSk_proj p hp) with h1 | h2
        · exact Or.inl (by simpa [Metric.mem_closedBall, dist_eq_norm] using h1)
        · exact Or.inr (by simpa [Metric.mem_closedBall, dist_eq_norm] using h2)
      have hp1_mem : ((r : ℂ), s_k / (r : ℂ)) ∈ S_k := by
        refine ⟨by simp [abs_of_pos hr0], ?_, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr0.ne')⟩
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_le_iff₀ hr0]
        nlinarith [sq r]
      have hp2_mem : (s_k / (r : ℂ), (r : ℂ)) ∈ S_k := by
        refine ⟨?_, by simp [abs_of_pos hr0], div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hr0.ne')⟩
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_le_iff₀ hr0]
        nlinarith [sq r]
      have hne1 : (Fk '' S_k ∩ Metric.closedBall p₁ η).Nonempty :=
        ⟨Fk ((r : ℂ), s_k / (r : ℂ)), ⟨_, hp1_mem, rfl⟩,
          by simpa [Metric.mem_closedBall, dist_eq_norm] using hy1_bd.le⟩
      have hne2 : (Fk '' S_k ∩ Metric.closedBall p₂ η).Nonempty :=
        ⟨Fk (s_k / (r : ℂ), (r : ℂ)), ⟨_, hp2_mem, rfl⟩,
          by simpa [Metric.mem_closedBall, dist_eq_norm] using hy2_bd.le⟩
      by_contra hgt
      push_neg at hgt
      set R : ℝ := ‖p₁ - p₂‖ / 2
      have hR_def : R = ‖p₁ - p₂‖ / 2 := rfl
      have hηR : η < R := by linarith [hR_def]
      have hU_disj : Disjoint (Metric.ball p₁ R) (Metric.ball p₂ R) := by
        rw [Set.disjoint_left]
        intro v hv1 hv2
        rw [Metric.mem_ball, dist_eq_norm] at hv1 hv2
        have htri : ‖p₁ - p₂‖ ≤ ‖v - p₁‖ + ‖v - p₂‖ := by
          have : p₁ - p₂ = (v - p₂) - (v - p₁) := by abel
          rw [this]; linarith [norm_sub_le (v - p₂) (v - p₁)]
        linarith [hR_def]
      have hU_cov : Fk '' S_k ⊆ Metric.ball p₁ R ∪ Metric.ball p₂ R := fun v hv => by
        rcases hcov hv with h1 | h2
        · exact Or.inl (Metric.closedBall_subset_ball hηR h1)
        · exact Or.inr (Metric.closedBall_subset_ball hηR h2)
      rcases him_conn.isPreconnected.subset_or_subset Metric.isOpen_ball Metric.isOpen_ball
          hU_disj hU_cov with hA | hB
      · obtain ⟨v, hvF, hv2⟩ := hne2
        exact Set.disjoint_left.1 hU_disj (hA hvF) (Metric.closedBall_subset_ball hηR hv2)
      · obtain ⟨v, hvF, hv1⟩ := hne1
        exact Set.disjoint_left.1 hU_disj (Metric.closedBall_subset_ball hηR hv1) (hB hvF)
    have hnorm0 : ‖p₁ - p₂‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖p₁ - p₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      set η : ℝ := min (‖p₁ - p₂‖ / 4) (1 / 8)
      have hη_def : η = min (‖p₁ - p₂‖ / 4) (1 / 8) := rfl
      have hle := hnorm_le (η := η) (by positivity)
        (by linarith [min_le_right (‖p₁ - p₂‖ / 4) (1 / 8), hη_def])
      linarith [min_le_left (‖p₁ - p₂‖ / 4) (1 / 8), hη_def]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  have hgb12 : g b₁ = g b₂ := stSphere_injective hp12_eq
  refine ⟨fun x y hx hy => ?_, fun x hx z hz_proj hz_lim => ?_⟩
  · rcases (hfib_b x).1 hx with rfl | rfl <;> rcases (hfib_b y).1 hy with rfl | rfl
    · rfl
    · exact hgb12
    · exact hgb12.symm
    · rfl
  · have hgx : g x = g b₁ := by
      rcases (hfib_b x).1 hx with rfl | rfl
      · rfl
      · exact hgb12.symm
    rw [hgx, stSphere_isClosedEmbedding.toIsInducing.tendsto_nhds_iff, Metric.tendsto_nhds]
    intro ε hε
    set η : ℝ := min (ε / 2) (1 / 8)
    have hη0 : 0 < η := by positivity
    have hη14 : η < 1 / 4 := by linarith [min_le_right (ε / 2) (1 / 8)]
    obtain ⟨r, ⟨hr0, hrδ⟩, hev⟩ := hneck_bound hη0 hη14
    let O_r : Set P.T := a.source ∩ a ⁻¹' (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r ×ˢ
      Metric.ball (0 : Fin d → ℂ) δ)
    have hOr_open : IsOpen O_r := a.continuousOn_toFun.isOpen_inter_preimage a.open_source
      (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball))
    have hq_Or : q ∈ O_r := ⟨hq_src, by simp [haq, Metric.mem_ball_self hr0, Metric.mem_ball_self hδ]⟩
    filter_upwards [hev, hz_lim.eventually (hOr_open.mem_nhds hq_Or)] with
      k ⟨_, _, _, hneck_or, _, _⟩ hzk_Or
    have hm := hmodel (z k) hzk_Or.1
    rw [hz_proj k] at hm
    have hu_eq : (a (z k)).2.2 = (bc (b k)).2 := by
      have h2 := congrArg Prod.snd hm.symm
      exact h2
    have hzk_K : z k ∈ a.symm '' (Metric.closedBall (0 : ℂ) r ×ˢ Metric.closedBall (0 : ℂ) r ×ˢ
        {(bc (b k)).2}) :=
      ⟨a (z k), ⟨Metric.ball_subset_closedBall hzk_Or.2.1,
        Metric.ball_subset_closedBall hzk_Or.2.2.1, hu_eq⟩, a.left_inv hzk_Or.1⟩
    have hle : ‖stSphere (canonicalCrossRatioPt hEU n hn t (P.total (z k))) - p₁‖ ≤ η := by
      rcases hneck_or (z k) hzk_K (hz_proj k) with h1 | h2
      · exact h1
      · rwa [← hp12_eq] at h2
    rw [Function.comp_apply, dist_eq_norm]
    exact hle.trans_lt (by linarith [min_le_left (ε / 2) (1 / 8)])

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node
