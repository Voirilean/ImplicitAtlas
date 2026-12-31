import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node.RemovableExtension

/-!
# Node Chart Smooth Axes, Model Neck Connectedness, and Branch Convergence

At a node `q ∈ P.F.fibre b₀ \ P.F.smoothLocus` with a node chart `(a, bc)` (`HasNodeChart`),
proves:
1. Points in `a.source` with first or second complex coordinate nonzero lie in `P.F.smoothLocus`.
2. The local model neck `{(z, w) : ℂ × ℂ | ‖z‖ ≤ r ∧ ‖w‖ ≤ r ∧ z * w = s}` is connected for all
   `r > 0` and `‖s‖ < r ^ 2` (uniformly covering `s = 0` and `s ≠ 0`).
3. The two punctured coordinate axes `(z, 0, 0)` and `(0, w, 0)` lift into `N₀ \ branchPoints`
   and converge along `𝓝[≠] 0` to the two distinct branch points `b₁, b₂` lying over `q`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit
open ImplicitAtlas.Full.HF.TrajDMUniqueContSplit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node

private def swapNodeCoords (d : ℕ) :
    (ℂ × ℂ × (Fin d → ℂ)) ≃ₜ (ℂ × ℂ × (Fin d → ℂ)) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_snd).prod_mk
    (continuous_fst.prod_mk (continuous_snd.comp continuous_snd))
  continuous_invFun := (continuous_fst.comp continuous_snd).prod_mk
    (continuous_fst.prod_mk (continuous_snd.comp continuous_snd))

private lemma contDiff_swapNodeCoords (d : ℕ) : ContDiff ℝ ∞ (swapNodeCoords d) :=
  (contDiff_fst.comp contDiff_snd).prod (contDiff_fst.prod (contDiff_snd.comp contDiff_snd))

/-- Any point `y ∈ a.source` of a node chart `(a, bc)` with `(a y).1 ≠ 0` lies in `P.F.smoothLocus`. -/
lemma mem_smoothLocus_of_nodeChart_fst_ne_zero {n d : ℕ} (P : DM.CurvePatch 0 n)
    {a : PartialHomeomorph P.T (ℂ × ℂ × (Fin d → ℂ))}
    {bc : PartialHomeomorph P.B (ℂ × (Fin d → ℂ))}
    (hmaps : Set.MapsTo P.F.proj a.source bc.source)
    (has_sm : ContMDiffOn 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, TotalModel 0 n) ∞ a.symm a.target)
    (hb_sm : ContMDiffOn 𝓘(ℝ, BaseModel 0 n) 𝓘(ℝ, ℂ × (Fin d → ℂ)) ∞ bc bc.source)
    (hbs_sm : ContMDiffOn 𝓘(ℝ, ℂ × (Fin d → ℂ)) 𝓘(ℝ, BaseModel 0 n) ∞ bc.symm bc.target)
    (hmodel : ∀ y ∈ a.source, bc (P.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2))
    {y : P.T} (hy : y ∈ a.source) (h1 : (a y).1 ≠ 0) :
    y ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
  letI := P.geom.base
  letI := P.geom.total
  change Function.Surjective (mfderiv 𝓘(ℝ, TotalModel 0 n) 𝓘(ℝ, BaseModel 0 n) P.F.proj y)
  let M : ℂ × ℂ × (Fin d → ℂ) → ℂ × (Fin d → ℂ) := fun p => (p.1 * p.2.1, p.2.2)
  set p := a y
  set b := P.F.proj y
  have hb_src : b ∈ bc.source := hmaps hy
  have hp_tgt : p ∈ a.target := a.map_source hy
  have hMp_tgt : M p ∈ bc.target := by
    have : M p = bc b := (hmodel y hy).symm
    rw [this]; exact bc.map_source hb_src
  have hev : (P.F.proj ∘ a.symm) =ᶠ[𝓝 p] (bc.symm ∘ M) := by
    filter_upwards [a.open_target.mem_nhds hp_tgt] with q hq
    have hqs : a.symm q ∈ a.source := a.map_target hq
    have hm := hmodel (a.symm q) hqs
    rw [a.right_inv hq] at hm
    change P.F.proj (a.symm q) = bc.symm (q.1 * q.2.1, q.2.2)
    rw [← hm, bc.left_inv (hmaps hqs)]
  have hproj_md : MDifferentiableAt 𝓘(ℝ, TotalModel 0 n) 𝓘(ℝ, BaseModel 0 n) P.F.proj y :=
    (P.geom.projection y).mdifferentiableAt (WithTop.coe_le_coe.2 le_top)
  have has_md : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, TotalModel 0 n) a.symm p :=
    (has_sm.contMDiffAt (a.open_target.mem_nhds hp_tgt)).mdifferentiableAt (WithTop.coe_le_coe.2 le_top)
  have hbs_md : MDifferentiableAt 𝓘(ℝ, ℂ × (Fin d → ℂ)) 𝓘(ℝ, BaseModel 0 n) bc.symm (M p) :=
    (hbs_sm.contMDiffAt (bc.open_target.mem_nhds hMp_tgt)).mdifferentiableAt (WithTop.coe_le_coe.2 le_top)
  have hM_diff : DifferentiableAt ℝ M p :=
    (differentiableAt_fst.mul differentiableAt_snd.fst).prod differentiableAt_snd.snd
  have hM_md : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, ℂ × (Fin d → ℂ)) M p :=
    hM_diff.mdifferentiableAt
  have hchain1 : mfderiv 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, BaseModel 0 n) (P.F.proj ∘ a.symm) p =
      (mfderiv 𝓘(ℝ, TotalModel 0 n) 𝓘(ℝ, BaseModel 0 n) P.F.proj y).comp
        (mfderiv 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, TotalModel 0 n) a.symm p) := by
    have hay : a.symm p = y := a.left_inv hy
    have h := mfderiv_comp p (hay.symm ▸ hproj_md) has_md
    rwa [hay] at h
  have hchain2 : mfderiv 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, BaseModel 0 n) (bc.symm ∘ M) p =
      (mfderiv 𝓘(ℝ, ℂ × (Fin d → ℂ)) 𝓘(ℝ, BaseModel 0 n) bc.symm (M p)).comp
        (mfderiv 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, ℂ × (Fin d → ℂ)) M p) :=
    mfderiv_comp p hbs_md hM_md
  have hbs_surj : Function.Surjective
      (mfderiv 𝓘(ℝ, ℂ × (Fin d → ℂ)) 𝓘(ℝ, BaseModel 0 n) bc.symm (M p)) := by
    have hbc_md : MDifferentiableAt 𝓘(ℝ, BaseModel 0 n) 𝓘(ℝ, ℂ × (Fin d → ℂ)) bc b :=
      (hb_sm.contMDiffAt (bc.open_source.mem_nhds hb_src)).mdifferentiableAt (WithTop.coe_le_coe.2 le_top)
    have hMp_eq : bc b = M p := hmodel y hy
    have hev_id : (bc.symm ∘ bc) =ᶠ[𝓝 b] id := by
      filter_upwards [bc.open_source.mem_nhds hb_src] with s hs; exact bc.left_inv hs
    intro v
    refine ⟨mfderiv 𝓘(ℝ, BaseModel 0 n) 𝓘(ℝ, ℂ × (Fin d → ℂ)) bc b v, ?_⟩
    have hc1 := mfderiv_comp b (hMp_eq ▸ hbs_md) hbc_md
    have hc2 : mfderiv 𝓘(ℝ, BaseModel 0 n) 𝓘(ℝ, BaseModel 0 n) (bc.symm ∘ bc) b =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, BaseModel 0 n) b) := by
      rw [hev_id.mfderiv_eq]; exact mfderiv_id
    have hc3 := congrArg (fun L => L v) (hc1.symm.trans hc2)
    change (mfderiv 𝓘(ℝ, ℂ × (Fin d → ℂ)) 𝓘(ℝ, BaseModel 0 n) bc.symm (bc b))
      ((mfderiv 𝓘(ℝ, BaseModel 0 n) 𝓘(ℝ, ℂ × (Fin d → ℂ)) bc b) v) = v at hc3
    rw [← hMp_eq]
    exact hc3
  have hM_surj : Function.Surjective
      (mfderiv 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, ℂ × (Fin d → ℂ)) M p) := by
    rw [mfderiv_eq_fderiv]
    intro ⟨dt, du⟩
    refine ⟨(0, dt / p.1, du), ?_⟩
    let γ : ℝ → ℂ × ℂ × (Fin d → ℂ) := fun t => p + t • ((0 : ℂ), dt / p.1, du)
    have hγ : HasDerivAt γ ((0 : ℂ), dt / p.1, du) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℂ), dt / p.1, du)).const_add p
    have hd1 : HasDerivAt (M ∘ γ) (fderiv ℝ M p (0, dt / p.1, du)) 0 := by
      have hγ0 : γ 0 = p := by simp [γ]
      have h := (hγ0.symm ▸ hM_diff.hasFDerivAt).comp_hasDerivAt 0 hγ
      rwa [hγ0] at h
    have hd2 : HasDerivAt (M ∘ γ) (dt, du) 0 := by
      have hEq : M ∘ γ = fun t : ℝ => (p.1 * p.2.1 + (t : ℂ) * dt, p.2.2 + t • du) := by
        ext t
        · simp only [Function.comp_apply, M, γ, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_zero, add_zero, Complex.real_smul]
          have hmul : p.1 * ((t : ℂ) * (dt / p.1)) = (t : ℂ) * dt := by
            field_simp [h1]
          linear_combination hmul
        · rfl
      rw [hEq]
      refine HasDerivAt.prod ?_ ?_
      · simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const dt).const_add (p.1 * p.2.1)
      · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const du).const_add p.2.2
    exact hd1.unique hd2
  have hcomp_surj : Function.Surjective
      ((mfderiv 𝓘(ℝ, TotalModel 0 n) 𝓘(ℝ, BaseModel 0 n) P.F.proj y).comp
        (mfderiv 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, TotalModel 0 n) a.symm p)) := by
    rw [← hchain1, hev.mfderiv_eq, hchain2]
    exact hbs_surj.comp hM_surj
  intro v
  obtain ⟨u, hu⟩ := hcomp_surj v
  exact ⟨mfderiv 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, TotalModel 0 n) a.symm p u, hu⟩

/-- Symmetric version: `(a y).2.1 ≠ 0` also implies `y ∈ P.F.smoothLocus`. -/
lemma mem_smoothLocus_of_nodeChart_snd_ne_zero {n d : ℕ} (P : DM.CurvePatch 0 n)
    {a : PartialHomeomorph P.T (ℂ × ℂ × (Fin d → ℂ))}
    {bc : PartialHomeomorph P.B (ℂ × (Fin d → ℂ))}
    (hmaps : Set.MapsTo P.F.proj a.source bc.source)
    (has_sm : ContMDiffOn 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, TotalModel 0 n) ∞ a.symm a.target)
    (hb_sm : ContMDiffOn 𝓘(ℝ, BaseModel 0 n) 𝓘(ℝ, ℂ × (Fin d → ℂ)) ∞ bc bc.source)
    (hbs_sm : ContMDiffOn 𝓘(ℝ, ℂ × (Fin d → ℂ)) 𝓘(ℝ, BaseModel 0 n) ∞ bc.symm bc.target)
    (hmodel : ∀ y ∈ a.source, bc (P.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2))
    {y : P.T} (hy : y ∈ a.source) (h2 : (a y).2.1 ≠ 0) :
    y ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
  let a' : PartialHomeomorph P.T (ℂ × ℂ × (Fin d → ℂ)) :=
    a.transHomeomorph (swapNodeCoords d)
  have has_sm' : ContMDiffOn 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, TotalModel 0 n) ∞ a'.symm a'.target := by
    have hsw : ContMDiff 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) ∞ (swapNodeCoords d).symm :=
      (contDiff_swapNodeCoords d).contMDiff
    exact has_sm.comp hsw.contMDiffOn fun q hq => hq
  refine mem_smoothLocus_of_nodeChart_fst_ne_zero P (a := a') (bc := bc)
    hmaps has_sm' hb_sm hbs_sm ?_ hy h2
  intro z hz
  have hm := hmodel z hz
  simpa [a', swapNodeCoords, mul_comm] using hm

/-- Connectedness of the local model neck `{(z, w) : ℂ × ℂ | ‖z‖ ≤ r ∧ ‖w‖ ≤ r ∧ z * w = s}`
for any `r > 0` and `‖s‖ < r ^ 2` (covers both `s = 0` and `s ≠ 0`). -/
lemma isConnected_neck_model {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : ‖s‖ < r ^ 2) :
    IsConnected {p : ℂ × ℂ | ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ r ∧ p.1 * p.2 = s} := by
  by_cases hs0 : s = 0
  · subst hs0
    let A : Set (ℂ × ℂ) := (fun z : ℂ => (z, (0 : ℂ))) '' Metric.closedBall (0 : ℂ) r
    let B : Set (ℂ × ℂ) := (fun w : ℂ => ((0 : ℂ), w)) '' Metric.closedBall (0 : ℂ) r
    have hA : IsConnected A :=
      ((convex_closedBall (0 : ℂ) r).isConnected ⟨0, Metric.mem_closedBall_self hr.le⟩).image _
        (continuous_id.prod_mk continuous_const).continuousOn
    have hB : IsConnected B :=
      ((convex_closedBall (0 : ℂ) r).isConnected ⟨0, Metric.mem_closedBall_self hr.le⟩).image _
        (continuous_const.prod_mk continuous_id).continuousOn
    have hEq : {p : ℂ × ℂ | ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ r ∧ p.1 * p.2 = 0} = A ∪ B := by
      ext ⟨z, w⟩
      simp only [Set.mem_setOf_eq, Set.mem_union, A, B, Set.mem_image, Metric.mem_closedBall,
        dist_zero_right, Prod.mk.injEq, mul_eq_zero]
      constructor
      · rintro ⟨hz, hw, h0 | h0⟩
        · exact Or.inr ⟨w, hw, h0.symm, rfl⟩
        · exact Or.inl ⟨z, hz, rfl, h0.symm⟩
      · rintro (⟨z', hz', rfl, rfl⟩ | ⟨w', hw', rfl, rfl⟩)
        · exact ⟨hz', by simpa using hr.le, Or.inr rfl⟩
        · exact ⟨by simpa using hr.le, hw', Or.inl rfl⟩
    rw [hEq]
    exact ⟨⟨(0, 0), Or.inl ⟨0, Metric.mem_closedBall_self hr.le, rfl⟩⟩,
      hA.isPreconnected.union' ⟨(0, 0), ⟨0, Metric.mem_closedBall_self hr.le, rfl⟩,
        ⟨0, Metric.mem_closedBall_self hr.le, rfl⟩⟩ hB.isPreconnected⟩
  · set ρ : ℝ := ‖s‖ / r
    have hρ_def : ρ = ‖s‖ / r := rfl
    have hρ_pos : 0 < ρ := div_pos (norm_pos_iff.2 hs0) hr
    have hρ_lt : ρ < r := (div_lt_iff₀ hr).2 (by simpa [sq] using hs)
    let Φ : ℝ × ℝ → ℂ × ℂ := fun q =>
      ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I),
       s / ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)))
    have hdom : IsConnected (Set.Icc ρ r ×ˢ (Set.univ : Set ℝ)) :=
      (isConnected_Icc hρ_lt.le).prod isConnected_univ
    have hΦ_cont : ContinuousOn Φ (Set.Icc ρ r ×ˢ (Set.univ : Set ℝ)) := by
      have h1 : Continuous (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp continuous_fst).mul
          (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).cexp)
      refine h1.continuousOn.prod (continuousOn_const.div h1.continuousOn fun q hq => ?_)
      have hq0 : (q.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lt_of_lt_of_le hρ_pos hq.1.1).ne'
      exact mul_ne_zero hq0 (Complex.exp_ne_zero _)
    have him : Φ '' (Set.Icc ρ r ×ˢ (Set.univ : Set ℝ)) =
        {p : ℂ × ℂ | ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ r ∧ p.1 * p.2 = s} := by
      ext ⟨z, w⟩
      constructor
      · rintro ⟨⟨t, θ⟩, ⟨⟨ht1, ht2⟩, _⟩, hEq⟩
        have ht0 : 0 < t := lt_of_lt_of_le hρ_pos ht1
        set u : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        have hun : ‖u‖ = t := by
          simp [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
            Complex.norm_exp_ofReal_mul_I]
        have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hun; linarith
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        refine ⟨by change ‖u‖ ≤ r; rw [hun]; exact ht2, ?_, mul_div_cancel₀ s hu0⟩
        change ‖s / u‖ ≤ r
        rw [norm_div, hun, div_le_iff₀ ht0]
        have : ‖s‖ = ρ * r := by rw [hρ_def, div_mul_cancel₀ _ hr.ne']
        nlinarith
      · rintro ⟨hz, hw, hzw⟩
        have hz0 : z ≠ 0 := fun h0 => hs0 (by rw [← hzw, h0, zero_mul])
        have hρ_le : ρ ≤ ‖z‖ := by
          rw [hρ_def, div_le_iff₀ hr]
          have hns : ‖s‖ = ‖z‖ * ‖w‖ := by rw [← hzw, norm_mul]
          nlinarith [norm_nonneg z]
        refine ⟨(‖z‖, Complex.arg z), ⟨⟨hρ_le, hz⟩, trivial⟩, ?_⟩
        have hzeq : (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
          rw [Complex.norm_eq_abs]; exact Complex.abs_mul_exp_arg_mul_I z
        ext
        · exact hzeq
        · simp only [Φ, hzeq, ← hzw, mul_div_cancel_left₀ w hz0]
    rw [← him]
    exact hdom.image Φ hΦ_cont

/-- On a node chart `(a, bc)` around `q ∈ P.F.fibre b₀ \ P.F.smoothLocus`, the two smooth punctured
coordinate axes `(z, 0, 0)` and `(0, w, 0)` lift into `N₀ \ branchPoints` and converge along
`𝓝[≠] 0` to the two distinct branch points `b₁, b₂` lying over `q`. -/
lemma nodeChart_branches_tendsto {n d : ℕ} (P : DM.CurvePatch 0 n) (b₀ : P.B)
    {q : P.T} (hq_proj : P.F.proj q = b₀)
    (hq_nsm : q ∉ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n))
    {a : PartialHomeomorph P.T (ℂ × ℂ × (Fin d → ℂ))}
    {bc : PartialHomeomorph P.B (ℂ × (Fin d → ℂ))}
    (hq_src : q ∈ a.source) (haq : a q = 0)
    (hmaps : Set.MapsTo P.F.proj a.source bc.source)
    (has_sm : ContMDiffOn 𝓘(ℝ, ℂ × ℂ × (Fin d → ℂ)) 𝓘(ℝ, TotalModel 0 n) ∞ a.symm a.target)
    (hb_sm : ContMDiffOn 𝓘(ℝ, BaseModel 0 n) 𝓘(ℝ, ℂ × (Fin d → ℂ)) ∞ bc bc.source)
    (hbs_sm : ContMDiffOn 𝓘(ℝ, ℂ × (Fin d → ℂ)) 𝓘(ℝ, BaseModel 0 n) ∞ bc.symm bc.target)
    (hmodel : ∀ y ∈ a.source, bc (P.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2))
    {δ : ℝ} (hδ : 0 < δ)
    (hδ_tgt : Metric.closedBall (0 : ℂ) δ ×ˢ Metric.closedBall (0 : ℂ) δ ×ˢ
      Metric.closedBall (0 : Fin d → ℂ) δ ⊆ a.target) :
    ∃ (b₁ b₂ : (P.obj b₀).val.curve.N),
      b₁ ≠ b₂ ∧
      (∀ x : (P.obj b₀).val.curve.N,
        (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val = q ↔ x = b₁ ∨ x = b₂) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) δ \ {0},
        P.F.proj (a.symm (z, 0, 0)) = b₀ ∧
        a.symm (z, 0, 0) ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) δ \ {0},
        P.F.proj (a.symm (0, w, 0)) = b₀ ∧
        a.symm (0, w, 0) ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)) ∧
      ∀ (g : (P.obj b₀).val.curve.N → AN.RiemannSphere), Continuous g →
        ∀ (f_sm : P.F.fibre b₀ → AN.RiemannSphere),
          (∀ x : (P.obj b₀).val.curve.N, x ∉ (P.obj b₀).val.curve.branchPoints →
            g x = f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν x))) →
          (∀ {η : ℝ}, 0 < η → ∃ r ∈ Set.Ioo (0 : ℝ) δ,
            (∀ z ∈ Metric.closedBall (0 : ℂ) r \ {0}, ∀ (hzp : P.F.proj (a.symm (z, 0, 0)) = b₀),
              ‖stSphere (f_sm ⟨a.symm (z, 0, 0), hzp⟩) - stSphere (g b₁)‖ < η) ∧
            (∀ w ∈ Metric.closedBall (0 : ℂ) r \ {0}, ∀ (hwp : P.F.proj (a.symm (0, w, 0)) = b₀),
              ‖stSphere (f_sm ⟨a.symm (0, w, 0), hwp⟩) - stSphere (g b₂)‖ < η)) := by
  letI := P.geom.total_hausdorff
  letI : CompactSpace (P.obj b₀).val.curve.C := (P.obj b₀).val.curve.compactSpace_C
  letI : T2Space (P.obj b₀).val.curve.C := (P.obj b₀).val.curve.t2Space_C
  have hbc0 : bc b₀ = (0, 0) := by
    have hm := hmodel q hq_src
    rw [hq_proj, haq] at hm
    simpa using hm
  have hb0_bc : b₀ ∈ bc.source := hq_proj ▸ hmaps hq_src
  have hax1 : ∀ z ∈ Metric.closedBall (0 : ℂ) δ \ {0},
      P.F.proj (a.symm (z, 0, 0)) = b₀ ∧
      a.symm (z, 0, 0) ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
    intro z ⟨hz, hz0⟩
    have htgt : (z, (0 : ℂ), (0 : Fin d → ℂ)) ∈ a.target :=
      hδ_tgt ⟨hz, Metric.mem_closedBall_self hδ.le, Metric.mem_closedBall_self hδ.le⟩
    have hsrc : a.symm (z, 0, 0) ∈ a.source := a.map_target htgt
    have hm := hmodel (a.symm (z, 0, 0)) hsrc
    rw [a.right_inv htgt] at hm
    exact ⟨bc.injOn (hmaps hsrc) hb0_bc (by simpa [hbc0] using hm),
      mem_smoothLocus_of_nodeChart_fst_ne_zero P hmaps has_sm hb_sm hbs_sm hmodel hsrc
        (by rw [a.right_inv htgt]; exact hz0)⟩
  have hax2 : ∀ w ∈ Metric.closedBall (0 : ℂ) δ \ {0},
      P.F.proj (a.symm (0, w, 0)) = b₀ ∧
      a.symm (0, w, 0) ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
    intro w ⟨hw, hw0⟩
    have htgt : ((0 : ℂ), w, (0 : Fin d → ℂ)) ∈ a.target :=
      hδ_tgt ⟨Metric.mem_closedBall_self hδ.le, hw, Metric.mem_closedBall_self hδ.le⟩
    have hsrc : a.symm (0, w, 0) ∈ a.source := a.map_target htgt
    have hm := hmodel (a.symm (0, w, 0)) hsrc
    rw [a.right_inv htgt] at hm
    exact ⟨bc.injOn (hmaps hsrc) hb0_bc (by simpa [hbc0] using hm),
      mem_smoothLocus_of_nodeChart_snd_ne_zero P hmaps has_sm hb_sm hbs_sm hmodel hsrc
        (by rw [a.right_inv htgt]; exact hw0)⟩
  obtain ⟨u₁, u₂, hu12, hfib_u⟩ := (P.geom.norm b₀).two_lifts ⟨q, hq_proj⟩ hq_nsm
  set a₁ : (P.obj b₀).val.curve.N := (P.norm b₀).symm u₁
  set a₂ : (P.obj b₀).val.curve.N := (P.norm b₀).symm u₂
  have ha12 : a₁ ≠ a₂ := fun heq => hu12 ((P.norm b₀).symm.injective heq)
  have hfib_a : ∀ x : (P.obj b₀).val.curve.N,
      (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val = q ↔ x = a₁ ∨ x = a₂ := by
    intro x
    have h1 : (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val = q ↔
        (P.geom.norm b₀).ν (P.norm b₀ x) = ⟨q, hq_proj⟩ := by
      rw [← P.descent b₀ x, Subtype.ext_iff]
    rw [h1, hfib_u]
    constructor
    · rintro (h | h)
      · left; exact (P.norm b₀).injective (h.trans ((P.norm b₀).apply_symm_apply u₁).symm)
      · right; exact (P.norm b₀).injective (h.trans ((P.norm b₀).apply_symm_apply u₂).symm)
    · rintro (rfl | rfl)
      · left; exact (P.norm b₀).apply_symm_apply u₁
      · right; exact (P.norm b₀).apply_symm_apply u₂
  -- Define non-dependent lifts `ℓ₁, ℓ₂ : ℂ → N₀` on `ball 0 δ \ {0}`.
  classical
  let liftTot : P.T → (P.obj b₀).val.curve.N := fun y =>
    if hy : P.F.proj y = b₀ then
      Classical.choose ((P.obj b₀).val.curve.ν_surjective ((P.realise b₀).symm ⟨y, hy⟩))
    else a₁
  have hliftTot_spec : ∀ {y : P.T} (hy : P.F.proj y = b₀),
      P.realise b₀ ((P.obj b₀).val.curve.ν (liftTot y)) = ⟨y, hy⟩ := by
    intro y hy
    simp only [liftTot, dif_pos hy]
    rw [Classical.choose_spec ((P.obj b₀).val.curve.ν_surjective ((P.realise b₀).symm ⟨y, hy⟩))]
    exact (P.realise b₀).apply_symm_apply ⟨y, hy⟩
  let ℓ₁ : ℂ → (P.obj b₀).val.curve.N := fun z => liftTot (a.symm (z, 0, 0))
  let ℓ₂ : ℂ → (P.obj b₀).val.curve.N := fun w => liftTot (a.symm (0, w, 0))
  have hcont_axis : ∀ (c_ax : ℂ → P.T),
      ContinuousOn c_ax (Metric.ball (0 : ℂ) δ \ {0}) →
      (∀ u ∈ Metric.ball (0 : ℂ) δ \ {0}, P.F.proj (c_ax u) = b₀ ∧
        c_ax u ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)) →
      ContinuousOn (liftTot ∘ c_ax) (Metric.ball (0 : ℂ) δ \ {0}) := by
    intro c_ax hc_cont hc_prop z hz
    refine (continuousAt_iff_ultrafilter.2 fun F hF => ?_).continuousWithinAt
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.ultrafilter_le_nhds (F.map (liftTot ∘ c_ax)) (by simp)
    have h1 : Tendsto (fun u => (P.realise b₀ ((P.obj b₀).val.curve.ν (liftTot (c_ax u)))).val) F
        (𝓝 (P.realise b₀ ((P.obj b₀).val.curve.ν x₀)).val) :=
      (continuous_subtype_val.comp ((P.realise b₀).continuous.comp
        (P.obj b₀).val.curve.isQuotientMap.continuous)).continuousAt.tendsto.mono_left hx₀
    have hU : Metric.ball (0 : ℂ) δ \ {0} ∈ F :=
      hF ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
    have h2 : Tendsto (fun u => (P.realise b₀ ((P.obj b₀).val.curve.ν (liftTot (c_ax u)))).val) F
        (𝓝 (c_ax z)) := by
      have hc_at : ContinuousAt c_ax z :=
        hc_cont.continuousAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
      refine (hc_at.tendsto.mono_left hF).congr' ?_
      filter_upwards [hU] with u hu
      exact (congrArg Subtype.val (hliftTot_spec (hc_prop u hu).1)).symm
    have hEq_val : (P.realise b₀ ((P.obj b₀).val.curve.ν x₀)).val = c_ax z :=
      tendsto_nhds_unique h1 h2
    have hEq_x : x₀ = liftTot (c_ax z) := by
      have hℓz := congrArg Subtype.val (hliftTot_spec (hc_prop z hz).1)
      have hνeq : (P.geom.norm b₀).ν (P.norm b₀ x₀) = (P.geom.norm b₀).ν (P.norm b₀ (liftTot (c_ax z))) := by
        rw [← P.descent, ← P.descent]; exact Subtype.ext (hEq_val.trans hℓz.symm)
      have hsm' : ((P.geom.norm b₀).ν (P.norm b₀ x₀)).val ∈
          P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
        rw [← P.descent, hEq_val]; exact (hc_prop z hz).2
      exact (P.norm b₀).injective ((P.geom.norm b₀).unique_lift _ _ hsm' hνeq)
    change ↑(Ultrafilter.map (liftTot ∘ c_ax) F) ≤ 𝓝 (liftTot (c_ax z))
    rw [← hEq_x]
    exact hx₀
  have hℓ₁_cont : ContinuousOn ℓ₁ (Metric.ball (0 : ℂ) δ \ {0}) :=
    hcont_axis (fun z => a.symm (z, 0, 0))
      (a.continuousOn_symm.comp (continuous_id.prod_mk continuous_const).continuousOn
        fun z hz => hδ_tgt ⟨Metric.ball_subset_closedBall hz.1, Metric.mem_closedBall_self hδ.le,
          Metric.mem_closedBall_self hδ.le⟩)
      (fun z hz => hax1 z ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩)
  have hℓ₂_cont : ContinuousOn ℓ₂ (Metric.ball (0 : ℂ) δ \ {0}) :=
    hcont_axis (fun w => a.symm (0, w, 0))
      (a.continuousOn_symm.comp (continuous_const.prod_mk (continuous_id.prod_mk continuous_const)).continuousOn
        fun w hw => hδ_tgt ⟨Metric.mem_closedBall_self hδ.le, Metric.ball_subset_closedBall hw.1,
          Metric.mem_closedBall_self hδ.le⟩)
      (fun w hw => hax2 w ⟨Metric.ball_subset_closedBall hw.1, hw.2⟩)
  -- Helper: any open cover `W₁ ∪ W₂ ⊇ {a₁, a₂}` captures `ℓᵢ` near `0`!
  have hcapture : ∀ (W₁ W₂ : Set (P.obj b₀).val.curve.N), IsOpen W₁ → IsOpen W₂ →
      a₁ ∈ W₁ → a₂ ∈ W₂ →
      ∃ r₀ ∈ Set.Ioo (0 : ℝ) δ,
        (∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {0}, ℓ₁ z ∈ W₁ ∪ W₂) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) r₀ \ {0}, ℓ₂ w ∈ W₁ ∪ W₂) := by
    intro W₁ W₂ hW₁ hW₂ ha₁W ha₂W
    let K : Set P.T := (fun x : (P.obj b₀).val.curve.N =>
      (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val) '' (W₁ ∪ W₂)ᶜ
    have hK_closed : IsClosed K :=
      (((hW₁.union hW₂).isClosed_compl.isCompact).image
        (continuous_subtype_val.comp ((P.realise b₀).continuous.comp
          (P.obj b₀).val.curve.isQuotientMap.continuous))).isClosed
    have hqK : q ∉ K := by
      rintro ⟨x, hx, hxq⟩
      rcases (hfib_a x).1 hxq with rfl | rfl
      · exact hx (Or.inl ha₁W)
      · exact hx (Or.inr ha₂W)
    have h0_tgt : ((0 : ℂ), (0 : ℂ), (0 : Fin d → ℂ)) ∈ a.target :=
      hδ_tgt ⟨Metric.mem_closedBall_self hδ.le, Metric.mem_closedBall_self hδ.le,
        Metric.mem_closedBall_self hδ.le⟩
    have ha0 : a.symm ((0 : ℂ), (0 : ℂ), (0 : Fin d → ℂ)) = q := by
      have hz0 : ((0 : ℂ), (0 : ℂ), (0 : Fin d → ℂ)) = (0 : ℂ × ℂ × (Fin d → ℂ)) := rfl
      rw [hz0, ← haq, a.left_inv hq_src]
    have h1_cont : ContinuousAt (fun z : ℂ => a.symm (z, (0 : ℂ), (0 : Fin d → ℂ))) 0 :=
      ContinuousAt.comp (g := a.symm) (f := fun z : ℂ => (z, (0 : ℂ), (0 : Fin d → ℂ)))
        (a.continuousOn_symm.continuousAt (a.open_target.mem_nhds h0_tgt))
        (continuous_id.prod_mk continuous_const).continuousAt
    have h2_cont : ContinuousAt (fun w : ℂ => a.symm ((0 : ℂ), w, (0 : Fin d → ℂ))) 0 :=
      ContinuousAt.comp (g := a.symm) (f := fun w : ℂ => ((0 : ℂ), w, (0 : Fin d → ℂ)))
        (a.continuousOn_symm.continuousAt (a.open_target.mem_nhds h0_tgt))
        (continuous_const.prod_mk (continuous_id.prod_mk continuous_const)).continuousAt
    have hmem : {z : ℂ | z ∈ Metric.ball (0 : ℂ) δ ∧ a.symm (z, 0, 0) ∈ Kᶜ ∧ a.symm (0, z, 0) ∈ Kᶜ} ∈ 𝓝 (0 : ℂ) :=
      Filter.inter_mem (Metric.ball_mem_nhds 0 hδ)
        (Filter.inter_mem
          (h1_cont.preimage_mem_nhds (hK_closed.isOpen_compl.mem_nhds (by change a.symm (0, 0, 0) ∉ K; rw [ha0]; exact hqK)))
          (h2_cont.preimage_mem_nhds (hK_closed.isOpen_compl.mem_nhds (by change a.symm (0, 0, 0) ∉ K; rw [ha0]; exact hqK))))
    obtain ⟨r₀, hr₀, hr₀sub⟩ := Metric.mem_nhds_iff.1 hmem
    refine ⟨min r₀ (δ / 2), ⟨by positivity, by linarith [min_le_right r₀ (δ / 2)]⟩, ?_, ?_⟩
    · intro z ⟨hzb, hz0⟩
      have hzr : z ∈ Metric.ball (0 : ℂ) r₀ := Metric.ball_subset_ball (min_le_left _ _) hzb
      have hzcl : z ∈ Metric.closedBall (0 : ℂ) δ \ {0} :=
        ⟨Metric.ball_subset_closedBall (hr₀sub hzr).1, hz0⟩
      by_contra hnot
      exact (hr₀sub hzr).2.1 ⟨ℓ₁ z, hnot, congrArg Subtype.val (hliftTot_spec (hax1 z hzcl).1)⟩
    · intro w ⟨hwb, hw0⟩
      have hwr : w ∈ Metric.ball (0 : ℂ) r₀ := Metric.ball_subset_ball (min_le_left _ _) hwb
      have hwcl : w ∈ Metric.closedBall (0 : ℂ) δ \ {0} :=
        ⟨Metric.ball_subset_closedBall (hr₀sub hwr).1, hw0⟩
      by_contra hnot
      exact (hr₀sub hwr).2.2 ⟨ℓ₂ w, hnot, congrArg Subtype.val (hliftTot_spec (hax2 w hwcl).1)⟩
  -- Each `ℓᵢ` converges to either `a₁` or `a₂` along `𝓝[≠] 0`.
  have hlim_dich : ∀ (ℓ : ℂ → (P.obj b₀).val.curve.N),
      ContinuousOn ℓ (Metric.ball (0 : ℂ) δ \ {0}) →
      (∀ (W₁ W₂ : Set (P.obj b₀).val.curve.N), IsOpen W₁ → IsOpen W₂ → a₁ ∈ W₁ → a₂ ∈ W₂ →
        ∃ r₀ ∈ Set.Ioo (0 : ℝ) δ, ∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {0}, ℓ z ∈ W₁ ∪ W₂) →
      Tendsto ℓ (𝓝[≠] (0 : ℂ)) (𝓝 a₁) ∨ Tendsto ℓ (𝓝[≠] (0 : ℂ)) (𝓝 a₂) := by
    intro ℓ hℓ_cont hcap
    obtain ⟨W₁, W₂, hW₁, hW₂, ha₁W, ha₂W, hWdisj⟩ := t2_separation ha12
    obtain ⟨r₀, ⟨hr₀, hr₀δ⟩, hr₀sub⟩ := hcap W₁ W₂ hW₁ hW₂ ha₁W ha₂W
    have hconn : IsConnected (ℓ '' (Metric.ball (0 : ℂ) r₀ \ {0})) :=
      (isConnected_puncturedBall hr₀).image ℓ
        (hℓ_cont.mono fun z hz => ⟨Metric.ball_subset_ball hr₀δ.le hz.1, hz.2⟩)
    rcases hconn.isPreconnected.subset_or_subset hW₁ hW₂ hWdisj
        (by rintro _ ⟨z, hz, rfl⟩; exact hr₀sub z hz) with h1 | h2
    · left
      rw [_root_.tendsto_nhds]
      intro V hVo ha₁V
      obtain ⟨r₁, ⟨hr₁, _⟩, hr₁sub⟩ := hcap (W₁ ∩ V) W₂ (hW₁.inter hVo) hW₂ ⟨ha₁W, ha₁V⟩ ha₂W
      change ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℓ z ∈ V
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun z hz hz0 => ?_⟩
      have hzin1 : ℓ z ∈ W₁ := h1 ⟨z, ⟨Metric.mem_ball.2 (lt_of_lt_of_le hz (min_le_left _ _)), hz0⟩, rfl⟩
      have hzin2 := hr₁sub z ⟨Metric.mem_ball.2 (lt_of_lt_of_le hz (min_le_right _ _)), hz0⟩
      rcases hzin2 with hWV | hW2'
      · exact hWV.2
      · exact absurd hW2' (Set.disjoint_left.1 hWdisj hzin1)
    · right
      rw [_root_.tendsto_nhds]
      intro V hVo ha₂V
      obtain ⟨r₁, ⟨hr₁, _⟩, hr₁sub⟩ := hcap W₁ (W₂ ∩ V) hW₁ (hW₂.inter hVo) ha₁W ⟨ha₂W, ha₂V⟩
      change ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℓ z ∈ V
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun z hz hz0 => ?_⟩
      have hzin2 : ℓ z ∈ W₂ := h2 ⟨z, ⟨Metric.mem_ball.2 (lt_of_lt_of_le hz (min_le_left _ _)), hz0⟩, rfl⟩
      have hzin1 := hr₁sub z ⟨Metric.mem_ball.2 (lt_of_lt_of_le hz (min_le_right _ _)), hz0⟩
      rcases hzin1 with hW1' | hWV
      · exact absurd hzin2 (Set.disjoint_left.1 hWdisj hW1')
      · exact hWV.2
  have hℓ₁_lim := hlim_dich ℓ₁ hℓ₁_cont (fun W₁ W₂ h1 h2 h3 h4 =>
    let ⟨r₀, hr₀, h, _⟩ := hcapture W₁ W₂ h1 h2 h3 h4; ⟨r₀, hr₀, h⟩)
  have hℓ₂_lim := hlim_dich ℓ₂ hℓ₂_cont (fun W₁ W₂ h1 h2 h3 h4 =>
    let ⟨r₀, hr₀, _, h⟩ := hcapture W₁ W₂ h1 h2 h3 h4; ⟨r₀, hr₀, h⟩)
  -- `ℓ₁` and `ℓ₂` cannot converge to the SAME branch point!
  have hnot_same : ∀ (c d_pt : (P.obj b₀).val.curve.N), c ≠ d_pt →
      (∀ x, (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val = q ↔ x = c ∨ x = d_pt) →
      ¬ (Tendsto ℓ₁ (𝓝[≠] (0 : ℂ)) (𝓝 c) ∧ Tendsto ℓ₂ (𝓝[≠] (0 : ℂ)) (𝓝 c)) := by
    intro c d_pt hcd hfib_cd ⟨h1, h2⟩
    obtain ⟨W₁, W₂, hW₁, hW₂, hcW, hdW, hWdisj⟩ := t2_separation hcd
    have hev1 := h1.eventually (hW₁.mem_nhds hcW)
    have hev2 := h2.eventually (hW₁.mem_nhds hcW)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1 hev2
    obtain ⟨r₁, hr₁, hr₁p⟩ := hev1
    obtain ⟨r₂, hr₂, hr₂p⟩ := hev2
    set r₀ : ℝ := min (min r₁ r₂) (δ / 2)
    have hr₀ : 0 < r₀ := by positivity
    let O_q : Set P.T := a.source ∩ a ⁻¹' (Metric.ball (0 : ℂ) r₀ ×ˢ Metric.ball (0 : ℂ) r₀ ×ˢ
      Metric.ball (0 : Fin d → ℂ) δ)
    have hOq_open : IsOpen O_q := a.continuousOn_toFun.isOpen_inter_preimage a.open_source
      (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball))
    have hq_Oq : q ∈ O_q := ⟨hq_src, by simp [haq, Metric.mem_ball_self hr₀, Metric.mem_ball_self hδ]⟩
    have hcont_d : ContinuousAt (fun x : (P.obj b₀).val.curve.N =>
        (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val) d_pt :=
      (continuous_subtype_val.comp ((P.realise b₀).continuous.comp
        (P.obj b₀).val.curve.isQuotientMap.continuous)).continuousAt
    have hd_q : (P.realise b₀ ((P.obj b₀).val.curve.ν d_pt)).val = q := (hfib_cd d_pt).2 (Or.inr rfl)
    have hnhds_d : {x : (P.obj b₀).val.curve.N | x ∈ W₂ ∧
        (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val ∈ O_q} ∈ 𝓝 d_pt :=
      Filter.inter_mem (hW₂.mem_nhds hdW) (hcont_d.preimage_mem_nhds (hOq_open.mem_nhds (hd_q.symm ▸ hq_Oq)))
    -- Pick a point `x ≠ d_pt` in this neighborhood using `chartAt ℂ d_pt`!
    let ed := chartAt ℂ d_pt
    have hds : d_pt ∈ ed.source := mem_chart_source ℂ d_pt
    have hdt : ed d_pt ∈ ed.target := ed.map_source hds
    have hnhds_d' : {x : (P.obj b₀).val.curve.N | x ∈ W₂ ∧
        (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val ∈ O_q} ∈ 𝓝 (ed.symm (ed d_pt)) := by
      rwa [ed.left_inv hds]
    have hmem_ed : {w : ℂ | w ∈ ed.target ∧ ed.symm w ∈ W₂ ∧
        (P.realise b₀ ((P.obj b₀).val.curve.ν (ed.symm w))).val ∈ O_q} ∈ 𝓝 (ed d_pt) :=
      Filter.inter_mem (ed.open_target.mem_nhds hdt)
        ((ed.continuousOn_symm.continuousAt (ed.open_target.mem_nhds hdt)).preimage_mem_nhds hnhds_d')
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 hmem_ed
    have hρ2 : (0 : ℝ) < ρ / 2 := by positivity
    set w' : ℂ := ed d_pt + ((ρ / 2 : ℝ) : ℂ)
    have hw'_mem : w' ∈ Metric.ball (ed d_pt) ρ := by
      simp only [Metric.mem_ball, dist_eq_norm, w', add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hρ2]
      linarith
    set x : (P.obj b₀).val.curve.N := ed.symm w'
    have hxW₂ : x ∈ W₂ := (hρsub hw'_mem).2.1
    have hxOq : (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val ∈ O_q := (hρsub hw'_mem).2.2
    have hxd : x ≠ d_pt := by
      intro heq
      have : w' = ed d_pt := by
        have := congrArg ed heq
        rwa [ed.right_inv (hρsub hw'_mem).1] at this
      have : ((ρ / 2 : ℝ) : ℂ) = 0 := by simpa [w'] using sub_eq_zero.2 this
      have : ρ / 2 = 0 := Complex.ofReal_eq_zero.1 this
      linarith
    have hxc : x ≠ c := fun heq => Set.disjoint_left.1 hWdisj (heq ▸ hcW) hxW₂
    set y : P.T := (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val
    have hy_neq : y ≠ q := fun h => by
      rcases (hfib_cd x).1 h with hxc' | hxd'
      · exact hxc hxc'
      · exact hxd hxd'
    have hy_proj : P.F.proj y = b₀ := (P.realise b₀ _).property
    have hm := hmodel y hxOq.1
    rw [hy_proj, hbc0] at hm
    rcases Prod.mk.inj hm.symm with ⟨hmul, hu0⟩
    have hzw : (a y).1 = 0 ∨ (a y).2.1 = 0 := mul_eq_zero.1 hmul
    rcases hzw with hz0 | hw0
    · have hw_ne : (a y).2.1 ≠ 0 := by
        intro h20
        apply hy_neq
        have hay0 : a y = 0 := Prod.ext hz0 (Prod.ext h20 hu0)
        exact a.injOn hxOq.1 hq_src (hay0.trans haq.symm)
      have hwr₀ : (a y).2.1 ∈ Metric.ball (0 : ℂ) r₀ := hxOq.2.2.1
      have hwr₂ : (a y).2.1 ∈ Metric.ball (0 : ℂ) r₂ :=
        Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hwr₀
      have hw_cl : (a y).2.1 ∈ Metric.closedBall (0 : ℂ) δ \ {0} :=
        ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball
          ((min_le_right _ _).trans (by linarith)) hwr₀), hw_ne⟩
      have hyeq : a.symm (0, (a y).2.1, 0) = y := by
        have : ((0 : ℂ), (a y).2.1, (0 : Fin d → ℂ)) = a y :=
          Prod.ext hz0.symm (Prod.ext rfl hu0.symm)
        rw [this, a.left_inv hxOq.1]
      have hx_eq : x = ℓ₂ (a y).2.1 := by
        have hνeq : (P.geom.norm b₀).ν (P.norm b₀ x) = (P.geom.norm b₀).ν (P.norm b₀ (ℓ₂ (a y).2.1)) := by
          rw [← P.descent, ← P.descent]
          apply Subtype.ext
          change y = (P.realise b₀ ((P.obj b₀).val.curve.ν (liftTot (a.symm (0, (a y).2.1, 0))))).val
          have hsp := congrArg Subtype.val (hliftTot_spec (hax2 _ hw_cl).1)
          rw [hsp]
          exact hyeq.symm
        have hsm' : ((P.geom.norm b₀).ν (P.norm b₀ x)).val ∈
            P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
          rw [← P.descent]
          change y ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)
          rw [← hyeq]
          exact (hax2 _ hw_cl).2
        exact (P.norm b₀).injective ((P.geom.norm b₀).unique_lift _ _ hsm' hνeq)
      exact Set.disjoint_left.1 hWdisj (hx_eq ▸ hr₂p (Metric.mem_ball.1 hwr₂) hw_ne) hxW₂
    · have hz_ne : (a y).1 ≠ 0 := by
        intro h10
        apply hy_neq
        have hay0 : a y = 0 := Prod.ext h10 (Prod.ext hw0 hu0)
        exact a.injOn hxOq.1 hq_src (hay0.trans haq.symm)
      have hzr₀ : (a y).1 ∈ Metric.ball (0 : ℂ) r₀ := hxOq.2.1
      have hzr₁ : (a y).1 ∈ Metric.ball (0 : ℂ) r₁ :=
        Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hzr₀
      have hz_cl : (a y).1 ∈ Metric.closedBall (0 : ℂ) δ \ {0} :=
        ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball
          ((min_le_right _ _).trans (by linarith)) hzr₀), hz_ne⟩
      have hyeq : a.symm ((a y).1, 0, 0) = y := by
        have : ((a y).1, (0 : ℂ), (0 : Fin d → ℂ)) = a y :=
          Prod.ext rfl (Prod.ext hw0.symm hu0.symm)
        rw [this, a.left_inv hxOq.1]
      have hx_eq : x = ℓ₁ (a y).1 := by
        have hνeq : (P.geom.norm b₀).ν (P.norm b₀ x) = (P.geom.norm b₀).ν (P.norm b₀ (ℓ₁ (a y).1)) := by
          rw [← P.descent, ← P.descent]
          apply Subtype.ext
          change y = (P.realise b₀ ((P.obj b₀).val.curve.ν (liftTot (a.symm ((a y).1, 0, 0))))).val
          have hsp := congrArg Subtype.val (hliftTot_spec (hax1 _ hz_cl).1)
          rw [hsp]
          exact hyeq.symm
        have hsm' : ((P.geom.norm b₀).ν (P.norm b₀ x)).val ∈
            P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
          rw [← P.descent]
          change y ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)
          rw [← hyeq]
          exact (hax1 _ hz_cl).2
        exact (P.norm b₀).injective ((P.geom.norm b₀).unique_lift _ _ hsm' hνeq)
      exact Set.disjoint_left.1 hWdisj (hx_eq ▸ hr₁p (Metric.mem_ball.1 hzr₁) hz_ne) hxW₂
  -- Assemble `(b₁, b₂)` depending on which branch `ℓ₁` approaches!
  have hpair : ∃ b₁ b₂ : (P.obj b₀).val.curve.N,
      b₁ ≠ b₂ ∧
      (∀ x : (P.obj b₀).val.curve.N,
        (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val = q ↔ x = b₁ ∨ x = b₂) ∧
      Tendsto ℓ₁ (𝓝[≠] (0 : ℂ)) (𝓝 b₁) ∧ Tendsto ℓ₂ (𝓝[≠] (0 : ℂ)) (𝓝 b₂) := by
    rcases hℓ₁_lim with h11 | h12 <;> rcases hℓ₂_lim with h21 | h22
    · exact absurd ⟨h11, h21⟩ (hnot_same a₁ a₂ ha12 hfib_a)
    · exact ⟨a₁, a₂, ha12, hfib_a, h11, h22⟩
    · exact ⟨a₂, a₁, ha12.symm, fun x => (hfib_a x).trans or_comm, h12, h21⟩
    · exact absurd ⟨h12, h22⟩ (hnot_same a₂ a₁ ha12.symm fun x => (hfib_a x).trans or_comm)
  obtain ⟨b₁, b₂, hb12, hfib_b, hlim1, hlim2⟩ := hpair
  refine ⟨b₁, b₂, hb12, hfib_b, hax1, hax2, fun g hg f_sm hagree {η} hη => ?_⟩
  have hst1 : Tendsto (fun z => ‖stSphere (g (ℓ₁ z)) - stSphere (g b₁)‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h1 := (continuous_stSphere.comp hg).continuousAt.tendsto.comp hlim1
    have h2 : Tendsto (fun z => ‖stSphere (g (ℓ₁ z)) - stSphere (g b₁)‖) (𝓝[≠] (0 : ℂ))
        (𝓝 ‖stSphere (g b₁) - stSphere (g b₁)‖) := (h1.sub tendsto_const_nhds).norm
    rw [sub_self, norm_zero] at h2
    exact h2
  have hst2 : Tendsto (fun w => ‖stSphere (g (ℓ₂ w)) - stSphere (g b₂)‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h1 := (continuous_stSphere.comp hg).continuousAt.tendsto.comp hlim2
    have h2 : Tendsto (fun w => ‖stSphere (g (ℓ₂ w)) - stSphere (g b₂)‖) (𝓝[≠] (0 : ℂ))
        (𝓝 ‖stSphere (g b₂) - stSphere (g b₂)‖) := (h1.sub tendsto_const_nhds).norm
    rw [sub_self, norm_zero] at h2
    exact h2
  have hev1 := hst1.eventually (gt_mem_nhds hη)
  have hev2 := hst2.eventually (gt_mem_nhds hη)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1 hev2
  obtain ⟨r₁, hr₁, hr₁p⟩ := hev1
  obtain ⟨r₂, hr₂, hr₂p⟩ := hev2
  set r : ℝ := min (min r₁ r₂ / 2) (δ / 2)
  have hr_def : r = min (min r₁ r₂ / 2) (δ / 2) := rfl
  refine ⟨r, ⟨by positivity, by linarith [min_le_right (min r₁ r₂ / 2) (δ / 2), hr_def]⟩, ?_, ?_⟩
  · intro z ⟨hzcl, hz0⟩ hzp
    have hzr₁ : dist z 0 < r₁ := by
      simp only [Metric.mem_closedBall, dist_zero_right] at hzcl
      rw [dist_zero_right]
      linarith [min_le_left (min r₁ r₂ / 2) (δ / 2), min_le_left r₁ r₂, hr_def]
    have hzδ : z ∈ Metric.closedBall (0 : ℂ) δ \ {0} :=
      ⟨Metric.closedBall_subset_closedBall (by linarith [min_le_right (min r₁ r₂ / 2) (δ / 2), hr_def]) hzcl, hz0⟩
    have hnb : ℓ₁ z ∉ (P.obj b₀).val.curve.branchPoints := by
      rw [← mem_smoothLocus_iff_not_mem_branchPoints P b₀ (ℓ₁ z)]
      have hspec := congrArg Subtype.val (hliftTot_spec (hax1 z hzδ).1)
      change (P.realise b₀ ((P.obj b₀).val.curve.ν (liftTot (a.symm (z, 0, 0))))).val ∈ _
      rw [hspec]
      exact (hax1 z hzδ).2
    have hgeq : g (ℓ₁ z) = f_sm ⟨a.symm (z, 0, 0), hzp⟩ := by
      rw [hagree (ℓ₁ z) hnb]
      congr 1
      exact Subtype.ext (congrArg Subtype.val (hliftTot_spec (hax1 z hzδ).1))
    rw [← hgeq]
    exact hr₁p hzr₁ hz0
  · intro w ⟨hwcl, hw0⟩ hwp
    have hwr₂ : dist w 0 < r₂ := by
      simp only [Metric.mem_closedBall, dist_zero_right] at hwcl
      rw [dist_zero_right]
      linarith [min_le_left (min r₁ r₂ / 2) (δ / 2), min_le_right r₁ r₂, hr_def]
    have hwδ : w ∈ Metric.closedBall (0 : ℂ) δ \ {0} :=
      ⟨Metric.closedBall_subset_closedBall (by linarith [min_le_right (min r₁ r₂ / 2) (δ / 2), hr_def]) hwcl, hw0⟩
    have hnb : ℓ₂ w ∉ (P.obj b₀).val.curve.branchPoints := by
      rw [← mem_smoothLocus_iff_not_mem_branchPoints P b₀ (ℓ₂ w)]
      have hspec := congrArg Subtype.val (hliftTot_spec (hax2 w hwδ).1)
      change (P.realise b₀ ((P.obj b₀).val.curve.ν (liftTot (a.symm (0, w, 0))))).val ∈ _
      rw [hspec]
      exact (hax2 w hwδ).2
    have hgeq : g (ℓ₂ w) = f_sm ⟨a.symm (0, w, 0), hwp⟩ := by
      rw [hagree (ℓ₂ w) hnb]
      congr 1
      exact Subtype.ext (congrArg Subtype.val (hliftTot_spec (hax2 w hwδ).1))
    rw [← hgeq]
    exact hr₂p hwr₂ hw0

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node
