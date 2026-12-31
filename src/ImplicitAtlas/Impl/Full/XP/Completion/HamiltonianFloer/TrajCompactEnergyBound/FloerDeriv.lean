import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity

/-!
# Chain rule and continuity of Hamiltonian derivatives along main cylinders

Proves the chain rule `d/ds H(ℓ_i(s), u_i(t, s), t/2π) = ∂_p H(ℓ'_i(s)) + d_X H(∂_s u_i)` and
continuity of both summands on `ℝ × ℝ`, together with nonnegativity of `floerEnergyDensity` and
the sup-norm bound `‖velocity‖ ≤ morseVelocityNorm`.
-/

set_option synthInstance.maxHeartbeats 300000
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1200000

noncomputable section

open scoped Classical Manifold ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerDeriv

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- Spatial Hamiltonian differential `d_X H(∂_s u)` at `(t, s)`. -/
def dHAlongCyl (a : FloerTrajectory σ γm γp k) (i : Fin k) (q : ℝ × ℝ) : ℝ :=
  @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
    (fun y => σ.hamiltonian (a.line.line i q.2) y ((q.1 / (2 * Real.pi) : ℝ) : AN.FloerTime))
    (mainCylR a i q)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => mainCylR a i (q.1, s')) q.2 (1 : ℝ)))

/-- Simplex-parameter Hamiltonian derivative `∂_p H(ℓ'(s))` at `(t, s)`. -/
def dpHAlongCyl (F : (Fin n → ℝ) × X × ℝ → ℝ)
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (q : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ (fun p : Fin n → ℝ => F (p, mainCylR a i q, q.1 / (2 * Real.pi)))
    (AN.floerSimplex n) (a.line.line i q.2).val
    (AN.FloerSimplex.velocity (a.line.line i q.2).val)

omit [FiniteDimensional ℝ E] in
theorem norm_velocity_le_morseVelocityNorm (a : FloerTrajectory σ γm γp k) (i : Fin k) (s : ℝ) :
    ‖AN.FloerSimplex.velocity (a.line.line i s).val‖ ≤ morseVelocityNorm (a.line.line i) s := by
  rw [pi_norm_le_iff_of_nonneg (morseVelocityNorm_nonneg a.line i s)]
  intro j
  have hnn : ∀ l : Fin n, 0 ≤ AN.FloerSimplex.velocity (a.line.line i s).val l := fun l => by
    unfold AN.FloerSimplex.velocity
    have hb := (a.line.line i s).property.2 l
    exact mul_nonneg Real.pi_pos.le
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hb.1)
        (by nlinarith [Real.pi_pos, hb.2]))
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn j)]
  exact Finset.single_le_sum (fun l _ => hnn l) (Finset.mem_univ j)

omit [FiniteDimensional ℝ E] in
theorem floerEnergyDensity_nonneg (a : FloerTrajectory σ γm γp k) (i : Fin k) (t s : ℝ) :
    0 ≤ AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) t s := by
  unfold AN.floerEnergyDensity
  have hnn : ∀ v : TangentSpace 𝓘(ℝ, E) (mainCylR a i (t, s)),
      0 ≤ M.symp.omega (mainCylR a i (t, s)) v
        ((σ.almostComplex (a.line.line i s)).endo (mainCylR a i (t, s)) v) := fun v => by
    by_cases hv : v = 0
    · subst hv; simp
    · exact (σ.tame (a.line.line i s) (mainCylR a i (t, s)) v hv).le
  exact div_nonneg (add_nonneg (hnn _) (hnn _)) (by norm_num)

theorem mainCylR_smooth (a : FloerTrajectory σ γm γp k) (i : Fin k) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (mainCylR a i) := by
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × ℝ => (q.2 : ℂ) + (q.1 : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).contMDiff
  have heq : mainCylR a i = mainCylC a i ∘ (fun q : ℝ × ℝ => (q.2 : ℂ) + (q.1 : ℂ) * Complex.I) := by
    funext q; simp [mainCylR, mainCylC]
  rw [heq]; exact (mainCylC_smooth a i).comp hg

omit [FiniteDimensional ℝ E] in
private theorem chart_ham_contDiffOn [IsManifold 𝓘(ℝ, E) ∞ X]
    {F : (Fin n → ℝ) × X × ℝ → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ F
      (AN.floerSimplex n ×ˢ Set.univ)) (x₀ : X) :
    ContDiffOn ℝ 2 (fun u : (Fin n → ℝ) × E × ℝ => F (u.1, (chartAt E x₀).symm u.2.1, u.2.2))
      (AN.floerSimplex n ×ˢ ((chartAt E x₀).target ×ˢ Set.univ)) := by
  let e := chartAt E x₀
  let S : Set ((Fin n → ℝ) × E × ℝ) := AN.floerSimplex n ×ˢ (e.target ×ˢ Set.univ)
  have hsub : MapsTo (fun u : (Fin n → ℝ) × E × ℝ => (u.1, e.symm u.2.1, u.2.2)) S
      (AN.floerSimplex n ×ˢ Set.univ) := fun u hu => ⟨hu.1, Set.mem_univ _⟩
  have hmap : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × E × ℝ)
      (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) ∞
      (fun u : (Fin n → ℝ) × E × ℝ => (u.1, e.symm u.2.1, u.2.2)) S := by
    refine contDiffOn_fst.contMDiffOn.prod_mk ?_
    have h1 : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × E × ℝ) 𝓘(ℝ, E) ∞
        (fun u : (Fin n → ℝ) × E × ℝ => e.symm u.2.1) S :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀)).comp
        (contDiffOn_fst.comp contDiffOn_snd (fun _ hu => hu.2)).contMDiffOn (fun _ hu => hu.2.1)
    exact h1.prod_mk (contDiffOn_snd.comp contDiffOn_snd (fun _ hu => hu.2)).contMDiffOn
  exact contMDiffOn_iff_contDiffOn.mp
    ((hF.comp hmap hsub).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))

/-- Chain rule for `s ↦ H(ℓ_i(s), u_i(t, s), t / 2π)` along the `i`-th main cylinder. -/
theorem hasDerivAt_hamiltonian_along_cyl
    {F : (Fin n → ℝ) × X × ℝ → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ F
      (AN.floerSimplex n ×ˢ Set.univ))
    (hFeq : ∀ (p : AN.FloerSimplex n) (x : X) (τ : ℝ),
      F (p.val, x, τ) = σ.hamiltonian p x (τ : AN.FloerTime))
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (t s : ℝ) :
    HasDerivAt
      (fun s' : ℝ => σ.hamiltonian (a.line.line i s') (mainCylR a i (t, s'))
        ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
      (dpHAlongCyl F a i (t, s) + dHAlongCyl a i (t, s)) s := by
  haveI := M.symp.manifold
  let x₀ := mainCylR a i (t, s); let e := chartAt E x₀
  let S : Set ((Fin n → ℝ) × E × ℝ) := AN.floerSimplex n ×ˢ (e.target ×ˢ Set.univ)
  let φ : (Fin n → ℝ) × E × ℝ → ℝ := fun u => F (u.1, e.symm u.2.1, u.2.2)
  have hφ_cd : ContDiffOn ℝ 2 φ S := chart_ham_contDiffOn hF x₀
  let u₀ : (Fin n → ℝ) × E × ℝ := ((a.line.line i s).val, e x₀, t / (2 * Real.pi))
  have hu₀ : u₀ ∈ S := ⟨(a.line.line i s).property, e.map_source (mem_chart_source E x₀), trivial⟩
  let L := fderivWithin ℝ φ S u₀
  have hφ_hd : HasFDerivWithinAt φ L S u₀ :=
    (hφ_cd.differentiableOn (by norm_num) u₀ hu₀).hasFDerivWithinAt
  have hL_p : L (AN.FloerSimplex.velocity (a.line.line i s).val, 0, 0) =
      dpHAlongCyl F a i (t, s) := by
    let ins : (Fin n → ℝ) → (Fin n → ℝ) × E × ℝ := fun q => (q, e x₀, t / (2 * Real.pi))
    have hins : HasFDerivWithinAt ins
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (0 : (Fin n → ℝ) →L[ℝ] E × ℝ))
        (AN.floerSimplex n) (a.line.line i s).val :=
      (hasFDerivWithinAt_id _ _).prod (hasFDerivWithinAt_const _ _ _)
    have hmaps : MapsTo ins (AN.floerSimplex n) S :=
      fun q hq => ⟨hq, e.map_source (mem_chart_source E x₀), trivial⟩
    have hcomp := hφ_hd.comp (a.line.line i s).val hins hmaps
    have hfun : φ ∘ ins = fun q : Fin n → ℝ => F (q, x₀, t / (2 * Real.pi)) := by
      funext q; simp only [Function.comp_apply, φ, ins, e.left_inv (mem_chart_source E x₀)]
    rw [hfun] at hcomp
    have hfd := hcomp.fderivWithin (uniqueDiffOn_floerSimplex n _ (a.line.line i s).property)
    dsimp only [dpHAlongCyl, x₀]; rw [hfd]; rfl
  let us : ℝ → X := fun s' => mainCylR a i (t, s')
  have hus_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ us :=
    (mainCylR_smooth a i).comp (contDiff_const.prod contDiff_id).contMDiff
  have hus_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) us s := (hus_sm s).mdifferentiableAt (by simp)
  let w_s : E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) us s (1 : ℝ)
  have hL_x : L (0, w_s, 0) = dHAlongCyl a i (t, s) := by
    let ins : E → (Fin n → ℝ) × E × ℝ := fun y => ((a.line.line i s).val, y, t / (2 * Real.pi))
    let inE : E →L[ℝ] (Fin n → ℝ) × E × ℝ :=
      (0 : E →L[ℝ] Fin n → ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))
    have hins : HasFDerivWithinAt ins inE e.target (e x₀) :=
      (hasFDerivWithinAt_const _ _ _).prod
        ((hasFDerivWithinAt_id _ _).prod (hasFDerivWithinAt_const _ _ _))
    have hmaps : MapsTo ins e.target S := fun y hy => ⟨(a.line.line i s).property, hy, trivial⟩
    have hcomp_at : HasFDerivAt (φ ∘ ins) (L.comp inE) (e x₀) :=
      (hφ_hd.comp (e x₀) hins hmaps).hasFDerivAt
        (e.open_target.mem_nhds (e.map_source (mem_chart_source E x₀)))
    let fX : X → ℝ := fun y => σ.hamiltonian (a.line.line i s) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)
    have hfun_eq : (fun y => fX (e.symm y)) = φ ∘ ins := by
      funext y; exact (hFeq (a.line.line i s) (e.symm y) (t / (2 * Real.pi))).symm
    have hfX_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) fX x₀ := by
      have hsub : ContDiffOn ℝ 2 (φ ∘ ins) e.target :=
        hφ_cd.comp (contDiffOn_const.prod (contDiffOn_id.prod contDiffOn_const)) hmaps
      have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (φ ∘ ins) (e x₀) :=
        ((hsub.contDiffAt (e.open_target.mem_nhds (e.map_source (mem_chart_source E x₀)))).of_le
          (by norm_num)).contMDiffAt
      have hcomp_md := h1.comp x₀ ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := 1) (x := x₀)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source E x₀)))
      refine (hcomp_md.congr_of_eventuallyEq ?_).mdifferentiableAt le_rfl
      filter_upwards [e.open_source.mem_nhds (mem_chart_source E x₀)] with y hy
      simp only [Function.comp_apply, φ, ins, e.left_inv hy]
      exact (hFeq (a.line.line i s) y (t / (2 * Real.pi))).symm
    have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) fX x₀ = L.comp inE := by
      simp only [mfderiv, if_pos hfX_md, writtenInExtChartAt, extChartAt,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, fderivWithin_univ,
        chartAt_self_eq]
      change fderiv ℝ (fun y => fX (e.symm y)) (e x₀) = L.comp inE
      rw [hfun_eq, hcomp_at.fderiv]
    change L (0, w_s, 0) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) fX x₀ w_s; rw [hmf]; rfl
  have hus_hd : HasDerivAt (fun s' => e (us s')) w_s s := by
    have hd : DifferentiableAt ℝ (fun s' => e (us s')) s := by
      have h2 := hus_md.2
      simp only [DifferentiableWithinAtProp, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.preimage_univ, Set.range_id, Set.inter_univ, differentiableWithinAt_univ,
        chartAt_self_eq, PartialHomeomorph.refl_symm] at h2
      exact h2
    have hmf : fderiv ℝ (fun s' => e (us s')) s = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) us s := by
      simp only [mfderiv, if_pos hus_md, writtenInExtChartAt, extChartAt,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, fderivWithin_univ,
        chartAt_self_eq, PartialHomeomorph.refl_symm]
      rfl
    exact (hmf ▸ hd.hasFDerivAt).hasDerivAt
  have hp_hd : HasDerivAt (fun s' => (a.line.line i s').val)
      (AN.FloerSimplex.velocity (a.line.line i s).val) s :=
    hasDerivAt_pi.mpr (fun j => a.line.flow i s j)
  let γ : ℝ → (Fin n → ℝ) × E × ℝ := fun s' => ((a.line.line i s').val, e (us s'), t / (2 * Real.pi))
  have hγ_hd : HasDerivAt γ (AN.FloerSimplex.velocity (a.line.line i s).val, w_s, 0) s :=
    hp_hd.prod (hus_hd.prod (hasDerivAt_const s _))
  let V : Set ℝ := us ⁻¹' e.source
  have hV_open : IsOpen V := e.open_source.preimage hus_sm.continuous
  have hsV : s ∈ V := mem_chart_source E x₀
  have hmaps_γ : MapsTo γ V S :=
    fun s' hs' => ⟨(a.line.line i s').property, e.map_source hs', trivial⟩
  have hcomp_γ : HasDerivAt (φ ∘ γ)
      (L (AN.FloerSimplex.velocity (a.line.line i s).val, w_s, 0)) s := by
    have hfd := (hφ_hd.comp s hγ_hd.hasFDerivAt.hasFDerivWithinAt hmaps_γ).hasFDerivAt
      (hV_open.mem_nhds hsV)
    simpa using hfd.hasDerivAt
  have hL_split : L (AN.FloerSimplex.velocity (a.line.line i s).val, w_s, 0) =
      dpHAlongCyl F a i (t, s) + dHAlongCyl a i (t, s) := by
    have hadd : (AN.FloerSimplex.velocity (a.line.line i s).val, w_s, (0 : ℝ)) =
        (AN.FloerSimplex.velocity (a.line.line i s).val, 0, 0) + (0, w_s, 0) := by
      ext <;> simp
    rw [hadd, map_add, hL_p, hL_x]
  rw [hL_split] at hcomp_γ
  refine hcomp_γ.congr_of_eventuallyEq ?_
  filter_upwards [hV_open.mem_nhds hsV] with s' hs'
  simp only [Function.comp_apply, φ, γ, e.left_inv hs']
  exact (hFeq (a.line.line i s') (us s') (t / (2 * Real.pi))).symm

/-- Continuity of `dHAlongCyl` and `dpHAlongCyl` on `ℝ × ℝ`. -/
theorem continuous_dH_and_dpH
    {F : (Fin n → ℝ) × X × ℝ → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ F
      (AN.floerSimplex n ×ˢ Set.univ))
    (hFeq : ∀ (p : AN.FloerSimplex n) (x : X) (τ : ℝ),
      F (p.val, x, τ) = σ.hamiltonian p x (τ : AN.FloerTime))
    (a : FloerTrajectory σ γm γp k) (i : Fin k) :
    Continuous (dHAlongCyl a i) ∧ Continuous (dpHAlongCyl F a i) := by
  haveI := M.symp.manifold
  have hu_sm := mainCylR_smooth a i
  have hvel_cont : Continuous (fun s : ℝ => AN.FloerSimplex.velocity (a.line.line i s).val) :=
    continuous_pi fun j => continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul ((continuous_apply j).comp (a.line.smooth i).continuous)))
  have hboth : ∀ q₀ : ℝ × ℝ, ContinuousAt (dHAlongCyl a i) q₀ ∧ ContinuousAt (dpHAlongCyl F a i) q₀ := by
    intro q₀
    let x₀ := mainCylR a i q₀; let e := chartAt E x₀
    let S : Set ((Fin n → ℝ) × E × ℝ) := AN.floerSimplex n ×ˢ (e.target ×ˢ Set.univ)
    let φ : (Fin n → ℝ) × E × ℝ → ℝ := fun u => F (u.1, e.symm u.2.1, u.2.2)
    have hS_ud : UniqueDiffOn ℝ S :=
      (uniqueDiffOn_floerSimplex n).prod (e.open_target.uniqueDiffOn.prod uniqueDiffOn_univ)
    have hφ_cd : ContDiffOn ℝ 2 φ S := chart_ham_contDiffOn hF x₀
    have hφ_fd : ContinuousOn (fderivWithin ℝ φ S) S :=
      hφ_cd.continuousOn_fderivWithin hS_ud (by norm_num)
    let U : Set (ℝ × ℝ) := (mainCylR a i) ⁻¹' e.source
    have hU_open : IsOpen U := e.open_source.preimage hu_sm.continuous
    have hq₀U : q₀ ∈ U := mem_chart_source E x₀
    let emb : ℝ × ℝ → (Fin n → ℝ) × E × ℝ :=
      fun q => ((a.line.line i q.2).val, e (mainCylR a i q), q.1 / (2 * Real.pi))
    have hemb_maps : MapsTo emb U S := fun q hq =>
      ⟨(a.line.line i q.2).property, e.map_source hq, trivial⟩
    have hemb_cont : ContinuousOn emb U :=
      ((a.line.smooth i).continuous.comp continuous_snd).continuousOn.prod
        ((e.continuousOn.comp hu_sm.continuous.continuousOn (fun _ hq => hq)).prod
          ((continuous_fst.div_const _).continuousOn))
    have hL_cont : ContinuousAt (fun q => fderivWithin ℝ φ S (emb q)) q₀ :=
      ((hφ_fd (emb q₀) (hemb_maps hq₀U)).comp (hemb_cont q₀ hq₀U) hemb_maps).continuousAt
        (hU_open.mem_nhds hq₀U)
    have heu_cd : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => e (mainCylR a i q)) U := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun q => e (mainCylR a i q)) U :=
        (contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := x₀)).comp hu_sm.contMDiffOn (fun _ hq => hq)
      exact contMDiffOn_iff_contDiffOn.mp (h1.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
    have hws_cont : ContinuousAt
        (fun q : ℝ × ℝ => fderiv ℝ (fun r : ℝ × ℝ => e (mainCylR a i r)) q (0, 1)) q₀ := by
      have hfd := (heu_cd.continuousOn_fderivWithin hU_open.uniqueDiffOn (by norm_num) q₀ hq₀U).continuousAt
        (hU_open.mem_nhds hq₀U)
      have hfd' : ContinuousAt (fderiv ℝ (fun r : ℝ × ℝ => e (mainCylR a i r))) q₀ := by
        refine hfd.congr ?_
        filter_upwards [hU_open.mem_nhds hq₀U] with q hq
        exact fderivWithin_of_isOpen hU_open hq
      exact (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.continuousAt.comp hfd'
    constructor
    · have hc : ContinuousAt (fun q => fderivWithin ℝ φ S (emb q)
          (0, fderiv ℝ (fun r => e (mainCylR a i r)) q (0, 1), 0)) q₀ :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := (Fin n → ℝ) × E × ℝ) (F := ℝ)).continuous.continuousAt.comp
          (hL_cont.prod (continuousAt_const.prod (hws_cont.prod continuousAt_const)))
      refine hc.congr ?_
      filter_upwards [hU_open.mem_nhds hq₀U] with q hq
      have hφ_hd : HasFDerivWithinAt φ (fderivWithin ℝ φ S (emb q)) S (emb q) :=
        (hφ_cd.differentiableOn (by norm_num) (emb q) (hemb_maps hq)).hasFDerivWithinAt
      let ins : E → (Fin n → ℝ) × E × ℝ := fun y => ((a.line.line i q.2).val, y, q.1 / (2 * Real.pi))
      let inE : E →L[ℝ] (Fin n → ℝ) × E × ℝ :=
        (0 : E →L[ℝ] Fin n → ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))
      have hmaps_ins : MapsTo ins e.target S := fun y hy => ⟨(a.line.line i q.2).property, hy, trivial⟩
      have hcomp_at : HasFDerivAt (φ ∘ ins) ((fderivWithin ℝ φ S (emb q)).comp inE)
          (e (mainCylR a i q)) :=
        (hφ_hd.comp (e (mainCylR a i q))
          ((hasFDerivWithinAt_const _ _ _).prod ((hasFDerivWithinAt_id _ _).prod (hasFDerivWithinAt_const _ _ _)))
          hmaps_ins).hasFDerivAt (e.open_target.mem_nhds (e.map_source hq))
      let fX : X → ℝ := fun y => σ.hamiltonian (a.line.line i q.2) y ((q.1 / (2 * Real.pi) : ℝ) : AN.FloerTime)
      let gS : ℝ → X := fun s' => mainCylR a i (q.1, s')
      have hfX_eq : ∀ y ∈ e.target, fX (e.symm y) = (φ ∘ ins) y := fun y _ =>
        (hFeq (a.line.line i q.2) (e.symm y) (q.1 / (2 * Real.pi))).symm
      have hfX_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) fX (mainCylR a i q) := by
        have hsub : ContDiffOn ℝ 2 (φ ∘ ins) e.target :=
          hφ_cd.comp (contDiffOn_const.prod (contDiffOn_id.prod contDiffOn_const)) hmaps_ins
        have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (φ ∘ ins) (e (mainCylR a i q)) :=
          ((hsub.contDiffAt (e.open_target.mem_nhds (e.map_source hq))).of_le (by norm_num)).contMDiffAt
        have hcomp_md : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (fun y => (φ ∘ ins) (e y)) (mainCylR a i q) :=
          h1.comp (mainCylR a i q)
            ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := 1) (x := x₀)).contMDiffAt (e.open_source.mem_nhds hq))
        refine (hcomp_md.congr_of_eventuallyEq ?_).mdifferentiableAt le_rfl
        filter_upwards [e.open_source.mem_nhds hq] with y hy
        rw [← hfX_eq (e y) (e.map_source hy), e.left_inv hy]
      have hgS_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gS q.2 :=
        ((hu_sm q).comp q.2 ((contDiff_const.prod contDiff_id).contMDiff q.2)).mdifferentiableAt (by simp)
      have hcomp_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fX ∘ gS) q.2 (1 : ℝ) = dHAlongCyl a i q := by
        rw [mfderiv_comp q.2 hfX_md hgS_md]; rfl
      rw [← hcomp_d, mfderiv_eq_fderiv]
      have hfg_eq : (fX ∘ gS) =ᶠ[𝓝 q.2] (fun s' => (φ ∘ ins) (e (mainCylR a i (q.1, s')))) := by
        have hmem : ∀ᶠ s' in 𝓝 q.2, (q.1, s') ∈ U :=
          (continuous_const.prod_mk continuous_id).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hq)
        filter_upwards [hmem] with s' hs'
        change fX (mainCylR a i (q.1, s')) = (φ ∘ ins) (e (mainCylR a i (q.1, s')))
        rw [← hfX_eq (e (mainCylR a i (q.1, s'))) (e.map_source hs'), e.left_inv hs']
      have heu_at : HasFDerivAt (fun r : ℝ × ℝ => e (mainCylR a i r))
          (fderiv ℝ (fun r => e (mainCylR a i r)) q) q :=
        (heu_cd.differentiableOn (by norm_num) q hq).differentiableAt (hU_open.mem_nhds hq) |>.hasFDerivAt
      have heu_s := heu_at.comp q.2 ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prod (hasFDerivAt_id (𝕜 := ℝ) q.2))
      have htot := (hcomp_at.comp q.2 heu_s).congr_of_eventuallyEq hfg_eq
      change fderivWithin ℝ φ S (emb q) (0, fderiv ℝ (fun r => e (mainCylR a i r)) q (0, 1), 0) =
        fderiv ℝ (fX ∘ gS) q.2 (1 : ℝ)
      rw [htot.fderiv]; rfl
    · have hc : ContinuousAt (fun q => fderivWithin ℝ φ S (emb q)
          (AN.FloerSimplex.velocity (a.line.line i q.2).val, 0, 0)) q₀ :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := (Fin n → ℝ) × E × ℝ) (F := ℝ)).continuous.continuousAt.comp
          (hL_cont.prod ((hvel_cont.comp continuous_snd).continuousAt.prod continuousAt_const))
      refine hc.congr ?_
      filter_upwards [hU_open.mem_nhds hq₀U] with q hq
      have hφ_hd : HasFDerivWithinAt φ (fderivWithin ℝ φ S (emb q)) S (emb q) :=
        (hφ_cd.differentiableOn (by norm_num) (emb q) (hemb_maps hq)).hasFDerivWithinAt
      let ins : (Fin n → ℝ) → (Fin n → ℝ) × E × ℝ :=
        fun p => (p, e (mainCylR a i q), q.1 / (2 * Real.pi))
      have hins : HasFDerivWithinAt ins
          ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (0 : (Fin n → ℝ) →L[ℝ] E × ℝ))
          (AN.floerSimplex n) (a.line.line i q.2).val :=
        (hasFDerivWithinAt_id _ _).prod (hasFDerivWithinAt_const _ _ _)
      have hmaps_p : MapsTo ins (AN.floerSimplex n) S :=
        fun p hp => ⟨hp, e.map_source hq, trivial⟩
      have hcomp := hφ_hd.comp (a.line.line i q.2).val hins hmaps_p
      have hfun : φ ∘ ins = fun p : Fin n → ℝ => F (p, mainCylR a i q, q.1 / (2 * Real.pi)) := by
        funext p; simp only [Function.comp_apply, φ, ins, e.left_inv hq]
      rw [hfun] at hcomp
      dsimp only [dpHAlongCyl]
      rw [hcomp.fderivWithin (uniqueDiffOn_floerSimplex n _ (a.line.line i q.2).property)]; rfl
  exact ⟨continuous_iff_continuousAt.mpr fun q => (hboth q).1,
         continuous_iff_continuousAt.mpr fun q => (hboth q).2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerDeriv
end
