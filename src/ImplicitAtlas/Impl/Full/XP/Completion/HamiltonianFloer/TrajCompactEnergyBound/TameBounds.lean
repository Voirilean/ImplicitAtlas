import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SmoothRetract
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SimplexChart

/-!
# Uniform Tameness and Hamiltonian Vector Field Bounds

Proves `exists_embed_tame_and_ham_bounds`: on a closed symplectic manifold `(X, ω)` with
`R : SmoothRetractData E X` and `σ : FloerHamiltonianSimplex M.symp n`, there exist uniform
constants `K_E, M_X ≥ 0` bounding `‖d(R.embed)(v)‖² ≤ K_E * ω(v, J_p v)` and
`‖d(R.embed)(X_H)‖ ≤ M_X`.
-/

set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Topology Manifold ContDiff
open Filter Set

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.TameBounds

open ImplicitAtlas.Full
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SmoothRetract
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SimplexChart

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X]

private lemma continuous_mk_tangentBundle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun p : E × E => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
  rw [continuous_iff_continuousAt]; intro p
  have h : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent 0
      (fun q : E × E => (⟨q.1, q.2⟩ : TangentBundle 𝓘(ℝ, E) E)) p :=
    (Bundle.contMDiffAt_totalSpace _ _).2
      ⟨contMDiffAt_fst, by simpa [trivializationAt_model_space_apply] using contMDiffAt_snd⟩
  exact h.continuousAt

private lemma continuous_snd_tangentBundle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun z : TangentBundle 𝓘(ℝ, E) E => (z.2 : E)) := by
  rw [continuous_iff_continuousAt]; intro z
  have h := (Bundle.contMDiffAt_totalSpace _ _).1 (contMDiffAt_id (I := 𝓘(ℝ, E).tangent) (n := 0) (x := z))
  simpa [trivializationAt_model_space_apply] using h.2.continuousAt

/-- Uniform constants `K_E, M_X ≥ 0` comparing `‖d(R.embed) v‖²` against `ω(v, J_p v)` and
bounding `‖d(R.embed)(X_H)‖` over `AN.floerSimplex n × X × [0, 1]`. -/
theorem exists_embed_tame_and_ham_bounds (M : GW.ClosedSymplectic E X)
    (R : SmoothRetractData E X) {n : ℕ} (σ : AN.FloerHamiltonianSimplex M.symp n) :
    ∃ (K_E M_X : ℝ), 0 ≤ K_E ∧ 0 ≤ M_X ∧
      (∀ (p : AN.FloerSimplex n) (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
        @norm (EuclideanSpace ℝ (Fin R.dim)) _
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) R.embed x v) ^ 2 ≤
          K_E * M.symp.omega x v ((σ.almostComplex p).endo x v)) ∧
      (∀ (p : AN.FloerSimplex n) (x : X) (τ : ℝ),
        @norm (EuclideanSpace ℝ (Fin R.dim)) _
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) R.embed x
            (AN.hamiltonianField M.symp (fun y => σ.hamiltonian p y (τ : AN.FloerTime)) x)) ≤ M_X) := by
  haveI : CompactSpace X := M.compact
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  obtain ⟨F_H, hF_H_sm, hF_H_eq⟩ := σ.hamiltonian_smooth
  obtain ⟨F_J, hF_J_sm, hF_J_eq⟩ := σ.complex_smooth
  have hS_cpt : IsCompact (AN.floerSimplex n) := isCompact_floerSimplex n
  have hloc : ∀ x₀ : X, ∃ (U : Set X) (K_U M_U : ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ 0 ≤ K_U ∧ 0 ≤ M_U ∧
      (∀ (p : AN.FloerSimplex n), ∀ x ∈ U, ∀ (v : TangentSpace 𝓘(ℝ, E) x),
        @norm (EuclideanSpace ℝ (Fin R.dim)) _
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) R.embed x v) ^ 2 ≤
          K_U * M.symp.omega x v ((σ.almostComplex p).endo x v)) ∧
      (∀ (p : AN.FloerSimplex n), ∀ x ∈ U, ∀ (τ : ℝ),
        @norm (EuclideanSpace ℝ (Fin R.dim)) _
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) R.embed x
            (AN.hamiltonianField M.symp (fun y => σ.hamiltonian p y (τ : AN.FloerTime)) x)) ≤ M_U) := by
    intro x₀
    let e := chartAt E x₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (e x₀)
      (e.map_source (mem_chart_source E x₀))
    let r2 : ℝ := r / 2
    have hr2_pos : 0 < r2 := half_pos hr_pos
    let B : Set E := Metric.closedBall (e x₀) r2
    have hB_cpt : IsCompact B := isCompact_closedBall _ _
    have hB_sub : B ⊆ e.target := fun y hy => hr_sub (lt_of_le_of_lt hy (half_lt_self hr_pos))
    let U : Set X := e.source ∩ e ⁻¹' Metric.ball (e x₀) r2
    have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hx₀U : x₀ ∈ U := ⟨mem_chart_source E x₀, Metric.mem_ball_self hr2_pos⟩
    have hU_to_B : ∀ x ∈ U, e x ∈ B := fun x hx => Metric.ball_subset_closedBall hx.2
    let ψ_in : (Fin n → ℝ) × E × E → (Fin n → ℝ) × TangentBundle 𝓘(ℝ, E) X :=
      fun q => (q.1, tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm ⟨q.2.1, q.2.2⟩)
    let Jloc : (Fin n → ℝ) × E × E → E :=
      fun q => (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e (F_J (ψ_in q))).2
    have hψ_in_cont : ContinuousOn ψ_in (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) := by
      have htm : ContinuousOn (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm)
          ((Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, E) E → E) ⁻¹' e.target) := by
        have h1 : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
            (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm e.target)
            ((Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, E) E → E) ⁻¹' e.target) :=
          (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x₀) (n := ∞)).contMDiffOn_tangentMapWithin
            (by simp) e.open_target.uniqueMDiffOn
        refine h1.continuousOn.congr fun z hz => ?_
        simp only [tangentMapWithin, tangentMap, mfderivWithin_of_isOpen e.open_target hz]
      have hin : Continuous (fun q : (Fin n → ℝ) × E × E => (⟨q.2.1, q.2.2⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
        continuous_mk_tangentBundle.comp continuous_snd
      exact continuousOn_fst.prod (htm.comp hin.continuousOn fun ⟨_, y, _⟩ ⟨_, hy, _⟩ => hy)
    have hJloc_cont : ContinuousOn Jloc (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) := by
      have hF_in : ContinuousOn (fun q => F_J (ψ_in q)) (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) :=
        hF_J_sm.continuousOn.comp hψ_in_cont fun ⟨_, _, _⟩ ⟨hp, _, _⟩ => ⟨hp, Set.mem_univ _⟩
      have htm : ContinuousOn (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e)
          ((Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, E) X → X) ⁻¹' e.source) := by
        have h1 : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
            (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e e.source)
            ((Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, E) X → X) ⁻¹' e.source) :=
          (contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := x₀) (n := ∞)).contMDiffOn_tangentMapWithin
            (by simp) e.open_source.uniqueMDiffOn
        refine h1.continuousOn.congr fun z hz => ?_
        simp only [tangentMapWithin, tangentMap, mfderivWithin_of_isOpen e.open_source hz]
      have hcomp : ContinuousOn (fun q => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e (F_J (ψ_in q)))
          (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) := by
        refine htm.comp hF_in fun ⟨p, y, v⟩ ⟨hp, hy, _⟩ => ?_
        have hpt : (F_J (ψ_in (p, y, v))).1 = e.symm y :=
          congrArg Bundle.TotalSpace.proj (hF_J_eq ⟨p, hp⟩ (e.symm y) _)
        change (F_J (ψ_in (p, y, v))).1 ∈ e.source; rw [hpt]; exact e.map_target hy
      exact continuous_snd_tangentBundle.comp_continuousOn hcomp
    have hJloc_eq : ∀ (p : AN.FloerSimplex n) {y : E} (hy : y ∈ e.target) (v : E),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (Jloc (p.val, y, v)) =
          (σ.almostComplex p).endo (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v) := by
      intro p y hy v
      have hJ : Jloc (p.val, y, v) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y)
            ((σ.almostComplex p).endo (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v)) := by
        change (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e
          (F_J (p.val, ⟨e.symm y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v⟩))).2 = _
        rw [hF_J_eq p (e.symm y) _]; rfl
      rw [hJ]
      have := chart_symm_comp_mfderiv (e.map_target hy)
        ((σ.almostComplex p).endo (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v))
      rw [e.right_inv hy] at this; exact this
    let K3 := AN.floerSimplex n ×ˢ B ×ˢ Metric.sphere (0 : E) 1
    have hK3_cpt : IsCompact K3 := hS_cpt.prod (hB_cpt.prod (isCompact_sphere 0 1))
    have hK3_sub : K3 ⊆ AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ :=
      Set.prod_mono Subset.rfl (Set.prod_mono hB_sub (subset_univ _))
    let q_tame : (Fin n → ℝ) × E × E → ℝ := fun q => form M x₀ q.2.1 q.2.2 (Jloc q)
    have hq_cont : ContinuousOn q_tame K3 :=
      (((form_smooth M x₀).continuousOn.comp (continuous_fst.comp continuous_snd).continuousOn
        (fun _ hq => hB_sub hq.2.1)).clm_apply (continuous_snd.comp continuous_snd).continuousOn).clm_apply
        (hJloc_cont.mono hK3_sub)
    by_cases hnt : Nontrivial E
    · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
      let p₀ : AN.FloerSimplex n := AN.FloerSimplex.vertex 0
      have hK3_ne : K3.Nonempty := ⟨(p₀.val, e x₀, ‖v₀‖⁻¹ • v₀), p₀.2, Metric.mem_closedBall_self hr2_pos.le,
        by simp [Metric.mem_sphere, norm_smul, hv₀]⟩
      obtain ⟨q_min, hq_min_mem, hq_min⟩ := hK3_cpt.exists_isMinOn hK3_ne hq_cont
      have hc0_pos : 0 < q_tame q_min := by
        obtain ⟨hp_m, hy_m, hv_m⟩ := hq_min_mem
        have hv_ne : q_min.2.2 ≠ 0 := fun h0 => by simp [Metric.mem_sphere, h0] at hv_m
        have hy_t : q_min.2.1 ∈ e.target := hB_sub hy_m
        have hL_ne : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm q_min.2.1 q_min.2.2 ≠ 0 := fun h0 => by
          have := chart_comp_symm_mfderiv hy_t q_min.2.2; rw [h0, map_zero] at this; exact hv_ne this.symm
        change 0 < form M x₀ q_min.2.1 q_min.2.2 (Jloc q_min)
        rw [form_apply, chart_form M x₀ hy_t]
        change 0 < M.symp.omega (e.symm q_min.2.1)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm q_min.2.1 q_min.2.2)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm q_min.2.1
            (Jloc ((⟨q_min.1, hp_m⟩ : AN.FloerSimplex n).val, q_min.2.1, q_min.2.2)))
        rw [hJloc_eq ⟨q_min.1, hp_m⟩ hy_t q_min.2.2]
        exact σ.tame ⟨q_min.1, hp_m⟩ (e.symm q_min.2.1) _ hL_ne
      let c₀ : ℝ := q_tame q_min
      obtain ⟨q_J, _, hq_J⟩ := hK3_cpt.exists_isMaxOn hK3_ne (hJloc_cont.mono hK3_sub).norm
      let C_J : ℝ := ‖Jloc q_J‖
      have hem_cd : ContDiffOn ℝ ∞ (R.embed ∘ e.symm) e.target :=
        contMDiffOn_iff_contDiffOn.mp (R.smooth_embed.comp_contMDiffOn contMDiffOn_chart_symm)
      have hem_d_cont : ContinuousOn (fderiv ℝ (R.embed ∘ e.symm)) B :=
        (hem_cd.continuousOn_fderiv_of_isOpen e.open_target (by simp)).mono hB_sub
      obtain ⟨y_e, _, hy_e⟩ := hB_cpt.exists_isMaxOn ⟨e x₀, Metric.mem_closedBall_self hr2_pos.le⟩ hem_d_cont.norm
      let C_e : ℝ := ‖fderiv ℝ (R.embed ∘ e.symm) y_e‖
      let K_H := AN.floerSimplex n ×ˢ B ×ˢ Set.Icc (0 : ℝ) 1
      have hK_H_cpt : IsCompact K_H := hS_cpt.prod (hB_cpt.prod isCompact_Icc)
      have hK_H_ne : K_H.Nonempty := ⟨(p₀.val, e x₀, 0), p₀.2, Metric.mem_closedBall_self hr2_pos.le,
        left_mem_Icc.mpr zero_le_one⟩
      let Hloc : (Fin n → ℝ) × E × ℝ → ℝ := fun q => F_H (q.1, e.symm q.2.1, q.2.2)
      have hHloc_cd : ContDiffOn ℝ ∞ Hloc (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) := by
        have h1 : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × E × ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
            (fun q : (Fin n → ℝ) × E × ℝ => q.1) := contDiff_fst.contMDiff
        have h21 : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × E × ℝ) 𝓘(ℝ, E) ∞
            (fun q : (Fin n → ℝ) × E × ℝ => q.2.1) := (contDiff_fst.comp contDiff_snd).contMDiff
        have h22 : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × E × ℝ) 𝓘(ℝ, ℝ) ∞
            (fun q : (Fin n → ℝ) × E × ℝ => q.2.2) := (contDiff_snd.comp contDiff_snd).contMDiff
        have hcomp : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × E × ℝ) 𝓘(ℝ, ℝ) ∞ Hloc
            (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) :=
          hF_H_sm.comp (h1.contMDiffOn.prod_mk
            (((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x₀)).comp h21.contMDiffOn
              fun _ hq => hq.2.1).prod_mk h22.contMDiffOn))
            fun _ hq => ⟨hq.1, Set.mem_univ _⟩
        exact contMDiffOn_iff_contDiffOn.mp hcomp
      have hHloc_d_cont : ContinuousOn (fun q : (Fin n → ℝ) × E × ℝ =>
          ‖fderivWithin ℝ Hloc (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) q‖) K_H := by
        have hu : UniqueDiffOn ℝ (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) :=
          (uniqueDiffOn_floerSimplex n).prod (e.open_target.uniqueDiffOn.prod (isOpen_univ (X := ℝ)).uniqueDiffOn)
        exact (hHloc_cd.continuousOn_fderivWithin hu (by simp)).norm.mono
          (Set.prod_mono Subset.rfl (Set.prod_mono hB_sub (subset_univ _)))
      obtain ⟨q_H, _, hq_H⟩ := hK_H_cpt.exists_isMaxOn hK_H_ne hHloc_d_cont
      let C_dH : ℝ := ‖fderivWithin ℝ Hloc (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) q_H‖
      have hC_dH0 : 0 ≤ C_dH := norm_nonneg _
      have hscale : ∀ (p : AN.FloerSimplex n) {y : E} (hy : y ∈ e.target) (w : E) (hw : w ≠ 0),
          Jloc (p.val, y, w) = ‖w‖ • Jloc (p.val, y, ‖w‖⁻¹ • w) := fun p y hy w hw => by
        have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hw_eq : w = ‖w‖ • (‖w‖⁻¹ • w) := by simp [smul_smul, mul_inv_cancel₀ hwn.ne']
        have hL1 := hJloc_eq p hy w; have hL2 := hJloc_eq p hy (‖w‖⁻¹ • w)
        conv_lhs at hL1 => rw [hw_eq]
        conv_rhs at hL1 => rw [hw_eq, map_smul, map_smul, ← hL2, ← map_smul]
        rw [← hw_eq] at hL1
        have := congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y)) hL1
        dsimp only [e] at this
        rw [chart_comp_symm_mfderiv hy, chart_comp_symm_mfderiv hy] at this
        exact this
      have hlocal_tame : ∀ (p : AN.FloerSimplex n) {x : X} (hxU : x ∈ U) (v : TangentSpace 𝓘(ℝ, E) x),
          let w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v
          @norm (EuclideanSpace ℝ (Fin R.dim)) _
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) R.embed x v) ≤ C_e * ‖w‖ ∧
          c₀ * ‖w‖ ^ 2 ≤ M.symp.omega x v ((σ.almostComplex p).endo x v) := by
        intro p x hxU v; dsimp only
        let y : E := e x; have hyB : y ∈ B := hU_to_B x hxU; have hy_t : y ∈ e.target := hB_sub hyB
        let w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v
        have hLw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y w = v := chart_symm_comp_mfderiv hxU.1 v
        have hpt : e.symm y = x := e.left_inv hxU.1
        constructor
        · have hem_eq : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) R.embed x v :
              EuclideanSpace ℝ (Fin R.dim)) = fderiv ℝ (R.embed ∘ e.symm) y w := by
            have h1 := mfderiv_comp y
              (by rw [hpt]; exact R.smooth_embed.mdifferentiable (by simp) x) (symm_mdiff x₀ hy_t)
            have h2 := DFunLike.congr_fun h1 w
            rw [← hLw, ← hpt, ← mfderiv_eq_fderiv]; exact h2.symm
          rw [hem_eq]
          exact le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right (hy_e hyB) (norm_nonneg _))
        · have hω_eq : M.symp.omega x v ((σ.almostComplex p).endo x v) = form M x₀ y w (Jloc (p.val, y, w)) := by
            rw [form_apply, chart_form M x₀ hy_t]
            change _ = M.symp.omega (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y w)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (Jloc (p.val, y, w)))
            rw [hJloc_eq p hy_t w, hLw, hpt]
          rw [hω_eq]
          by_cases hw0 : w = 0
          · change c₀ * ‖w‖ ^ 2 ≤ _; simp [hw0]
          · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
            let u : E := ‖w‖⁻¹ • w
            have hu_mem : (p.val, y, u) ∈ K3 := ⟨p.2, hyB, by simp [Metric.mem_sphere, u, norm_smul, hw0]⟩
            have hw_eq : w = ‖w‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hwn.ne']
            calc c₀ * ‖w‖ ^ 2 ≤ q_tame (p.val, y, u) * ‖w‖ ^ 2 := by gcongr; exact hq_min hu_mem
              _ = form M x₀ y (‖w‖ • u) (‖w‖ • Jloc (p.val, y, u)) := by
                  simp only [q_tame, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
              _ = form M x₀ y w (Jloc (p.val, y, w)) := by rw [← hw_eq, ← hscale p hy_t w hw0]
      refine ⟨U, C_e ^ 2 / c₀, C_e * (C_dH * C_J / c₀), hU_open, hx₀U, by positivity, by positivity, ?_, ?_⟩
      · intro p x hxU v
        obtain ⟨h1, h2⟩ := hlocal_tame p hxU v
        let w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v
        calc @norm (EuclideanSpace ℝ (Fin R.dim)) _
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) R.embed x v) ^ 2
            ≤ (C_e * ‖w‖) ^ 2 := by gcongr
          _ = (C_e ^ 2 / c₀) * (c₀ * ‖w‖ ^ 2) := by field_simp [hc0_pos.ne']; ring
          _ ≤ (C_e ^ 2 / c₀) * M.symp.omega x v ((σ.almostComplex p).endo x v) := by gcongr
      · intro p x hxU τ
        let τ₀ : ℝ := Int.fract τ
        have hτ₀_mem : τ₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩
        have hτ_eq : (τ : AN.FloerTime) = (τ₀ : AN.FloerTime) := by
          rw [QuotientAddGroup.eq_iff_sub_mem]
          exact ⟨⌊τ⌋, by simp only [τ₀, Int.fract, zsmul_eq_mul, mul_one]; ring⟩
        let v := AN.hamiltonianField M.symp (fun z => σ.hamiltonian p z (τ : AN.FloerTime)) x
        obtain ⟨hnorm_e, hω_lb⟩ := hlocal_tame p hxU v
        let y : E := e x; have hyB : y ∈ B := hU_to_B x hxU; have hy_t : y ∈ e.target := hB_sub hyB
        let w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v
        by_cases hw0 : w = 0
        · change _ ≤ C_e * ‖w‖ at hnorm_e
          rw [hw0, norm_zero, mul_zero] at hnorm_e
          exact le_trans hnorm_e (by positivity)
        · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          have hJ_norm : ‖Jloc (p.val, y, w)‖ ≤ C_J * ‖w‖ := by
            rw [hscale p hy_t w hw0, norm_smul, Real.norm_eq_abs, abs_of_pos hwn, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (hq_J ⟨p.2, hyB, by simp [Metric.mem_sphere, norm_smul, hw0]⟩) hwn.le
          have hω_ub : M.symp.omega x v ((σ.almostComplex p).endo x v) ≤ C_dH * C_J * ‖w‖ := by
            rw [AN.hamiltonianField_spec, ← chart_symm_comp_mfderiv hxU.1 v]
            have hpt : e.symm y = x := e.left_inv hxU.1
            have hJeq : (σ.almostComplex p).endo x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y w) =
                mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (Jloc (p.val, y, w)) := by
              rw [← hpt]; exact (hJloc_eq p hy_t w).symm
            rw [hJeq]
            have hdH_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z => σ.hamiltonian p z (τ : AN.FloerTime)) x
                (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (Jloc (p.val, y, w))) =
                fderivWithin ℝ Hloc (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) (p.val, y, τ₀)
                  (0, Jloc (p.val, y, w), 0) := by
              have hfun : (fun z => σ.hamiltonian p z (τ : AN.FloerTime)) ∘ e.symm =
                  fun y' => Hloc (p.val, y', τ₀) := by ext y'; simp [Hloc, hF_H_eq, hτ_eq]
              have hda := (hHloc_cd (p.val, y, τ₀) ⟨p.2, hy_t, Set.mem_univ _⟩).differentiableWithinAt (by simp)
              have hcomp_in : HasFDerivAt (fun y' : E => (p.val, y', τ₀))
                  (ContinuousLinearMap.prod (0 : E →L[ℝ] Fin n → ℝ)
                    (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ E) (0 : E →L[ℝ] ℝ))) y :=
                (hasFDerivAt_const _ _).prod ((hasFDerivAt_id _).prod (hasFDerivAt_const _ _))
              have hopen := (hda.hasFDerivWithinAt.comp y (hcomp_in.hasFDerivWithinAt (s := e.target))
                (show Set.MapsTo _ e.target (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) from
                  fun y' hy' => ⟨p.2, hy', Set.mem_univ _⟩)).hasFDerivAt (e.open_target.mem_nhds hy_t)
              have hd_H : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z => σ.hamiltonian p z (τ : AN.FloerTime)) x := by
                have h2 : (fun z => σ.hamiltonian p z (τ : AN.FloerTime)) = fun z => F_H (p.val, z, τ₀) := by ext z; rw [hF_H_eq, hτ_eq]
                rw [h2]
                exact (((hF_H_sm (p.val, x, τ₀) ⟨p.2, Set.mem_univ _⟩).comp x
                  (contMDiffAt_const.prod_mk (contMDiffAt_id.prod_mk contMDiffAt_const)).contMDiffWithinAt
                  (show Set.MapsTo (fun z : X => (p.val, z, τ₀)) Set.univ (AN.floerSimplex n ×ˢ Set.univ) from
                    fun _ _ => ⟨p.2, Set.mem_univ _⟩)).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
              have hmc := mfderiv_comp y (by rw [hpt]; exact hd_H) (symm_mdiff x₀ hy_t)
              have hmc_w : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ((fun z => σ.hamiltonian p z (τ : AN.FloerTime)) ∘ e.symm) y (Jloc (p.val, y, w)) =
                mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z => σ.hamiltonian p z (τ : AN.FloerTime)) (e.symm y)
                  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (Jloc (p.val, y, w))) := DFunLike.congr_fun hmc _
              rw [← hpt, ← hmc_w, hfun, mfderiv_eq_fderiv]; exact congrArg (fun L => L (Jloc (p.val, y, w))) hopen.fderiv
            rw [hdH_eq]
            have hnv : ‖((0 : Fin n → ℝ), Jloc (p.val, y, w), (0 : ℝ))‖ = ‖Jloc (p.val, y, w)‖ := by
              simp [Prod.norm_def]
            calc fderivWithin ℝ Hloc (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) (p.val, y, τ₀)
                    (0, Jloc (p.val, y, w), 0)
                ≤ ‖fderivWithin ℝ Hloc (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) (p.val, y, τ₀)
                    (0, Jloc (p.val, y, w), 0)‖ := le_abs_self _
              _ ≤ ‖fderivWithin ℝ Hloc (AN.floerSimplex n ×ˢ e.target ×ˢ Set.univ) (p.val, y, τ₀)‖ *
                    ‖((0 : Fin n → ℝ), Jloc (p.val, y, w), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ C_dH * (C_J * ‖w‖) := by
                  rw [hnv]; exact mul_le_mul (hq_H ⟨p.2, hyB, hτ₀_mem⟩) hJ_norm (norm_nonneg _) hC_dH0
              _ = C_dH * C_J * ‖w‖ := by ring
          have hw_le : ‖w‖ ≤ C_dH * C_J / c₀ := by
            rw [le_div_iff₀ hc0_pos]
            exact le_of_mul_le_mul_right (by nlinarith : ‖w‖ * c₀ * ‖w‖ ≤ (C_dH * C_J) * ‖w‖) hwn
          exact le_trans hnorm_e (by gcongr)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨U, 0, 0, hU_open, hx₀U, le_rfl, le_rfl, fun p x _ v => ?_, fun p x _ τ => ?_⟩
      · haveI : Subsingleton (TangentSpace 𝓘(ℝ, E) x) := hnt
        have hv0 : v = 0 := Subsingleton.elim v 0
        simp [hv0]
      · haveI : Subsingleton (TangentSpace 𝓘(ℝ, E) x) := hnt
        have hv0 : AN.hamiltonianField M.symp (fun y => σ.hamiltonian p y (τ : AN.FloerTime)) x = 0 :=
          Subsingleton.elim _ 0
        simp [hv0]
  choose U K_U M_U hU_open hxU hK0 hM0 hU_tame hU_ham using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  refine ⟨∑ x ∈ s, K_U x, ∑ x ∈ s, M_U x, Finset.sum_nonneg fun x _ => hK0 x,
    Finset.sum_nonneg fun x _ => hM0 x, fun p x v => ?_, fun p x τ => ?_⟩
  · have hmem := hs (Set.mem_univ x); simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨x₀, hx₀s, hxU₀⟩ := hmem
    have hω0 : 0 ≤ M.symp.omega x v ((σ.almostComplex p).endo x v) :=
      if hv : v = 0 then by simp [hv] else (σ.tame p x v hv).le
    exact le_trans (hU_tame x₀ p x hxU₀ v)
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun z _ => hK0 z) hx₀s) hω0)
  · have hmem := hs (Set.mem_univ x); simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨x₀, hx₀s, hxU₀⟩ := hmem
    exact le_trans (hU_ham x₀ p x hxU₀ τ) (Finset.single_le_sum (fun z _ => hM0 z) hx₀s)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.TameBounds
end
