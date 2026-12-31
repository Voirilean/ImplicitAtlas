import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Main
import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.Transport
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.Basic

/-!
# High-order reference chart and localized bump directions

From `Construction data β` we extract a `C²` reference chart `b₁ : Chart M₁` over a `W^{k', 2}`
model `M₁`, and construct localized smooth bump directions `u : M₁.U` supported in an arbitrary
open neighbourhood of a non-branch point `z₀ ∈ N` with prescribed value at `ν z₀`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

section BumpSpan

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Any cover yields `Prepared a k p` whenever `evaluationOrder k 1 p` holds. -/
theorem prepared_of_cover (a : ThickenedMap J β α) (H : Cover a) (k : ℕ) (p : ℝ)
    (hord : EL.evaluationOrder k 1 p) : Prepared a k p := by
  obtain ⟨M, _⟩ := Vertical.exists_model a H k p hord
  obtain ⟨c, O, hO, h0, hexp⟩ := Vertical.exists_coordinates M
  exact ⟨M, c, O, hO, h0, hexp⟩

/-- From `Construction data β` and any cover of `a.val`, extract a `C²` reference chart `b₁`
over a `W^{k', 2}` model `M₁`. -/
theorem exists_smooth_chart {Idx : Type} [DecidableEq Idx]
    (data : Idx → ThickeningDatum g n atlas J)
    (hCons : Construction data β) (A : Finset Idx)
    (a : StableThickened J β (FinFam data A)) (H : Cover a.val) :
    ∃ (k' : ℕ) (M₁ : Model a.val k' 2) (b₁ : Chart M₁),
      ContDiffOn ℝ 2 b₁.F (b₁.radius ×ˢ Set.univ) ∧
      ∀ i, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U))
        𝓘(ℝ, DM.TotalModel g (n + (FinFam data A i).r)) 2
        (fun q : a.val.domain.curve.N × M₁.U => b₁.φ q.2 i (a.val.domain.curve.ν q.1))
        (Set.univ ×ˢ b₁.radius) := by
  obtain ⟨k₁, hk₁⟩ := hCons A a 2 (by norm_num) 2
  let k' := max k₁ 6
  have hk6 : (6 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast le_max_right k₁ 6
  have hord : EL.evaluationOrder k' 1 2 := by
    refine ⟨by norm_num, ?_⟩
    show (2 : ℝ) < ((k' : ℝ) - (1 : ℕ)) * 2
    norm_num
    linarith
  obtain ⟨M₁, b₁, hF₁, hφ₁⟩ := hk₁ k' (le_max_left _ _) (prepared_of_cover a.val H k' 2 hord)
  exact ⟨k', M₁, b₁, hF₁, hφ₁⟩

/-- The branch points of a nodal curve form a finite set. -/
theorem finite_branchPoints (Γ : NodalCurve) : Γ.branchPoints.Finite := by
  have hsub : Γ.branchPoints ⊆ Γ.ν ⁻¹' Γ.nodes := by
    intro a ⟨b, hab, heq⟩
    exact ⟨a, b, hab, rfl, heq.symm⟩
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.preimage' Γ.nodes_finite fun c _ => ?_
  by_cases hne : (Γ.ν ⁻¹' {c}).Nonempty
  · obtain ⟨a, ha⟩ := hne
    by_cases hne2 : ∃ b, b ∈ Γ.ν ⁻¹' {c} ∧ b ≠ a
    · obtain ⟨b, hb, hba⟩ := hne2
      refine Set.Finite.subset (Set.toFinite ({a, b} : Set Γ.N)) fun x hx => ?_
      rcases Γ.fibre_le_two a b x (ha.trans hb.symm) (ha.trans hx.symm) with h1 | h2 | h3
      · exact absurd h1.symm hba
      · exact Or.inl h2.symm
      · exact Or.inr h3.symm
    · push_neg at hne2
      refine Set.Finite.subset (Set.finite_singleton a) fun x hx => hne2 x hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- A localized smooth bump vector field around a non-branch point `z₀` lies in `Set.range M₁.ξ`. -/
theorem exists_bump_direction {a : ThickenedMap J β α} {k' : ℕ} (M₁ : Model a k' 2)
    (z₀ : a.domain.curve.N) (hz₀_nb : z₀ ∉ a.domain.curve.branchPoints)
    (W_z : Set a.domain.curve.N) (hW_open : IsOpen W_z) (hz₀_W : z₀ ∈ W_z)
    (v₀ : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z₀))) :
    ∃ u : M₁.U,
      M₁.ξ u (a.domain.curve.ν z₀) = v₀ ∧
      ∀ z : a.domain.curve.N, z ∉ W_z → M₁.ξ u (a.domain.curve.ν z) = 0 := by
  classical
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  obtain ⟨i₀, hz₀_src, hz₀_core⟩ := M₁.H.covers z₀
  let φ₀ := M₁.H.coord i₀
  let ch₀ := chartAt V (M₁.H.center i₀)
  have hu_cont : Continuous (a.u ∘ a.domain.curve.ν) := a.smooth.continuous
  have hnb_open : IsOpen (a.domain.curve.branchPointsᶜ) :=
    (finite_branchPoints a.domain.curve).isClosed.isOpen_compl
  have hu0_src : a.u (a.domain.curve.ν z₀) ∈ ch₀.source := by
    have hfit := M₁.H.fits i₀ (φ₀ z₀) (subset_closure hz₀_core)
    rwa [φ₀.left_inv hz₀_src] at hfit
  let O_N : Set a.domain.curve.N :=
    φ₀.source ∩ W_z ∩ a.domain.curve.branchPointsᶜ ∩ ((a.u ∘ a.domain.curve.ν) ⁻¹' ch₀.source)
  have hO_N_open : IsOpen O_N :=
    ((φ₀.open_source.inter hW_open).inter hnb_open).inter (ch₀.open_source.preimage hu_cont)
  have hz₀_ON : z₀ ∈ O_N := ⟨⟨⟨hz₀_src, hz₀_W⟩, hz₀_nb⟩, hu0_src⟩
  let O_coord : Set EL.PlaneCoord := φ₀.target ∩ φ₀.symm ⁻¹' O_N
  have hO_coord_open : IsOpen O_coord :=
    φ₀.continuousOn_invFun.isOpen_inter_preimage φ₀.open_target hO_N_open
  let y₀ : EL.PlaneCoord := φ₀ z₀
  have hy₀_mem : y₀ ∈ O_coord :=
    ⟨φ₀.map_source hz₀_src, by simpa [y₀, φ₀.left_inv hz₀_src] using hz₀_ON⟩
  obtain ⟨χ, hχ, Wχ, _, hKWχ, hχ1⟩ :=
    exists_cutoff (isCompact_singleton (x := y₀)) hO_coord_open (Set.singleton_subset_iff.2 hy₀_mem)
  have hχ_y0 : χ y₀ = 1 := hχ1 (hKWχ (Set.mem_singleton y₀))
  have hχ_smooth : ContDiff ℝ ∞ χ := contDiff_infty.2 hχ.1
  let w₀ : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch₀ (a.u (a.domain.curve.ν z₀)) v₀
  let s : Directions a := fun c =>
    if h : ∃ z ∈ O_N, a.domain.curve.ν z = c then
      let z := h.choose
      χ (φ₀ z) • mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch₀.symm (ch₀ (a.u (a.domain.curve.ν z))) w₀
    else 0
  have hs_on : ∀ z ∈ O_N,
      s (a.domain.curve.ν z) =
        χ (φ₀ z) • mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch₀.symm (ch₀ (a.u (a.domain.curve.ν z))) w₀ := by
    intro z hz
    have hex : ∃ z' ∈ O_N, a.domain.curve.ν z' = a.domain.curve.ν z := ⟨z, hz, rfl⟩
    have hch : hex.choose = z := by
      by_contra hne
      exact hz.1.2 ⟨hex.choose, Ne.symm hne, hex.choose_spec.2.symm⟩
    simp only [s, dif_pos hex]
    exact congrArg (fun q => χ (φ₀ q) • mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch₀.symm (ch₀ (a.u (a.domain.curve.ν q))) w₀) hch
  have hs_off : ∀ z, z ∉ O_N → s (a.domain.curve.ν z) = 0 := by
    intro z hz
    have hnex : ¬ ∃ z' ∈ O_N, a.domain.curve.ν z' = a.domain.curve.ν z := by
      rintro ⟨z', hz', heq⟩
      have : z' = z := by
        by_contra hne
        exact hz'.1.2 ⟨z, hne, heq⟩
      exact hz (this ▸ hz')
    simp only [s, dif_neg hnex]
  -- Show s ∈ Set.range M₁.ξ
  have hs_mem : s ∈ Set.range M₁.ξ := by
    rw [M₁.source]
    intro i j
    let φi := M₁.H.coord i
    let chi := chartAt V (M₁.H.center i)
    let O_i : Set EL.PlaneCoord :=
      φi.target ∩ ((a.u ∘ a.domain.curve.ν ∘ φi.symm) ⁻¹' chi.source)
    have hO_i_open : IsOpen O_i := by
      have hcont : ContinuousOn (a.u ∘ a.domain.curve.ν ∘ φi.symm) φi.target :=
        hu_cont.comp_continuousOn φi.continuousOn_invFun
      exact hcont.isOpen_inter_preimage φi.open_target chi.open_source
    have hK_sub : closure (M₁.H.core i) ⊆ O_i := fun y hy =>
      ⟨(M₁.H.compact i).2 hy, M₁.H.fits i y hy⟩
    have hsmooth_Oi : ContDiffOn ℝ ∞ (M₁.H.source s i j) O_i := by
      intro y hy
      by_cases hON : φi.symm y ∈ O_N
      · -- Smooth on the open overlap O_i ∩ φi.symm ⁻¹' O_N
        let U_ov : Set EL.PlaneCoord := O_i ∩ (φi.symm ⁻¹' O_N)
        have hU_ov_open : IsOpen U_ov := by
          have h1 : IsOpen (φi.target ∩ φi.symm ⁻¹' O_N) :=
            φi.continuousOn_invFun.isOpen_inter_preimage φi.open_target hO_N_open
          have hEq : U_ov = O_i ∩ (φi.target ∩ φi.symm ⁻¹' O_N) := by
            ext t; simp only [U_ov, O_i, mem_inter_iff]; tauto
          rw [hEq]
          exact hO_i_open.inter h1
        have hy_ov : y ∈ U_ov := ⟨hy, hON⟩
        let ψ_map : EL.PlaneCoord → a.domain.curve.N := fun t => φi.symm t
        have hψ_sm : ContMDiffAt 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ∞ ψ_map y :=
          (M₁.H.inv i).contMDiffAt (φi.open_target.mem_nhds hy.1)
        have hφ0_sm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) ∞ φ₀ (ψ_map y) :=
          (M₁.H.smooth i₀).contMDiffAt (φ₀.open_source.mem_nhds hON.1.1.1)
        have hχ_comp : ContDiffAt ℝ ∞ (fun t => χ (φ₀ (ψ_map t))) y :=
          hχ_smooth.contDiffAt.comp y (contMDiffAt_iff_contDiffAt.mp (hφ0_sm.comp y hψ_sm))
        -- Smoothness of chart transition derivative applied to w₀
        let p_map : EL.PlaneCoord → V := fun t => ch₀ (a.u (a.domain.curve.ν (ψ_map t)))
        have hu_sm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) (ψ_map y) :=
          a.smooth.contMDiffAt
        have hch0_sm : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ch₀ (a.u (a.domain.curve.ν (ψ_map y))) :=
          (contMDiffOn_chart (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center i₀) (n := ∞)).contMDiffAt
            (ch₀.open_source.mem_nhds hON.2)
        have hp_sm : ContDiffAt ℝ ∞ p_map y :=
          contMDiffAt_iff_contDiffAt.mp (hch0_sm.comp y (hu_sm.comp y hψ_sm))
        let T_tr : V → V := fun q => chi (ch₀.symm q)
        have hT_sm : ContDiffAt ℝ ∞ T_tr (p_map y) := by
          have hsrc0 : p_map y ∈ ch₀.target := ch₀.map_source hON.2
          have hsymm_sm : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ch₀.symm (p_map y) :=
            (contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center i₀) (n := ∞)).contMDiffAt
              (ch₀.open_target.mem_nhds hsrc0)
          have hsrci : ch₀.symm (p_map y) ∈ chi.source := by
            change ch₀.symm (ch₀ (a.u (a.domain.curve.ν (φi.symm y)))) ∈ chi.source
            rw [ch₀.left_inv (show a.u (a.domain.curve.ν (φi.symm y)) ∈ ch₀.source from hON.2)]
            exact hy.2
          have hchi_sm : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ chi (ch₀.symm (p_map y)) :=
            (contMDiffOn_chart (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center i) (n := ∞)).contMDiffAt
              (chi.open_source.mem_nhds hsrci)
          exact contMDiffAt_iff_contDiffAt.mp (hchi_sm.comp (p_map y) hsymm_sm)
        have hdT_sm : ContDiffAt ℝ ∞ (fun q : V => fderiv ℝ T_tr q w₀) (p_map y) :=
          (hT_sm.fderiv_right (by simp)).clm_apply contDiffAt_const
        have hframe_sm : ContDiffAt ℝ ∞
            (fun t => χ (φ₀ (ψ_map t)) * M₁.H.frame (fderiv ℝ T_tr (p_map t) w₀) j) y :=
          hχ_comp.mul (((ContinuousLinearMap.proj j).comp M₁.H.frame.toContinuousLinearMap).contDiff.contDiffAt.comp y
            (hdT_sm.comp y hp_sm))
        refine hframe_sm.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (hU_ov_open.mem_nhds hy_ov)] with t ht
          have hxt0 : a.u (a.domain.curve.ν (ψ_map t)) ∈ ch₀.source := ht.2.2
          have hxti : a.u (a.domain.curve.ν (ψ_map t)) ∈ chi.source := ht.1.2
          change M₁.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) chi (a.u (a.domain.curve.ν (ψ_map t)))
            (s (a.domain.curve.ν (ψ_map t)))) j = _
          rw [hs_on (ψ_map t) ht.2, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
          congr 1
          have hmd_chi : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) chi (a.u (a.domain.curve.ν (ψ_map t))) :=
            ((contMDiffOn_chart (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center i) (n := ∞)).mdifferentiableOn
              (by simp) _ hxti).mdifferentiableAt (chi.open_source.mem_nhds hxti)
          have hmd_symm : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) ch₀.symm (p_map t) :=
            ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center i₀) (n := ∞)).mdifferentiableOn
              (by simp) _ (ch₀.map_source hxt0)).mdifferentiableAt
              (ch₀.open_target.mem_nhds (ch₀.map_source hxt0))
          have hcomp : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chi ∘ ch₀.symm) (p_map t) w₀ =
              mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) chi (a.u (a.domain.curve.ν (ψ_map t)))
                (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch₀.symm (p_map t) w₀) := by
            have h1 := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V)) (p_map t)
              (by rwa [ch₀.left_inv hxt0]) hmd_symm
            have h2 := congrArg (fun L => L w₀) h1
            dsimp only [ContinuousLinearMap.comp_apply] at h2
            rwa [ch₀.left_inv hxt0] at h2
          have hmf_fd : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chi ∘ ch₀.symm) (p_map t) w₀ =
              fderiv ℝ T_tr (p_map t) w₀ := by
            rw [mfderiv_eq_fderiv]; rfl
          rw [← hcomp, hmf_fd]
        · have hxt0 : a.u (a.domain.curve.ν (ψ_map y)) ∈ ch₀.source := hON.2
          have hxti : a.u (a.domain.curve.ν (ψ_map y)) ∈ chi.source := hy.2
          change M₁.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) chi (a.u (a.domain.curve.ν (ψ_map y)))
            (s (a.domain.curve.ν (ψ_map y)))) j = _
          rw [hs_on (ψ_map y) hON, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
          congr 1
          have hmd_chi : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) chi (a.u (a.domain.curve.ν (ψ_map y))) :=
            ((contMDiffOn_chart (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center i) (n := ∞)).mdifferentiableOn
              (by simp) _ hxti).mdifferentiableAt (chi.open_source.mem_nhds hxti)
          have hmd_symm : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) ch₀.symm (p_map y) :=
            ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (H := V) (x := M₁.H.center i₀) (n := ∞)).mdifferentiableOn
              (by simp) _ (ch₀.map_source hxt0)).mdifferentiableAt
              (ch₀.open_target.mem_nhds (ch₀.map_source hxt0))
          have hcomp : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chi ∘ ch₀.symm) (p_map y) w₀ =
              mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) chi (a.u (a.domain.curve.ν (ψ_map y)))
                (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch₀.symm (p_map y) w₀) := by
            have h1 := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V)) (p_map y)
              (by rwa [ch₀.left_inv hxt0]) hmd_symm
            have h2 := congrArg (fun L => L w₀) h1
            dsimp only [ContinuousLinearMap.comp_apply] at h2
            rwa [ch₀.left_inv hxt0] at h2
          have hmf_fd : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chi ∘ ch₀.symm) (p_map y) w₀ =
              fderiv ℝ T_tr (p_map y) w₀ := by
            rw [mfderiv_eq_fderiv]; rfl
          rw [← hcomp, hmf_fd]
      · -- Identically 0 near y because φi.symm y ∉ φ₀.symm '' tsupport χ
        let K_N : Set a.domain.curve.N := φ₀.symm '' tsupport χ
        have hK_sub_t : tsupport χ ⊆ φ₀.target := fun t ht => (hχ.2.2 ht).1
        have hK_comp : IsCompact K_N :=
          hχ.2.1.image_of_continuousOn (φ₀.continuousOn_invFun.mono hK_sub_t)
        have hK_closed : IsClosed K_N := hK_comp.isClosed
        have hy_notK : φi.symm y ∈ K_Nᶜ := by
          rintro ⟨q, hq, heq⟩
          exact hON (heq ▸ (hχ.2.2 hq).2)
        have hopen_off : IsOpen (φi.target ∩ φi.symm ⁻¹' K_Nᶜ) :=
          φi.continuousOn_invFun.isOpen_inter_preimage φi.open_target hK_closed.isOpen_compl
        refine (contDiffAt_const (c := (0 : ℝ))).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (hopen_off.mem_nhds ⟨hy.1, hy_notK⟩)] with t ht
          change M₁.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) chi (a.u (a.domain.curve.ν (φi.symm t)))
            (s (a.domain.curve.ν (φi.symm t)))) j = 0
          by_cases htON : φi.symm t ∈ O_N
          · have hχ0 : χ (φ₀ (φi.symm t)) = 0 := by
              by_contra hne
              have hts : φ₀ (φi.symm t) ∈ tsupport χ := subset_closure hne
              exact ht.2 ⟨φ₀ (φi.symm t), hts, φ₀.left_inv htON.1.1.1⟩
            rw [hs_on _ htON, hχ0, zero_smul, map_zero, map_zero, Pi.zero_apply]
          · rw [hs_off _ htON, map_zero, map_zero, Pi.zero_apply]
        · change M₁.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) chi (a.u (a.domain.curve.ν (φi.symm y)))
            (s (a.domain.curve.ν (φi.symm y)))) j = 0
          rw [hs_off _ hON, map_zero, map_zero, Pi.zero_apply]
    refine ⟨?_, ?_⟩
    · have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
      rw [h2]
      exact isChartSobolev_of_smoothOn (M₁.H.isOpen i) hO_i_open (M₁.H.compact i).1
        subset_closure hK_sub (fun m => contDiffOn_infty.1 hsmooth_Oi m) k'
    · exact hsmooth_Oi.continuousOn.mono (subset_closure.trans hK_sub)
  obtain ⟨u, hu⟩ := hs_mem
  refine ⟨u, ?_, ?_⟩
  · rw [hu, hs_on z₀ hz₀_ON, hχ_y0, one_smul]
    exact mfderiv_chartAt_symm_comp (M₁.H.center i₀) (a.u (a.domain.curve.ν z₀)) hu0_src v₀
  · intro z hzW
    rw [hu]
    exact hs_off z (fun hON => hzW hON.1.1.2)

end BumpSpan

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat
