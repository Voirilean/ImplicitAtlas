import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev
import ImplicitAtlas.Impl.Full.GW.VerticalCover.Main
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Main
import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main
import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages

/-!
# High-regularity smooth-lift chart and localized smooth bump sections

1. `exists_smooth_lift_chart`: from `AtlasRegularityStages.Construction data β`, extract a
   high-regularity `W^{k₁, 2}` model `M₁` and chart `b₁` whose lift `b₁.φ` is `C^l` jointly in
   `(z, t) ∈ C̃ × b₁.radius`.
2. `exists_bump_section`: given any non-special point `p₀ ∈ C`, an open neighbourhood `W_N ⊆ C̃`
   of its unique branch `z₀`, and a tangent vector `vec₀ ∈ T_{u(p₀)} X`, build a smooth section
   `v : M.U` with `M.ξ v p₀ = vec₀` and `M.ξ v c = 0` outside `ν '' W_N`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Filter Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

section SmoothLiftChart

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {Idx : Type}

/-- From `Construction data β`, produce a `W^{k₁, 2}` model and chart whose lift is `C^l`. -/
theorem exists_smooth_lift_chart (data : Idx → ThickeningDatum g n atlas J)
    (hC : AtlasRegularityStages.Construction data β)
    (A : Finset Idx) (a : StableThickened J β (FinFam data A)) (l : ℕ) :
    ∃ (k₁ : ℕ) (M₁ : Model a.val k₁ 2) (b₁ : Chart M₁),
      ContDiffOn ℝ l b₁.F (b₁.radius ×ˢ Set.univ) ∧
      ∀ i, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U))
        𝓘(ℝ, DM.TotalModel g (n + (FinFam data A i).r)) l
        (fun q : a.val.domain.curve.N × M₁.U => b₁.φ q.2 i (a.val.domain.curve.ν q.1))
        (Set.univ ×ˢ b₁.radius) := by
  obtain ⟨k₀, hk₀⟩ := hC A a 2 (by norm_num) l
  let k₁ : ℕ := max k₀ 3
  have hk₁_ge : k₁ ≥ k₀ := le_max_left _ _
  have hk₁_3 : (3 : ℕ) ≤ k₁ := le_max_right _ _
  have hord : EL.evaluationOrder k₁ 1 2 := by
    refine ⟨by norm_num, ?_⟩
    have h3 : (3 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁_3
    norm_num
    linarith
  obtain ⟨H, _, _⟩ := Vertical.exists_cover a.val
  obtain ⟨M, _⟩ := Vertical.exists_model a.val H k₁ 2 hord
  obtain ⟨c, O, hO, h0, hexp⟩ := Vertical.exists_coordinates M
  have hprep : AtlasRegularityStages.Prepared a.val k₁ 2 := ⟨M, c, O, hO, h0, hexp⟩
  obtain ⟨M₁, b₁, hF, hφ⟩ := hk₀ k₁ hk₁_ge hprep
  exact ⟨k₁, M₁, b₁, hF, hφ⟩

end SmoothLiftChart

section BumpSection

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- The branch points `ν⁻¹(nodes)` form a finite (hence closed) subset of `C̃`. -/
theorem branchPoints_finite (Γ : NodalCurve) : Γ.branchPoints.Finite := by
  have hsub : Γ.branchPoints ⊆ ⋃ c ∈ Γ.nodes, Γ.ν ⁻¹' {c} := by
    intro z ⟨w, hne, heq⟩
    exact mem_biUnion ⟨z, w, hne, rfl, heq.symm⟩ rfl
  refine (Γ.nodes_finite.biUnion fun c _ => ?_).subset hsub
  by_cases hne : (Γ.ν ⁻¹' {c}).Nonempty
  · obtain ⟨z₁, hz₁⟩ := hne
    by_cases h2 : ∃ z₂, z₂ ≠ z₁ ∧ Γ.ν z₂ = c
    · obtain ⟨z₂, hz₂_ne, hz₂⟩ := h2
      refine (Set.toFinite ({z₁, z₂} : Set Γ.N)).subset fun z hz => ?_
      rcases Γ.fibre_le_two z₁ z₂ z (hz₁.trans hz₂.symm) (hz₁.trans hz.symm) with h | h | h
      · exact absurd h.symm hz₂_ne
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · refine (Set.finite_singleton z₁).subset fun z hz => ?_
      by_contra hne'
      exact h2 ⟨z, hne', hz⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- Build a localized smooth section `v : M.U` matching a prescribed tangent vector `vec₀` at a
non-special point `p₀ ∈ C` and vanishing outside `ν '' W_N`. -/
theorem exists_bump_section {k : ℕ} {p : ℝ} (M : Model a k p)
    (p₀ : a.domain.curve.C) (hp₀ : p₀ ∉ specialPoints a.domain)
    (W_N : Set a.domain.curve.N) (hW_open : IsOpen W_N)
    (hz₀_W : branchAt a.domain p₀ ∈ W_N)
    (vec₀ : TangentSpace 𝓘(ℝ, V) (a.u p₀)) :
    ∃ v : M.U, M.ξ v p₀ = vec₀ ∧
      ∀ c : a.domain.curve.C, c ∉ a.domain.curve.ν '' W_N → M.ξ v c = 0 := by
  classical
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) := a.smooth
  set z₀ := branchAt a.domain p₀
  have hνz₀ : a.domain.curve.ν z₀ = p₀ := branchAt_spec a.domain p₀
  obtain ⟨i₀, hz₀_src, hx₀_core⟩ := M.H.covers z₀
  set x₀ := M.H.coord i₀ z₀
  set c_i₀ := chartAt V (M.H.center i₀)
  have hbp_closed : IsClosed a.domain.curve.branchPoints :=
    (branchPoints_finite a.domain.curve).isClosed
  have hz₀_nbp : z₀ ∉ a.domain.curve.branchPoints := by
    rintro ⟨w, hne, heq⟩
    exact hp₀ (Or.inl ⟨z₀, w, hne, hνz₀, heq.symm.trans hνz₀⟩)
  let U_x : Set PlaneCoord :=
    M.H.core i₀ ∩ (M.H.coord i₀).symm ⁻¹' (W_N ∩ a.domain.curve.branchPointsᶜ)
  have hUx_open : IsOpen U_x := by
    have h1 : IsOpen ((M.H.coord i₀).target ∩
        (M.H.coord i₀).symm ⁻¹' (W_N ∩ a.domain.curve.branchPointsᶜ)) :=
      (M.H.coord i₀).continuousOn_symm.isOpen_inter_preimage (M.H.coord i₀).open_target
        (hW_open.inter hbp_closed.isOpen_compl)
    have hsub : M.H.core i₀ ⊆ (M.H.coord i₀).target :=
      subset_closure.trans (M.H.compact i₀).2
    have heq : U_x = M.H.core i₀ ∩ ((M.H.coord i₀).target ∩
        (M.H.coord i₀).symm ⁻¹' (W_N ∩ a.domain.curve.branchPointsᶜ)) := by
      ext y; constructor
      · rintro ⟨hy1, hy2⟩; exact ⟨hy1, hsub hy1, hy2⟩
      · rintro ⟨hy1, _, hy2⟩; exact ⟨hy1, hy2⟩
    rw [heq]
    exact (M.H.isOpen i₀).inter h1
  have hx₀_Ux : x₀ ∈ U_x := by
    refine ⟨hx₀_core, ?_⟩
    have hinv : (M.H.coord i₀).symm x₀ = z₀ := (M.H.coord i₀).left_inv hz₀_src
    rw [Set.mem_preimage, hinv]
    exact ⟨hz₀_W, hz₀_nbp⟩
  obtain ⟨r, hr_pos, hball_Ux⟩ := Metric.isOpen_iff.mp hUx_open x₀ hx₀_Ux
  -- Use `r / 2` as the outer radius of `ContDiffBump` so `closedBall x₀ (r/2) ⊆ ball x₀ r ⊆ U_x`.
  let B : ContDiffBump x₀ :=
    ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hcb_sub : Metric.closedBall x₀ (r / 2) ⊆ U_x :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball_Ux
  have hB_supp : tsupport B ⊆ Metric.closedBall x₀ (r / 2) :=
    closure_minimal (B.support_eq.subset.trans Metric.ball_subset_closedBall)
      (isCompact_closedBall x₀ (r / 2)).isClosed
  -- Target vector in `V` coordinates of `c_i₀`.
  let w₀ : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i₀ (a.u p₀) vec₀
  -- Define section on normalization `N`.
  let s_N : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)) :=
    fun z =>
      if z ∈ (M.H.coord i₀).source ∧ M.H.coord i₀ z ∈ Metric.ball x₀ r then
        B (M.H.coord i₀ z) •
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i₀.symm (c_i₀ (a.u (a.domain.curve.ν z))) w₀
      else 0
  -- Descend to `C`: unique preimage on the ball since `ball x₀ r ⊆ U_x` avoids branch points.
  let s : Directions a := fun c =>
    if hc : ∃ z : a.domain.curve.N, a.domain.curve.ν z = c ∧
        z ∈ (M.H.coord i₀).source ∧ M.H.coord i₀ z ∈ Metric.ball x₀ r then
      (congrArg (fun q => TangentSpace 𝓘(ℝ, V) (a.u q)) hc.choose_spec.1) ▸ s_N hc.choose
    else 0
  have hs_eq : ∀ z : a.domain.curve.N, s (a.domain.curve.ν z) = s_N z := by
    intro z
    by_cases hz : z ∈ (M.H.coord i₀).source ∧ M.H.coord i₀ z ∈ Metric.ball x₀ r
    · have hex : ∃ z' : a.domain.curve.N, a.domain.curve.ν z' = a.domain.curve.ν z ∧
          z' ∈ (M.H.coord i₀).source ∧ M.H.coord i₀ z' ∈ Metric.ball x₀ r := ⟨z, rfl, hz⟩
      have huniq : hex.choose = z := by
        by_contra hne
        have hnbp : z ∉ a.domain.curve.branchPoints := by
          have := (hball_Ux hz.2).2.2
          rwa [(M.H.coord i₀).left_inv hz.1] at this
        exact hnbp ⟨hex.choose, Ne.symm hne, hex.choose_spec.1.symm⟩
      dsimp only [s]
      rw [dif_pos hex]
      have hcast : ∀ (w : a.domain.curve.N) (hw : a.domain.curve.ν w = a.domain.curve.ν z),
          w = z → (congrArg (fun q => TangentSpace 𝓘(ℝ, V) (a.u q)) hw) ▸ s_N w = s_N z := by
        rintro w hw rfl; rfl
      exact hcast hex.choose hex.choose_spec.1 huniq
    · have hnex : ¬ ∃ z' : a.domain.curve.N, a.domain.curve.ν z' = a.domain.curve.ν z ∧
          z' ∈ (M.H.coord i₀).source ∧ M.H.coord i₀ z' ∈ Metric.ball x₀ r := by
        rintro ⟨z', hν', hz'_src, hz'_ball⟩
        have hnbp : z' ∉ a.domain.curve.branchPoints := by
          have := (hball_Ux hz'_ball).2.2
          rwa [(M.H.coord i₀).left_inv hz'_src] at this
        have heq' : z' = z := by
          by_contra hne
          exact hnbp ⟨z, hne, hν'⟩
        subst heq'
        exact hz ⟨hz'_src, hz'_ball⟩
      dsimp only [s, s_N]
      rw [dif_neg hnex, if_neg hz]
  -- Value at `p₀`.
  have hs_p₀ : s p₀ = vec₀ := by
    have hmem : z₀ ∈ (M.H.coord i₀).source ∧ M.H.coord i₀ z₀ ∈ Metric.ball x₀ r :=
      ⟨hz₀_src, Metric.mem_ball_self hr_pos⟩
    have hB1 : B (M.H.coord i₀ z₀) = 1 :=
      B.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    have hfit : a.u p₀ ∈ c_i₀.source := by
      have := M.H.fits i₀ x₀ (subset_closure hx₀_core)
      rwa [(M.H.coord i₀).left_inv hz₀_src, hνz₀] at this
    have hinv_d : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i₀.symm (c_i₀ (a.u p₀)) w₀ = vec₀ := by
      have hev : c_i₀.symm ∘ c_i₀ =ᶠ[𝓝 (a.u p₀)] id :=
        Filter.eventually_of_mem (c_i₀.open_source.mem_nhds hfit) fun q hq => c_i₀.left_inv hq
      have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c_i₀.symm (c_i₀ (a.u p₀)) :=
        (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c_i₀.open_target.mem_nhds (c_i₀.map_source hfit))
      have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c_i₀ (a.u p₀) :=
        (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c_i₀.open_source.mem_nhds hfit)
      have hcid : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i₀.symm (c_i₀ (a.u p₀))).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i₀ (a.u p₀)) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) (a.u p₀)) := by
        rw [← mfderiv_comp (a.u p₀) hd1 hd2, hev.mfderiv_eq, mfderiv_id]
      exact congrArg (fun L => L vec₀) hcid
    have hEq : s (a.domain.curve.ν z₀) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i₀.symm (c_i₀ (a.u (a.domain.curve.ν z₀))) w₀ := by
      rw [hs_eq z₀]
      dsimp only [s_N]
      rw [if_pos hmem, hB1, one_smul]
    rw [hνz₀] at hEq
    exact hEq.trans hinv_d
  -- Support condition outside `ν '' W_N`.
  have hs_supp : ∀ c : a.domain.curve.C, c ∉ a.domain.curve.ν '' W_N → s c = 0 := by
    intro c hc
    dsimp only [s]
    rw [dif_neg]
    rintro ⟨z, rfl, hz_src, hz_ball⟩
    have hzW : z ∈ W_N := by
      have := (hball_Ux hz_ball).2.1
      rwa [(M.H.coord i₀).left_inv hz_src] at this
    exact hc ⟨z, hzW, rfl⟩
  -- Smoothness of `M.H.source s i j` on an open neighbourhood of `closure (M.H.core i)`.
  have hsob : M.H.sobolev k p (M.H.source s) := by
    intro i j
    set c_i := chartAt V (M.H.center i)
    let O_i : Set PlaneCoord :=
      (M.H.coord i).target ∩ (M.H.coord i).symm ⁻¹' ((a.u ∘ a.domain.curve.ν) ⁻¹' c_i.source)
    have hOi_open : IsOpen O_i :=
      (M.H.coord i).continuousOn_symm.isOpen_inter_preimage (M.H.coord i).open_target
        (c_i.open_source.preimage hu.continuous)
    have hOi_sub : closure (M.H.core i) ⊆ O_i := fun y hy =>
      ⟨(M.H.compact i).2 hy, M.H.fits i y hy⟩
    let K_N : Set a.domain.curve.N := (M.H.coord i₀).symm '' Metric.closedBall x₀ (r / 2)
    have hK_closed : IsClosed K_N := by
      have hcb_tgt : Metric.closedBall x₀ (r / 2) ⊆ (M.H.coord i₀).target :=
        hcb_sub.trans (Set.inter_subset_left.trans (subset_closure.trans (M.H.compact i₀).2))
      exact ((isCompact_closedBall x₀ (r / 2)).image_of_continuousOn
        ((M.H.coord i₀).continuousOn_symm.mono hcb_tgt)).isClosed
    have hcd : ContDiffOn ℝ k (M.H.source s i j) O_i := by
      intro y hy
      by_cases hyK : (M.H.coord i).symm y ∈ K_N
      · -- Inside the overlap of `coord i` and `coord i₀` on `ball x₀ r`.
        obtain ⟨x', hx'_cb, hx'_eq⟩ := hyK
        have hx'_ball : x' ∈ Metric.ball x₀ r :=
          (Metric.closedBall_subset_ball (by linarith)) hx'_cb
        have hx'_core : x' ∈ M.H.core i₀ := (hcb_sub hx'_cb).1
        have hx'_tgt : x' ∈ (M.H.coord i₀).target :=
          (M.H.compact i₀).2 (subset_closure hx'_core)
        let U_y : Set PlaneCoord :=
          O_i ∩ (M.H.coord i).symm ⁻¹' ((M.H.coord i₀).source ∩
            (M.H.coord i₀) ⁻¹' Metric.ball x₀ r ∩
            (a.u ∘ a.domain.curve.ν) ⁻¹' c_i₀.source)
        have hUy_open : IsOpen U_y := by
          have h1 : IsOpen ((M.H.coord i₀).source ∩ (M.H.coord i₀) ⁻¹' Metric.ball x₀ r) :=
            (M.H.coord i₀).isOpen_inter_preimage Metric.isOpen_ball
          have h2 : IsOpen ((a.u ∘ a.domain.curve.ν) ⁻¹' c_i₀.source) :=
            c_i₀.open_source.preimage hu.continuous
          have h3 : IsOpen ((M.H.coord i).target ∩ (M.H.coord i).symm ⁻¹'
              (((M.H.coord i₀).source ∩ (M.H.coord i₀) ⁻¹' Metric.ball x₀ r) ∩
                (a.u ∘ a.domain.curve.ν) ⁻¹' c_i₀.source)) :=
            (M.H.coord i).continuousOn_symm.isOpen_inter_preimage (M.H.coord i).open_target
              (h1.inter h2)
          have heq : U_y = O_i ∩ ((M.H.coord i).target ∩ (M.H.coord i).symm ⁻¹'
              (((M.H.coord i₀).source ∩ (M.H.coord i₀) ⁻¹' Metric.ball x₀ r) ∩
                (a.u ∘ a.domain.curve.ν) ⁻¹' c_i₀.source)) := by
            ext q; constructor
            · rintro ⟨hq1, hq2⟩; exact ⟨hq1, hq1.1, hq2⟩
            · rintro ⟨hq1, _, hq2⟩; exact ⟨hq1, hq2⟩
          rw [heq]
          exact hOi_open.inter h3
        have hy_Uy : y ∈ U_y := by
          refine ⟨hy, ⟨⟨?_, ?_⟩, ?_⟩⟩
          · rw [← hx'_eq]; exact (M.H.coord i₀).map_target hx'_tgt
          · rw [Set.mem_preimage, ← hx'_eq, (M.H.coord i₀).right_inv hx'_tgt]; exact hx'_ball
          · rw [Set.mem_preimage, Function.comp_apply, ← hx'_eq]
            exact M.H.fits i₀ x' (subset_closure hx'_core)
        -- Local smooth formula on `U_y`.
        let τ : PlaneCoord → PlaneCoord := fun q => M.H.coord i₀ ((M.H.coord i).symm q)
        let ψ : PlaneCoord → V := fun q => c_i₀ (a.u (a.domain.curve.ν ((M.H.coord i).symm q)))
        let χ : V → V := fun v => c_i (c_i₀.symm v)
        have hτ_cd : ContDiffAt ℝ ∞ τ y := by
          have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (M.H.coord i).symm y :=
            (M.H.inv i).contMDiffAt ((M.H.coord i).open_target.mem_nhds hy.1)
          have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (M.H.coord i₀) ((M.H.coord i).symm y) :=
            (M.H.smooth i₀).contMDiffAt ((M.H.coord i₀).open_source.mem_nhds hy_Uy.2.1.1)
          exact (h2.comp y h1).contDiffAt
        have hψ_cd : ContDiffAt ℝ ∞ ψ y := by
          have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (M.H.coord i).symm y :=
            (M.H.inv i).contMDiffAt ((M.H.coord i).open_target.mem_nhds hy.1)
          have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) ((M.H.coord i).symm y) :=
            hu.contMDiffAt
          have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c_i₀ (a.u (a.domain.curve.ν ((M.H.coord i).symm y))) :=
            (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i₀)).contMDiffAt
              (c_i₀.open_source.mem_nhds hy_Uy.2.2)
          exact (h3.comp y (h2.comp y h1)).contDiffAt
        have hχ_cd : ContDiffAt ℝ ∞ χ (ψ y) := by
          have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c_i₀.symm (ψ y) :=
            (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i₀)).contMDiffAt
              (c_i₀.open_target.mem_nhds (c_i₀.map_source hy_Uy.2.2))
          have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c_i (c_i₀.symm (ψ y)) := by
            have hy_src : a.u (a.domain.curve.ν ((M.H.coord i).symm y)) ∈ c_i₀.source := hy_Uy.2.2
            dsimp only [ψ]
            rw [c_i₀.left_inv hy_src]
            exact (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i)).contMDiffAt
              (c_i.open_source.mem_nhds hy.2)
          exact (h2.comp (ψ y) h1).contDiffAt
        let F_loc : PlaneCoord → ℝ := fun q => M.H.frame (B (τ q) • fderiv ℝ χ (ψ q) w₀) j
        have hF_cd : ContDiffAt ℝ ∞ F_loc y := by
          have hBτ : ContDiffAt ℝ ∞ (fun q => B (τ q)) y := B.contDiff.contDiffAt.comp y hτ_cd
          have hfd : ContDiffAt ℝ ∞ (fun q => fderiv ℝ χ (ψ q) w₀) y :=
            ((hχ_cd.fderiv_right (le_refl _)).comp y hψ_cd).clm_apply contDiffAt_const
          exact ((ContinuousLinearMap.proj (R := ℝ) j).comp
            M.H.frame.toContinuousLinearMap).contDiff.contDiffAt.comp y (hBτ.smul hfd)
        refine (hF_cd.of_le (mod_cast le_top)).contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hy
        filter_upwards [nhdsWithin_le_nhds (hUy_open.mem_nhds hy_Uy)] with q hq
        change M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i (a.u (a.domain.curve.ν ((M.H.coord i).symm q)))
          (s (a.domain.curve.ν ((M.H.coord i).symm q)))) j = F_loc q
        rw [hs_eq]
        dsimp only [s_N]
        rw [if_pos ⟨hq.2.1.1, hq.2.1.2⟩, map_smul]
        have hq_src : a.u (a.domain.curve.ν ((M.H.coord i).symm q)) ∈ c_i₀.source := hq.2.2
        have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c_i
            (a.u (a.domain.curve.ν ((M.H.coord i).symm q))) :=
          (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i)).mdifferentiableOn
            (mod_cast le_top) |>.mdifferentiableAt (c_i.open_source.mem_nhds hq.1.2)
        have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c_i₀.symm (ψ q) :=
          (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := M.H.center i₀)).mdifferentiableOn
            (mod_cast le_top) |>.mdifferentiableAt (c_i₀.open_target.mem_nhds (c_i₀.map_source hq_src))
        have hch := mfderiv_comp (ψ q) (by dsimp only [ψ]; rwa [c_i₀.left_inv hq_src]) hd2
        have hpt : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i (a.u (a.domain.curve.ν ((M.H.coord i).symm q)))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i₀.symm (ψ q) w₀) = fderiv ℝ χ (ψ q) w₀ := by
          have h0 := congrArg (fun L => L w₀) hch.symm
          dsimp only [ψ] at h0
          rw [c_i₀.left_inv hq_src] at h0
          simpa [χ, ψ, mfderiv_eq_fderiv] using h0
        dsimp only [F_loc, τ]
        rw [hpt, map_smul]
      · -- Outside `K_N`: identically zero on an open neighbourhood of `y`.
        let U_y : Set PlaneCoord := O_i ∩ (M.H.coord i).symm ⁻¹' K_Nᶜ
        have hUy_open : IsOpen U_y := by
          have h1 : IsOpen ((M.H.coord i).target ∩ (M.H.coord i).symm ⁻¹' K_Nᶜ) :=
            (M.H.coord i).continuousOn_symm.isOpen_inter_preimage (M.H.coord i).open_target
              hK_closed.isOpen_compl
          have heq : U_y = O_i ∩ ((M.H.coord i).target ∩ (M.H.coord i).symm ⁻¹' K_Nᶜ) := by
            ext q; constructor
            · rintro ⟨hq1, hq2⟩; exact ⟨hq1, hq1.1, hq2⟩
            · rintro ⟨hq1, _, hq2⟩; exact ⟨hq1, hq2⟩
          rw [heq]
          exact hOi_open.inter h1
        refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq_of_mem ?_ hy
        filter_upwards [nhdsWithin_le_nhds (hUy_open.mem_nhds ⟨hy, hyK⟩)] with q hq
        change M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i (a.u (a.domain.curve.ν ((M.H.coord i).symm q)))
          (s (a.domain.curve.ν ((M.H.coord i).symm q)))) j = 0
        rw [hs_eq]
        dsimp only [s_N]
        split_ifs with hcond
        · have hB0 : B (M.H.coord i₀ ((M.H.coord i).symm q)) = 0 := by
            by_contra hne
            have hmem : M.H.coord i₀ ((M.H.coord i).symm q) ∈ Metric.closedBall x₀ (r / 2) :=
              hB_supp (subset_tsupport _ hne)
            have hqK : (M.H.coord i).symm q ∈ K_N :=
              ⟨M.H.coord i₀ ((M.H.coord i).symm q), hmem, (M.H.coord i₀).left_inv hcond.1⟩
            exact hq.2 hqK
          rw [hB0, zero_smul, map_zero, map_zero]; rfl
        · rw [map_zero, map_zero]; rfl
    exact ⟨isChartSobolev_of_contDiffOn (M.H.isOpen i) hOi_open (M.H.compact i).1 hOi_sub hcd,
      hcd.continuousOn.mono (subset_closure.trans hOi_sub)⟩
  obtain ⟨v, hv⟩ := (M.source s).mpr hsob
  exact ⟨v, hv ▸ hs_p₀, fun c hc => hv ▸ hs_supp c hc⟩

end BumpSection

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
