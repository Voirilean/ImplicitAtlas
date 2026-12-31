import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergyCylGapSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.Uniqueness

/-!
# Finiteness and Diagonal-Neighborhood Separation of Vertex Uncapped Orbits

For a Floer Hamiltonian simplex `σ` and a vertex `v`, every uncapped 1-periodic orbit
`γ : UncappedOrbit σ v` is uniquely determined by `γ.loop 0`, which is a fixed point of the
nondegenerate time-1 map `(σ.flow v).evolution 1`. Compactness of `X` and nondegeneracy imply that
the set of fixed points is finite; hence any open neighborhood `N` of `Set.diagonal X` can be
shrunk to an open neighborhood `W ⊆ N` of `Set.diagonal X` that separates `γ₁.angleLoop 0` and
`γ₂.angleLoop 0` whenever `γ₁.angleLoop ≠ γ₂.angleLoop`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence (t2_normed)

attribute [local instance 2000] t2_normed

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Package the vertex Hamiltonian `σ.hamiltonian (vertex v)` as an `HF.Hamiltonian M`. -/
def vertexHamiltonian (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)) :
    Hamiltonian M where
  value := σ.hamiltonian (AN.FloerSimplex.vertex v)
  smooth := by
    letI := M.symp.manifold
    obtain ⟨F, hF, hFeq⟩ := σ.hamiltonian_smooth
    have hcomp : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : X × ℝ => F ((AN.FloerSimplex.vertex v).val, p)) :=
      hF.comp_contMDiff (ContMDiff.prod_mk contMDiff_const contMDiff_id)
        (fun p => ⟨(AN.FloerSimplex.vertex v).property, mem_univ p⟩)
    have hfun : (fun p : X × ℝ =>
          σ.hamiltonian (AN.FloerSimplex.vertex v) p.1 (p.2 : AN.FloerTime)) =
        (fun p : X × ℝ => F ((AN.FloerSimplex.vertex v).val, p)) :=
      funext fun p => (hFeq (AN.FloerSimplex.vertex v) p.1 p.2).symm
    rw [hfun]
    exact hcomp

/-- Every uncapped orbit at vertex `v` agrees with `(σ.flow v).evolution` on `[0, 1]`. -/
theorem uncappedOrbit_eq_evolution (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    (γ : UncappedOrbit σ v) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ.loop (t : AN.FloerTime) = (σ.flow v).evolution t (γ.loop 0) := by
  have h0 : γ.loop ((0 : ℝ) : AN.FloerTime) = (σ.flow v).evolution 0 (γ.loop 0) := by
    rw [(σ.flow v).initial]
    rfl
  exact floerSolution_eq_on_Icc M (vertexHamiltonian σ v) zero_le_one
    (fun t _ => γ.ode t) ((σ.flow v).solves (γ.loop 0)) h0

/-- The basepoint `γ.loop 0` of an uncapped orbit at vertex `v` is fixed by the time-1 flow. -/
theorem uncappedOrbit_eval_zero_fixed (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    (γ : UncappedOrbit σ v) :
    (σ.flow v).evolution 1 (γ.loop 0) = γ.loop 0 := by
  have h1 := uncappedOrbit_eq_evolution σ v γ 1 ⟨zero_le_one, le_rfl⟩
  have hper : ((1 : ℝ) : AN.FloerTime) = (0 : AN.FloerTime) := AddCircle.coe_period (1 : ℝ)
  rw [hper] at h1
  exact h1.symm

/-- Uncapped orbits at vertex `v` are uniquely determined by their value at `0`. -/
theorem uncappedOrbit_loop_eq_of_zero_eq (σ : AN.FloerHamiltonianSimplex M.symp n)
    (v : Fin (n + 1)) {γ₁ γ₂ : UncappedOrbit σ v} (h0 : γ₁.loop 0 = γ₂.loop 0) :
    γ₁.angleLoop = γ₂.angleLoop := by
  funext t
  change γ₁.loop (AN.unitCircleToAngle.symm t) = γ₂.loop (AN.unitCircleToAngle.symm t)
  set τ : AN.FloerTime := AN.unitCircleToAngle.symm t
  set r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 τ).val
  have hr_ico : r ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 τ).property
  have hr_icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr_ico.1, by linarith [hr_ico.2]⟩
  have hr_coe : (r : AN.FloerTime) = τ := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply τ
  rw [← hr_coe, uncappedOrbit_eq_evolution σ v γ₁ r hr_icc,
    uncappedOrbit_eq_evolution σ v γ₂ r hr_icc, h0]

omit [FiniteDimensional ℝ E] in
/-- `γ.angleLoop 0 = γ.loop 0`. -/
theorem uncappedOrbit_angleLoop_zero (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    (γ : UncappedOrbit σ v) :
    γ.angleLoop 0 = γ.loop 0 := by
  unfold UncappedOrbit.angleLoop
  rw [map_zero]

/-- Fixed points of a nondegenerate smooth self-map on a closed manifold are isolated. -/
theorem exists_isolated_nbhd_fixed (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    {x₀ : X} (hx₀ : (σ.flow v).evolution 1 x₀ = x₀) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U, (σ.flow v).evolution 1 x = x → x = x₀ := by
  letI := M.symp.manifold
  set f : X → X := (σ.flow v).evolution 1
  have hf_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := (σ.flow v).timeOne_smooth
  set c := extChartAt 𝓘(ℝ, E) x₀
  set y₀ : E := c x₀
  set F : E → E := writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x₀ f
  have hF_eq : ∀ y : E, F y = c (f (c.symm y)) := by
    intro y
    change extChartAt 𝓘(ℝ, E) (f x₀) (f (c.symm y)) = c (f (c.symm y))
    rw [hx₀]
  have hF_diff : ContDiffAt ℝ ∞ F y₀ := by
    have h1 := (contMDiffAt_iff.mp (hf_smooth.contMDiffAt (x := x₀))).2
    simpa [F, y₀, c, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] using h1
  have hF_fderiv : HasFDerivAt F (fderiv ℝ F y₀) y₀ :=
    (hF_diff.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  set L : E →L[ℝ] E := fderiv ℝ F y₀
  have hL_eq : L = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x₀ := by
    have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f x₀ :=
      hf_smooth.mdifferentiable (by exact_mod_cast le_top) x₀
    rw [mfderiv, if_pos hmd]
    simp [L, F, y₀, c, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  set A : E →L[ℝ] E := L - ContinuousLinearMap.id ℝ E
  have hA_inj : Function.Injective A.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    have hLw : L w = w := sub_eq_zero.mp hw
    rw [hL_eq] at hLw
    exact (σ.flow v).nondegenerate x₀ hx₀ w (by simpa using hLw)
  have hA_bij : Function.Bijective A.toLinearMap :=
    ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩
  let Ae : E ≃L[ℝ] E := (LinearEquiv.ofBijective A.toLinearMap hA_bij).toContinuousLinearEquiv
  have hAe_apply : ∀ w : E, Ae w = A w := fun _ => rfl
  set g : E → E := fun y => F y - y
  have hg_fderiv : HasFDerivAt g A y₀ := hF_fderiv.sub (hasFDerivAt_id y₀)
  have hg_y0 : g y₀ = 0 := by
    simp [g, hF_eq, y₀, c, hx₀]
  set ε : ℝ := (2 * (‖(Ae.symm : E →L[ℝ] E)‖ + 1))⁻¹
  have hε_pos : 0 < ε := by positivity
  have hbound : ∀ᶠ y in 𝓝 y₀, ‖g y - g y₀ - A (y - y₀)‖ ≤ ε * ‖y - y₀‖ :=
    hg_fderiv.isLittleO.bound hε_pos
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨r, hr_pos, hr_bound⟩ := hbound
  set U : Set X := c.source ∩ c ⁻¹' (Metric.ball y₀ r)
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E)) x₀).isOpen_inter_preimage
      (isOpen_extChartAt_source x₀) Metric.isOpen_ball
  have hx₀_U : x₀ ∈ U := ⟨mem_extChartAt_source x₀, by simp [y₀, hr_pos]⟩
  refine ⟨U, hU_open, hx₀_U, fun x hx hfx => ?_⟩
  have hcx_ball : c x ∈ Metric.ball y₀ r := hx.2
  have hdist : dist (c x) y₀ < r := hcx_ball
  have hgb : ‖g (c x) - g y₀ - A (c x - y₀)‖ ≤ ε * ‖c x - y₀‖ := hr_bound hdist
  have hgcx : g (c x) = 0 := by
    rw [show g (c x) = c (f (c.symm (c x))) - c x from by simp [g, hF_eq]]
    rw [c.left_inv hx.1, hfx, sub_self]
  rw [hgcx, hg_y0, sub_zero, zero_sub, norm_neg] at hgb
  have hinv : ‖c x - y₀‖ ≤ ‖(Ae.symm : E →L[ℝ] E)‖ * ‖A (c x - y₀)‖ := by
    have h1 : (Ae.symm : E →L[ℝ] E) (A (c x - y₀)) = c x - y₀ := by
      change Ae.symm (A (c x - y₀)) = c x - y₀
      rw [← hAe_apply]
      exact Ae.symm_apply_apply _
    calc ‖c x - y₀‖ = ‖(Ae.symm : E →L[ℝ] E) (A (c x - y₀))‖ := by rw [h1]
      _ ≤ ‖(Ae.symm : E →L[ℝ] E)‖ * ‖A (c x - y₀)‖ :=
        ContinuousLinearMap.le_opNorm (Ae.symm : E →L[ℝ] E) _
  have hprod_le : ‖(Ae.symm : E →L[ℝ] E)‖ * ε ≤ 1 / 2 := by
    have hden_pos : 0 < 2 * (‖(Ae.symm : E →L[ℝ] E)‖ + 1) := by positivity
    rw [show ε = (2 * (‖(Ae.symm : E →L[ℝ] E)‖ + 1))⁻¹ from rfl, ← div_eq_mul_inv,
      div_le_iff₀ hden_pos]
    nlinarith [norm_nonneg (Ae.symm : E →L[ℝ] E)]
  have hnorm_le : ‖c x - y₀‖ ≤ (1 / 2) * ‖c x - y₀‖ := by
    calc ‖c x - y₀‖
        ≤ ‖(Ae.symm : E →L[ℝ] E)‖ * (ε * ‖c x - y₀‖) :=
          hinv.trans (mul_le_mul_of_nonneg_left hgb (norm_nonneg _))
      _ = (‖(Ae.symm : E →L[ℝ] E)‖ * ε) * ‖c x - y₀‖ := by ring
      _ ≤ (1 / 2) * ‖c x - y₀‖ :=
          mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
  have hzero : ‖c x - y₀‖ = 0 := by linarith [norm_nonneg (c x - y₀)]
  have hceq : c x = c x₀ := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact c.injOn hx.1 (mem_extChartAt_source x₀) hceq

/-- The set of fixed points of `(σ.flow v).evolution 1` is finite. -/
theorem finite_fixedPoints_timeOne (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)) :
    { x : X | (σ.flow v).evolution 1 x = x }.Finite := by
  letI := M.symp.manifold
  letI := M.compact
  letI := M.hausdorff
  set Fix : Set X := { x : X | (σ.flow v).evolution 1 x = x }
  have hFix_closed : IsClosed Fix :=
    isClosed_eq ((σ.flow v).timeOne_smooth.continuous) continuous_id
  have hFix_compact : IsCompact Fix := hFix_closed.isCompact
  choose U hU_open hU_mem hU_iso using fun (x : Fix) =>
    exists_isolated_nbhd_fixed σ v x.property
  have hcover : Fix ⊆ ⋃ x : Fix, U x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hU_mem ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hFix_compact.elim_finite_subcover U hU_open hcover
  have hsub : Fix ⊆ (t.image Subtype.val : Set X) := by
    intro x hx
    have hmem := ht hx
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨y, hy_t, hx_Uy⟩ := hmem
    have hxy : x = y.val := hU_iso y x hx_Uy hx
    rw [hxy]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hy_t)
  exact (Finset.finite_toSet _).subset hsub

/-- Shrink an open diagonal neighborhood `N` to an open diagonal neighborhood `W ⊆ N` that
separates the `t = 0` values of all distinct uncapped orbits at vertex `v`. -/
theorem exists_orbit_separating_nbhd (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    {N : Set (X × X)} (hN_open : IsOpen N) (hN_diag : Set.diagonal X ⊆ N) :
    ∃ W : Set (X × X), IsOpen W ∧ Set.diagonal X ⊆ W ∧ W ⊆ N ∧
      ∀ (γ₁ γ₂ : UncappedOrbit σ v), γ₁.angleLoop ≠ γ₂.angleLoop →
        ∀ x : X, ¬ ((x, γ₁.angleLoop 0) ∈ W ∧ (x, γ₂.angleLoop 0) ∈ W) := by
  haveI : T2Space X := M.hausdorff
  haveI : T1Space X := T2Space.t1Space
  set S : Finset X := (finite_fixedPoints_timeOne σ v).toFinset
  have hS_mem : ∀ γ : UncappedOrbit σ v, γ.loop 0 ∈ S := fun γ =>
    (finite_fixedPoints_timeOne σ v).mem_toFinset.mpr (uncappedOrbit_eval_zero_fixed σ v γ)
  have hpair : ∀ p : X × X, p.1 ≠ p.2 →
      ∃ Wp : Set (X × X), IsOpen Wp ∧ Set.diagonal X ⊆ Wp ∧
        ∀ x : X, ¬ ((x, p.1) ∈ Wp ∧ (x, p.2) ∈ Wp) := by
    intro p hp
    obtain ⟨U, V, hU, hV, hp1, hp2, hUV⟩ := t2_separation hp
    set C : Set X := ({p.1, p.2} : Set X)ᶜ
    have hC_open : IsOpen C := ((isClosed_singleton.union isClosed_singleton).isOpen_compl)
    refine ⟨(U ×ˢ U) ∪ (V ×ˢ V) ∪ (C ×ˢ C),
      ((hU.prod hU).union (hV.prod hV)).union (hC_open.prod hC_open), ?_, ?_⟩
    · rintro ⟨x, y⟩ hxy
      have heq : x = y := hxy
      subst heq
      by_cases h1 : x = p.1
      · subst h1; exact Or.inl (Or.inl ⟨hp1, hp1⟩)
      · by_cases h2 : x = p.2
        · subst h2; exact Or.inl (Or.inr ⟨hp2, hp2⟩)
        · exact Or.inr ⟨by simp [C, h1, h2], by simp [C, h1, h2]⟩
    · intro x ⟨hx1, hx2⟩
      have hxU : x ∈ U := by
        rcases hx1 with (⟨h1, _⟩ | ⟨_, h2⟩) | ⟨_, h3⟩
        · exact h1
        · exact (Set.disjoint_left.mp hUV hp1 h2).elim
        · exact (h3 (Or.inl rfl)).elim
      have hxV : x ∈ V := by
        rcases hx2 with (⟨_, h1⟩ | ⟨h2, _⟩) | ⟨_, h3⟩
        · exact (Set.disjoint_left.mp hUV h1 hp2).elim
        · exact h2
        · exact (h3 (Or.inr rfl)).elim
      exact Set.disjoint_left.mp hUV hxU hxV
  choose Wp hWp_open hWp_diag hWp_sep using hpair
  set W : Set (X × X) := N ∩ ⋂ p ∈ S.offDiag,
    if h : p.1 ≠ p.2 then Wp p h else Set.univ
  refine ⟨W, ?_, ?_, Set.inter_subset_left, ?_⟩
  · refine hN_open.inter (isOpen_biInter_finset fun p _ => ?_)
    split_ifs with h
    · exact hWp_open p h
    · exact isOpen_univ
  · refine Set.subset_inter hN_diag (Set.subset_iInter₂ fun p _ => ?_)
    split_ifs with h
    · exact hWp_diag p h
    · exact Set.subset_univ _
  · intro γ₁ γ₂ hne x ⟨h1, h2⟩
    have h0ne : γ₁.loop 0 ≠ γ₂.loop 0 := fun h0 =>
      hne (uncappedOrbit_loop_eq_of_zero_eq σ v h0)
    have hmem_off : (γ₁.loop 0, γ₂.loop 0) ∈ S.offDiag :=
      Finset.mem_offDiag.mpr ⟨hS_mem γ₁, hS_mem γ₂, h0ne⟩
    have h1' : (x, γ₁.loop 0) ∈ Wp (γ₁.loop 0, γ₂.loop 0) h0ne := by
      have hm := Set.mem_iInter₂.mp h1.2 (γ₁.loop 0, γ₂.loop 0) hmem_off
      rw [dif_pos h0ne] at hm
      rwa [uncappedOrbit_angleLoop_zero] at hm
    have h2' : (x, γ₂.loop 0) ∈ Wp (γ₁.loop 0, γ₂.loop 0) h0ne := by
      have hm := Set.mem_iInter₂.mp h2.2 (γ₁.loop 0, γ₂.loop 0) hmem_off
      rw [dif_pos h0ne] at hm
      rwa [uncappedOrbit_angleLoop_zero] at hm
    exact hWp_sep (γ₁.loop 0, γ₂.loop 0) h0ne x ⟨h1', h2'⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose
end
