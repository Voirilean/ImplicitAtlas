import VirtualFundamentalClass.Specs.VirtualFundamentalClass

open Bundle
open scoped Manifold ContDiff Topology Classical

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.RegPert

theorem exists_chart_bump
    {B : Type} [TopologicalSpace B] [T2Space B] {n : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (U : Set B) (hU : IsOpen U) (x : B) (hx : x ∈ U) :
    ∃ ρ : B → ℝ,
      ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ y, 0 ≤ ρ y) ∧
      0 < ρ x ∧
      IsCompact (tsupport ρ) ∧
      tsupport ρ ⊆ U := by
  let c := chartAt (VFC.Rn n) x
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' U) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target hU
  have hmem : c x ∈ c.target ∩ c.symm ⁻¹' U :=
    ⟨c.map_source (mem_chart_source _ _), by
      show c.symm (c x) ∈ U
      rwa [c.left_inv (mem_chart_source _ _)]⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (c x) hmem
  let r : ℝ := δ / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have hcb : Metric.closedBall (c x) (2 * r) ⊆ c.target ∩ c.symm ⁻¹' U :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  let b : ContDiffBump (c x) := ⟨r, 2 * r, hr, by linarith⟩
  let ρ : B → ℝ := fun y => if y ∈ c.source then b (c y) else 0
  let S : Set B := c.symm '' Metric.closedBall (c x) (2 * r)
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (c x) (2 * r)).image_of_continuousOn
      (c.continuousOn_symm.mono (hcb.trans Set.inter_subset_left))
  have hS_closed : IsClosed S := hS_comp.isClosed
  have hS_sub : S ⊆ U := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hcb hu).2
  have hsupp_sub : Function.support ρ ⊆ S := by
    intro y hy
    by_cases hys : y ∈ c.source
    · have hby : b (c y) ≠ 0 := by simpa [ρ, hys] using hy
      have hcy : c y ∈ Metric.closedBall (c x) (2 * r) := by
        have hmem_s : c y ∈ Function.support b := hby
        rw [b.support_eq] at hmem_s
        exact Metric.ball_subset_closedBall hmem_s
      exact ⟨c y, hcy, c.left_inv hys⟩
    · exfalso
      exact hy (by simp [ρ, hys])
  have hts_sub : tsupport ρ ⊆ S := closure_minimal hsupp_sub hS_closed
  refine ⟨ρ, ?_, ?_, ?_, hS_comp.of_isClosed_subset (isClosed_tsupport ρ) hts_sub,
    hts_sub.trans hS_sub⟩
  · intro y
    by_cases hys : y ∈ c.source
    · have hbc : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ (fun z => b (c z)) y :=
        (b.contDiff.contMDiff (c y)).comp y
          (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hys))
      exact hbc.congr_of_eventuallyEq
        (Filter.eventually_of_mem (c.open_source.mem_nhds hys) fun z hz => by simp [ρ, hz])
    · have hyS : y ∉ S := by
        rintro ⟨u, hu, rfl⟩
        exact hys (c.map_target (hcb hu).1)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hS_closed.isOpen_compl.mem_nhds hyS] with z hz
      by_contra hne
      exact hz (hsupp_sub hne)
  · intro y
    by_cases hys : y ∈ c.source
    · simp [ρ, hys, b.nonneg]
    · simp [ρ, hys]
  · have hx0 : ρ x = 1 := by
      have hxs : x ∈ c.source := mem_chart_source (VFC.Rn n) x
      simp [ρ, hxs, b.one_of_mem_closedBall (Metric.mem_closedBall_self hr.le)]
    linarith

theorem cylinder_core_cutoff_gen
    {B : Type} [TopologicalSpace B] [T2Space B] {n : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (K W : Set B) (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ (L : Set (ℝ × B)) (β : ℝ × B → ℝ),
      IsCompact L ∧
      L ⊆ Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ W ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)) 𝓘(ℝ, ℝ) ∞ β ∧
      (∀ z, 0 ≤ β z) ∧
      (∀ z ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ K, β z = 1) ∧
      (∀ z ∉ L, β z = 0) := by
  by_cases hKne : K.Nonempty
  · choose ρ hρ_sm hρ_nn hρ_pos hρ_comp hρ_sub using
      fun x : K => exists_chart_bump (n := n) W hW x.1 (hKW x.2)
    have hcov : K ⊆ ⋃ x : K, {y : B | 0 < ρ x y} := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hρ_pos ⟨y, hy⟩⟩
    have hopen : ∀ x : K, IsOpen {y : B | 0 < ρ x y} := fun x =>
      isOpen_lt continuous_const (hρ_sm x).continuous
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : K => {y : B | 0 < ρ x y}) hopen hcov
    let σ : B → ℝ := fun y => ∑ x ∈ F, ρ x y
    let M : Set B := ⋃ x ∈ F, tsupport (ρ x)
    have hσ_sm : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ σ :=
      fun y => ContMDiffAt.sum fun x _ => hρ_sm x y
    have hσ_nn : ∀ y, 0 ≤ σ y := fun y =>
      Finset.sum_nonneg fun x _ => hρ_nn x y
    have hσ_pos : ∀ y ∈ K, 0 < σ y := by
      intro y hy
      obtain ⟨x, hxF, hxy⟩ := Set.mem_iUnion₂.mp (hF hy)
      exact lt_of_lt_of_le hxy
        (Finset.single_le_sum (fun i _ => hρ_nn i y) hxF)
    have hM_comp : IsCompact M := F.isCompact_biUnion fun x _ => hρ_comp x
    have hM_sub : M ⊆ W := Set.iUnion₂_subset fun x _ => hρ_sub x
    have hσ_zero : ∀ y ∉ M, σ y = 0 := by
      intro y hy
      refine Finset.sum_eq_zero fun x hxF => ?_
      by_contra hne
      exact hy (Set.mem_iUnion₂.mpr ⟨x, hxF, subset_tsupport (ρ x) hne⟩)
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hσ_sm.continuous.continuousOn
    let c : ℝ := σ x₀
    have hc : 0 < c := hσ_pos x₀ hx₀
    let γ : B → ℝ := fun y => Real.smoothTransition (σ y / c)
    have hγ_sm : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ γ :=
      (Real.smoothTransition.contDiff.contMDiff).comp (hσ_sm.div_const c)
    let α : ℝ → ℝ := fun t =>
      Real.smoothTransition (16 * (t - 3 / 16)) * Real.smoothTransition (16 * (13 / 16 - t))
    have hα_sm : ContDiff ℝ ∞ α :=
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    let L : Set (ℝ × B) := Set.Icc (3 / 16 : ℝ) (13 / 16) ×ˢ M
    let β : ℝ × B → ℝ := fun z => α z.1 * γ z.2
    refine ⟨L, β, isCompact_Icc.prod hM_comp, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨t, y⟩ ⟨⟨ht1, ht2⟩, hy⟩
      exact ⟨⟨by linarith, by linarith⟩, hM_sub hy⟩
    · exact (hα_sm.contMDiff.comp contMDiff_fst).mul (hγ_sm.comp contMDiff_snd)
    · intro z
      exact mul_nonneg
        (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
        (Real.smoothTransition.nonneg _)
    · rintro ⟨t, y⟩ ⟨⟨ht1, ht2⟩, hy⟩
      have ha1 : Real.smoothTransition (16 * (t - 3 / 16)) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have ha2 : Real.smoothTransition (16 * (13 / 16 - t)) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have hg : γ y = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div hc).mpr (hmin hy))
      simp [β, α, ha1, ha2, hg]
    · rintro ⟨t, y⟩ hz
      by_cases hy : y ∈ M
      · have ht : ¬ (3 / 16 ≤ t ∧ t ≤ 13 / 16) := fun h => hz ⟨h, hy⟩
        have ha : α t = 0 := by
          by_cases h1 : t < 3 / 16
          · have e : Real.smoothTransition (16 * (t - 3 / 16)) = 0 :=
              Real.smoothTransition.zero_of_nonpos (by linarith)
            simp [α, e]
          · have h2 : 13 / 16 < t := lt_of_not_ge fun hle => ht ⟨le_of_not_gt h1, hle⟩
            have e : Real.smoothTransition (16 * (13 / 16 - t)) = 0 :=
              Real.smoothTransition.zero_of_nonpos (by linarith)
            simp [α, e]
        simp [β, ha]
      · have hg : γ y = 0 := by
          simp [γ, hσ_zero y hy, Real.smoothTransition.zero_of_nonpos]
        simp [β, hg]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    refine ⟨∅, fun _ => 0, isCompact_empty, Set.empty_subset _, contMDiff_const,
      fun _ => le_rfl, ?_, fun _ _ => rfl⟩
    rintro ⟨_, _⟩ ⟨_, h⟩
    exact False.elim h

private theorem weighted_frame_map_gen
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (b : B) (ρ : B → ℝ)
    (hρ : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ ρ)
    (hs : tsupport ρ ⊆ (trivializationAt (VFC.Rn r) E b).baseSet) :
    ∃ L : VFC.Rn r →ₗ[ℝ] VFC.Sec n r E,
      ∀ x : B, ρ x ≠ 0 → Function.Surjective (fun v : VFC.Rn r => L v x) := by
  let e := trivializationAt (VFC.Rn r) E b
  let f (v : VFC.Rn r) (x : B) := e.symmL ℝ x (ρ x • v)
  have smooth (v : VFC.Rn r) : ContMDiff 𝓘(ℝ, VFC.Rn n) (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞
      (fun y => TotalSpace.mk' (VFC.Rn r) y (f v y)) := by
    intro x
    by_cases hx : x ∈ tsupport ρ
    · have he : x ∈ e.baseSet := hs hx
      have hv : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn r) ∞ (fun y => ρ y • v) x :=
        (hρ x).smul contMDiffAt_const
      refine (Trivialization.contMDiffAt_iff (e := e)
        (f := fun y => TotalSpace.mk' (VFC.Rn r) y (f v y)) (x₀ := x)
        (by rw [e.source_eq]; exact he)).2 ⟨contMDiffAt_id, ?_⟩
      apply hv.congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds he] with y hy
      exact congrArg Prod.snd (e.apply_mk_symm hy (ρ y • v))
    · apply ((0 : VFC.Sec n r E).contMDiff_toFun x).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hx] with y hy
      have hz : ρ y = 0 := by
        by_contra hn
        exact hy (subset_tsupport ρ hn)
      change TotalSpace.mk' (VFC.Rn r) y (e.symmL ℝ y (ρ y • v)) = TotalSpace.mk' (VFC.Rn r) y 0
      rw [hz, zero_smul, map_zero]
  let L : VFC.Rn r →ₗ[ℝ] VFC.Sec n r E :=
    { toFun := fun v => ⟨f v, smooth v⟩
      map_add' := by
        intro v w
        apply ContMDiffSection.ext
        intro x
        change f (v + w) x = f v x + f w x
        simp only [f, smul_add, map_add]
      map_smul' := by
        intro a v
        apply ContMDiffSection.ext
        intro x
        change f (a • v) x = a • f v x
        unfold f
        rw [smul_comm (ρ x) a, map_smul] }
  refine ⟨L, ?_⟩
  intro x hx w
  have he : x ∈ e.baseSet := hs (subset_tsupport ρ hx)
  let T := e.continuousLinearEquivAt ℝ x he
  refine ⟨(ρ x)⁻¹ • T w, ?_⟩
  change T.symm (ρ x • ((ρ x)⁻¹ • T w)) = w
  rw [smul_inv_smul₀ hx, T.symm_apply_apply]

theorem exists_spanning_on_compact
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (M : Set B) (hM : IsCompact M) :
    ∃ (N : ℕ) (G : VFC.Rn N →ₗ[ℝ] VFC.Sec n r E),
      ∀ x ∈ M, Function.Surjective (fun a : VFC.Rn N => G a x) := by
  classical
  choose ρ hρ_sm _ hρ_pos _ hρ_sub using fun b : B =>
    exists_chart_bump (n := n) (trivializationAt (VFC.Rn r) E b).baseSet
      (trivializationAt (VFC.Rn r) E b).open_baseSet b
      (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E b)
  choose L hL using fun b : B =>
    weighted_frame_map_gen (E := E) b (ρ b) (hρ_sm b) (hρ_sub b)
  obtain ⟨F, hF⟩ := hM.elim_finite_subcover (fun b : B => {y : B | 0 < ρ b y})
    (fun b => isOpen_lt continuous_const (hρ_sm b).continuous)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hρ_pos y⟩)
  let k := F.card
  let idx : Fin k → B := fun i => (F.equivFin.symm i).1
  let m := Module.finrank ℝ (Fin k → VFC.Rn r)
  let e : VFC.Rn m ≃ₗ[ℝ] (Fin k → VFC.Rn r) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [VFC.Rn, m])
  let S : (Fin k → VFC.Rn r) →ₗ[ℝ] VFC.Sec n r E :=
    { toFun := fun t => ∑ i, L (idx i) (t i)
      map_add' := by
        intro a b
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  refine ⟨m, S.comp e.toLinearMap, ?_⟩
  intro x hxM y
  obtain ⟨b, hbF, hxb⟩ := Set.mem_iUnion₂.mp (hF hxM)
  let i : Fin k := F.equivFin ⟨b, hbF⟩
  have hidx : idx i = b := by simp [idx, i]
  obtain ⟨v, hv⟩ := hL b x hxb.ne' y
  let t : Fin k → VFC.Rn r := fun j => if j = i then v else 0
  have ht : S t = L b v := by
    change (∑ j, L (idx j) (t j)) = L b v
    rw [Finset.sum_eq_single i]
    · simp [t, hidx]
    · intro j _ hji
      simp [t, hji]
    · simp
  refine ⟨e.symm t, ?_⟩
  change S (e (e.symm t)) x = y
  rw [e.apply_symm_apply, ht]
  exact hv

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.RegPert
end
