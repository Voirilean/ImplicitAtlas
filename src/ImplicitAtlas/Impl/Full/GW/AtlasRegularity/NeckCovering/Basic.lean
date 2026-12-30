import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages

/-!
# Pardon B.11: Gluing map covers neighborhoods (`Neck.Covering`)

Proves `ImplicitAtlas.Full.GW.AtlasRegularityStages.Neck.Covering`:
for any parameterized gluing family `s` satisfying `s.Input`, any right inverse `T`
satisfying `s.Right T`, `s.Iteration T`, and `s.Image T`, the glued map `s.gluedMap T`
satisfies `AN.CoversNeighborhoods (s.gluedMap T) 0`.
-/

noncomputable section

open Filter Set Topology
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.AtlasRegularityStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.NeckCovering.Basic

private lemma norm_tendsto_zero_of_core_tail {α : ℕ → ℝ} (hnn : ∀ i, 0 ≤ α i)
    {tail : ℕ → ℝ} (htail : Tendsto tail atTop (𝓝 0))
    (hct : ∀ N, ∃ core : ℕ → ℝ, Tendsto core atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, α i ≤ core i + tail N) :
    Tendsto α atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht_ev : ∀ᶠ N in atTop, |tail N| < ε / 2 := by
    have h := (Metric.tendsto_atTop.mp htail) (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_atTop.mpr h] with N hN
    simpa [Real.dist_eq] using hN
  obtain ⟨N, hN⟩ := ht_ev.exists
  obtain ⟨core, hcore, hbound⟩ := hct N
  have hc_ev : ∀ᶠ i in atTop, |core i| < ε / 2 := by
    have h := (Metric.tendsto_atTop.mp hcore) (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_atTop.mpr h] with i hi
    simpa [Real.dist_eq] using hi
  have hall : ∀ᶠ i in atTop, dist (α i) 0 < ε := by
    filter_upwards [hbound, hc_ev] with i hbi hci
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn i)]
    have h1 : core i < ε / 2 := (abs_lt.mp hci).2
    have h2 : tail N < ε / 2 := (abs_lt.mp hN).2
    linarith
  exact Filter.eventually_atTop.mp hall

theorem proved : Neck.Covering := by
  intro B _ Z _ _ _ s S H π x d m hin T hR hIt hIm V hV h0V
  have hIndex := hin.2.2.2.2.2.2.2.2.1
  have hRead := hin.2.2.2.2.2.2.2.2.2.1
  have hCoreTail := hin.2.2.2.2.2.2.2.2.2.2.2.2.2
  haveI : FirstCountableTopology s.Y := hRead.2.2.2.1
  have hG0 : s.gluedMap T 0 = s.read 0 0 := by
    apply s.e.symm.injective
    exact Subtype.ext (hIm.1.trans hRead.2.1.symm)
  rw [hG0]
  suffices hmem : s.gluedMap T '' V ∈ 𝓝 (s.read 0 0) by
    rcases mem_nhds_iff.mp hmem with ⟨W, hWsub, hWopen, hWmem⟩
    exact ⟨W, hWopen, hWmem, hWsub⟩
  by_contra hnot
  obtain ⟨u, hu⟩ := exists_antitone_basis (𝓝 (s.read 0 0))
  have hex : ∀ i : ℕ, ∃ y : s.Y, y ∈ u i ∧ y ∉ s.gluedMap T '' V := by
    intro i
    have hui : u i ∈ 𝓝 (s.read 0 0) := hu.mem i
    by_contra hsub
    push_neg at hsub
    exact hnot (mem_of_superset hui hsub)
  choose y hy_mem hy_not using hex
  have hy_tend : Tendsto y atTop (𝓝 (s.read 0 0)) :=
    hu.toHasBasis.tendsto_right_iff.mpr fun i _ =>
      Filter.eventually_atTop.mpr ⟨i, fun j hj => hu.antitone hj (hy_mem j)⟩
  obtain ⟨p, ξ, hp, hnorm_read, tail, htail, hct⟩ := hCoreTail y hy_tend
  have hξ_norm : Tendsto (fun i => ‖ξ i‖) atTop (𝓝 0) :=
    norm_tendsto_zero_of_core_tail (fun i => norm_nonneg _) htail hct
  let κ : ℕ → s.K := fun i => s.L (p i) (ξ i)
  obtain ⟨C, hCpos, hL_ev⟩ := hIndex.2.2.2.1
  have hL_p : ∀ᶠ i in atTop, ‖s.L (p i)‖ ≤ C ∧ ∀ κ', s.L (p i) (s.pre (p i) κ') = κ' := by
    have h1 := hp.eventually hL_ev
    filter_upwards [h1] with i hi
    exact ⟨hi.1, hi.2.1⟩
  have hκ_norm : Tendsto (fun i => ‖κ i‖) atTop (𝓝 0) := by
    have hCξ : Tendsto (fun i => C * ‖ξ i‖) atTop (𝓝 0) := by
      simpa using hξ_norm.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hCξ
    filter_upwards [hL_p] with i hi
    calc ‖κ i‖ = ‖s.L (p i) (ξ i)‖ := rfl
      _ ≤ ‖s.L (p i)‖ * ‖ξ i‖ := (s.L (p i)).le_opNorm (ξ i)
      _ ≤ C * ‖ξ i‖ := mul_le_mul_of_nonneg_right hi.1 (norm_nonneg _)
  have hκ : Tendsto κ atTop (𝓝 (0 : s.K)) := tendsto_zero_iff_norm_tendsto_zero.mpr hκ_norm
  let q : ℕ → s.Q := fun i => (p i, κ i)
  have hq : Tendsto q atTop (𝓝 (0 : s.Q)) := by
    have hprod : Tendsto q atTop (𝓝 (0 : s.P) ×ˢ 𝓝 (0 : s.K)) := hp.prod_mk hκ
    rwa [← nhds_prod_eq] at hprod
  have hqV : ∀ᶠ i in atTop, q i ∈ V := hq.eventually (hV.mem_nhds h0V)
  obtain ⟨r, hrpos, _, hNC_ev⟩ := hIt.2.1
  have hNC_i : ∀ᶠ i in atTop,
      NewtonConclusion (s.f (p i)).F (iterationInverse s.f T (p i)) (s.pre (p i) (κ i)) r := by
    have hq_prod : Tendsto q atTop (𝓝 (0 : s.P) ×ˢ 𝓝 (0 : s.K)) := hp.prod_mk hκ
    exact hq_prod.eventually hNC_ev
  have hrange_i : ∀ᶠ i in atTop,
      Set.range (iterationInverse s.f T (p i)) = {ζ | s.L (p i) ζ = 0} :=
    hp.eventually hR.2.2.2
  have hξ_small : ∀ᶠ i in atTop, ‖ξ i‖ ≤ r := by
    have hlt := (Metric.tendsto_atTop.mp hξ_norm) r hrpos
    filter_upwards [Filter.eventually_atTop.mpr hlt] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hi
    exact le_of_lt hi
  have hhit : ∀ᶠ i in atTop, y i ∈ s.gluedMap T '' V := by
    filter_upwards [hnorm_read, hL_p, hqV, hNC_i, hrange_i, hξ_small] with
      i hnr hLp hqi hNC hrg hxr
    have hsub_ker : ξ i - s.pre (p i) (κ i) ∈ Set.range (iterationInverse s.f T (p i)) := by
      rw [hrg]
      change s.L (p i) (ξ i - s.pre (p i) (κ i)) = 0
      rw [map_sub, hLp.2 (κ i), sub_self]
    have hsol : ξ i ∈ smallSolutions (s.f (p i)).F (iterationInverse s.f T (p i))
        (s.pre (p i) (κ i)) r :=
      ⟨hsub_ker, hxr, hnr.1.2⟩
    have heq : ξ i = s.select T (q i) := hNC.2.2.2.2 (ξ i) hsol
    exact ⟨q i, hqi, by change s.read (p i) (s.select T (q i)) = y i; rw [← heq]; exact hnr.2⟩
  obtain ⟨i, hi⟩ := hhit.exists
  exact hy_not i hi

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.NeckCovering.Basic
