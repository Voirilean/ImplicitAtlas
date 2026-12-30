import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitSplit
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory
namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

section Hausdorff
variable {Y : Type*} [MetricSpace Y] [FirstCountableTopology Y]

/-- A sequential cluster-point criterion for one side of Hausdorff convergence.
The varying sets can be tested before taking closure. -/
theorem eventual_close_of_cluster (A B : ℕ → Set Y)
    (hc : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (y : ℕ → Y), (∀ i, y i ∈ A (φ i)) →
      ∃ (z : Y) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (y ∘ ψ) atTop (𝓝 z) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∃ w ∈ B (φ (ψ m)), dist z w < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ y ∈ closure (A m), ∃ w ∈ closure (B m), dist y w < ε := by
  by_contra h
  obtain ⟨φ, hφ, bad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  simp only [not_forall, not_exists, not_and, not_lt] at bad
  choose y hy hbad using bad
  have ht : 0 < ε / 3 := by positivity
  choose a ha hya using fun i => Metric.mem_closure_iff.mp (hy i) (ε/3) ht
  obtain ⟨z, ψ, hψ, hz, hw⟩ := hc φ hφ a ha
  obtain ⟨m, hm, w, hw', hd⟩ :=
    ((Metric.tendsto_nhds.mp hz (ε/3) ht).and (hw _ ht)).exists
  have hb := hbad (ψ m) w (subset_closure hw')
  change dist (a (ψ m)) z < _ at hm
  linarith [dist_triangle (y (ψ m)) (a (ψ m)) w, dist_triangle (a (ψ m)) z w, hya (ψ m)]

/-- Upper and lower limits taken on the same sequence of punctured observations. -/
theorem graphClose_of_cluster (A : ℕ → Set Y) (B : Set Y) (hb : IsCompact (closure B))
    (upper : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (y : ℕ → Y), (∀ i, y i ∈ A (φ i)) →
      ∃ (z : Y) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (y ∘ ψ) atTop (𝓝 z) ∧ z ∈ closure B)
    (lower : ∀ z ∈ B, ∃ y : ℕ → Y, (∀ i, y i ∈ A i) ∧ Tendsto y atTop (𝓝 z))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, metricGraphClose inferInstance (closure (A m)) (closure B) ε := by
  have up := eventual_close_of_cluster A (fun _ => B) (by
    intro φ hφ y hy
    obtain ⟨z, ψ, hψ, hz, hm⟩ := upper φ hφ y hy
    exact ⟨z, ψ, hψ, hz, fun δ hδ => Eventually.of_forall fun _ =>
      Metric.mem_closure_iff.mp hm δ hδ⟩) ε hε
  have lo := eventual_close_of_cluster (fun _ => B) A (by
    intro φ hφ y hy
    obtain ⟨z, hz, ψ, hψ, hlim⟩ := hb.tendsto_subseq (fun i => subset_closure (hy i))
    refine ⟨z, ψ, hψ, hlim, ?_⟩
    intro δ hδ
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp hz _ (half_pos hδ)
    obtain ⟨a, ha, hwa⟩ := lower w hw
    filter_upwards [Metric.tendsto_nhds.mp (hwa.comp (hφ.comp hψ).tendsto_atTop)
      _ (half_pos hδ)] with i hi
    refine ⟨_, ha (φ (ψ i)), ?_⟩
    change dist (a (φ (ψ i))) w < _ at hi
    rw [dist_comm] at hi
    linarith [dist_triangle z w (a (φ (ψ i)))] ) ε hε
  filter_upwards [up, lo] with m hu hl
  exact ⟨hu, hl⟩

end Hausdorff

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end

