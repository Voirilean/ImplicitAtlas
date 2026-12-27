import ImplicitAtlas.Specs.Full.GW.GromovLocalFacts

/-!
# Compactness of holomorphic maps with a uniform derivative bound

McDuff–Salamon, Theorem 4.1.1, deduced from the interior estimates
`GromovInteriorFacts`: the maps composed with the embedding of the target are
locally equi-Lipschitz, a diagonal subsequence converges on a countable dense
subset, hence locally uniformly, and the limit is handled by the elliptic part.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Filter Metric

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Compact.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

/-- A neighbourhood of the diagonal of a compact space is detected by a
continuous injection into a metric space. -/
theorem exists_dist_lt_mem {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace Y]
    {e : X → Y} (he : Continuous e) (hinj : Function.Injective e)
    {N : Set (X × X)} (hN : IsOpen N) (hdiag : Set.diagonal X ⊆ N) :
    ∃ ε > 0, ∀ x y : X, dist (e x) (e y) < ε → (x, y) ∈ N := by
  have hC : IsCompact (Nᶜ) := hN.isClosed_compl.isCompact
  rcases (Nᶜ).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x y _ => ?_⟩
    by_contra hxy
    have hmem : (x, y) ∈ Nᶜ := hxy
    rw [h] at hmem
    exact hmem
  · have hcont : Continuous fun p : X × X => dist (e p.1) (e p.2) := by fun_prop
    obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn h hcont.continuousOn
    refine ⟨dist (e p.1) (e p.2), ?_, fun x y hxy => ?_⟩
    · exact dist_pos.mpr fun h' => hp (hdiag (hinj h'))
    · by_contra hxy'
      exact absurd (isMinOn_iff.mp hmin (x, y) hxy') (not_le.mpr hxy)

/-- Theorem 4.1.1: compactness under a uniform derivative bound. -/
theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M),
      GromovInteriorFacts J → GromovBoundedCompactness J := by
  intro E X _ _ _ _ M J hJ U hU u B hu hB
  haveI := M.compact
  haveI := M.hausdorff
  haveI : Nonempty X := ⟨u 0 0⟩
  obtain ⟨n, e, L, he, hinj, hL, hosc⟩ := hJ.embedding
  have hemb : Topology.IsClosedEmbedding e := he.isClosedEmbedding hinj
  set C : ℝ := L * Real.sqrt B with hC
  have hC0 : 0 ≤ C := mul_nonneg hL.le (Real.sqrt_nonneg _)
  -- the uniform local Lipschitz estimate
  have hlip : ∀ (k : ℕ) (z : ℂ) (r : ℝ), ball z r ⊆ U → ∀ w ∈ ball z r,
      ‖e (u k w) - e (u k z)‖ ≤ C * ‖w - z‖ := by
    intro k z r hr w hw
    have hr0 : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hw)
    exact hosc (u k) z r B ⟨(hu k).1.mono hr, fun y hy => (hu k).2 y (hr hy)⟩
      (fun y hy => hB k y (hr hy)) w hw
  have hsmall : ∀ (z w : ℂ) (ε : ℝ), 0 < ε → ‖w - z‖ ≤ ε / (3 * (C + 1)) →
      C * ‖w - z‖ ≤ ε / 3 := by
    intro z w ε hε h
    have hC1 : C + 1 ≠ 0 := by positivity
    calc C * ‖w - z‖ ≤ (C + 1) * (ε / (3 * (C + 1))) :=
          mul_le_mul (by linarith) h (norm_nonneg _) (by positivity)
      _ = ε / 3 := by field_simp; ring
  -- a subsequence converging on a countable dense subset
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense U
  haveI : Countable D := hDc.to_subtype
  have hcpt : IsCompact (Set.pi Set.univ fun _ : D => Set.range e) :=
    isCompact_univ_pi fun _ => isCompact_range he
  obtain ⟨g, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq
    (x := fun (k : ℕ) (d : D) => e (u k ((d : U) : ℂ))) (fun k d _ => Set.mem_range_self _)
  rw [tendsto_pi_nhds] at hlim
  -- convergence at every point of `U`
  have hcau : ∀ z ∈ U, CauchySeq fun k => e (u (φ k) z) := by
    intro z hz
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU z hz
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ0 : 0 < min r (ε / (3 * (C + 1))) := lt_min hr (div_pos hε (by positivity))
    obtain ⟨d, hd, hdz⟩ := Metric.mem_closure_iff.mp (hDd ⟨z, hz⟩) _ hδ0
    have hdz' : (d : ℂ) ∈ ball z (min r (ε / (3 * (C + 1)))) := mem_ball'.mpr hdz
    have hest : ∀ k, dist (e (u (φ k) d)) (e (u (φ k) z)) ≤ ε / 3 := by
      intro k
      rw [dist_eq_norm]
      have hmem : (d : ℂ) ∈ ball z r := ball_subset_ball (min_le_left _ _) hdz'
      refine (hlip (φ k) z r hrU d hmem).trans (hsmall _ _ _ hε ?_)
      rw [← dist_eq_norm]
      exact (mem_ball.mp hdz').le.trans (min_le_right _ _)
    have hcd : CauchySeq fun k => e (u (φ k) ((d : U) : ℂ)) := (hlim ⟨d, hd⟩).cauchySeq
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hcd (ε / 3) (by positivity)
    refine ⟨K, fun a ha b hb => ?_⟩
    have h1 : dist (e (u (φ a) z)) (e (u (φ a) d)) ≤ ε / 3 := by
      rw [dist_comm]; exact hest a
    calc dist (e (u (φ a) z)) (e (u (φ b) z))
        ≤ dist (e (u (φ a) z)) (e (u (φ a) d)) + dist (e (u (φ a) d)) (e (u (φ b) d))
          + dist (e (u (φ b) d)) (e (u (φ b) z)) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 :=
          add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h1 (hK a ha b hb)) (hest b)
      _ = ε := by ring
  have hex : ∀ z ∈ U, ∃ x : X, Tendsto (fun k => e (u (φ k) z)) atTop (𝓝 (e x)) := by
    intro z hz
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcau z hz)
    obtain ⟨x, rfl⟩ : y ∈ Set.range e :=
      hemb.isClosed_range.mem_of_tendsto hy (Eventually.of_forall fun k => Set.mem_range_self _)
    exact ⟨x, hy⟩
  choose! v hv using hex
  have hvlip : ∀ (z : ℂ) (r : ℝ), ball z r ⊆ U → ∀ w ∈ ball z r,
      ‖e (v w) - e (v z)‖ ≤ C * ‖w - z‖ := by
    intro z r hr w hw
    have hz : z ∈ U := hr (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hw)))
    exact le_of_tendsto' ((hv w (hr hw)).sub (hv z hz)).norm (fun k => hlip (φ k) z r hr w hw)
  have hunif : TendstoLocallyUniformlyOn (fun k z => e (u (φ k) z)) (fun z => e (v z))
      atTop U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU z hz
    have hδ0 : 0 < min r (ε / (3 * (C + 1))) := lt_min hr (div_pos hε (by positivity))
    refine ⟨ball z (min r (ε / (3 * (C + 1)))),
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ0), ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (hv z hz) (ε / 3) (by positivity)] with k hk w hw
    have hwr : w ∈ ball z r := ball_subset_ball (min_le_left _ _) hw
    have hwz : C * ‖w - z‖ ≤ ε / 3 := by
      refine hsmall _ _ _ hε ?_
      rw [← dist_eq_norm]
      exact (mem_ball.mp hw).le.trans (min_le_right _ _)
    have h1 : dist (e (v w)) (e (v z)) ≤ ε / 3 := by
      rw [dist_eq_norm]; exact (hvlip z r hrU w hwr).trans hwz
    have h2 : dist (e (v z)) (e (u (φ k) z)) < ε / 3 := by rw [dist_comm]; exact hk
    have h3 : dist (e (u (φ k) z)) (e (u (φ k) w)) ≤ ε / 3 := by
      rw [dist_comm, dist_eq_norm]; exact (hlip (φ k) z r hrU w hwr).trans hwz
    calc dist (e (v w)) (e (u (φ k) w))
        ≤ dist (e (v w)) (e (v z)) + dist (e (v z)) (e (u (φ k) z))
          + dist (e (u (φ k) z)) (e (u (φ k) w)) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 :=
          add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h1 h2) h3
      _ = ε := by ring
  -- conclude with the elliptic part
  have hconv : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ N : Set (X × X), IsOpen N →
      Set.diagonal X ⊆ N → ∀ᶠ k in atTop, ∀ z ∈ K, (u (φ k) z, v z) ∈ N := by
    intro K hK hKU N hN hdiag
    obtain ⟨ε, hε, hmem⟩ := exists_dist_lt_mem he hinj hN hdiag
    have := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hunif.mono hKU)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp this ε hε] with k hk z hz
    exact hmem _ _ (by rw [dist_comm]; exact hk z hz)
  obtain ⟨hvhol, hven⟩ := hJ.limit U hU (fun k => u (φ k)) v (fun k => hu (φ k)) hconv
  exact ⟨φ, v, hφ, hvhol, hconv, hven⟩

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Compact.Basic
