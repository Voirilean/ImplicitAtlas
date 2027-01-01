import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitInteriorSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.GraphLimit
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Energy

/-!
# Neighborhood cylinder-coordinate bounds near punctured limit points

Proves monotonicity of `floerEnergyOn` and the key domain localization lemma
`near_punctured_cylinder_bound`: near any punctured point `q₀ ∈ Dom.tree.puncturedNorm i`,
all sufficiently close points of `S.rep (ML.seq m)` in the universal curve eventually lie in
`cylinderDomain` on piece `Dom.pieceIdx (ML.ψ₂ m) i` with cylinder coordinates within `ε` of
`(t₀, sShift + s₀)`.
-/

set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology

section EnergyMono

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

omit [FiniteDimensional ℝ E] in
theorem floerEnergyOn_mono (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) {S₁ S₂ : Set a.tree.Preimage} (h : S₁ ⊆ S₂) :
    floerEnergyOn σ a S₁ ≤ floerEnergyOn σ a S₂ := by
  unfold floerEnergyOn
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    unfold mainPieceFloerEnergyOn
    exact lintegral_mono_set fun q hq => ⟨hq.1, h hq.2⟩
  · refine Finset.sum_le_sum fun c _ => ?_
    unfold bubbleBranchEnergyOn
    apply ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.surfaceEnergy_mono
    exact fun x hx => h hx

omit [FiniteDimensional ℝ E] in
theorem floerEnergyOn_le_floerActivityOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (S : Set a.tree.Preimage) :
    floerEnergyOn σ a S ≤ floerActivityOn σ a S :=
  le_self_add

end EnergyMono

section DomainNear

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

theorem continuous_floerAuxMarks_point {C : DM.CurveMetrics} (hcf : GW.ContinuousFibres C)
    {k r : ℕ} {T : AN.FloerCylinderTree k} (L : FloerAuxMarks T r) :
    letI := C.points 0 (2 + r)
    Continuous L.point := by
  letI := C.points 0 (2 + r)
  unfold FloerAuxMarks.point
  exact (hcf 0 (2 + r) L.markedCurve).comp
    (L.presentation.curve.symm.continuous.comp (continuous_curveMk T))

omit [FiniteDimensional ℝ E] in
/-- Near any punctured point `q₀ ∈ Dom.tree.puncturedNorm i`, every point of `S.rep (ML.seq m)`
whose universal-curve image is within `δ` of `Dom.L_lim.point q₀` eventually lies in
`cylinderDomain`, on piece `Dom.pieceIdx (ML.ψ₂ m) i`, with `(t, s - sShift)` within `ε` of
`Dom.tree.cylinder i q₀.1 q₀.2`. -/
theorem near_punctured_cylinder_bound
    {C : DM.CurveMetrics} (hcf : GW.ContinuousFibres C)
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} (hDC : D.curves = C)
    {x : ℕ → FloerModuli σ γm γp} {S : FloerMarkedSeq D x}
    (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom)
    (i : Fin Dom.k) (q₀ : Dom.tree.Preimage) (hq₀ : q₀ ∈ Dom.tree.puncturedNorm i)
    {ε : ℝ} (hε : 0 < ε) :
    letI := D.curves.points 0 (2 + S.r)
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      ∀ q : (S.rep (ML.seq m)).1.2.tree.Preimage,
        dist ((S.L (ML.seq m)).point q) (Dom.L_lim.point q₀) < δ →
        q.2 ∈ AN.cylinderDomain (S.rep (ML.seq m)).1.2.tree.main
          (S.rep (ML.seq m)).1.2.tree.negEnd (S.rep (ML.seq m)).1.2.tree.posEnd
          ((S.rep (ML.seq m)).1.2.tree.pieceOf q.1) q.1 ∧
        (S.rep (ML.seq m)).1.2.tree.pieceOf q.1 = Dom.pieceIdx (ML.ψ₂ m) i ∧
        dist (((S.rep (ML.seq m)).1.2.tree.cylinder
            ((S.rep (ML.seq m)).1.2.tree.pieceOf q.1) q.1 q.2).1)
          (Dom.tree.cylinder i q₀.1 q₀.2).1 < ε ∧
        |((S.rep (ML.seq m)).1.2.tree.cylinder
            ((S.rep (ML.seq m)).1.2.tree.pieceOf q.1) q.1 q.2).2 -
          (Dom.sShift (ML.ψ₂ m) i + (Dom.tree.cylinder i q₀.1 q₀.2).2)| < ε := by
  letI := D.curves.points 0 (2 + S.r)
  have hcfD : GW.ContinuousFibres D.curves := hDC ▸ hcf
  set p₀ : DM.PointedClasses 0 (2 + S.r) := Dom.L_lim.point q₀ with hp₀
  set t₀ : AN.AngleCircle := (Dom.tree.cylinder i q₀.1 q₀.2).1 with ht₀
  set s₀ : ℝ := (Dom.tree.cylinder i q₀.1 q₀.2).2 with hs₀
  by_contra hcontra
  have hbad : ∀ N : ℕ, ∃ᶠ m in atTop,
      ∃ q : (S.rep (ML.seq m)).1.2.tree.Preimage,
        dist ((S.L (ML.seq m)).point q) p₀ < 1 / ((N : ℝ) + 1) ∧
        ¬ (q.2 ∈ AN.cylinderDomain (S.rep (ML.seq m)).1.2.tree.main
            (S.rep (ML.seq m)).1.2.tree.negEnd (S.rep (ML.seq m)).1.2.tree.posEnd
            ((S.rep (ML.seq m)).1.2.tree.pieceOf q.1) q.1 ∧
          (S.rep (ML.seq m)).1.2.tree.pieceOf q.1 = Dom.pieceIdx (ML.ψ₂ m) i ∧
          dist (((S.rep (ML.seq m)).1.2.tree.cylinder
              ((S.rep (ML.seq m)).1.2.tree.pieceOf q.1) q.1 q.2).1) t₀ < ε ∧
          |((S.rep (ML.seq m)).1.2.tree.cylinder
              ((S.rep (ML.seq m)).1.2.tree.pieceOf q.1) q.1 q.2).2 -
            (Dom.sShift (ML.ψ₂ m) i + s₀)| < ε) := by
    intro N h
    refine hcontra ⟨1 / ((N : ℝ) + 1), by positivity, ?_⟩
    filter_upwards [h] with m hm q hq
    by_contra hnot
    exact hm ⟨q, hq, hnot⟩
  obtain ⟨φ, hφ, hqex⟩ := extraction_forall_of_frequently hbad
  choose q hqd hqbad using hqex
  have hqtend : Tendsto (fun m => (S.L (ML.seq (φ m))).point (q m)) atTop (𝓝 p₀) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun m hm => lt_trans (hqd m) (lt_of_le_of_lt ?_ hN)⟩
    have hm' : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    exact one_div_le_one_div_of_le (by positivity) hm'
  -- Step 1: eventually `(q m).2 ∈ cylinderDomain`
  have hdom_ev : ∀ᶠ m in atTop,
      (q m).2 ∈ AN.cylinderDomain (S.rep (ML.seq (φ m))).1.2.tree.main
        (S.rep (ML.seq (φ m))).1.2.tree.negEnd (S.rep (ML.seq (φ m))).1.2.tree.posEnd
        ((S.rep (ML.seq (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 := by
    by_contra hndom
    have hfreq : ∃ᶠ m in atTop,
        (q m).2 ∉ AN.cylinderDomain (S.rep (ML.seq (φ m))).1.2.tree.main
          (S.rep (ML.seq (φ m))).1.2.tree.negEnd (S.rep (ML.seq (φ m))).1.2.tree.posEnd
          ((S.rep (ML.seq (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 :=
      not_eventually.mp hndom
    obtain ⟨ψ, hψ, hψn⟩ := extraction_of_frequently_atTop hfreq
    -- Perturb each `(q (ψ m))` slightly into `cylinderDomain` with `|s - sShift - s₀| ≥ 1`
    have hpert : ∀ m : ℕ,
        ∃ q' : (S.rep (ML.seq (φ (ψ m)))).1.2.tree.Preimage,
          q'.2 ∈ AN.cylinderDomain (S.rep (ML.seq (φ (ψ m)))).1.2.tree.main
            (S.rep (ML.seq (φ (ψ m)))).1.2.tree.negEnd
            (S.rep (ML.seq (φ (ψ m)))).1.2.tree.posEnd
            ((S.rep (ML.seq (φ (ψ m)))).1.2.tree.pieceOf q'.1) q'.1 ∧
          dist ((S.L (ML.seq (φ (ψ m)))).point q')
            ((S.L (ML.seq (φ (ψ m)))).point (q (ψ m))) < 1 / ((m : ℝ) + 1) ∧
          1 ≤ |((S.rep (ML.seq (φ (ψ m)))).1.2.tree.cylinder
              ((S.rep (ML.seq (φ (ψ m)))).1.2.tree.pieceOf q'.1) q'.1 q'.2).2 -
            Dom.sShift (ML.ψ₂ (φ (ψ m))) i - s₀| := by
      intro m
      set T := (S.rep (ML.seq (φ (ψ m)))).1.2.tree
      set L := S.L (ML.seq (φ (ψ m)))
      set j := T.pieceOf (q (ψ m)).1
      have hnm := hψn m
      unfold AN.cylinderDomain at hnm
      by_cases hmain : (q (ψ m)).1 = T.main j
      · rw [if_pos hmain] at hnm
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hnm
        have hcont : Continuous (fun x : AN.RiemannSphere => L.point (T.main j, x)) :=
          (continuous_floerAuxMarks_point hcfD L).comp (continuous_const.prod_mk continuous_id)
        have hne_end : T.negEnd j ≠ T.posEnd j := T.negEnd_ne_posEnd j
        have hsh_eq : T.pieceOf (T.main j) = j := T.main_piece j
        rcases hnm with hneg | hpos
        · haveI : (𝓝[≠] T.negEnd j).NeBot :=
            ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.neBot_nhdsNE_surface (T.negEnd j)
          have h1 : ∀ᶠ x in 𝓝[≠] T.negEnd j,
              dist (L.point (T.main j, x)) (L.point (T.main j, T.negEnd j)) <
                1 / ((m : ℝ) + 1) :=
            ((hcont.tendsto (T.negEnd j)).mono_left nhdsWithin_le_nhds).eventually
              (Metric.ball_mem_nhds _ (by positivity))
          have h2 : ∀ᶠ x in 𝓝[≠] T.negEnd j, x ≠ T.posEnd j :=
            mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne_end)
          have h3 : ∀ᶠ x in 𝓝[≠] T.negEnd j,
              (T.cylinder j (T.main j) x).2 <
                Dom.sShift (ML.ψ₂ (φ (ψ m))) i + s₀ - 1 :=
            (T.cylinder_tendsto_neg j).eventually (eventually_lt_atBot _)
          obtain ⟨x', hx1, hx2, hx3, hx4⟩ :=
            (h1.and (h2.and (h3.and self_mem_nhdsWithin))).exists
          refine ⟨(T.main j, x'), ?_, ?_, ?_⟩
          · rw [hsh_eq]
            unfold AN.cylinderDomain
            rw [if_pos rfl]
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hx4, hx2⟩
          · have hqeq : q (ψ m) = (T.main j, T.negEnd j) := Prod.ext hmain hneg
            rw [hqeq]
            exact hx1
          · rw [hsh_eq]
            have hlt : (T.cylinder j (T.main j) x').2 - Dom.sShift (ML.ψ₂ (φ (ψ m))) i - s₀ < -1 := by
              linarith
            rw [abs_of_neg (by linarith)]
            linarith
        · haveI : (𝓝[≠] T.posEnd j).NeBot :=
            ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.neBot_nhdsNE_surface (T.posEnd j)
          have h1 : ∀ᶠ x in 𝓝[≠] T.posEnd j,
              dist (L.point (T.main j, x)) (L.point (T.main j, T.posEnd j)) <
                1 / ((m : ℝ) + 1) :=
            ((hcont.tendsto (T.posEnd j)).mono_left nhdsWithin_le_nhds).eventually
              (Metric.ball_mem_nhds _ (by positivity))
          have h2 : ∀ᶠ x in 𝓝[≠] T.posEnd j, x ≠ T.negEnd j :=
            mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne_end.symm)
          have h3 : ∀ᶠ x in 𝓝[≠] T.posEnd j,
              Dom.sShift (ML.ψ₂ (φ (ψ m))) i + s₀ + 1 <
                (T.cylinder j (T.main j) x).2 :=
            (T.cylinder_tendsto_pos j).eventually (eventually_gt_atTop _)
          obtain ⟨x', hx1, hx2, hx3, hx4⟩ :=
            (h1.and (h2.and (h3.and self_mem_nhdsWithin))).exists
          refine ⟨(T.main j, x'), ?_, ?_, ?_⟩
          · rw [hsh_eq]
            unfold AN.cylinderDomain
            rw [if_pos rfl]
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hx2, hx4⟩
          · have hqeq : q (ψ m) = (T.main j, T.posEnd j) := Prod.ext hmain hpos
            rw [hqeq]
            exact hx1
          · rw [hsh_eq]
            have hgt : 1 < (T.cylinder j (T.main j) x').2 - Dom.sShift (ML.ψ₂ (φ (ψ m))) i - s₀ := by
              linarith
            rw [abs_of_pos (by linarith)]
            linarith
      · rw [if_neg hmain] at hnm
        exact (hnm (Set.mem_univ _)).elim
    choose q' hq'dom hq'dist hq's using hpert
    have hq'tend : Tendsto (fun m => (S.L (ML.seq (φ (ψ m)))).point (q' m)) atTop (𝓝 p₀) := by
      refine (hqtend.comp hψ.tendsto_atTop).congr_dist ?_
      refine squeeze_zero (g := fun m : ℕ => 1 / ((m : ℝ) + 1)) (fun _ => dist_nonneg) (fun m => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Function.comp_apply, dist_comm]
      exact (hq'dist m).le
    have hpt := Dom.punctured_tendsto_of_subseq ML.ψ₂_mono.tendsto_atTop
      (hφ.comp hψ).tendsto_atTop i q₀ hq₀ q' hq'dom hq'tend
    have hs_close : ∀ᶠ m in atTop,
        |((S.rep (ML.seq (φ (ψ m)))).1.2.tree.cylinder
            ((S.rep (ML.seq (φ (ψ m)))).1.2.tree.pieceOf (q' m).1) (q' m).1 (q' m).2).2 -
          Dom.sShift (ML.ψ₂ (φ (ψ m))) i - s₀| < 1 := by
      have h := hpt.2.2.eventually (Metric.ball_mem_nhds s₀ one_pos)
      filter_upwards [h] with m hm
      rwa [Real.dist_eq] at hm
    obtain ⟨m, hm⟩ := hs_close.exists
    linarith [hq's m]
  -- Step 2: shift past `N` where `(q m).2 ∈ cylinderDomain` holds for all `m`, apply `punctured_tendsto`
  obtain ⟨N, hN⟩ := eventually_atTop.1 hdom_ev
  have hsh : Tendsto (fun m => φ (m + N)) atTop atTop :=
    hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have hpt := Dom.punctured_tendsto_of_subseq ML.ψ₂_mono.tendsto_atTop hsh i q₀ hq₀
    (fun m => q (m + N)) (fun m => hN (m + N) (Nat.le_add_left _ _))
    (hqtend.comp (tendsto_add_atTop_nat N))
  have ht_ev : ∀ᶠ m in atTop,
      dist (((S.rep (ML.seq (φ (m + N)))).1.2.tree.cylinder
          ((S.rep (ML.seq (φ (m + N)))).1.2.tree.pieceOf (q (m + N)).1)
          (q (m + N)).1 (q (m + N)).2).1) t₀ < ε :=
    hpt.2.1.eventually (Metric.ball_mem_nhds t₀ hε)
  have hs_ev : ∀ᶠ m in atTop,
      |((S.rep (ML.seq (φ (m + N)))).1.2.tree.cylinder
          ((S.rep (ML.seq (φ (m + N)))).1.2.tree.pieceOf (q (m + N)).1)
          (q (m + N)).1 (q (m + N)).2).2 -
        (Dom.sShift (ML.ψ₂ (φ (m + N))) i + s₀)| < ε := by
    have h := hpt.2.2.eventually (Metric.ball_mem_nhds s₀ hε)
    filter_upwards [h] with m hm
    rw [Real.dist_eq] at hm
    rwa [sub_add_eq_sub_sub]
  obtain ⟨m, hm1, hm2, hm3⟩ := (hpt.1.and (ht_ev.and hs_ev)).exists
  exact hqbad (m + N) ⟨hN (m + N) (Nat.le_add_left _ _), hm1, hm2, hm3⟩

end DomainNear

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont
end
