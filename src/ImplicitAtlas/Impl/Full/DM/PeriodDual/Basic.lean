import ImplicitAtlas.Impl.Full.DM.RiemannPeriods.Homology

/-! Every rational linear functional on `H₁` of a compact surface is the period map of a locally
constant real Čech `1`-cocycle (universal coefficients for the de Rham–Čech comparison,
Forster, *Lectures on Riemann Surfaces*, §10 and §15). -/

open Set Filter CategoryTheory
open scoped Topology unitInterval
open VFC VFC.BarySubdiv
open ImplicitAtlas.Full.DM.Impl.RiemannPeriods

noncomputable section

namespace ImplicitAtlas.Full.DM.Impl.PeriodDual

theorem exists_disc {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] (x : M) :
    ∃ W : Set M, IsDisc W ∧ IsOpen W ∧ x ∈ W := by
  let φ := chartAt ℂ x
  have hx : x ∈ φ.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 φ.open_target (φ x) (φ.map_source hx)
  exact ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x) r, ⟨φ, φ x, r, hsub, rfl⟩,
    φ.isOpen_inter_preimage Metric.isOpen_ball, hx, Metric.mem_ball_self hr⟩

theorem toI_affSimp_mem {a b : I} (hab : a ≤ b) (u : DeltaQ 1) :
    toI (affSimp ![fromI a, fromI b] u) ∈ Icc a b := by
  have h := toI_affSimp a b u
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  have h0 := (toI u).2.1
  have h1 := (toI u).2.2
  constructor
  · show (a : ℝ) ≤ (toI (affSimp ![fromI a, fromI b] u) : ℝ)
    rw [h]
    nlinarith
  · show (toI (affSimp ![fromI a, fromI b] u) : ℝ) ≤ (b : ℝ)
    rw [h]
    nlinarith

theorem exists_cocycle_period (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] (f : (CQ M).homology 1 →ₗ[ℚ] ℝ) :
    ∃ K : Cocycle M, ∀ c : (CQ M).cycles 1,
      period K ((CQ M).iCycles 1 c) = f ((CQ M).homologyπ 1 c) := by
  classical
  haveI : LocPathConnectedSpace M := ChartedSpace.locPathConnectedSpace ℂ M
  choose W hWd hWo hWx using exists_disc (M := M)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hWo
    (fun x _ => mem_iUnion.2 ⟨x, hWx x⟩)
  have cover : ∀ x : M, ∃ i : s, x ∈ W i := fun x => by
    obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact ⟨⟨w, hw⟩, h⟩
  choose ix hix using cover
  -- an extension of `f ∘ π` from cycles to all `1`-chains
  obtain ⟨r, hr⟩ := (((CQ M).iCycles 1).hom).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 iCycles_injective)
  let F : (CQ M).X 1 →ₗ[ℚ] ℝ := f.comp (((CQ M).homologyπ 1).hom.comp r)
  have Fi : ∀ c : (CQ M).cycles 1, F ((CQ M).iCycles 1 c) = f ((CQ M).homologyπ 1 c) := by
    intro c
    have h : r ((CQ M).iCycles 1 c) = c := LinearMap.congr_fun hr c
    show f ((CQ M).homologyπ 1 (r ((CQ M).iCycles 1 c))) = _
    rw [h]
  have FB : ∀ z ∈ (B1 : Submodule ℚ ((CQ M).X 1)), F z = 0 := by
    rintro z ⟨w, rfl⟩
    show F ((CQ M).d 2 1 w) = 0
    rw [← iCycles_toCycles, Fi, homologyπ_toCycles, map_zero]
  have paths : ∀ (i : s) (x : M), ∃ γ : C(I, M), x ∈ W i →
      γ 0 = i.1 ∧ γ 1 = x ∧ ∀ t, γ t ∈ W i := by
    intro i x
    by_cases h : x ∈ W i
    · obtain ⟨γ, hγ⟩ := disc_path (hWd i) (hWx i) h
      exact ⟨γ.toContinuousMap, fun _ => ⟨γ.source, γ.target, hγ⟩⟩
    · exact ⟨ContinuousMap.const _ x, fun h' => (h h').elim⟩
  choose d hd using paths
  let e (i : s) (x : M) : ℝ := F (ch (d i x))
  have tri : ∀ (i : s) (x y : M) (δ : Path x y), x ∈ W i → y ∈ W i → (∀ t, δ t ∈ W i) →
      e i y - e i x = F (ch δ.toContinuousMap) := by
    intro i x y δ hx hy hδ
    obtain ⟨x0, x1, xm⟩ := hd i x hx
    obtain ⟨y0, y1, ym⟩ := hd i y hy
    have h := FB _ (disc_triangle (hWd i) ⟨d i x, x0, x1⟩ δ ⟨d i y, y0, y1⟩ xm hδ ym)
    rw [map_sub, map_add, sub_eq_zero] at h
    change e i x + F (ch δ.toContinuousMap) = e i y at h
    linarith
  let K : Cocycle M :=
    { ι := s
      U := fun i => W i
      isOpen := fun i => hWo i
      ix := ix
      mem_ix := hix
      b := fun i j x => e i x - e j x
      lc := fun i j x hx => by
        have hV : W i ∩ W j ∈ 𝓝 x :=
          inter_mem ((hWo i).mem_nhds hx.1) ((hWo j).mem_nhds hx.2)
        obtain ⟨V, ⟨hVn, hVpc⟩, hVs⟩ := (path_connected_basis x).mem_iff.1 hV
        filter_upwards [hVn] with y hy
        have J := hVpc.joinedIn x (mem_of_mem_nhds hVn) y hy
        have m : ∀ t, J.somePath t ∈ W i ∩ W j := fun t => hVs (J.somePath_mem t)
        have h1 := tri i x y J.somePath hx.1 (hVs hy).1 (fun t => (m t).1)
        have h2 := tri j x y J.somePath hx.2 (hVs hy).2 (fun t => (m t).2)
        linarith
      coc := fun i j l x _ => by ring }
  have PB : ∀ z ∈ (B1 : Submodule ℚ ((CQ M).X 1)), period K z = 0 := by
    rintro z ⟨w, rfl⟩
    exact period_d K w
  have small : ∀ (j : s) (γ : C(I, M)), (∀ t, γ t ∈ W j) →
      period K (ch γ) = F (ch γ) + e (ix (γ 0)) (γ 0) - e (ix (γ 1)) (γ 1) := by
    intro j γ hγ
    rw [period_ch]
    obtain ⟨G, hG⟩ := K.exists_lift_path γ
    rw [K.integral_eq hG]
    have h := hG.val_eq isPreconnected_univ_unit (i := j) (fun t _ => hγ t)
      (x := 1) (y := 0) (mem_univ _) (mem_univ _)
    change G 1 + (e (ix (γ 1)) (γ 1) - e j (γ 1))
      = G 0 + (e (ix (γ 0)) (γ 0) - e j (γ 0)) at h
    have t := tri j (γ 0) (γ 1) ⟨γ, rfl, rfl⟩ (hγ 0) (hγ 1) hγ
    change e j (γ 1) - e j (γ 0) = F (ch γ) at t
    linarith
  have path : ∀ γ : C(I, M),
      period K (ch γ) = F (ch γ) + e (ix (γ 0)) (γ 0) - e (ix (γ 1)) (γ 1) := by
    intro γ
    obtain ⟨t, t0, tm, ⟨N, tN⟩, hj⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun j : s => γ ⁻¹' W j) (fun j => (hWo j).preimage γ.continuous)
      (fun z _ => mem_iUnion.2 ⟨ix (γ z), hix _⟩)
    have piece : ∀ k, period K (seg γ (t k) (t (k + 1))) = F (seg γ (t k) (t (k + 1)))
        + (e (ix (γ (t k))) (γ (t k)) - e (ix (γ (t (k + 1)))) (γ (t (k + 1)))) := by
      intro k
      obtain ⟨j, hz⟩ := hj k
      let τ : C(DeltaQ 1, M) := (γ.comp toI).comp (affSimp ![fromI (t k), fromI (t (k + 1))])
      have mem : ∀ u, τ u ∈ W j := fun u => hz (toI_affSimp_mem (tm k.le_succ) u)
      have v0 : τ (fromI 0) = γ (t k) := by
        show γ (toI (affSimp ![fromI (t k), fromI (t (k + 1))] (fromI 0))) = γ (t k)
        rw [fromI_zero, affSimp_vertexPt]
        show γ (toI (fromI (t k))) = γ (t k)
        rw [toI_fromI]
      have v1 : τ (fromI 1) = γ (t (k + 1)) := by
        show γ (toI (affSimp ![fromI (t k), fromI (t (k + 1))] (fromI 1))) = γ (t (k + 1))
        rw [fromI_one, affSimp_vertexPt]
        show γ (toI (fromI (t (k + 1)))) = γ (t (k + 1))
        rw [toI_fromI]
      have hs : seg γ (t k) (t (k + 1)) = ch (τ.comp fromI) := one_eq_ch τ
      rw [hs, small j (τ.comp fromI) (fun r => mem _)]
      show _ + e (ix (τ (fromI 0))) (τ (fromI 0)) - e (ix (τ (fromI 1))) (τ (fromI 1)) = _
      rw [v0, v1]
      ring
    have h1 := sum_seg γ t N
    rw [t0, tN N le_rfl, seg_zero_one] at h1
    have p := PB _ h1
    have q := FB _ h1
    rw [map_sub, map_sum, sub_eq_zero] at p q
    rw [← p, ← q]
    simp only [piece, Finset.sum_add_distrib]
    rw [Finset.sum_range_sub' (fun k => e (ix (γ (t k))) (γ (t k))), t0, tN N le_rfl]
    ring
  let H : (CQ M).X 0 →ₗ[ℚ] (CQ M).X 1 :=
    (Finsupp.linearCombination ℚ
      (fun p : C(DeltaQ 0, M) => ch (d (ix (p (vertexPt 0))) (p (vertexPt 0)))) :
      (C(DeltaQ 0, M) →₀ ℚ) →ₗ[ℚ] (CQ M).X 1)
  have Hpt : ∀ x : M, H (pt x) = ch (d (ix x) x) := fun x => by
    show Finsupp.linearCombination ℚ
      (fun p : C(DeltaQ 0, M) => ch (d (ix (p (vertexPt 0))) (p (vertexPt 0))))
      (Finsupp.single (ContinuousMap.const _ x) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have all : ∀ z : (CQ M).X 1, period K z = F z - F (H ((CQ M).d 1 0 z)) := by
    intro z
    refine chain_induction 1
      (P := fun z => period K z = F z - F (H ((CQ M).d 1 0 z))) ?_ ?_ ?_ z
    · simp
    · intro a b ha hb
      rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
      ring
    · intro τ a
      have h : simplexChain τ a = a • one τ := simplexChain_eq_smul τ a
      rw [h, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
      congr 1
      rw [d_one, map_sub, map_sub, Hpt, Hpt, one_eq_ch, path]
      show F (ch (τ.comp fromI)) + e (ix (τ (fromI 0))) (τ (fromI 0))
          - e (ix (τ (fromI 1))) (τ (fromI 1))
        = F (ch (τ.comp fromI))
          - (e (ix (τ (fromI 1))) (τ (fromI 1)) - e (ix (τ (fromI 0))) (τ (fromI 0)))
      ring
  refine ⟨K, fun c => ?_⟩
  rw [all, d_iCycles, map_zero, map_zero, sub_zero, Fi]

end ImplicitAtlas.Full.DM.Impl.PeriodDual
