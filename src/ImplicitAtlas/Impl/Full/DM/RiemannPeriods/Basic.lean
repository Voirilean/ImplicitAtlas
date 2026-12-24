import ImplicitAtlas.Impl.Full.DM.RiemannPeriods.Homology

/-! Linear dependence of periods on a compact surface of genus zero
(Forster, *Lectures on Riemann Surfaces*, §15.5 and §19). -/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter VFC

noncomputable section

namespace ImplicitAtlas.Full.DM.Impl.RiemannPeriods

theorem periodDependence (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (hM : Module.finrank ℚ (VFC.HQ 1 M) / 2 = 0)
    (ι : Type) (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : Fin 2 → ι → ι → M → ℝ)
    (hlc : ∀ k i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, c k i j y = c k i j x)
    (hco : ∀ k i j l, ∀ x ∈ U i ∩ U j ∩ U l, c k i j x + c k j l x = c k i l x) :
    ∃ a : Fin 2 → ℝ, a ≠ 0 ∧ ∃ d : ι → M → ℝ,
      (∀ i, ∀ x ∈ U i, ∀ᶠ y in 𝓝 x, d i y = d i x) ∧
      ∀ i j, ∀ x ∈ U i ∩ U j, ∑ k, a k * c k i j x = d j x - d i x := by
  choose ix hix using hcover
  let K (k : Fin 2) : Cocycle M := ⟨ι, U, hU, ix, hix, c k, hlc k, hco k⟩
  have hfin : Module.Finite ℚ ((CQ M).homology 1) := finite_H1
  have hr : Module.finrank ℚ ((CQ M).homology 1) ≤ 1 := by
    have h : Module.finrank ℚ ((CQ M).homology 1) / 2 = 0 := hM
    omega
  obtain ⟨g, hg⟩ := finrank_le_one_iff.1 hr
  obtain ⟨c0, hc0⟩ := homologyπ_surjective (M := M) g
  let z0 : (CQ M).X 1 := (CQ M).iCycles 1 c0
  have prop : ∀ z : (CQ M).X 1, (CQ M).d 1 0 z = 0 →
      ∃ q : ℚ, ∀ k, period (K k) z = q • period (K k) z0 := by
    intro z hz
    obtain ⟨cz, hcz⟩ : ∃ cz : (CQ M).cycles 1, (CQ M).iCycles 1 cz = z :=
      ⟨(CQ M).cyclesMk z 0 (by simp) hz, (CQ M).i_cyclesMk z 0 (by simp) hz⟩
    obtain ⟨q, hq⟩ := hg ((CQ M).homologyπ 1 cz)
    have h0 : (CQ M).homologyπ 1 (cz - q • c0) = 0 := by
      have hc0' : (CQ M).homologyπ 1 c0 = g := hc0
      rw [map_sub, map_smul, hc0', hq, sub_self]
    obtain ⟨w, hw⟩ := boundary_of_homologyπ_zero _ h0
    refine ⟨q, fun k => ?_⟩
    have hd : (CQ M).d 2 1 w = z - q • z0 := by
      rw [← iCycles_toCycles, hw, map_sub, map_smul, hcz]
    have := period_d (K k) w
    rw [hd, map_sub, map_smul, sub_eq_zero] at this
    exact this
  obtain ⟨a, ha, haz⟩ : ∃ a : Fin 2 → ℝ, a ≠ 0 ∧ ∑ k, a k * period (K k) z0 = 0 := by
    by_cases h : period (K 0) z0 = 0 ∧ period (K 1) z0 = 0
    · refine ⟨![1, 0], fun e => ?_, ?_⟩
      · simpa using congrFun e 0
      · simp [Fin.sum_univ_two, h.1]
    · refine ⟨![period (K 1) z0, -period (K 0) z0], fun e => ?_, ?_⟩
      · refine h ⟨?_, ?_⟩
        · simpa using congrFun e 1
        · simpa using congrFun e 0
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        ring
  let L : Cocycle M :=
    { ι := ι
      U := U
      isOpen := hU
      ix := ix
      mem_ix := hix
      b := fun i j x => ∑ k, a k * c k i j x
      lc := fun i j x hx => by
        filter_upwards [hlc 0 i j x hx, hlc 1 i j x hx] with y h0 h1
        simp only [Fin.sum_univ_two, h0, h1]
      coc := fun i j l x hx => by
        simp only [Fin.sum_univ_two]
        linear_combination a 0 * hco 0 i j l x hx + a 1 * hco 1 i j l x hx }
  have hint : ∀ γ : C(I, M), L.integral γ = ∑ k, a k * (K k).integral γ := by
    intro γ
    choose F hF using fun k => (K k).exists_lift_path γ
    have hL : L.IsLiftOn γ (fun t => ∑ k, a k * F k t) univ := by
      intro t₀ h0 i hi
      filter_upwards [hF 0 t₀ h0 i hi, hF 1 t₀ h0 i hi] with t e0 e1
      have e0' : F 0 t + c 0 (ix (γ t)) i (γ t) = F 0 t₀ + c 0 (ix (γ t₀)) i (γ t₀) := e0
      have e1' : F 1 t + c 1 (ix (γ t)) i (γ t) = F 1 t₀ + c 1 (ix (γ t₀)) i (γ t₀) := e1
      show (∑ k, a k * F k t) + ∑ k, a k * c k (ix (γ t)) i (γ t)
        = (∑ k, a k * F k t₀) + ∑ k, a k * c k (ix (γ t₀)) i (γ t₀)
      simp only [Fin.sum_univ_two]
      linear_combination a 0 * e0' + a 1 * e1'
    rw [L.integral_eq hL]
    simp only [fun k => (K k).integral_eq (hF k), Fin.sum_univ_two]
    ring
  haveI : LocPathConnectedSpace M := ChartedSpace.locPathConnectedSpace ℂ M
  haveI : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x0⟩ := (inferInstance : Nonempty M)
  have indep : ∀ (x : M) (γ γ' : Path x0 x),
      L.integral γ.toContinuousMap = L.integral γ'.toContinuousMap := by
    intro x γ γ'
    have hz : (CQ M).d 1 0 (ch γ.toContinuousMap - ch γ'.toContinuousMap) = 0 := by
      rw [map_sub, d_ch, d_ch]
      have e1 : γ.toContinuousMap 1 = γ'.toContinuousMap 1 := γ.target.trans γ'.target.symm
      have e0 : γ.toContinuousMap 0 = γ'.toContinuousMap 0 := γ.source.trans γ'.source.symm
      rw [e1, e0, sub_self]
    obtain ⟨q, hq⟩ := prop _ hz
    have h : ∑ k, a k * period (K k) (ch γ.toContinuousMap - ch γ'.toContinuousMap) = 0 := by
      have : ∑ k, a k * period (K k) (ch γ.toContinuousMap - ch γ'.toContinuousMap)
          = (q : ℝ) * ∑ k, a k * period (K k) z0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hq k, Rat.smul_def]
        ring
      rw [this, haz, mul_zero]
    simp only [map_sub, period_ch, mul_sub, Finset.sum_sub_distrib] at h
    rw [hint, hint]
    exact sub_eq_zero.1 h
  let γ (x : M) : Path x0 x := PathConnectedSpace.somePath x0 x
  let D (x : M) : ℝ := L.integral (γ x).toContinuousMap
  refine ⟨a, ha, fun i x => D x + L.b (ix x) i x, fun i x hx => ?_, fun i j x hx => ?_⟩
  · obtain ⟨V, ⟨hVn, hVpc⟩, hVs⟩ := (path_connected_basis x).mem_iff.1
      (inter_mem ((hU i).mem_nhds hx) ((hU (ix x)).mem_nhds (hix x)))
    filter_upwards [hVn] with y hy
    have j := hVpc.joinedIn x (mem_of_mem_nhds hVn) y hy
    let δ := j.somePath
    have hδ : ∀ t, δ t ∈ U i := fun t => (hVs (j.somePath_mem t)).1
    have h1 : D y = D x + L.integral δ.toContinuousMap := by
      show L.integral (γ y).toContinuousMap = _
      rw [indep y (γ y) ((γ x).trans δ), L.integral_trans]
    obtain ⟨F, hF⟩ := L.exists_lift_path δ.toContinuousMap
    have h2 := hF.val_eq isPreconnected_univ_unit (i := i) (fun t _ => hδ t)
      (x := 1) (y := 0) (mem_univ _) (mem_univ _)
    have h3 : F 1 + L.b (ix y) i y = F 0 + L.b (ix x) i x := by
      have e1 : δ.toContinuousMap 1 = y := δ.target
      have e0 : δ.toContinuousMap 0 = x := δ.source
      simp only [Cocycle.val, e0, e1] at h2
      exact h2
    show D y + L.b (ix y) i y = D x + L.b (ix x) i x
    rw [h1, L.integral_eq hF]
    linarith
  · have h := L.add_b (i := ix x) (j := i) (l := j) (hix x) hx.1 hx.2
    show L.b i j x = D x + L.b (ix x) j x - (D x + L.b (ix x) i x)
    linarith

end ImplicitAtlas.Full.DM.Impl.RiemannPeriods
