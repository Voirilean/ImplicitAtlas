import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov

/-!
# Homology of constant bubbles & trivial cylinders, Liouville constancy, and `wholeGraph` structure

Provides foundational lemmas for `XT3_HF_TRAJ_COMPACT_STABILIZE`:
1. `sphereChain_const_eq_zero`: constant bubble spheres have identically zero `sphereChain`.
2. `annulusChain_const_in_s_mem_boundaries`: an `s`-independent cylinder has `annulusChain` in
   `AN.FloerCap.boundaries X` (explicit 8-tetrahedron coboundary).
3. `cylinder_const_on_bubble`: `T.cylinder i c` is constant on every bubble branch `c ≠ T.main i`
   by Liouville's theorem on `AN.RiemannSphere`.
4. `morseLine_const_of_vertex_eq`: if `p.vertex i.castSucc = p.vertex i.succ` then `p.line i` is
   constant at that vertex.
5. `orbit_eq_of_trivial_piece`: a trivial piece (constant Morse path, `s`-independent main
   cylinder, constant bubbles) has equal capped endpoint orbits.
6. `wholeGraph_eq_union`: explicit characterization of `FloerTrajectoryData.wholeGraph` as the
   union of the punctured graph and the `k + 1` asymptotic circles over `T.markPoint j`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

open scoped Classical Manifold Topology ContDiff
open Filter Set

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

/-! ### 0. Continuity of `AN.unitCircleToAngle.symm` and `orbit.angleLoop` -/

theorem continuous_unitCircleToAngle_symm : Continuous (AN.unitCircleToAngle.symm) := by
  have hq : Topology.IsQuotientMap (QuotientAddGroup.mk : ℝ → AN.AngleCircle) :=
    QuotientAddGroup.isQuotientMap_mk _
  rw [hq.continuous_iff]
  have hfun : (AN.unitCircleToAngle.symm ∘ (QuotientAddGroup.mk : ℝ → AN.AngleCircle)) =
      fun t : ℝ => (((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) := by
    funext t
    apply AN.unitCircleToAngle.injective
    simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
    change (t : AN.AngleCircle) = AN.unitCircleToAngle ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)
    rw [AN.unitCircleToAngle_mk]
    have hmul : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp [Real.pi_ne_zero]
    rw [hmul]
  rw [hfun]
  exact continuous_quot_mk.comp (continuous_id.div_const _)

theorem continuous_orbit_angleLoop {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {symp : AN.SymplecticStructure 𝓘(ℝ, E) X}
    {H : X → AN.FloerTime → ℝ} (γ : AN.FloerCappedOrbit symp H) :
    Continuous γ.angleLoop := by
  have hq : Topology.IsQuotientMap (QuotientAddGroup.mk : ℝ → AN.FloerTime) :=
    QuotientAddGroup.isQuotientMap_mk _
  have hloop : Continuous γ.loop := hq.continuous_iff.mpr γ.smooth.continuous
  exact hloop.comp continuous_unitCircleToAngle_symm

/-! ### 1. Constant spheres and `s`-independent annuli in `AN.FloerCap.boundaries` -/

section Chains

variable {X : Type} [TopologicalSpace X]

omit [TopologicalSpace X] in
theorem sphereChain_const_eq_zero (f : AN.RiemannSphere → X)
    (hf : ∀ x y : AN.RiemannSphere, f x = f y) :
    AN.sphereChain f = 0 := by
  unfold AN.sphereChain
  have heq : (f ∘ AN.sphereParam) = fun _ => f OnePoint.infty := by
    funext p
    exact hf (AN.sphereParam p) OnePoint.infty
  rw [heq, sub_self]

private def tri1 (g : ℝ → X) (a b c : ℝ) : AN.FloerSimplex 2 → X :=
  fun p => g ((1 - p.val 1) * a + (p.val 1 - p.val 0) * b + p.val 0 * c)

private def tet1 (g : ℝ → X) (hg : Continuous g) (a b c d : ℝ) : C(AN.FloerSimplex 3, X) where
  toFun p :=
    g ((1 - p.val 2) * a + (p.val 2 - p.val 1) * b + (p.val 1 - p.val 0) * c + p.val 0 * d)
  continuous_toFun := by
    have h0 : Continuous (fun p : AN.FloerSimplex 3 => p.val 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    have h1 : Continuous (fun p : AN.FloerSimplex 3 => p.val 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have h2 : Continuous (fun p : AN.FloerSimplex 3 => p.val 2) :=
      (continuous_apply 2).comp continuous_subtype_val
    exact hg.comp (((((continuous_const.sub h2).mul continuous_const).add
      ((h2.sub h1).mul continuous_const)).add
      ((h1.sub h0).mul continuous_const)).add
      (h0.mul continuous_const))

private lemma sup'_fin3 (f : Fin 3 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (max (f 0) (f 1)) (f 2) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun r _ => ?_
    fin_cases r
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le
      (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
      (Finset.le_sup' f (Finset.mem_univ 2))

private lemma faceInclusion_succAbove_coords (i : Fin 4) (q : AN.FloerSimplex 2) :
    let p := AN.FloerSimplex.faceInclusion (m := 2) (n := 3) (Fin.succAboveOrderEmb i) q
    (i = 0 → p.val 0 = q.val 0 ∧ p.val 1 = q.val 1 ∧ p.val 2 = 1) ∧
    (i = 1 → p.val 0 = q.val 0 ∧ p.val 1 = q.val 1 ∧ p.val 2 = q.val 1) ∧
    (i = 2 → p.val 0 = q.val 0 ∧ p.val 1 = q.val 0 ∧ p.val 2 = q.val 1) ∧
    (i = 3 → p.val 0 = 0 ∧ p.val 1 = q.val 0 ∧ p.val 2 = q.val 1) := by
  have hq0_lo : 0 ≤ q.val 0 := (q.property.2 0).1
  have hq0_hi : q.val 0 ≤ 1 := (q.property.2 0).2
  have hq1_lo : 0 ≤ q.val 1 := (q.property.2 1).1
  have hq1_hi : q.val 1 ≤ 1 := (q.property.2 1).2
  have hq_le : q.val 0 ≤ q.val 1 := q.property.1 (by decide : (0 : Fin 2) ≤ 1)
  have htail0 : AN.FloerSimplex.tail q 0 = 1 := by simp [AN.FloerSimplex.tail]
  have htail1 : AN.FloerSimplex.tail q 1 = q.val 1 := by simp [AN.FloerSimplex.tail]
  have htail2 : AN.FloerSimplex.tail q 2 = q.val 0 := by simp [AN.FloerSimplex.tail]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩ <;>
    · dsimp only [AN.FloerSimplex.faceInclusion, AN.FloerSimplex.faceMap, Function.Embedding.coeFn_mk]
      rw [sup'_fin3]
      simp [Fin.succAboveOrderEmb, Fin.succAbove, htail0, htail1, htail2, h3,
        hq0_lo, hq0_hi, hq1_lo, hq1_hi, hq_le]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩ <;>
    · dsimp only [AN.FloerSimplex.faceInclusion, AN.FloerSimplex.faceMap, Function.Embedding.coeFn_mk]
      rw [sup'_fin3]
      simp [Fin.succAboveOrderEmb, Fin.succAbove, htail0, htail1, htail2, h3,
        hq0_lo, hq0_hi, hq1_lo, hq1_hi, hq_le]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩ <;>
    · dsimp only [AN.FloerSimplex.faceInclusion, AN.FloerSimplex.faceMap, Function.Embedding.coeFn_mk]
      rw [sup'_fin3]
      simp [Fin.succAboveOrderEmb, Fin.succAbove, htail0, htail1, htail2, h3,
        hq0_lo, hq0_hi, hq1_lo, hq1_hi, hq_le]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩ <;>
    · dsimp only [AN.FloerSimplex.faceInclusion, AN.FloerSimplex.faceMap, Function.Embedding.coeFn_mk]
      rw [sup'_fin3]
      simp [Fin.succAboveOrderEmb, Fin.succAbove, htail0, htail1, htail2, h3,
        hq0_lo, hq0_hi, hq1_lo, hq1_hi, hq_le]

private lemma tetraBoundary_tet1 (g : ℝ → X) (hg : Continuous g) (a b c d : ℝ) :
    AN.FloerCap.tetraBoundary (tet1 g hg a b c d) =
      FreeAbelianGroup.of (tri1 g b c d) - FreeAbelianGroup.of (tri1 g a c d) +
      FreeAbelianGroup.of (tri1 g a b d) - FreeAbelianGroup.of (tri1 g a b c) := by
  unfold AN.FloerCap.tetraBoundary
  have h0 : (fun q : AN.FloerSimplex 2 =>
      tet1 g hg a b c d (AN.FloerSimplex.faceInclusion (m := 2) (n := 3)
        (Fin.succAboveOrderEmb 0) q)) = tri1 g b c d := by
    funext q
    obtain ⟨hq0, hq1, hq2⟩ := (faceInclusion_succAbove_coords 0 q).1 rfl
    simp only [tet1, ContinuousMap.coe_mk, tri1, hq0, hq1, hq2]
    congr 1; ring
  have h1 : (fun q : AN.FloerSimplex 2 =>
      tet1 g hg a b c d (AN.FloerSimplex.faceInclusion (m := 2) (n := 3)
        (Fin.succAboveOrderEmb 1) q)) = tri1 g a c d := by
    funext q
    obtain ⟨hq0, hq1, hq2⟩ := (faceInclusion_succAbove_coords 1 q).2.1 rfl
    simp only [tet1, ContinuousMap.coe_mk, tri1, hq0, hq1, hq2]
    congr 1; ring
  have h2 : (fun q : AN.FloerSimplex 2 =>
      tet1 g hg a b c d (AN.FloerSimplex.faceInclusion (m := 2) (n := 3)
        (Fin.succAboveOrderEmb 2) q)) = tri1 g a b d := by
    funext q
    obtain ⟨hq0, hq1, hq2⟩ := (faceInclusion_succAbove_coords 2 q).2.2.1 rfl
    simp only [tet1, ContinuousMap.coe_mk, tri1, hq0, hq1, hq2]
    congr 1; ring
  have h3 : (fun q : AN.FloerSimplex 2 =>
      tet1 g hg a b c d (AN.FloerSimplex.faceInclusion (m := 2) (n := 3)
        (Fin.succAboveOrderEmb 3) q)) = tri1 g a b c := by
    funext q
    obtain ⟨hq0, hq1, hq2⟩ := (faceInclusion_succAbove_coords 3 q).2.2.2 rfl
    simp only [tet1, ContinuousMap.coe_mk, tri1, hq0, hq1, hq2]
    congr 1; ring
  dsimp only
  rw [h0, h1, h2, h3]

theorem annulusChain_const_in_s_mem_boundaries (γ : AN.AngleCircle → X) (hγ : Continuous γ) :
    AN.annulusChain (AN.compactifiedCylinderMap (fun q => γ q.1) γ γ) ∈
      AN.FloerCap.boundaries X := by
  let g : ℝ → X := fun t => γ (t : AN.AngleCircle)
  have hg : Continuous g := hγ.comp continuous_quot_mk
  have hU : AN.compactifiedCylinderMap (fun q => γ q.1) γ γ = fun q : ℝ × ℝ => g q.1 := by
    funext ⟨t, ρ⟩
    unfold AN.compactifiedCylinderMap
    split_ifs <;> rfl
  rw [hU]
  have htri : ∀ (a b c : ℝ × ℝ),
      AN.triTerm (fun q : ℝ × ℝ => g q.1) a b c =
        AN.orientSign a b c • FreeAbelianGroup.of (tri1 g a.1 b.1 c.1) :=
    fun _ _ _ => rfl
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ := AN.annulus_orientSigns
  set t₁ : ℝ := 2 * Real.pi / 3
  set t₂ : ℝ := 4 * Real.pi / 3
  set t₃ : ℝ := 2 * Real.pi
  have hann : AN.annulusChain (fun q : ℝ × ℝ => g q.1) =
      (-FreeAbelianGroup.of (tri1 g 0 t₁ 0) + FreeAbelianGroup.of (tri1 g t₁ 0 t₁)) +
      (-FreeAbelianGroup.of (tri1 g t₁ t₂ t₁) + FreeAbelianGroup.of (tri1 g t₂ t₁ t₂)) +
      (FreeAbelianGroup.of (tri1 g t₃ t₂ t₂) - FreeAbelianGroup.of (tri1 g t₃ t₃ t₂)) := by
    unfold AN.annulusChain
    dsimp only
    rw [htri, htri, htri, htri, htri, htri, hs1, hs2, hs3, hs4, hs5, hs6]
    simp only [neg_smul, one_smul]
    abel
  have hper : tri1 g t₃ t₃ t₃ = tri1 g 0 0 0 := by
    funext p
    simp only [tri1, g, t₃]
    have hval : (1 - p.val 1) * (2 * Real.pi) + (p.val 1 - p.val 0) * (2 * Real.pi) +
        p.val 0 * (2 * Real.pi) = 2 * Real.pi := by ring
    have h0 : (1 - p.val 1) * 0 + (p.val 1 - p.val 0) * 0 + p.val 0 * 0 = 0 := by ring
    rw [hval, h0, AddCircle.coe_period, QuotientAddGroup.mk_zero]
  have hmem : ∀ a b c d : ℝ,
      AN.FloerCap.tetraBoundary (tet1 g hg a b c d) ∈ AN.FloerCap.boundaries X :=
    fun a b c d => AddSubgroup.subset_closure ⟨tet1 g hg a b c d, rfl⟩
  let B :=
    AN.FloerCap.tetraBoundary (tet1 g hg 0 t₁ 0 t₁) +
    AN.FloerCap.tetraBoundary (tet1 g hg 0 0 0 t₁) +
    AN.FloerCap.tetraBoundary (tet1 g hg 0 t₁ t₁ t₁) +
    AN.FloerCap.tetraBoundary (tet1 g hg t₁ t₂ t₁ t₂) +
    AN.FloerCap.tetraBoundary (tet1 g hg t₁ t₁ t₁ t₂) +
    AN.FloerCap.tetraBoundary (tet1 g hg t₁ t₂ t₂ t₂) -
    AN.FloerCap.tetraBoundary (tet1 g hg t₃ t₂ t₂ t₂) -
    AN.FloerCap.tetraBoundary (tet1 g hg t₃ t₃ t₃ t₂)
  have hB_mem : B ∈ AN.FloerCap.boundaries X := by
    refine sub_mem (sub_mem (add_mem (add_mem (add_mem (add_mem (add_mem
      (hmem _ _ _ _) (hmem _ _ _ _)) (hmem _ _ _ _)) (hmem _ _ _ _))
      (hmem _ _ _ _)) (hmem _ _ _ _)) (hmem _ _ _ _)) (hmem _ _ _ _)
  have hB_eq : B = AN.annulusChain (fun q : ℝ × ℝ => g q.1) := by
    rw [hann]
    dsimp only [B]
    rw [tetraBoundary_tet1, tetraBoundary_tet1, tetraBoundary_tet1, tetraBoundary_tet1,
      tetraBoundary_tet1, tetraBoundary_tet1, tetraBoundary_tet1, tetraBoundary_tet1, hper]
    abel
  rwa [← hB_eq]

end Chains

/-! ### 2. Liouville constancy of `T.cylinder` on bubble branches -/

section Liouville

theorem cylinder_const_on_bubble {k : ℕ} (T : AN.FloerCylinderTree k)
    (i : Fin k) (c : T.Branch) (hci : T.pieceOf c = i) (hcb : c ≠ T.main i)
    (x y : AN.RiemannSphere) : T.cylinder i c x = T.cylinder i c y := by
  let f : AN.RiemannSphere → ℂ := fun z => (T.cylinder i c z).coord
  have hdom : AN.cylinderDomain T.main T.negEnd T.posEnd i c = Set.univ := by
    unfold AN.cylinderDomain
    rw [if_neg hcb]
  have hmdiff : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f := by
    have h := T.cylinder_holomorphic i c hci
    rw [hdom] at h
    exact mdifferentiableOn_univ.mp h
  have hf_cont : Continuous f := hmdiff.continuous
  let g : ℂ → ℂ := fun z => f (OnePoint.some z)
  have hg_diff : Differentiable ℂ g := by
    intro z
    have hcoe : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (OnePoint.some : ℂ → AN.RiemannSphere) z := by
      have hch := (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := 1)
        (x := (OnePoint.some 0 : AN.RiemannSphere))).mdifferentiableOn le_rfl
      have hchart : chartAt ℂ (OnePoint.some (0 : ℂ) : AN.RiemannSphere) = AN.RiemannSphere.chart0 := by
        show (if (OnePoint.some (0 : ℂ) : AN.RiemannSphere) = OnePoint.infty then
          AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
        rw [if_neg (OnePoint.coe_ne_infty 0)]
      rw [hchart] at hch
      have hz_tgt : z ∈ AN.RiemannSphere.chart0.target := trivial
      exact (hch z hz_tgt).mdifferentiableAt (AN.RiemannSphere.chart0.open_target.mem_nhds hz_tgt)
    have hcomp := (hmdiff (OnePoint.some z)).comp z hcoe
    exact mdifferentiableAt_iff_differentiableAt.mp hcomp
  have hg_bdd : Bornology.IsBounded (Set.range g) := by
    refine (isCompact_range hf_cont).isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨OnePoint.some z, rfl⟩
  have hg_const : ∀ z : ℂ, g z = g 0 := fun z =>
    hg_diff.apply_eq_apply_of_bounded hg_bdd z 0
  have hf_const : ∀ z : AN.RiemannSphere, f z = g 0 := by
    intro z
    induction z using OnePoint.rec with
    | coe w => exact hg_const w
    | infty =>
      have hlim : Tendsto (fun w : ℂ => f (OnePoint.some w)) (coclosedCompact ℂ)
          (𝓝 (f OnePoint.infty)) :=
        hf_cont.continuousAt.tendsto.comp OnePoint.tendsto_coe_infty
      have hlim2 : Tendsto (fun _ : ℂ => g 0) (coclosedCompact ℂ) (𝓝 (g 0)) := tendsto_const_nhds
      have heq_fun : (fun w : ℂ => f (OnePoint.some w)) = fun _ => g 0 := funext hg_const
      rw [heq_fun] at hlim
      haveI : NeBot (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, Filter.neBot_iff]
        intro hbot
        have hempty : (∅ : Set ℂ) ∈ Filter.cocompact ℂ := by rw [hbot]; trivial
        rw [Filter.mem_cocompact] at hempty
        obtain ⟨K, hKcomp, hKsub⟩ := hempty
        have hKuniv : K = Set.univ := by
          ext w; simp only [Set.mem_univ, iff_true]
          by_contra hw; exact hKsub hw
        obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℂ)
        have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R :=
          hR (hKuniv.symm ▸ Set.mem_univ _)
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)] at hmem
        linarith only [hmem, le_max_left R 0]
      exact tendsto_nhds_unique hlim hlim2
  exact AN.Cylinder.coord_injective ((hf_const x).trans (hf_const y).symm)

end Liouville

/-! ### 3. Constant Morse lines and equal capped orbits on trivial pieces -/

section TrivialPiece

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

theorem morseLine_const_of_vertex_eq {n k : ℕ} (p : AN.FloerMorsePath n k) (i : Fin k)
    (hv : p.vertex i.castSucc = p.vertex i.succ) (s : ℝ) :
    p.line i s = AN.FloerSimplex.vertex (p.vertex i.castSucc) := by
  apply Subtype.ext
  funext j
  let g : ℝ → ℝ := fun t => (p.line i t).val j
  have hmono : Monotone g := by
    apply monotone_of_deriv_nonneg
    · exact fun t => (p.flow i t j).differentiableAt
    · intro t
      rw [(p.flow i t j).deriv]
      unfold AN.FloerSimplex.velocity
      have h0 : 0 ≤ (p.line i t).val j := ((p.line i t).property.2 j).1
      have h1 : (p.line i t).val j ≤ 1 := ((p.line i t).property.2 j).2
      have hsin : 0 ≤ Real.sin (Real.pi * (p.line i t).val j) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
          (by nlinarith [Real.pi_pos])
      exact mul_nonneg Real.pi_pos.le hsin
  have hcont_coord : Continuous (fun x : AN.FloerSimplex n => x.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  have hbot : Tendsto g atBot (𝓝 ((AN.FloerSimplex.vertex (p.vertex i.castSucc)).val j)) :=
    (hcont_coord.tendsto _).comp (p.leftLimit i)
  have htop : Tendsto g atTop (𝓝 ((AN.FloerSimplex.vertex (p.vertex i.castSucc)).val j)) := by
    rw [hv]
    exact (hcont_coord.tendsto _).comp (p.rightLimit i)
  have hle : g s ≤ (AN.FloerSimplex.vertex (p.vertex i.castSucc)).val j :=
    ge_of_tendsto htop (eventually_atTop.mpr ⟨s, fun t ht => hmono ht⟩)
  have hge : (AN.FloerSimplex.vertex (p.vertex i.castSucc)).val j ≤ g s :=
    le_of_tendsto hbot (eventually_atBot.mpr ⟨s, fun t ht => hmono ht⟩)
  exact le_antisymm hle hge

theorem tendstoLoopUniformly_eval {M : Type} [TopologicalSpace M]
    {U : AN.Cylinder → M} {γ : AN.AngleCircle → M} {l : Filter ℝ}
    (h : AN.TendstoLoopUniformly U γ l) (t : AN.AngleCircle) :
    Tendsto (fun s => U (t, s)) l (𝓝 (γ t)) := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hopen_compl : IsOpen ({t}ᶜ : Set AN.AngleCircle) := by
    have hinj : Function.Injective (AddCircle.toCircle : AN.AngleCircle → Circle) :=
      AddCircle.injective_toCircle (by positivity)
    have hpre : ({t}ᶜ : Set AN.AngleCircle) =
        (AddCircle.toCircle : AN.AngleCircle → Circle) ⁻¹' {AddCircle.toCircle t}ᶜ := by
      ext u; simp [hinj.eq_iff]
    rw [hpre]
    exact isOpen_compl_singleton.preimage AddCircle.continuous_toCircle
  rw [tendsto_nhds]
  intro V hV hγt
  have hmem : ∀ᶠ s in l, ∀ t', (U (t', s), t') ∈ (V ×ˢ Set.univ ∪ (Set.univ ×ˢ {t}ᶜ)) := by
    refine h _ ((hV.prod isOpen_univ).union (isOpen_univ.prod hopen_compl)) ?_
    intro t'
    by_cases ht' : t' = t
    · subst ht'; exact Or.inl ⟨hγt, trivial⟩
    · exact Or.inr ⟨trivial, ht'⟩
  filter_upwards [hmem] with s hs
  rcases hs t with ⟨hU, _⟩ | ⟨_, hne⟩
  · exact hU
  · exact absurd rfl hne

private lemma cappedOrbit_eq_of_loop_cap {symp : AN.SymplecticStructure 𝓘(ℝ, E) X}
    {H : X → AN.FloerTime → ℝ} (o₀ o₁ : AN.FloerCappedOrbit symp H)
    (hloop : o₀.loop = o₁.loop) (hcap : HEq o₀.cap o₁.cap) : o₀ = o₁ := by
  cases o₀; cases o₁
  dsimp only at hloop hcap
  subst hloop
  rw [heq_eq_eq] at hcap
  subst hcap
  rfl

private lemma orbit_cast_eq_of_loop_cap {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v₀ v₁ : Fin (n + 1)} (hv : v₀ = v₁)
    (o₀ : σ.Orbit v₀) (o₁ : σ.Orbit v₁)
    (hloop : o₀.loop = o₁.loop) (hcap : HEq o₀.cap o₁.cap) :
    cast (congrArg σ.Orbit hv) o₀ = o₁ := by
  subst hv
  exact cappedOrbit_eq_of_loop_cap o₀ o₁ hloop hcap

private lemma floerCap_cast_chain_and_toClass {γ₀ γ₁ : AN.FloerTime → X}
    (h : γ₀ = γ₁) (D : AN.FloerCap γ₀) :
    (h ▸ D : AN.FloerCap γ₁).chain = D.chain ∧
    HEq (h ▸ D : AN.FloerCap γ₁).toClass D.toClass := by
  subst h
  exact ⟨rfl, HEq.rfl⟩

theorem orbit_eq_of_trivial_piece {M : GW.ClosedSymplectic E X} {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (b : FloerTrajectory σ γm γp k) (i : Fin k)
    (hv : b.line.vertex i.castSucc = b.line.vertex i.succ)
    (hs : ∀ t s₁ s₂,
      b.tree.mainCylinderMap b.building.map i (t, s₁) =
        b.tree.mainCylinderMap b.building.map i (t, s₂))
    (hbub : ∀ c : b.tree.Branch, b.tree.pieceOf c = i → c ≠ b.tree.main i →
      ∀ x y : AN.RiemannSphere, b.building.map i c x = b.building.map i c y) :
    (∀ t s, b.tree.mainCylinderMap b.building.map i (t, s) =
      (b.building.orbit i.castSucc).angleLoop t) ∧
    cast (congrArg σ.Orbit hv) (b.building.orbit i.castSucc) = b.building.orbit i.succ := by
  haveI : T2Space X := M.hausdorff
  have hmain_neg : ∀ t s, b.tree.mainCylinderMap b.building.map i (t, s) =
      (b.building.orbit i.castSucc).angleLoop t := by
    intro t s
    have h1 := tendstoLoopUniformly_eval (b.building.asymptotic_neg i) t
    have hconst : (fun s' => b.tree.mainCylinderMap b.building.map i (t, s')) =
        fun _ => b.tree.mainCylinderMap b.building.map i (t, s) :=
      funext fun s' => hs t s' s
    rw [hconst] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  have hmain_pos : ∀ t s, b.tree.mainCylinderMap b.building.map i (t, s) =
      (b.building.orbit i.succ).angleLoop t := by
    intro t s
    have h1 := tendstoLoopUniformly_eval (b.building.asymptotic_pos i) t
    have hconst : (fun s' => b.tree.mainCylinderMap b.building.map i (t, s')) =
        fun _ => b.tree.mainCylinderMap b.building.map i (t, s) :=
      funext fun s' => hs t s' s
    rw [hconst] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  have hangle : (b.building.orbit i.castSucc).angleLoop = (b.building.orbit i.succ).angleLoop := by
    funext t
    exact (hmain_neg t 0).symm.trans (hmain_pos t 0)
  have hloop : (b.building.orbit i.castSucc).loop = (b.building.orbit i.succ).loop := by
    funext τ
    have h := congrFun hangle (AN.unitCircleToAngle τ)
    simpa [AN.FloerCappedOrbit.angleLoop] using h
  refine ⟨hmain_neg, ?_⟩
  obtain ⟨D₀, hD₀⟩ := (b.building.orbit i.castSucc).boundsDisk
  obtain ⟨D₁, hD₁⟩ := (b.building.orbit i.succ).boundsDisk
  have hhom := b.building.homology i D₀ D₁ hD₀ hD₁
  have hpiece_eq : b.tree.pieceChain b.building.map (b.building.orbit i.castSucc).angleLoop
      (b.building.orbit i.succ).angleLoop i =
      AN.annulusChain (AN.compactifiedCylinderMap
        (fun q => (b.building.orbit i.castSucc).angleLoop q.1)
        (b.building.orbit i.castSucc).angleLoop
        (b.building.orbit i.castSucc).angleLoop) := by
    unfold AN.FloerCylinderTree.pieceChain
    have hsum0 : ∑ c ∈ Finset.univ.filter (fun c : b.tree.Branch =>
        b.tree.pieceOf c = i ∧ c ≠ b.tree.main i),
        AN.sphereChain (b.building.map i c) = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [Finset.mem_filter] at hc
      exact sphereChain_const_eq_zero _ (hbub c hc.2.1 hc.2.2)
    rw [hsum0, add_zero, ← hangle]
    congr 1
    funext q
    congr 1
    funext ⟨t, s⟩
    exact hmain_neg t s
  have hpiece_mem : b.tree.pieceChain b.building.map (b.building.orbit i.castSucc).angleLoop
      (b.building.orbit i.succ).angleLoop i ∈ AN.FloerCap.boundaries X := by
    rw [hpiece_eq]
    exact annulusChain_const_in_s_mem_boundaries _ (continuous_orbit_angleLoop _)
  have hsub_mem : D₁.chain - D₀.chain ∈ AN.FloerCap.boundaries X := by
    have := add_mem hhom hpiece_mem
    rwa [sub_add_cancel] at this
  have hcap_heq : HEq (b.building.orbit i.castSucc).cap (b.building.orbit i.succ).cap := by
    rw [← hD₀, ← hD₁]
    let D₀' : AN.FloerCap (b.building.orbit i.succ).loop := hloop ▸ D₀
    obtain ⟨hD₀'_chain, hD₀'_toClass⟩ := floerCap_cast_chain_and_toClass hloop D₀
    have hcls : D₀'.toClass = D₁.toClass := by
      rw [AN.FloerCap.toClass_eq_iff, hD₀'_chain]
      have := neg_mem hsub_mem
      rwa [neg_sub] at this
    exact hD₀'_toClass.symm.trans (heq_of_eq hcls)
  exact orbit_cast_eq_of_loop_cap hv (b.building.orbit i.castSucc) (b.building.orbit i.succ)
    hloop hcap_heq

end TrivialPiece

/-! ### 4. Explicit union characterization of `FloerTrajectoryData.wholeGraph` -/

section WholeGraph

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Pointwise observation map of a `FloerTrajectoryData` on its normalization. -/
def trajObs {M : GW.ClosedSymplectic E X} {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectoryData σ γm γp k) (q : a.tree.Preimage) : GraphSpace X n :=
  (a.building.value q,
    (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).1,
    a.line.line (a.tree.pieceOf q.1) (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).2)

/-- Punctured predicate on the normalization of a `FloerTrajectoryData`. -/
def trajPunctured {M : GW.ClosedSymplectic E X} {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectoryData σ γm γp k) (q : a.tree.Preimage) : Prop :=
  q.2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf q.1) q.1

/-- Universal-curve image of a curve point `z : T.Curve` under `L : FloerAuxMarks T r`. -/
def auxPointCurve {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (z : T.Curve) : DM.PointedClasses 0 (2 + r) :=
  GW.intoUniversal L.markedCurve (L.presentation.curve.symm z)

theorem auxPointCurve_curveMk {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (q : T.Preimage) :
    auxPointCurve L (T.curveMk q) = L.point q := rfl

/-- The explicit closed set describing `a.wholeGraph D L`: punctured graph points together with
the `k + 1` asymptotic circles over `a.tree.markPoint j`. -/
def explicitWholeGraph {M : GW.ClosedSymplectic E X} {n k r : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r) :
    Set (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
  {z | ∃ q : a.tree.Preimage, trajPunctured a q ∧ z = (trajObs a q, L.point q)} ∪
  ⋃ j : Fin (k + 1),
    {z | ∃ t : AN.AngleCircle,
      z = (((a.building.orbit j).angleLoop t, t, AN.FloerSimplex.vertex (a.line.vertex j)),
        auxPointCurve L (a.tree.markPoint j))}

/-- Homeomorphism between `AN.AngleCircle` and `Circle`. -/
def angleCircleHomeoCircle : AN.AngleCircle ≃ₜ Circle := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (AddCircle.toCircle : AN.AngleCircle → Circle)
      ⟨AddCircle.injective_toCircle (by positivity), fun u => by
        refine ⟨((Complex.arg u.val : ℝ) : AN.AngleCircle), ?_⟩
        rw [AddCircle.toCircle_apply_mk]
        have h1 : 2 * Real.pi / (2 * Real.pi) * Complex.arg u.val = Complex.arg u.val := by
          field_simp [Real.pi_ne_zero]
        rw [h1, Circle.exp_arg u]⟩)
    AddCircle.continuous_toCircle

theorem continuousOn_cylinder {k : ℕ} (T : AN.FloerCylinderTree k)
    (i : Fin k) (c : T.Branch) (hci : T.pieceOf c = i) :
    ContinuousOn (T.cylinder i c) (AN.cylinderDomain T.main T.negEnd T.posEnd i c) := by
  have hmd := (T.cylinder_holomorphic i c hci).continuousOn
  have hcoord : ∀ x ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i c,
      T.cylinder i c x = AN.Cylinder.ofC (T.cylinder i c x).coord := fun x _ =>
    (AN.Cylinder.ofC_coord _).symm
  refine ContinuousOn.congr ?_ hcoord
  have hne : ∀ x ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i c, (T.cylinder i c x).coord ≠ 0 :=
    fun x _ => AN.Cylinder.coord_ne_zero _
  have hofC : ContinuousOn AN.Cylinder.ofC {z : ℂ | z ≠ 0} := by
    let eC := angleCircleHomeoCircle
    let unit : ℂ → Circle := fun w =>
      if hw : w = 0 then 1
      else ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w),
          div_self (norm_ne_zero_iff.mpr hw)])⟩
    intro z hz
    have hnorm : ContinuousAt (fun w : ℂ => ‖w‖) z := continuous_norm.continuousAt
    have hlog : ContinuousAt (fun w : ℂ => Real.log ‖w‖) z :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).comp hnorm
    have hunit : ContinuousAt unit z := by
      have hdiv : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) z :=
        continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp hnorm)
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
      have hev : (fun w : ℂ => (unit w : ℂ)) =ᶠ[𝓝 z] fun w : ℂ => w / (‖w‖ : ℂ) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
        simp only [unit, dif_neg (show w ≠ 0 from hw)]
      exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hdiv.congr hev.symm)
    have hpair : ContinuousAt (fun w : ℂ => (eC.symm (unit w), Real.log ‖w‖)) z :=
      (eC.symm.continuous.continuousAt.comp hunit).prod hlog
    have heq_ofC : (fun w : ℂ => (eC.symm (unit w), Real.log ‖w‖)) =ᶠ[𝓝 z] AN.Cylinder.ofC := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      have hw' : w ≠ 0 := hw
      refine Prod.ext ?_ rfl
      apply eC.injective
      rw [eC.apply_symm_apply]
      apply Subtype.ext
      simp only [unit, dif_neg hw', AN.Cylinder.ofC]
      show w / (‖w‖ : ℂ) = (AddCircle.toCircle ((Complex.arg w : ℝ) : AN.AngleCircle) : ℂ)
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
      have h1 : 2 * Real.pi / (2 * Real.pi) * Complex.arg w = Complex.arg w := by
        field_simp [Real.pi_ne_zero]
      rw [h1]
      have hmul := Complex.abs_mul_exp_arg_mul_I w
      have hne_norm : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw')
      rw [div_eq_iff hne_norm, mul_comm, Complex.norm_eq_abs]
      exact hmul.symm
    exact (hpair.congr heq_ofC).continuousWithinAt
  exact hofC.comp hmd (fun x hx => hne x hx)

private lemma continuousOn_trajObs {M : GW.ClosedSymplectic E X} {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectoryData σ γm γp k) (c : a.tree.Branch) :
    ContinuousOn (fun x : AN.RiemannSphere => trajObs a (c, x))
      (AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf c) c) := by
  let i := a.tree.pieceOf c
  have hmap : ContinuousOn (a.building.map i c)
      (AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c) :=
    (a.building.map_smooth i c rfl).continuousOn
  have hcyl : ContinuousOn (a.tree.cylinder i c)
      (AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c) :=
    continuousOn_cylinder a.tree i c rfl
  have hline : Continuous (a.line.line i) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (a.line.smooth i).continuous
  exact hmap.prod ((continuous_fst.comp_continuousOn hcyl).prod
    (hline.comp_continuousOn (continuous_snd.comp_continuousOn hcyl)))

theorem curveMk_negPoint_eq_markPoint {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    T.curveMk (T.negPoint i) = T.markPoint i.castSucc := by
  unfold AN.FloerCylinderTree.markPoint
  have hi : i.castSucc.val < k := i.isLt
  rw [dif_pos hi]
  rfl

theorem curveMk_posPoint_eq_markPoint {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    T.curveMk (T.posPoint i) = T.markPoint i.succ := by
  unfold AN.FloerCylinderTree.markPoint
  by_cases h : i.val + 1 < k
  · have h' : i.succ.val < k := h
    rw [dif_pos h']
    exact T.curveMk_posPoint_eq_negPoint i h
  · have h' : ¬ i.succ.val < k := h
    rw [dif_neg h']
    have hi : i = ⟨k - 1, by have := T.one_le; omega⟩ := by
      apply Fin.ext; dsimp; have := i.isLt; omega
    rw [hi]

private lemma tendstoLoopUniformly_cluster_eq {M : Type} [TopologicalSpace M] [T2Space M]
    {U : AN.Cylinder → M} {γ : AN.AngleCircle → M} (hγ : Continuous γ)
    {l : Filter ℝ} (hU : AN.TendstoLoopUniformly U γ l)
    {ι : Type*} {f : Filter ι} [NeBot f]
    {t : ι → AN.AngleCircle} {s : ι → ℝ} {x₀ : M} {t₀ : AN.AngleCircle}
    (hs : Tendsto s f l) (ht : Tendsto t f (𝓝 t₀))
    (hu : Tendsto (fun a => U (t a, s a)) f (𝓝 x₀)) :
    x₀ = γ t₀ := by
  by_contra hne
  obtain ⟨V₁, V₂, hV₁, hV₂, hx₀, hγt, hdisj⟩ := t2_separation hne
  let eC := angleCircleHomeoCircle
  have hmem_C : (γ ∘ eC.symm) ⁻¹' V₂ ∈ 𝓝 (eC t₀) :=
    (hV₂.preimage (hγ.comp eC.symm.continuous)).mem_nhds (by simpa [eC] using hγt)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem_C
  let K : Set AN.AngleCircle := eC ⁻¹' Metric.closedBall (eC t₀) (r / 2)
  have hK_closed : IsClosed K :=
    (isClosed_le (continuous_id.dist continuous_const) continuous_const).preimage eC.continuous
  have hK_nhds : K ∈ 𝓝 t₀ := by
    have hball : Metric.ball (eC t₀) (r / 2) ∈ 𝓝 (eC t₀) := Metric.ball_mem_nhds _ (half_pos hr_pos)
    have h1 := eC.continuous.continuousAt.preimage_mem_nhds hball
    exact Filter.mem_of_superset h1 (fun u hu => Metric.ball_subset_closedBall hu)
  have hK_sub : K ⊆ γ ⁻¹' V₂ := by
    intro u hu
    have hmem : eC u ∈ Metric.ball (eC t₀) r :=
      Metric.closedBall_subset_ball (half_lt_self hr_pos) hu
    have h2 : γ (eC.symm (eC u)) ∈ V₂ := hr_sub hmem
    simpa [eC] using h2
  let W : Set (M × AN.AngleCircle) := (Set.univ ×ˢ Kᶜ) ∪ (V₂ ×ˢ Set.univ)
  have hW_open : IsOpen W :=
    (isOpen_univ.prod hK_closed.isOpen_compl).union (hV₂.prod isOpen_univ)
  have hW_cov : ∀ t' : AN.AngleCircle, (γ t', t') ∈ W := by
    intro t'
    by_cases ht' : t' ∈ K
    · exact Or.inr ⟨hK_sub ht', trivial⟩
    · exact Or.inl ⟨trivial, ht'⟩
  have h1 : ∀ᶠ a in f, (U (t a, s a), t a) ∈ W := by
    filter_upwards [hs.eventually (hU W hW_open hW_cov)] with a ha
    exact ha (t a)
  have h2 : ∀ᶠ a in f, U (t a, s a) ∈ V₁ := hu.eventually (hV₁.mem_nhds hx₀)
  have h3 : ∀ᶠ a in f, t a ∈ K := ht.eventually hK_nhds
  obtain ⟨a, haW, haV₁, haK⟩ := (h1.and (h2.and h3)).exists
  rcases haW with ⟨_, hnotK⟩ | ⟨haV₂, _⟩
  · exact hnotK haK
  · exact Set.disjoint_left.mp hdisj haV₁ haV₂

private lemma tendsto_end_of_mainEquiv_symm {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k)
    (t : AN.AngleCircle) :
    Tendsto (fun m : ℕ => ((T.mainEquiv i).symm (t, -(m : ℝ))).1) atTop (𝓝 (T.negEnd i)) ∧
    Tendsto (fun m : ℕ => ((T.mainEquiv i).symm (t, (m : ℝ))).1) atTop (𝓝 (T.posEnd i)) := by
  have hcyl_cont := continuousOn_cylinder T i (T.main i) (T.main_piece i)
  have hdom_open : IsOpen (AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i)) := by
    unfold AN.cylinderDomain
    rw [if_pos rfl]
    exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
  have hstep : ∀ (f_s : ℕ → ℝ) (e_tgt e_other : AN.RiemannSphere)
      (htgt_ne : e_tgt ≠ e_other)
      (he_tgt : e_tgt = T.negEnd i ∨ e_tgt = T.posEnd i)
      (he_other : e_other = T.negEnd i ∨ e_other = T.posEnd i)
      (hfs_no_cl : ∀ r : ℝ, ¬ ClusterPt r (Filter.map f_s atTop))
      (hfs_not_other : ∀ (g : Filter ℕ), NeBot g → g ≤ atTop →
        ¬ (Tendsto (fun m => ((T.mainEquiv i).symm (t, f_s m)).1) g (𝓝[≠] e_other) ∧
           Tendsto f_s g (if e_other = T.negEnd i then atBot else atTop))),
      Tendsto (fun m : ℕ => ((T.mainEquiv i).symm (t, f_s m)).1) atTop (𝓝 e_tgt) := by
    intro f_s e_tgt e_other htgt_ne he_tgt he_other hfs_no_cl hfs_not_other
    let x : ℕ → AN.RiemannSphere := fun m => ((T.mainEquiv i).symm (t, f_s m)).1
    have hx_ne : ∀ m, x m ≠ T.negEnd i ∧ x m ≠ T.posEnd i := fun m =>
      ((T.mainEquiv i).symm (t, f_s m)).2
    have hcyl_x : ∀ m, T.cylinder i (T.main i) (x m) = (t, f_s m) := fun m =>
      (T.mainEquiv i).apply_symm_apply (t, f_s m)
    rw [tendsto_nhds]
    intro U hU he_mem
    by_contra hnot
    have hfreq : ∃ᶠ m in atTop, x m ∉ U := Filter.not_eventually.mp hnot
    let F : Filter ℕ := atTop ⊓ Filter.principal (x ⁻¹' Uᶜ)
    haveI : NeBot F := by
      rw [Filter.inf_principal_neBot_iff]
      intro s hs
      obtain ⟨m, hmU, hms⟩ := (hfreq.and_eventually hs).exists
      exact ⟨m, hms, hmU⟩
    obtain ⟨z₀, hz₀U, hz₀_cl⟩ := (hU.isClosed_compl.isCompact).exists_clusterPt
      (f := Filter.map x F) (by
        rw [Filter.le_principal_iff, Filter.mem_map]
        exact Filter.mem_inf_of_right (Set.Subset.rfl))
    have hz₀_ne_tgt : z₀ ≠ e_tgt := fun h => hz₀U (h ▸ he_mem)
    by_cases hz₀_other : z₀ = e_other
    · subst hz₀_other
      have hG_ne : NeBot (F ⊓ Filter.comap x (𝓝 z₀)) := by
        rw [Filter.neBot_iff]
        intro hbot
        have h1 : Filter.map x (F ⊓ Filter.comap x (𝓝 z₀)) = ⊥ := by rw [hbot, Filter.map_bot]
        rw [Filter.push_pull] at h1
        exact hz₀_cl.ne (by rwa [inf_comm])
      haveI : NeBot (F ⊓ Filter.comap x (𝓝 z₀)) := hG_ne
      have hGx : Tendsto x (F ⊓ Filter.comap x (𝓝 z₀)) (𝓝[≠] z₀) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact Filter.tendsto_comap.mono_left inf_le_right
        · refine Filter.Eventually.of_forall fun m => ?_
          rcases he_other with h | h <;> rw [h]
          · exact (hx_ne m).1
          · exact (hx_ne m).2
      have hG_fs : Tendsto f_s (F ⊓ Filter.comap x (𝓝 z₀))
          (if z₀ = T.negEnd i then atBot else atTop) := by
        have hfun : f_s = fun m => (T.cylinder i (T.main i) (x m)).2 := by
          funext m; rw [hcyl_x m]
        rw [hfun]
        split_ifs with hneg
        · subst hneg
          exact (T.cylinder_tendsto_neg i).comp hGx
        · have hpos : z₀ = T.posEnd i := he_other.resolve_left hneg
          subst hpos
          exact (T.cylinder_tendsto_pos i).comp hGx
      exact hfs_not_other (F ⊓ Filter.comap x (𝓝 z₀)) inferInstance
        (inf_le_left.trans inf_le_left) ⟨hGx, hG_fs⟩
    · have hz₀_dom : z₀ ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i) := by
        unfold AN.cylinderDomain
        rw [if_pos rfl]
        rintro (h | h)
        · rcases he_tgt with ht | ht <;> rcases he_other with ho | ho
          · exact htgt_ne (ht.trans ho.symm)
          · exact hz₀_ne_tgt (h.trans ht.symm)
          · exact hz₀_other (h.trans ho.symm)
          · exact htgt_ne (ht.trans ho.symm)
        · rcases he_tgt with ht | ht <;> rcases he_other with ho | ho
          · exact htgt_ne (ht.trans ho.symm)
          · exact hz₀_other (h.trans ho.symm)
          · exact hz₀_ne_tgt (h.trans ht.symm)
          · exact htgt_ne (ht.trans ho.symm)
      have hcont_at : ContinuousAt (fun z => (T.cylinder i (T.main i) z).2) z₀ :=
        continuous_snd.continuousAt.comp ((hcyl_cont z₀ hz₀_dom).continuousAt (hdom_open.mem_nhds hz₀_dom))
      have hcl_fs : ClusterPt (T.cylinder i (T.main i) z₀).2 (Filter.map f_s F) := by
        have h1 := hz₀_cl.map hcont_at Filter.tendsto_map
        rw [Filter.map_map] at h1
        have hfun : (fun m => (T.cylinder i (T.main i) (x m)).2) = f_s := by
          funext m; rw [hcyl_x m]
        simpa [Function.comp_def, hfun] using h1
      have hcl_atTop : ClusterPt (T.cylinder i (T.main i) z₀).2 (Filter.map f_s atTop) :=
        hcl_fs.mono (Filter.map_mono inf_le_left)
      exact hfs_no_cl _ hcl_atTop
  constructor
  · refine hstep (fun m : ℕ => -(m : ℝ)) (T.negEnd i) (T.posEnd i) (T.negEnd_ne_posEnd i)
      (Or.inl rfl) (Or.inr rfl) ?_ ?_
    · intro r hcl
      have hbot : Tendsto (fun m : ℕ => -(m : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      have h1 : ∀ᶠ m : ℕ in atTop, -(m : ℝ) < r - 1 := hbot.eventually (Iio_mem_atBot (r - 1))
      haveI : NeBot (𝓝 r ⊓ Filter.map (fun m : ℕ => -(m : ℝ)) atTop) := hcl
      have hmem1 : Set.Ioi (r - 1) ∈ 𝓝 r ⊓ Filter.map (fun m : ℕ => -(m : ℝ)) atTop :=
        Filter.mem_inf_of_left (Ioi_mem_nhds (by linarith))
      have hmem2 : Set.Iio (r - 1) ∈ 𝓝 r ⊓ Filter.map (fun m : ℕ => -(m : ℝ)) atTop :=
        Filter.mem_inf_of_right (by simpa [Filter.mem_map] using h1)
      obtain ⟨y, hy1, hy2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmem1 hmem2)
      exact absurd (Set.mem_Ioi.mp hy1) (not_lt.mpr (Set.mem_Iio.mp hy2).le)
    · intro g hg hgle ⟨_, htop⟩
      rw [if_neg (T.negEnd_ne_posEnd i).symm] at htop
      have hbot : Tendsto (fun m : ℕ => -(m : ℝ)) g atBot :=
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).mono_left hgle
      have h1 : ∀ᶠ (m : ℕ) in g, (0 : ℝ) < -(m : ℝ) := htop.eventually (Ioi_mem_atTop 0)
      have h2 : ∀ᶠ (m : ℕ) in g, -(m : ℝ) < (0 : ℝ) := hbot.eventually (Iio_mem_atBot 0)
      obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
      linarith only [hm1, hm2]
  · refine hstep (fun m : ℕ => (m : ℝ)) (T.posEnd i) (T.negEnd i) (T.negEnd_ne_posEnd i).symm
      (Or.inr rfl) (Or.inl rfl) ?_ ?_
    · intro r hcl
      have htop : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h1 : ∀ᶠ m : ℕ in atTop, r + 1 < (m : ℝ) := htop.eventually (Ioi_mem_atTop (r + 1))
      haveI : NeBot (𝓝 r ⊓ Filter.map (fun m : ℕ => (m : ℝ)) atTop) := hcl
      have hmem1 : Set.Iio (r + 1) ∈ 𝓝 r ⊓ Filter.map (fun m : ℕ => (m : ℝ)) atTop :=
        Filter.mem_inf_of_left (Iio_mem_nhds (by linarith))
      have hmem2 : Set.Ioi (r + 1) ∈ 𝓝 r ⊓ Filter.map (fun m : ℕ => (m : ℝ)) atTop :=
        Filter.mem_inf_of_right (by simpa [Filter.mem_map] using h1)
      obtain ⟨y, hy1, hy2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmem1 hmem2)
      exact absurd (Set.mem_Ioi.mp hy2) (not_lt.mpr (Set.mem_Iio.mp hy1).le)
    · intro g hg hgle ⟨_, hbot⟩
      rw [if_pos rfl] at hbot
      have htop : Tendsto (fun m : ℕ => (m : ℝ)) g atTop :=
        tendsto_natCast_atTop_atTop.mono_left hgle
      have h1 : ∀ᶠ (m : ℕ) in g, (0 : ℝ) < (m : ℝ) := htop.eventually (Ioi_mem_atTop 0)
      have h2 : ∀ᶠ (m : ℕ) in g, (m : ℝ) < (0 : ℝ) := hbot.eventually (Iio_mem_atBot 0)
      obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
      linarith only [hm1, hm2]

theorem wholeGraph_eq_union {M : GW.ClosedSymplectic E X} {n k r : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hCF : GW.ContinuousFibres D.curves)
    (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r) :
    a.wholeGraph D L = explicitWholeGraph a L := by
  classical
  letI : T2Space X := M.hausdorff
  letI : MetricSpace (DM.PointedClasses 0 (2 + r)) := D.curves.points 0 (2 + r)
  have htop_gs : D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (GraphSpace X n)) := D.compatible
  haveI : T2Space (GraphSpace X n) :=
    Eq.mp (congrArg (fun t => @T2Space (GraphSpace X n) t) htop_gs)
      (by letI : MetricSpace (GraphSpace X n) := D.metric; exact inferInstance)
  haveI : T2Space (GraphSpace X n × DM.PointedClasses 0 (2 + r)) := inferInstance
  have hcont_point : Continuous (fun q : a.tree.Preimage => L.point q) := by
    have h1 : Continuous (GW.intoUniversal L.markedCurve) := hCF 0 (2 + r) L.markedCurve
    have h2 : Continuous (fun q : a.tree.Preimage => L.presentation.curve.symm (a.tree.curveMk q)) :=
      L.presentation.curve.symm.continuous.comp continuous_quot_mk
    exact h1.comp h2
  have hwg_eq : a.wholeGraph D L =
      closure {z : GraphSpace X n × DM.PointedClasses 0 (2 + r) |
        ∃ q : a.tree.Preimage, trajPunctured a q ∧ z = (trajObs a q, L.point q)} := by
    unfold FloerTrajectoryData.wholeGraph FloerAuxMarks.graph trajPunctured trajObs
    have htop_prod :
        @instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r))
          D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        @instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r))
          (inferInstance : TopologicalSpace (GraphSpace X n))
          (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      rw [htop_gs]
    exact congrArg (fun t => @closure _ t _) htop_prod
  rw [hwg_eq]
  apply Set.Subset.antisymm
  · refine closure_minimal (fun z hz => Or.inl hz) ?_
    let pieceSet (c : a.tree.Branch) : Set (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
      {z | ∃ x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf c) c,
        z = (trajObs a (c, x), L.point (c, x))} ∪
      if hc : c = a.tree.main (a.tree.pieceOf c) then
        {z | ∃ t : AN.AngleCircle,
          z = (((a.building.orbit (a.tree.pieceOf c).castSucc).angleLoop t, t,
                AN.FloerSimplex.vertex (a.line.vertex (a.tree.pieceOf c).castSucc)),
               auxPointCurve L (a.tree.markPoint (a.tree.pieceOf c).castSucc))} ∪
        {z | ∃ t : AN.AngleCircle,
          z = (((a.building.orbit (a.tree.pieceOf c).succ).angleLoop t, t,
                AN.FloerSimplex.vertex (a.line.vertex (a.tree.pieceOf c).succ)),
               auxPointCurve L (a.tree.markPoint (a.tree.pieceOf c).succ))}
      else ∅
    have hunion : explicitWholeGraph a L = ⋃ c : a.tree.Branch, pieceSet c := by
      ext z
      constructor
      · rintro (⟨⟨c, x⟩, hx, rfl⟩ | hz)
        · exact Set.mem_iUnion.mpr ⟨c, Or.inl ⟨x, hx, rfl⟩⟩
        · rw [Set.mem_iUnion] at hz
          obtain ⟨j, t, rfl⟩ := hz
          by_cases hj : j.val < k
          · let i : Fin k := ⟨j.val, hj⟩
            have hj_eq : j = i.castSucc := Fin.ext rfl
            rw [hj_eq]
            refine Set.mem_iUnion.mpr ⟨a.tree.main i, Or.inr ?_⟩
            rw [dif_pos (by rw [a.tree.main_piece])]
            left
            refine ⟨t, ?_⟩
            have hp : a.tree.pieceOf (a.tree.main i) = i := a.tree.main_piece i
            rw [hp]
          · have hj_last : j = Fin.last k := by
              apply Fin.ext; dsimp [Fin.last]; have := j.isLt; omega
            let i : Fin k := ⟨k - 1, by have := a.tree.one_le; omega⟩
            have hj_eq : j = i.succ := by
              rw [hj_last]; apply Fin.ext; dsimp [Fin.last, i]; have := a.tree.one_le; omega
            rw [hj_eq]
            refine Set.mem_iUnion.mpr ⟨a.tree.main i, Or.inr ?_⟩
            rw [dif_pos (by rw [a.tree.main_piece])]
            right
            refine ⟨t, ?_⟩
            have hp : a.tree.pieceOf (a.tree.main i) = i := a.tree.main_piece i
            rw [hp]
      · intro hz
        rw [Set.mem_iUnion] at hz
        obtain ⟨c, ⟨x, hx, rfl⟩ | h2⟩ := hz
        · exact Or.inl ⟨(c, x), hx, rfl⟩
        · split_ifs at h2 with hc
          · rcases h2 with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact Or.inr (Set.mem_iUnion.mpr ⟨(a.tree.pieceOf c).castSucc, t, rfl⟩)
            · exact Or.inr (Set.mem_iUnion.mpr ⟨(a.tree.pieceOf c).succ, t, rfl⟩)
          · exact False.elim h2
    rw [hunion]
    refine isClosed_iUnion_of_finite fun c => ?_
    by_cases hc : c = a.tree.main (a.tree.pieceOf c)
    · let i := a.tree.pieceOf c
      have hdom_open : IsOpen (AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c) := by
        unfold AN.cylinderDomain; rw [if_pos hc]
        exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
      have hγ_cont : ∀ j : Fin (k + 1), Continuous (a.building.orbit j).angleLoop :=
        fun j => continuous_orbit_angleLoop (a.building.orbit j)
      have hcircle_closed : ∀ j : Fin (k + 1),
          IsClosed {z : GraphSpace X n × DM.PointedClasses 0 (2 + r) |
            ∃ t : AN.AngleCircle,
              z = (((a.building.orbit j).angleLoop t, t,
                AN.FloerSimplex.vertex (a.line.vertex j)),
                auxPointCurve L (a.tree.markPoint j))} := by
        intro j
        haveI : CompactSpace AN.AngleCircle := angleCircleHomeoCircle.symm.compactSpace
        have hcont : Continuous (fun t : AN.AngleCircle =>
            (((a.building.orbit j).angleLoop t, t,
              AN.FloerSimplex.vertex (a.line.vertex j)),
              auxPointCurve L (a.tree.markPoint j))) :=
          ((hγ_cont j).prod_mk (continuous_id.prod_mk continuous_const)).prod_mk continuous_const
        have heq : {z : GraphSpace X n × DM.PointedClasses 0 (2 + r) |
            ∃ t : AN.AngleCircle,
              z = (((a.building.orbit j).angleLoop t, t,
                AN.FloerSimplex.vertex (a.line.vertex j)),
                auxPointCurve L (a.tree.markPoint j))} = Set.range (fun t : AN.AngleCircle =>
            (((a.building.orbit j).angleLoop t, t,
              AN.FloerSimplex.vertex (a.line.vertex j)),
              auxPointCurve L (a.tree.markPoint j))) := by
          ext z; simp [eq_comm]
        rw [heq]
        exact (isCompact_range hcont).isClosed
      rw [isClosed_iff_clusterPt]
      intro z hz
      let A_c : Set (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
        {w | ∃ x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
          w = (trajObs a (c, x), L.point (c, x))}
      let C_neg : Set (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
        {w | ∃ t : AN.AngleCircle,
          w = (((a.building.orbit i.castSucc).angleLoop t, t,
            AN.FloerSimplex.vertex (a.line.vertex i.castSucc)),
            auxPointCurve L (a.tree.markPoint i.castSucc))}
      let C_pos : Set (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
        {w | ∃ t : AN.AngleCircle,
          w = (((a.building.orbit i.succ).angleLoop t, t,
            AN.FloerSimplex.vertex (a.line.vertex i.succ)),
            auxPointCurve L (a.tree.markPoint i.succ))}
      have hps : pieceSet c = A_c ∪ (C_neg ∪ C_pos) := by
        dsimp only [pieceSet, A_c, C_neg, C_pos, i]
        rw [dif_pos hc]
      rw [hps] at hz ⊢
      rw [clusterPt_principal_iff] at hz
      by_cases hC : z ∈ C_neg ∪ C_pos
      · exact Or.inr hC
      have hzA : ClusterPt z (Filter.principal A_c) := by
        rw [clusterPt_principal_iff]
        intro U hU
        have hC_closed : IsClosed (C_neg ∪ C_pos) := (hcircle_closed _).union (hcircle_closed _)
        obtain ⟨w, hwU, hwP⟩ := hz (U ∩ (C_neg ∪ C_pos)ᶜ)
          (Filter.inter_mem hU (hC_closed.isOpen_compl.mem_nhds hC))
        rcases hwP with hwA | hwC
        · exact ⟨w, hwU.1, hwA⟩
        · exact absurd hwC hwU.2
      let g : AN.RiemannSphere → GraphSpace X n × DM.PointedClasses 0 (2 + r) :=
        fun x => (trajObs a (c, x), L.point (c, x))
      let dom : Set AN.RiemannSphere := AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c
      let F : Filter AN.RiemannSphere := Filter.comap g (𝓝 z) ⊓ Filter.principal dom
      have hF_ne : NeBot F := by
        rw [Filter.inf_principal_neBot_iff]
        intro s hs
        rw [Filter.mem_comap] at hs
        obtain ⟨U, hU, hUs⟩ := hs
        obtain ⟨w, hwU, ⟨x, hx, rfl⟩⟩ := clusterPt_principal_iff.mp hzA U hU
        exact ⟨x, hUs hwU, hx⟩
      haveI : NeBot F := hF_ne
      obtain ⟨x₀, _, hx₀_cl⟩ := isCompact_univ.exists_clusterPt (f := F) (by simp)
      let G : Filter AN.RiemannSphere := F ⊓ 𝓝 x₀
      haveI : NeBot G := by
        rw [ClusterPt] at hx₀_cl
        rwa [inf_comm] at hx₀_cl
      have hGg : Tendsto g G (𝓝 z) :=
        Filter.tendsto_comap.mono_left (inf_le_left.trans inf_le_left)
      have hGx : Tendsto id G (𝓝 x₀) := tendsto_id.mono_left inf_le_right
      have hGdom : ∀ᶠ x in G, x ∈ dom :=
        Filter.mem_inf_of_left (Filter.mem_inf_of_right (Filter.mem_principal_self dom))
      by_cases hx₀_dom : x₀ ∈ dom
      · have hg_cont : ContinuousAt g x₀ :=
          ((continuousOn_trajObs a c x₀ hx₀_dom).continuousAt (hdom_open.mem_nhds hx₀_dom)).prod
            (hcont_point.comp (continuous_const.prod_mk continuous_id)).continuousAt
        have hlim2 : Tendsto g G (𝓝 (g x₀)) := hg_cont.tendsto.comp hGx
        have hzeq : z = g x₀ := tendsto_nhds_unique hGg hlim2
        exact Or.inl ⟨x₀, hx₀_dom, hzeq⟩
      · have hx₀_end : x₀ = a.tree.negEnd i ∨ x₀ = a.tree.posEnd i := by
          by_contra h
          push_neg at h
          apply hx₀_dom
          unfold dom AN.cylinderDomain
          rw [if_pos hc]
          rintro (h1 | h2)
          · exact h.1 h1
          · exact h.2 h2
        have hq_lim : Tendsto (fun x => L.point (c, x)) G (𝓝 (L.point (c, x₀))) :=
          ((hcont_point.comp (continuous_const.prod_mk continuous_id)).continuousAt.tendsto).comp hGx
        have hq_eq : z.2 = L.point (c, x₀) :=
          tendsto_nhds_unique (continuous_snd.tendsto z |>.comp hGg) hq_lim
        have ht_lim : Tendsto (fun x => (a.tree.cylinder i c x).1) G (𝓝 z.1.2.1) :=
          (continuous_fst.comp continuous_snd |>.comp continuous_fst |>.tendsto z).comp hGg
        have hx_lim : Tendsto (fun x => a.building.map i c x) G (𝓝 z.1.1) :=
          (continuous_fst.comp continuous_fst |>.tendsto z).comp hGg
        have hl_lim : Tendsto (fun x => a.line.line i (a.tree.cylinder i c x).2) G (𝓝 z.1.2.2) :=
          (continuous_snd.comp continuous_snd |>.comp continuous_fst |>.tendsto z).comp hGg
        have hGx_ne : Tendsto id G (𝓝[≠] x₀) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨hGx, ?_⟩
          filter_upwards [hGdom] with x hx hEq
          exact hx₀_dom (hEq ▸ hx)
        have hmain_val : ∀ᶠ x in G,
            a.building.map i c x =
              a.tree.mainCylinderMap a.building.map i (a.tree.cylinder i c x) := by
          filter_upwards [hGdom] with x hx
          have hx' : x ≠ a.tree.negEnd i ∧ x ≠ a.tree.posEnd i := by
            unfold dom AN.cylinderDomain at hx; rw [if_pos hc] at hx; simpa [not_or] using hx
          have hc' : c = a.tree.main i := hc
          rw [hc']
          unfold AN.FloerCylinderTree.mainCylinderMap
          congr 1
          have hsymm : (a.tree.mainEquiv i).symm (a.tree.cylinder i (a.tree.main i) x) =
              ⟨x, hx'⟩ := (a.tree.mainEquiv i).symm_apply_apply ⟨x, hx'⟩
          exact congrArg Subtype.val hsymm.symm
        rcases hx₀_end with rfl | rfl
        · have hs_lim : Tendsto (fun x => (a.tree.cylinder i c x).2) G atBot := by
            rw [hc]; exact (a.tree.cylinder_tendsto_neg i).comp hGx_ne
          have hl_eq : z.1.2.2 = AN.FloerSimplex.vertex (a.line.vertex i.castSucc) :=
            tendsto_nhds_unique hl_lim ((a.line.leftLimit i).comp hs_lim)
          have hu_eq : z.1.1 = (a.building.orbit i.castSucc).angleLoop z.1.2.1 :=
            tendstoLoopUniformly_cluster_eq (hγ_cont i.castSucc) (a.building.asymptotic_neg i)
              hs_lim ht_lim (hx_lim.congr' hmain_val)
          have hpt_eq : L.point (c, a.tree.negEnd i) = auxPointCurve L (a.tree.markPoint i.castSucc) := by
            rw [hc, ← curveMk_negPoint_eq_markPoint a.tree i]; rfl
          refine Or.inr (Or.inl ⟨z.1.2.1, ?_⟩)
          exact Prod.ext (Prod.ext hu_eq (Prod.ext rfl hl_eq)) (hq_eq.trans hpt_eq)
        · have hs_lim : Tendsto (fun x => (a.tree.cylinder i c x).2) G atTop := by
            rw [hc]; exact (a.tree.cylinder_tendsto_pos i).comp hGx_ne
          have hl_eq : z.1.2.2 = AN.FloerSimplex.vertex (a.line.vertex i.succ) :=
            tendsto_nhds_unique hl_lim ((a.line.rightLimit i).comp hs_lim)
          have hu_eq : z.1.1 = (a.building.orbit i.succ).angleLoop z.1.2.1 :=
            tendstoLoopUniformly_cluster_eq (hγ_cont i.succ) (a.building.asymptotic_pos i)
              hs_lim ht_lim (hx_lim.congr' hmain_val)
          have hpt_eq : L.point (c, a.tree.posEnd i) = auxPointCurve L (a.tree.markPoint i.succ) := by
            rw [hc, ← curveMk_posPoint_eq_markPoint a.tree i]; rfl
          refine Or.inr (Or.inr ⟨z.1.2.1, ?_⟩)
          exact Prod.ext (Prod.ext hu_eq (Prod.ext rfl hl_eq)) (hq_eq.trans hpt_eq)
    · have hps : pieceSet c = Set.range (fun x : AN.RiemannSphere =>
          (trajObs a (c, x), L.point (c, x))) := by
        dsimp only [pieceSet]
        rw [dif_neg hc, Set.union_empty]
        have hdom : AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
            (a.tree.pieceOf c) c = Set.univ := by
          unfold AN.cylinderDomain; rw [if_neg hc]
        rw [hdom]
        ext z; simp [eq_comm]
      rw [hps]
      have hcont_c : Continuous (fun x : AN.RiemannSphere => (trajObs a (c, x), L.point (c, x))) := by
        have hdom : AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
            (a.tree.pieceOf c) c = Set.univ := by
          unfold AN.cylinderDomain; rw [if_neg hc]
        have h1 : Continuous (fun x : AN.RiemannSphere => trajObs a (c, x)) :=
          continuous_iff_continuousOn_univ.mpr (hdom ▸ continuousOn_trajObs a c)
        exact h1.prod_mk (hcont_point.comp (continuous_const.prod_mk continuous_id))
      exact (isCompact_range hcont_c).isClosed
  · rintro z (hz | hz)
    · exact subset_closure hz
    · rw [Set.mem_iUnion] at hz
      obtain ⟨j, t, rfl⟩ := hz
      by_cases hj : j.val < k
      · let i : Fin k := ⟨j.val, hj⟩
        have hj_eq : j = i.castSucc := Fin.ext rfl
        rw [hj_eq]
        let x : ℕ → AN.RiemannSphere := fun m => ((a.tree.mainEquiv i).symm (t, -(m : ℝ))).1
        have hmem : ∀ m, (trajObs a (a.tree.main i, x m), L.point (a.tree.main i, x m)) ∈
            {w | ∃ q : a.tree.Preimage, trajPunctured a q ∧ w = (trajObs a q, L.point q)} := by
          intro m
          refine ⟨(a.tree.main i, x m), ?_, rfl⟩
          unfold trajPunctured AN.cylinderDomain
          rw [a.tree.main_piece, if_pos rfl]
          have hne := ((a.tree.mainEquiv i).symm (t, -(m : ℝ))).2
          simpa [x, not_or] using hne
        have hcyl : ∀ m, a.tree.cylinder i (a.tree.main i) (x m) = (t, -(m : ℝ)) := fun m =>
          (a.tree.mainEquiv i).apply_symm_apply (t, -(m : ℝ))
        have hx_lim : Tendsto x atTop (𝓝 (a.tree.negEnd i)) :=
          (tendsto_end_of_mainEquiv_symm a.tree i t).1
        have hs_bot : Tendsto (fun m : ℕ => -(m : ℝ)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
        have hu_lim : Tendsto (fun m => a.building.value (a.tree.main i, x m)) atTop
            (𝓝 ((a.building.orbit i.castSucc).angleLoop t)) := by
          have heq : (fun m => a.building.value (a.tree.main i, x m)) =
              (fun s => a.tree.mainCylinderMap a.building.map i (t, s)) ∘ (fun m : ℕ => -(m : ℝ)) := by
            funext m
            unfold AN.FloerSmoothBuilding.value AN.FloerCylinderTree.mainCylinderMap
            simp only [Function.comp_apply, a.tree.main_piece, x]
          rw [heq]
          exact (tendstoLoopUniformly_eval (a.building.asymptotic_neg i) t).comp hs_bot
        have ht_lim : Tendsto (fun m => (a.tree.cylinder (a.tree.pieceOf (a.tree.main i))
            (a.tree.main i) (x m)).1) atTop (𝓝 t) := by
          have heq : (fun m => (a.tree.cylinder (a.tree.pieceOf (a.tree.main i))
              (a.tree.main i) (x m)).1) = fun _ => t := by
            funext m; simp only [a.tree.main_piece, hcyl m]
          rw [heq]; exact tendsto_const_nhds
        have hl_lim : Tendsto (fun m => a.line.line (a.tree.pieceOf (a.tree.main i))
            (a.tree.cylinder (a.tree.pieceOf (a.tree.main i)) (a.tree.main i) (x m)).2) atTop
            (𝓝 (AN.FloerSimplex.vertex (a.line.vertex i.castSucc))) := by
          have heq : (fun m => a.line.line (a.tree.pieceOf (a.tree.main i))
              (a.tree.cylinder (a.tree.pieceOf (a.tree.main i)) (a.tree.main i) (x m)).2) =
              a.line.line i ∘ (fun m : ℕ => -(m : ℝ)) := by
            funext m; simp only [Function.comp_apply, a.tree.main_piece, hcyl m]
          rw [heq]; exact (a.line.leftLimit i).comp hs_bot
        have hpt_lim : Tendsto (fun m => L.point (a.tree.main i, x m)) atTop
            (𝓝 (auxPointCurve L (a.tree.markPoint i.castSucc))) := by
          rw [← curveMk_negPoint_eq_markPoint a.tree i]
          exact ((hcont_point.comp (continuous_const.prod_mk continuous_id)).tendsto _).comp hx_lim
        exact mem_closure_of_tendsto ((hu_lim.prod_mk_nhds (ht_lim.prod_mk_nhds hl_lim)).prod_mk_nhds hpt_lim)
          (Filter.Eventually.of_forall hmem)
      · have hj_last : j = Fin.last k := by
          apply Fin.ext; dsimp [Fin.last]; have := j.isLt; omega
        let i : Fin k := ⟨k - 1, by have := a.tree.one_le; omega⟩
        have hj_eq : j = i.succ := by
          rw [hj_last]; apply Fin.ext; dsimp [Fin.last, i]; have := a.tree.one_le; omega
        rw [hj_eq]
        let x : ℕ → AN.RiemannSphere := fun m => ((a.tree.mainEquiv i).symm (t, (m : ℝ))).1
        have hmem : ∀ m, (trajObs a (a.tree.main i, x m), L.point (a.tree.main i, x m)) ∈
            {w | ∃ q : a.tree.Preimage, trajPunctured a q ∧ w = (trajObs a q, L.point q)} := by
          intro m
          refine ⟨(a.tree.main i, x m), ?_, rfl⟩
          unfold trajPunctured AN.cylinderDomain
          rw [a.tree.main_piece, if_pos rfl]
          have hne := ((a.tree.mainEquiv i).symm (t, (m : ℝ))).2
          simpa [x, not_or] using hne
        have hcyl : ∀ m, a.tree.cylinder i (a.tree.main i) (x m) = (t, (m : ℝ)) := fun m =>
          (a.tree.mainEquiv i).apply_symm_apply (t, (m : ℝ))
        have hx_lim : Tendsto x atTop (𝓝 (a.tree.posEnd i)) :=
          (tendsto_end_of_mainEquiv_symm a.tree i t).2
        have hs_top : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have hu_lim : Tendsto (fun m => a.building.value (a.tree.main i, x m)) atTop
            (𝓝 ((a.building.orbit i.succ).angleLoop t)) := by
          have heq : (fun m => a.building.value (a.tree.main i, x m)) =
              (fun s => a.tree.mainCylinderMap a.building.map i (t, s)) ∘ (fun m : ℕ => (m : ℝ)) := by
            funext m
            unfold AN.FloerSmoothBuilding.value AN.FloerCylinderTree.mainCylinderMap
            simp only [Function.comp_apply, a.tree.main_piece, x]
          rw [heq]
          exact (tendstoLoopUniformly_eval (a.building.asymptotic_pos i) t).comp hs_top
        have ht_lim : Tendsto (fun m => (a.tree.cylinder (a.tree.pieceOf (a.tree.main i))
            (a.tree.main i) (x m)).1) atTop (𝓝 t) := by
          have heq : (fun m => (a.tree.cylinder (a.tree.pieceOf (a.tree.main i))
              (a.tree.main i) (x m)).1) = fun _ => t := by
            funext m; simp only [a.tree.main_piece, hcyl m]
          rw [heq]; exact tendsto_const_nhds
        have hl_lim : Tendsto (fun m => a.line.line (a.tree.pieceOf (a.tree.main i))
            (a.tree.cylinder (a.tree.pieceOf (a.tree.main i)) (a.tree.main i) (x m)).2) atTop
            (𝓝 (AN.FloerSimplex.vertex (a.line.vertex i.succ))) := by
          have heq : (fun m => a.line.line (a.tree.pieceOf (a.tree.main i))
              (a.tree.cylinder (a.tree.pieceOf (a.tree.main i)) (a.tree.main i) (x m)).2) =
              a.line.line i ∘ (fun m : ℕ => (m : ℝ)) := by
            funext m; simp only [Function.comp_apply, a.tree.main_piece, hcyl m]
          rw [heq]; exact (a.line.rightLimit i).comp hs_top
        have hpt_lim : Tendsto (fun m => L.point (a.tree.main i, x m)) atTop
            (𝓝 (auxPointCurve L (a.tree.markPoint i.succ))) := by
          rw [← curveMk_posPoint_eq_markPoint a.tree i]
          exact ((hcont_point.comp (continuous_const.prod_mk continuous_id)).tendsto _).comp hx_lim
        exact mem_closure_of_tendsto ((hu_lim.prod_mk_nhds (ht_lim.prod_mk_nhds hl_lim)).prod_mk_nhds hpt_lim)
          (Filter.Eventually.of_forall hmem)

end WholeGraph

section PieceChainHelpers

/-- Erasing a constant bubble branch `c₀` preserves `pieceChain` for every piece `i`. -/
theorem pieceChain_eq_of_erase_const_bubble {X : Type} [TopologicalSpace X] {k : ℕ}
    (T T' : AN.FloerCylinderTree k)
    (map : Fin k → T.Branch → AN.RiemannSphere → X)
    (map' : Fin k → T'.Branch → AN.RiemannSphere → X)
    (γ₀ γ₁ : AN.AngleCircle → X) (i : Fin k)
    (c₀ : T.Branch) (eBr : {c : T.Branch // c ≠ c₀} ≃ T'.Branch)
    (hmainCyl : T'.mainCylinderMap map' i = T.mainCylinderMap map i)
    (hpiece : ∀ c' : T'.Branch, T'.pieceOf c' = T.pieceOf (eBr.symm c').1)
    (hmain_iff : ∀ c' : T'.Branch, c' = T'.main i ↔ (eBr.symm c').1 = T.main i)
    (hmap : ∀ c' : T'.Branch, map' i c' = map i (eBr.symm c').1)
    (hconst : T.pieceOf c₀ = i → c₀ ≠ T.main i → ∀ x y, map i c₀ x = map i c₀ y) :
    T'.pieceChain map' γ₀ γ₁ i = T.pieceChain map γ₀ γ₁ i := by
  classical
  unfold AN.FloerCylinderTree.pieceChain
  rw [hmainCyl]
  congr 1
  have hsum_bij :
      ∑ c' ∈ Finset.univ.filter (fun c' : T'.Branch => T'.pieceOf c' = i ∧ c' ≠ T'.main i),
        AN.sphereChain (map' i c') =
      ∑ c ∈ (Finset.univ.filter (fun c : T.Branch => T.pieceOf c = i ∧ c ≠ T.main i)).erase c₀,
        AN.sphereChain (map i c) := by
    refine Finset.sum_bij (fun c' _ => (eBr.symm c').1) ?_ ?_ ?_ (fun c' _ => by rw [hmap])
    · intro c' hc'
      rw [Finset.mem_filter] at hc'
      rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨(eBr.symm c').2, Finset.mem_univ _, (hpiece c').symm.trans hc'.2.1,
        mt (hmain_iff c').mpr hc'.2.2⟩
    · intro c₁ _ c₂ _ heq; exact eBr.symm.injective (Subtype.ext heq)
    · intro c hc
      rw [Finset.mem_erase, Finset.mem_filter] at hc
      refine ⟨eBr ⟨c, hc.1⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hpiece, Equiv.symm_apply_apply]; exact hc.2.2.1
      · intro h; exact hc.2.2.2 (by have h' := (hmain_iff _).mp h; simpa using h')
  rw [hsum_bij]
  by_cases hmem : c₀ ∈ Finset.univ.filter (fun c : T.Branch => T.pieceOf c = i ∧ c ≠ T.main i)
  · have hm := (Finset.mem_filter.mp hmem).2
    have h0 : AN.sphereChain (map i c₀) = 0 := sphereChain_const_eq_zero _ (hconst hm.1 hm.2)
    rw [← Finset.add_sum_erase _ _ hmem, h0, zero_add]
  · rw [Finset.erase_eq_of_not_mem hmem]

/-- Reindexing surviving pieces after contracting a separate piece `c₀` preserves `pieceChain`. -/
theorem pieceChain_eq_of_reindex_piece {X : Type} [TopologicalSpace X] {k k' : ℕ}
    (T : AN.FloerCylinderTree k) (T' : AN.FloerCylinderTree k')
    (map : Fin k → T.Branch → AN.RiemannSphere → X)
    (map' : Fin k' → T'.Branch → AN.RiemannSphere → X)
    (γ₀ γ₁ : AN.AngleCircle → X) (j : Fin k') (i : Fin k)
    (c₀ : T.Branch) (eBr : {c : T.Branch // c ≠ c₀} ≃ T'.Branch)
    (hmainCyl : T'.mainCylinderMap map' j = T.mainCylinderMap map i)
    (hpiece_iff : ∀ c' : T'.Branch, T'.pieceOf c' = j ↔ T.pieceOf (eBr.symm c').1 = i)
    (hmain_iff : ∀ c' : T'.Branch, c' = T'.main j ↔ (eBr.symm c').1 = T.main i)
    (hmap : ∀ c' : T'.Branch, map' j c' = map i (eBr.symm c').1)
    (hc₀_ne : T.pieceOf c₀ ≠ i) :
    T'.pieceChain map' γ₀ γ₁ j = T.pieceChain map γ₀ γ₁ i := by
  classical
  unfold AN.FloerCylinderTree.pieceChain
  rw [hmainCyl]
  congr 1
  refine Finset.sum_bij (fun c' _ => (eBr.symm c').1) ?_ ?_ ?_ (fun c' _ => by rw [hmap])
  · intro c' hc'
    rw [Finset.mem_filter] at hc' ⊢
    exact ⟨Finset.mem_univ _, (hpiece_iff c').mp hc'.2.1, mt (hmain_iff c').mpr hc'.2.2⟩
  · intro c₁ _ c₂ _ heq; exact eBr.symm.injective (Subtype.ext heq)
  · intro c hc
    rw [Finset.mem_filter] at hc
    have hne : c ≠ c₀ := fun h => hc₀_ne (h ▸ hc.2.1)
    refine ⟨eBr ⟨c, hne⟩, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (hpiece_iff _).mpr (by simpa using hc.2.1), ?_⟩
    intro h; exact hc.2.2 (by have h' := (hmain_iff _).mp h; simpa using h')

end PieceChainHelpers

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
end
