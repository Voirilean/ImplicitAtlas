import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.EL.FloerCompactify
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.OrdinaryComparisonRegression
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth approximations of a weighted cylinder map which are constant at the ends

A compact target is embedded in a Euclidean space and has there a smooth tubular retraction.
The embedded cylinder map is mollified, cut off to the two asymptotic orbits far out, and
retracted to the target.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.SmoothMap

/-! ### A smooth retraction onto an embedded compact manifold -/

section Retraction

variable {E B M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace B] (I : ModelWithCorners ℝ E B) [TopologicalSpace M] [ChartedSpace B M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]

theorem exists_smooth_retraction (hI : range I = univ) :
    ∃ (N : ℕ) (e : M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (r : EuclideanSpace ℝ (Fin N) → M),
      0 < ε ∧ Continuous e ∧ (∀ x, r (e x) = x) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) I ∞ r (thickening ε (range e)) ∧
      (∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → ContDiff ℝ ∞ (e ∘ γ)) := by
  let n := Module.finrank ℝ E
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := toEuclidean
  let h₀ : B ≃ₜ E :=
    { toFun := I
      invFun := I.symm
      left_inv := I.left_inv
      right_inv := fun y => I.right_inv (by rw [hI]; exact mem_univ y)
      continuous_toFun := I.continuous
      continuous_invFun := I.continuous_symm }
  let h : B ≃ₜ EuclideanSpace ℝ (Fin n) := h₀.trans L.toHomeomorph
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) B :=
    h.toPartialHomeomorph.singletonChartedSpace (by simp)
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) B M
  have hext : ∀ x z : M, extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x z = L (extChartAt I x z) :=
    fun _ _ => rfl
  have hsrc : ∀ x : M, (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).source =
      (extChartAt I x).source := by
    intro x
    rw [extChartAt_source, extChartAt_source]
    change ((chartAt B x).trans h.toPartialHomeomorph).source = (chartAt B x).source
    simp [PartialHomeomorph.trans_source]
  have hsymm : ∀ (x : M) w, (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).symm w =
      (extChartAt I x).symm (L.symm w) := fun _ _ => rfl
  have htarget : ∀ (x : M) w, w ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).target →
      L.symm w ∈ (extChartAt I x).target := by
    intro x w hw
    have h1 := (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).map_target hw
    have h2 := (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).right_inv hw
    rw [hsrc] at h1
    have h3 := (extChartAt I x).map_source h1
    rw [hsymm] at h3 h2
    rw [hext] at h2
    have h4 : extChartAt I x ((extChartAt I x).symm (L.symm w)) = L.symm w := by
      apply L.injective
      rw [h2, L.apply_symm_apply]
    rwa [h4] at h3
  haveI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    have hbe : b = h.toPartialHomeomorph := hb
    have hbe' : b' = h.toPartialHomeomorph := hb'
    subst hbe hbe'
    have key := ((contDiffGroupoid ∞ I).compatible ha ha').1
    refine (L.contDiff.comp_contDiffOn (key.comp L.symm.contDiff.contDiffOn ?_)).congr
      fun w _ => rfl
    intro w hw
    refine ⟨?_, by rw [hI]; exact mem_univ _⟩
    have hw1 := hw.1
    simp [PartialHomeomorph.trans_source, PartialHomeomorph.trans_target] at hw1 ⊢
    exact hw1
  have hid1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ (id : M → M) := by
    rw [contMDiff_iff]
    refine ⟨continuous_id, fun x y => ?_⟩
    have k := contDiffOn_ext_coord_change (I := I) (n := ∞) y x
    refine (k.comp L.symm.contDiff.contDiffOn ?_).congr fun w _ => rfl
    rintro w ⟨hw, hw'⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨htarget x w hw, hw'⟩
  have hid2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (id : M → M) := by
    rw [contMDiff_iff]
    refine ⟨continuous_id, fun x y => ?_⟩
    have k := contDiffOn_ext_coord_change (I := I) (n := ∞) y x
    refine (L.contDiff.comp_contDiffOn (k.mono ?_)).congr fun w _ => rfl
    rintro w ⟨hw, hw'⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine ⟨hw, ?_⟩
    rw [mem_preimage, hsrc] at hw'
    exact hw'
  obtain ⟨N, e, he, hemb, himm⟩ := exists_embedding_euclidean_of_compact
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M)
  haveI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨ε, r, hε, hre, hr, -⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.proved
      M n N e he hemb.injective himm
  exact ⟨N, e, ε, r, hε, he.continuous, hre, hid1.comp_contMDiffOn hr,
    fun γ hγ => contMDiff_iff_contDiff.1 (he.comp (hid2.comp hγ))⟩

end Retraction

/-! ### Mollification of functions on the cylinder -/

/-- The covering of the cylinder by the coordinate plane. -/
def cover (y : PlaneCoord) : FloerTime × ℝ := ((y 0 : FloerTime), y 1)

/-- The point of the plane with the given coordinates. -/
def pt (a s : ℝ) : PlaneCoord := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, s]

theorem pt_eta (y : PlaneCoord) : pt (y 0) (y 1) = y := by
  ext i
  fin_cases i <;> rfl

theorem pt_add_one (a s : ℝ) : pt (a+1) s = pt a s + planeDir 0 := by
  ext i
  fin_cases i <;> simp [pt, planeDir]

theorem continuous_pt : Continuous (fun z : ℝ × ℝ => pt z.1 z.2) := by
  refine (PiLp.continuous_equiv_symm 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem add_planeDir_zero (y : PlaneCoord) : (y + planeDir 0) 0 = y 0 + 1 := by
  simp [planeDir]

theorem add_planeDir_one (y : PlaneCoord) : (y + planeDir 0) 1 = y 1 := by
  simp [planeDir]

theorem abs_coord_le (y : PlaneCoord) (i : Fin 2) : |y i| ≤ ‖y‖ := by
  have h := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) y
  simpa [EuclideanSpace.inner_single_left] using h

theorem continuous_coord (i : Fin 2) : Continuous fun y : PlaneCoord => y i :=
  (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ).continuous

theorem continuous_cover : Continuous cover :=
  (continuous_quotient_mk'.comp (continuous_coord 0)).prod_mk (continuous_coord 1)

theorem dist_cover_le (x y : PlaneCoord) : dist (cover x) (cover y) ≤ dist x y := by
  have hc : ∀ i, |x i - y i| ≤ dist x y := fun i => by
    rw [dist_eq_norm]
    exact abs_coord_le (x - y) i
  rw [Prod.dist_eq]
  refine max_le ?_ (hc 1)
  change dist (x 0 : FloerTime) (y 0 : FloerTime) ≤ _
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (quotient_norm_mk_le _ _).trans (hc 0)

theorem exists_smooth_near {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (F : FloerTime × ℝ → V) (hF : Continuous F) (R : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ G : PlaneCoord → V, ContDiff ℝ ∞ G ∧ (∀ y, G (y + planeDir 0) = G y) ∧
      ∀ y : PlaneCoord, |y 1| ≤ R → dist (G y) (F (cover y)) ≤ δ := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hK : IsCompact ((univ : Set FloerTime) ×ˢ Icc (-(R+1)) (R+1)) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hF.continuousOn) δ hδ
  have hm : 0 < min η 1 := lt_min hη one_pos
  let φ : ContDiffBump (0 : PlaneCoord) :=
    ⟨min η 1 / 4, min η 1 / 2, by linarith, by linarith⟩
  let f : PlaneCoord → V := fun y => F (cover y)
  have hf : Continuous f := hF.comp continuous_cover
  refine ⟨convolution (φ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume,
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hf.locallyIntegrable, fun y => ?_, fun y hy => ?_⟩
  · simp only [convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have e : cover (y + planeDir 0 - t) = cover (y - t) := by
      have e0 : (y + planeDir 0 - t) 0 = (y - t) 0 + 1 := by
        change (y + planeDir 0) 0 - t 0 = y 0 - t 0 + 1
        rw [add_planeDir_zero]
        ring
      have e1 : (y + planeDir 0 - t) 1 = (y - t) 1 := by
        change (y + planeDir 0) 1 - t 1 = y 1 - t 1
        rw [add_planeDir_one]
      unfold cover
      rw [e0, e1, AddCircle.coe_add_period]
    simp only [f, e]
  · refine ContDiffBump.dist_normed_convolution_le hf.aestronglyMeasurable fun x hx => ?_
    have hxy : dist x y < min η 1 / 2 := hx
    have hd : dist (cover x) (cover y) < min η 1 / 2 := (dist_cover_le x y).trans_lt hxy
    have h1 : |x 1 - y 1| ≤ dist x y := by
      rw [dist_eq_norm]
      exact abs_coord_le (x - y) 1
    have h2 : |x 1| ≤ R + 1 := by
      have := abs_sub_abs_le_abs_sub (x 1) (y 1)
      have := min_le_right η 1
      linarith
    have h3 : |y 1| ≤ R + 1 := by linarith
    refine (h (cover x) ⟨mem_univ _, abs_le.1 h2⟩ (cover y) ⟨mem_univ _, abs_le.1 h3⟩ ?_).le
    have := min_le_left η 1
    linarith

theorem norm_cutoff_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c d : ℝ}
    (h0 : 0 ≤ c) (h1 : c ≤ 1) {a b : V} (ha : ‖a‖ ≤ d) (hb : c < 1 → ‖b‖ ≤ d) :
    ‖c • a + (1 - c) • b‖ ≤ d := by
  rcases eq_or_lt_of_le h1 with rfl | h
  · simpa using ha
  · calc ‖c • a + (1 - c) • b‖ ≤ ‖c • a‖ + ‖(1 - c) • b‖ := norm_add_le _ _
      _ = c * ‖a‖ + (1 - c) * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0,
          Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 1 - c)]
      _ ≤ c * d + (1 - c) * d :=
        add_le_add (mul_le_mul_of_nonneg_left ha h0)
          (mul_le_mul_of_nonneg_left (hb h) (by linarith))
      _ = d := by ring

/-! ### The approximation -/

theorem proved :
    ∀ (x : FloerOperatorDatum), Nontrivial x.raw.target.E →
      ∀ (O : Set (x.raw.target.M × x.raw.target.M)),
        IsOpen O → (∀ m : x.raw.target.M, (m, m) ∈ O) →
        ∃ (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q),
          U.weighted x.raw.k x.raw.δ ∧
          ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true) ∧
          (∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
            U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)
              else x.raw.q.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)) ∧
          (∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ O) := by
  intro x _ O hO hdiag
  obtain ⟨⟨T, p, q, path, map, k, δ, small⟩, hw⟩ := x
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : Nonempty T.M := ⟨p.loop 0⟩
  obtain ⟨N, e, ε, r, hε, he, hre, hr, hloop⟩ :=
    exists_smooth_retraction (M := T.M) T.I T.boundaryless
  have hthick : IsOpen (thickening ε (range e)) := isOpen_thickening
  have hmem : ∀ a, e a ∈ thickening ε (range e) := fun a =>
    self_subset_thickening hε _ (mem_range_self a)
  -- how close to the embedded map one has to stay
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin N)), ∀ a ∈ (univ : Set T.M),
      e a + v ∈ thickening ε (range e) ∧ (a, r (e a + v)) ∈ O := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun a _ => ?_
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin N) × T.M => e z.2 + z.1 :=
      (he.comp continuous_snd).add continuous_fst
    have h0 : e a + 0 = e a := add_zero _
    have h1 : ∀ᶠ z in 𝓝 ((0 : EuclideanSpace ℝ (Fin N)), a),
        e z.2 + z.1 ∈ thickening ε (range e) :=
      hc.continuousAt.preimage_mem_nhds (hthick.mem_nhds (by simpa using hmem a))
    have h2 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin N) × T.M => (z.2, r (e z.2 + z.1)))
        (0, a) := by
      refine continuousAt_snd.prod ?_
      have hra : ContinuousAt r (e a + 0) :=
        hr.continuousOn.continuousAt (hthick.mem_nhds (by rw [h0]; exact hmem a))
      exact ContinuousAt.comp (f := fun z : EuclideanSpace ℝ (Fin N) × T.M => e z.2 + z.1)
        (x := ((0 : EuclideanSpace ℝ (Fin N)), a)) hra hc.continuousAt
    have h3 : ∀ᶠ z in 𝓝 ((0 : EuclideanSpace ℝ (Fin N)), a), (z.2, r (e z.2 + z.1)) ∈ O :=
      h2.preimage_mem_nhds (hO.mem_nhds (by
        change (a, r (e a + 0)) ∈ O
        rw [h0, hre]
        exact hdiag a))
    exact h1.and h3
  obtain ⟨d, hd, hnear⟩ := Metric.eventually_nhds_iff.1 hev
  have hclose : ∀ a w, dist w (e a) < d → w ∈ thickening ε (range e) ∧ (a, r w) ∈ O := by
    intro a w hw'
    have := hnear (y := w - e a) (by rwa [dist_zero_right, ← dist_eq_norm]) a (mem_univ a)
    rwa [add_sub_cancel] at this
  -- the ends
  have hend : ∀ (γ : FloerTime → T.M) (l : Filter ℝ), Continuous γ →
      TendstoLoopUniformly (fun z => map.u (unitCircleToAngle.symm z.1, z.2))
        (fun t => γ (unitCircleToAngle.symm t)) l →
      ∀ᶠ s in l, ∀ t : FloerTime, dist (e (map.u (t, s))) (e (γ t)) < d/4 := by
    intro γ l hγ h
    have hW : IsOpen {w : T.M × AngleCircle |
        dist (e w.1) (e (γ (unitCircleToAngle.symm w.2))) < d/4} :=
      isOpen_lt ((he.comp continuous_fst).dist
        (he.comp (hγ.comp (continuous_unitCircleToAngle_symm.comp continuous_snd))))
        continuous_const
    filter_upwards [h _ hW (fun t => by
      change dist _ _ < _
      rw [dist_self]
      positivity)] with s hs t
    have := hs (unitCircleToAngle t)
    simp only [mem_setOf_eq, AddEquiv.symm_apply_apply] at this
    exact this
  have hγp : Continuous p.loop := continuous_coinduced_dom.2 p.smooth.continuous
  have hγq : Continuous q.loop := continuous_coinduced_dom.2 q.smooth.continuous
  obtain ⟨R₁, h₁⟩ := eventually_atTop.1 (hend p.loop atTop hγp map.positive)
  obtain ⟨R₂, h₂⟩ := eventually_atBot.1 (hend q.loop atBot hγq map.negative)
  obtain ⟨R, hR1, hRp, hRm⟩ : ∃ R : ℝ, 1 ≤ R ∧
      (∀ s, R ≤ s → ∀ t : FloerTime, dist (e (map.u (t, s))) (e (p.loop t)) < d/4) ∧
      (∀ s, s ≤ -R → ∀ t : FloerTime, dist (e (map.u (t, s))) (e (q.loop t)) < d/4) := by
    refine ⟨max (max R₁ (-R₂)) 1, le_max_right _ _, fun s hs => h₁ s ?_, fun s hs => h₂ s ?_⟩
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans hs
    · have : -R₂ ≤ max (max R₁ (-R₂)) 1 := (le_max_right _ _).trans (le_max_left _ _)
      linarith
  obtain ⟨G, hG, hGper, hGn⟩ := exists_smooth_near (fun z => e (map.u z))
    (he.comp map.u.continuous) (R+1) (show 0 < d/4 by positivity)
  -- the cutoff
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (s - R)
  have hχ0 : ∀ s, s ≤ R → χ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ s, R+1 ≤ s → χ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hχn : ∀ s, 0 ≤ χ s := fun s => Real.smoothTransition.nonneg _
  have hχl : ∀ s, χ s ≤ 1 := fun s => Real.smoothTransition.le_one _
  let h : PlaneCoord → EuclideanSpace ℝ (Fin N) := fun y =>
    χ (y 1) • e (p.loop (y 0 : FloerTime)) + χ (-(y 1)) • e (q.loop (y 0 : FloerTime)) +
      (1 - χ (y 1) - χ (-(y 1))) • G y
  have hh : ContDiff ℝ ∞ h := by
    have h0 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
    have hχs : ContDiff ℝ ∞ χ :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    have hP : ContDiff ℝ ∞ (fun y : PlaneCoord => e (p.loop (y 0 : FloerTime))) :=
      (hloop _ p.smooth).comp h0
    have hQ : ContDiff ℝ ∞ (fun y : PlaneCoord => e (q.loop (y 0 : FloerTime))) :=
      (hloop _ q.smooth).comp h0
    exact (((hχs.comp h1).smul hP).add ((hχs.comp h1.neg).smul hQ)).add
      (((contDiff_const.sub (hχs.comp h1)).sub (hχs.comp h1.neg)).smul hG)
  have hper : ∀ y, h (y + planeDir 0) = h y := by
    intro y
    simp only [h, add_planeDir_zero, add_planeDir_one, AddCircle.coe_add_period, hGper]
  have hhF : ∀ y, dist (h y) (e (map.u (cover y))) ≤ d/4 := by
    intro y
    have hdec : h y - e (map.u (cover y)) =
        χ (y 1) • (e (p.loop (y 0 : FloerTime)) - e (map.u (cover y))) +
        χ (-(y 1)) • (e (q.loop (y 0 : FloerTime)) - e (map.u (cover y))) +
        (1 - χ (y 1) - χ (-(y 1))) • (G y - e (map.u (cover y))) := by
      simp only [h]
      module
    rw [dist_eq_norm, hdec]
    rcases le_or_lt R (y 1) with hpos | hpos
    · have hm : χ (-(y 1)) = 0 := hχ0 _ (by linarith)
      rw [hm, zero_smul, add_zero, sub_zero]
      refine norm_cutoff_le (hχn _) (hχl _) ?_ fun hc => ?_
      · rw [← dist_eq_norm, dist_comm]
        exact (hRp (y 1) hpos (y 0 : FloerTime)).le
      · have : y 1 < R+1 := not_le.1 fun h' => by
          rw [hχ1 _ h'] at hc
          exact lt_irrefl _ hc
        rw [← dist_eq_norm]
        exact hGn y (by rw [abs_of_nonneg (by linarith : 0 ≤ y 1)]; linarith)
    · have hp0 : χ (y 1) = 0 := hχ0 _ (by linarith)
      rcases le_or_lt (y 1) (-R) with hneg | hneg
      · rw [hp0, zero_smul, zero_add, sub_zero]
        refine norm_cutoff_le (hχn _) (hχl _) ?_ fun hc => ?_
        · rw [← dist_eq_norm, dist_comm]
          exact (hRm (y 1) hneg (y 0 : FloerTime)).le
        · have : -(y 1) < R+1 := not_le.1 fun h' => by
            rw [hχ1 _ h'] at hc
            exact lt_irrefl _ hc
          rw [← dist_eq_norm]
          exact hGn y (by rw [abs_of_nonpos (by linarith : y 1 ≤ 0)]; linarith)
      · have hm : χ (-(y 1)) = 0 := hχ0 _ (by linarith)
        rw [hp0, hm, zero_smul, zero_smul, zero_add, zero_add, sub_zero, sub_zero, one_smul,
          ← dist_eq_norm]
        exact hGn y (abs_le.2 ⟨by linarith, by linarith⟩)
  -- descent to the cylinder
  have hP : ∀ s, Function.Periodic (fun a => h (pt a s)) 1 := fun s a => by
    change h (pt (a+1) s) = h (pt a s)
    rw [pt_add_one, hper]
  let H : FloerTime × ℝ → EuclideanSpace ℝ (Fin N) := fun z => (hP z.2).lift z.1
  have hHcover : ∀ y, H (cover y) = h y := fun y => by
    change (hP (y 1)).lift ((y 0 : ℝ) : FloerTime) = h y
    rw [Function.Periodic.lift_coe, pt_eta]
  have hHc : Continuous H := by
    have hq : IsOpenQuotientMap (Prod.map (fun a : ℝ => (a : FloerTime)) (id : ℝ → ℝ)) :=
      (QuotientAddGroup.isOpenQuotientMap_mk).prodMap IsOpenQuotientMap.id
    refine hq.continuous_comp_iff.1 ?_
    have : H ∘ Prod.map (fun a : ℝ => (a : FloerTime)) (id : ℝ → ℝ) =
        fun z : ℝ × ℝ => h (pt z.1 z.2) := by
      funext z
      exact Function.Periodic.lift_coe (hP z.2) z.1
    rw [this]
    exact hh.continuous.comp continuous_pt
  have hsur : ∀ z : FloerTime × ℝ, ∃ y, cover y = z := fun z => by
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective z.1
    exact ⟨pt a z.2, Prod.ext ha rfl⟩
  have hHn : ∀ z, dist (H z) (e (map.u z)) < d := fun z => by
    obtain ⟨y, rfl⟩ := hsur z
    rw [hHcover]
    exact (hhF y).trans_lt (by linarith)
  have hHt : ∀ z, H z ∈ thickening ε (range e) := fun z => (hclose _ _ (hHn z)).1
  have hUc : Continuous fun z => r (H z) := hr.continuousOn.comp_continuous hHc hHt
  have hHp : ∀ (t : FloerTime) (s : ℝ), R+1 ≤ s → r (H (t, s)) = p.loop t := by
    intro t s hs
    obtain ⟨y, hy⟩ := hsur (t, s)
    have h0 : (y 0 : FloerTime) = t := congrArg Prod.fst hy
    have h1 : y 1 = s := congrArg Prod.snd hy
    rw [← hy, hHcover]
    have : h y = e (p.loop t) := by
      simp only [h, h0, h1, hχ1 s hs, hχ0 (-s) (by linarith), one_smul, zero_smul, add_zero,
        sub_self, sub_zero]
    rw [this, hre]
  have hHm : ∀ (t : FloerTime) (s : ℝ), s ≤ -(R+1) → r (H (t, s)) = q.loop t := by
    intro t s hs
    obtain ⟨y, hy⟩ := hsur (t, s)
    have h0 : (y 0 : FloerTime) = t := congrArg Prod.fst hy
    have h1 : y 1 = s := congrArg Prod.snd hy
    rw [← hy, hHcover]
    have : h y = e (q.loop t) := by
      simp only [h, h0, h1, hχ1 (-s) (by linarith), hχ0 s (by linarith), one_smul, zero_smul,
        zero_add, add_zero, sub_self, sub_zero]
    rw [this, hre]
  let U : FloerCylinderMap T p q :=
    { u := ⟨fun z => r (H z), hUc⟩
      negative := by
        intro W _ hγ
        filter_upwards [eventually_le_atBot (-(R+1))] with s hs t
        change (r (H (unitCircleToAngle.symm t, s)), t) ∈ W
        rw [hHm _ s hs]
        exact hγ t
      positive := by
        intro W _ hγ
        filter_upwards [eventually_ge_atTop (R+1)] with s hs t
        change (r (H (unitCircleToAngle.symm t, s)), t) ∈ W
        rw [hHp _ s hs]
        exact hγ t }
  have hUo : ∀ y, U.outward true y = r (h y) := fun y => by
    change r (H (cover y)) = r (h y)
    rw [hHcover]
  have hsm : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U.outward true) := by
    have : U.outward true = r ∘ h := funext hUo
    rw [this]
    exact hr.comp_contMDiff hh.contMDiff (fun y => by rw [← hHcover]; exact hHt _)
  have hUconst : ∀ (b : Bool) (y : PlaneCoord), R+1 ≤ y 1 →
      U.outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
    intro b y hy
    cases b
    · change r (H ((y 0 : FloerTime), -(y 1))) = q.loop (y 0 : FloerTime)
      exact hHm _ _ (by linarith)
    · change r (H ((y 0 : FloerTime), y 1)) = p.loop (y 0 : FloerTime)
      exact hHp _ _ hy
  refine ⟨U, ⟨?_, fun b => ?_⟩, hsm, ⟨R+1, fun y hy => ?_⟩, fun y => ?_⟩
  · intro x0 V hV hK hin n e' i
    have hO' : IsOpen (U.outward true ⁻¹' (extChartAt T.I x0).source) :=
      (isOpen_extChartAt_source x0).preimage hsm.continuous
    refine ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.isChartSobolev_of_smoothOn
      hV hO' hK subset_closure hin (fun m => ?_) k
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, T.E) ∞ (extChartAt T.I x0 ∘ U.outward true)
        (U.outward true ⁻¹' (extChartAt T.I x0).source) :=
      contMDiffOn_extChartAt.comp hsm.contMDiffOn (fun y hy => by
        rw [mem_preimage, extChartAt_source] at hy
        exact hy)
    have h2 := contMDiffOn_iff_contDiffOn.1 h1
    have h3 : ContDiff ℝ ∞ (fun v : T.E => e' v i) := (contDiff_apply ℝ ℝ i).comp e'.contDiff
    exact (h3.comp_contDiffOn h2).of_le (mod_cast le_top)
  · obtain ⟨A, N0, hN0, -⟩ := hw.2 b
    refine ⟨A, max N0 (R+1), le_trans hN0 (le_max_left _ _), fun y hy => ?_, ?_⟩
    · rw [hUconst b y ((le_max_right _ _).trans hy), ← A.center]
      exact (A.log_exp _ 0 (A.zero _)).1
    · refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, by simp⟩
      refine chartWeakDerivWord_zero _ _ ?_
      have hms : MeasurableSet (endStrip (max N0 (R+1))) :=
        (isOpen_lt continuous_const (continuous_coord 1)).measurableSet
      refine (ae_restrict_mem hms).mono fun y hy => ?_
      have hy' : R+1 ≤ y 1 := ((le_max_right _ _).trans_lt hy).le
      change A.log (y 0 : FloerTime) (U.outward b y) i = 0
      rw [hUconst b y hy', FloerTube.log_center]
      rfl
  · by_cases h0 : 0 ≤ y 1
    · rw [if_pos h0]
      exact hUconst true y (by rwa [abs_of_nonneg h0] at hy)
    · rw [if_neg h0]
      have : R+1 ≤ -(y 1) := by rwa [abs_of_neg (not_le.1 h0)] at hy
      change r (H ((y 0 : FloerTime), y 1)) = q.loop (y 0 : FloerTime)
      exact hHm _ _ (by linarith)
  · have := (hclose _ _ (hHn (cover y))).2
    rw [hHcover] at this
    rw [hUo]
    exact this

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.SmoothMap
