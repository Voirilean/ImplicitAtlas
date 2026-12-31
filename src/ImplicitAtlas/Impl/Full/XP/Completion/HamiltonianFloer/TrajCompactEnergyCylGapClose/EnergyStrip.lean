import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose.CylinderLift

/-!
# Periodic Strip, Unit-Ball, and Compact-Set Energy Bounds for Lifted Cylinders

Shows by 2D translation invariance that the rescaled Floer energy of `cylLift u s₀` on any
horizontal strip of height `2π` equals `AN.floerEnergy` of `u`, and deduces uniform energy bounds
on unit balls `Metric.ball z 1` and compact subsets `K ⊆ ℂ`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactEnergyCylGapSplit

private lemma sigmaFinite_volume_real : SigmaFinite (volume : Measure ℝ) :=
  ⟨⟨⟨fun k => Set.Icc (-(k : ℝ)) k,
    fun _ => Set.mem_univ _,
    fun k => isCompact_Icc.measure_lt_top,
    Set.iUnion_eq_univ_iff.mpr fun x => ⟨Nat.ceil |x|, by
      have h1 : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil _
      exact ⟨by linarith [neg_le_abs x], (le_abs_self x).trans h1⟩⟩⟩⟩⟩

private lemma sigmaFinite_volume_complex : SigmaFinite (volume : Measure ℂ) :=
  ⟨⟨⟨fun k => Metric.closedBall (0 : ℂ) k,
    fun _ => Set.mem_univ _,
    fun k => (isCompact_closedBall (0 : ℂ) k).measure_lt_top,
    Set.iUnion_eq_univ_iff.mpr fun z => ⟨Nat.ceil ‖z‖, by
      simp [Metric.mem_closedBall, dist_zero_right, Nat.le_ceil]⟩⟩⟩⟩

private lemma volume_preserving_equivRealProdCLM :
    MeasurePreserving Complex.equivRealProdCLM volume volume := by
  haveI : SigmaFinite (volume : Measure ℂ) := sigmaFinite_volume_complex
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  have h1 := Complex.orthonormalBasisOneI.repr.measurePreserving
  have h2 := EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
  have h3 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have h4 := h3.comp (h2.comp h1)
  have heq : (⇑(MeasurableEquiv.finTwoArrow (α := ℝ)) ∘
      ⇑(EuclideanSpace.measurableEquiv (Fin 2)) ∘
      ⇑Complex.orthonormalBasisOneI.repr : ℂ → ℝ × ℝ) =
      Complex.equivRealProdCLM := by
    ext z <;> rfl
  rwa [heq] at h4

/-- Periodic translation invariance of a 2D strip integral `Ico a (a + 2π) × univ`. -/
theorem lintegral_strip_periodic {f : ℝ × ℝ → ℝ≥0∞}
    (hf : ∀ t s : ℝ, f (t + 2 * Real.pi, s) = f (t, s)) (a s₀ : ℝ) :
    ∫⁻ q in Set.Ico a (a + 2 * Real.pi) ×ˢ (Set.univ : Set ℝ), f (q.1, q.2 + s₀) =
      ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ), f q := by
  set p : ℝ := 2 * Real.pi
  have hp : 0 < p := by positivity
  have hf_nat : ∀ (m : ℕ) (t s : ℝ), f (t + (m : ℝ) * p, s) = f (t, s) := by
    intro m
    induction m with
    | zero => intro t s; simp
    | succ m ih =>
      intro t s
      push_cast
      rw [show t + ((m : ℝ) + 1) * p = (t + (m : ℝ) * p) + p by ring, hf, ih]
  have hf_int : ∀ (k : ℤ) (t s : ℝ), f (t + (k : ℝ) * p, s) = f (t, s) := by
    intro k t s
    cases k with
    | ofNat m => simpa using hf_nat m t s
    | negSucc m =>
      have h1 := hf_nat (m + 1) (t - ((m + 1 : ℕ) : ℝ) * p) s
      rw [show t - ((m + 1 : ℕ) : ℝ) * p + ((m + 1 : ℕ) : ℝ) * p = t by ring] at h1
      have hcast : ((Int.negSucc m : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) := Int.cast_negSucc m
      rw [hcast, show t + -((m + 1 : ℕ) : ℝ) * p = t - ((m + 1 : ℕ) : ℝ) * p by ring]
      exact h1.symm
  have hshift : ∀ (c d : ℝ) (k : ℤ),
      ∫⁻ q in Set.Ico c d ×ˢ (Set.univ : Set ℝ), f (q.1, q.2 + s₀) =
        ∫⁻ q in Set.Ico (c - (k : ℝ) * p) (d - (k : ℝ) * p) ×ˢ (Set.univ : Set ℝ), f q := by
    intro c d k
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := fun q => (q.1 - (k : ℝ) * p, q.2 + s₀)
        invFun := fun q => (q.1 + (k : ℝ) * p, q.2 - s₀)
        left_inv := fun ⟨x, y⟩ => Prod.ext (by ring) (by ring)
        right_inv := fun ⟨x, y⟩ => Prod.ext (by ring) (by ring)
        measurable_toFun := (measurable_fst.sub measurable_const).prod_mk
          (measurable_snd.add measurable_const)
        measurable_invFun := (measurable_fst.add measurable_const).prod_mk
          (measurable_snd.sub measurable_const) }
    have hmp : MeasurePreserving e volume volume := by
      have h : (e : ℝ × ℝ → ℝ × ℝ) = fun q => q + (-(k : ℝ) * p, s₀) := by
        funext ⟨x, y⟩
        exact Prod.ext (by simp [e, sub_eq_add_neg]) rfl
      rw [h]
      exact measurePreserving_add_right volume (-(k : ℝ) * p, s₀)
    have himg : e '' (Set.Ico c d ×ˢ (Set.univ : Set ℝ)) =
        Set.Ico (c - (k : ℝ) * p) (d - (k : ℝ) * p) ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨⟨x', y'⟩, ⟨⟨hc, hd⟩, _⟩, heq⟩
        dsimp only at hc hd
        have hx : x' - (k : ℝ) * p = x := congrArg Prod.fst heq
        exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, trivial⟩
      · rintro ⟨⟨hc, hd⟩, _⟩
        dsimp only at hc hd
        refine ⟨(x + (k : ℝ) * p, y - s₀),
          ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, trivial⟩, ?_⟩
        exact Prod.ext (by dsimp [e]; ring) (by dsimp [e]; ring)
    have hpre : e ⁻¹' (Set.Ico (c - (k : ℝ) * p) (d - (k : ℝ) * p) ×ˢ (Set.univ : Set ℝ)) =
        Set.Ico c d ×ˢ (Set.univ : Set ℝ) := by
      rw [← himg, e.injective.preimage_image]
    have hstep := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding f
      (Set.Ico (c - (k : ℝ) * p) (d - (k : ℝ) * p) ×ˢ (Set.univ : Set ℝ))
    rw [hpre] at hstep
    rw [← hstep]
    refine setLIntegral_congr_fun (measurableSet_Ico.prod MeasurableSet.univ)
      (ae_of_all _ fun q _ => ?_)
    change f (q.1, q.2 + s₀) = f (q.1 - (k : ℝ) * p, q.2 + s₀)
    have hper := hf_int (-k) q.1 (q.2 + s₀)
    rw [Int.cast_neg, show q.1 + -(k : ℝ) * p = q.1 - (k : ℝ) * p by ring] at hper
    exact hper.symm
  set k : ℤ := ⌊a / p⌋
  have hle1 : (k : ℝ) * p ≤ a := (le_div_iff₀ hp).mp (Int.floor_le (a / p))
  have hlt2 : a < ((k : ℝ) + 1) * p := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (a / p))
  set m : ℝ := ((k : ℝ) + 1) * p
  have ham : a ≤ m := hlt2.le
  have hmap : m ≤ a + p := by dsimp [m]; linarith
  have hunion1 : Set.Ico a (a + p) ×ˢ (Set.univ : Set ℝ) =
      (Set.Ico a m ×ˢ (Set.univ : Set ℝ)) ∪ (Set.Ico m (a + p) ×ˢ (Set.univ : Set ℝ)) := by
    rw [← Set.union_prod, Set.Ico_union_Ico_eq_Ico ham hmap]
  have hdisj1 : Disjoint (Set.Ico a m ×ˢ (Set.univ : Set ℝ))
      (Set.Ico m (a + p) ×ˢ (Set.univ : Set ℝ)) :=
    Set.disjoint_left.mpr fun q h1 h2 => not_lt_of_ge h2.1.1 h1.1.2
  rw [hunion1, lintegral_union (measurableSet_Ico.prod MeasurableSet.univ) hdisj1]
  rw [hshift a m k, hshift m (a + p) (k + 1)]
  have hm1 : m - (k : ℝ) * p = p := by dsimp [m]; ring
  have hm2 : m - ((k + 1 : ℤ) : ℝ) * p = 0 := by dsimp [m]; push_cast; ring
  have ha2 : a + p - ((k + 1 : ℤ) : ℝ) * p = a - (k : ℝ) * p := by push_cast; ring
  rw [hm1, hm2, ha2]
  have h0_le : 0 ≤ a - (k : ℝ) * p := by linarith
  have hle_p : a - (k : ℝ) * p ≤ p := by linarith
  have hunion2 : Set.Ico (0 : ℝ) p ×ˢ (Set.univ : Set ℝ) =
      (Set.Ico (0 : ℝ) (a - (k : ℝ) * p) ×ˢ (Set.univ : Set ℝ)) ∪
        (Set.Ico (a - (k : ℝ) * p) p ×ˢ (Set.univ : Set ℝ)) := by
    rw [← Set.union_prod, Set.Ico_union_Ico_eq_Ico h0_le hle_p]
  have hdisj2 : Disjoint (Set.Ico (0 : ℝ) (a - (k : ℝ) * p) ×ˢ (Set.univ : Set ℝ))
      (Set.Ico (a - (k : ℝ) * p) p ×ˢ (Set.univ : Set ℝ)) :=
    Set.disjoint_left.mpr fun q h1 h2 => not_lt_of_ge h2.1.1 h1.1.2
  rw [hunion2, lintegral_union (measurableSet_Ico.prod MeasurableSet.univ) hdisj2, add_comm]

section StripEnergy

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Rescaled Floer energy of `cylLift u s₀` on any horizontal strip of height `2π` equals
`AN.floerEnergy` of `u`. -/
theorem rescaledFloerEnergy_strip_eq {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {u : AN.Cylinder → X} (hu : IsAutonomousVertexFloerCylinder σ v u) (s₀ a : ℝ) :
    rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (cylLift u s₀)
        {w : ℂ | w.im ∈ Set.Ico a (a + 2 * Real.pi)} =
      AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
        (fun q => u ((q.1 : AN.AngleCircle), q.2)) := by
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  let e1 : ℂ ≃ᵐ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv
  have hmp1 : MeasurePreserving e1 volume volume := volume_preserving_equivRealProdCLM
  let e : ℂ ≃ᵐ ℝ × ℝ := e1.trans MeasurableEquiv.prodComm
  have hmp : MeasurePreserving e volume volume :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).comp hmp1
  have he_apply : ∀ w : ℂ, e w = (w.im, w.re) := fun _ => rfl
  let S : Set (ℝ × ℝ) := Set.Ico a (a + 2 * Real.pi) ×ˢ (Set.univ : Set ℝ)
  have hpre : e ⁻¹' S = {w : ℂ | w.im ∈ Set.Ico a (a + 2 * Real.pi)} := by
    ext w
    simp [S, he_apply]
  unfold rescaledFloerEnergy
  rw [← hpre]
  let f₀ : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal
    (AN.floerEnergyDensity σ (fun _ => AN.FloerSimplex.vertex v)
      (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)
  have hcongr : ∀ w : ℂ, ENNReal.ofReal
      (rescaledFloerDensity σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (cylLift u s₀) w) =
        f₀ ((e w).1, (e w).2 + s₀) :=
    fun w => by
      simp only [f₀, he_apply, rescaledFloerDensity_cylLift (M := M) hu s₀ w]
  simp_rw [hcongr]
  rw [hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun q => f₀ (q.1, q.2 + s₀)) S]
  exact lintegral_strip_periodic (f := f₀) (fun t s => by
    dsimp only [f₀]
    rw [floerEnergyDensity_periodic (M := M) σ v hu.1 t s]) a s₀

/-- Energy of `cylLift u s₀` on any unit ball `Metric.ball z 1` is at most `AN.floerEnergy`. -/
theorem rescaledFloerEnergy_ball_one_le {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {u : AN.Cylinder → X} (hu : IsAutonomousVertexFloerCylinder σ v u) (s₀ : ℝ) (z : ℂ) :
    rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (cylLift u s₀)
        (Metric.ball z 1) ≤
      AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
        (fun q => u ((q.1 : AN.AngleCircle), q.2)) := by
  have hsub : Metric.ball z 1 ⊆ {w : ℂ | w.im ∈ Set.Ico (z.im - 1) (z.im - 1 + 2 * Real.pi)} := by
    intro w hw
    have hdist : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have him : |w.im - z.im| < 1 := (Complex.abs_im_le_abs (w - z)).trans_lt hdist
    rw [abs_lt] at him
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    exact ⟨by linarith, by linarith⟩
  calc rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (cylLift u s₀) (Metric.ball z 1)
      ≤ rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (cylLift u s₀)
          {w : ℂ | w.im ∈ Set.Ico (z.im - 1) (z.im - 1 + 2 * Real.pi)} :=
        lintegral_mono_set hsub
    _ = AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
          (fun q => u ((q.1 : AN.AngleCircle), q.2)) :=
        rescaledFloerEnergy_strip_eq (M := M) hu s₀ (z.im - 1)

/-- Energy of `cylLift u s₀` on any compact subset `K ⊆ ℂ` is bounded by a `K`-dependent integer
multiple of `AN.floerEnergy`. -/
theorem exists_nat_rescaledFloerEnergy_compact_le (K : Set ℂ) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
      {u : AN.Cylinder → X}, IsAutonomousVertexFloerCylinder σ v u →
      ∀ s₀ : ℝ,
        rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (cylLift u s₀) K ≤
          (N : ℝ≥0∞) * AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
            (fun q => u ((q.1 : AN.AngleCircle), q.2)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  set R' : ℕ := Nat.ceil (max R 0) + 1
  have hR_lt : ∀ w ∈ K, |w.im| < (R' : ℝ) := by
    intro w hw
    have hnorm : ‖w‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hR hw
    have him : |w.im| < R := (Complex.abs_im_le_abs w).trans_lt hnorm
    have hle : R ≤ (Nat.ceil (max R 0) : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
    have hcast : ((Nat.ceil (max R 0) + 1 : ℕ) : ℝ) = (Nat.ceil (max R 0) : ℝ) + 1 := by
      push_cast; rfl
    linarith
  refine ⟨2 * R' + 1, fun {σ v u} hu s₀ => ?_⟩
  let S : Fin (2 * R' + 1) → Set ℂ := fun j =>
    {w : ℂ | w.im ∈ Set.Ico (-(R' : ℝ) + (j.val : ℝ) * (2 * Real.pi))
      (-(R' : ℝ) + (j.val : ℝ) * (2 * Real.pi) + 2 * Real.pi)}
  have hK_sub : K ⊆ ⋃ j : Fin (2 * R' + 1), S j := by
    intro w hw
    have hlt := abs_lt.mp (hR_lt w hw)
    have hp : 0 < 2 * Real.pi := by positivity
    have hpos : 0 ≤ (w.im + (R' : ℝ)) / (2 * Real.pi) :=
      div_nonneg (by linarith) hp.le
    set jnat : ℕ := Nat.floor ((w.im + (R' : ℝ)) / (2 * Real.pi))
    have hj_lt : jnat < 2 * R' + 1 := by
      have h1 : (jnat : ℝ) ≤ (w.im + (R' : ℝ)) / (2 * Real.pi) := Nat.floor_le hpos
      have h2 : (w.im + (R' : ℝ)) / (2 * Real.pi) < (2 * R' : ℝ) := by
        rw [div_lt_iff₀ hp]
        have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
        nlinarith [hlt.2, (Nat.cast_nonneg R' : (0 : ℝ) ≤ R')]
      have h3 : (jnat : ℝ) < ((2 * R' + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h3
    refine mem_iUnion.mpr ⟨⟨jnat, hj_lt⟩, ?_⟩
    have hlo : (jnat : ℝ) * (2 * Real.pi) ≤ w.im + (R' : ℝ) :=
      (le_div_iff₀ hp).mp (Nat.floor_le hpos)
    have hhi : w.im + (R' : ℝ) < ((jnat : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    exact ⟨by linarith, by linarith⟩
  calc rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (cylLift u s₀) K
      ≤ rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (cylLift u s₀)
          (⋃ j : Fin (2 * R' + 1), S j) := lintegral_mono_set hK_sub
    _ ≤ ∑ j : Fin (2 * R' + 1),
          rescaledFloerEnergy σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (cylLift u s₀) (S j) := by
        simpa [tsum_fintype] using lintegral_iUnion_le (μ := volume) S (fun w => ENNReal.ofReal
          (rescaledFloerDensity σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (cylLift u s₀) w))
    _ = ∑ _j : Fin (2 * R' + 1),
          AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
            (fun q => u ((q.1 : AN.AngleCircle), q.2)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact rescaledFloerEnergy_strip_eq (M := M) hu s₀
          (-(R' : ℝ) + (j.val : ℝ) * (2 * Real.pi))
    _ = ((2 * R' + 1 : ℕ) : ℝ≥0∞) *
          AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
            (fun q => u ((q.1 : AN.AngleCircle), q.2)) := by
        simp

end StripEnergy

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose
end
