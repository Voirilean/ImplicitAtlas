import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Recover
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Energy

/-!
# Bounded Strip Integrability for Sobolev Jets

Proves that a vector-valued function which is `W^{k,2}` on `openBox T = (-1, 2) × (0, T)` has
integrable `jE k H` on the closed strip period `stripBox T = [0, 1) × [0, T]`.
-/

noncomputable section
open scoped Topology BigOperators
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source

/-- Horizontal line `{y : PlaneCoord | y 1 = c}` has zero 2D Lebesgue measure. -/
lemma volume_horiz_line_zero (c : ℝ) : volume {y : PlaneCoord | y 1 = c} = 0 := by
  let K : Submodule ℝ PlaneCoord :=
    LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hK_ne : K ≠ ⊤ := by
    intro htop
    have hmem : (!₂[0, 1] : PlaneCoord) ∈ K := by rw [htop]; trivial
    have h0 : (!₂[0, 1] : PlaneCoord) 1 = 0 := hmem
    norm_num at h0
  have hK_zero : volume (K : Set PlaneCoord) = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume K hK_ne
  have hshift : {y : PlaneCoord | y 1 = c} = (fun y : PlaneCoord => y + !₂[0, -c]) ⁻¹' (K : Set PlaneCoord) := by
    ext y
    change y 1 = c ↔ (y + !₂[0, -c]) 1 = 0
    simp [sub_eq_zero, add_neg_eq_zero]
  rw [hshift, MeasureTheory.measure_preimage_add_right, hK_zero]

def stripBox (T : ℝ) : Set PlaneCoord :=
  {y | (0 : ℝ) ≤ y 0 ∧ y 0 < 1 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ T}

def openBox (T : ℝ) : Set PlaneCoord :=
  {y | (-1 : ℝ) < y 0 ∧ y 0 < 2 ∧ (0 : ℝ) < y 1 ∧ y 1 < T}

def closedBox (T : ℝ) : Set PlaneCoord :=
  {y | (-1 : ℝ) ≤ y 0 ∧ y 0 ≤ 2 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ T}

lemma isOpen_openBox (T : ℝ) : IsOpen (openBox T) := by
  have h0 : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))

lemma isClosed_closedBox (T : ℝ) : IsClosed (closedBox T) := by
  have h0 : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le h0 continuous_const).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))

lemma isCompact_closedBox (T : ℝ) : IsCompact (closedBox T) := by
  let e : PlaneCoord ≃ₜ ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
      { toFun := fun v => (v 0, v 1)
        invFun := fun q => ![q.1, q.2]
        left_inv := fun v => by ext i; fin_cases i <;> rfl
        right_inv := fun q => rfl
        continuous_toFun := (continuous_apply 0).prod_mk (continuous_apply 1)
        continuous_invFun := by
          rw [continuous_pi_iff]; intro i; fin_cases i
          · exact continuous_fst
          · exact continuous_snd }
  have hKe : closedBox T = e ⁻¹' (Icc (-1 : ℝ) 2 ×ˢ Icc 0 T) := by
    ext y
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨h1, h2, h3, h4⟩
  rw [hKe]
  exact e.isClosedEmbedding.isCompact_preimage (isCompact_Icc.prod isCompact_Icc)

lemma closure_openBox_subset (T : ℝ) : closure (openBox T) ⊆ closedBox T :=
  closure_minimal (fun _ hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩) (isClosed_closedBox T)

lemma measure_stripBox_le_openBox (T : ℝ) :
    volume.restrict (stripBox T) ≤ volume.restrict (openBox T) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hdiff : s ∩ stripBox T ⊆ (s ∩ openBox T) ∪ ({y : PlaneCoord | y 1 = 0} ∪ {y : PlaneCoord | y 1 = T}) := by
    rintro y ⟨hys, hy0, hy1, hy2, hy3⟩
    by_cases h0' : y 1 = 0
    · exact Or.inr (Or.inl h0')
    · by_cases hT' : y 1 = T
      · exact Or.inr (Or.inr hT')
      · exact Or.inl ⟨hys, by linarith, by linarith, lt_of_le_of_ne hy2 (Ne.symm h0'), lt_of_le_of_ne hy3 hT'⟩
  calc volume (s ∩ stripBox T)
      ≤ volume ((s ∩ openBox T) ∪ ({y : PlaneCoord | y 1 = 0} ∪ {y : PlaneCoord | y 1 = T})) :=
        measure_mono hdiff
    _ ≤ volume (s ∩ openBox T) + (volume {y : PlaneCoord | y 1 = 0} + volume {y : PlaneCoord | y 1 = T}) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ = volume (s ∩ openBox T) := by rw [volume_horiz_line_zero 0, volume_horiz_line_zero T, add_zero, add_zero]

lemma integrableOn_openBox {ι : Type} [Fintype ι] {k : ℕ} {T : ℝ}
    {reg : CylinderRegion} (hU_sub_strip : openBox T ⊆ reg.strip)
    {f : PlaneCoord → ι → ℝ} {c : ι → ℝ} {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hsob_U : IsChartSobolevVec (openBox T) k 2 f)
    (hH : HasCovJet reg.strip 0 k (fun y => f y - c) H) :
    IntegrableOn (fun y => jE k H y) (openBox T) volume := by
  have hU_in_open : IsOpen (openBox T) := isOpen_openBox T
  have hU_fin : volume (openBox T) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_closure.trans (closure_openBox_subset T)))
      (isCompact_closedBox T).measure_lt_top
  obtain ⟨G', hG', hG'L2⟩ := (ordered_iff hU_in_open).mpr hsob_U
  let H' : List (Fin 2) → PlaneCoord → ι → ℝ := fun w y i => G' w y i + constJ (-c) w y i
  have hH' : HasCovJet (openBox T) 0 k (fun y => f y - c) H' := by
    have h := hasCovJet_add hU_in_open hG' (hasCovJet_const hU_in_open (-c) k)
    have heq : (fun (y : PlaneCoord) (i : ι) => f y i + (-c) i) = fun y => f y - c := by
      funext y i; simp [sub_eq_add_neg]
    rwa [heq] at h
  have hH_ae_U : ∀ w : Word k, H w.1 =ᵐ[volume.restrict (openBox T)] H' w.1 := fun w =>
    wordUnique hU_in_open w.1 (restrictWord reg.isOpen_strip hU_in_open hU_sub_strip (hH w.1 w.2))
      (hH' w.1 w.2)
  have hae : (fun y => jE k H y) =ᵐ[volume.restrict (openBox T)] fun y => jE k H' y := by
    have hall : ∀ᵐ y ∂(volume.restrict (openBox T)), ∀ w : Word k, H w.1 y = H' w.1 y :=
      ae_all_iff.mpr hH_ae_U
    filter_upwards [hall] with y hy
    simp only [jE, frameNormSq]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hy w]
  refine (integrable_congr hae).mpr ?_
  have hbound : ∀ y, jE k H' y ≤ 2 * (jE k G' y + frameNormSq (-c)) := fun y => by
    simpa [H', jE_constJ] using jE_add_le k G' (constJ (-c)) y
  have hdom : IntegrableOn (fun y => 2 * (jE k G' y + frameNormSq (-c))) (openBox T) volume := by
    have hGint : IntegrableOn (fun y => jE k G' y) (openBox T) volume := by
      unfold jE frameNormSq
      exact integrable_finset_sum Finset.univ fun w _ =>
        integrable_finset_sum Finset.univ fun m _ => (hG'L2 w.1 w.2 m).integrable_sq
    exact (hGint.add (integrableOn_const.mpr (Or.inr hU_fin))).const_mul 2
  have hmeas : AEStronglyMeasurable (fun y => jE k H' y) (volume.restrict (openBox T)) := by
    unfold jE frameNormSq
    refine Finset.aestronglyMeasurable_sum Finset.univ fun w _ =>
      Finset.aestronglyMeasurable_sum Finset.univ fun m _ => ?_
    exact ((hG'L2 w.1 w.2 m).1.add aestronglyMeasurable_const).pow 2
  exact hdom.mono' hmeas (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (jE_nonneg _ _ _)]; exact hbound y)

/-- On any bounded strip `stripBox T = [0, 1) × [0, T]`, if `f` is `W^{k,2}` on `openBox T`
and `H` is a `HasCovJet` of `f - c` on `reg.strip ⊇ openBox T`, then `jE k H` is integrable on `stripBox T`. -/
lemma integrableOn_bounded_strip {ι : Type} [Fintype ι] {k : ℕ} {T : ℝ}
    {reg : CylinderRegion} (hU_sub_strip : openBox T ⊆ reg.strip)
    {f : PlaneCoord → ι → ℝ} {c : ι → ℝ} {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hsob_U : IsChartSobolevVec (openBox T) k 2 f)
    (hH : HasCovJet reg.strip 0 k (fun y => f y - c) H) :
    IntegrableOn (fun y => jE k H y) (stripBox T) volume :=
  Integrable.mono_measure (integrableOn_openBox hU_sub_strip hsob_U hH) (measure_stripBox_le_openBox T)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source
