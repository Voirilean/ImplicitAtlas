import ImplicitAtlas.Specs.Full.EL.FloerGluingNaturalitySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open.Closeness

/-!
# `FloerTransportPreservesClass` (Pardon §C.13.2, §C.13.5)

Any `FloerTransport m m'` is backed by a `FloerDataFamily` whose underlying family of
Floer cylinder maps `s ↦ (F.stage s).map` is continuous for the `FloerBasic` topology
at the uniform positive lower weight `F.minWeight`.

Lowering the weight of each stage `F.stage s` to `F.minWeight` and applying the uniform
closeness theorem `Trivialization.Open.unif` yields that for every open neighbourhood `W`
of the diagonal in `T.M × T.M`, `(F.stage s).map.compactify` is uniformly `W`-close to
`(F.stage s₀).map.compactify` for `s` near `s₀`. Combined with the continuity of
`FloerCylinderMap.compactify` and the normality (compactness + Hausdorff) of `T.M`, this
gives joint continuity of `(s, x, t) ↦ (F.stage s).map.compactify (t, 2x - 1)` and hence a
relative homotopy `FloerRelativeHomotopy m.stage.map m'.stage.map`.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.RelClass

open Filter Topology Set MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
open scoped ENNReal

section WeightLower

private theorem measurableSet_endPeriod (N : ℝ) : MeasurableSet (endPeriod N) := by
  have h0 : Measurable fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h1 : Measurable fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  change MeasurableSet {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ N ≤ y 1}
  exact (measurableSet_le measurable_const h0).inter
    ((measurableSet_lt h0 measurable_const).inter (measurableSet_le measurable_const h1))

private theorem floerTailBound_mono_weight {n k : ℕ} {δ₁ δ₂ N : ℝ}
    (hN : 0 ≤ N) (hδ : δ₁ ≤ δ₂) {f : PlaneCoord → Fin n → ℝ} {B : ℝ≥0∞}
    (hf : FloerTailBound k δ₂ N f B) :
    FloerTailBound k δ₁ N f B := by
  obtain ⟨G, hG, hlt⟩ := hf
  refine ⟨G, hG, lt_of_le_of_lt ?_ hlt⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
  refine MeasureTheory.lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_endPeriod N)] with y hy
  have hy1 : 0 ≤ y 1 := hN.trans hy.2.2
  refine ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  nlinarith

private theorem weighted_mono_weight {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) {u : FloerCylinderMap T p q} (hu : u.weighted k δ₂) :
    u.weighted k δ₁ := by
  refine ⟨hu.1, fun b => ?_⟩
  obtain ⟨A, N, hN, hin, htail⟩ := hu.2 b
  exact ⟨A, N, hN, hin, floerTailBound_mono_weight hN hδ htail⟩

private def stageLowerWeight {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ₁ δ₂ : ℝ} {R : ℕ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) (S : FloerStage T p q k δ₂ R) :
    FloerStage T p q k δ₁ R where
  path := S.path
  small := S.path.shrink S.small hδ₁ hδ
  map := S.map
  weighted := weighted_mono_weight hδ S.weighted
  left := S.left
  right := S.right

end WeightLower

section Continuity

private theorem compactify_uniform_close {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m.W ≃L[ℝ] W} {exit : m.Y ≃L[ℝ] Y}
    {entry' : m'.W ≃L[ℝ] W} {exit' : m'.Y ≃L[ℝ] Y}
    {P : unitInterval → (W →L[ℝ] Y)}
    (F : FloerDataFamily m m' W Y entry exit entry' exit' P)
    (s₀ : unitInterval) (U : Set (T.M × T.M)) (hU : IsOpen U) (hdiag : ∀ x : T.M, (x, x) ∈ U) :
    ∀ᶠ s in 𝓝 s₀, ∀ z : FloerTime × ℝ,
      ((F.stage s₀).map.compactify z, (F.stage s).map.compactify z) ∈ U := by
  let S₀ : FloerStage T p q k F.minWeight F.R :=
    stageLowerWeight F.minWeight_pos (F.minWeight_le s₀) (F.stage s₀)
  have hunif := unif S₀ U hU hdiag
  letI : TopologicalSpace (FloerPair T p q) := tau T p q k F.minWeight
  have hcont : ContinuousAt (fun s => (F.stage s).view) s₀ := F.continuous_data.continuousAt
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ (b : Bool) (y : PlaneCoord),
      (S₀.map.outward b y, (F.stage s).map.outward b y) ∈ U :=
    hcont.eventually hunif
  filter_upwards [hev] with s hs z
  rcases z with ⟨t, ρ⟩
  by_cases hneg : ρ ≤ -1
  · simp only [FloerCylinderMap.compactify, hneg, if_true]
    exact hdiag (q.loop t)
  · by_cases hpos : 1 ≤ ρ
    · simp only [FloerCylinderMap.compactify, hneg, hpos, if_false, if_true]
      exact hdiag (p.loop t)
    · simp only [FloerCylinderMap.compactify, hneg, hpos, if_false]
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
      let y : PlaneCoord := !₂[r, ρ / (1 - ρ ^ 2)]
      have hy0 : (y 0 : FloerTime) = (r : FloerTime) := by simp [y]
      have hy1 : y 1 = ρ / (1 - ρ ^ 2) := by simp [y]
      have h := hs true y
      simpa only [S₀, stageLowerWeight, FloerCylinderMap.outward, if_true, hy0, hy1] using h

private theorem continuous_compactify_family {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m.W ≃L[ℝ] W} {exit : m.Y ≃L[ℝ] Y}
    {entry' : m'.W ≃L[ℝ] W} {exit' : m'.Y ≃L[ℝ] Y}
    {P : unitInterval → (W →L[ℝ] Y)}
    (F : FloerDataFamily m m' W Y entry exit entry' exit' P) :
    Continuous (fun z : (unitInterval × unitInterval) × FloerTime =>
      (F.stage z.1.1).map.compactify (z.2, 2 * (z.1.2 : ℝ) - 1)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨s₀, x₀⟩, t₀⟩
  rw [ContinuousAt, (nhds_basis_opens _).tendsto_right_iff]
  rintro N ⟨hm₀, hNopen⟩
  obtain ⟨K, hK, hKc, hKN⟩ := exists_mem_nhds_isClosed_subset (hNopen.mem_nhds hm₀)
  let U : Set (T.M × T.M) := (N ×ˢ N) ∪ (Kᶜ ×ˢ Set.univ)
  have hUopen : IsOpen U := (hNopen.prod hNopen).union (hKc.isOpen_compl.prod isOpen_univ)
  have hUdiag : ∀ x : T.M, (x, x) ∈ U := fun x => by
    by_cases hx : x ∈ N
    · exact Or.inl ⟨hx, hx⟩
    · exact Or.inr ⟨fun hxK => hx (hKN hxK), trivial⟩
  have hproj : Continuous (fun z : (unitInterval × unitInterval) × FloerTime => z.1.1) :=
    continuous_fst.comp continuous_fst
  have h1 : ∀ᶠ z : (unitInterval × unitInterval) × FloerTime in 𝓝 ((s₀, x₀), t₀),
      ∀ w : FloerTime × ℝ,
        ((F.stage s₀).map.compactify w, (F.stage z.1.1).map.compactify w) ∈ U :=
    (hproj.tendsto ((s₀, x₀), t₀)).eventually (compactify_uniform_close F s₀ U hUopen hUdiag)
  have hslice : Continuous (fun z : (unitInterval × unitInterval) × FloerTime =>
      (F.stage s₀).map.compactify (z.2, 2 * (z.1.2 : ℝ) - 1)) :=
    (F.stage s₀).map.continuous_compactify.comp
      (continuous_snd.prod_mk
        ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub
          continuous_const))
  have h2 : ∀ᶠ z : (unitInterval × unitInterval) × FloerTime in 𝓝 ((s₀, x₀), t₀),
      (F.stage s₀).map.compactify (z.2, 2 * (z.1.2 : ℝ) - 1) ∈ K :=
    hslice.continuousAt.eventually hK
  filter_upwards [h1, h2] with z hz1 hz2
  rcases hz1 (z.2, 2 * (z.1.2 : ℝ) - 1) with ⟨_, hbN⟩ | ⟨haKc, _⟩
  · exact hbN
  · exact absurd hz2 haKc

end Continuity

/-- **C.13.5 (`FloerTransportPreservesClass`)**: any `FloerTransport m m'` preserves the
relative homotopy class `floerRelativeClass` of the underlying Floer cylinder maps. -/
theorem proved : FloerTransportPreservesClass := by
  intro T p q k δ m m' tr
  obtain ⟨F⟩ := tr.geometric
  rw [← F.map_zero, ← F.map_one, floerRelativeClass_eq_iff]
  let Hmap : C(unitInterval × unitInterval, C(FloerTime, T.M)) :=
    ContinuousMap.curry
      ⟨fun z : (unitInterval × unitInterval) × FloerTime =>
        (F.stage z.1.1).map.compactify (z.2, 2 * (z.1.2 : ℝ) - 1),
       continuous_compactify_family F⟩
  refine ⟨{
    toContinuousMap := Hmap
    map_zero_left := fun x => by
      ext t
      rfl
    map_one_left := fun x => by
      ext t
      rfl
    prop' := fun s x hx => by
      rcases hx with rfl | rfl
      · ext t
        change (F.stage s).map.compactify (t, 2 * (0 : ℝ) - 1) =
          (F.stage 0).map.compactify (t, 2 * (0 : ℝ) - 1)
        norm_num
      · ext t
        change (F.stage s).map.compactify (t, 2 * (1 : ℝ) - 1) =
          (F.stage 0).map.compactify (t, 2 * (1 : ℝ) - 1)
        norm_num
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.RelClass
end
