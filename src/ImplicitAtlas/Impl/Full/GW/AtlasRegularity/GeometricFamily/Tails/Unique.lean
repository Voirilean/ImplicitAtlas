import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Disk
import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness

/-!
# The source norm is determined by the field

`SourceSq` asks for some weak jets and then records the weighted integrals.  Weak derivatives are
unique almost everywhere, so the recorded number does not depend on the chosen jets.
-/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

section WeakJets

variable {ι : Type*} [Fintype ι]

theorem locInt_congr {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (h : LocallyIntegrableOn f U volume) (he : f =ᵐ[volume.restrict U] f') :
    LocallyIntegrableOn f' U volume := by
  intro x hx
  obtain ⟨t, ht, hi⟩ := h x hx
  refine ⟨t ∩ U, inter_mem ht self_mem_nhdsWithin, ?_⟩
  exact Integrable.congr (hi.mono_set inter_subset_left)
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right he)

theorem weakDeriv_congr_left {U : Set PlaneCoord} {v : PlaneCoord} {f f' g : PlaneCoord → ℝ}
    (h : chartWeakDeriv U v f g) (he : f =ᵐ[volume.restrict U] f') : chartWeakDeriv U v f' g := by
  refine ⟨locInt_congr h.1 he, h.2.1, fun φ hφ => ?_⟩
  rw [← h.2.2 φ hφ]
  refine integral_congr_ae (he.mono fun x hx => ?_)
  show f' x * _ = f x * _
  rw [hx]

theorem covDeriv_ae_unique {U : Set PlaneCoord} (hU : IsOpen U) {d : Fin 2}
    {f f' g g' : PlaneCoord → ι → ℝ} (he : f =ᵐ[volume.restrict U] f')
    (h : chartWeakCovDeriv U (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) d f g)
    (h' : chartWeakCovDeriv U (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) d f' g') :
    g =ᵐ[volume.restrict U] g' := by
  obtain ⟨k, hk, hg⟩ := h
  obtain ⟨k', hk', hg'⟩ := h'
  have hkk : ∀ᵐ x ∂(volume.restrict U), ∀ i, k x i = k' x i := by
    rw [ae_all_iff]
    intro i
    have h1 := weakDeriv_congr_left (hk i) (he.mono fun x hx => congrFun hx i)
    exact chartWeakDeriv.ae_unique hU h1 (hk' i)
  filter_upwards [hg, hg', hkk] with x h1 h2 h3
  rw [h1, h2]
  show k x + Matrix.mulVec 0 (f x) = k' x + Matrix.mulVec 0 (f' x)
  rw [Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, add_zero]
  exact funext h3

theorem covWord_ae_unique {U : Set PlaneCoord} (hU : IsOpen U) (w : List (Fin 2)) :
    ∀ {f g g' : PlaneCoord → ι → ℝ},
      chartWeakCovWord U (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) w f g →
      chartWeakCovWord U (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) w f g' →
      g =ᵐ[volume.restrict U] g' := by
  induction w with
  | nil =>
    intro f g g' h h'
    exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm h) h'
  | cons d w ih =>
    intro f g g' h h'
    obtain ⟨k, hk, hg⟩ := h
    obtain ⟨k', hk', hg'⟩ := h'
    exact covDeriv_ae_unique hU (ih hk hk') hg hg'

theorem jets_sum_ae {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {c : ι → ℝ}
    {f : PlaneCoord → ι → ℝ} {G G' : List (Fin 2) → PlaneCoord → ι → ℝ}
    (h : HasCovJet U (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) k f G)
    (h' : HasCovJet U (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) k f G') :
    ∀ᵐ y ∂(volume.restrict U), (∑ j ∈ Finset.range (k+1), (pieceJets c f G y j)^2) =
      ∑ j ∈ Finset.range (k+1), (pieceJets c f G' y j)^2 := by
  have hw : ∀ᵐ y ∂(volume.restrict U), ∀ j ∈ Finset.range (k+1), ∀ w : Fin j → Fin 2,
      G (List.ofFn w) y = G' (List.ofFn w) y := by
    rw [eventually_all_finset]
    intro j hj
    rw [ae_all_iff]
    intro w
    have hl : (List.ofFn w).length ≤ k := by
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    exact covWord_ae_unique hU _ (h _ hl) (h' _ hl)
  filter_upwards [hw] with y hy
  refine Finset.sum_congr rfl fun j hj => ?_
  cases j with
  | zero => rfl
  | succ j =>
    have e : covTensorNormSq G (j+1) y = covTensorNormSq G' (j+1) y :=
      Finset.sum_congr rfl fun w _ => congrArg frameNormSq (hy (j+1) hj w)
    show (Real.sqrt (covTensorNormSq G (j+1) y))^2 = (Real.sqrt (covTensorNormSq G' (j+1) y))^2
    rw [e]

theorem weighted_value_unique {U A : Set PlaneCoord} (hA : ∀ {P : PlaneCoord → Prop},
      (∀ᵐ y ∂(volume.restrict U), P y) → ∀ᵐ y ∂(volume.restrict A), P y)
    (hU : IsOpen U) {k : ℕ} {δ cSq v v' : ℝ} {d : PlaneCoord → ℝ} {c : ι → ℝ}
    {f : PlaneCoord → ι → ℝ} {G G' : List (Fin 2) → PlaneCoord → ι → ℝ}
    (h : HasCovJet U (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) k f G)
    (h' : HasCovJet U (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) k f G')
    (hv : HasWeightedNormSq (volume.restrict A) k δ d cSq (pieceJets c f G) v)
    (hv' : HasWeightedNormSq (volume.restrict A) k δ d cSq (pieceJets c f G') v') : v = v' := by
  rw [hv.2, hv'.2]
  refine congrArg (cSq + ·) (integral_congr_ae ?_)
  filter_upwards [hA (jets_sum_ae (c := c) hU h h')] with y hy
  show _ * _ = _ * _
  rw [hy]

end WeakJets

theorem volume_line (c : ℝ) : volume {y : PlaneCoord | y 1 = c} = 0 := by
  obtain ⟨L, hL⟩ : ∃ L : Submodule ℝ PlaneCoord,
      L = LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap := ⟨_, rfl⟩
  have hm : ∀ y : PlaneCoord, y ∈ L ↔ y 1 = 0 := by
    intro y
    rw [hL, LinearMap.mem_ker]
    rfl
  have h1 : (planeDir 1 : PlaneCoord) 1 = 1 := by
    simp [planeDir]
  have hne : L ≠ ⊤ := by
    intro h
    have h2 := (hm (planeDir 1)).1 (by rw [h]; exact Submodule.mem_top)
    rw [h1] at h2
    exact one_ne_zero h2
  have h0 := Measure.addHaar_submodule (volume : Measure PlaneCoord) L hne
  have e : {y : PlaneCoord | y 1 = c} =
      (fun y => y + (-(c • planeDir 1))) ⁻¹' (L : Set PlaneCoord) := by
    ext y
    have h2 : (y + (-(c • planeDir 1)) : PlaneCoord) 1 = y 1 - c := by
      show y 1 + -(c * (planeDir 1 : PlaneCoord) 1) = y 1 - c
      rw [h1, mul_one, ← sub_eq_add_neg]
    show y 1 = c ↔ y + (-(c • planeDir 1)) ∈ L
    rw [hm, h2, sub_eq_zero]
  rw [e, measure_preimage_add_right]
  exact h0

theorem isOpen_regionStrip (r : CylinderRegion) : IsOpen r.strip := by
  have hc : Continuous fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  cases r with
  | positive a => exact isOpen_lt continuous_const hc
  | negative b => exact isOpen_lt hc continuous_const
  | finite a b => exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- One period of a region lies in its open strip up to the two bounding lines. -/
theorem ae_period_of_strip (r : CylinderRegion) {P : PlaneCoord → Prop}
    (h : ∀ᵐ y ∂(volume.restrict r.strip), P y) : ∀ᵐ y ∂(volume.restrict r.period), P y := by
  have h' := (ae_restrict_iff' (isOpen_regionStrip r).measurableSet).1 h
  have hline : ∀ c : ℝ, ∀ᵐ y : PlaneCoord, y 1 ≠ c := fun c => by
    rw [ae_iff]
    simpa using volume_line c
  have hm : MeasurableSet r.period := by
    have h0 : Measurable fun y : PlaneCoord => y 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
    have h1 : Measurable fun y : PlaneCoord => y 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
    cases r with
    | positive a =>
      exact (measurableSet_le measurable_const h0).inter
        ((measurableSet_lt h0 measurable_const).inter (measurableSet_le measurable_const h1))
    | negative b =>
      exact (measurableSet_le measurable_const h0).inter
        ((measurableSet_lt h0 measurable_const).inter (measurableSet_le h1 measurable_const))
    | finite a b =>
      exact (measurableSet_le measurable_const h0).inter
        ((measurableSet_lt h0 measurable_const).inter
          ((measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)))
  rw [ae_restrict_iff' hm]
  cases r with
  | positive a =>
    filter_upwards [h', hline a] with y hy hne hp
    exact hy (lt_of_le_of_ne hp.2.2 (Ne.symm hne))
  | negative b =>
    filter_upwards [h', hline b] with y hy hne hp
    exact hy (lt_of_le_of_ne hp.2.2 hne)
  | finite a b =>
    filter_upwards [h', hline a, hline b] with y hy hna hnb hp
    exact hy ⟨lt_of_le_of_ne hp.2.2.1 (Ne.symm hna), lt_of_le_of_ne hp.2.2.2 hnb⟩

theorem pieceNorm_unique {ι : Type*} [Fintype ι] {r : CylinderRegion} {k : ℕ} {δ v v' : ℝ}
    {c : ι → ℝ} {f : PlaneCoord → ι → ℝ}
    (h : HasPieceNormSq r (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) k δ c f v)
    (h' : HasPieceNormSq r (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) k δ c f v') : v = v' := by
  obtain ⟨G, hG, hv⟩ := h
  obtain ⟨G', hG', hv'⟩ := h'
  exact weighted_value_unique (ae_period_of_strip r) (isOpen_regionStrip r) hG hG' hv hv'

theorem compactSq_unique {ι : Type} [Fintype ι] {k : ℕ} {f : PlaneCoord → ι → ℝ} {v v' : ℝ}
    (h : CompactSq k f v) (h' : CompactSq k f v') : v = v' := by
  obtain ⟨-, G, hG, hv⟩ := h
  obtain ⟨-, G', hG', hv'⟩ := h'
  exact weighted_value_unique (U := disk 2) (A := disk 1)
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball one_le_two)) isOpen_ball
    hG hG' hv hv'

theorem cylSq_unique {ι : Type} [Fintype ι] {k : ℕ} {δ : ℝ} {a : ℂ}
    {f : Bool → PlaneCoord → ι → ℝ} {c : ι → ℝ} {v v' : ℝ}
    (h : CylSq true k δ a f c v) (h' : CylSq true k δ a f c v') : v = v' := by
  unfold CylSq at h h'
  dsimp only at h h'
  by_cases ha : a = 0
  · rw [if_pos ha] at h h'
    obtain ⟨x, y, hx, hy, hr⟩ := h
    obtain ⟨x', y', hx', hy', hr'⟩ := h'
    rw [hr, hr', pieceNorm_unique hx.2.2.2 hx'.2.2.2, pieceNorm_unique hy.2.2.2 hy'.2.2.2]
  · rw [if_neg ha] at h h'
    obtain ⟨e, he⟩ := h
    obtain ⟨e', he'⟩ := h'
    have h1 : e = e' := by
      have i1 := he.2.2.1
      have i2 := he'.2.2.1
      simp only [if_true] at i1 i2
      rw [i1.2.2, i2.2.2]
    subst h1
    exact pieceNorm_unique he.2.2.2 he'.2.2.2

theorem sourceSq_unique {I : Context} {g : G I} {p : g.D.P} {w : g.Field p} {e : g.D.S.E}
    {r r' : ℝ} (h : g.SourceSq p w e r) (h' : g.SourceSq p w e r') : r = r' := by
  obtain ⟨-, a, b, ha, hb, hr⟩ := h
  obtain ⟨-, a', b', ha', hb', hr'⟩ := h'
  have h1 : a = a' := funext fun i => compactSq_unique (ha i) (ha' i)
  have h2 : b = b' := funext fun j => cylSq_unique (hb j) (hb' j)
  rw [hr, hr', h1, h2]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
