import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidual
import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness
import ImplicitAtlas.Impl.Full.AN.WeightedSobolev.Basic

/-!
# Uniqueness of Weak Jets, `CompactSq`, and `bubbleEnd` `HasPieceNormSq`

Establishes a.e. uniqueness of `chartWeakCovWord U 0 w` on open sets `U`, and
deduces that `CompactSq` and `bubbleEnd` `HasPieceNormSq` depend only on the
values of the function on `disk 2` and `PieceKind.bubbleEnd.region.strip`, respectively.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open Set MeasureTheory Filter
open scoped Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

private lemma locallyIntegrableOn_congr_ae {U : Set PlaneCoord} {f₁ f₂ : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f₁ U volume) (hff : f₁ =ᵐ[volume.restrict U] f₂) :
    LocallyIntegrableOn f₂ U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  refine ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
  exact (hint.mono_set Set.inter_subset_left).congr
    (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hff)

/-- Congruence of `chartWeakDeriv` in the left argument under a.e. equality on `U`. -/
lemma chartWeakDeriv_congr_left {U : Set PlaneCoord} {v : PlaneCoord}
    {f₁ f₂ g : PlaneCoord → ℝ} (hff : f₁ =ᵐ[volume.restrict U] f₂)
    (h : chartWeakDeriv U v f₁ g) : chartWeakDeriv U v f₂ g := by
  refine ⟨locallyIntegrableOn_congr_ae h.1 hff, h.2.1, fun φ hφ => ?_⟩
  rw [← h.2.2 φ hφ]
  refine integral_congr_ae ?_
  filter_upwards [hff] with x hx
  rw [hx]

/-- Congruence of `chartWeakDeriv` in the right argument under a.e. equality on `U`. -/
lemma chartWeakDeriv_congr_right {U : Set PlaneCoord} {v : PlaneCoord}
    {f g₁ g₂ : PlaneCoord → ℝ} (hgg : g₁ =ᵐ[volume.restrict U] g₂)
    (h : chartWeakDeriv U v f g₁) : chartWeakDeriv U v f g₂ := by
  refine ⟨h.1, locallyIntegrableOn_congr_ae h.2.1 hgg, fun φ hφ => ?_⟩
  rw [h.2.2 φ hφ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hgg] with x hx
  rw [hx]

/-- Almost-everywhere uniqueness of `chartWeakCovWord` with zero connection on an open set. -/
lemma chartWeakCovWord_zero_ae_unique {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List (Fin 2)) {f₁ f₂ g₁ g₂ : PlaneCoord → ι → ℝ},
      f₁ =ᵐ[volume.restrict U] f₂ →
      chartWeakCovWord U 0 w f₁ g₁ →
      chartWeakCovWord U 0 w f₂ g₂ →
      g₁ =ᵐ[volume.restrict U] g₂
  | [], _, _, _, _, hff, h₁, h₂ => h₁.symm.trans (hff.trans h₂)
  | d :: w, _, _, g₁, g₂, hff, ⟨h₁, hw₁, hd₁⟩, ⟨h₂, hw₂, hd₂⟩ => by
    have hh : h₁ =ᵐ[volume.restrict U] h₂ := chartWeakCovWord_zero_ae_unique hU w hff hw₁ hw₂
    rcases hd₁ with ⟨k₁, hk₁, hg₁⟩
    rcases hd₂ with ⟨k₂, hk₂, hg₂⟩
    have hcomp : ∀ i : ι, (fun x => k₁ x i) =ᵐ[volume.restrict U] (fun x => k₂ x i) := by
      intro i
      have hhi : (fun x => h₁ x i) =ᵐ[volume.restrict U] (fun x => h₂ x i) := by
        filter_upwards [hh] with x hx; exact congrFun hx i
      exact chartWeakDeriv.ae_unique hU (hk₁ i) (chartWeakDeriv_congr_left hhi.symm (hk₂ i))
    have hk : k₁ =ᵐ[volume.restrict U] k₂ := by
      have hall : ∀ᵐ x ∂(volume.restrict U), ∀ i : ι, k₁ x i = k₂ x i :=
        ae_all_iff.mpr hcomp
      filter_upwards [hall] with x hx
      exact funext hx
    have hg₁' : g₁ =ᵐ[volume.restrict U] k₁ := by
      filter_upwards [hg₁] with x hx; simpa using hx
    have hg₂' : g₂ =ᵐ[volume.restrict U] k₂ := by
      filter_upwards [hg₂] with x hx; simpa using hx
    exact hg₁'.trans (hk.trans hg₂'.symm)

/-- Uniqueness of `CompactSq` when two functions agree on `disk 2`. -/
lemma compactSq_unique_of_eqOn {ι : Type} [Fintype ι] {k : ℕ}
    {f₁ f₂ : PlaneCoord → ι → ℝ} {r₁ r₂ : ℝ}
    (heq : EqOn f₁ f₂ (disk 2))
    (h₁ : CompactSq k f₁ r₁) (h₂ : CompactSq k f₂ r₂) : r₁ = r₂ := by
  rcases h₁.2 with ⟨J₁, hJ₁, hw₁⟩
  rcases h₂.2 with ⟨J₂, hJ₂, hw₂⟩
  have hopen : IsOpen (disk 2) := Metric.isOpen_ball
  have hf_ae : f₁ =ᵐ[volume.restrict (disk 2)] f₂ :=
    (ae_restrict_iff' hopen.measurableSet).mpr (Eventually.of_forall heq)
  have hsub : disk 1 ⊆ disk 2 := by
    intro z hz; simp only [disk, Metric.mem_ball] at hz ⊢; linarith
  have hJ_ae : ∀ w : List (Fin 2), w.length ≤ k →
      J₁ w =ᵐ[volume.restrict (disk 1)] J₂ w := fun w hw =>
    ae_restrict_of_ae_restrict_of_subset hsub
      (chartWeakCovWord_zero_ae_unique hopen w hf_ae (hJ₁ w hw) (hJ₂ w hw))
  have hf1_ae : f₁ =ᵐ[volume.restrict (disk 1)] f₂ :=
    ae_restrict_of_ae_restrict_of_subset hsub hf_ae
  have hall : ∀ᵐ x ∂(volume.restrict (disk 1)),
      f₁ x = f₂ x ∧ ∀ j ∈ Finset.range k, ∀ w : Fin (j + 1) → Fin 2,
        J₁ (List.ofFn w) x = J₂ (List.ofFn w) x := by
    refine hf1_ae.and ?_
    simp only [← Finset.mem_coe]
    rw [ae_ball_iff (Finset.countable_toSet _)]
    intro j hj
    rw [ae_all_iff]
    intro w
    have hlen : (List.ofFn w).length ≤ k := by
      rw [List.length_ofFn]; exact Finset.mem_range.mp (Finset.mem_coe.mp hj)
    exact hJ_ae (List.ofFn w) hlen
  rw [hw₁.2, hw₂.2]
  congr 1
  unfold weightedIntegral
  refine integral_congr_ae ?_
  filter_upwards [hall] with x ⟨hfx, hJx⟩
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  cases j with
  | zero => simp [pieceJets, hfx]
  | succ m =>
    have hm : m ∈ Finset.range k := by
      simp only [Finset.mem_range] at hj ⊢; omega
    simp only [pieceJets, covTensorNormSq]
    congr 2
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hJx m hm w]

/-- On a `CylinderRegion.positive 0` or `CylinderRegion.finite 0 (6*S)`,
`x 1 = c` has Lebesgue measure zero. -/
lemma volume_coord1_eq_zero (c : ℝ) : volume {x : PlaneCoord | x 1 = c} = 0 := by
  have hmp := EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
  have hpre : {x : PlaneCoord | x 1 = c} =
      (EuclideanSpace.measurableEquiv (Fin 2)) ⁻¹' {y : Fin 2 → ℝ | y 1 = c} := by
    ext x; rfl
  have hmeas_s : NullMeasurableSet {y : Fin 2 → ℝ | y 1 = c} volume :=
    (measurableSet_eq_fun (measurable_pi_apply (1 : Fin 2)) measurable_const).nullMeasurableSet
  rw [hpre, hmp.measure_preimage hmeas_s]
  have hsub : {y : Fin 2 → ℝ | y 1 = c} =
      Set.pi Set.univ (fun i : Fin 2 => if i = 1 then ({c} : Set ℝ) else Set.univ) := by
    ext y; simp [Fin.forall_fin_two]
  rw [hsub, volume_pi_pi]
  simp [Fin.prod_univ_two]

/-- On `PieceKind.bubbleEnd.region`, `period \ strip` has Lebesgue measure zero. -/
lemma bubbleEnd_period_ae_mem_strip :
    ∀ᵐ x ∂(volume.restrict (PieceKind.bubbleEnd.region.period)),
      x ∈ PieceKind.bubbleEnd.region.strip := by
  have hmeas : MeasurableSet (PieceKind.bubbleEnd.region.period) := by
    have h0 : Measurable (fun x : PlaneCoord => x 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).measurable
    have h1 : Measurable (fun x : PlaneCoord => x 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).measurable
    change MeasurableSet {x : PlaneCoord | 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1}
    exact (measurableSet_le measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter (measurableSet_le measurable_const h1))
  rw [ae_restrict_iff' hmeas]
  have hne : ∀ᵐ x : PlaneCoord ∂volume, x 1 ≠ 0 := by
    rw [ae_iff]; simpa using volume_coord1_eq_zero 0
  filter_upwards [hne] with x hx hmem
  exact lt_of_le_of_ne hmem.2.2 (Ne.symm hx)

/-- On `CylinderRegion.finite 0 (6*S)`, `period \ strip` has Lebesgue measure zero. -/
lemma bubbleNeck_period_ae_mem_strip (S : ℝ) :
    ∀ᵐ x ∂(volume.restrict ((CylinderRegion.finite 0 (6 * S)).period)),
      x ∈ (CylinderRegion.finite 0 (6 * S)).strip := by
  have hmeas : MeasurableSet ((CylinderRegion.finite 0 (6 * S)).period) := by
    have h0 : Measurable (fun x : PlaneCoord => x 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).measurable
    have h1 : Measurable (fun x : PlaneCoord => x 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).measurable
    change MeasurableSet {x : PlaneCoord | 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 6 * S}
    exact (measurableSet_le measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter
        ((measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)))
  rw [ae_restrict_iff' hmeas]
  have hne0 : ∀ᵐ x : PlaneCoord ∂volume, x 1 ≠ 0 := by
    rw [ae_iff]; simpa using volume_coord1_eq_zero 0
  have hne6 : ∀ᵐ x : PlaneCoord ∂volume, x 1 ≠ 6 * S := by
    rw [ae_iff]; simpa using volume_coord1_eq_zero (6 * S)
  filter_upwards [hne0, hne6] with x hx0 hx6 hmem
  exact ⟨lt_of_le_of_ne hmem.2.2.1 (Ne.symm hx0), lt_of_le_of_ne hmem.2.2.2 hx6⟩

/-- Uniqueness of `HasPieceNormSq` on `bubbleEnd` when two functions agree on `strip`. -/
lemma hasPieceNormSq_bubbleEnd_unique_of_eqOn {ι : Type} [Fintype ι] {k : ℕ} {δ : ℝ}
    {c : ι → ℝ} {f₁ f₂ : PlaneCoord → ι → ℝ} {r₁ r₂ : ℝ}
    (heq : EqOn f₁ f₂ PieceKind.bubbleEnd.region.strip)
    (h₁ : HasPieceNormSq PieceKind.bubbleEnd.region 0 k δ c f₁ r₁)
    (h₂ : HasPieceNormSq PieceKind.bubbleEnd.region 0 k δ c f₂ r₂) : r₁ = r₂ := by
  rcases h₁ with ⟨J₁, hJ₁, hw₁⟩
  rcases h₂ with ⟨J₂, hJ₂, hw₂⟩
  have hopen : IsOpen PieceKind.bubbleEnd.region.strip :=
    PieceKind.bubbleEnd.region.isOpen_strip
  have hf_ae : f₁ =ᵐ[volume.restrict PieceKind.bubbleEnd.region.strip] f₂ :=
    (ae_restrict_iff' hopen.measurableSet).mpr (Eventually.of_forall heq)
  have restrict_to_period : ∀ {P : PlaneCoord → Prop},
      (∀ᵐ x ∂(volume.restrict PieceKind.bubbleEnd.region.strip), P x) →
      (∀ᵐ x ∂(volume.restrict PieceKind.bubbleEnd.region.period), P x) := by
    intro P hP
    rw [ae_restrict_iff' hopen.measurableSet] at hP
    have hP' : ∀ᵐ x ∂(volume.restrict PieceKind.bubbleEnd.region.period),
        x ∈ PieceKind.bubbleEnd.region.strip → P x := ae_restrict_of_ae hP
    filter_upwards [bubbleEnd_period_ae_mem_strip, hP'] with x hx hpx using hpx hx
  have hall : ∀ᵐ x ∂(volume.restrict PieceKind.bubbleEnd.region.period),
      f₁ x = f₂ x ∧ ∀ j ∈ Finset.range k, ∀ w : Fin (j + 1) → Fin 2,
        J₁ (List.ofFn w) x = J₂ (List.ofFn w) x := by
    refine (restrict_to_period hf_ae).and ?_
    simp only [← Finset.mem_coe]
    rw [ae_ball_iff (Finset.countable_toSet _)]
    intro j hj
    rw [ae_all_iff]
    intro w
    have hlen : (List.ofFn w).length ≤ k := by
      rw [List.length_ofFn]; exact Finset.mem_range.mp (Finset.mem_coe.mp hj)
    exact restrict_to_period
      (chartWeakCovWord_zero_ae_unique hopen (List.ofFn w) hf_ae (hJ₁ _ hlen) (hJ₂ _ hlen))
  rw [hw₁.2, hw₂.2]
  congr 1
  unfold weightedIntegral
  refine integral_congr_ae ?_
  filter_upwards [hall] with x ⟨hfx, hJx⟩
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  cases j with
  | zero => simp [pieceJets, hfx]
  | succ m =>
    have hm : m ∈ Finset.range k := by
      simp only [Finset.mem_range] at hj ⊢; omega
    simp only [pieceJets, covTensorNormSq]
    congr 2
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hJx m hm w]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
