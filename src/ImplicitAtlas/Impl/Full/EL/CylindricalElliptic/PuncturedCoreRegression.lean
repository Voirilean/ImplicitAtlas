import Mathlib
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.Conjugation
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.Spectrum
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.Witnesses
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular.Basic

/-!
# Punctured-core / collar-annulus geometry regressions for `CylindricalElliptic`

Verification and regression suite for maintenance card `FIX_ELL_CYL_PUNCTURED_CORE`
(Pardon, arXiv:1309.2370v6, Lemma B.5.2 pp. 145–146, Section C.4; Lockhart–McOwen [LM85]).

## Contents

1. **Structural consequences of the repaired contract**:
   * `CylindricalEnd.ValidCollarGluing.nonempty_collar`, `nonempty_excised`,
     `disjoint_excised_collar`: every valid end has a nonempty full-period collar and a nonempty
     excised inner disc disjoint from the collar annulus.
   * `CylindricalEllipticData.Admissible.change_collar_mem_puncturedTarget`: every collar maps
     into the punctured chart target (disjoint from all excised discs).
   * `CylindricalEllipticData.Admissible.isOpen_puncturedTarget`, `isOpen_puncturedCore`,
     `isOpen_puncturedOverlap`, `puncturedCore_cover`: the punctured core subsets are open and
     cover `D.coreSurf`.
   * Endless reduction (`IsEmpty D.E`): `puncturedCore`, `puncturedTarget`, `puncturedOverlap`,
     and `puncturedSobolevNorm` coincide with the ordinary compact surface definitions.
2. **Negative regressions (pathologies excluded)**:
   * `not_admissible_of_empty_collar`: excludes detached empty-collar ends (refuting the old
     `42e6d544…` / `443338b9…` counterexamples).
   * `not_admissible_of_empty_excised`: excludes keeping the unpunctured closed surface disc.
   * `not_admissible_of_collar_meets_excised`: excludes wrong-orientation / overlapping collars.
   * `not_admissible_of_overlapping_ends`: excludes duplicate or colliding ends.
   * `not_validCollarGluing_of_const_change`: excludes degenerate / non-quotient collar maps.
3. **Positive regressions (concrete valid geometries)**:
   * `torusEndlessData_admissible`: compact closed 2-torus `T² = (ℝ/ℤ)²` with `E = Empty`
     satisfies `Admissible 6 (1/2) (1/2)`.
   * `puncturedTorusData_admissible`: 1-punctured 2-torus with one genuine full period-one
     cylindrical bubble end and excised closed disc satisfies `Admissible 6 (1/2) (1/2)`.
   * `twoEndPuncturedTorusData_admissible`: 2-punctured 2-torus with two pairwise disjoint
     full period-one cylindrical bubble ends satisfies `Admissible 6 (1/2) (1/2)`.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff RealInnerProductSpace

/-! ### 1. Structural consequences of the repaired punctured-core contract -/

section Structural

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Helper point on a cylinder region at given longitudinal distance `d`. -/
def pointAtDist (dir : EndDirection) (N d : ℝ) : PlaneCoord :=
  match dir with
  | .positive => !₂[0, N + d]
  | .negative => !₂[0, N - d]

theorem distance_pointAtDist (dir : EndDirection) (N d : ℝ) :
    (dir.region N).distance (pointAtDist dir N d) = d := by
  cases dir <;> simp [EndDirection.region, CylinderRegion.distance, pointAtDist]

theorem CylindricalEnd.ValidCollarGluing.nonempty_collar {Surf A : Type} {S : ChartSystem Surf A}
    {e : CylindricalEnd ι S} (h : e.ValidCollarGluing) : e.collar.Nonempty := by
  obtain ⟨w, ε, hw, -, -, hcol, -⟩ := h
  refine ⟨pointAtDist e.direction e.start (w / 2), ?_⟩
  rw [hcol]
  show 0 < e.region.distance (pointAtDist e.direction e.start (w / 2)) ∧
    e.region.distance (pointAtDist e.direction e.start (w / 2)) < w
  rw [CylindricalEnd.region, distance_pointAtDist]
  constructor <;> linarith

theorem CylindricalEnd.ValidCollarGluing.nonempty_excised {Surf A : Type} {S : ChartSystem Surf A}
    {e : CylindricalEnd ι S} (h : e.ValidCollarGluing) : e.excised.Nonempty := by
  obtain ⟨w, ε, hw, hε, -, -, -, -, -, -, -, -, -, -, -, -, hsep, -⟩ := h
  let y := pointAtDist e.direction e.start w
  have hy : y ∈ e.region.extCollarStrip w ε := by
    show -ε < e.region.distance y ∧ e.region.distance y < w + ε
    rw [CylindricalEnd.region, distance_pointAtDist]
    constructor <;> linarith
  refine ⟨e.change y, (hsep y hy).2 ?_⟩
  rw [CylindricalEnd.region, distance_pointAtDist]

theorem CylindricalEnd.ValidCollarGluing.disjoint_excised_collar {Surf A : Type}
    {S : ChartSystem Surf A} {e : CylindricalEnd ι S} (h : e.ValidCollarGluing) :
    Disjoint e.excised (e.change '' e.collar) := by
  obtain ⟨w, ε, _, hε, -, hcol, -, -, -, -, -, -, -, -, -, -, hsep, -⟩ := h
  rw [Set.disjoint_left]
  rintro z hz ⟨y, hy, rfl⟩
  rw [hcol] at hy
  have hyext : y ∈ e.region.extCollarStrip w ε :=
    e.region.collarStrip_subset_extCollarStrip hε hy
  have hle : w ≤ e.region.distance y := (hsep y hyext).1 hz
  exact not_lt_of_ge hle hy.2

theorem CylindricalEllipticData.isOpen_puncturedTarget_of_separated
    (D : CylindricalEllipticData ι) (hsep : D.S.IsSeparatedAtlas) (a : D.A) :
    IsOpen (D.puncturedTarget a) := by
  have hopenT : IsOpen (D.S.chart a).target := D.S.isOpen_target a
  have hsub : D.puncturedTarget a ⊆ (D.S.chart a).target := fun _ hy => hy.1
  have himgA : ((↑) : (D.S.chart a).target → PlaneCoord) ''
      (((↑) : (D.S.chart a).target → PlaneCoord) ⁻¹' D.puncturedTarget a) =
      D.puncturedTarget a := by
    rw [Set.image_preimage_eq_iff]
    simpa [Subtype.range_coe] using hsub
  rw [← himgA]
  apply hopenT.isOpenMap_subtype_val
  have hcomp : (((↑) : (D.S.chart a).target → PlaneCoord) ⁻¹' D.puncturedTarget a)ᶜ =
      ⋃ e : D.E, {p : (D.S.chart a).target |
        (D.S.chart a).symm p.1 ∈ (D.endData e).excisedSurf} := by
    ext p
    simp [CylindricalEllipticData.puncturedTarget, CylindricalEllipticData.excisedSurf, p.2]
  rw [← isClosed_compl_iff, hcomp]
  apply isClosed_iUnion_of_finite
  intro e
  let b := (D.endData e).chartIdx
  let K : Set (D.S.chart b).target :=
    ((↑) : (D.S.chart b).target → PlaneCoord) ⁻¹' (D.endData e).excised
  have hKcomp : IsCompact K := by
    have himg : ((↑) : (D.S.chart b).target → PlaneCoord) '' K = (D.endData e).excised := by
      rw [Set.image_preimage_eq_iff]
      simpa [Subtype.range_coe] using (D.endData e).excised_sub
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
      (by rw [himg]; exact (D.endData e).isCompact_excised)
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
  let G : Set ((D.S.chart a).target × K) :=
    {pq | (D.S.chart a).symm pq.1.1 = (D.S.chart b).symm pq.2.1.1}
  have hGclosed : IsClosed G := by
    have hcont : Continuous (fun pq : (D.S.chart a).target × K => (pq.1, pq.2.1)) :=
      continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd)
    exact (hsep a b).preimage hcont
  have hproj : Prod.fst '' G =
      {p : (D.S.chart a).target | (D.S.chart a).symm p.1 ∈ (D.endData e).excisedSurf} := by
    ext p
    constructor
    · rintro ⟨⟨p', ⟨q, hqK⟩⟩, hpq, rfl⟩
      exact ⟨q.1, hqK, hpq.symm⟩
    · rintro ⟨z, hz, hzeq⟩
      exact ⟨⟨p, ⟨⟨z, (D.endData e).excised_sub hz⟩, hz⟩⟩, hzeq.symm, rfl⟩
  rw [← hproj]
  exact isClosedMap_fst_of_compactSpace G hGclosed

theorem CylindricalEllipticData.Admissible.isOpen_puncturedTarget
    {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (h : D.Admissible k δb δm)
    (a : D.A) : IsOpen (D.puncturedTarget a) :=
  D.isOpen_puncturedTarget_of_separated h.separatedAtlas a

theorem CylindricalEllipticData.Admissible.isOpen_puncturedCore
    {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (h : D.Admissible k δb δm)
    (a : D.A) : IsOpen (D.puncturedCore a) := by
  have heq : D.puncturedCore a = D.S.core a ∩ D.puncturedTarget a := by
    ext y
    exact ⟨fun hy => ⟨hy.1, (subset_closure.trans (D.S.relCompact_core a).2) hy.1, hy.2⟩,
      fun hy => ⟨hy.1, hy.2.2⟩⟩
  rw [heq]
  exact (D.S.isOpen_core a).inter (h.isOpen_puncturedTarget a)

theorem CylindricalEllipticData.Admissible.isOpen_puncturedOverlap
    {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (h : D.Admissible k δb δm)
    (a b : D.A) : IsOpen (D.puncturedOverlap a b) := by
  have heq : D.puncturedOverlap a b = D.S.overlap a b ∩ D.puncturedTarget a := by
    ext y
    exact ⟨fun hy => ⟨hy.1, hy.1.1, hy.2⟩, fun hy => ⟨hy.1, hy.2.2⟩⟩
  rw [heq]
  exact (h.openOverlaps a b).inter (h.isOpen_puncturedTarget a)

theorem CylindricalEllipticData.change_collar_mem_puncturedTarget_of_gluing
    {D : CylindricalEllipticData ι}
    (hglue : ∀ e, (D.endData e).ValidCollarGluing)
    (hdisj : Pairwise fun e₁ e₂ =>
      Disjoint (D.endData e₁).filledDiscSurf (D.endData e₂).filledDiscSurf)
    (e : D.E) {y : PlaneCoord} (hy : y ∈ (D.endData e).collar) :
    (D.endData e).change y ∈ D.puncturedTarget (D.endData e).chartIdx := by
  refine ⟨(D.endData e).change_mem y hy, ?_⟩
  intro hex
  rw [CylindricalEllipticData.excisedSurf, Set.mem_iUnion] at hex
  obtain ⟨e', z, hz, hzeq⟩ := hex
  by_cases hee : e' = e
  · rcases hee with rfl
    have hch := (D.endData e').change_mem y hy
    have hzs := (D.endData e').excised_sub hz
    have hEq : z = (D.endData e').change y := by
      have := congrArg (D.S.chart (D.endData e').chartIdx) hzeq
      rwa [(D.S.chart (D.endData e').chartIdx).right_inv hzs,
        (D.S.chart (D.endData e').chartIdx).right_inv hch] at this
    exact Set.disjoint_left.mp (hglue e').disjoint_excised_collar
      (hEq ▸ hz) ⟨y, hy, rfl⟩
  · have hmem1 : (D.S.chart (D.endData e).chartIdx).symm ((D.endData e).change y) ∈
        (D.endData e).filledDiscSurf :=
      ⟨(D.endData e).change y, Or.inr ⟨y, hy, rfl⟩, rfl⟩
    have hmem2 : (D.S.chart (D.endData e).chartIdx).symm ((D.endData e).change y) ∈
        (D.endData e').filledDiscSurf :=
      ⟨z, Or.inl hz, hzeq⟩
    exact Set.disjoint_left.mp (hdisj (Ne.symm hee)) hmem1 hmem2

theorem CylindricalEllipticData.Admissible.change_collar_mem_puncturedTarget
    {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (h : D.Admissible k δb δm)
    (e : D.E) {y : PlaneCoord} (hy : y ∈ (D.endData e).collar) :
    (D.endData e).change y ∈ D.puncturedTarget (D.endData e).chartIdx :=
  D.change_collar_mem_puncturedTarget_of_gluing (fun e' => (h.ends e').collar_gluing)
    h.ends_disjoint e hy

theorem CylindricalEllipticData.puncturedCore_cover (D : CylindricalEllipticData ι)
    {x : D.Surf} (hx : x ∈ D.coreSurf) :
    ∃ a : D.A, ∃ (_ : x ∈ (D.S.chart a).source), D.S.chart a x ∈ D.puncturedCore a := by
  obtain ⟨a, hxa, hcore⟩ := D.S.core_cover x
  refine ⟨a, hxa, hcore, ?_⟩
  rwa [(D.S.chart a).left_inv hxa]

section Endless

variable (D : CylindricalEllipticData ι) [IsEmpty D.E]

theorem excisedSurf_eq_empty : D.excisedSurf = ∅ := by
  simp [CylindricalEllipticData.excisedSurf]

theorem puncturedTarget_eq_of_isEmpty (a : D.A) : D.puncturedTarget a = (D.S.chart a).target := by
  simp [CylindricalEllipticData.puncturedTarget, excisedSurf_eq_empty]

theorem puncturedCore_eq_of_isEmpty (a : D.A) : D.puncturedCore a = D.S.core a := by
  simp [CylindricalEllipticData.puncturedCore, excisedSurf_eq_empty]

theorem puncturedOverlap_eq_of_isEmpty (a b : D.A) :
    D.puncturedOverlap a b = D.S.overlap a b := by
  simp [CylindricalEllipticData.puncturedOverlap, excisedSurf_eq_empty]

theorem puncturedSobolevNorm_eq_of_isEmpty (k : ℕ) (p : ℝ≥0∞) (s : SectionFamily D.A ι) :
    D.puncturedSobolevNorm k p s = sobolevNorm D.S k p s := by
  simp [CylindricalEllipticData.puncturedSobolevNorm, sobolevNorm, puncturedCore_eq_of_isEmpty]

end Endless

end Structural

/-! ### 2. Negative regressions: excluding the old counterexamples and pathologies -/

section NegativeRegressions

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Negative regression 1 (excludes old counterexamples `42e6d544…` and `443338b9…`)**:
any geometric datum containing an end with empty collar (`collar = ∅`) fails `Admissible`. -/
theorem not_admissible_of_empty_collar {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}
    (e : D.E) (hempty : (D.endData e).collar = ∅) : ¬ D.Admissible k δb δm := by
  intro h
  have hne := (h.ends e).collar_gluing.nonempty_collar
  rw [hempty] at hne
  exact Set.not_nonempty_empty hne

/-- **Negative regression 2 (excludes unpunctured closed-disc attachment)**:
any geometric datum containing an end with empty excised disc (`excised = ∅`) fails `Admissible`. -/
theorem not_admissible_of_empty_excised {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}
    (e : D.E) (hempty : (D.endData e).excised = ∅) : ¬ D.Admissible k δb δm := by
  intro h
  have hne := (h.ends e).collar_gluing.nonempty_excised
  rw [hempty] at hne
  exact Set.not_nonempty_empty hne

/-- **Negative regression 3 (excludes collar overlapping excised disc / reversed orientation)**:
if `e.change` sends a collar point into `e.excised`, the datum fails `Admissible`. -/
theorem not_admissible_of_collar_meets_excised {D : CylindricalEllipticData ι} {k : ℕ}
    {δb δm : ℝ} (e : D.E) {y : PlaneCoord} (hy : y ∈ (D.endData e).collar)
    (hx : (D.endData e).change y ∈ (D.endData e).excised) : ¬ D.Admissible k δb δm := by
  intro h
  exact Set.disjoint_left.mp (h.ends e).collar_gluing.disjoint_excised_collar hx ⟨y, hy, rfl⟩

/-- **Negative regression 4 (excludes duplicate / colliding ends)**:
if two distinct ends have overlapping filled discs on `Surf`, the datum fails `Admissible`. -/
theorem not_admissible_of_overlapping_ends {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}
    {e₁ e₂ : D.E} (hne : e₁ ≠ e₂)
    (hov : ((D.endData e₁).filledDiscSurf ∩ (D.endData e₂).filledDiscSurf).Nonempty) :
    ¬ D.Admissible k δb δm := by
  intro h
  obtain ⟨x, hx1, hx2⟩ := hov
  exact Set.disjoint_left.mp (h.ends_disjoint hne) hx1 hx2

/-- **Negative regression 5 (excludes degenerate / constant coordinate change on collar)**:
if `e.change` is constant on `e.collar`, it cannot satisfy `ValidCollarGluing`. -/
theorem not_validCollarGluing_of_const_change {Surf A : Type} {S : ChartSystem Surf A}
    {e : CylindricalEnd ι S} (c : PlaneCoord) (hconst : ∀ y ∈ e.collar, e.change y = c) :
    ¬ e.ValidCollarGluing := by
  intro h
  obtain ⟨w, ε, hw, hε, -, hcol, -, -, -, hquot, -⟩ := h
  let y₁ := pointAtDist e.direction e.start (w / 3)
  let y₂ := pointAtDist e.direction e.start (2 * w / 3)
  have hy₁ : y₁ ∈ e.collar := by
    rw [hcol]; show 0 < e.region.distance y₁ ∧ e.region.distance y₁ < w
    rw [CylindricalEnd.region, distance_pointAtDist]; constructor <;> linarith
  have hy₂ : y₂ ∈ e.collar := by
    rw [hcol]; show 0 < e.region.distance y₂ ∧ e.region.distance y₂ < w
    rw [CylindricalEnd.region, distance_pointAtDist]; constructor <;> linarith
  have heq : e.change y₁ = e.change y₂ := (hconst y₁ hy₁).trans (hconst y₂ hy₂).symm
  have hq := (hquot y₁ (e.region.collarStrip_subset_extCollarStrip hε (hcol ▸ hy₁))
    y₂ (e.region.collarStrip_subset_extCollarStrip hε (hcol ▸ hy₂))).mp heq
  obtain ⟨m, hm⟩ := hq
  have hd : e.region.distance y₁ = e.region.distance y₂ := by
    rw [hm, CylinderRegion.distance_add_period]
  rw [CylindricalEnd.region, distance_pointAtDist, distance_pointAtDist] at hd
  linarith

end NegativeRegressions

/-! ### 3. Concrete positive regressions: endless and ended punctured 2-torus models -/

namespace PuncturedCoreRegression

/-- Elementary coordinate bound `|z i| ≤ ‖z‖` on `PlaneCoord`. -/
private theorem abs_apply_le_norm (z : PlaneCoord) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  fin_cases i
  · calc |z 0| = Real.sqrt (|z 0| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ Real.sqrt (|z 0| ^ 2 + |z 1| ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg |z 1|])
  · calc |z 1| = Real.sqrt (|z 1| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ Real.sqrt (|z 0| ^ 2 + |z 1| ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg |z 0|])

/-- Two continuous functions on an open set `U ⊆ PlaneCoord` that agree a.e. on `U` agree
everywhere on `U`. -/
private theorem eqOn_of_ae_eq_restrict_of_continuousOn {α : Type*} [TopologicalSpace α] [T2Space α]
    {U : Set PlaneCoord} (hU : IsOpen U) {f g : PlaneCoord → α}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hae : f =ᵐ[volume.restrict U] g) :
    Set.EqOn f g U := by
  intro y hy
  by_contra hne
  let V : Set PlaneCoord := {z ∈ U | f z ≠ g z}
  have hVopen : IsOpen V := by
    have hcont : ContinuousOn (fun z => (f z, g z)) U := hf.prod hg
    have hdiag : IsOpen (Set.diagonal α)ᶜ := isClosed_diagonal.isOpen_compl
    have hpre := hcont.isOpen_inter_preimage hU hdiag
    simpa [V, Set.inter_def, Set.mem_preimage, Set.mem_compl_iff, Set.mem_diagonal_iff] using hpre
  have hVne : V.Nonempty := ⟨y, hy, hne⟩
  have hpos : 0 < volume V := hVopen.measure_pos volume hVne
  have hzero : volume V = 0 := by
    have hsub : V ⊆ {z | f z ≠ g z} ∩ U := fun z hz => ⟨hz.2, hz.1⟩
    have h0 : volume ({z | f z ≠ g z} ∩ U) = 0 := by
      have hae' : volume.restrict U {z | f z ≠ g z} = 0 := by
        simpa [Filter.EventuallyEq, ae_iff] using hae
      rwa [Measure.restrict_apply' hU.measurableSet] at hae'
    exact measure_mono_null hsub h0
  exact hpos.ne' hzero

/-- The 2-torus `T² = (ℝ/ℤ) × (ℝ/ℤ)`. -/
abbrev T2 : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

private instance : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

private theorem addCircle_eq_iff (x y : ℝ) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ k : ℤ, y - x = (k : ℝ) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    linarith

/-- Periodic wrap of a real number into `[-1/2, 1/2)`. -/
private def wrapReal (x : ℝ) : ℝ := Int.fract (x + 1 / 2) - 1 / 2

private theorem wrapReal_mem (x : ℝ) : -(1 / 2 : ℝ) ≤ wrapReal x ∧ wrapReal x < 1 / 2 := by
  have h0 := Int.fract_nonneg (x + 1 / 2)
  have h1 := Int.fract_lt_one (x + 1 / 2)
  unfold wrapReal
  constructor <;> linarith

private theorem wrapReal_eq_of_abs_lt {x : ℝ} (hx : |x| < 1 / 2) : wrapReal x = x := by
  have hlt := abs_lt.mp hx
  have h0 : 0 ≤ x + 1 / 2 := by linarith
  have h1 : x + 1 / 2 < 1 := by linarith
  unfold wrapReal
  rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]
  ring

private theorem wrapReal_coe (x : ℝ) :
    (wrapReal x : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [addCircle_eq_iff]
  refine ⟨⌊x + 1 / 2⌋, ?_⟩
  unfold wrapReal Int.fract
  ring

private theorem wrapReal_periodic (x : ℝ) (k : ℤ) : wrapReal (x + (k : ℝ)) = wrapReal x := by
  unfold wrapReal
  have : x + (k : ℝ) + 1 / 2 = (x + 1 / 2) + (k : ℝ) := by ring
  rw [this, Int.fract_add_int]

/-- Well-defined wrap on `AddCircle 1`. -/
private def wrapAC (p : AddCircle (1 : ℝ)) : ℝ :=
  Quotient.liftOn' p wrapReal (by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hab
    obtain ⟨k, hk⟩ := hab
    simp only [zsmul_eq_mul, mul_one] at hk
    have hba : b = a + (k : ℝ) := by linarith
    rw [hba, wrapReal_periodic])

private theorem wrapAC_mk (x : ℝ) : wrapAC (x : AddCircle (1 : ℝ)) = wrapReal x := rfl

private theorem wrapAC_coe (p : AddCircle (1 : ℝ)) : (wrapAC p : AddCircle (1 : ℝ)) = p := by
  refine Quotient.inductionOn' p fun x => ?_
  exact wrapReal_coe x

private theorem wrapAC_eq_of_abs_lt {x : ℝ} (hx : |x| < 1 / 2) :
    wrapAC (x : AddCircle (1 : ℝ)) = x :=
  wrapReal_eq_of_abs_lt hx

/-- Open square `(-r, r)² ⊆ PlaneCoord`. -/
private def openSq (r : ℝ) : Set PlaneCoord := {y | |y 0| < r ∧ |y 1| < r}

private theorem isOpen_openSq (r : ℝ) : IsOpen (openSq r) := by
  have h0 : Continuous fun y : PlaneCoord => |y 0| :=
    continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun y : PlaneCoord => |y 1| :=
    continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)

private theorem isChartRelCompact_openSq {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ < r₂) :
    IsChartRelCompact (openSq r₁) (openSq r₂) := by
  let K : Set PlaneCoord := {y | |y 0| ≤ r₁ ∧ |y 1| ≤ r₁}
  have hKcl : IsClosed K := by
    have c0 : Continuous fun y : PlaneCoord => |y 0| :=
      continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous
    have c1 : Continuous fun y : PlaneCoord => |y 1| :=
      continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isClosed_le c0 continuous_const).inter (isClosed_le c1 continuous_const)
  have hKbd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : PlaneCoord)]
    refine ⟨2 * r₁, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    have hsq : |y 0| ^ 2 + |y 1| ^ 2 ≤ (2 * r₁) ^ 2 := by
      nlinarith [hy.1, hy.2, abs_nonneg (y 0), abs_nonneg (y 1)]
    calc Real.sqrt (|y 0| ^ 2 + |y 1| ^ 2)
        ≤ Real.sqrt ((2 * r₁) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * r₁ := Real.sqrt_sq (by linarith)
  have hKcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKcl hKbd
  have hsubK : closure (openSq r₁) ⊆ K :=
    closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩) hKcl
  refine ⟨hKcomp.of_isClosed_subset isClosed_closure hsubK, fun y hy => ?_⟩
  have hyK := hsubK hy
  exact ⟨lt_of_le_of_lt hyK.1 h12, lt_of_le_of_lt hyK.2 h12⟩

private def chartCenter0 (a : Bool × Bool) : ℝ := if a.1 then 1 / 2 else 0
private def chartCenter1 (a : Bool × Bool) : ℝ := if a.2 then 1 / 2 else 0

private def torusChart (a : Bool × Bool) : PartialEquiv T2 PlaneCoord where
  toFun p := !₂[wrapAC (p.1 - (chartCenter0 a : AddCircle (1 : ℝ))),
                wrapAC (p.2 - (chartCenter1 a : AddCircle (1 : ℝ)))]
  invFun y := (((chartCenter0 a + y 0 : ℝ) : AddCircle (1 : ℝ)),
               ((chartCenter1 a + y 1 : ℝ) : AddCircle (1 : ℝ)))
  source := {p : T2 | |wrapAC (p.1 - (chartCenter0 a : AddCircle (1 : ℝ)))| < 2 / 5 ∧
                      |wrapAC (p.2 - (chartCenter1 a : AddCircle (1 : ℝ)))| < 2 / 5}
  target := openSq (2 / 5)
  map_source' p hp := by
    simpa [openSq] using hp
  map_target' y hy := by
    have h0 : |y 0| < 1 / 2 := lt_trans hy.1 (by norm_num)
    have h1 : |y 1| < 1 / 2 := lt_trans hy.2 (by norm_num)
    have e0 : (((chartCenter0 a + y 0 : ℝ) : AddCircle (1 : ℝ)) -
        (chartCenter0 a : AddCircle (1 : ℝ))) = (y 0 : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_sub]; ring_nf
    have e1 : (((chartCenter1 a + y 1 : ℝ) : AddCircle (1 : ℝ)) -
        (chartCenter1 a : AddCircle (1 : ℝ))) = (y 1 : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_sub]; ring_nf
    simp only [Set.mem_setOf_eq, e0, e1, wrapAC_eq_of_abs_lt h0, wrapAC_eq_of_abs_lt h1]
    exact hy
  left_inv' p _ := by
    ext1
    · change (((chartCenter0 a + wrapAC (p.1 - (chartCenter0 a : AddCircle (1 : ℝ))) : ℝ) :
        AddCircle (1 : ℝ))) = p.1
      rw [QuotientAddGroup.mk_add, wrapAC_coe, add_sub_cancel]
    · change (((chartCenter1 a + wrapAC (p.2 - (chartCenter1 a : AddCircle (1 : ℝ))) : ℝ) :
        AddCircle (1 : ℝ))) = p.2
      rw [QuotientAddGroup.mk_add, wrapAC_coe, add_sub_cancel]
  right_inv' y hy := by
    have h0 : |y 0| < 1 / 2 := lt_trans hy.1 (by norm_num)
    have h1 : |y 1| < 1 / 2 := lt_trans hy.2 (by norm_num)
    have e0 : (((chartCenter0 a + y 0 : ℝ) : AddCircle (1 : ℝ)) -
        (chartCenter0 a : AddCircle (1 : ℝ))) = (y 0 : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_sub]; ring_nf
    have e1 : (((chartCenter1 a + y 1 : ℝ) : AddCircle (1 : ℝ)) -
        (chartCenter1 a : AddCircle (1 : ℝ))) = (y 1 : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_sub]; ring_nf
    ext i
    fin_cases i
    · simp [e0, wrapAC_eq_of_abs_lt h0]
    · simp [e1, wrapAC_eq_of_abs_lt h1]

private theorem exists_center_core (p : AddCircle (1 : ℝ)) :
    ∃ b : Bool, |wrapAC (p - ((if b then (1 / 2 : ℝ) else 0 : ℝ) : AddCircle (1 : ℝ)))| < 3 / 10 := by
  refine Quotient.inductionOn' p fun x => ?_
  by_cases h : |wrapReal x| < 3 / 10
  · refine ⟨false, ?_⟩
    have : ((x : AddCircle (1 : ℝ)) - ((0 : ℝ) : AddCircle (1 : ℝ))) = (x : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_sub, sub_zero]
    simpa [this, wrapAC_mk] using h
  · refine ⟨true, ?_⟩
    have hge : 3 / 10 ≤ |wrapReal x| := le_of_not_lt h
    have hmem := wrapReal_mem x
    have hsub : ((x : AddCircle (1 : ℝ)) - ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) =
        ((wrapReal x - 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.mk_sub, wrapReal_coe]
    simp only [if_true]
    rw [hsub, wrapAC_mk]
    by_cases hpos : 0 ≤ wrapReal x
    · have h1 : 3 / 10 ≤ wrapReal x := by rwa [abs_of_nonneg hpos] at hge
      have habs : |wrapReal x - 1 / 2| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith [hmem.2]⟩
      rw [wrapReal_eq_of_abs_lt habs]
      exact abs_lt.mpr ⟨by linarith, by linarith [hmem.2]⟩
    · have hneg : wrapReal x < 0 := lt_of_not_ge hpos
      have h1 : wrapReal x ≤ -(3 / 10) := by
        rw [abs_of_neg hneg] at hge; linarith
      have hper : wrapReal (wrapReal x - 1 / 2) = wrapReal (wrapReal x + 1 / 2) := by
        have : wrapReal x + 1 / 2 = (wrapReal x - 1 / 2) + ((1 : ℤ) : ℝ) := by norm_num; ring
        rw [this, wrapReal_periodic]
      rw [hper]
      have habs : |wrapReal x + 1 / 2| < 1 / 2 := abs_lt.mpr ⟨by linarith [hmem.1], by linarith⟩
      rw [wrapReal_eq_of_abs_lt habs]
      exact abs_lt.mpr ⟨by linarith [hmem.1], by linarith⟩

/-- On a neighborhood of any overlap point, a torus chart change is a constant translation. -/
private theorem torusChart_change_locally_add (a b : Bool × Bool)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ ((torusChart a).symm.trans (torusChart b)).source) :
    ∃ v : PlaneCoord, ∃ U : Set PlaneCoord, IsOpen U ∧ y₀ ∈ U ∧
      U ⊆ ((torusChart a).symm.trans (torusChart b)).source ∧
      ∀ y ∈ U, torusChart b ((torusChart a).symm y) = y + v := by
  let z₀ := torusChart b ((torusChart a).symm y₀)
  have hy₀T : y₀ ∈ openSq (2 / 5) := hy₀.1
  have hz₀T : z₀ ∈ openSq (2 / 5) := (torusChart b).map_source hy₀.2
  have heq : (torusChart b).symm z₀ = (torusChart a).symm y₀ := (torusChart b).left_inv hy₀.2
  have h0 : ((chartCenter1 b + z₀ 1 : ℝ) : AddCircle (1 : ℝ)) =
      ((chartCenter1 a + y₀ 1 : ℝ) : AddCircle (1 : ℝ)) := congrArg Prod.snd heq
  have h1 : ((chartCenter0 b + z₀ 0 : ℝ) : AddCircle (1 : ℝ)) =
      ((chartCenter0 a + y₀ 0 : ℝ) : AddCircle (1 : ℝ)) := congrArg Prod.fst heq
  obtain ⟨k₀, hk₀⟩ := (addCircle_eq_iff _ _).mp h1
  obtain ⟨k₁, hk₁⟩ := (addCircle_eq_iff _ _).mp h0
  let v : PlaneCoord := !₂[chartCenter0 a - chartCenter0 b - (k₀ : ℝ),
                           chartCenter1 a - chartCenter1 b - (k₁ : ℝ)]
  let U : Set PlaneCoord := openSq (2 / 5) ∩ (fun y => y + v) ⁻¹' openSq (2 / 5)
  have hUopen : IsOpen U :=
    (isOpen_openSq _).inter ((isOpen_openSq _).preimage (continuous_id.add continuous_const))
  have hy₀v : y₀ + v = z₀ := by
    ext i; fin_cases i <;> simp [v] <;> linarith
  have hy₀U : y₀ ∈ U := ⟨hy₀T, by simpa [Set.mem_preimage, hy₀v] using hz₀T⟩
  have hEqOn : ∀ y ∈ U, (torusChart a).symm y = (torusChart b).symm (y + v) := by
    intro y _
    ext1
    · change ((chartCenter0 a + y 0 : ℝ) : AddCircle (1 : ℝ)) =
        ((chartCenter0 b + (y + v) 0 : ℝ) : AddCircle (1 : ℝ))
      rw [addCircle_eq_iff]
      refine ⟨-k₀, ?_⟩
      simp [v]; ring
    · change ((chartCenter1 a + y 1 : ℝ) : AddCircle (1 : ℝ)) =
        ((chartCenter1 b + (y + v) 1 : ℝ) : AddCircle (1 : ℝ))
      rw [addCircle_eq_iff]
      refine ⟨-k₁, ?_⟩
      simp [v]; ring
  refine ⟨v, U, hUopen, hy₀U, ?_, ?_⟩
  · intro y hy
    refine ⟨hy.1, ?_⟩
    show (torusChart a).symm y ∈ (torusChart b).source
    rw [hEqOn y hy]
    exact (torusChart b).map_target hy.2
  · intro y hy
    rw [hEqOn y hy, (torusChart b).right_inv hy.2]

/-- The 4-chart `ChartSystem` on the 2-torus `T² = (ℝ/ℤ)²`. -/
def torusChartSystem : ChartSystem T2 (Bool × Bool) where
  chart := torusChart
  isOpen_target _ := isOpen_openSq (2 / 5)
  cover p := by
    obtain ⟨b₀, hb₀⟩ := exists_center_core p.1
    obtain ⟨b₁, hb₁⟩ := exists_center_core p.2
    refine ⟨(b₀, b₁), ?_⟩
    change |wrapAC (p.1 - (chartCenter0 (b₀, b₁) : AddCircle (1 : ℝ)))| < 2 / 5 ∧
      |wrapAC (p.2 - (chartCenter1 (b₀, b₁) : AddCircle (1 : ℝ)))| < 2 / 5
    dsimp [chartCenter0, chartCenter1]
    exact ⟨lt_trans hb₀ (by norm_num), lt_trans hb₁ (by norm_num)⟩
  core _ := openSq (3 / 10)
  isOpen_core _ := isOpen_openSq (3 / 10)
  relCompact_core _ := isChartRelCompact_openSq (by norm_num) (by norm_num)
  core_cover p := by
    obtain ⟨b₀, hb₀⟩ := exists_center_core p.1
    obtain ⟨b₁, hb₁⟩ := exists_center_core p.2
    have h0 : |wrapAC (p.1 - (chartCenter0 (b₀, b₁) : AddCircle (1 : ℝ)))| < 3 / 10 := by
      simpa [chartCenter0] using hb₀
    have h1 : |wrapAC (p.2 - (chartCenter1 (b₀, b₁) : AddCircle (1 : ℝ)))| < 3 / 10 := by
      simpa [chartCenter1] using hb₁
    exact ⟨(b₀, b₁), ⟨lt_trans h0 (by norm_num), lt_trans h1 (by norm_num)⟩,
      by simpa [torusChart, openSq] using And.intro h0 h1⟩
  regularity := 6
  contDiffOn_change a b := by
    intro y₀ hy₀
    obtain ⟨v, U, hUopen, hy₀U, _, hEq⟩ := torusChart_change_locally_add a b hy₀
    have hcd : ContDiffOn ℝ (6 : ℕ) (fun y => y + v) U :=
      contDiffOn_id.add contDiffOn_const
    have hcd' : ContDiffOn ℝ (6 : ℕ) (fun y => torusChart b ((torusChart a).symm y)) U :=
      hcd.congr hEq
    exact (hcd' y₀ hy₀U).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hUopen.mem_nhds hy₀U))

theorem torusChartSystem_hasOpenOverlaps : torusChartSystem.HasOpenOverlaps := by
  intro a b
  rw [isOpen_iff_forall_mem_open]
  intro y₀ hy₀
  obtain ⟨_, U, hUopen, hy₀U, hUsub, _⟩ := torusChart_change_locally_add a b hy₀
  exact ⟨U, hUsub, hUopen, hy₀U⟩

theorem torusChartSystem_isSmoothAtlas : torusChartSystem.IsSmoothAtlas := by
  intro m a b y₀ hy₀
  obtain ⟨v, U, hUopen, hy₀U, _, hEq⟩ := torusChart_change_locally_add a b hy₀
  have hcd : ContDiffOn ℝ m (fun y => y + v) U := contDiffOn_id.add contDiffOn_const
  have hcd' : ContDiffOn ℝ m (torusChartSystem.change a b) U := hcd.congr hEq
  exact (hcd' y₀ hy₀U).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hUopen.mem_nhds hy₀U))

theorem torusChartSystem_isSeparatedAtlas : torusChartSystem.IsSeparatedAtlas := by
  intro a b
  have hca : Continuous fun p : (torusChart a).target => (torusChart a).symm p.1 := by
    have h0 : Continuous fun p : (torusChart a).target =>
        ((chartCenter0 a + p.1 0 : ℝ) : AddCircle (1 : ℝ)) :=
      (QuotientAddGroup.continuous_mk).comp
        (continuous_const.add
          ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val))
    have h1 : Continuous fun p : (torusChart a).target =>
        ((chartCenter1 a + p.1 1 : ℝ) : AddCircle (1 : ℝ)) :=
      (QuotientAddGroup.continuous_mk).comp
        (continuous_const.add
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))
    exact h0.prod_mk h1
  have hcb : Continuous fun p : (torusChart b).target => (torusChart b).symm p.1 := by
    have h0 : Continuous fun p : (torusChart b).target =>
        ((chartCenter0 b + p.1 0 : ℝ) : AddCircle (1 : ℝ)) :=
      (QuotientAddGroup.continuous_mk).comp
        (continuous_const.add
          ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val))
    have h1 : Continuous fun p : (torusChart b).target =>
        ((chartCenter1 b + p.1 1 : ℝ) : AddCircle (1 : ℝ)) :=
      (QuotientAddGroup.continuous_mk).comp
        (continuous_const.add
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))
    exact h0.prod_mk h1
  exact isClosed_eq (hca.comp continuous_fst) (hcb.comp continuous_snd)

/-- Trivial rank-2 bundle cocycle on `torusChartSystem`. -/
def trivialCocycle : BundleCocycle torusChartSystem (Fin 2) where
  trans _ _ _ := 1
  trans_self _ _ _ := rfl
  trans_comp _ _ _ _ _ _ _ := Matrix.one_mul 1
  contDiffOn_trans _ _ := contDiffOn_const

theorem trivialCocycle_isSmooth : trivialCocycle.IsSmooth :=
  fun _ _ _ => by simpa [trivialCocycle] using contDiffOn_const

/-- Standard complex structure `J = [[0, -1], [1, 0]]` on `ℝ²`. -/
def stdJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem stdJ_sq : stdJ * stdJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stdJ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Constant Cauchy–Riemann operator `½ (∂₀ + J ∂₁)` on the torus core charts. -/
def coreDbar : ChartFirstOrder (Fin 2) where
  A _ d := (1 / 2 : ℝ) • (if d = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else stdJ)
  B _ := 0

theorem coreDbar_smoothEllipticOn (U : Set PlaneCoord) : coreDbar.SmoothEllipticOn U :=
  ⟨fun _ _ _ _ => contDiffOn_const, fun _ _ _ => contDiffOn_const,
    fun _ _ ξ hξ => symbol_bijective_of_sq stdJ stdJ_sq ξ hξ⟩

/-- Generic torus `CylindricalEllipticData` parametrized by an end family. -/
def torusData (E : Type) [Fintype E]
    (endData : E → CylindricalEnd (Fin 2) torusChartSystem) : CylindricalEllipticData (Fin 2) where
  Surf := T2
  A := Bool × Bool
  S := torusChartSystem
  src := trivialCocycle
  tgt := trivialCocycle
  op _ := coreDbar
  E := E
  endData := endData

private theorem torusData_isOpen_puncturedTarget (E : Type) [Fintype E]
    (endData : E → CylindricalEnd (Fin 2) torusChartSystem) (a : Bool × Bool) :
    IsOpen ((torusData E endData).puncturedTarget a) :=
  (torusData E endData).isOpen_puncturedTarget_of_separated torusChartSystem_isSeparatedAtlas a

private theorem torusData_isOpen_puncturedOverlap (E : Type) [Fintype E]
    (endData : E → CylindricalEnd (Fin 2) torusChartSystem) (a b : Bool × Bool) :
    IsOpen ((torusData E endData).puncturedOverlap a b) := by
  have heq : (torusData E endData).puncturedOverlap a b =
      torusChartSystem.overlap a b ∩ (torusData E endData).puncturedTarget a := by
    ext y
    exact ⟨fun hy => ⟨hy.1, hy.1.1, hy.2⟩, fun hy => ⟨hy.1, hy.2.2⟩⟩
  rw [heq]
  exact (torusChartSystem_hasOpenOverlaps a b).inter (torusData_isOpen_puncturedTarget E endData a)

/-- Naturality of `coreDbar` on any punctured torus datum (chart changes are local translations
and bundle cocycles are trivial). -/
private theorem torusData_natural (E : Type) [Fintype E]
    (endData : E → CylindricalEnd (Fin 2) torusChartSystem) :
    (torusData E endData).OperatorIsNatural := by
  let D := torusData E endData
  have hopen : ∀ a b, IsOpen (D.puncturedOverlap a b) :=
    torusData_isOpen_puncturedOverlap E endData
  intro s hs hsm a b
  have hEq : (fun y => s b (torusChart b ((torusChart a).symm y))) =ᵐ[volume.restrict (D.puncturedOverlap a b)] s a := by
    filter_upwards [hs a b] with y hy
    simpa [D, torusData, trivialCocycle] using hy
  have hcont_l : ContinuousOn (fun y => s b (torusChart b ((torusChart a).symm y)))
      (D.puncturedOverlap a b) := by
    have hsm_b : ContinuousOn (s b) (D.puncturedTarget b) := (hsm b 0).continuousOn
    have hch : ContinuousOn (fun y => torusChart b ((torusChart a).symm y))
        (D.puncturedOverlap a b) :=
      (torusChartSystem_isSmoothAtlas 0 a b).continuousOn.mono (fun _ hy => hy.1)
    refine hsm_b.comp hch fun y hy => ?_
    have hmem : (torusChart a).symm y ∈ (torusChart b).source := hy.1.2
    refine ⟨(torusChart b).map_source hmem, ?_⟩
    change (torusChart b).symm (torusChart b ((torusChart a).symm y)) ∉ D.excisedSurf
    rw [(torusChart b).left_inv hmem]
    exact hy.2
  have hcont_r : ContinuousOn (s a) (D.puncturedOverlap a b) :=
    (hsm a 0).continuousOn.mono (fun _ hy => ⟨hy.1.1, hy.2⟩)
  have hpt : Set.EqOn (fun y => s b (torusChart b ((torusChart a).symm y))) (s a)
      (D.puncturedOverlap a b) :=
    eqOn_of_ae_eq_restrict_of_continuousOn (hopen a b) hcont_l hcont_r hEq
  filter_upwards [ae_restrict_mem (hopen a b).measurableSet] with y₀ hy₀
  obtain ⟨v, U, hUopen, hy₀U, _, hchEq⟩ := torusChart_change_locally_add a b hy₀.1
  let W := U ∩ D.puncturedOverlap a b
  have hWopen : IsOpen W := hUopen.inter (hopen a b)
  have hy₀W : y₀ ∈ W := ⟨hy₀U, hy₀⟩
  have hloc : (fun y => s b (y + v)) =ᶠ[nhds y₀] s a := by
    filter_upwards [hWopen.mem_nhds hy₀W] with y hy
    rw [← hchEq y hy.1]
    exact hpt hy.2
  have hfd : fderiv ℝ (s a) y₀ = fderiv ℝ (s b) (y₀ + v) := by
    rw [← hloc.fderiv_eq, fderiv_comp_add_right]
  simp only [D, torusData, torusChartSystem, trivialCocycle, Matrix.one_mulVec, hchEq y₀ hy₀U,
    ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, coreDbar, hfd, Matrix.zero_mulVec]

/-! #### 3a. Positive regression 1: endless compact 2-torus (`E = Empty`) -/

/-- Valid endless (compact closed) geometric datum on `T²` with `E = Empty`. -/
def torusEndlessData : CylindricalEllipticData (Fin 2) :=
  torusData Empty Empty.elim

/-- **Positive regression 1 (endless compact geometry)**:
the closed 2-torus `torusEndlessData` satisfies the full repaired `Admissible` contract. -/
theorem torusEndlessData_admissible : torusEndlessData.Admissible 6 (1 / 2) (1 / 2) where
  order := by norm_num [IsStandingOrder]
  openOverlaps := torusChartSystem_hasOpenOverlaps
  smoothAtlas := torusChartSystem_isSmoothAtlas
  separatedAtlas := torusChartSystem_isSeparatedAtlas
  smoothSrc := trivialCocycle_isSmooth
  smoothTgt := trivialCocycle_isSmooth
  core_elliptic _ := coreDbar_smoothEllipticOn _
  natural := torusData_natural Empty Empty.elim
  glue_natural e := e.elim
  ends e := e.elim
  ends_disjoint e := e.elim
  weights :=
    @admissibleEndWeights_of_isEmpty _ ⟨fun ⟨e, _⟩ => e.elim⟩ _ _ _
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-! #### 3b. Positive regressions 2 & 3: 1-end and 2-end punctured 2-torus models -/

/-- Holomorphic cylindrical-to-disc coordinate change `(t, s) ↦ (1/5) e^{-s} (cos(-2πt), sin(-2πt))`. -/
private def endChange (y : PlaneCoord) : PlaneCoord :=
  !₂[(1 / 5 : ℝ) * Real.exp (-y 1) * Real.cos (-2 * Real.pi * y 0),
     (1 / 5 : ℝ) * Real.exp (-y 1) * Real.sin (-2 * Real.pi * y 0)]

private def endTgtFrame (y : PlaneCoord) : Matrix (Fin 2) (Fin 2) ℝ :=
  (5 * Real.exp (y 1)) •
    (-(Real.cos (-2 * Real.pi * y 0)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      Real.sin (-2 * Real.pi * y 0) • stdJ)

private theorem norm_endChange (y : PlaneCoord) :
    ‖endChange y‖ = (1 / 5 : ℝ) * Real.exp (-y 1) := by
  set r := (1 / 5 : ℝ) * Real.exp (-y 1)
  set θ := -2 * Real.pi * y 0
  have hr : 0 ≤ r := by positivity
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  change Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r
  rw [hsq, Real.sqrt_sq hr]

private theorem exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private theorem endChange_mem_openSq {y : PlaneCoord} (hy : -(1 / 10 : ℝ) < y 1) :
    endChange y ∈ openSq (2 / 5) := by
  have hlt : ‖endChange y‖ < 2 / 5 := by
    rw [norm_endChange]
    have h1 : -y 1 < 1 / 2 := by linarith
    have hexp : Real.exp (-y 1) < 2 := lt_trans (Real.exp_lt_exp.mpr h1) exp_half_lt_two
    linarith
  exact ⟨lt_of_le_of_lt (abs_apply_le_norm (endChange y) 0) hlt,
    lt_of_le_of_lt (abs_apply_le_norm (endChange y) 1) hlt⟩

private theorem contDiff_endChange (m : ℕ) : ContDiff ℝ (m : ℕ) endChange := by
  have hp0 : ContDiff ℝ (m : ℕ) (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ (m : ℕ) (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hr : ContDiff ℝ (m : ℕ) (fun y : PlaneCoord => (1 / 5 : ℝ) * Real.exp (-y 1)) :=
    contDiff_const.mul (hp1.neg.exp)
  have hθ : ContDiff ℝ (m : ℕ) (fun y : PlaneCoord => -2 * Real.pi * y 0) :=
    contDiff_const.mul hp0
  have hc0 : ContDiff ℝ (m : ℕ) (fun y : PlaneCoord => endChange y 0) := hr.mul hθ.cos
  have hc1 : ContDiff ℝ (m : ℕ) (fun y : PlaneCoord => endChange y 1) := hr.mul hθ.sin
  have hpi : ContDiff ℝ (m : ℕ) (fun y : PlaneCoord => (WithLp.equiv 2 (Fin 2 → ℝ)) (endChange y)) :=
    contDiff_pi.mpr fun i => by
      fin_cases i
      · exact hc0
      · exact hc1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private theorem hasFDerivAt_endChange (y : PlaneCoord) :
    HasFDerivAt endChange
      (let r := (1 / 5 : ℝ) * Real.exp (-y 1)
       let θ := -2 * Real.pi * y 0
       (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight
          !₂[2 * Real.pi * r * Real.sin θ, -(2 * Real.pi * r * Real.cos θ)] +
       (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight
          !₂[-(r * Real.cos θ), -(r * Real.sin θ)]) y := by
  let p0 : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hr : HasFDerivAt (fun z : PlaneCoord => (1 / 5 : ℝ) * Real.exp (-z 1))
      ((-((1 / 5 : ℝ) * Real.exp (-y 1))) • p1) y := by
    have h1 := p1.hasFDerivAt (x := y)
    have h2 := (h1.neg.exp).const_mul (1 / 5 : ℝ)
    convert h2 using 1
    ext v; simp [p1]; ring
  have hcos : HasFDerivAt (fun z : PlaneCoord => Real.cos (-2 * Real.pi * z 0))
      ((2 * Real.pi * Real.sin (-2 * Real.pi * y 0)) • p0) y := by
    have h0 := (p0.hasFDerivAt (x := y)).const_mul (-2 * Real.pi)
    convert h0.cos using 1
    ext v; simp [p0]; ring
  have hsin : HasFDerivAt (fun z : PlaneCoord => Real.sin (-2 * Real.pi * z 0))
      ((-(2 * Real.pi * Real.cos (-2 * Real.pi * y 0))) • p0) y := by
    have h0 := (p0.hasFDerivAt (x := y)).const_mul (-2 * Real.pi)
    convert h0.sin using 1
    ext v; simp [p0]; ring
  have hc0 := hr.mul hcos
  have hc1 := hr.mul hsin
  have hpi : HasFDerivAt (fun z : PlaneCoord => (WithLp.equiv 2 (Fin 2 → ℝ)) (endChange z))
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => ((1 / 5 : ℝ) * Real.exp (-y 1)) •
            ((2 * Real.pi * Real.sin (-2 * Real.pi * y 0)) • p0) +
            Real.cos (-2 * Real.pi * y 0) • ((-((1 / 5 : ℝ) * Real.exp (-y 1))) • p1)
        | ⟨1, _⟩ => ((1 / 5 : ℝ) * Real.exp (-y 1)) •
            ((-(2 * Real.pi * Real.cos (-2 * Real.pi * y 0))) • p0) +
            Real.sin (-2 * Real.pi * y 0) • ((-((1 / 5 : ℝ) * Real.exp (-y 1))) • p1)) y := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa [endChange] using hc0
    · simpa [endChange] using hc1
  have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp y hpi
  convert hcomp using 1
  ext v i
  fin_cases i
  · change v 0 * (2 * Real.pi * ((1 / 5 : ℝ) * Real.exp (-y 1)) * Real.sin (-2 * Real.pi * y 0)) +
        v 1 * -((1 / 5 : ℝ) * Real.exp (-y 1) * Real.cos (-2 * Real.pi * y 0)) =
      (1 / 5 : ℝ) * Real.exp (-y 1) * (2 * Real.pi * Real.sin (-2 * Real.pi * y 0) * v 0) +
        Real.cos (-2 * Real.pi * y 0) * (-((1 / 5 : ℝ) * Real.exp (-y 1)) * v 1)
    ring
  · change v 0 * -(2 * Real.pi * ((1 / 5 : ℝ) * Real.exp (-y 1)) * Real.cos (-2 * Real.pi * y 0)) +
        v 1 * -((1 / 5 : ℝ) * Real.exp (-y 1) * Real.sin (-2 * Real.pi * y 0)) =
      (1 / 5 : ℝ) * Real.exp (-y 1) * (-(2 * Real.pi * Real.cos (-2 * Real.pi * y 0)) * v 0) +
        Real.sin (-2 * Real.pi * y 0) * (-((1 / 5 : ℝ) * Real.exp (-y 1)) * v 1)
    ring

private theorem fderiv_endChange_bijective (y : PlaneCoord) :
    Function.Bijective (fderiv ℝ endChange y) := by
  rw [(hasFDerivAt_endChange y).fderiv]
  set r := (1 / 5 : ℝ) * Real.exp (-y 1)
  set θ := -2 * Real.pi * y 0
  have hr : r ≠ 0 := by positivity
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  let inv : PlaneCoord → PlaneCoord := fun w =>
    !₂[(w 0 * Real.sin θ - w 1 * Real.cos θ) / (2 * Real.pi * r),
       (-w 0 * Real.cos θ - w 1 * Real.sin θ) / r]
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro v
    ext i
    fin_cases i
    · change ((v 0 * (2 * Real.pi * r * Real.sin θ) + v 1 * -(r * Real.cos θ)) * Real.sin θ -
        (v 0 * -(2 * Real.pi * r * Real.cos θ) + v 1 * -(r * Real.sin θ)) * Real.cos θ) /
        (2 * Real.pi * r) = v 0
      field_simp [hr, h2pi]
      linear_combination (2 * Real.pi * r * v 0) * hsc
    · change (-(v 0 * (2 * Real.pi * r * Real.sin θ) + v 1 * -(r * Real.cos θ)) * Real.cos θ -
        (v 0 * -(2 * Real.pi * r * Real.cos θ) + v 1 * -(r * Real.sin θ)) * Real.sin θ) / r = v 1
      field_simp [hr]
      linear_combination (r * v 1) * hsc
  · intro w
    ext i
    fin_cases i
    · change (w 0 * Real.sin θ - w 1 * Real.cos θ) / (2 * Real.pi * r) *
          (2 * Real.pi * r * Real.sin θ) +
        (-w 0 * Real.cos θ - w 1 * Real.sin θ) / r * -(r * Real.cos θ) = w 0
      have h1 : (w 0 * Real.sin θ - w 1 * Real.cos θ) / (2 * Real.pi * r) *
          (2 * Real.pi * r * Real.sin θ) = (w 0 * Real.sin θ - w 1 * Real.cos θ) * Real.sin θ := by
        field_simp [hr, h2pi]; ring
      have h2 : (-w 0 * Real.cos θ - w 1 * Real.sin θ) / r * -(r * Real.cos θ) =
          (w 0 * Real.cos θ + w 1 * Real.sin θ) * Real.cos θ := by
        field_simp [hr]; ring
      rw [h1, h2]
      linear_combination w 0 * hsc
    · change (w 0 * Real.sin θ - w 1 * Real.cos θ) / (2 * Real.pi * r) *
          -(2 * Real.pi * r * Real.cos θ) +
        (-w 0 * Real.cos θ - w 1 * Real.sin θ) / r * -(r * Real.sin θ) = w 1
      have h1 : (w 0 * Real.sin θ - w 1 * Real.cos θ) / (2 * Real.pi * r) *
          -(2 * Real.pi * r * Real.cos θ) = -(w 0 * Real.sin θ - w 1 * Real.cos θ) * Real.cos θ := by
        field_simp [hr, h2pi]; ring
      have h2 : (-w 0 * Real.cos θ - w 1 * Real.sin θ) / r * -(r * Real.sin θ) =
          (w 0 * Real.cos θ + w 1 * Real.sin θ) * Real.sin θ := by
        field_simp [hr]; ring
      rw [h1, h2]
      linear_combination w 1 * hsc

private theorem endChange_eq_iff (y₁ y₂ : PlaneCoord) :
    endChange y₁ = endChange y₂ ↔ ∃ m : ℤ, y₁ = y₂ + (m : ℝ) • planeDir 0 := by
  constructor
  · intro heq
    have hn : (1 / 5 : ℝ) * Real.exp (-y₁ 1) = (1 / 5 : ℝ) * Real.exp (-y₂ 1) := by
      rw [← norm_endChange, ← norm_endChange, heq]
    have hy1 : y₁ 1 = y₂ 1 := by
      have : Real.exp (-y₁ 1) = Real.exp (-y₂ 1) := by linarith
      linarith [Real.exp_injective this]
    have hc : Real.cos (-2 * Real.pi * y₁ 0) = Real.cos (-2 * Real.pi * y₂ 0) := by
      have h0 := congrArg (fun v : PlaneCoord => v 0) heq
      simp only [endChange, Matrix.cons_val_zero, hy1] at h0
      exact mul_left_cancel₀ (by positivity : (1 / 5 : ℝ) * Real.exp (-y₂ 1) ≠ 0) h0
    have hs : Real.sin (-2 * Real.pi * y₁ 0) = Real.sin (-2 * Real.pi * y₂ 0) := by
      have h1 := congrArg (fun v : PlaneCoord => v 1) heq
      simp only [endChange, Matrix.cons_val_one, Matrix.head_cons, hy1] at h1
      exact mul_left_cancel₀ (by positivity : (1 / 5 : ℝ) * Real.exp (-y₂ 1) ≠ 0) h1
    have hsin0 : Real.sin (-2 * Real.pi * y₁ 0 - -2 * Real.pi * y₂ 0) = 0 := by
      rw [Real.sin_sub, hc, hs]; ring
    have hcos1 : Real.cos (-2 * Real.pi * y₁ 0 - -2 * Real.pi * y₂ 0) = 1 := by
      rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    have heven : Even k := by
      by_contra hnot
      rw [Int.not_even_iff_odd] at hnot
      obtain ⟨j, rfl⟩ := hnot
      have h1 : ((2 * j + 1 : ℤ) : ℝ) * Real.pi = (j : ℝ) * (2 * Real.pi) + Real.pi := by
        push_cast; ring
      rw [← hk, h1, Real.cos_add_pi, Real.cos_int_mul_two_pi] at hcos1
      norm_num at hcos1
    obtain ⟨j, hj⟩ := heven
    refine ⟨-j, ?_⟩
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hy0 : y₁ 0 = y₂ 0 + ((-j : ℤ) : ℝ) := by
      have hkj : (k : ℝ) * Real.pi = (j : ℝ) * (2 * Real.pi) := by
        rw [hj]; push_cast; ring
      have : -(2 * Real.pi) * (y₁ 0 - y₂ 0) = (j : ℝ) * (2 * Real.pi) := by linarith
      have : -(y₁ 0 - y₂ 0) = (j : ℝ) := mul_right_cancel₀ h2pi (by linarith)
      push_cast; linarith
    ext i
    fin_cases i
    · simpa [planeDir, EuclideanSpace.single_apply] using hy0
    · simpa [planeDir, EuclideanSpace.single_apply] using hy1
  · rintro ⟨m, rfl⟩
    have h1 : (y₂ + (m : ℝ) • planeDir 0) 1 = y₂ 1 := by
      simp [planeDir, EuclideanSpace.single_apply]
    have h0 : (y₂ + (m : ℝ) • planeDir 0) 0 = y₂ 0 + (m : ℝ) := by
      simp [planeDir, EuclideanSpace.single_apply]
    have hθ : -2 * Real.pi * (y₂ 0 + (m : ℝ)) =
        -2 * Real.pi * y₂ 0 - (m : ℝ) * (2 * Real.pi) := by ring
    unfold endChange
    rw [h1, h0, hθ, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

private theorem endTgtFrame_isUnit (y : PlaneCoord) : IsUnit (endTgtFrame y) := by
  let inv : Matrix (Fin 2) (Fin 2) ℝ :=
    ((1 / 5 : ℝ) * Real.exp (-y 1)) •
      (-(Real.cos (-2 * Real.pi * y 0)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        Real.sin (-2 * Real.pi * y 0) • stdJ)
  have hsc : Real.cos (2 * Real.pi * y 0) ^ 2 + Real.sin (2 * Real.pi * y 0) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hexp : (5 * Real.exp (y 1)) * ((1 / 5 : ℝ) * Real.exp (-y 1)) = 1 := by
    have : Real.exp (y 1) * Real.exp (-y 1) = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hLR : endTgtFrame y * inv = 1 := by
    unfold endTgtFrame
    dsimp only [inv]
    rw [smul_mul_smul_comm, hexp, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdJ, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hsc]
  have hRL : inv * endTgtFrame y = 1 := by
    unfold endTgtFrame
    dsimp only [inv]
    rw [smul_mul_smul_comm, mul_comm ((1 / 5 : ℝ) * Real.exp (-y 1)), hexp, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdJ, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hsc]
  exact isUnit_iff_exists.mpr ⟨inv, hLR, hRL⟩

private theorem endTgtFrame_periodic (y : PlaneCoord) :
    endTgtFrame (y + planeDir 0) = endTgtFrame y := by
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have hθ : -2 * Real.pi * (y 0 + 1) = -2 * Real.pi * y 0 - 2 * Real.pi := by ring
  unfold endTgtFrame
  rw [h1, h0, hθ, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

private theorem contDiff_endTgtFrame (m : ℕ) :
    ContDiff ℝ (m : ℕ) (fun y : PlaneCoord => fun i j : Fin 2 => endTgtFrame y i j) := by
  have hp0 : ContDiff ℝ (m : ℕ) (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ (m : ℕ) (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have he : ContDiff ℝ (m : ℕ) (fun y : PlaneCoord => 5 * Real.exp (y 1)) :=
    contDiff_const.mul hp1.exp
  have hθ : ContDiff ℝ (m : ℕ) (fun y : PlaneCoord => -2 * Real.pi * y 0) :=
    contDiff_const.mul hp0
  rw [contDiff_pi]
  intro i
  rw [contDiff_pi]
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [endTgtFrame, stdJ, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul, ite_true, ite_false,
      mul_one, mul_zero, sub_zero, zero_sub, neg_zero, neg_neg, mul_neg, Fin.zero_eta,
      Fin.mk_one, Fin.reduceEq]
  · exact (he.mul hθ.cos).neg
  · exact he.mul hθ.sin
  · exact (he.mul hθ.sin).neg
  · exact (he.mul hθ.cos).neg

/-- Linear operator `v ↦ stdJ · v` on `EuclideanSpace ℝ (Fin 2)`. -/
private def stdJLinear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := eucMulVec stdJ
  map_add' u v := by simp [eucMulVec, Matrix.mulVec_add]
  map_smul' c u := by simp [eucMulVec, Matrix.mulVec_smul]

private theorem stdJLinear_sq (v : EuclideanSpace ℝ (Fin 2)) :
    stdJLinear (stdJLinear v) = -v := by
  ext i
  simp only [stdJLinear, LinearMap.coe_mk, AddHom.coe_mk, eucMulVec,
    WithLp.equiv_symm_pi_apply, WithLp.equiv_pi_apply, Equiv.apply_symm_apply,
    Matrix.mulVec_mulVec, stdJ_sq, Matrix.neg_mulVec, Matrix.one_mulVec,
    PiLp.neg_apply, Pi.neg_apply]

private def bubbleOp : ChartFirstOrder (Fin 2) :=
  cylindricalDbar (2 * Real.pi)⁻¹ (fun _ => stdJ) (fun _ => 0) (fun _ => 0) (fun _ => 0)

private def bubbleLimit : EndLimit (Fin 2) where
  a₁ _ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  a₀ _ := ((1 / 2 : ℝ) * (2 * Real.pi)⁻¹) • stdJ
  b _ := 0
  smooth_a₁ := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩
  smooth_a₀ := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩
  smooth_b := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩

/-- Bubble asymptotic operator `(2π)⁻¹ J ∂_t` obtained from the mainline `angularModes` theorem. -/
private def bubbleAsympSpec :=
  angularModes_spectrum
    (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular.angularModes
      stdJLinear)
    stdJLinear_sq

private def bubbleAsympOp : OrbitOperator (EuclideanSpace ℝ (Fin 2)) :=
  bubbleAsympSpec.choose

private theorem bubbleAsympOp_spec :
    (∀ (u : ↥(orbitH1 (EuclideanSpace ℝ (Fin 2)))) (z : OrbitL2 (EuclideanSpace ℝ (Fin 2))),
      bubbleAsympOp u = z ↔ ∃ w, IsOrbitDerivative u.val w ∧
        ∀ᵐ t ∂orbitMeasure, z t = (2 * Real.pi)⁻¹ • stdJLinear (w t)) ∧
    endEigenvalues (orbitH1 (EuclideanSpace ℝ (Fin 2))) bubbleAsympOp =
      Set.range (fun n : ℤ => (n : ℝ)) :=
  bubbleAsympSpec.choose_spec

/-- One genuine full period-one cylindrical bubble end attached inside chart `cIdx` of `T²`. -/
def torusBubbleEnd (cIdx : Bool × Bool) : CylindricalEnd (Fin 2) torusChartSystem where
  direction := .positive
  start := 0
  chartIdx := cIdx
  collar := (CylinderRegion.positive 0).collarStrip 1
  isOpen_collar := (CylinderRegion.positive 0).isOpen_collarStrip 1
  collar_sub := CylinderRegion.collarStrip_subset_strip .positive 0 1
  excised := Metric.closedBall (0 : PlaneCoord) ((1 / 5 : ℝ) * Real.exp (-1))
  isCompact_excised := isCompact_closedBall _ _
  excised_sub z hz := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hlt : ‖z‖ < 2 / 5 := by
      have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    exact ⟨lt_of_le_of_lt (abs_apply_le_norm z 0) hlt,
      lt_of_le_of_lt (abs_apply_le_norm z 1) hlt⟩
  change := endChange
  change_mem y hy := endChange_mem_openSq (by
    have h0 : 0 < y 1 - 0 := hy.1
    linarith)
  contDiffOn_change := (contDiff_endChange 6).contDiffOn
  srcFrame _ := 1
  tgtFrame := endTgtFrame
  contDiffOn_srcFrame := contDiffOn_const
  contDiffOn_tgtFrame := (contDiff_endTgtFrame 6).contDiffOn
  isUnit_srcFrame _ _ := isUnit_one
  isUnit_tgtFrame y _ := endTgtFrame_isUnit y
  op := bubbleOp
  limit := bubbleLimit
  spectral := .bubble stdJ bubbleAsympOp

theorem torusBubbleEnd_validCollarGluing (cIdx : Bool × Bool) :
    (torusBubbleEnd cIdx).ValidCollarGluing := by
  refine ⟨1, 1 / 10, by norm_num, by norm_num, by norm_num, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro y hy
    have h0 : -(1 / 10 : ℝ) < y 1 - 0 := hy.1
    exact endChange_mem_openSq (by linarith)
  · intro m
    exact (contDiff_endChange m).contDiffOn
  · intro y _
    exact fderiv_endChange_bijective y
  · intro y₁ _ y₂ _
    exact endChange_eq_iff y₁ y₂
  · intro m
    exact (contDiffOn_const : ContDiffOn ℝ (m : ℕ)
      (fun (_ : PlaneCoord) (i j : Fin 2) => (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) _)
  · intro m
    exact (contDiff_endTgtFrame m).contDiffOn
  · intro _ _
    exact isUnit_one
  · intro y _
    exact endTgtFrame_isUnit y
  · intro _ _
    rfl
  · intro y _
    exact endTgtFrame_periodic y
  · intro y _
    change endChange y ∈ Metric.closedBall (0 : PlaneCoord) ((1 / 5 : ℝ) * Real.exp (-1)) ↔
      1 ≤ y 1 - 0
    rw [Metric.mem_closedBall, dist_zero_right, norm_endChange]
    constructor
    · intro hle
      have : Real.exp (-y 1) ≤ Real.exp (-1) := by linarith
      have := Real.exp_le_exp.mp this
      linarith
    · intro hle
      have : Real.exp (-y 1) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      linarith
  · intro z hz
    have hcl : z ∈ Metric.closedBall (0 : PlaneCoord) ((1 / 5 : ℝ) * Real.exp (-1)) := by
      have h1 := hz.1
      change z ∈ closure (Metric.closedBall (0 : PlaneCoord) ((1 / 5 : ℝ) * Real.exp (-1))) at h1
      rwa [Metric.isClosed_ball.closure_eq] at h1
    have hnb : z ∉ Metric.ball (0 : PlaneCoord) ((1 / 5 : ℝ) * Real.exp (-1)) := by
      intro hb
      have hint : z ∈ interior (Metric.closedBall (0 : PlaneCoord) ((1 / 5 : ℝ) * Real.exp (-1))) :=
        (Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall) hb
      exact hz.2 hint
    rw [Metric.mem_closedBall, dist_zero_right] at hcl
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hnb
    have hsph : ‖z‖ = (1 / 5 : ℝ) * Real.exp (-1) := le_antisymm hcl hnb
    let r₀ : ℝ := (1 / 5 : ℝ) * Real.exp (-1)
    have hr₀ : 0 < r₀ := by positivity
    let w : ℂ := ⟨z 0, z 1⟩
    have hw_abs : Complex.abs w = r₀ := by
      have hzn : Real.sqrt (z 0 ^ 2 + z 1 ^ 2) = r₀ := by
        have h' := hsph
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs] at h'
        exact h'
      rw [Complex.abs_apply, Complex.normSq_apply]
      simpa [w, sq] using hzn
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hw_abs
      linarith
    let y : PlaneCoord := !₂[-Complex.arg w / (2 * Real.pi), 1]
    refine ⟨y, ?_, ?_⟩
    · show y 1 - 0 = 1
      simp [y]
    · have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hθ : -2 * Real.pi * y 0 = Complex.arg w := by
        simp [y]; field_simp [h2pi]
      have hy1 : y 1 = 1 := by simp [y]
      change endChange y = z
      ext i
      fin_cases i
      · simp only [endChange, hy1, hθ, Matrix.cons_val_zero]
        have hc := Complex.cos_arg hw_ne
        rw [hw_abs] at hc
        change r₀ * Real.cos (Complex.arg w) = z 0
        rw [hc]
        field_simp [hr₀.ne']
        rfl
      · simp only [endChange, hy1, hθ, Matrix.cons_val_one, Matrix.head_cons]
        have hs := Complex.sin_arg w
        rw [hw_abs] at hs
        change r₀ * Real.sin (Complex.arg w) = z 1
        rw [hs]
        field_simp [hr₀.ne']
        rfl

theorem torusBubbleEnd_admissible (cIdx : Bool × Bool) :
    (torusBubbleEnd cIdx).Admissible 6 (1 / 2) where
  collar_gluing := torusBubbleEnd_validCollarGluing cIdx
  elliptic := ⟨fun _ _ _ _ => contDiffOn_const, fun _ _ _ => contDiffOn_const, fun y _ ξ hξ =>
    cylindricalDbar_symbol_bijective (by positivity) (fun _ => stdJ) _ _ _ y stdJ_sq hξ⟩
  periodic_A _ _ _ := rfl
  periodic_B _ _ := rfl
  limit_elliptic _ ξ hξ := by
    have hsym : ξ 0 • bubbleLimit.a₀ 0 + ξ 1 • bubbleLimit.a₁ 0 =
        bubbleOp.symbol 0 ξ := by
      unfold ChartFirstOrder.symbol bubbleOp bubbleLimit cylindricalDbar
      simp [Fin.sum_univ_two, smul_smul]
    change Function.Bijective (ξ 0 • bubbleLimit.a₀ 0 + ξ 1 • bubbleLimit.a₁ 0).mulVec
    rw [hsym]
    exact cylindricalDbar_symbol_bijective (by positivity) (fun _ => stdJ) _ _ _ 0 stdJ_sq hξ
  converges_a₁ i j n _ ε hε := by
    refine ⟨0, fun y _ _ => ?_⟩
    show ‖iteratedFDeriv ℝ n (fun z : PlaneCoord =>
      bubbleOp.A z 1 i j - bubbleLimit.a₁ (z 0) i j) y‖ ≤ ε
    have hzero : (fun z : PlaneCoord => bubbleOp.A z 1 i j - bubbleLimit.a₁ (z 0) i j) =
        fun _ => (0 : ℝ) := by
      ext z; simp [bubbleOp, bubbleLimit, cylindricalDbar]
    rw [hzero, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
    exact hε.le
  converges_a₀ i j n _ ε hε := by
    refine ⟨0, fun y _ _ => ?_⟩
    show ‖iteratedFDeriv ℝ n (fun z : PlaneCoord =>
      bubbleOp.A z 0 i j - bubbleLimit.a₀ (z 0) i j) y‖ ≤ ε
    have hzero : (fun z : PlaneCoord => bubbleOp.A z 0 i j - bubbleLimit.a₀ (z 0) i j) =
        fun _ => (0 : ℝ) := by
      ext z; simp [bubbleOp, bubbleLimit, cylindricalDbar, smul_smul]
    rw [hzero, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
    exact hε.le
  converges_b i j n _ ε hε := by
    refine ⟨0, fun y _ _ => ?_⟩
    show ‖iteratedFDeriv ℝ n (fun z : PlaneCoord =>
      bubbleOp.B z i j - bubbleLimit.b (z 0) i j) y‖ ≤ ε
    have hzero : (fun z : PlaneCoord => bubbleOp.B z i j - bubbleLimit.b (z 0) i j) =
        fun _ => (0 : ℝ) := by
      ext z; simp [bubbleOp, bubbleLimit, cylindricalDbar]
    rw [hzero, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
    exact hε.le
  spectral := by
    refine ⟨stdJ_sq, fun _ => ⟨rfl, rfl, rfl⟩, ?_, bubbleAsympOp_spec.2, 1, by norm_num, ?_⟩
    · intro u z
      rw [bubbleAsympOp_spec.1]
      have ha1 : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
          (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        have hmul : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
          rw [smul_mul_smul_comm, one_mul]; norm_num
        exact Matrix.inv_eq_right_inv hmul
      have hvec : ∀ (t : ℝ) (v wv : EuclideanSpace ℝ (Fin 2)),
          eucMulVec (bubbleLimit.a₁ t)⁻¹
            (eucMulVec (bubbleLimit.a₀ t) wv + eucMulVec (bubbleLimit.b t) v) =
          (2 * Real.pi)⁻¹ • stdJLinear wv := by
        intro t v wv
        ext i
        simp only [bubbleLimit, ha1, eucMulVec, stdJLinear, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.zero_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
          PiLp.add_apply, PiLp.smul_apply, WithLp.equiv_symm_pi_apply, WithLp.equiv_pi_apply,
          Equiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          zero_mul, mul_zero, add_zero]
        ring
      constructor
      · rintro ⟨w, hw, hae⟩
        refine ⟨w, hw, ?_⟩
        filter_upwards [hae] with t ht
        dsimp only [torusBubbleEnd]
        rw [ht, hvec]
      · rintro ⟨w, hw, hae⟩
        refine ⟨w, hw, ?_⟩
        filter_upwards [hae] with t ht
        dsimp only [torusBubbleEnd] at ht
        rw [ht, hvec]
    · intro i j n _
      refine ⟨0, fun y _ => ?_⟩
      show ‖iteratedFDeriv ℝ n (fun z : PlaneCoord =>
        bubbleOp.B z i j - (0 : Matrix (Fin 2) (Fin 2) ℝ) i j) y‖ ≤ _
      have hzero : (fun z : PlaneCoord =>
          bubbleOp.B z i j - (0 : Matrix (Fin 2) (Fin 2) ℝ) i j) = fun _ => (0 : ℝ) := by
        ext z; simp [bubbleOp, cylindricalDbar]
      rw [hzero, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
      simp

/-- Operator gluing identity between `coreDbar` and `bubbleOp` along `endChange` and `endTgtFrame`. -/
private theorem torusBubbleData_glue_natural {E : Type} [Fintype E]
    (cIdx : E → Bool × Bool)
    (hdisj : Pairwise fun e₁ e₂ : E =>
      Disjoint (torusBubbleEnd (cIdx e₁)).filledDiscSurf (torusBubbleEnd (cIdx e₂)).filledDiscSurf) :
    (torusData E (fun e => torusBubbleEnd (cIdx e))).EndOperatorsGlue := by
  let D := torusData E (fun e => torusBubbleEnd (cIdx e))
  intro e sc se hsc _ hmatch y hy
  have hmemT : endChange y ∈ D.puncturedTarget (cIdx e) :=
    D.change_collar_mem_puncturedTarget_of_gluing
      (fun e' => torusBubbleEnd_validCollarGluing (cIdx e')) hdisj e hy
  have hopenT : IsOpen (D.puncturedTarget (cIdx e)) :=
    torusData_isOpen_puncturedTarget E (fun e' => torusBubbleEnd (cIdx e')) (cIdx e)
  have hdiff_sc : DifferentiableAt ℝ sc (endChange y) :=
    ((hsc 1).differentiableOn (by norm_num)).differentiableAt (hopenT.mem_nhds hmemT)
  have hloc : (sc ∘ endChange) =ᶠ[nhds y] se := by
    filter_upwards [(torusBubbleEnd (cIdx e)).isOpen_collar.mem_nhds hy] with z hz
    simpa [D, torusData, torusBubbleEnd] using hmatch z hz
  have hfd_se : fderiv ℝ se y = (fderiv ℝ sc (endChange y)).comp (fderiv ℝ endChange y) := by
    rw [← hloc.fderiv_eq]
    exact fderiv_comp y hdiff_sc (hasFDerivAt_endChange y).differentiableAt
  let r : ℝ := (1 / 5 : ℝ) * Real.exp (-y 1)
  let c : ℝ := Real.cos (-2 * Real.pi * y 0)
  let s : ℝ := Real.sin (-2 * Real.pi * y 0)
  have hd0 : fderiv ℝ endChange y (planeDir 0) =
      (2 * Real.pi * r * s) • planeDir 0 + (-(2 * Real.pi * r * c)) • planeDir 1 := by
    rw [(hasFDerivAt_endChange y).fderiv]
    ext i
    fin_cases i <;> simp [r, c, s, planeDir, EuclideanSpace.single_apply]
  have hd1 : fderiv ℝ endChange y (planeDir 1) =
      (-(r * c)) • planeDir 0 + (-(r * s)) • planeDir 1 := by
    rw [(hasFDerivAt_endChange y).fderiv]
    ext i
    fin_cases i <;> simp [r, c, s, planeDir, EuclideanSpace.single_apply]
  let d0 : Fin 2 → ℝ := fderiv ℝ sc (endChange y) (planeDir 0)
  let d1 : Fin 2 → ℝ := fderiv ℝ sc (endChange y) (planeDir 1)
  have hse0 : fderiv ℝ se y (planeDir 0) =
      (2 * Real.pi * r * s) • d0 + (-(2 * Real.pi * r * c)) • d1 := by
    rw [hfd_se, ContinuousLinearMap.comp_apply, hd0, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  have hse1 : fderiv ℝ se y (planeDir 1) =
      (-(r * c)) • d0 + (-(r * s)) • d1 := by
    rw [hfd_se, ContinuousLinearMap.comp_apply, hd1, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hexp : (5 * Real.exp (y 1)) * r = 1 := by
    dsimp only [r]
    have : Real.exp (y 1) * Real.exp (-y 1) = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  let e0 := (bubbleOp.applySmooth se y) 0
  let e1 := (bubbleOp.applySmooth se y) 1
  have he0 : e0 = (1 / 2 : ℝ) * (-(r * c) * d0 0 - (r * s) * d1 0 -
      (r * s) * d0 1 + (r * c) * d1 1) := by
    simp only [e0, ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, bubbleOp, cylindricalDbar,
      Fin.sum_univ_two, hse0, hse1, stdJ, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ite_true, ite_false, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
    field_simp [hpi]
    ring
  have he1 : e1 = (1 / 2 : ℝ) * (-(r * c) * d0 1 - (r * s) * d1 1 +
      (r * s) * d0 0 - (r * c) * d1 0) := by
    simp only [e1, ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, bubbleOp, cylindricalDbar,
      Fin.sum_univ_two, hse0, hse1, stdJ, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ite_true, ite_false, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
    field_simp [hpi]
    ring
  change coreDbar.applySmooth sc (endChange y) = (endTgtFrame y).mulVec (bubbleOp.applySmooth se y)
  ext i
  fin_cases i
  · have hlhs : coreDbar.applySmooth sc (endChange y) 0 = (1 / 2 : ℝ) * d0 0 - (1 / 2 : ℝ) * d1 1 := by
      simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, coreDbar, stdJ, d0, d1,
        Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.add_apply, smul_eq_mul, ite_true, ite_false,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add, one_mul]
      ring
    have hrhs : (endTgtFrame y).mulVec (bubbleOp.applySmooth se y) 0 =
        (5 * Real.exp (y 1)) * (-c) * e0 + (5 * Real.exp (y 1)) * s * e1 := by
      simp only [endTgtFrame, stdJ, c, s, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        smul_eq_mul, ite_true, ite_false, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, sub_zero, zero_sub, neg_neg]
      ring
    change coreDbar.applySmooth sc (endChange y) 0 =
      (endTgtFrame y).mulVec (bubbleOp.applySmooth se y) 0
    rw [hlhs, hrhs, he0, he1]
    linear_combination -(1 / 2 * (d0 0 - d1 1)) * ((c ^ 2 + s ^ 2) * hexp + hcs)
  · have hlhs : coreDbar.applySmooth sc (endChange y) 1 = (1 / 2 : ℝ) * d0 1 + (1 / 2 : ℝ) * d1 0 := by
      simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, coreDbar, stdJ, d0, d1,
        Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.add_apply, smul_eq_mul, ite_true, ite_false,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add, one_mul]
      ring
    have hrhs : (endTgtFrame y).mulVec (bubbleOp.applySmooth se y) 1 =
        (5 * Real.exp (y 1)) * (-s) * e0 + (5 * Real.exp (y 1)) * (-c) * e1 := by
      simp only [endTgtFrame, stdJ, c, s, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        smul_eq_mul, ite_true, ite_false, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, sub_zero, zero_sub, neg_neg]
    change coreDbar.applySmooth sc (endChange y) 1 =
      (endTgtFrame y).mulVec (bubbleOp.applySmooth se y) 1
    rw [hlhs, hrhs, he0, he1]
    linear_combination -(1 / 2 * (d0 1 + d1 0)) * ((c ^ 2 + s ^ 2) * hexp + hcs)

/-- Helper: every point of `filledDisc` of `torusBubbleEnd` lies inside `Metric.ball 0 (1/4)`. -/
private theorem torusBubbleEnd_filledDisc_sub_ball (cIdx : Bool × Bool) :
    (torusBubbleEnd cIdx).filledDisc ⊆ Metric.ball (0 : PlaneCoord) (1 / 4) := by
  rintro z (hz | ⟨y, hy, rfl⟩)
  · rw [Metric.mem_ball, dist_zero_right]
    have hz' : ‖z‖ ≤ (1 / 5 : ℝ) * Real.exp (-1) := by
      simpa [torusBubbleEnd, Metric.mem_closedBall, dist_zero_right] using hz
    have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · rw [Metric.mem_ball, dist_zero_right]
    change ‖endChange y‖ < 1 / 4
    rw [norm_endChange]
    have hpos : 0 < y 1 := by
      simpa [torusBubbleEnd, CylinderRegion.collarStrip, CylinderRegion.distance] using hy.1
    have hexp : Real.exp (-y 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith

/-- Valid 1-ended punctured 2-torus datum with a single full period-one cylindrical bubble end. -/
def puncturedTorusData : CylindricalEllipticData (Fin 2) :=
  torusData Unit (fun _ => torusBubbleEnd (false, false))

/-- **Positive regression 2 (1-ended punctured surface)**:
the 1-punctured 2-torus `puncturedTorusData` with excised inner disc and full period-one
cylindrical bubble end satisfies the full repaired `Admissible` contract. -/
theorem puncturedTorusData_admissible : puncturedTorusData.Admissible 6 (1 / 2) (1 / 2) where
  order := by norm_num [IsStandingOrder]
  openOverlaps := torusChartSystem_hasOpenOverlaps
  smoothAtlas := torusChartSystem_isSmoothAtlas
  separatedAtlas := torusChartSystem_isSeparatedAtlas
  smoothSrc := trivialCocycle_isSmooth
  smoothTgt := trivialCocycle_isSmooth
  core_elliptic _ := coreDbar_smoothEllipticOn _
  natural := torusData_natural Unit (fun _ => torusBubbleEnd (false, false))
  glue_natural := torusBubbleData_glue_natural (fun _ : Unit => (false, false))
    (fun e₁ e₂ hne => (hne (Subsingleton.elim (α := Unit) e₁ e₂)).elim)
  ends _ := torusBubbleEnd_admissible (false, false)
  ends_disjoint := fun e₁ e₂ hne => (hne (Subsingleton.elim (α := Unit) e₁ e₂)).elim
  weights :=
    @admissibleEndWeights_of_isEmpty _ ⟨fun ⟨_, h⟩ => h⟩ _ _ _
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- Chart assignment for the 2-end punctured torus: end `false` at `(0,0)`, end `true` at `(1/2,1/2)`. -/
private def twoEndChart : Bool → Bool × Bool
  | false => (false, false)
  | true => (true, true)

private theorem twoEnd_filledDiscSurf_disjoint :
    Pairwise fun b₁ b₂ : Bool =>
      Disjoint (torusBubbleEnd (twoEndChart b₁)).filledDiscSurf
        (torusBubbleEnd (twoEndChart b₂)).filledDiscSurf := by
  have hdisj : Disjoint (torusBubbleEnd (false, false)).filledDiscSurf
      (torusBubbleEnd (true, true)).filledDiscSurf := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hb₁ := torusBubbleEnd_filledDisc_sub_ball (false, false) hz₁
    have hb₂ := torusBubbleEnd_filledDisc_sub_ball (true, true) hz₂
    rw [Metric.mem_ball, dist_zero_right] at hb₁ hb₂
    have h0₁ : |z₁ 0| < 1 / 4 := lt_of_le_of_lt (abs_apply_le_norm z₁ 0) hb₁
    have h0₂ : |z₂ 0| < 1 / 4 := lt_of_le_of_lt (abs_apply_le_norm z₂ 0) hb₂
    have hfst : ((chartCenter0 (true, true) + z₂ 0 : ℝ) : AddCircle (1 : ℝ)) =
        ((chartCenter0 (false, false) + z₁ 0 : ℝ) : AddCircle (1 : ℝ)) := congrArg Prod.fst heq
    obtain ⟨k, hk⟩ := (addCircle_eq_iff _ _).mp hfst
    have hk' : z₁ 0 - (1 / 2 + z₂ 0) = (k : ℝ) := by
      simpa [chartCenter0] using hk
    have ha1 := abs_lt.mp h0₁
    have ha2 := abs_lt.mp h0₂
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
    have hk_lt : (k : ℝ) < 0 := by linarith
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk2 : k < 0 := by exact_mod_cast hk_lt
    omega
  intro b₁ b₂ hne
  cases b₁ <;> cases b₂
  · exact (hne rfl).elim
  · exact hdisj
  · exact hdisj.symm
  · exact (hne rfl).elim

/-- Valid 2-ended punctured 2-torus datum with two pairwise disjoint full period-one bubble ends
at `(0, 0)` and `(1/2, 1/2)`. -/
def twoEndPuncturedTorusData : CylindricalEllipticData (Fin 2) :=
  torusData Bool (fun b => torusBubbleEnd (twoEndChart b))

/-- **Positive regression 3 (multi-end punctured surface with non-vacuous `ends_disjoint`)**:
the 2-punctured 2-torus `twoEndPuncturedTorusData` satisfies the full repaired `Admissible`
contract. -/
theorem twoEndPuncturedTorusData_admissible :
    twoEndPuncturedTorusData.Admissible 6 (1 / 2) (1 / 2) where
  order := by norm_num [IsStandingOrder]
  openOverlaps := torusChartSystem_hasOpenOverlaps
  smoothAtlas := torusChartSystem_isSmoothAtlas
  separatedAtlas := torusChartSystem_isSeparatedAtlas
  smoothSrc := trivialCocycle_isSmooth
  smoothTgt := trivialCocycle_isSmooth
  core_elliptic _ := coreDbar_smoothEllipticOn _
  natural := torusData_natural Bool (fun b => torusBubbleEnd (twoEndChart b))
  glue_natural := torusBubbleData_glue_natural twoEndChart twoEnd_filledDiscSurf_disjoint
  ends b := torusBubbleEnd_admissible (twoEndChart b)
  ends_disjoint := twoEnd_filledDiscSurf_disjoint
  weights :=
    @admissibleEndWeights_of_isEmpty _ ⟨fun ⟨_, h⟩ => h⟩ _ _ _
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

end PuncturedCoreRegression

end ImplicitAtlas.Full.EL
end
