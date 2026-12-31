import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyCoreCompose
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Measure

/-!
# Uniform finite-order data and measurability

`CentreSmooth` gives, at each finite order, a uniform neighbourhood `Hood q n ρ`
of the compact centre set with uniform derivative bounds. No uniform
neighbourhood is available at order `∞`, so the order is fixed to `k + 3`.
-/

noncomputable section
set_option maxHeartbeats 800000

open MeasureTheory Filter Metric Set Topology
open scoped ContDiff BigOperators ENNReal
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCompose

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Regular

section Open

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Union of all open sets on which `f` is `C^N`. -/
def regSet (N : ℕ) (f : F → G) : Set F :=
  ⋃₀ {W : Set F | IsOpen W ∧ ContDiffOn ℝ (N : WithTop ℕ∞) f W}

theorem isOpen_regSet (N : ℕ) (f : F → G) : IsOpen (regSet N f) :=
  isOpen_sUnion fun _ hW => hW.1

theorem contDiffOn_regSet (N : ℕ) (f : F → G) :
    ContDiffOn ℝ (N : WithTop ℕ∞) f (regSet N f) := by
  intro a ha
  obtain ⟨W, hW, haW⟩ := ha
  exact (hW.2.contDiffAt (hW.1.mem_nhds haW)).contDiffWithinAt

theorem mem_regSet (N : ℕ) {f : F → G} {a : F} (ha : ContDiffAt ℝ ∞ f a) :
    a ∈ regSet N f := by
  have hN : ContDiffAt ℝ (N : WithTop ℕ∞) f a := ha.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨u, hu, hcd⟩ := hN.contDiffOn le_rfl (fun h =>
    absurd (WithTop.coe_inj.1 h) (ENat.coe_ne_top N))
  exact ⟨interior u, ⟨isOpen_interior, hcd.mono interior_subset⟩, mem_interior_iff_mem_nhds.2 hu⟩

end Open

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {q n : ℕ}

/-- The compact centre set `(0, closedBall 0 1, 0, closedBall^q, 0, 0)`. -/
def centre (q n : ℕ) (P E : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (Args P E q n) :=
  (fun w : PlaneCoord × Mark q =>
      (((0 : P), w.1, (0 : E), w.2, (0 : Vec n), (0 : PlaneCoord →L[ℝ] Vec n)) : Args P E q n)) ''
    (closedBall (0 : PlaneCoord) 1 ×ˢ univ.pi fun _ : Fin q => closedBall (0 : PlaneCoord) 1)

theorem isCompact_centre : IsCompact (centre q n P E) := by
  refine ((isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _)).image ?_
  exact continuous_const.prod_mk (continuous_fst.prod_mk (continuous_const.prod_mk
    (continuous_snd.prod_mk (continuous_const.prod_mk continuous_const))))

theorem exists_disk_near {ρ : ℝ} (hρ : 0 ≤ ρ) {z : PlaneCoord}
    (hz : z ∈ ball (0 : PlaneCoord) (1 + ρ)) :
    ∃ z' ∈ closedBall (0 : PlaneCoord) 1, dist z z' ≤ ρ := by
  rw [mem_ball_zero_iff] at hz
  by_cases h : ‖z‖ ≤ 1
  · exact ⟨z, mem_closedBall_zero_iff.2 h, by simpa using hρ⟩
  · push_neg at h
    have hz0 : 0 < ‖z‖ := by linarith
    have hinv : ‖z‖⁻¹ * ‖z‖ = 1 := inv_mul_cancel₀ hz0.ne'
    have hle : ‖z‖⁻¹ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h.le (inv_nonneg.2 hz0.le)
      rw [mul_one, hinv] at this
      exact this
    refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, hinv]
    · have heq : z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z := by rw [sub_smul, one_smul]
      rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hle), sub_mul,
        one_mul, hinv]
      linarith

theorem hood_subset_cthickening {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Hood (P := P) (E := E) q n ρ ⊆ cthickening ρ (centre q n P E) := by
  rintro ⟨p, z, e, t, v, L⟩ ⟨hp, hz, he, ht, hv, hL⟩
  obtain ⟨z', hz', hdz⟩ := exists_disk_near hρ hz
  choose t' ht' hdt using fun j => exists_disk_near hρ (ht j)
  refine mem_cthickening_of_dist_le _
    (((0 : P), z', (0 : E), t', (0 : Vec n), (0 : PlaneCoord →L[ℝ] Vec n)) : Args P E q n) _ _
    ⟨(z', t'), ⟨hz', fun j _ => ht' j⟩, rfl⟩ ?_
  simp only [Prod.dist_eq, max_le_iff, dist_zero_right]
  exact ⟨hp.le, hdz, he.le, (dist_pi_le_iff hρ).2 hdt, hv.le, hL.le⟩

/-- Uniform finite-order data on one product neighbourhood. -/
theorem uniformData [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] (m k : ℕ)
    (A : Fin m → Args P E q n → Out n) (hA : ∀ i, CentreSmooth (A i)) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ i,
      ContDiffOn ℝ ((k + 3 : ℕ) : WithTop ℕ∞) (A i) (Hood (P := P) (E := E) q n ρ) ∧
      ∀ a ∈ Hood (P := P) (E := E) q n ρ, ∀ l : ℕ, l ≤ k + 1 →
        ‖iteratedFDeriv ℝ l (A i) a‖ ≤ C := by
  haveI := FiniteDimensional.proper_real (Args P E q n)
  let V : Set (Args P E q n) := ⋂ i, regSet (k + 3) (A i)
  have hVo : IsOpen V := isOpen_iInter_of_finite fun i => isOpen_regSet _ _
  have hVcd : ∀ i, ContDiffOn ℝ ((k + 3 : ℕ) : WithTop ℕ∞) (A i) V := fun i =>
    (contDiffOn_regSet (k + 3) (A i)).mono (iInter_subset (fun j => regSet (k + 3) (A j)) i)
  have hsub : centre q n P E ⊆ V := by
    rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    exact mem_iInter.2 fun i => mem_regSet _ (hA i z hz t (fun j => ht j (mem_univ j)))
  have hK : IsCompact (centre q n P E) := isCompact_centre
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hVo hsub
  have hKc : IsCompact (cthickening δ (centre q n P E)) := hK.cthickening
  have hHood : Hood (P := P) (E := E) q n δ ⊆ cthickening δ (centre q n P E) :=
    hood_subset_cthickening hδ.le
  have hbd : ∀ (i : Fin m) (l : Fin (k + 2)), ∃ C : ℝ,
      ∀ a ∈ cthickening δ (centre q n P E), ‖iteratedFDeriv ℝ l.val (A i) a‖ ≤ C := by
    intro i l
    refine hKc.exists_bound_of_continuousOn (f := fun a => iteratedFDeriv ℝ l.val (A i) a) ?_
    intro a ha
    have hat : ContDiffAt ℝ ((k + 3 : ℕ) : WithTop ℕ∞) (A i) a :=
      (hVcd i).contDiffAt (hVo.mem_nhds (hδV ha))
    have hl := l.isLt
    exact (hat.iteratedFDeriv_right (m := (0 : ℕ)) (i := l.val)
      (by exact_mod_cast (by omega : 0 + l.val ≤ k + 3))).continuousAt.continuousWithinAt
  choose C hC using hbd
  have hsum : 0 ≤ ∑ i, ∑ l, |C i l| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨δ, 1 + ∑ i, ∑ l, |C i l|, hδ, by linarith, fun i =>
    ⟨(hVcd i).mono (hHood.trans hδV), fun a ha l hl => ?_⟩⟩
  have h1 := hC i ⟨l, by omega⟩ a (hHood ha)
  have h2 : |C i ⟨l, by omega⟩| ≤ ∑ i, ∑ l, |C i l| :=
    (Finset.single_le_sum (f := fun l => |C i l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)).trans
      (Finset.single_le_sum (f := fun i => ∑ l, |C i l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  linarith [le_abs_self (C i ⟨l, by omega⟩)]

/-- Measurability of iterated derivatives of every order along a continuous curve. -/
theorem aesm_iteratedFDeriv [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (A : Args P E q n → Out n) (U : Set (Args P E q n)) (hA : ContinuousOn A U)
    (m : ℕ) (g : PlaneCoord → Args P E q n) (hg : ContinuousOn g (disk 1))
    (hgU : ∀ z ∈ disk 1, g z ∈ U)
    (v : Fin m → PlaneCoord → Args P E q n)
    (hv : ∀ r, AEStronglyMeasurable (v r) (volume.restrict (disk 1))) :
    AEStronglyMeasurable (fun z => iteratedFDeriv ℝ m A (g z) (fun r => v r z))
      (volume.restrict (disk 1)) :=
  Meas.aesm_iteratedFDeriv_curve (show IsOpen (disk 1) from isOpen_ball).measurableSet
    A U hA m g hg hgU v hv

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Regular
