import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.TameL2

/-!
# Measurability and energy bounds for compositions on the unit disk
-/

noncomputable section
set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.AtlasFamily (disk CompactSq)

section Generic

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Y : κ → List (Fin 2) → PlaneCoord → ℝ}
  {O : Set (PlaneCoord × (κ → ℝ))} {F : PlaneCoord × (κ → ℝ) → ℝ}

lemma jet_nil_continuousOn {m : ℕ} (hj : Jets (disk 2) m Y) (hm : 3 ≤ m)
    (hy : ∀ z ∈ disk 2, point Y z ∈ O) (hF : ContDiffOn ℝ ∞ F O) :
    ContinuousOn (jet Y F []) (disk 2) :=
  (hF.continuousOn.comp (point_contDiffOn hj hm).continuousOn hy).congr
    fun z _ => jet_nil Y F z

lemma jet_aesm {m : ℕ} (hj : Jets (disk 2) m Y) (hm : 4 ≤ m) (hO : IsOpen O)
    (hy : ∀ z ∈ disk 2, point Y z ∈ O) (hF : ContDiffOn ℝ ∞ F O) (w : List (Fin 2))
    (hw : w.length ≤ m) : AEStronglyMeasurable (jet Y F w) (volume.restrict (disk 1)) := by
  have h2 : AEStronglyMeasurable (jet Y F w) (volume.restrict (disk 2)) := by
    cases w with
    | nil =>
      exact (jet_nil_continuousOn hj (by omega) hy hF).aestronglyMeasurable
        isOpen_ball.measurableSet
    | cons d w =>
      exact (jet_weak Y isOpen_ball hj hm hO hy hF d w
        (by simpa using hw)).2.1.aestronglyMeasurable
  exact h2.mono_measure (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl)

lemma sq_add_bound {a b : PlaneCoord → ℝ} {D : Set PlaneCoord}
    (ha : AEStronglyMeasurable a (volume.restrict D))
    (hb : AEStronglyMeasurable b (volume.restrict D))
    (ha2 : IntegrableOn (fun z => a z ^ 2) D volume)
    (hb2 : IntegrableOn (fun z => b z ^ 2) D volume) :
    IntegrableOn (fun z => (a z + b z) ^ 2) D volume ∧
      ∫ z in D, (a z + b z) ^ 2 ≤ 2 * (∫ z in D, a z ^ 2) + 2 * ∫ z in D, b z ^ 2 := by
  have hs : IntegrableOn (fun z => 2 * a z ^ 2 + 2 * b z ^ 2) D volume :=
    (ha2.const_mul 2).add (hb2.const_mul 2)
  have hle : ∀ z, (a z + b z) ^ 2 ≤ 2 * a z ^ 2 + 2 * b z ^ 2 := fun z => by
    nlinarith [sq_nonneg (a z - b z)]
  have hi : IntegrableOn (fun z => (a z + b z) ^ 2) D volume :=
    Integrable.mono' hs ((ha.add hb).pow 2) (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle z)
  refine ⟨hi, (integral_mono hi hs hle).trans (le_of_eq ?_)⟩
  rw [integral_add (ha2.const_mul 2) (hb2.const_mul 2), integral_mul_left, integral_mul_left]

lemma chart_sq {ι : Type} [Fintype ι] {k : ℕ} (hk : 6 ≤ k) (f : PlaneCoord → ι → ℝ)
    (G : ι → PlaneCoord × (κ → ℝ) → ℝ) (hO : IsOpen O) (hG : ∀ l, ContDiffOn ℝ ∞ (G l) O)
    (hj : Jets (disk 2) (k - 1) Y) (hy : ∀ z ∈ disk 2, point Y z ∈ O)
    (h0 : ∀ z ∈ disk 2, ∀ l, f z l = G l (point Y z)) {M : ℝ}
    (hb : Bounds (disk 1) (k - 1) M Y) (hM : 0 ≤ M) : ∃ a, CompactSq (k - 1) f a := by
  have hsub : closedBall (0 : PlaneCoord) 1 ⊆ disk 2 := closedBall_subset_ball (by norm_num)
  refine (compactSq_of_jets (k - 1) f (fun l w => jet Y (G l) w) ?_ ?_ ?_ ?_).imp
    fun a h => h.1
  · intro z hz l
    exact (h0 z hz l).trans (jet_nil Y (G l) z).symm
  · intro l
    exact jet_nil_continuousOn hj (by omega) hy (hG l)
  · intro l w hw d
    exact jet_weak Y isOpen_ball hj (by omega) hO hy (hG l) d w hw
  · intro l w hw
    have hK : IsCompact (point Y '' closedBall (0 : PlaneCoord) 1) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((point_contDiffOn hj (by omega)).continuousOn.mono hsub)
    exact jet_integrable isOpen_ball hj (by omega) isOpen_ball.measurableSet
      (ball_subset_ball (by norm_num)) measure_ball_lt_top hb hM hO hy (hG l) hK
      (image_subset_iff.2 fun z hz => hy z (hsub hz))
      (fun z hz => ⟨z, ball_subset_closedBall hz, rfl⟩) w hw

end Generic

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks
end
