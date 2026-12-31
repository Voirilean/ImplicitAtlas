import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.TameL2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Buffer.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet

/-!
# Jets of a function satisfying `CompactSq`

Up to order `k - 2` the classical derivatives on `disk 2` are used; above that order the weak
jets supplied by `CompactSq`.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.AtlasFamily (disk CompactSq)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
  (chartWeakDeriv_of_contDiffOn)

/-- Iterated classical directional derivatives; the last letter of the word acts first. -/
def dword (f : PlaneCoord → ℝ) : List (Fin 2) → PlaneCoord → ℝ
  | [] => f
  | d :: w => fun z => fderiv ℝ (dword f w) z (planeDir d)

lemma dword_contDiffOn {f : PlaneCoord → ℝ} {n : ℕ} (hf : ContDiffOn ℝ n f (disk 2)) :
    ∀ (w : List (Fin 2)) (l : ℕ), l + w.length ≤ n → ContDiffOn ℝ l (dword f w) (disk 2)
  | [], l, h => hf.of_le (by exact_mod_cast (show l ≤ n by simpa using h))
  | d :: w, l, h => by
    have h1 : ContDiffOn ℝ ((l + 1 : ℕ)) (dword f w) (disk 2) :=
      dword_contDiffOn hf w (l + 1) (by simp only [List.length_cons] at h; omega)
    have h2 : ContDiffOn ℝ l (fderiv ℝ (dword f w)) (disk 2) :=
      h1.fderiv_of_isOpen isOpen_ball (by push_cast; exact le_rfl)
    exact h2.clm_apply contDiffOn_const

theorem compactSq_jets {n k : ℕ} (hk : 6 ≤ k) {u : PlaneCoord → Fin n → ℝ} {a : ℝ}
    (h : CompactSq k u a) :
    ∃ A : Fin n → List (Fin 2) → PlaneCoord → ℝ,
      (∀ r, ContDiffOn ℝ ((k - 2 : ℕ)) (fun z => u z r) (disk 2)) ∧
      (∀ r w, w.length + 2 ≤ k → A r w = dword (fun z => u z r) w) ∧
      (∀ r w, w.length + 1 ≤ k → ∀ d,
        chartWeakDeriv (disk 2) (planeDir d) (A r w) (A r (d :: w))) ∧
      (∀ r w, w.length ≤ k → IntegrableOn (fun z => A r w z ^ 2) (disk 1) volume ∧
        ∫ z in disk 1, A r w z ^ 2 ≤ a) := by
  have hC : ∀ r, ContDiffOn ℝ ((k - 2 : ℕ)) (fun z => u z r) (disk 2) := fun r =>
    contDiffOn_pi.1 (Residual.Diff.Core.Buffer.Basic.proved n k hk u a h (k - 2) (by omega)) r
  obtain ⟨_, J, hJ, hfin, ha⟩ := h
  have hU : IsOpen (disk 2) := isOpen_ball
  have hstep : ∀ (r : Fin n) (w : List (Fin 2)) (d : Fin 2), w.length + 1 ≤ k →
      chartWeakDeriv (disk 2) (planeDir d) (fun z => J w z r) (fun z => J (d :: w) z r) := by
    intro r w d hw
    obtain ⟨h', hw', hd'⟩ := hJ (d :: w) (by simpa using hw)
    have he : h' =ᵐ[volume.restrict (disk 2)] J w :=
      Fibres.Insert.chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl hw' (hJ w (by omega))
    have hv := (Fibres.Insert.chartWeakCovDeriv_zero_iff d h' (J (d :: w))).mp hd' r
    exact Fibres.Insert.chartWeakDeriv_congr
      (he.mono fun x hx => congrFun hx r) EventuallyEq.rfl hv
  have hlow : ∀ (r : Fin n) (w : List (Fin 2)), w.length + 2 ≤ k →
      (fun z => J w z r) =ᵐ[volume.restrict (disk 2)] dword (fun z => u z r) w := by
    intro r w
    induction w with
    | nil =>
      intro _
      have h0 : u =ᵐ[volume.restrict (disk 2)] J [] := hJ [] (Nat.zero_le _)
      exact h0.mono fun x hx => (congrFun hx r).symm
    | cons d w ih =>
      intro hw
      simp only [List.length_cons] at hw
      have h1 := Fibres.Insert.chartWeakDeriv_congr (ih (by omega)) EventuallyEq.rfl
        (hstep r w d (by omega))
      have hc : ContDiffOn ℝ 1 (dword (fun z => u z r) w) (disk 2) := by
        have := dword_contDiffOn (hC r) w 1 (by omega)
        exact_mod_cast this
      exact chartWeakDeriv.ae_unique hU h1 (chartWeakDeriv_of_contDiffOn hU hc d)
  set A : Fin n → List (Fin 2) → PlaneCoord → ℝ := fun r w =>
    if w.length + 2 ≤ k then dword (fun z => u z r) w else fun z => J w z r with hA
  have hae : ∀ r w, (fun z => J w z r) =ᵐ[volume.restrict (disk 2)] A r w := by
    intro r w
    by_cases hw : w.length + 2 ≤ k
    · simp only [hA, if_pos hw]
      exact hlow r w hw
    · simp only [hA, if_neg hw]
      exact EventuallyEq.rfl
  refine ⟨A, hC, fun r w hw => ?_, fun r w hw d => ?_, ?_⟩
  · simp only [hA, if_pos hw]
  · exact Fibres.Insert.chartWeakDeriv_congr (hae r w) (hae r (d :: w)) (hstep r w d hw)
  intro r w hw
  have hsub : disk 1 ⊆ disk 2 := ball_subset_ball (by norm_num)
  have hae1 : ∀ (r : Fin n) (w : List (Fin 2)),
      (fun z => J w z r) =ᵐ[volume.restrict (disk 1)] A r w := fun r w =>
    ae_restrict_of_ae_restrict_of_subset hsub (hae r w)
  have hmeas : AEStronglyMeasurable (A r w) (volume.restrict (disk 1)) := by
    have hm2 : AEStronglyMeasurable (A r w) (volume.restrict (disk 2)) := by
      cases w with
      | nil =>
        have h0 : A r [] = fun z => u z r := by
          simp only [hA, List.length_nil, if_pos (show 0 + 2 ≤ k by omega), dword]
        rw [h0]
        exact (hC r).continuousOn.aestronglyMeasurable isOpen_ball.measurableSet
      | cons d w =>
        have hwd := Fibres.Insert.chartWeakDeriv_congr (hae r w) (hae r (d :: w))
          (hstep r w d (by simpa using hw))
        exact hwd.2.1.aestronglyMeasurable
    exact hm2.mono_measure (Measure.restrict_mono hsub le_rfl)
  -- the pointwise bound of one component by the jet norm
  have hle : ∀ᵐ z ∂(volume.restrict (disk 1)), A r w z ^ 2 ≤
      (∑ j ∈ Finset.range (k + 1), (pieceJets 0 u J z j) ^ 2) * Real.exp (2 * 0 * 0) := by
    have h0 : u =ᵐ[volume.restrict (disk 2)] J [] := hJ [] (Nat.zero_le _)
    filter_upwards [hae1 r w, ae_restrict_of_ae_restrict_of_subset hsub h0] with z hz hz0
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hterm : A r w z ^ 2 ≤ (pieceJets 0 u J z w.length) ^ 2 := by
      rw [← hz]
      cases w with
      | nil =>
        show J [] z r ^ 2 ≤ Real.sqrt (frameNormSq (u z - 0)) ^ 2
        rw [sub_zero, Real.sq_sqrt (by unfold frameNormSq; positivity), hz0]
        exact Finset.single_le_sum (f := fun i => J [] z i ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ r)
      | cons d w =>
        show J (d :: w) z r ^ 2 ≤ Real.sqrt (covTensorNormSq J (w.length + 1) z) ^ 2
        rw [Real.sq_sqrt (by unfold covTensorNormSq frameNormSq; positivity)]
        unfold covTensorNormSq
        have e : List.ofFn ((d :: w).get : Fin (w.length + 1) → Fin 2) = d :: w :=
          List.ofFn_get (d :: w)
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun v : Fin (w.length + 1) → Fin 2 => frameNormSq (J (List.ofFn v) z))
          (fun v _ => by unfold frameNormSq; positivity)
          (Finset.mem_univ ((d :: w).get : Fin (w.length + 1) → Fin 2)))
        dsimp only
        rw [e]
        exact Finset.single_le_sum (f := fun i => J (d :: w) z i ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ r)
    refine hterm.trans (Finset.single_le_sum
      (f := fun j => (pieceJets 0 u J z j) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_range.2 (by omega)))
  have hnorm : ∀ᵐ z ∂(volume.restrict (disk 1)), ‖A r w z ^ 2‖ ≤
      (∑ j ∈ Finset.range (k + 1), (pieceJets 0 u J z j) ^ 2) * Real.exp (2 * 0 * 0) :=
    hle.mono fun z hz => by rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hint : IntegrableOn (fun z => A r w z ^ 2) (disk 1) volume :=
    Integrable.mono' hfin (hmeas.pow 2) hnorm
  refine ⟨hint, ?_⟩
  have := integral_mono_ae hint hfin hle
  rw [ha]
  simpa [frameNormSq, weightedIntegral] using this

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks
end
