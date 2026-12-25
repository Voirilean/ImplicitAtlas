import Mathlib
import ImplicitAtlas.Impl.Full.DM.BufferedCousinDecomposition.Cech

/-!
# Local fields of a Čech decomposition on the working cover

The local coefficients of holomorphic fields on the normalization cover which vanish at the special
points are admissible unknowns of the linear problem, and a Čech decomposition of a cocycle reads
back, chart by chart, as a decomposition of the datum.

Kodaira–Spencer, Acta Math. 100 (1958); Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} {D : WorkingCover F b}

/-- The unknowns read off local fields on the normalization cover; no base displacement. -/
def readSol (C : NormalizationCharts D) (w : NI D → (F.obj b).val.curve.N → ℂ) : Sol D where
  v := 0
  w i := localField C (pi D i) (w (pi D i))
  u j := localField C (xi D j) (w (xi D j))
  uy j := localField C (yi D j) (w (yi D j))

/-- `z` is the combination `∑ t a * K a` up to the coboundary of the unknowns `x`. -/
def DecompEq {m : ℕ} (z : Dat D) (K : Fin m → Dat D) (t : Fin m → ℂ) (x : Sol D) : Prop :=
  (∀ i j, ∀ z' ∈ D.Ov i j,
    z.θ i j z' = (∑ a, t a * (K a).θ i j z') + D.δw x.w i j z') ∧
  (∀ i j, ∀ z' ∈ D.Ax i j,
    z.θx i j z' = (∑ a, t a * (K a).θx i j z') + D.δx x.w x.u i j z') ∧
  (∀ i j, ∀ z' ∈ D.Ay i j,
    z.θy i j z' = (∑ a, t a * (K a).θy i j z') + D.δy x.w x.uy i j z')

private theorem sum_div_read {m : ℕ} (t A : Fin m → ℂ) (p q f : ℂ) :
    ((∑ a, t a * A a) + (p - q)) / f = (∑ a, t a * (A a / f)) + (p / f - q / f) := by
  rw [add_div, sub_div, Finset.sum_div]
  simp only [mul_div_assoc]

/-- **Readback of local fields and of a Čech decomposition.** -/
theorem local_transport (C : NormalizationCharts D)
    (s : Fin (n + 2 * (F.obj b).val.curve.numNodes) → (F.obj b).val.curve.N)
    (hs : Set.range s = specialSet F b) :
    (∀ w : NI D → (F.obj b).val.curve.N → ℂ,
      (∀ i, FieldOn (D := D) s (C.U i) (w i)) → D.Adm (readSol C w)) ∧
    (∀ (m : ℕ) (θ : NI D → NI D → (F.obj b).val.curve.N → ℂ)
      (κ : Fin m → NI D → NI D → (F.obj b).val.curve.N → ℂ)
      (t : Fin m → ℂ) (w : NI D → (F.obj b).val.curve.N → ℂ)
      (z : Dat D), SameData z (readDat C θ) →
      (∀ i j, ∀ x ∈ C.U i ∩ C.U j, θ i j x =
        (∑ a, t a * κ a i j x) + (w j x - w i x)) →
      DecompEq z (fun a => readDat C (κ a)) t (readSol C w)) := by
  constructor
  · intro w hw
    -- the local coefficient of a field is holomorphic on the whole disc
    have hhol : ∀ i : NI D, DifferentiableOn ℂ (localField C i (w i))
        (ball (0 : ℂ) (radius D i)) := by
      intro i
      refine ((holField_iff C i (C.U i) (C.isOpen i) Subset.rfl _).1 (hw i).1).mono
        fun z hz => ⟨hz, C.p_mem i z hz⟩
    -- and it vanishes at a special centre
    have hzero : ∀ i : NI D, (0 : ℂ) ∈ ball (0 : ℂ) (radius D i) →
        C.p i 0 ∈ specialSet F b → localField C i (w i) 0 = 0 := by
      intro i h0 hsp
      rw [← hs] at hsp
      obtain ⟨k, hk⟩ := hsp
      have h := (hw i).2 k (by rw [hk]; exact C.p_mem i 0 h0)
      unfold localField
      rw [← hk, h, zero_div]
    have hr : (0 : ℂ) ∈ ball (0 : ℂ) D.r := mem_ball_self (by linarith [D.r_lo])
    have hbranch : ∀ a : Fin D.δ × Bool, (0 : ℂ) ∈ ball (0 : ℂ) (radius D (.inr a)) →
        localField C (.inr a) (w (.inr a)) 0 = 0 := fun a h0 =>
      hzero _ h0 (Or.inl (C.center_branch a))
    refine ⟨⟨fun i => hhol (pi D i), fun i hmark => ?_⟩,
      fun j => ⟨hhol (xi D j), hbranch (j, true) (mem_ball_self ?_)⟩,
      fun j => ⟨hhol (yi D j), hbranch (j, false) (mem_ball_self ?_)⟩⟩
    · obtain ⟨k, hk⟩ := hmark
      refine hzero (pi D i) hr (Or.inr ⟨k, ?_⟩)
      have h1 : (F.realise b ((F.obj b).val.curve.ν (C.p (pi D i) 0))).val =
          (F.realise b ((F.obj b).val.mark k)).val := by
        rw [F.mark b k, ← hk b D.hbV]
        exact C.product_real i 0 hr
      exact ((F.realise b).injective (Subtype.ext h1)).symm
    · exact (norm_nonneg _).trans_lt (D.work_bound (D.hpO j)).1
    · exact (norm_nonneg _).trans_lt (D.work_bound (D.hpO j)).1
  · intro m θ κ t w z hz hθ
    -- the value of a datum of a cocycle at a point of a product chart
    have hread : ∀ (i : Fin D.m) (f : (F.obj b).val.curve.N → ℂ) (z' : ℂ),
        localField C (pi D i) f z' = f (C.p (pi D i) z') / factor C (pi D i) (C.p (pi D i) z') :=
      fun _ _ _ => rfl
    have branch : ∀ (i : Fin D.m) (a : Fin D.δ × Bool) (z' H : ℂ),
        z' ∈ ball (0 : ℂ) D.r → H ∈ ball (0 : ℂ) (radius D (.inr a)) →
        C.p (pi D i) z' = C.p (.inr a) H → ∀ G' : ℂ,
        factor C (pi D i) (C.p (pi D i) z') = G' * factor C (.inr a) (C.p (pi D i) z') →
        localField C (pi D i) (θ (pi D i) (.inr a)) z' =
          (∑ l, t l * localField C (pi D i) (κ l (pi D i) (.inr a)) z') +
            (localField C (.inr a) (w (.inr a)) H / G' -
              localField C (pi D i) (w (pi D i)) z') := by
      intro i a z' H hz' hH hp G' hf
      have hi : C.p (pi D i) z' ∈ C.U (pi D i) := C.p_mem (pi D i) z' hz'
      have ha : C.p (pi D i) z' ∈ C.U (.inr a) := by
        rw [hp]
        exact C.p_mem _ H hH
      have h2 : localField C (.inr a) (w (.inr a)) H / G' =
          w (.inr a) (C.p (pi D i) z') / factor C (pi D i) (C.p (pi D i) z') := by
        unfold localField
        rw [← hp, hf, div_div, mul_comm]
      rw [h2]
      simp only [hread]
      rw [hθ _ _ _ ⟨hi, ha⟩, sum_div_read]
    refine ⟨fun i j z' hz' => ?_, fun i j z' hz' => ?_, fun i j z' hz' => ?_⟩
    · have hi : C.p (pi D i) z' ∈ C.U (pi D i) := C.p_mem (pi D i) z' hz'.1
      have hG : D.G i j z' ∈ ball (0 : ℂ) D.r := (D.Ov_spec hz').2.1
      have hp := C.overlap i j z' hz'
      have hj : C.p (pi D i) z' ∈ C.U (pi D j) := by
        rw [hp]
        exact C.p_mem (pi D j) _ hG
      have hf := (normalization_transport C).2.2.1 i j z' hz'
      have h2 : localField C (pi D j) (w (pi D j)) (D.G i j z') / deriv (D.G i j) z' =
          w (pi D j) (C.p (pi D i) z') / factor C (pi D i) (C.p (pi D i) z') := by
        unfold localField
        rw [← hp, hf, div_div, mul_comm]
      rw [hz.1 i j z' hz']
      show localField C (pi D i) (θ (pi D i) (pi D j)) z' =
        (∑ l, t l * localField C (pi D i) (κ l (pi D i) (pi D j)) z') +
          (localField C (pi D j) (w (pi D j)) (D.G i j z') / deriv (D.G i j) z' -
            localField C (pi D i) (w (pi D i)) z')
      rw [h2]
      simp only [hread]
      rw [hθ _ _ _ ⟨hi, hj⟩, sum_div_read]
    · rw [hz.2.1 i j z' hz']
      exact branch i (j, true) z' (D.Xb i j z') hz'.1
        (mem_ball_zero_iff.2 (D.work_bound hz'.2.1).1) (C.overlap_x i j z' hz') _
        ((normalization_transport C).2.2.2.1 i j z' hz')
    · rw [hz.2.2 i j z' hz']
      exact branch i (j, false) z' (D.Yb i j z') hz'.1
        (mem_ball_zero_iff.2 (D.work_bound hz'.2.1).2) (C.overlap_y i j z' hz') _
        ((normalization_transport C).2.2.2.2 i j z' hz')

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
end
