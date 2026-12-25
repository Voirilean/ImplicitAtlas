import ImplicitAtlas.Specs.Full.EL.CylindricalRealization
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Glue

/-!
# The bounded weak image of the operator on the weighted sections

Every section of the weighted source has a weak image in the weighted target, and its norm is
bounded by the norm of the section with a constant independent of the section.  The image on the
core charts is the operator applied to the weak first derivatives; on every end it is obtained from
the weak derivatives of the free constant plus the weighted remainder.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm

open MeasureTheory Set Filter Matrix
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open scoped ENNReal

theorem weakImageBound :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ),
      D.Admissible k δb δm →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ srcSections D k δb δm, ∃ η ∈ tgtSections D k δb δm,
          IsWeakImage D δb δm s η ∧ tgtNorm D k δb δm η ≤ C * srcNorm D k s := by
  intro ι _ _ D k δb δm hD
  choose Cc hCc0 hCc using fun a : D.A => core_bound hD a
  choose Ce hCe0 hCe using fun e : D.E => end_bound hD e
  refine ⟨∑ a, Cc a + ∑ e, Ce e,
    add_nonneg (Finset.sum_nonneg fun a _ => hCc0 a) (Finset.sum_nonneg fun e _ => hCe0 e), ?_⟩
  intro s hs
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hs
  choose g hg using fun (a : D.A) (d : Fin 2) (i : ι) => exists_weakDeriv hD hs1 a d i
  obtain ⟨du, hdudef⟩ : ∃ du : D.A → Fin 2 → PlaneCoord → ι → ℝ,
      du = fun a d y i => g a d i y := ⟨_, rfl⟩
  have hdu : ∀ a d i, chartWeakDeriv (D.puncturedTarget a) (planeDir d) (fun y => s.1 a y i)
      (fun y => du a d y i) := fun a d i => by
    rw [hdudef]
    exact hg a d i
  choose ηe hηe using fun e : D.E => hCe e (s.2.1 e) (hs2 e) (s.2.2 e) (hs3 e)
  have hsub : ∀ a, D.puncturedCore a ⊆ D.puncturedTarget a := fun a y hy =>
    ⟨(D.S.relCompact_core a).2 (subset_closure hy.1), hy.2⟩
  have hcore : ∀ a, IsChartSobolevVec (D.puncturedCore a) (k - 1) 2
        (fun y => (D.op a).onJet y (s.1 a y) (fun d => du a d y)) ∧
      chartSobolevNormVec (D.puncturedCore a) (k - 1) 2
          (fun y => (D.op a).onJet y (s.1 a y) (fun d => du a d y)) ≤
        Cc a * chartSobolevNormVec (D.puncturedCore a) k 2 (s.1 a) := fun a =>
    hCc a (s.1 a) (hs1.2 a) (du a) fun d i =>
      ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.deriv_restrict
        (isOpen_puncturedCore hD a) (isOpen_punctured hD a) (hsub a) (hdu a d i)
  refine ⟨(fun a y => (D.op a).onJet y (s.1 a y) (fun d => du a d y), ηe),
    ⟨⟨core_compat hD hs1 hdu, fun a => (hcore a).1⟩, fun e => (hηe e).2.2.1, fun e => ?_⟩,
    ⟨fun a => ?_, fun e => (hηe e).2.1⟩, ?_⟩
  · obtain ⟨due, hdue, hηeq⟩ := (hηe e).1
    have h := collar_compat hD hs1 hdu e (srcEndExpr D δb δm s e) due hdue (hs4 e)
    refine h.mono fun y hy => ?_
    show _ = (D.endData e).tgtFrame y *ᵥ ηe e y
    rw [hηeq y]
    exact hy
  · have hell := hD.core_elliptic a
    have hT : D.puncturedTarget a ⊆ (D.S.chart a).target := fun y hy => hy.1
    exact weakEquation_of_weakDeriv (D.op a) (isOpen_punctured hD a)
      ⟨fun d i j m => (hell.1 d i j m).mono hT, fun i j m => (hell.2.1 i j m).mono hT,
        fun x hx => hell.2.2 x (hT hx)⟩
      (s.1 a) (du a) _ (hdu a) (Filter.Eventually.of_forall fun y => rfl)
  · obtain ⟨N, hN⟩ : ∃ N : D.A → ℝ,
        N = fun a => chartSobolevNormVec (D.puncturedCore a) k 2 (s.1 a) := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : D.E → ℝ, M = fun e =>
        (∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e) := ⟨_, rfl⟩
    have hN0 : ∀ a, 0 ≤ N a := fun a => by
      rw [hN]
      exact sobVec_nonneg _ _ _
    have hM0 : ∀ e, 0 ≤ M e := fun e => by
      rw [hM]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    have hsrc : srcNorm D k s = ∑ a, N a + ∑ e, M e := by
      rw [hN, hM]
      rfl
    have h1 : D.puncturedSobolevNorm (k - 1) 2
          (fun a y => (D.op a).onJet y (s.1 a y) (fun d => du a d y)) ≤
        (∑ a, Cc a) * ∑ a, N a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      refine (hcore a).2.trans ?_
      rw [hN]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun a _ => hCc0 a) (Finset.mem_univ a)) (sobVec_nonneg _ _ _)
    have h2 : ∑ e, endSobolevNormVec (D.endData e).region (k - 1)
          (tgtWeighted D δb δm
            (fun a y => (D.op a).onJet y (s.1 a y) (fun d => du a d y), ηe) e) ≤
        (∑ e, Ce e) * ∑ e, M e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      refine le_trans (hηe e).2.2.2 ?_
      have h3 : M e = (∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e) := by
        rw [hM]
      rw [← h3]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun e _ => hCe0 e) (Finset.mem_univ e)) (hM0 e)
    have hA : 0 ≤ ∑ a, Cc a := Finset.sum_nonneg fun a _ => hCc0 a
    have hB : 0 ≤ ∑ e, Ce e := Finset.sum_nonneg fun e _ => hCe0 e
    have hX : 0 ≤ ∑ a, N a := Finset.sum_nonneg fun a _ => hN0 a
    have hY : 0 ≤ ∑ e, M e := Finset.sum_nonneg fun e _ => hM0 e
    rw [hsrc]
    refine le_trans (add_le_add h1 h2) ?_
    have e : ((∑ a, Cc a) + ∑ e, Ce e) * (∑ a, N a + ∑ e, M e) =
        (∑ a, Cc a) * (∑ a, N a) + (∑ e, Ce e) * (∑ e, M e) +
          ((∑ a, Cc a) * (∑ e, M e) + (∑ e, Ce e) * ∑ a, N a) := by ring
    rw [e]
    exact le_add_of_nonneg_right (add_nonneg (mul_nonneg hA hY) (mul_nonneg hB hX))

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
