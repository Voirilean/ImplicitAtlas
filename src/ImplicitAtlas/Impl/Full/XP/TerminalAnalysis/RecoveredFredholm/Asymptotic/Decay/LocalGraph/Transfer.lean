import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalGraph.Model

/-!
# C.11.2: translating a square of the cylinder into the graph model

Pardon, arXiv:1309.2370v6, C.11.1–C.11.2.  A point at cylinder distance at least one from the
boundary has a whole unit square around it inside the open cylinder.  The translated solution
satisfies the graph equation at centre time, hence is a local disc of the conjugated complex
structure, and all norms transfer to the model with constants independent of the point, the
region and the order of the derivative.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace Topology

private theorem isCompact_unitSquare : IsCompact localSquare := by
  have hclosed : IsClosed localSquare :=
    (isClosed_Icc.preimage (by fun_prop : Continuous (fun x : PlaneCoord => x 0))).inter
      (isClosed_Icc.preimage (by fun_prop : Continuous (fun x : PlaneCoord => x 1)))
  have hbdd : Bornology.IsBounded localSquare := by
    refine (Metric.isBounded_closedBall (x := (0 : PlaneCoord)) (r := 2)).subset fun x hx => ?_
    have h0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx.1
    have h1 : x 1 ∈ Set.Icc (0 : ℝ) 1 := hx.2
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [h0.1, h0.2, h1.1, h1.2]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- A unit square around a point at distance at least one lies in the open cylinder. -/
private theorem translate_mem_interior (r : CylinderRegion) (x : PlaneCoord)
    (hd : 1 ≤ r.distance x) (q : PlaneCoord) (hq : q ∈ localSquare) :
    x + q - localCentre ∈ interior (cylinderDomain r) := by
  have hq1 : q 1 ∈ Set.Icc (0 : ℝ) 1 := hq.2
  have hy : (x + q - localCentre) 1 = x 1 + q 1 - 1 / 2 := by
    have hc : localCentre 1 = 1 / 2 := by simp [localCentre]
    show x 1 + q 1 - localCentre 1 = x 1 + q 1 - 1 / 2
    rw [hc]
  have hcont : Continuous (fun y : PlaneCoord => y 1) := by fun_prop
  cases r with
  | positive a =>
    have hd' : 1 ≤ x 1 - a := hd
    refine interior_maximal (t := {y : PlaneCoord | a < y 1}) (fun y hy' => ?_)
      (isOpen_lt continuous_const hcont) ?_
    · exact le_of_lt (α := ℝ) hy'
    · show a < (x + q - localCentre) 1
      rw [hy]
      linarith [hq1.1]
  | negative b =>
    have hd' : 1 ≤ b - x 1 := hd
    refine interior_maximal (t := {y : PlaneCoord | y 1 < b}) (fun y hy' => ?_)
      (isOpen_lt hcont continuous_const) ?_
    · exact le_of_lt (α := ℝ) hy'
    · show (x + q - localCentre) 1 < b
      rw [hy]
      linarith [hq1.2]
  | finite a b =>
    have hd' : 1 ≤ min (x 1 - a) (b - x 1) := hd
    have hda := hd'.trans (min_le_left _ _)
    have hdb := hd'.trans (min_le_right _ _)
    refine interior_maximal (t := {y : PlaneCoord | a < y 1 ∧ y 1 < b}) (fun y hy' => ?_)
      ((isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)) ?_
    · exact ⟨le_of_lt (α := ℝ) hy'.1, le_of_lt (α := ℝ) hy'.2⟩
    · show a < (x + q - localCentre) 1 ∧ (x + q - localCentre) 1 < b
      rw [hy]
      exact ⟨by linarith [hq1.1], by linarith [hq1.2]⟩

/-- Pardon C.11.1–2: local translation of a small solution into the graph model, with all
derivative norms and the `L²` norm transferred by uniform constants. -/
theorem graphDiscTransfer {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    (G : GraphDiscModel K R) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ e : ℝ, 0 < e → ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
    ∀ (r : CylinderRegion) (ξ : PlaneCoord → V),
      ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r)) →
      (∀ x ∈ cylinderDomain r, ‖ξ x‖ < ε) →
      (∀ x ∈ interior (cylinderDomain r),
      fderiv ℝ ξ x (planeDir 1) +
        K (x 0, ξ x) (fderiv ℝ ξ x (planeDir 0)) + R (x 0, ξ x) = 0) →
      ∀ x ∈ cylinderDomain r, 1 ≤ r.distance x →
        let f := fun q : PlaneCoord => G.emb (ξ (x + q - localCentre))
        (∀ q ∈ localSquare, ‖f q‖ < e) ∧
        IsLocalDisc (G.j (x 0)) (G.u + f) ∧
        (∀ k : ℕ, ‖iteratedFDeriv ℝ k ξ x‖ ≤ T * ‖iteratedFDeriv ℝ k f localCentre‖) ∧
        Real.sqrt (∫ q in localSquare, ‖f q‖ ^ 2) ≤
          T * Real.sqrt (∫ q in localSquare, ‖ξ (x + q - localCentre)‖ ^ 2) := by
  have hE : 0 ≤ ‖G.emb‖ := norm_nonneg _
  have hP : 0 ≤ ‖G.proj‖ := norm_nonneg _
  refine ⟨‖G.emb‖ + ‖G.proj‖ + 1, by linarith, fun e he => ?_⟩
  refine ⟨min δ (min G.η (e / (‖G.emb‖ + 1))),
    lt_min hδ (lt_min G.ηpos (div_pos he (by linarith))), min_le_left _ _, ?_⟩
  intro r ξ hξ hsmall hpde x _hx hd f
  have hmem : ∀ q ∈ localSquare, x + q - localCentre ∈ interior (cylinderDomain r) :=
    fun q hq => translate_mem_interior r x hd q hq
  have hsm : ∀ q ∈ localSquare,
      ContDiffAt ℝ ∞ (fun z : PlaneCoord => ξ (x + z - localCentre)) q := by
    intro q hq
    have h1 : ContDiffAt ℝ ∞ ξ (x + q - localCentre) :=
      hξ.contDiffAt (isOpen_interior.mem_nhds (hmem q hq))
    have h2 : ContDiffAt ℝ ∞ (fun z : PlaneCoord => x + z - localCentre) q :=
      (contDiffAt_const.add contDiffAt_id).sub contDiffAt_const
    exact h1.comp q h2
  have hbound : ∀ q ∈ localSquare,
      ‖ξ (x + q - localCentre)‖ < min δ (min G.η (e / (‖G.emb‖ + 1))) :=
    fun q hq => hsmall _ (interior_subset (hmem q hq))
  have hshift : (fun z : PlaneCoord => ξ (x + z - localCentre))
      = fun z => ξ (z + (x - localCentre)) := by
    funext z
    congr 1
    abel
  have hcentre : localCentre + (x - localCentre) = x := by abel
  have hsmf : ContDiffAt ℝ ∞ f localCentre :=
    G.emb.contDiff.comp_contDiffAt localCentre
      (hsm localCentre (interior_subset localCentre_interior))
  have hc0 : localCentre ∈ localSquare := interior_subset localCentre_interior
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    have h1 : ‖ξ (x + q - localCentre)‖ < e / (‖G.emb‖ + 1) :=
      lt_of_lt_of_le (hbound q hq) ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ‖ξ (x + q - localCentre)‖ * (‖G.emb‖ + 1) < e :=
      (lt_div_iff₀ (by linarith)).1 h1
    refine lt_of_le_of_lt (G.emb.le_opNorm _) ?_
    nlinarith [norm_nonneg (ξ (x + q - localCentre))]
  · refine G.graph_disc (x 0) (fun z => ξ (x + z - localCentre)) hsm (fun q hq => ?_) ?_
    · exact lt_of_lt_of_le (hbound q hq) ((min_le_right _ _).trans (min_le_left _ _))
    · intro q hq
      have hy := hpde _ (hmem q (interior_subset hq))
      have hd' : ∀ v : PlaneCoord,
          fderiv ℝ (fun z : PlaneCoord => ξ (x + z - localCentre)) q v
            = fderiv ℝ ξ (x + q - localCentre) v := by
        intro v
        rw [hshift, fderiv_comp_add_right]
        congr 2
        abel
      have ht : (x + q - localCentre) 0 = x 0 + (q 0 - 1 / 2) := by
        have hc : localCentre 0 = 1 / 2 := by simp [localCentre]
        show x 0 + q 0 - localCentre 0 = x 0 + (q 0 - 1 / 2)
        rw [hc]
        ring
      rw [hd', hd', ← ht]
      exact hy
  · intro k
    have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
    have htr : iteratedFDeriv ℝ k (fun z : PlaneCoord => ξ (x + z - localCentre)) localCentre
        = iteratedFDeriv ℝ k ξ x := by
      rw [hshift, iteratedFDeriv_comp_add_right, hcentre]
    have hpf : (fun z : PlaneCoord => ξ (x + z - localCentre)) = G.proj ∘ f := by
      funext z
      exact (G.leftInv _).symm
    rw [← htr, hpf, G.proj.iteratedFDeriv_comp_left hsmf hk]
    refine (G.proj.norm_compContinuousMultilinearMap_le _).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have hT : (0 : ℝ) ≤ ‖G.emb‖ + ‖G.proj‖ + 1 := by linarith
    have hcont : ContinuousOn (fun q : PlaneCoord => ‖ξ (x + q - localCentre)‖ ^ 2)
        localSquare := fun q hq =>
      ((hsm q hq).continuousAt.norm.pow 2).continuousWithinAt
    have hint : IntegrableOn (fun q : PlaneCoord =>
        (‖G.emb‖ + ‖G.proj‖ + 1) ^ 2 * ‖ξ (x + q - localCentre)‖ ^ 2) localSquare volume :=
      (hcont.integrableOn_compact isCompact_unitSquare).const_mul _
    have hle : ∫ q in localSquare, ‖f q‖ ^ 2 ≤ (‖G.emb‖ + ‖G.proj‖ + 1) ^ 2 *
        ∫ q in localSquare, ‖ξ (x + q - localCentre)‖ ^ 2 := by
      rw [← integral_mul_left]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => sq_nonneg _) hint
        (Filter.Eventually.of_forall fun q => ?_)
      have h : ‖f q‖ ≤ (‖G.emb‖ + ‖G.proj‖ + 1) * ‖ξ (x + q - localCentre)‖ :=
        (G.emb.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      show ‖f q‖ ^ 2 ≤ (‖G.emb‖ + ‖G.proj‖ + 1) ^ 2 * ‖ξ (x + q - localCentre)‖ ^ 2
      rw [← mul_pow]
      exact sq_le_sq' (le_trans (neg_nonpos.2 (mul_nonneg hT (norm_nonneg _)))
        (norm_nonneg _)) h
    refine (Real.sqrt_le_sqrt hle).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
end
