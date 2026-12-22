import ImplicitAtlas.Specs.Full.AN.NeumannCorrection

/-! Pardon, Propositions B.7.9 and C.7.7 conditional on B.7.7 and C.7.5. -/
namespace ImplicitAtlas.Full.AN
open Filter
open scoped Topology

variable {P Z : Type} (l : Filter P) (f : P → GluingFiber)
variable [Zero Z] (L : ∀ p, (f p).X → Z) (T : ∀ p, (f p).H →L[ℝ] (f p).X)

theorem corrected_of_approximate (ha : ApproximateEstimates l f L T) :
    CorrectedEstimates l f L T := by
  obtain ⟨⟨C,hC,hb⟩, ht, him⟩ := ha
  refine ⟨C*2, by positivity, ?_⟩
  filter_upwards [hb, ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)), him]
    with p hp he hi
  have hs : ‖neumannDefect (f p).D (T p)‖ < 1 / 2 := he
  have h1 : ‖neumannDefect (f p).D (T p)‖ < 1 := hs.trans (by norm_num)
  let hc := operatorConvergence_of_small (f p).D (T p) h1
  exact ⟨hc, (correctedOperator_bound _ _ hs.le hc).trans
    (mul_le_mul_of_nonneg_right hp (by norm_num)), correctedOperator_normalized _ _ _ hi h1⟩

end ImplicitAtlas.Full.AN
