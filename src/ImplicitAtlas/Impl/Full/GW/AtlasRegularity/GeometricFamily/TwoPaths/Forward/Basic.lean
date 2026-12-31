import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Forward.Uniform
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Forward.Control

/-! Uniform estimate for the forward insertion in Pardon's two-path comparison. -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Forward

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

/-- One neighbourhood and one coefficient bound for all nodes and derivatives.
The constant mode is acted on by the sum of the two transport errors. -/
theorem uniformCoefficients : UniformCoefficients := by
  classical
  intro I g hg
  let words : Finset (List (Fin 2)) :=
    (Finset.range (g.D.k + 1)).biUnion fun l =>
      Finset.univ.image (fun w : Fin l → Fin 2 => List.ofFn w)
  have hmem : ∀ w : List (Fin 2), w.length ≤ g.D.k → w ∈ words := by
    intro w hw
    simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨w.length, Nat.lt_succ_of_le hw, fun i => w.get i, List.ofFn_get w⟩
  let ι := Fin (Module.finrank ℝ I.V)
  let J := Fin g.D.N × Bool × ι × ι × ↥words
  have h := fun q : J => derivative_control hg q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.val
  choose M hM hev using h
  let K := ∑ q : J, M q
  have hK : 0 ≤ K := Finset.sum_nonneg fun q _ => hM q
  have hle (q : J) : M q ≤ K := Finset.single_le_sum (fun q _ => hM q) (Finset.mem_univ q)
  have hΩ : g.D.Ω ∈ 𝓝 (0:g.D.P) :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨1 + 2*K,by linarith,?_⟩
  filter_upwards [hΩ,Filter.eventually_all.mpr hev] with p hp hall j ha
  unfold CoeffControl
  dsimp only
  intro i l d hd
  intro x hx _ _
  let q : Bool → J := fun b => (j,b,i,l,⟨d,hmem d hd⟩)
  have hl := hall (q true) ha x hx
  have hr := hall (q false) ha x hx
  refine ⟨hl.1.trans ((hle _).trans (by linarith)),hr.1.trans ((hle _).trans (by linarith)),?_⟩
  let a := p.1 j
  let R := (PieceKind.bubbleNeck (length a)).region
  have heq : (fun y => coeffSide g p false j true y i l +
      coeffSide g p false j false (seam (p.1 j) y) i l +
      (nodeCutoff g false (p.1 j) (y 1) - 1) * (Pi.single l (1:ℝ) : I.R) i) =
      fun y => errorSide g p j true i l y + errorSide g p j false i l y := by
    ext y
    simp only [errorSide,side,Bool.false_eq_true,↓reduceIte,nodeCutoff,leftCutoff,seam_apply_one]
    ring
  rw [heq,word_add R.isOpen_strip (error_smooth hg hp j ha true i l)
    (error_smooth hg hp j ha false i l) d hx]
  refine (abs_add_le _ _).trans ((add_le_add hl.2 hr.2).trans ?_)
  change M (q true) * Real.exp (-R.distance x) + M (q false) * Real.exp (-R.distance x) ≤ _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [hle (q true),hle (q false)]) (Real.exp_pos _).le

/-- The forward map is uniformly bounded near the nodal parameter. -/
theorem Basic.proved : AtlasFamilyTwoPaths.ForwardBound := reduce uniformCoefficients weighted_glue

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Forward
