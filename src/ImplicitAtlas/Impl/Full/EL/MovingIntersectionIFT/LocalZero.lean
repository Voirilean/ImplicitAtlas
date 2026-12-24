import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.AugmentedDerivative
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.PartialSurjectivity

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT

/-- The transverse plane zero is locally a smooth function of the parameter. -/
theorem parametricLocalZero
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (r : ℕ) (hr : 1 ≤ r) (F : W → PlaneCoord → Fin 2 → ℝ)
    (w : W) (z : PlaneCoord) (V : Set PlaneCoord)
    (hV : IsOpen V) (hz : z ∈ V)
    (hF : ContDiffAt ℝ (r : ℕ) (fun t : W × PlaneCoord => F t.1 t.2) (w, z))
    (hzero : F w z = 0)
    (hsurj : Function.Surjective (fderiv ℝ (F w) z)) :
    ∃ (x : W → PlaneCoord) (Ω : Set W) (U : Set PlaneCoord),
      IsOpen Ω ∧ w ∈ Ω ∧ IsOpen U ∧ z ∈ U ∧ U ⊆ V ∧ x w = z ∧
      ContDiffOn ℝ (r : ℕ) x Ω ∧
      ∀ b ∈ Ω, x b ∈ U ∧ F b (x b) = 0 ∧
        Function.Surjective (fderiv ℝ (F b) (x b)) ∧
        ∀ y ∈ U, F b y = 0 → y = x b := by
  let G : W × PlaneCoord → W × (Fin 2 → ℝ) := fun t => (t.1, F t.1 t.2)
  let j : W → W × (Fin 2 → ℝ) := fun b => (b, 0)
  have hj : ContDiff ℝ (r : ℕ) j := contDiff_id.prod contDiff_const
  have hG : ContDiffAt ℝ (r : ℕ) G (w, z) := contDiffAt_fst.prod hF
  have hn : (1 : WithTop ℕ∞) ≤ (r : ℕ) := by exact_mod_cast hr
  obtain ⟨e, he⟩ := augmentedHasFDerivAtEquiv r hr F w z hF hsurj
  let H := hG.localInverse he hn
  have hHG : ∀ᶠ t in nhds (w, z), H (G t) = t :=
    HasStrictFDerivAt.eventually_left_inverse _
  have hGH : ∀ᶠ v in nhds (G (w, z)), G (H v) = v :=
    HasStrictFDerivAt.eventually_right_inverse _
  have hG0 : G (w, z) = j w := by simp [G, j, hzero]
  have hH0 : H (j w) = (w, z) := hG0 ▸ hHG.self_of_nhds
  have hH : ContDiffAt ℝ (r : ℕ) H (j w) :=
    hG0 ▸ hG.to_localInverse he hn
  let x : W → PlaneCoord := fun b => (H (j b)).2
  have hx0 : x w = z := congrArg Prod.snd hH0
  have hx : ContDiffAt ℝ (r : ℕ) x w :=
    contDiffAt_snd.comp w (hH.comp w hj.contDiffAt)
  have hdomain : ∀ᶠ t : W × PlaneCoord in nhds (w, z),
      H (G t) = t ∧ Function.Surjective (fderiv ℝ (F t.1) t.2) :=
    hHG.and (eventuallySurjectivePlaneDerivative r hr F w z hF hsurj)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hdomain
  obtain ⟨U, hUB, hU, hzU⟩ := mem_nhds_iff.mp (inter_mem hB (hV.mem_nhds hz))
  have hright : ∀ᶠ b in nhds w, G (H (j b)) = j b :=
    hj.continuous.continuousAt (hG0 ▸ hGH)
  have hxU : ∀ᶠ b in nhds w, x b ∈ U :=
    hx.continuousAt.eventually_mem (hx0.symm ▸ hU.mem_nhds hzU)
  have hregular := hx.eventually (by simp)
  have hall : ∀ᶠ b in nhds w, b ∈ A ∧ x b ∈ U ∧ G (H (j b)) = j b ∧
      ContDiffAt ℝ (r : ℕ) x b :=
    (show ∀ᶠ b in nhds w, b ∈ A from hA).and (hxU.and (hright.and hregular))
  obtain ⟨Ω, hΩsub, hΩ, hwΩ⟩ := mem_nhds_iff.mp hall
  refine ⟨x, Ω, U, hΩ, hwΩ, hU, hzU, fun y hy => (hUB hy).2, hx0, ?_, ?_⟩
  · exact fun b hb => (hΩsub hb).2.2.2.contDiffWithinAt
  · intro b hb
    obtain ⟨hbA, hbU, hbR, _⟩ := hΩsub hb
    have hbFirst : (H (j b)).1 = b := congrArg Prod.fst hbR
    have hbZero : F b (x b) = 0 := by
      have hs : F (H (j b)).1 (x b) = 0 := congrArg Prod.snd hbR
      rwa [hbFirst] at hs
    have hbSurj : Function.Surjective (fderiv ℝ (F b) (x b)) :=
      (hAB (show (b, x b) ∈ A ×ˢ B from ⟨hbA, (hUB hbU).1⟩)).2
    refine ⟨hbU, hbZero, hbSurj, ?_⟩
    intro y hy hyZero
    have hleft : H (G (b, y)) = (b, y) :=
      (hAB (show (b, y) ∈ A ×ˢ B from ⟨hbA, (hUB hy).1⟩)).1
    have hGy : G (b, y) = j b := by simp [G, j, hyZero]
    rw [hGy] at hleft
    exact (congrArg Prod.snd hleft).symm

end ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT
