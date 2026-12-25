import Mathlib
import ImplicitAtlas.Impl.Homology.MayerVietoris.Basic
import ImplicitAtlas.Impl.Homology.AnnulusDisc.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Homeo
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.DisjointUnion.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.Ann.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.Disk.Basic

/-! # PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-PLUMB-EULER-DISJ · Homology of pairwise disjoint unions of open discs / annuli

Assembly.  The ranks of one piece come from cards PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-PLUMB-EULER-DISJ-ANN (`Ann.annulus_ranks`) and
PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-PLUMB-EULER-DISJ-DISK (`Disk.disc_ranks`); they are transported along the given homeomorphisms with
`homeo_HQ` / `DisjointUnion.homeo_finiteDimensional`, and summed over the finite index type with
`DisjointUnion.disjoint_union_finrank` (Hatcher, Algebraic Topology, §2.2, Proposition 2.6).
This is the homological input for the plumbing computation of Euler's polyhedron formula
chi = 2 - 2g - n (Pardon, appendix on plumbing). -/

open scoped Manifold ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Homeo (homeo_HQ)

/-- A finite pairwise disjoint union of open subsets `V i` of `Z`, each homeomorphic to an open
annulus `{a i < ‖x‖ < b i}` of `ℂ`, has finite-dimensional rational homology in degrees 0, 1, 2
with ranks `#ι`, `#ι`, `0`. -/
theorem annuli_ranks : (∀ (Z : Type) [TopologicalSpace Z] (ι : Type) [Fintype ι] (a b : ι → ℝ) (V : ι → Set Z),
    (∀ i, 0 < a i ∧ a i < b i) → (∀ i, IsOpen (V i)) →
    Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ i, Homeomorph ↥{x : ℂ | a i < ‖x‖ ∧ ‖x‖ < b i} ↥(V i)) →
    FiniteDimensional ℚ (VFC.HQ 0 ↥(⋃ i, V i)) ∧ FiniteDimensional ℚ (VFC.HQ 1 ↥(⋃ i, V i)) ∧
      FiniteDimensional ℚ (VFC.HQ 2 ↥(⋃ i, V i)) ∧
      Module.finrank ℚ (VFC.HQ 0 ↥(⋃ i, V i)) = Fintype.card ι ∧
      Module.finrank ℚ (VFC.HQ 1 ↥(⋃ i, V i)) = Fintype.card ι ∧
      Module.finrank ℚ (VFC.HQ 2 ↥(⋃ i, V i)) = 0) := by
  intro Z _instZ ι _instI a b V hab hV hd hh
  have ann (i : ι) := Ann.annulus_ranks (a i) (b i) (hab i).1 (hab i).2
  have key : ∀ (n c : ℕ), (∀ i, FiniteDimensional ℚ (VFC.HQ n {x : ℂ | a i < ‖x‖ ∧ ‖x‖ < b i}) ∧
      Module.finrank ℚ (VFC.HQ n {x : ℂ | a i < ‖x‖ ∧ ‖x‖ < b i}) = c) →
      FiniteDimensional ℚ (VFC.HQ n ↥(⋃ i, V i)) ∧
      Module.finrank ℚ (VFC.HQ n ↥(⋃ i, V i)) = c * Fintype.card ι := by
    intro n c hpiece
    have hfd : ∀ i, FiniteDimensional ℚ (VFC.HQ n (V i)) :=
      fun i => DisjointUnion.homeo_finiteDimensional (hh i) n (hpiece i).1
    obtain ⟨hfdU, hrank⟩ := DisjointUnion.disjoint_union_finrank V hV hd n hfd
    refine ⟨hfdU, ?_⟩
    rw [hrank]
    calc ∑ i, Module.finrank ℚ (VFC.HQ n (V i))
        = ∑ i, c := Finset.sum_congr rfl fun i _ => (homeo_HQ _ _ (hh i) n).2.symm.trans (hpiece i).2
      _ = c * Fintype.card ι := by rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_comm]
  exact ⟨(key 0 1 fun i => (ann i).1).1, (key 1 1 fun i => (ann i).2.1).1, (key 2 0 fun i => (ann i).2.2).1,
    (key 0 1 fun i => (ann i).1).2.trans (one_mul _), (key 1 1 fun i => (ann i).2.1).2.trans (one_mul _),
    (key 2 0 fun i => (ann i).2.2).2.trans (zero_mul _)⟩

/-- A finite pairwise disjoint union of open subsets `V i` of `Z`, each homeomorphic to an open
disc `Metric.ball (0 : ℂ) (r i)`, has finite-dimensional rational homology in degrees 0, 1, 2
with ranks `#ι`, `0`, `0`. -/
theorem disks_ranks : (∀ (Z : Type) [TopologicalSpace Z] (ι : Type) [Fintype ι] (r : ι → ℝ) (V : ι → Set Z),
    (∀ i, 0 < r i) → (∀ i, IsOpen (V i)) →
    Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ i, Homeomorph ↥(Metric.ball (0 : ℂ) (r i)) ↥(V i)) →
    FiniteDimensional ℚ (VFC.HQ 0 ↥(⋃ i, V i)) ∧ FiniteDimensional ℚ (VFC.HQ 1 ↥(⋃ i, V i)) ∧
      FiniteDimensional ℚ (VFC.HQ 2 ↥(⋃ i, V i)) ∧
      Module.finrank ℚ (VFC.HQ 0 ↥(⋃ i, V i)) = Fintype.card ι ∧
      Module.finrank ℚ (VFC.HQ 1 ↥(⋃ i, V i)) = 0 ∧
      Module.finrank ℚ (VFC.HQ 2 ↥(⋃ i, V i)) = 0) := by
  intro Z _instZ ι _instI r V hpos hV hd hh
  have dsk (i : ι) := Disk.disc_ranks (r i) (hpos i)
  have key : ∀ (n c : ℕ), (∀ i, FiniteDimensional ℚ (VFC.HQ n (Metric.ball (0 : ℂ) (r i))) ∧
      Module.finrank ℚ (VFC.HQ n (Metric.ball (0 : ℂ) (r i))) = c) →
      FiniteDimensional ℚ (VFC.HQ n ↥(⋃ i, V i)) ∧
      Module.finrank ℚ (VFC.HQ n ↥(⋃ i, V i)) = c * Fintype.card ι := by
    intro n c hpiece
    have hfd : ∀ i, FiniteDimensional ℚ (VFC.HQ n (V i)) :=
      fun i => DisjointUnion.homeo_finiteDimensional (hh i) n (hpiece i).1
    obtain ⟨hfdU, hrank⟩ := DisjointUnion.disjoint_union_finrank V hV hd n hfd
    refine ⟨hfdU, ?_⟩
    rw [hrank]
    calc ∑ i, Module.finrank ℚ (VFC.HQ n (V i))
        = ∑ i, c := Finset.sum_congr rfl fun i _ => (homeo_HQ _ _ (hh i) n).2.symm.trans (hpiece i).2
      _ = c * Fintype.card ι := by rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_comm]
  exact ⟨(key 0 1 fun i => (dsk i).1).1, (key 1 0 fun i => (dsk i).2.1).1, (key 2 0 fun i => (dsk i).2.2).1,
    (key 0 1 fun i => (dsk i).1).2.trans (one_mul _), (key 1 0 fun i => (dsk i).2.1).2.trans (zero_mul _),
    (key 2 0 fun i => (dsk i).2.2).2.trans (zero_mul _)⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj

end