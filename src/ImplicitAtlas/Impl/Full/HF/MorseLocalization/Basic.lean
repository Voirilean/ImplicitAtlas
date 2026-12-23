import ImplicitAtlas.Specs.Full.HF.MorseLocalization

noncomputable section
open scoped Classical
namespace ImplicitAtlas.Full.HF

/-- Fixed and rotating branches are genuinely complementary.
Neither statement uses a finite-stabilizer premise on fixed points. -/
theorem fixed_rotating_complement {T : Type} (rot : LoopCircle → T → T) :
    rotatingBranch rot = (fixedMorseBranch rot)ᶜ := rfl

theorem fixed_rotating_partition {T : Type} (rot : LoopCircle → T → T) :
    Disjoint (fixedMorseBranch rot) (rotatingBranch rot) ∧
      fixedMorseBranch rot ∪ rotatingBranch rot = Set.univ := by
  rw [fixed_rotating_complement]
  refine ⟨Set.disjoint_left.mpr (fun x hx hy => hy hx), Set.union_compl_self _⟩

section Grade
set_option synthInstance.maxHeartbeats 200000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}

/-- The grade shift of the actual recapping action is the Chern shift;
the critical point and hence its Morse index do not change. -/
theorem HF06MorseGrade_recapped
    (H₀ : X → ℝ) (D : DiskChain) (x : X)
    (c : sphereGroup D x →+ ℤ) (capIso : capChangeGroup X ≃+ sphereGroup D x)
    (f : X → ℝ) (V : MorseVertexLabeling f σ) (v : Fin (n+1))
    (p q : σ.Orbit v) (a : capChangeGroup X) (h : Recapped a p q) :
    HF06MorseGrade H₀ D x c capIso f V v q =
      HF06MorseGrade H₀ D x c capIso f V v p + 2*c (capIso a) := by
  obtain ⟨hc,hcap⟩ := (V.recaps v a p q).mp h
  unfold HF06MorseGrade
  rw [← hc, hcap, capIso.map_add, c.map_add]
  ring

end Grade

/-- Regression of the parent locked declarations and the two child
projection models, retaining the negative virtual dimension case. -/
example : (negativeVirtualCornerChart.euclidean : ℤ) + 1 = -1 + 2 := by norm_num [negativeVirtualCornerChart]
example : (topRevisedProjectionChart.euclidean : ℤ) = 1 + 1 := by
  simpa using topRevisedProjectionChart.fiberDim

end ImplicitAtlas.Full.HF
end
