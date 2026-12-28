import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.SideDefs

/-! The product chart of a local product structure with the data of a frame relation. -/

noncomputable section
open CategoryTheory TopologicalSpace Bundle Set Filter
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointCrossLocalIso)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
  (castH castH_apply orientPoint orientPoint_apply rankOne_normed)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
  (resO nrmO glueO resO_glueO nrmO_glueO glueO_res_nrm)

variable {R : Type} [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid
    ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))

set_option profiler true
set_option profiler.threshold 3000

local instance : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
  VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))

local instance : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
    (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
  ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
    (cylProj 𝓘(ℝ, VFC.Rn n))

attribute [local irreducible] cylEq cylChart famEq

set_option maxHeartbeats 400000 in
/-- The base points of a local product structure lie in the chosen chart and trivialization. -/
theorem side_base (H : Finset ι) (x : B × Set.Icc (0 : ℝ) 1)
    (M : Opens (VFC.Rn r × ↥(famRegular S φ H)))
    (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H)) (hψ : LocProd S φ H x M ψ) :
    ∀ m : M, (ψ m).1.1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet ∧
      (ψ m).1.1 ∈ (chartAt (VFC.Rn n) x.1).source := by
  intro m
  have h := (hψ.2.2.1 m).2
  rw [cylChart_source] at h
  exact ⟨(hψ.2.2.1 m).1, h.1⟩

set_option maxHeartbeats 400000 in
/-- The obstruction equation of a local product structure in the trivialization. -/
theorem side_eq (H : Finset ι) (x : B × Set.Icc (0 : ℝ) 1)
    (M : Opens (VFC.Rn r × ↥(famRegular S φ H)))
    (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H)) (hψ : LocProd S φ H x M ψ) :
    ∀ m : M, (trivializationAt (VFC.Rn r) E x.1 (TotalSpace.mk' (VFC.Rn r) (ψ m).1.1
      (famEq S φ H (ψ m).1 (ψ m).2 : E (ψ m).1.1))).2 = m.val.1 := by
  intro m
  have h1 := cylEq_apply S φ H x (ψ m).1 (ψ m).2 (hψ.2.2.1 m).2
  exact h1.symm.trans (hψ.2.2.2 m)

set_option maxHeartbeats 4000000 in
/-- The product chart of a local product structure at a regular point over `x`. -/
theorem side_map (H : Finset ι) (x : B × Set.Icc (0 : ℝ) 1) (w₀ : ↥(famRegular S φ H))
    (wv : w₀.val.val = (x, 0)) (M : Opens (VFC.Rn r × ↥(famRegular S φ H)))
    (hM : ((0 : VFC.Rn r), w₀) ∈ M)
    (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H)) (hψ : LocProd S φ H x M ψ) :
    ∃ χ : C(M, (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) H),
      (∀ w, χ w = (cylChart (n := n) x (ψ w).1, (ψ w).2)) ∧ Function.Injective χ ∧
      χ ⟨((0 : VFC.Rn r), w₀), hM⟩ = (0, 0) ∧
      (∀ m : M, χ m =
        ((chartAt (VFC.Rn n) x.1 (ψ m).1.1 - chartAt (VFC.Rn n) x.1 x.1,
            EuclideanSpace.single (0 : Fin 1) (((ψ m).1.2 : ℝ) - (x.2 : ℝ))), (ψ m).2)) := by
  have h1 : ∀ w, (ψ w).1 ∈ (cylChart (n := n) x).source := fun w => (hψ.2.2.1 w).2
  have hi : Function.Injective ψ := hψ.1.injective
  obtain ⟨χ, hχ, hinj⟩ := chart_first (M := M) (A := B × Set.Icc (0 : ℝ) 1)
    (O := Obs (famDim φ) H) (V := VFC.Rn n × VFC.Rn 1) (cylChart (n := n) x) ψ hi h1
  have hψ0 : ψ ⟨((0 : VFC.Rn r), w₀), hM⟩ = (x, 0) := (hψ.2.1 _ rfl).trans wv
  refine ⟨χ, hχ, hinj, ?_, fun w => ?_⟩
  · rw [hχ, hψ0]
    exact Prod.ext (cylChart_self x) rfl
  · rw [hχ, cylChart_apply]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

end
