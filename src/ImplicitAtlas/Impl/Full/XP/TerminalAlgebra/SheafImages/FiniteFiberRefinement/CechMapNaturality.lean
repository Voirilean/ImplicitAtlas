import ImplicitAtlas.Specs.Full.HA.OpenCechSupports

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical

noncomputable section
namespace ImplicitAtlas.Full.HA.FiniteFiberRefinement.CechMapNaturality

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

/-- Evaluate the refinement and coefficient map on a tuple. -/
theorem cechMap_apply {F G : OpenModule R X} (u : F.Hom G)
    {V W : OpenCechCover X} (f : CoverRefinement V W) (p : ℕ)
    (c : CechCochains F V p) (t : Fin (p + 1) → W.ι) :
    cechMap u f p c t =
      (G.res _ _ (cechPatch_refine f t)).hom
        ((u.app (op (cechPatch V (f.toFun ∘ t)))).hom (c (f.toFun ∘ t))) :=
  rfl

/-- A refinement preserves the vanishing and permutation identities of alternating cochains. -/
theorem cechMap_alt {F G : OpenModule R X} (u : F.Hom G)
    {V W : OpenCechCover X} (f : CoverRefinement V W) (p : ℕ)
    (c : CechCochains F V p) (hc : c ∈ cechAlt F V p) :
    cechMap u f p c ∈ cechAlt G W p := by
  refine ⟨fun t ht => ?_, fun σ t => ?_⟩
  · have h : ¬ Function.Injective (f.toFun ∘ t) :=
      fun hinj => ht (fun _ _ hab => hinj (congrArg f.toFun hab))
    rw [cechMap_apply, hc.1 _ h, map_zero, map_zero]
  · have h := congrArg
        (fun x : F.obj (cechPatch V (f.toFun ∘ t)) =>
          (G.res _ _ (cechPatch_refine f t)).hom
            ((u.app (op (cechPatch V (f.toFun ∘ t)))).hom x))
        (hc.2 σ (f.toFun ∘ t))
    simp only [cechMap_apply, ModuleDiagram.res_res_apply]
    simpa only [map_zsmul, ModuleDiagram.hom_res_apply, ModuleDiagram.res_res_apply] using h

/-- Restricting along a refinement and applying the coefficient map commute with face sums. -/
theorem cechMap_d {F G : OpenModule R X} (u : F.Hom G)
    {V W : OpenCechCover X} (f : CoverRefinement V W) (p : ℕ)
    (c : CechCochains F V p) :
    cechD G W p (cechMap u f p c) = cechMap u f (p + 1) (cechD F V p c) := by
  funext t
  simp only [cechD, LinearMap.coe_mk, AddHom.coe_mk, cechMap_apply, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ModuleDiagram.hom_res_apply, ModuleDiagram.res_res_apply]
  rfl

/-- The cochain map associated to a refinement and a coefficient morphism (Pardon A.4.1). -/
theorem cechMap_naturality {F G : OpenModule R X} (u : F.Hom G)
    {V W : OpenCechCover X} (f : CoverRefinement V W) (p : ℕ) :
    CechMapStatement u f p :=
  ⟨cechMap_alt u f p, cechMap_d u f p⟩

end ImplicitAtlas.Full.HA.FiniteFiberRefinement.CechMapNaturality
end
