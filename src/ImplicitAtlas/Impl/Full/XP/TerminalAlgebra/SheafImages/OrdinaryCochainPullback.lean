import ImplicitAtlas.Specs.Full.HA.OpenCechSupports

open CategoryTheory TopologicalSpace
open scoped Topology

noncomputable section
namespace ImplicitAtlas.Full.XP.SheafImages
open ImplicitAtlas.Full.HA

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

/-- Inverse images preserve the inclusions of a refinement and keep its index map. -/
def pullbackCoverRefinement (f : C(X, Y)) {V W : OpenCechCover Y}
    (g : CoverRefinement V W) : CoverRefinement (V.comap f) (W.comap f) where
  toFun := g.toFun
  le b := fun _ hx => g.le b hx

-- The two open intersections have definitionally equal carriers.
private theorem pullbackCochain_apply (f : C(X, Y)) (F : OpenModule R X)
    (V : OpenCechCover Y) (p : ℕ) (c : CechCochains (directOpen f F) V p)
    (t : Fin (p + 1) → V.ι) : pullbackCochain f F V p c t = c t := by
  exact F.res_self_apply (U := cechPatch (V.comap f) t) le_rfl (c t)

theorem pullbackCochain_alt (f : C(X, Y)) (F : OpenModule R X)
    (V : OpenCechCover Y) (p : ℕ) (c : CechCochains (directOpen f F) V p)
    (hc : c ∈ cechAlt (directOpen f F) V p) :
    pullbackCochain f F V p c ∈ cechAlt F (V.comap f) p := by
  refine ⟨fun t ht => ?_, fun σ t => ?_⟩
  · rw [pullbackCochain_apply]
    exact hc.1 t ht
  · rw [pullbackCochain_apply, pullbackCochain_apply]
    exact hc.2 σ t

theorem pullbackCochain_d (f : C(X, Y)) (F : OpenModule R X)
    (V : OpenCechCover Y) (p : ℕ) (c : CechCochains (directOpen f F) V p) :
    ImplicitAtlas.Full.HA.cechD F (V.comap f) p (pullbackCochain f F V p c) =
      pullbackCochain f F V (p + 1) (ImplicitAtlas.Full.HA.cechD (directOpen f F) V p c) := by
  funext t
  rw [pullbackCochain_apply]
  simp only [ImplicitAtlas.Full.HA.cechD, LinearMap.coe_mk, AddHom.coe_mk, pullbackCochain_apply] <;> rfl

theorem pullbackCochain_refine (f : C(X, Y)) (F : OpenModule R X)
    {V W : OpenCechCover Y} (g : CoverRefinement V W) (p : ℕ)
    (c : CechCochains (directOpen f F) V p) :
    pullbackCochain f F W p (cechMap (𝟙 (directOpen f F).diagram) g p c) =
      cechMap (𝟙 F.diagram) (pullbackCoverRefinement f g) p (pullbackCochain f F V p c) := by
  funext t
  rw [pullbackCochain_apply]
  simp only [cechMap, LinearMap.coe_mk, AddHom.coe_mk, pullbackCochain_apply] <;> rfl

end ImplicitAtlas.Full.XP.SheafImages
