import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.OrdinaryCochainPullback

open CategoryTheory TopologicalSpace Opposite
open scoped Topology

namespace ImplicitAtlas.Full.XP.SheafImages
open ImplicitAtlas.Full.HA

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

theorem verify_pullbackCochain_alt (f : C(X, Y)) (F : OpenModule R X)
    (V : OpenCechCover Y) (p : ℕ) (c : CechCochains (directOpen f F) V p)
    (hc : c ∈ cechAlt (directOpen f F) V p) :
    pullbackCochain f F V p c ∈ cechAlt F (V.comap f) p :=
  pullbackCochain_alt f F V p c hc

theorem verify_pullbackCochain_d (f : C(X, Y)) (F : OpenModule R X)
    (V : OpenCechCover Y) (p : ℕ) (c : CechCochains (directOpen f F) V p) :
    ImplicitAtlas.Full.HA.cechD F (V.comap f) p (pullbackCochain f F V p c) =
      pullbackCochain f F V (p + 1) (ImplicitAtlas.Full.HA.cechD (directOpen f F) V p c) :=
  pullbackCochain_d f F V p c

theorem verify_pullbackCochain_refine (f : C(X, Y)) (F : OpenModule R X)
    {V W : OpenCechCover Y} (g : CoverRefinement V W) (p : ℕ)
    (c : CechCochains (directOpen f F) V p) :
    pullbackCochain f F W p (cechMap (𝟙 (directOpen f F).diagram) g p c) =
      cechMap (𝟙 F.diagram) (pullbackCoverRefinement f g) p (pullbackCochain f F V p c) :=
  pullbackCochain_refine f F g p c

end ImplicitAtlas.Full.XP.SheafImages
