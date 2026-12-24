import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SupportedCochainPullback

open CategoryTheory TopologicalSpace Opposite
open scoped Topology

namespace ImplicitAtlas.Full.XP.SheafImages
open ImplicitAtlas.Full.HA

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
variable [T2Space X] [T2Space Y]

theorem verify_compactPullbackCochain_alt (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : OpenModule R X) (K : KSet Y) (V : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (directOpen f F) K) V p)
    (hc : c ∈ cechAlt (supportedModule (directOpen f F) K) V p) :
    compactPullbackCochain f hf F K V p c ∈ cechAlt (supportedModule F (preK f hf K)) (V.comap f) p :=
  compactPullbackCochain_alt f hf F K V p c hc

theorem verify_compactPullbackCochain_d (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : OpenModule R X) (K : KSet Y) (V : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (directOpen f F) K) V p) :
    ImplicitAtlas.Full.HA.cechD (supportedModule F (preK f hf K)) (V.comap f) p (compactPullbackCochain f hf F K V p c) =
      compactPullbackCochain f hf F K V (p + 1) (ImplicitAtlas.Full.HA.cechD (supportedModule (directOpen f F) K) V p c) :=
  compactPullbackCochain_d f hf F K V p c

theorem verify_compactPullbackCochain_refine (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : OpenModule R X) (K : KSet Y) {V W : OpenCechCover Y} (g : CoverRefinement V W) (p : ℕ)
    (c : CechCochains (supportedModule (directOpen f F) K) V p) :
    compactPullbackCochain f hf F K W p (cechMap (𝟙 (supportedModule (directOpen f F) K).diagram) g p c) =
      cechMap (𝟙 (supportedModule F (preK f hf K)).diagram) (pullbackCoverRefinement f g) p
        (compactPullbackCochain f hf F K V p c) :=
  compactPullbackCochain_refine f hf F K g p c

theorem verify_compactPullbackCochain_support (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : OpenModule R X) {K L : KSet Y} (h : K ≤ L) (V : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (directOpen f F) K) V p) :
    compactPullbackCochain f hf F L V p
      (cechMap (supportedMono (directOpen f F) h) (CoverRefinement.refl V) p c) =
      cechMap (supportedMono F (show preK f hf K ≤ preK f hf L from Set.preimage_mono h))
        (CoverRefinement.refl (V.comap f)) p (compactPullbackCochain f hf F K V p c) :=
  compactPullbackCochain_support f hf F h V p c

end ImplicitAtlas.Full.XP.SheafImages
