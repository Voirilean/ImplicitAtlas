import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.OrdinaryCochainPullback

/-!
# Pardon A.4.6 (ii): compatibilities of the pullback of supported Čech cochains

For a map `f : X → Y` with compact preimages of compact sets, `compactPullbackCochain`
sends `C^p(V; (f_*F)_K)` to `C^p(f⁻¹V; F_{f⁻¹K})`. The intersections of the pulled back
cover are the preimages of the intersections, so on underlying sections the map is the
identity. It therefore preserves alternating cochains and commutes with the differential,
with refinements and with enlargement of the support.
-/

open CategoryTheory TopologicalSpace Opposite
open scoped Topology

noncomputable section
namespace ImplicitAtlas.Full.XP.SheafImages
open ImplicitAtlas.Full.HA

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
variable [T2Space X] [T2Space Y]

/-- On underlying sections the pullback of a supported cochain is the identity. -/
theorem compactPullbackCochain_val (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : OpenModule R X) (K : KSet Y) (V : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (directOpen f F) K) V p) (t : Fin (p + 1) → V.ι) :
    (compactPullbackCochain f hf F K V p c t).1 = (c t).1 :=
  F.res_self_apply (U := cechPatch (V.comap f) t) le_rfl (c t).1

theorem compactPullbackCochain_alt (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : OpenModule R X) (K : KSet Y) (V : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (directOpen f F) K) V p)
    (hc : c ∈ cechAlt (supportedModule (directOpen f F) K) V p) :
    compactPullbackCochain f hf F K V p c ∈
      cechAlt (supportedModule F (preK f hf K)) (V.comap f) p := by
  refine ⟨fun t ht => Subtype.ext ?_, fun σ t => Subtype.ext ?_⟩
  · rw [compactPullbackCochain_val, hc.1 t ht]
  · change (F.res (cechPatch (V.comap f) (t ∘ σ)) (cechPatch (V.comap f) t)
        (cechPatch_le_comp (V.comap f) t σ)).hom
          (compactPullbackCochain f hf F K V p c (t ∘ σ)).1 =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (compactPullbackCochain f hf F K V p c t).1
    rw [compactPullbackCochain_val, compactPullbackCochain_val]
    exact congrArg Subtype.val (hc.2 σ t)

theorem compactPullbackCochain_d (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : OpenModule R X) (K : KSet Y) (V : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (directOpen f F) K) V p) :
    ImplicitAtlas.Full.HA.cechD (supportedModule F (preK f hf K)) (V.comap f) p
        (compactPullbackCochain f hf F K V p c) =
      compactPullbackCochain f hf F K V (p + 1)
        (ImplicitAtlas.Full.HA.cechD (supportedModule (directOpen f F) K) V p c) := by
  funext t
  apply Subtype.ext
  rw [compactPullbackCochain_val]
  refine (Submodule.coe_sum _ _ _).trans
    ((Finset.sum_congr rfl fun i _ => ?_).trans (Submodule.coe_sum _ _ _).symm)
  exact congrArg (fun z => ((-1 : ℤ) ^ (i : ℕ)) •
      (F.res (cechPatch (V.comap f) (t ∘ i.succAbove)) (cechPatch (V.comap f) t)
        (cechPatch_le_comp (V.comap f) t i.succAbove)).hom z)
    (compactPullbackCochain_val f hf F K V p c (t ∘ i.succAbove))

theorem compactPullbackCochain_refine (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : OpenModule R X) (K : KSet Y) {V W : OpenCechCover Y} (g : CoverRefinement V W) (p : ℕ)
    (c : CechCochains (supportedModule (directOpen f F) K) V p) :
    compactPullbackCochain f hf F K W p
        (cechMap (𝟙 (supportedModule (directOpen f F) K).diagram) g p c) =
      cechMap (𝟙 (supportedModule F (preK f hf K)).diagram) (pullbackCoverRefinement f g) p
        (compactPullbackCochain f hf F K V p c) := by
  funext t
  apply Subtype.ext
  rw [compactPullbackCochain_val]
  exact congrArg (fun z =>
      (F.res (cechPatch (V.comap f) (g.toFun ∘ t)) (cechPatch (W.comap f) t)
        (cechPatch_refine (pullbackCoverRefinement f g) t)).hom z)
    (compactPullbackCochain_val f hf F K V p c (g.toFun ∘ t)).symm

theorem compactPullbackCochain_support (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : OpenModule R X) {K L : KSet Y} (h : K ≤ L) (V : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (directOpen f F) K) V p) :
    compactPullbackCochain f hf F L V p
        (cechMap (supportedMono (directOpen f F) h) (CoverRefinement.refl V) p c) =
      cechMap (supportedMono F (show preK f hf K ≤ preK f hf L from Set.preimage_mono h))
        (CoverRefinement.refl (V.comap f)) p (compactPullbackCochain f hf F K V p c) := by
  funext t
  apply Subtype.ext
  rw [compactPullbackCochain_val]
  exact congrArg (fun z =>
      (F.res (cechPatch (V.comap f) t) (cechPatch (V.comap f) t)
        (cechPatch_refine (CoverRefinement.refl (V.comap f)) t)).hom z)
    (compactPullbackCochain_val f hf F K V p c t).symm

end ImplicitAtlas.Full.XP.SheafImages
