import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.HA.PureStalkGluing.Basic

open CategoryTheory

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

theorem verify_XT3_ABSOLUTE_RELATIVE_ZEROTH_REL_GLUE :
    ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (F : ImplicitAtlas.Full.HA.KComplex R X) (G : ImplicitAtlas.Full.HA.OpenModule R X),
      ImplicitAtlas.Full.HA.pureK F → ImplicitAtlas.Full.HA.OpenSheafCondition G →
      ∀ θ : ∀ x : X, (F.obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
          ImplicitAtlas.Full.HA.openStalk G x,
      (∀ (K : ImplicitAtlas.KSet X) (s : (F.obj K).homology 0) (x0 : X), x0 ∈ K.1 →
        ∃ (V : TopologicalSpace.Opens X) (_ : x0 ∈ V) (a : G.obj V),
          ∀ (y : X) (hyK : y ∈ K.1) (hy : y ∈ V),
            θ y ((ImplicitAtlas.Full.HA.resH F 0 K ⟨{y}, isCompact_singleton⟩
                (Set.singleton_subset_iff.2 hyK)).hom s) =
              (ImplicitAtlas.Full.HA.openGerm G V y hy).hom a) →
      ∃ j : ImplicitAtlas.Full.HA.KArrow (ImplicitAtlas.Full.HA.degreeZero F)
          (ImplicitAtlas.Full.HA.CompactCech.moduleKComplex (ImplicitAtlas.Full.HA.alphaToCompact G)),
        ImplicitAtlas.Full.VA.ZerothIso j ∧
        (∀ (K : ImplicitAtlas.KSet X) (s : (F.obj K).homology 0) (x : X) (hx : x ∈ K.1),
          (show ImplicitAtlas.Full.HA.openStalk G x from
            ((ImplicitAtlas.Full.HA.alphaToCompact G).res K ⟨{x}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hx)).hom ((ImplicitAtlas.Full.VA.zerothMap j K).hom s)) =
            θ x ((ImplicitAtlas.Full.HA.resH F 0 K ⟨{x}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hx)).hom s)) ∧
        (∀ (K : ImplicitAtlas.KSet X) (a b : (ImplicitAtlas.Full.HA.alphaToCompact G).obj K),
          (∀ (x : X) (hx : x ∈ K.1),
            ((ImplicitAtlas.Full.HA.alphaToCompact G).res K ⟨{x}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hx)).hom a =
            ((ImplicitAtlas.Full.HA.alphaToCompact G).res K ⟨{x}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hx)).hom b) → a = b) :=
  ImplicitAtlas.Impl.Full.HA.PureStalkGluing.proved
