import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary.Boundary

/-!
# The orientation sheaf and the boundary (Convention A.6.2/A.6.3 and A.6.5 for `N = ∂M`)
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Topology Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.Impl.ReliefConvention
open ImplicitAtlas.Full.XP.ReliefStalks ImplicitAtlas.Full.XP.SheafImages

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB

section Formal

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- Stalks along compacta respect isomorphisms of presheaves. -/
def a2cIso {F G : OpenModule R X} (θ : F.diagram ≅ G.diagram) :
    (alphaToCompact F).diagram ≅ (alphaToCompact G).diagram where
  hom := alphaToCompactMap θ.hom
  inv := alphaToCompactMap θ.inv
  hom_inv_id := by rw [← alphaToCompactMap_comp, θ.hom_inv_id, alphaToCompactMap_id]
  inv_hom_id := by rw [← alphaToCompactMap_comp, θ.inv_hom_id, alphaToCompactMap_id]

/-- Sections over open sets respect isomorphisms of K-presheaves. -/
def a2oIso {F G : CompactModule R X} (θ : F.diagram ≅ G.diagram) :
    (alphaToOpen F).diagram ≅ (alphaToOpen G).diagram where
  hom := alphaToOpenMap θ.hom
  inv := alphaToOpenMap θ.inv
  hom_inv_id := by rw [← alphaToOpenMap_comp, θ.hom_inv_id, alphaToOpenMap_id]
  inv_hom_id := by rw [← alphaToOpenMap_comp, θ.inv_hom_id, alphaToOpenMap_id]

theorem isIso_app {I : Type} [Preorder I] {F G : ModuleDiagram R I}
    (θ : F.diagram ≅ G.diagram) (i : Iᵒᵖ) : IsIso (θ.hom.app i) := by
  have : IsIso θ.hom := inferInstance
  infer_instance

end Formal

variable (R : Type) [CommRing R] (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]

/-! ### Direct image from the boundary commutes with sections over opens -/

abbrev oB : CompactModule R ↥(boundaryPoints (m+1) M) :=
  orientationK R m ↥(boundaryPoints (m+1) M)

abbrev bK : CompactModule R M := boundaryOrientationK R (m+1) M

abbrev preB (U : Opens M) : Opens ↥(boundaryPoints (m+1) M) :=
  ⟨boundaryInclusion (m+1) M ⁻¹' U.1, U.2.preimage (boundaryInclusion (m+1) M).continuous⟩

abbrev iK (K : KSet M) : KSet ↥(boundaryPoints (m+1) M) :=
  ⟨boundaryInclusion (m+1) M ⁻¹' K.1, boundaryInclusion_properPreimage (m+1) M K⟩

abbrev iI (L : KSet ↥(boundaryPoints (m+1) M)) : KSet M :=
  ⟨boundaryInclusion (m+1) M '' L.1, L.2.image (boundaryInclusion (m+1) M).continuous⟩

theorem le_iK_iI (L : KSet ↥(boundaryPoints (m+1) M)) : L ≤ iK m M (iI m M L) :=
  show L.1 ⊆ boundaryInclusion (m+1) M ⁻¹' (boundaryInclusion (m+1) M '' L.1) from
    subset_preimage_image _ _

theorem iI_iK_le (K : KSet M) : iI m M (iK m M K) ≤ K :=
  show boundaryInclusion (m+1) M '' (boundaryInclusion (m+1) M ⁻¹' K.1) ⊆ K.1 from
    image_preimage_subset _ _

theorem iI_sub (U : Opens M) (L : KSet ↥(boundaryPoints (m+1) M)) (hL : L.1 ⊆ (preB m M U).1) :
    (iI m M L).1 ⊆ U.1 := by
  rintro _ ⟨y, hy, rfl⟩
  exact hL hy

def betaHom (U : Opens M) :
    insideSections (oB R m M) (preB m M U) ⟶ insideSections (bK R m M) U :=
  limit.lift (compactInsideDiagram (bK R m M) U)
    { pt := insideSections (oB R m M) (preB m M U)
      π :=
        { app := fun j => insideπ (oB R m M) (preB m M U) (iK m M j.unop.1)
            (preimage_mono j.unop.2)
          naturality := fun j j' f => by
            refine (Category.id_comp _).trans ?_
            exact (insideπ_res (oB R m M) (preB m M U) (iK m M j.unop.1) (iK m M j'.unop.1)
              (preimage_mono j.unop.2)
              (preimage_mono (show j'.unop.1.1 ⊆ j.unop.1.1 from leOfHom f.unop))).symm } }

theorem betaHom_π (U : Opens M) (K : KSet M) (h : K.1 ⊆ U.1) :
    betaHom R m M U ≫ insideπ (bK R m M) U K h =
      insideπ (oB R m M) (preB m M U) (iK m M K) (preimage_mono h) :=
  limit.lift_π _ _

theorem betaHom_π_apply (U : Opens M) (K : KSet M) (h : K.1 ⊆ U.1)
    (x : insideSections (oB R m M) (preB m M U)) :
    (insideπ (bK R m M) U K h).hom ((betaHom R m M U).hom x) =
      (insideπ (oB R m M) (preB m M U) (iK m M K) (preimage_mono h)).hom x :=
  congrArg (fun f => f.hom x) (betaHom_π R m M U K h)

theorem betaHom_bij (U : Opens M) : Function.Bijective (betaHom R m M U).hom := by
  constructor
  · intro x y hxy
    refine inside_elem_ext _ _ _ _ (fun L hL => ?_)
    have h := congrArg (insideπ (bK R m M) U (iI m M L) (iI_sub m M U L hL)).hom hxy
    rw [betaHom_π_apply, betaHom_π_apply] at h
    have h' := congrArg ((oB R m M).res (iK m M (iI m M L)) L (le_iK_iI m M L)).hom h
    rw [inside_proj_res, inside_proj_res] at h'
    exact h'
  · intro s
    let g : (L : CompactInside (preB m M U)) → (oB R m M).obj L.1 := fun L =>
      ((oB R m M).res (iK m M (iI m M L.1)) L.1 (le_iK_iI m M L.1)).hom
        ((insideπ (bK R m M) U (iI m M L.1) (iI_sub m M U L.1 L.2)).hom s)
    have hg : ∀ (K L : CompactInside (preB m M U)) (h : L.1 ≤ K.1),
        ((oB R m M).res K.1 L.1 h).hom (g K) = g L := by
      intro K L h
      have hI : iI m M L.1 ≤ iI m M K.1 :=
        show boundaryInclusion (m+1) M '' L.1.1 ⊆ boundaryInclusion (m+1) M '' K.1.1 from
          image_mono h
      have hIK : iK m M (iI m M L.1) ≤ iK m M (iI m M K.1) :=
        show boundaryInclusion (m+1) M ⁻¹' (iI m M L.1).1 ⊆
          boundaryInclusion (m+1) M ⁻¹' (iI m M K.1).1 from preimage_mono hI
      have e : ((oB R m M).res (iK m M (iI m M K.1)) (iK m M (iI m M L.1)) hIK).hom
          ((insideπ (bK R m M) U (iI m M K.1) (iI_sub m M U K.1 K.2)).hom s) =
          (insideπ (bK R m M) U (iI m M L.1) (iI_sub m M U L.1 L.2)).hom s :=
        inside_proj_res (bK R m M) U (iI m M K.1) (iI m M L.1) (iI_sub m M U K.1 K.2) hI s
      show ((oB R m M).res K.1 L.1 h).hom (((oB R m M).res _ K.1 _).hom _) =
        ((oB R m M).res _ L.1 _).hom _
      rw [← e, diagram_res_res, diagram_res_res]
    obtain ⟨t, ht⟩ := inside_mk (oB R m M) (preB m M U) g hg
    refine ⟨t, inside_elem_ext _ _ _ _ (fun K hK => ?_)⟩
    rw [betaHom_π_apply, ht (iK m M K) (preimage_mono hK)]
    have hle : iI m M (iK m M K) ≤ K := iI_iK_le m M K
    have hle' : iK m M (iI m M (iK m M K)) ≤ iK m M K :=
      show boundaryInclusion (m+1) M ⁻¹' (iI m M (iK m M K)).1 ⊆
        boundaryInclusion (m+1) M ⁻¹' K.1 from preimage_mono hle
    have e : ((oB R m M).res (iK m M K) (iK m M (iI m M (iK m M K))) hle').hom
        ((insideπ (bK R m M) U K hK).hom s) =
        (insideπ (bK R m M) U (iI m M (iK m M K)) (Set.Subset.trans hle hK)).hom s :=
      inside_proj_res (bK R m M) U K (iI m M (iK m M K)) hK hle s
    show ((oB R m M).res _ (iK m M K) _).hom
      ((insideπ (bK R m M) U (iI m M (iK m M K)) _).hom s) = _
    rw [← e]
    exact (diagram_res_res (oB R m M) _ _ _).trans (diagram_res_self _ _ _)

def betaNat : (directOpen (boundaryInclusion (m+1) M) (alphaToOpen (oB R m M))).diagram ⟶
    (alphaToOpen (bK R m M)).diagram where
  app U := betaHom R m M U.unop
  naturality U V i := by
    have h : V.unop ≤ U.unop := leOfHom i.unop
    have hp : preB m M V.unop ≤ preB m M U.unop :=
      show boundaryInclusion (m+1) M ⁻¹' V.unop.1 ⊆ boundaryInclusion (m+1) M ⁻¹' U.unop.1 from
        preimage_mono h
    change insideRes (oB R m M) hp ≫ betaHom R m M V.unop =
      betaHom R m M U.unop ≫ insideRes (bK R m M) h
    refine inside_ext (fun K hK => ?_)
    rw [Category.assoc, Category.assoc, betaHom_π, insideRes_π, insideRes_π, betaHom_π]

theorem beta_iso : Nonempty
    ((directOpen (boundaryInclusion (m+1) M) (alphaToOpen (oB R m M))).diagram ≅
      (alphaToOpen (bK R m M)).diagram) := by
  have : ∀ U, IsIso ((betaNat R m M).app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).2 (betaHom_bij R m M U.unop)
  have : IsIso (betaNat R m M) := NatIso.isIso_of_isIso_app _
  exact ⟨asIso (betaNat R m M)⟩

/-! ### Vanishing of the pushforward away from the boundary -/

theorem pushforward_interior (U : Opens M) (hU : U.1 ⊆ interiorPoints (m+1) M)
    (s : insideSections (oB R m M) (preB m M U)) : s = 0 := by
  refine inside_elem_ext _ _ _ _ (fun L hL => ?_)
  have hLe : L.1 = ∅ := by
    refine Set.eq_empty_iff_forall_not_mem.2 (fun y hy => ?_)
    exact y.2 (hU (hL hy))
  have hsub : Subsingleton ((oB R m M).obj L) := by
    have hc : (L.1ᶜ : Set ↥(boundaryPoints (m+1) M)) = Set.univ := by rw [hLe, Set.compl_empty]
    show Subsingleton ((singularPair R (L.1ᶜ : Set ↥(boundaryPoints (m+1) M))).homology m)
    rw [hc]
    exact ImplicitAtlas.Full.HA.Impl.ReliefConvention.subsingleton_univ (R := R) m
  exact Subsingleton.elim _ _

/-! ### The boundary sequence -/

theorem sequence : OrientationConeComparison (R := R) (n := m+1) (M := M) ∧
    BoundaryTargetComparison (R := R) (n := m+1) (M := M) ∧
    OrientationBoundarySequence (R := R) (n := m+1) (M := M) := by
  obtain ⟨θ⟩ := theta_iso R m M
  obtain ⟨ν⟩ := target_iso R m M
  obtain ⟨β⟩ := beta_iso R m M
  have εG : IsIso (alphaCounit (G R m M)) :=
    counit_isIso _ (cone_sheaf R (m+1) M).2.2
  have εT : IsIso (alphaCounit (boundaryTargetK R (m+1) M)) :=
    counit_isIso _ (target_sheaf R m M).2.2
  have εB : IsIso (alphaCounit (bK R m M)) := by
    have h := alphaCounit_naturality (R := R) ν.hom
    have e : alphaCounit (bK R m M) =
        (a2cIso (a2oIso ν)).inv ≫ alphaCounit (boundaryTargetK R (m+1) M) ≫ ν.hom := by
      rw [← h]
      exact ((a2cIso (a2oIso ν)).inv_hom_id_assoc _).symm
    rw [e]
    infer_instance
  let φ : (alphaToCompact (orientationM R (m+1) M)).diagram ≅ (G R m M).diagram :=
    (a2cIso θ).symm ≪≫ asIso (alphaCounit (G R m M))
  let d : (G R m M).diagram ⟶ (bK R m M).diagram :=
    orientationBoundaryMap R (m+1) M ≫ ν.hom
  let ψ : (orientationM R (m+1) M).Hom (orientationBoundaryPushforward R (m+1) M) :=
    θ.inv ≫ alphaToOpenMap d ≫ β.inv
  let φ' : (alphaToCompact (orientationBoundaryPushforward R (m+1) M)).diagram ≅
      (boundaryTargetK R (m+1) M).diagram :=
    a2cIso β ≪≫ asIso (alphaCounit (bK R m M)) ≪≫ ν.symm
  refine ⟨⟨φ⟩, ⟨ν⟩, ψ, φ, φ', ?_, fun x => ?_⟩
  · have hψ : alphaToCompactMap ψ ≫ alphaToCompactMap β.hom =
        alphaToCompactMap θ.inv ≫ alphaToCompactMap (alphaToOpenMap d) := by
      rw [← alphaToCompactMap_comp, ← alphaToCompactMap_comp]
      congr 1
      show (θ.inv ≫ alphaToOpenMap d ≫ β.inv) ≫ β.hom = θ.inv ≫ alphaToOpenMap d
      rw [Category.assoc, Category.assoc, β.inv_hom_id, Category.comp_id]
    have hd := alphaCounit_naturality (R := R) d
    show (alphaToCompactMap θ.inv ≫ alphaCounit (G R m M)) ≫ orientationBoundaryMap R (m+1) M =
      alphaToCompactMap ψ ≫ alphaToCompactMap β.hom ≫ alphaCounit (bK R m M) ≫ ν.inv
    rw [← Category.assoc (alphaToCompactMap ψ), hψ, Category.assoc, Category.assoc,
      ← Category.assoc (alphaToCompactMap (alphaToOpenMap d)), hd, Category.assoc]
    refine congrArg (fun f => alphaToCompactMap θ.inv ≫ alphaCounit (G R m M) ≫ f) ?_
    show orientationBoundaryMap R (m+1) M = (orientationBoundaryMap R (m+1) M ≫ ν.hom) ≫ ν.inv
    rw [Category.assoc, ν.hom_inv_id, Category.comp_id]
  · have hinj : Function.Injective
        (aroundStalkMap (orientationRelBoundaryInclusion R (m+1) M) {x}) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      let K : KSet M := ⟨{x}, isCompact_singleton⟩
      obtain ⟨U, hU, s, rfl⟩ := germ_rep (orientationRelBoundary R (m+1) M) K z
      have h1 : (aroundι (orientationM R (m+1) M) U K hU).hom
          (((orientationRelBoundaryInclusion R (m+1) M).app (op U)).hom s) = 0 :=
        (congrArg (fun f => f.hom s) (aroundι_map
          (orientationRelBoundaryInclusion R (m+1) M) U K hU)).symm.trans hz
      obtain ⟨V, hV, i, h2⟩ := germ_eq_zero _ K U hU _ h1
      have h3 : ((orientationRelBoundary R (m+1) M).res U V i).hom s = 0 := Subtype.ext h2
      have h4 := germ_res (orientationRelBoundary R (m+1) M) U V i K hV s
      rw [h3, map_zero] at h4
      exact h4.symm
    by_cases hx : x ∈ boundaryPoints (m+1) M
    · have hsrc : ∀ t : aroundSections (orientationRelBoundary R (m+1) M) {x}, t = 0 := by
        intro t
        let K : KSet M := ⟨{x}, isCompact_singleton⟩
        obtain ⟨U, hU, s, rfl⟩ := germ_rep (orientationRelBoundary R (m+1) M) K t
        obtain ⟨V, hxV, hVU, h0⟩ := s.2 x (hU rfl) (fun ⟨y, hy⟩ => hx (hy ▸ y.2))
        have hV : K.1 ⊆ V.1 := singleton_subset_iff.mpr hxV
        have h3 : ((orientationRelBoundary R (m+1) M).res U V hVU).hom s = 0 := Subtype.ext h0
        have h4 := germ_res (orientationRelBoundary R (m+1) M) U V hVU K hV s
        rw [h3, map_zero] at h4
        exact h4.symm
      have hbij : Function.Bijective (aroundStalkMap ψ {x}) := by
        let K : KSet M := ⟨{x}, isCompact_singleton⟩
        have hdel : IsIso ((orientationBoundaryMap R (m+1) M).app (op K)) :=
          (ConcreteCategory.isIso_iff_bijective _).2 (del_bij R m M x hx)
        have hν : IsIso (ν.hom.app (op K)) := isIso_app ν _
        have hdK : IsIso (d.app (op K)) := by
          show IsIso ((orientationBoundaryMap R (m+1) M).app (op K) ≫ ν.hom.app (op K))
          infer_instance
        have hεG : IsIso ((alphaCounit (G R m M)).app (op K)) := inferInstance
        have hεB : IsIso ((alphaCounit (bK R m M)).app (op K)) := inferInstance
        have hn : (alphaToCompactMap (alphaToOpenMap d)).app (op K) ≫
            (alphaCounit (bK R m M)).app (op K) =
            (alphaCounit (G R m M)).app (op K) ≫ d.app (op K) :=
          congrArg (fun f => f.app (op K)) (alphaCounit_naturality (R := R) d)
        have hmid : IsIso ((alphaToCompactMap (alphaToOpenMap d)).app (op K)) := by
          have : IsIso ((alphaToCompactMap (alphaToOpenMap d)).app (op K) ≫
              (alphaCounit (bK R m M)).app (op K)) := by
            rw [hn]
            infer_instance
          exact IsIso.of_isIso_comp_right _ ((alphaCounit (bK R m M)).app (op K))
        have hθ : IsIso ((alphaToCompactMap θ.inv).app (op K)) := isIso_app (a2cIso θ.symm) _
        have hβ : IsIso ((alphaToCompactMap β.inv).app (op K)) := isIso_app (a2cIso β.symm) _
        have hψ : IsIso ((alphaToCompactMap ψ).app (op K)) := by
          have e : alphaToCompactMap ψ = alphaToCompactMap θ.inv ≫
              alphaToCompactMap (alphaToOpenMap d) ≫ alphaToCompactMap β.inv := by
            rw [← alphaToCompactMap_comp, ← alphaToCompactMap_comp]
          rw [e, NatTrans.comp_app, NatTrans.comp_app]
          infer_instance
        exact (ConcreteCategory.isIso_iff_bijective _).1 hψ
      refine ⟨hinj, hbij.2, fun s => ⟨fun h => ⟨0, ?_⟩, fun ⟨t, ht⟩ => ?_⟩⟩
      · rw [map_zero]
        exact (hbij.1 (h.trans (map_zero _).symm)).symm
      · rw [← ht, hsrc t, map_zero, map_zero]
    · have hxi : x ∈ interiorPoints (m+1) M := by
        by_contra h
        exact hx h
      let K : KSet M := ⟨{x}, isCompact_singleton⟩
      let W : Opens M := ⟨interiorPoints (m+1) M, isOpen_interiorPoints (m+1) M⟩
      have htgt : ∀ z : aroundSections (orientationBoundaryPushforward R (m+1) M) {x}, z = 0 := by
        intro z
        obtain ⟨U, hU, s, rfl⟩ := germ_rep (orientationBoundaryPushforward R (m+1) M) K z
        have hV : K.1 ⊆ (U ⊓ W : Opens M).1 :=
          fun y hy => ⟨hU hy, by rw [mem_singleton_iff.1 hy]; exact hxi⟩
        have h0 : ((orientationBoundaryPushforward R (m+1) M).res U (U ⊓ W) inf_le_left).hom s =
            0 :=
          pushforward_interior R m M (U ⊓ W) (fun y hy => hy.2) _
        have h4 := germ_res (orientationBoundaryPushforward R (m+1) M) U (U ⊓ W) inf_le_left
          K hV s
        rw [h0, map_zero] at h4
        exact h4.symm
      have hsurj : ∀ s : aroundSections (orientationM R (m+1) M) {x},
          ∃ t, aroundStalkMap (orientationRelBoundaryInclusion R (m+1) M) {x} t = s := by
        intro z
        obtain ⟨U, hU, s, rfl⟩ := germ_rep (orientationM R (m+1) M) K z
        have hV : K.1 ⊆ (U ⊓ W : Opens M).1 :=
          fun y hy => ⟨hU hy, by rw [mem_singleton_iff.1 hy]; exact hxi⟩
        let r := ((orientationM R (m+1) M).res U (U ⊓ W) inf_le_left).hom s
        have hr : zeroNearOutside (interiorInclusion (m+1) M) (orientationInterior R (m+1) M)
            (U ⊓ W) r :=
          fun y hy hout => absurd ⟨⟨y, hy.2⟩, rfl⟩ hout
        let t : (orientationRelBoundary R (m+1) M).obj (U ⊓ W) := ⟨r, hr⟩
        refine ⟨(aroundι (orientationRelBoundary R (m+1) M) (U ⊓ W) K hV).hom t, ?_⟩
        refine (congrArg (fun f => f.hom t) (aroundι_map
          (orientationRelBoundaryInclusion R (m+1) M) (U ⊓ W) K hV)).trans ?_
        exact germ_res (orientationM R (m+1) M) U (U ⊓ W) inf_le_left K hV s
      refine ⟨hinj, fun z => ⟨0, by rw [htgt z, map_zero]⟩,
        fun s => ⟨fun _ => hsurj s, fun _ => htgt _⟩⟩

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention

/-- The orientation cone comparison, the boundary target comparison and the boundary sequence. -/
theorem orientationBoundary (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type)
    [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] :
    OrientationConeComparison (R := R) (n := n) (M := M) ∧
    BoundaryTargetComparison (R := R) (n := n) (M := M) ∧
    OrientationBoundarySequence (R := R) (n := n) (M := M) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by have := NeZero.ne n; omega⟩
  exact OB.sequence R m M

end ImplicitAtlas.Impl.Full.HA.ReliefConvention
