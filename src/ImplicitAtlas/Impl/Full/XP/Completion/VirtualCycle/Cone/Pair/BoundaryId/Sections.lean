import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.VA.VirtualFunctional.Basic
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main

/-!
Sections of `i_* F` for the closed embedding `i : ∂X → X` are the sections of `F`
around `i⁻¹`; used to read the boundary identification on `X`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  {R : Type} [CommRing R]

theorem hom_eq_apply {M N : ModuleCat.{0} R} {f g : M ⟶ N} (e : f = g) (b : M) :
    f.hom b = g.hom b := by rw [e]

/-- The largest open of `X` whose trace on `∂X` is `V`. -/
def extOpen (V : Opens ↥A.boundary) : Opens X :=
  ⟨(Subtype.val '' (V : Set ↥A.boundary)ᶜ)ᶜ,
    ((A.boundary_closed.isClosedEmbedding_subtypeVal.isClosedMap _ V.2.isClosed_compl).isOpen_compl)⟩

theorem mem_extOpen (V : Opens ↥A.boundary) (y : ↥A.boundary) :
    y.val ∈ extOpen A V ↔ y ∈ V := by
  constructor
  · intro h
    by_contra hy
    exact h ⟨y, hy, rfl⟩
  · rintro hy ⟨z, hz, e⟩
    exact hz (Subtype.val_injective e ▸ hy)

theorem subset_extOpen (S : Set X) (V : Opens ↥A.boundary)
    (h : (Subtype.val ⁻¹' S : Set ↥A.boundary) ⊆ V) : S ⊆ (extOpen A V : Set X) := by
  rintro s hs ⟨y, hy, rfl⟩
  exact hy (h hs)

theorem aroundPreimage_ι (F : HA.OpenModule R ↥A.boundary) (S : Set X) (U : Opens X)
    (hU : S ⊆ U.1) (b : (HA.directOpen (GA.boundaryInclusion A) F).obj U) :
    aroundPreimage (GA.boundaryInclusion A) F S
        (colimit.ι (HA.openAroundDiagram (HA.directOpen (GA.boundaryInclusion A) F) S)
          (op ⟨U, hU⟩) b) =
      colimit.ι (HA.openAroundDiagram F (GA.boundaryInclusion A ⁻¹' S))
        (op ⟨Opens.comap (GA.boundaryInclusion A) U, Set.preimage_mono hU⟩) b := by
  have e : colimit.ι (HA.openAroundDiagram (HA.directOpen (GA.boundaryInclusion A) F) S)
          (op ⟨U, hU⟩) ≫ aroundPreimage (GA.boundaryInclusion A) F S =
      colimit.ι (HA.openAroundDiagram F (GA.boundaryInclusion A ⁻¹' S))
        (op ⟨Opens.comap (GA.boundaryInclusion A) U, Set.preimage_mono hU⟩) := by
    unfold aroundPreimage
    exact colimit.ι_desc _ _
  exact hom_eq_apply e b

theorem aroundPreimage_bijective (F : HA.OpenModule R ↥A.boundary) (S : Set X) :
    Function.Bijective (aroundPreimage (GA.boundaryInclusion A) F S) := by
  constructor
  · refine (injective_iff_map_eq_zero (aroundPreimage (GA.boundaryInclusion A) F S).hom).mpr ?_
    intro a ha
    obtain ⟨U, hU, b, rfl⟩ := HA.Impl.AroundKernel.exists_rep
      (F := HA.directOpen (GA.boundaryInclusion A) F) (S := S) a
    replace ha := (aroundPreimage_ι A F S U hU b).symm.trans ha
    obtain ⟨W, hW, hWU, hz⟩ := (HA.Impl.AroundKernel.around_eq_zero_iff F _ _ _ b).mp ha
    have hU' : S ⊆ (U ⊓ extOpen A W : Opens X).1 :=
      Set.subset_inter hU (subset_extOpen A S W hW)
    have hle : U ⊓ extOpen A W ≤ U := inf_le_left
    rw [← HA.Impl.AroundKernel.around_ι_res (HA.directOpen (GA.boundaryInclusion A) F) S hU hU'
      hle b]
    have hUW : Opens.comap (GA.boundaryInclusion A) (U ⊓ extOpen A W) ≤ W :=
      fun y hy => (mem_extOpen A W y).mp hy.2
    have e : (F.res W (Opens.comap (GA.boundaryInclusion A) (U ⊓ extOpen A W)) hUW).hom
          ((F.res (Opens.comap (GA.boundaryInclusion A) U) W hWU).hom b) =
        (F.res (Opens.comap (GA.boundaryInclusion A) U)
          (Opens.comap (GA.boundaryInclusion A) (U ⊓ extOpen A W)) (hUW.trans hWU)).hom b :=
      hom_eq_apply (F.res_comp (Opens.comap (GA.boundaryInclusion A) U) W
        (Opens.comap (GA.boundaryInclusion A) (U ⊓ extOpen A W)) hWU hUW) b
    have hz' : (F.res (Opens.comap (GA.boundaryInclusion A) U) W hWU).hom b = 0 := hz
    rw [hz', map_zero] at e
    have this : (HA.directOpen (GA.boundaryInclusion A) F).res U (U ⊓ extOpen A W) hle b = 0 :=
      e.symm
    rw [this, map_zero]
  · intro c
    obtain ⟨V, hV, b, rfl⟩ := HA.Impl.AroundKernel.exists_rep (F := F)
      (S := GA.boundaryInclusion A ⁻¹' S) c
    have hU : S ⊆ (extOpen A V).1 := subset_extOpen A S V hV
    have hle : Opens.comap (GA.boundaryInclusion A) (extOpen A V) ≤ V :=
      fun y hy => (mem_extOpen A V y).mp hy
    refine ⟨colimit.ι (HA.openAroundDiagram (HA.directOpen (GA.boundaryInclusion A) F) S)
      (op ⟨extOpen A V, hU⟩) (F.res V _ hle b), ?_⟩
    refine (aroundPreimage_ι A F S _ hU _).trans ?_
    exact HA.Impl.AroundKernel.around_ι_res F _ hV _ hle b

/-- `Γ(S; i_* F) ≅ Γ(i⁻¹ S; F)`. -/
def pre (F : HA.OpenModule R ↥A.boundary) (S : Set X) :
    HA.aroundSections (HA.directOpen (GA.boundaryInclusion A) F) S ≃ₗ[R]
      HA.aroundSections F (GA.boundaryInclusion A ⁻¹' S) :=
  LinearEquiv.ofBijective (aroundPreimage (GA.boundaryInclusion A) F S).hom
    (aroundPreimage_bijective A F S)

theorem aroundPreimage_res (F : HA.OpenModule R ↥A.boundary) {S T : Set X} (h : T ⊆ S) :
    HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) F) h ≫
        aroundPreimage (GA.boundaryInclusion A) F T =
      aroundPreimage (GA.boundaryInclusion A) F S ≫
        HA.aroundRes F (Set.preimage_mono h) := by
  apply colimit.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  show (aroundPreimage (GA.boundaryInclusion A) F T).hom
      ((HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) F) h).hom
        ((colimit.ι (HA.openAroundDiagram (HA.directOpen (GA.boundaryInclusion A) F) S) U).hom b)) =
    (HA.aroundRes F (Set.preimage_mono h)).hom
      ((aroundPreimage (GA.boundaryInclusion A) F S).hom
        ((colimit.ι (HA.openAroundDiagram (HA.directOpen (GA.boundaryInclusion A) F) S) U).hom b))
  have h1 : (HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) F) h).hom
        ((colimit.ι (HA.openAroundDiagram (HA.directOpen (GA.boundaryInclusion A) F) S) U).hom b) =
      (colimit.ι (HA.openAroundDiagram (HA.directOpen (GA.boundaryInclusion A) F) T)
        (op ⟨U.unop.1, h.trans U.unop.2⟩)).hom b :=
    hom_eq_apply (HA.aroundRes_ι (HA.directOpen (GA.boundaryInclusion A) F) h U) b
  have h2 := aroundPreimage_ι A F T U.unop.1 (h.trans U.unop.2) b
  have h3 := aroundPreimage_ι A F S U.unop.1 U.unop.2 b
  have h4 : (HA.aroundRes F (Set.preimage_mono (f := GA.boundaryInclusion A) h)).hom
        ((colimit.ι (HA.openAroundDiagram F (GA.boundaryInclusion A ⁻¹' S))
          (op ⟨Opens.comap (GA.boundaryInclusion A) U.unop.1,
            Set.preimage_mono U.unop.2⟩)).hom b) =
      (colimit.ι (HA.openAroundDiagram F (GA.boundaryInclusion A ⁻¹' T))
        (op ⟨Opens.comap (GA.boundaryInclusion A) U.unop.1,
          (Set.preimage_mono h).trans (Set.preimage_mono U.unop.2)⟩)).hom b :=
    hom_eq_apply (HA.aroundRes_ι F (Set.preimage_mono (f := GA.boundaryInclusion A) h)
      (op ⟨Opens.comap (GA.boundaryInclusion A) U.unop.1, Set.preimage_mono U.unop.2⟩)) b
  exact (congrArg (aroundPreimage (GA.boundaryInclusion A) F T).hom h1).trans
    (h2.trans (h4.symm.trans (congrArg (HA.aroundRes F (Set.preimage_mono h)).hom h3).symm))

theorem pre_symm_res (F : HA.OpenModule R ↥A.boundary) {S T : Set X} (h : T ⊆ S)
    (t : HA.aroundSections F (GA.boundaryInclusion A ⁻¹' S)) :
    HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) F) h ((pre A F S).symm t) =
      (pre A F T).symm (HA.aroundRes F (Set.preimage_mono h) t) := by
  apply (pre A F T).injective
  rw [LinearEquiv.apply_symm_apply]
  have e : (aroundPreimage (GA.boundaryInclusion A) F T).hom
        ((HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) F) h).hom ((pre A F S).symm t)) =
      (HA.aroundRes F (Set.preimage_mono h)).hom
        ((aroundPreimage (GA.boundaryInclusion A) F S).hom ((pre A F S).symm t)) :=
    hom_eq_apply (aroundPreimage_res A F h) ((pre A F S).symm t)
  exact e.trans (congrArg (HA.aroundRes F (Set.preimage_mono h)) ((pre A F S).apply_symm_apply t))

/-- The stalk identification of `i_* o_{∂X}` is restriction from the preimage. -/
theorem boundaryDirectIso_pre (Obd : GA.OrientationSystem ↥A.boundary R) (S : Set X)
    (x : ↥A.boundary) (hx : x.val ∈ S)
    (a : HA.aroundSections (HA.directOpen (GA.boundaryInclusion A) Obd.openModule) S) :
    GA.boundaryDirectIso A Obd x
        (HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) Obd.openModule)
          (Set.singleton_subset_iff.mpr hx) a) =
      HA.aroundRes Obd.openModule
        (Set.singleton_subset_iff.mpr (show x ∈ GA.boundaryInclusion A ⁻¹' S from hx))
        (pre A Obd.openModule S a) := by
  obtain ⟨U, hU, b, rfl⟩ := HA.Impl.AroundKernel.exists_rep
    (F := HA.directOpen (GA.boundaryInclusion A) Obd.openModule) (S := S) a
  have h0 : pre A Obd.openModule S
        (colimit.ι (HA.openAroundDiagram
          (HA.directOpen (GA.boundaryInclusion A) Obd.openModule) S) (op ⟨U, hU⟩) b) =
      colimit.ι (HA.openAroundDiagram Obd.openModule (GA.boundaryInclusion A ⁻¹' S))
        (op ⟨Opens.comap (GA.boundaryInclusion A) U, Set.preimage_mono hU⟩) b :=
    aroundPreimage_ι A Obd.openModule S U hU b
  rw [h0]
  have h1 : (HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) Obd.openModule)
        (Set.singleton_subset_iff.mpr hx)).hom
        ((colimit.ι (HA.openAroundDiagram
          (HA.directOpen (GA.boundaryInclusion A) Obd.openModule) S) (op ⟨U, hU⟩)).hom b) =
      (HA.openGerm (HA.directOpen (GA.boundaryInclusion A) Obd.openModule) U x.val (hU hx)).hom b :=
    hom_eq_apply (HA.aroundRes_ι (HA.directOpen (GA.boundaryInclusion A) Obd.openModule)
      (Set.singleton_subset_iff.mpr hx) (op ⟨U, hU⟩)) b
  have h2 : (HA.aroundRes Obd.openModule
        (Set.singleton_subset_iff.mpr (show x ∈ GA.boundaryInclusion A ⁻¹' S from hx))).hom
        ((colimit.ι (HA.openAroundDiagram Obd.openModule (GA.boundaryInclusion A ⁻¹' S))
          (op ⟨Opens.comap (GA.boundaryInclusion A) U, Set.preimage_mono hU⟩)).hom b) =
      (HA.openGerm Obd.openModule (Opens.comap (GA.boundaryInclusion A) U) x (hU hx)).hom b :=
    hom_eq_apply (HA.aroundRes_ι Obd.openModule
      (Set.singleton_subset_iff.mpr (show x ∈ GA.boundaryInclusion A ⁻¹' S from hx))
      (op ⟨Opens.comap (GA.boundaryInclusion A) U, Set.preimage_mono hU⟩)) b
  refine (congrArg (GA.boundaryDirectIso A Obd x) h1).trans (Eq.trans ?_ h2.symm)
  exact GA.boundaryDirectIso_germ A Obd x U (hU hx) b

/-! ### Nothing vanishes on `∅` -/

def vanishingRetract (O : GA.OrientationSystem X R) : O.openModule.Hom (vanishingOpen O ∅) where
  app U := ModuleCat.ofHom (LinearMap.codRestrict (vanishingSubmodule O ∅ U.unop) LinearMap.id
    fun _ _ _ hB => absurd hB (Set.not_mem_empty _))
  naturality _ _ _ := rfl

theorem vanishingIncl_empty_bijective (O : GA.OrientationSystem X R) (S : Set X) :
    Function.Bijective (HA.aroundStalkMap (vanishingIncl O ∅) S) := by
  have h1 : vanishingIncl O ∅ ≫ vanishingRetract O = 𝟙 _ := by
    apply NatTrans.ext
    funext U
    rfl
  have h2 : vanishingRetract O ≫ vanishingIncl O ∅ = 𝟙 _ := by
    apply NatTrans.ext
    funext U
    rfl
  refine Function.bijective_iff_has_inverse.mpr
    ⟨HA.aroundStalkMap (vanishingRetract O) S, fun x => ?_, fun y => ?_⟩
  · have e : HA.aroundStalkMap (vanishingIncl O ∅) S ≫
        HA.aroundStalkMap (vanishingRetract O) S = 𝟙 _ := by
      rw [← HA.aroundStalkMap_comp, h1, HA.aroundStalkMap_id]
    exact hom_eq_apply e x
  · have e : HA.aroundStalkMap (vanishingRetract O) S ≫
        HA.aroundStalkMap (vanishingIncl O ∅) S = 𝟙 _ := by
      rw [← HA.aroundStalkMap_comp, h2, HA.aroundStalkMap_id]
    exact hom_eq_apply e y

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId
end
