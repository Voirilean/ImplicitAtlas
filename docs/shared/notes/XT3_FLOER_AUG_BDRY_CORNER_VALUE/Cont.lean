import ImplicitAtlas.Impl.Full.DR.DualSheaf.Basic
import ImplicitAtlas.Impl.Full.VA.OrientedComparison.Coefficients
import ImplicitAtlas.Impl.Full.HA.StalkKernel
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.HA.LocalCoefficientOperations

/-!
# Germs of orientation sections vanishing on a set accumulating at a point

An orientation system is locally the constant sheaf `R`. So a section whose germ vanishes at
points accumulating at `x` has zero germ at `x`.
-/

open CategoryTheory TopologicalSpace Opposite Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR.DualSheaf

noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value

variable {X R : Type} [TopologicalSpace X] [CommRing R]

theorem germ_zero_of_accum (O : GA.OrientationSystem X R) (W : Opens X) (x : X) (hx : x ∈ W)
    (a : O.openModule.obj W)
    (near : ∀ N ∈ 𝓝 x, ∃ y ∈ N, ∃ hy : y ∈ W, openGerm O.openModule W y hy a = 0) :
    openGerm O.openModule W x hx a = 0 := by
  obtain ⟨U, hxU, ⟨e⟩⟩ := O.rankOne x
  let V : Opens U := ⟨Subtype.val ⁻¹' (W : Set X), W.2.preimage continuous_subtype_val⟩
  have hV : img U V ≤ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  have hVV : ∀ V' : Opens U, V' ≤ V → img U V' ≤ img U V := fun V' h => img_mono U h
  let a' := O.openModule.res W (img U V) hV a
  let s := fun V' : Opens U =>
    inverseOpenSection (openInclusion U) O.openModule V' (img U V') subset_rfl
  let c := (e.hom.app (op V)) (s V a')
  have nat : ∀ (V' : Opens U) (h : V' ≤ V),
      (constantOpen (X := U) (ModuleCat.of R R)).res V V' h c =
        (e.hom.app (op V')) (s V' (O.openModule.res (img U V) (img U V') (hVV V' h) a')) := by
    intro V' h
    have n1 := ConcreteCategory.congr_hom (e.hom.naturality (homOfLE h).op) (s V a')
    have r1 := ConcreteCategory.congr_hom (inverseOpenSection_res (openInclusion U)
      O.openModule h (img U V) subset_rfl) a'
    have r2 := ConcreteCategory.congr_hom (inverseOpenSection_representative (openInclusion U)
      O.openModule V' (V := img U V) (V' := img U V') (hVV V' h) subset_rfl) a'
    refine n1.symm.trans ?_
    exact congrArg (fun t => (e.hom.app (op V')) t) (r1.trans r2.symm)
  have hxV : (⟨x, hxU⟩ : U) ∈ V := hx
  have lc := cval_locallyConstant (ModuleCat.of R R) V c
  obtain ⟨N', hN', hxN', hc⟩ := (IsLocallyConstant.iff_exists_open _).mp lc ⟨⟨x, hxU⟩, hxV⟩
  let N : Opens U := ⟨Subtype.val '' N', V.2.isOpenMap_subtype_val _ hN'⟩
  have hNV : N ≤ V := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hNX : (img U N : Set X) ∈ 𝓝 x :=
    (img U N).2.mem_nhds ⟨⟨x, hxU⟩, ⟨⟨⟨x, hxU⟩, hxV⟩, hxN', rfl⟩, rfl⟩
  obtain ⟨y, hyN, hyW, hy0⟩ := near _ hNX
  obtain ⟨W', hyW', hW', hz⟩ :=
    (ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff O.openModule W y hyW a).mp hy0
  obtain ⟨z, hzN, rfl⟩ := hyN
  have zero : cval (ModuleCat.of R R) V ⟨x, hxU⟩ hxV c = 0 := by
    let V' : Opens U := ⟨Subtype.val ⁻¹' (W' : Set X), W'.2.preimage continuous_subtype_val⟩ ⊓ V
    have hV' : V' ≤ V := inf_le_right
    have hsub : img U V' ≤ W' := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw.1
    have azero : O.openModule.res (img U V) (img U V') (hVV V' hV') a' = 0 := by
      have e1 := ConcreteCategory.congr_hom (O.openModule.res_comp W (img U V) (img U V') hV
        (hVV V' hV')) a
      have e2 := ConcreteCategory.congr_hom (O.openModule.res_comp W W' (img U V') hW' hsub) a
      have e3 : O.openModule.res W (img U V') ((hVV V' hV').trans hV) a = 0 := by
        refine e2.symm.trans ?_
        show O.openModule.res W' (img U V') hsub (O.openModule.res W W' hW' a) = 0
        rw [hz, map_zero]
      exact e1.trans e3
    have c0 : (constantOpen (X := U) (ModuleCat.of R R)).res V V' hV' c = 0 := by
      rw [nat V' hV', azero, map_zero, map_zero]
    have zV : z ∈ V := hNV hzN
    have zV' : z ∈ V' := ⟨hyW', zV⟩
    have v1 : cval (ModuleCat.of R R) V z zV c = 0 := by
      have := cval_res (ModuleCat.of R R) hV' z zV' c
      rw [c0, map_zero] at this
      exact this.symm
    obtain ⟨w, hw, hwz⟩ := hzN
    have : w = ⟨z, zV⟩ := Subtype.ext hwz
    subst this
    exact (hc _ hw).symm.trans v1
  have cN : (constantOpen (X := U) (ModuleCat.of R R)).res V N hNV c = 0 := by
    apply c_ext
    intro y hy
    rw [cval_res, map_zero]
    obtain ⟨w, hw, rfl⟩ := hy
    exact (hc w hw).trans zero
  have sN : s N (O.openModule.res (img U V) (img U N) (hVV N hNV) a') = 0 := by
    have h1 := nat N hNV
    rw [cN] at h1
    have inj : Function.Injective (e.hom.app (op N)) := by
      intro p q h
      have := congrArg (e.inv.app (op N)) h
      rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        Iso.hom_inv_id_app, ConcreteCategory.id_apply, ConcreteCategory.id_apply] at this
    apply inj
    rw [map_zero]
    exact h1.symm
  have aN : O.openModule.res (img U V) (img U N) (hVV N hNV) a' = 0 := by
    apply (inverseOpenSection_bijective O.sheaf U N).1
    rw [map_zero]
    exact sN
  have xN : x ∈ img U N := mem_of_mem_nhds hNX
  have e1 := ConcreteCategory.congr_hom (O.openModule.res_comp W (img U V) (img U N) hV
    (hVV N hNV)) a
  have e2 : O.openModule.res W (img U N) ((hVV N hNV).trans hV) a = 0 := e1.symm.trans aN
  rw [← openGerm_res O.openModule ((hVV N hNV).trans hV) x xN a, e2, map_zero]

theorem valueAt_zero_of_accum [T2Space X] (O : GA.OrientationSystem X R) (K : KSet X) (x : X)
    (hx : x ∈ K.1) (s : (VA.orientationSections O ∅).obj K)
    (near : ∀ N ∈ 𝓝 x, ∃ y ∈ N, ∃ hy : y ∈ K.1, VA.valueAt O ∅ K y hy s = 0) :
    VA.valueAt O ∅ K x hx s = 0 := by
  obtain ⟨V, hKV, a, rfl⟩ := germ_exists (VA.vanishingOpen O ∅) K.1 s
  have key : ∀ (y : X) (hy : y ∈ K.1),
      VA.valueAt O ∅ K y hy (germι (VA.vanishingOpen O ∅) K.1 V hKV a) =
        openGerm O.openModule V y (hKV hy) ((VA.vanishingIncl O ∅).app (op V) a) := by
    intro y hy
    have r := ConcreteCategory.congr_hom (aroundRes_ι (VA.vanishingOpen O ∅)
      (Set.singleton_subset_iff.mpr hy) (op ⟨V, hKV⟩)) a
    refine (congrArg (aroundStalkMap (VA.vanishingIncl O ∅) {y}) r).trans ?_
    exact ConcreteCategory.congr_hom (aroundStalkMap_ι (VA.vanishingIncl O ∅) {y}
      (op ⟨V, Set.singleton_subset_iff.mpr (hKV hy)⟩)) a
  rw [key x hx]
  refine germ_zero_of_accum O V x (hKV hx) _ (fun N hN => ?_)
  obtain ⟨y, hyN, hy, h0⟩ := near N hN
  exact ⟨y, hyN, hKV hy, (key y hy).symm.trans h0⟩

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value
