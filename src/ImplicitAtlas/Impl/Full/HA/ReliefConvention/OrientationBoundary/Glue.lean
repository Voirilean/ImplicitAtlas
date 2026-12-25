import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary.Compare

/-!
# Surjectivity of the comparison and the orientation cone isomorphism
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

variable (R : Type) [CommRing R] (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]

/-- The property that a section of `H⁰` over `V` induces the given family `t` over `U`. -/
def Matches (U V : Opens M)
    (t : insideSections (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U))
    (s : insideSections (G R m M) V) : Prop :=
  ∀ (K : KSet ↥(interiorPoints (m+1) M)) (h : (J m M K).1 ⊆ V.1)
    (hU : K.1 ⊆ (preU m M U).1),
    (insideπ (G R m M) V (J m M K) h).hom s =
      kap R m M K ((insideπ (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U) K hU).hom t)

theorem sub_of_J (K L : KSet ↥(interiorPoints (m+1) M)) (h : (J m M L).1 ⊆ (J m M K).1) :
    L.1 ⊆ K.1 := by
  intro y hy
  obtain ⟨z, hz, e⟩ := h ⟨y, hy, rfl⟩
  exact Subtype.val_injective e ▸ hz

theorem tk_res (U : Opens M)
    (t : insideSections (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U))
    (K L : KSet ↥(interiorPoints (m+1) M)) (h : L.1 ⊆ K.1) (hK : K.1 ⊆ (preU m M U).1) :
    ((G R m M).res (J m M K) (J m M L) (image_mono h)).hom
      (kap R m M K ((insideπ (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U) K hK).hom t)) =
    kap R m M L ((insideπ (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U) L
      (h.trans hK)).hom t) := by
  rw [kap_res R m M K L h]
  exact congrArg (kap R m M L)
    (inside_proj_res (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U) K L hK h t)

theorem int_section (U : Opens M)
    (t : insideSections (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U))
    (V : Opens M) (hVU : V ≤ U) (hVi : (V : Set M) ⊆ interiorPoints (m+1) M) :
    ∃ s : insideSections (G R m M) V, Matches R m M U V t s := by
  have hJ : ∀ K : CompactInside V, ∃ K' : KSet ↥(interiorPoints (m+1) M), J m M K' = K.1 :=
    fun K => J_surj m M K.1 (K.2.trans hVi)
  choose K' hK' using hJ
  have hK'U : ∀ K : CompactInside V, (K' K).1 ⊆ (preU m M U).1 := by
    intro K y hy
    have : (J m M (K' K)).1 ⊆ V.1 := by
      rw [hK' K]
      exact K.2
    exact hVU (this ⟨y, hy, rfl⟩)
  have hle : ∀ K : CompactInside V, K.1.1 ⊆ (J m M (K' K)).1 := fun K => by rw [hK' K]
  let g : ∀ K : CompactInside V, (G R m M).obj K.1 := fun K =>
    ((G R m M).res (J m M (K' K)) K.1 (hle K)).hom (kap R m M (K' K)
      ((insideπ (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U) (K' K) (hK'U K)).hom t))
  have key : ∀ (K : CompactInside V) (L : KSet ↥(interiorPoints (m+1) M))
      (hL : (J m M L).1 ⊆ K.1.1) (hLU : L.1 ⊆ (preU m M U).1),
      ((G R m M).res K.1 (J m M L) hL).hom (g K) =
        kap R m M L ((insideπ (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U) L hLU).hom t) := by
    intro K L hL hLU
    have hLK : L.1 ⊆ (K' K).1 := sub_of_J m M (K' K) L (hL.trans (hle K))
    have e := diagram_res_res (G R m M) (U := J m M (K' K)) (V := K.1) (W := J m M L) (hle K) hL
      (kap R m M (K' K) ((insideπ (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U)
        (K' K) (hK'U K)).hom t))
    exact e.trans (tk_res R m M U t (K' K) L hLK (hK'U K))
  obtain ⟨s, hs⟩ := inside_mk (G R m M) V g (fun K L h => by
    have hL := hK' L
    have hLK : (J m M (K' L)).1 ⊆ K.1.1 := by
      rw [hL]
      exact h
    have e := key K (K' L) hLK (hK'U L)
    have e2 := diagram_res_res (G R m M) (U := K.1) (V := L.1) (W := J m M (K' L)) h
      (by rw [hL]) (g K)
    have e3 := key L (K' L) (by rw [hL]) (hK'U L)
    have inj : Function.Injective
        ((G R m M).res L.1 (J m M (K' L)) (by rw [hL])).hom := by
      have hback : L.1.1 ⊆ (J m M (K' L)).1 := by rw [hL]
      intro a b hab
      have back := fun c => diagram_res_res (G R m M) (U := L.1) (V := J m M (K' L)) (W := L.1)
        (by rw [hL]) hback c
      have hid : ∀ c, ((G R m M).res L.1 L.1 (hback.trans (by rw [hL]))).hom c = c :=
        fun c => ConcreteCategory.congr_hom ((G R m M).res_id L.1) c
      have h2 := congrArg ((G R m M).res (J m M (K' L)) L.1 hback).hom hab
      rw [back, back, hid, hid] at h2
      exact h2
    exact inj (e2.trans (e.trans e3.symm)))
  refine ⟨s, fun L hL hLU => ?_⟩
  rw [hs (J m M L) hL]
  have e := key ⟨J m M L, hL⟩ L subset_rfl hLU
  have hid : ((G R m M).res (J m M L) (J m M L) le_rfl).hom (g ⟨J m M L, hL⟩) =
      g ⟨J m M L, hL⟩ := ConcreteCategory.congr_hom ((G R m M).res_id (J m M L)) _
  rw [show ((G R m M).res (J m M L) (J m M L) _).hom (g ⟨J m M L, hL⟩) = g ⟨J m M L, hL⟩ from hid] at e
  exact e

theorem bdry_section (U : Opens M)
    (t : insideSections (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U))
    (x : M) (hx : x ∈ boundaryPoints (m+1) M) (hxU : x ∈ U) :
    ∃ V : Opens M, x ∈ V ∧ V ≤ U ∧ ∃ s : insideSections (G R m M) V, Matches R m M U V t s := by
  obtain ⟨F, hF⟩ := frame_exists m M x hx U.1 U.2 hxU
  have hDU := F.D_sub_of U.1 hF
  have hVU : F.Vx ≤ U := fun y hy => hDU (F.Vx_sub_D hy)
  have hXint : LocallyCompactSpace ↥(interiorPoints (m+1) M) :=
    (isOpen_interiorPoints (m+1) M).locallyCompactSpace
  obtain ⟨c, hc⟩ := inside_mk (G R m M) F.Vx
    (fun K => F.cl R K.1 (K.2.trans F.Vx_sub_D))
    (fun K L h => F.cl_res R K.1 L.1 (K.2.trans F.Vx_sub_D) h)
  let σ := thetaF R m M F.Vx c
  have hσπ : ∀ (K : KSet ↥(interiorPoints (m+1) M)) (h : K.1 ⊆ (preU m M F.Vx).1),
      (insideπ (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M F.Vx) K h).hom σ =
        (kap R m M K).symm (F.cl R (J m M K)
          ((J_sub m M F.Vx K h).trans F.Vx_sub_D)) := by
    intro K h
    show (insideπ _ (preU m M F.Vx) K h).hom (thetaF R m M F.Vx c) = _
    rw [thetaF_π, hc]
  have hσ : ∀ (z : ↥(interiorPoints (m+1) M)) (hz : z ∈ preU m M F.Vx),
      Function.Bijective (fun r : R => r • evP R (m+1) (preU m M F.Vx) z hz σ) := by
    intro z hz
    have hsub : ({z} : Set ↥(interiorPoints (m+1) M)) ⊆ (preU m M F.Vx).1 :=
      singleton_subset_iff.mpr hz
    have e : evP R (m+1) (preU m M F.Vx) z hz σ =
        (kap R m M ⟨{z}, isCompact_singleton⟩).symm (F.cl R (J m M ⟨{z}, isCompact_singleton⟩)
          ((J_sub m M F.Vx _ hsub).trans F.Vx_sub_D)) :=
      hσπ ⟨{z}, isCompact_singleton⟩ hsub
    have hg := F.cl_gen' R (J m M ⟨{z}, isCompact_singleton⟩) z.1 image_singleton
      ((J_sub m M F.Vx ⟨{z}, isCompact_singleton⟩ hsub).trans F.Vx_sub_D)
    have e2 : (fun r : R => r • evP R (m+1) (preU m M F.Vx) z hz σ) =
        (kap R m M ⟨{z}, isCompact_singleton⟩).symm ∘ (fun r : R => r •
          F.cl R (J m M ⟨{z}, isCompact_singleton⟩)
            ((J_sub m M F.Vx _ hsub).trans F.Vx_sub_D)) := by
      funext r
      rw [Function.comp_apply, map_smul, e]
    rw [e2]
    exact (LinearEquiv.bijective _).comp hg
  have hpre : preU m M F.Vx ≤ preU m M U := fun y hy => hVU hy
  let τ := ((orientationOpen R (m+1) ↥(interiorPoints (m+1) M)).res (preU m M U) (preU m M F.Vx)
    hpre) t
  have hcoef : ∀ z : preU m M F.Vx, ∃ r : R,
      r • evP R (m+1) (preU m M F.Vx) z.1 z.2 σ = evP R (m+1) (preU m M F.Vx) z.1 z.2 τ :=
    fun z => (hσ z.1 z.2).surjective _
  choose f hf using hcoef
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro y
    obtain ⟨W, hWV, hyW, r, hr⟩ := frame_coeff (interior_charts (m+1) M) (preU m M F.Vx) σ hσ
      (preU m M F.Vx) le_rfl τ y.1 y.2
    have hfr : ∀ z : preU m M F.Vx, z.1 ∈ W → f z = r := by
      intro z hz
      exact (hσ z.1 z.2).injective ((hf z).trans (hr z.1 hz))
    refine ⟨Subtype.val ⁻¹' (W : Set ↥(interiorPoints (m+1) M)),
      W.2.preimage continuous_subtype_val, hyW, fun z hz => ?_⟩
    rw [hfr z hz, hfr y hyW]
  have hconn : PreconnectedSpace (preU m M F.Vx) :=
    Subtype.preconnectedSpace (show IsPreconnected
      ((preU m M F.Vx : Opens ↥(interiorPoints (m+1) M)) : Set ↥(interiorPoints (m+1) M))
      from F.Vx_int_preconnected)
  obtain ⟨z0, hz0V, hz0i⟩ := F.Vx_int_nonempty
  let w0 : preU m M F.Vx := ⟨⟨z0, hz0i⟩, hz0V⟩
  have hτ : τ = f w0 • σ := by
    rw [← sub_eq_zero]
    refine section_zero (interior_charts (m+1) M) (preU m M F.Vx) _ (fun y hy => ?_)
    rw [map_sub, map_smul, ← hf ⟨y, hy⟩,
      hloc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ w0, sub_self]
  refine ⟨F.Vx, F.x_mem_Vx, hVU, f w0 • c, fun K h hU => ?_⟩
  have hKV : K.1 ⊆ (preU m M F.Vx).1 := fun y hy => h ⟨y, hy, rfl⟩
  have e1 : (insideπ (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M F.Vx) K hKV).hom τ =
      (insideπ (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U) K hU).hom t :=
    inside_res_apply (orientationK R (m+1) ↥(interiorPoints (m+1) M)) hpre K hKV t
  rw [← e1, hτ, map_smul, map_smul, map_smul, hc, hσπ K hKV, LinearEquiv.apply_symm_apply]

theorem theta_surjective (U : Opens M) : Function.Surjective (thetaL R m M U) := by
  intro t
  let Uint : Opens M := U ⊓ ⟨interiorPoints (m+1) M, isOpen_interiorPoints (m+1) M⟩
  obtain ⟨s0, hs0⟩ := int_section R m M U t Uint inf_le_left inf_le_right
  have hex : ∀ x : {x : M // x ∈ U ∧ x ∈ boundaryPoints (m+1) M},
      ∃ V : Opens M, x.1 ∈ V ∧ V ≤ U ∧ ∃ s : insideSections (G R m M) V, Matches R m M U V t s :=
    fun x => bdry_section R m M U t x.1 x.2.2 x.2.1
  choose V hxV hVU s hs using hex
  let C : Option {x : M // x ∈ U ∧ x ∈ boundaryPoints (m+1) M} → Opens M :=
    fun a => a.elim Uint V
  have hle : ∀ a, C a ≤ U := by
    intro a
    cases a with
    | none => exact inf_le_left
    | some x => exact hVU x
  have hsec : ∀ a, ∃ c : insideSections (G R m M) (C a), Matches R m M U (C a) t c := by
    intro a
    cases a with
    | none => exact ⟨s0, hs0⟩
    | some x => exact ⟨s x, hs x⟩
  choose c hc using hsec
  have hcompat : ∀ a b,
      ((alphaToOpen (G R m M)).res (C a) (C a ⊓ C b) inf_le_left).hom (c a) =
      ((alphaToOpen (G R m M)).res (C b) (C a ⊓ C b) inf_le_right).hom (c b) := by
    intro a b
    rw [← sub_eq_zero]
    refine theta_injective R m M (C a ⊓ C b) ?_
    rw [map_zero]
    refine inside_elem_ext _ _ _ _ (fun K h => ?_)
    have hJ : (J m M K).1 ⊆ (C a ⊓ C b : Opens M).1 := J_sub m M _ K h
    have hKU : K.1 ⊆ (preU m M U).1 := fun y hy => hle a (hJ ⟨y, hy, rfl⟩).1
    change (insideπ _ (preU m M (C a ⊓ C b)) K h).hom (thetaF R m M (C a ⊓ C b) _) = _
    rw [thetaF_π, map_zero]
    refine (LinearEquiv.map_eq_zero_iff (kap R m M K).symm).mpr ?_
    rw [map_sub, sub_eq_zero]
    have ea := inside_res_apply (G R m M) (inf_le_left : C a ⊓ C b ≤ C a) (J m M K) hJ (c a)
    have eb := inside_res_apply (G R m M) (inf_le_right : C a ⊓ C b ≤ C b) (J m M K) hJ (c b)
    exact ea.trans ((hc a K (hJ.trans inter_subset_left) hKU).trans
      ((hc b K (hJ.trans inter_subset_right) hKU).symm.trans eb.symm))
  have hcov : (⨆ a, C a) = U := by
    refine le_antisymm (iSup_le hle) (fun y hy => ?_)
    by_cases h : y ∈ boundaryPoints (m+1) M
    · exact Opens.mem_iSup.mpr ⟨some ⟨y, hy, h⟩, hxV ⟨y, hy, h⟩⟩
    · refine Opens.mem_iSup.mpr ⟨none, hy, ?_⟩
      by_contra h'
      exact h h'
  obtain ⟨g, hg⟩ := sheaf_glue (alphaToOpen (G R m M)) (G_sheaf R m M) C U hcov hle c hcompat
  refine ⟨g, ?_⟩
  refine inside_elem_ext _ _ _ _ (fun K h => ?_)
  change (insideπ _ (preU m M U) K h).hom (thetaF R m M U g) = _
  rw [thetaF_π]
  have hJU : (J m M K).1 ⊆ (C none).1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨h hy, y.2⟩
  have e : (insideπ (G R m M) U (J m M K) (J_sub m M U K h)).hom g =
      (insideπ (G R m M) (C none) (J m M K) hJU).hom (c none) := by
    rw [← hg none]
    exact (inside_res_apply (G R m M) (hle none) (J m M K) hJU g).symm
  rw [e, hc none K hJU h, LinearEquiv.symm_apply_apply]

theorem theta_iso :
    Nonempty ((alphaToOpen (G R m M)).diagram ≅ (orientationM R (m+1) M).diagram) := by
  have : ∀ U, IsIso ((theta R m M).app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨theta_injective R m M U.unop, theta_surjective R m M U.unop⟩
  have : IsIso (theta R m M) := NatIso.isIso_of_isIso_app _
  exact ⟨asIso (theta R m M)⟩

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB
end
