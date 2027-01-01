import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.StairScalar
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.LocalCoverAux
import ImplicitAtlas.Impl.Full.VA.VirtualFunctional.Basic

/-! # Local Čech cycle on `stairPart f hf` realizing `localCocycle` and its VFC value -/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
section StairCechEval

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n)}
  {oE : ∀ x : B, Orientation ℝ (E x) (Fin r)} {ι : Type} [DecidableEq ι] [Fintype ι]
  {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)] {A : SectionDataAtlas s ι}
  [CompactSpace ↥A.toGA.boundary]

private theorem stair_cech_transfer (D : SectionMatchChoice oB oE s A) {d : ℕ}
    (f : C(VFC.Rn d, ↥(VFC.zeros s))) (hf : Topology.IsOpenEmbedding f)
    {ι' : Type} [DecidableEq ι'] [Fintype ι']
    (T : GA.Atlas ↥(VFC.zeros s) ι' ((n : ℤ) - r)) (hT : GA.UnitsAt T.lab ℚ)
    (j : HA.degreeZero (VA.virtualRel T ℚ hT) ⟶ VA.orientationComplex D.O A.toGA.boundary)
    (lam : ℚ) (hlam_sq : lam * lam = 1)
    (w : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf)
      (HA.degreeZero (VA.virtualRel T ℚ hT))).d (d : ℤ) ((d : ℤ) + 1)).hom)
    (hw_supp : ∀ S : StairTuple d, S.1 ≠ stairFaces d d → w.val d S = 0)
    (hsec_top : VA.zerothMap j (topK f hf) (readVertex f hf d rfl w.val) =
      lam • ((VA.orientationSections D.O A.toGA.boundary).res (VA.fullSupport _) (topK f hf)
        (Set.subset_univ _)).hom (boundaryGen D))
    (k : ℤ) (hk : k = (d : ℤ))
    (w' : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf)
      (HA.degreeZero (VA.virtualRel T ℚ hT))).d k (k + 1)).hom)
    (hw' : HEq w' w) :
    ∃ x : (HA.CompactCech.compactTotal (nerveCover (stairPart f hf))
      (VA.orientationComplex D.O A.toGA.boundary)).cycles k,
      NerveRepresents (stairPart f hf) (VA.orientationSections D.O A.toGA.boundary) (boundaryGen D)
        d (localCocycle f hf) k hk
        (((HA.CompactCech.compactTotal (nerveCover (stairPart f hf))
          (VA.orientationComplex D.O A.toGA.boundary)).iCycles k).hom x) ∧
      nerveCechClass (stairPart f hf) (VA.orientationComplex D.O A.toGA.boundary) k x =
        lam • readClass f hf j k w' := by
  let mC := HA.CompactCech.cechCoeffMap (stairCover f hf) j ≫
    HA.CompactCech.cechRefine (stairCover f hf) (nerveCover (stairPart f hf))
      (stairPartRef f hf) (stairPart_refines f hf) (VA.orientationComplex D.O A.toGA.boundary)
  subst hk; cases eq_of_heq hw'
  let wc := XP.CechAlpha.liftSub _ (d : ℤ) w
  have hwc : ((HA.CompactCech.compactTotal (stairCover f hf)
      (HA.degreeZero (VA.virtualRel T ℚ hT))).iCycles (d : ℤ)).hom wc = w.val :=
    XP.CechAlpha.iCycles_liftSub _ (d : ℤ) w
  let x := lam • HomologicalComplex.cyclesMap mC (d : ℤ) wc
  refine ⟨x, ?_, ?_⟩
  · intro U
    have hi : ((HA.CompactCech.compactTotal (nerveCover (stairPart f hf))
        (VA.orientationComplex D.O A.toGA.boundary)).iCycles (d : ℤ)).hom x =
        lam • (mC.f (d : ℤ)).hom w.val := by
      have hci : ((HA.CompactCech.compactTotal (nerveCover (stairPart f hf))
          (VA.orientationComplex D.O A.toGA.boundary)).iCycles (d : ℤ)).hom
          ((HomologicalComplex.cyclesMap mC (d : ℤ)).hom wc) =
          (mC.f (d : ℤ)).hom (((HA.CompactCech.compactTotal (stairCover f hf)
            (HA.degreeZero (VA.virtualRel T ℚ hT))).iCycles (d : ℤ)).hom wc) :=
        ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i mC (d : ℤ)) wc
      rw [map_smul, hci, hwc]
    rw [hi]
    change lam • ((HA.CompactCech.cechRefine (stairCover f hf) (nerveCover (stairPart f hf))
        (stairPartRef f hf) (stairPart_refines f hf) (VA.orientationComplex D.O A.toGA.boundary)).f (d : ℤ)).hom
      (((HA.CompactCech.cechCoeffMap (stairCover f hf) j).f (d : ℤ)).hom w.val) d U = _
    rw [HA.CompactCech.cechRefine_apply]
    by_cases hU : U.1 = topCechIdx f hf
    · have himg : U.1.image (stairPartRef f hf) = stairFaces d d := hU ▸ topCechIdx_image_ref f hf
      have hcard : (U.1.image (stairPartRef f hf)).card = d + 1 := by rw [himg]; exact stairFaces_card le_rfl
      rw [dif_pos hcard, smul_comm, HA.CompactCech.cechCoeffMap_apply, cechValue_localCocycle_top f hf U hU]
      have hsub : (⟨U.1.image (stairPartRef f hf), hcard⟩ : StairTuple d) = stairTop d := Subtype.ext himg
      have htop_eq := overlap_topCechIdx_eq f hf U hU
      have hT_eq : (stairCover f hf).overlap (U.1.image (stairPartRef f hf)) = topK f hf := by rw [himg]; rfl
      have hj_eq : (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          ((VA.orientationSections D.O A.toGA.boundary).obj (topK f hf)) ((d : ℤ) - d) (sub_self _)).hom.hom
          (((j.app (topK f hf)).f ((d : ℤ) - d)).hom (w.val d (stairTop d))) =
          VA.zerothMap j (topK f hf) (readVertex f hf d rfl w.val) := by
        have hgen : ∀ (q0 : ℤ) (hq0 : q0 = 0)
            (v0 : ((HA.degreeZero (VA.virtualRel T ℚ hT)).obj (topK f hf)).X q0),
            (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
              ((VA.orientationSections D.O A.toGA.boundary).obj (topK f hf)) q0 hq0).hom.hom
              (((j.app (topK f hf)).f q0).hom v0) =
            VA.zerothMap j (topK f hf)
              ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
                (((VA.virtualRel T ℚ hT).obj (topK f hf)).homology 0) q0 hq0).hom.hom v0) := fun _ hq0 _ => by subst hq0; rfl
        exact hgen ((d : ℤ) - d) (sub_self (d : ℤ)) (w.val d (stairTop d))
      have hres_top : (((VA.orientationComplex D.O A.toGA.boundary).res
          ((stairCover f hf).overlap (U.1.image (stairPartRef f hf)))
          ((nerveCover (stairPart f hf)).overlap U.1)
          ((stairCover f hf).refinement_subset _ _ (stairPart_refines f hf) U.1)).f ((d : ℤ) - d)).hom
          (((j.app _).f ((d : ℤ) - d)).hom (w.val d ⟨U.1.image (stairPartRef f hf), hcard⟩)) =
          (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
            ((VA.orientationSections D.O A.toGA.boundary).obj ((nerveCover (stairPart f hf)).overlap U.1))
            ((d : ℤ) - d) (sub_self (d : ℤ))).inv.hom
            (lam • ((VA.orientationSections D.O A.toGA.boundary).res (VA.fullSupport _)
              ((nerveCover (stairPart f hf)).overlap U.1) (Set.subset_univ _)).hom (boundaryGen D)) := by
        have hstep : ∀ (K₁ K₂ : KSet ↥(VFC.zeros s)) (h1 : K₁ = topK f hf) (h2 : K₂ = topK f hf)
            (hle : K₁ ≤ K₂) (u₀ : ((HA.degreeZero (VA.virtualRel T ℚ hT)).obj K₂).X ((d : ℤ) - d)),
            (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
              ((VA.orientationSections D.O A.toGA.boundary).obj K₂) ((d : ℤ) - d) (sub_self _)).hom.hom
              (((j.app K₂).f ((d : ℤ) - d)).hom u₀) =
              lam • ((VA.orientationSections D.O A.toGA.boundary).res (VA.fullSupport _) K₂
                (Set.subset_univ _)).hom (boundaryGen D) →
            (((VA.orientationComplex D.O A.toGA.boundary).res K₂ K₁ hle).f ((d : ℤ) - d)).hom
              (((j.app K₂).f ((d : ℤ) - d)).hom u₀) =
            (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
              ((VA.orientationSections D.O A.toGA.boundary).obj K₁) ((d : ℤ) - d) (sub_self _)).inv.hom
              (lam • ((VA.orientationSections D.O A.toGA.boundary).res (VA.fullSupport _) K₁
                (Set.subset_univ _)).hom (boundaryGen D)) := by
          intro K₁ K₂ h1 h2 hle u₀ hu₀; subst h1; subst h2
          have hrid : (((VA.orientationComplex D.O A.toGA.boundary).res (topK f hf) (topK f hf) hle).f
              ((d : ℤ) - d)).hom (((j.app (topK f hf)).f ((d : ℤ) - d)).hom u₀) =
              (((j.app (topK f hf)).f ((d : ℤ) - d)).hom u₀) :=
            ConcreteCategory.congr_hom (congrArg (fun φ => φ.f ((d : ℤ) - d))
              ((VA.orientationComplex D.O A.toGA.boundary).res_id (topK f hf))) _
          rw [hrid, ← hu₀]
          exact (ConcreteCategory.congr_hom (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
            ((VA.orientationSections D.O A.toGA.boundary).obj (topK f hf)) ((d : ℤ) - d) (sub_self _)).hom_inv_id _).symm
        apply hstep _ _ htop_eq hT_eq ((stairCover f hf).refinement_subset _ _ (stairPart_refines f hf) U.1)
        have hpair : ∀ (S₁ : StairTuple d) (hS : S₁ = stairTop d),
            (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
              ((VA.orientationSections D.O A.toGA.boundary).obj ((stairCover f hf).overlap S₁.1))
              ((d : ℤ) - d) (sub_self _)).hom.hom
              (((j.app ((stairCover f hf).overlap S₁.1)).f ((d : ℤ) - d)).hom (w.val d S₁)) =
            lam • ((VA.orientationSections D.O A.toGA.boundary).res (VA.fullSupport _)
              ((stairCover f hf).overlap S₁.1) (Set.subset_univ _)).hom (boundaryGen D) := fun _ hS => by
          subst hS; exact hj_eq.trans hsec_top
        exact hpair ⟨U.1.image (stairPartRef f hf), hcard⟩ hsub
      rw [hres_top, map_smul, smul_smul, smul_smul, mul_assoc, hlam_sq, mul_one, map_smul]
    · rw [cechValue_localCocycle_ne f hf U hU, zero_smul, map_zero]
      split_ifs with hcard
      · by_cases himg : U.1.image (stairPartRef f hf) = stairFaces d d
        · haveI : Subsingleton ((VA.orientationSections D.O A.toGA.boundary).obj
              ((nerveCover (stairPart f hf)).overlap U.1)) :=
            subsingleton_orientationSections_empty D.O A.toGA.boundary _ (overlap_empty_of_ne_top f hf U hU himg)
          haveI : Subsingleton (((VA.orientationComplex D.O A.toGA.boundary).obj
              ((nerveCover (stairPart f hf)).overlap U.1)).X ((d : ℤ) - d)) :=
            (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 _ ((d : ℤ) - d)
              (sub_self _)).toLinearEquiv.toEquiv.subsingleton
          exact Subsingleton.elim _ 0
        · rw [HA.CompactCech.cechCoeffMap_apply, hw_supp ⟨U.1.image (stairPartRef f hf), hcard⟩ himg,
            map_zero, map_zero, smul_zero, smul_zero]
      · rw [smul_zero]
  · unfold nerveCechClass readClass
    have hnat : ((HA.CompactCech.compactTotal (nerveCover (stairPart f hf))
        (VA.orientationComplex D.O A.toGA.boundary)).homologyπ (d : ℤ)).hom
        ((HomologicalComplex.cyclesMap mC (d : ℤ)).hom wc) =
        (HomologicalComplex.homologyMap mC (d : ℤ)).hom
          (((HA.CompactCech.compactTotal (stairCover f hf)
            (HA.degreeZero (VA.virtualRel T ℚ hT))).homologyπ (d : ℤ)).hom wc) :=
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality mC (d : ℤ)) wc).symm
    rw [map_smul, map_smul, map_smul, hnat]; congr 1
    change (HA.CompactCech.refinementRelations _ (d : ℤ)).mkQ
      (HA.CompactCech.coverIn _ (d : ℤ) (nerveCover (stairPart f hf))
        ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap (stairCover f hf) j ≫
          HA.CompactCech.cechRefine (stairCover f hf) (nerveCover (stairPart f hf))
            (stairPartRef f hf) (stairPart_refines f hf) _) (d : ℤ)).hom
          (((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero (VA.virtualRel T ℚ hT))).homologyπ (d : ℤ)).hom wc))) = _
    rw [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply,
      ← HA.CompactCech.coverIn_refine (stairCover f hf) (nerveCover (stairPart f hf))
      (stairPartRef f hf) (stairPart_refines f hf)]
    rfl

/-- Existence of a local Čech cycle on `stairPart f hf` representing `localCocycle f hf · boundaryGen D`
whose value under any VFC functional `v` is `regularSign n r * detSign L * sE * sB`. -/
theorem exists_stair_cech_cycle (D : SectionMatchChoice oB oE s A)
    (hs : VFC.regular s) (d : ℕ) (hdr : d + r = n)
    (v : HA.CompactCech.compactCechH (VA.orientationComplex D.O A.toGA.boundary) ((n : ℤ) - r) →ₗ[ℚ] ℚ)
    (hv : VA.IsVFCWith A.toGA ℚ D.h' D.O D.I'.e v)
    (b : B) (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn d))
    (L : VFC.Rn n ≃L[ℝ] VFC.Rn n) (W : Opens B)
    (hw : ∀ z ∈ W, z ∈ (chartAt (VFC.Rn n) b).source ∧ z ∈ e₀.baseSet ∧
      (P z).1 = (e₀ ((asBundleSection s).toMap r z)).2)
    (hL : ChartEstimate L (chartAt (VFC.Rn n) b) ((linearBlocks r d hdr).symm ∘ P) W)
    (f : C(VFC.Rn d, ↥(VFC.zeros s))) (hf : Topology.IsOpenEmbedding f)
    (c : ℝ) (hc : 0 < c) (hxW : (f 0).val ∈ W)
    (hf' : ∀ u, (f u).val ∈ P.source ∧ P (f u).val = (0, squeeze d c u)) :
    let sE := VFC.frameSign (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
      (Orientation.map (Fin r) (e₀.continuousLinearEquivAt ℝ (f 0).val (hw _ hxW).2.1).toLinearEquiv (oE (f 0).val))
    let sB := VFC.frameSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (Orientation.map (Fin n) ((trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt
        ℝ (f 0).val (hw _ hxW).1).toLinearEquiv (oB (f 0).val))
    ∃ x : (HA.CompactCech.compactTotal (nerveCover (stairPart f hf))
        (VA.orientationComplex D.O A.toGA.boundary)).cycles ((n : ℤ) - r),
      NerveRepresents (stairPart f hf) (VA.orientationSections D.O A.toGA.boundary) (boundaryGen D)
        d (localCocycle f hf) ((n : ℤ) - r) (by omega)
        (((HA.CompactCech.compactTotal (nerveCover (stairPart f hf))
          (VA.orientationComplex D.O A.toGA.boundary)).iCycles ((n : ℤ) - r)).hom x) ∧
      v (nerveCechClass (stairPart f hf) (VA.orientationComplex D.O A.toGA.boundary) ((n : ℤ) - r) x) =
        ((regularSign n r).val : ℚ) * Frame.detSign L * sE * sB := by
  intro sE sB
  obtain ⟨h₀, u, j, q, tr, hj, hq, ht, rfl⟩ := hv.2.2 ∅ (empty_covers s A hs)
  let S := (↑(∅ : Finset ι) : Set ι)
  letI : IsEmpty ↥S := ⟨fun i => Finset.not_mem_empty _ i.property⟩
  let T := A.toGA.restrict S h₀
  let hT : GA.UnitsAt T.lab ℚ := VA.unitsAt_restrict (A := A.toGA) (S := S) (hv := h₀) (R := ℚ) D.h'
  have hr : T.charts.reg ∅ = Set.univ := regular_zero_chart s (toThickening A.datum) hs
  obtain ⟨β⟩ := GA.Impl.LineRank.obs_rank ℚ T.lab Finset.univ
  have hkd : ((n : ℤ) - r) = (d : ℤ) := by omega
  obtain ⟨w, hw_heq, hw_supp, _⟩ := dual_frame f hf T hT hr β D.O u _ j q hkd hj hq
  have hst := stair_coefficient ℚ s D.O D.θ A D.e D.l D.hcf hdr P L b e₀ W hw hL f hf c hc hxW hf'
    D.h' h₀ hr j hkd (readVertex f hf d rfl w.val) (by rwa [← D.hI])
  have hscal := stair_scalar_eq D b e₀ L (f 0) (hw _ hxW).2.1 (hw _ hxW).1 _ hst
  let lam : ℚ := ((regularSign n r).val : ℚ) * Frame.detSign L * sE * sB
  have hlam_sq : lam * lam = 1 := by
    have h4 : ((regularSign n r).val : ℚ) * ((regularSign n r).val : ℚ) = 1 := by
      rcases Int.units_eq_one_or (regularSign n r) with h | h <;> simp [h]
    calc lam * lam = (((regularSign n r).val : ℚ) * ((regularSign n r).val : ℚ)) *
          (Frame.detSign L * Frame.detSign L) * (sE * sE) * (sB * sB) := by ring
      _ = 1 := by rw [h4, detSign_sq L, frameSign_sq _ _, frameSign_sq _ _]; norm_num
  have hsec_top : VA.zerothMap j (topK f hf) (readVertex f hf d rfl w.val) =
      lam • ((VA.orientationSections D.O A.toGA.boundary).res (VA.fullSupport _) (topK f hf)
        (Set.subset_univ _)).hom (boundaryGen D) := by
    apply valueAt_injective_of_empty_bd D.O (Data.boundary_eq_empty A) (topK f hf) (f 0) (stairTop_overlap f hf)
    rw [map_smul]; unfold boundaryGen
    rw [valueAt_boundaryGen_eq D.O (Data.boundary_eq_empty A) D.gen (topK f hf) (f 0) (mem_topK f hf)]
    exact hscal
  have hcast_ker : ∀ (k₁ k₂ : ℤ) (hk : k₁ = k₂) (C : CochainComplex (ModuleCat ℚ) ℤ)
      (v : LinearMap.ker (C.d k₂ (k₂ + 1)).hom),
      ∃ v' : LinearMap.ker (C.d k₁ (k₁ + 1)).hom, HEq v' v := fun _ _ hk _ v => by subst hk; exact ⟨v, HEq.rfl⟩
  obtain ⟨w', hw'⟩ := hcast_ker ((n : ℤ) - r) (d : ℤ) hkd _ w
  obtain ⟨x, hx_rep, hx_cl⟩ := stair_cech_transfer D f hf T hT j lam hlam_sq w hw_supp hsec_top ((n : ℤ) - r) hkd w' hw'
  refine ⟨x, hx_rep, ?_⟩
  have hrc : readClass f hf j ((n : ℤ) - r) w' = dualPoint T hT hr q β (f (standardVertices d 0)) := by
    have h1 : ∀ (k₁ k₂ : ℤ) (hk : k₁ = k₂)
        (v₁ : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero (VA.virtualRel T ℚ hT))).d k₁ (k₁ + 1)).hom)
        (v₂ : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero (VA.virtualRel T ℚ hT))).d k₂ (k₂ + 1)).hom),
        HEq v₁ v₂ → HEq (readClass f hf j k₁ v₁) (readClass f hf j k₂ v₂) := fun _ _ hk _ _ hv => by
      subst hk; cases eq_of_heq hv; exact HEq.rfl
    exact eq_of_heq ((h1 ((n : ℤ) - r) (d : ℤ) hkd w' w hw').trans hw_heq)
  rw [hx_cl, hrc, map_smul, dualPoint_value T hT hr q β tr ht, smul_eq_mul, mul_one]

end StairCechEval
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
