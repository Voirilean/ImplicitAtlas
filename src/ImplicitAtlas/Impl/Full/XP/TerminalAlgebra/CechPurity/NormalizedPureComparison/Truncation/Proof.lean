import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Purity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.Bridge.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.Truncation.Proof

noncomputable section
open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
namespace ImplicitAtlas.Full.XP
open CechNormBridge
namespace PureTruncation

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

private theorem trivial_bijective {A B : Type} [Zero A] [Zero B]
    (hA : Subsingleton A) (hB : Subsingleton B) (f : A → B) : Function.Bijective f :=
  ⟨fun _ _ _ => hA.elim _ _, fun b => ⟨0, hB.elim _ _⟩⟩

private theorem homology_subsingleton_of_term_zero (C : ComplexOf R) (q : ℤ)
    (h : Limits.IsZero (C.X q)) : Subsingleton ↥(C.homology q) := by
  have hX : ∀ z : C.X q, z = 0 := fun z =>
    congrArg (fun f : C.X q ⟶ C.X q => f.hom z) (h.eq_of_src (𝟙 _) 0)
  have hZ : ∀ z : C.cycles q, z = 0 := by
    intro z
    apply (ModuleCat.mono_iff_injective (C.iCycles q)).mp inferInstance
    have h1 : (C.iCycles q).hom z = 0 := hX _
    rw [h1, map_zero]
  constructor
  intro a b
  obtain ⟨xa, hxa⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ q)).mp inferInstance a
  obtain ⟨xb, hxb⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ q)).mp inferInstance b
  rw [← hxa, ← hxb, hZ xa, hZ xb]

private theorem truncBelow (C : ComplexOf R) (q : ℤ) (hq : q < 0) :
    Subsingleton ↥((C.truncGE 0).homology q) := by
  apply homology_subsingleton_of_term_zero
  refine HomologicalComplex.isZero_extend_X _ (ComplexShape.embeddingUpIntGE 0) _ ?_
  intro i
  rw [ComplexShape.embeddingUpIntGE_f]
  omega

private theorem truncIsoNonneg (C : ComplexOf R) (q : ℤ) (hq : 0 ≤ q) :
    Function.Bijective (HomologicalComplex.homologyMap (C.πTruncGE 0) q) := by
  have hj : (ComplexShape.embeddingUpIntGE 0).f q.toNat = q := by
    rw [ComplexShape.embeddingUpIntGE_f, zero_add, Int.toNat_of_nonneg hq]
  haveI : QuasiIsoAt (C.πTruncGE 0) q :=
    HomologicalComplex.quasiIsoAt_πTruncGE C (ComplexShape.embeddingUpIntGE 0) hj
  haveI : IsIso (HomologicalComplex.homologyMap (C.πTruncGE 0) q) := inferInstance
  exact ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
    (ModuleCat.epi_iff_surjective _).mp inferInstance⟩

private theorem trunc_objectwise (F : KComplex R X) (hs : strongLower F) :
    objectwiseIso (truncArrow F) := by
  intro K q
  by_cases hq : 0 ≤ q
  · exact truncIsoNonneg (F.obj K) q hq
  · exact trivial_bijective (hs K q (lt_of_not_ge hq))
      (truncBelow (F.obj K) q (lt_of_not_ge hq)) _

/-- The third arrow at degree zero is exactly the canonical single-term identification
    followed by the homology map of the truncation projection. -/
private theorem zero_homology_zero (F : KComplex R X) (K : KSet X) :
    HomologicalComplex.homologyMap ((zeroArrow F).app K) 0 =
      (singleZeroH0 ((F.obj K).homology 0)).hom ≫
        HomologicalComplex.homologyMap ((truncArrow F).app K) 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let C := F.obj K
  let S := (zeroKComplex F).obj K
  let T := (truncKComplex F).obj K
  let e := singleZeroH0 (C.homology 0)
  let eX := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (C.homology 0)
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (S.homologyπ 0)).mp inferInstance a
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ 0)).mp inferInstance (e.hom a)
  have h1 : eX.hom (S.iCycles 0 w) = e.hom (S.homologyπ 0 w) := by
    exact congrArg (fun f => f w) (singleZero_homologyπ_comp_h0 (C.homology 0)).symm
  have h2 : S.iCycles 0 w = eX.inv (C.homologyπ 0 z) := by
    apply (ModuleCat.mono_iff_injective eX.hom).mp inferInstance
    rw [h1, hw, hz]
    exact (congrArg (fun f => f (e.hom a)) eX.inv_hom_id).symm
  have h3 : ((zeroArrow F).app K).f 0 (S.iCycles 0 w) =
      ((truncArrow F).app K).f 0 (C.iCycles 0 z) := by
    rw [h2]
    exact congrArg (fun f : (F.obj K).cycles 0 ⟶ ((truncKComplex F).obj K).X 0 => f z) (ImplicitAtlas.Full.HA.CompactCech.degreeZeroInclusion_cycles F K)
  have h4 : HomologicalComplex.cyclesMap ((zeroArrow F).app K) 0 w =
      HomologicalComplex.cyclesMap ((truncArrow F).app K) 0 z := by
    apply (ModuleCat.mono_iff_injective (T.iCycles 0)).mp inferInstance
    have ha := congrArg (fun f => f w)
      (HomologicalComplex.cyclesMap_i ((zeroArrow F).app K) 0)
    have hb := congrArg (fun f => f z)
      (HomologicalComplex.cyclesMap_i ((truncArrow F).app K) 0)
    exact ha.trans (h3.trans hb.symm)
  change HomologicalComplex.homologyMap ((zeroArrow F).app K) 0 a =
    HomologicalComplex.homologyMap ((truncArrow F).app K) 0 (e.hom a)
  have ha := congrArg (fun f => f w)
    (HomologicalComplex.homologyπ_naturality ((zeroArrow F).app K) 0)
  have hb := congrArg (fun f => f z)
    (HomologicalComplex.homologyπ_naturality ((truncArrow F).app K) 0)
  calc
    _ = HomologicalComplex.homologyMap ((zeroArrow F).app K) 0 (S.homologyπ 0 w) := by rw [hw]
    _ = T.homologyπ 0 (HomologicalComplex.cyclesMap ((zeroArrow F).app K) 0 w) := ha
    _ = T.homologyπ 0 (HomologicalComplex.cyclesMap ((truncArrow F).app K) 0 z) :=
      congrArg (T.homologyπ 0) h4
    _ = HomologicalComplex.homologyMap ((truncArrow F).app K) 0 (C.homologyπ 0 z) := hb.symm
    _ = _ := by rw [hz]

private theorem zero_stalk (F : KComplex R X) (hp : pureK F)
    (ht : objectwiseIso (truncArrow F)) : stalkQuasiIso (zeroArrow F) := by
  intro x q
  let K : KSet X := ⟨{x}, isCompact_singleton⟩
  by_cases hq : q = 0
  · subst q
    change Function.Bijective (HomologicalComplex.homologyMap ((zeroArrow F).app K) 0)
    rw [zero_homology_zero]
    exact (ht K 0).comp
      ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
        (ModuleCat.epi_iff_surjective _).mp inferInstance⟩
  · have hA := subsingleton_homology_of_ne_zero ((F.obj K).homology 0) hq
    have hB : Subsingleton ↥(((truncKComplex F).obj K).homology q) := by
      constructor
      intro a b
      obtain ⟨u, rfl⟩ := (ht K q).2 a
      obtain ⟨v, rfl⟩ := (ht K q).2 b
      exact congrArg _ ((hp.2.1 x q hq).elim u v)
    exact trivial_bijective hA hB _

private theorem zero_homology_empty [T2Space X] [LocallyCompactSpace X] (F : KComplex R X) (hF : pureK F) :
    emptyDescent (zeroKComplex F) := by
  intro q
  apply NormAcyclic.acyclicAt_of_subsingleton_homology
  by_cases hq : q = 0
  · subst q
    have hz := (strongVanishing_proof F hF).2.1
    let e := singleZeroH0 ((F.obj ⟨∅, isCompact_empty⟩).homology 0)
    constructor
    intro a b
    exact ((ModuleCat.mono_iff_injective e.hom).mp inferInstance) (hz.elim _ _)
  · exact subsingleton_homology_of_ne_zero
      ((F.obj ⟨∅, isCompact_empty⟩).homology 0) hq

private theorem zero_lower (F : KComplex R X) : lowerVanishing (zeroKComplex F) :=
  ⟨0, fun K i hi => subsingleton_homology_of_ne_zero ((F.obj K).homology 0) (ne_of_lt hi)⟩

private theorem zero_continuous [CompactSpace X] [T2Space X] (F : KComplex R X)
    (hF : pureK F) : compactContinuity (zeroKComplex F) := by
  intro K q
  by_cases hq : q = 0
  · subst q
    let e (L : KSet X) := singleZeroH0 ((F.obj L).homology 0)
    have hn (L M : KSet X) (h : M.1 ⊆ L.1) (b : ((zeroKComplex F).obj L).homology 0) :
        (e M).hom (resH (zeroKComplex F) 0 L M h b) = resH F 0 L M h ((e L).hom b) := by
      exact congrArg (fun f => f b) (singleZeroH0_natural (resH F 0 L M h))
    have h := hF.1.2.2 K 0
    constructor
    · intro a
      obtain ⟨L, hL, hKL, b, hb⟩ := h.1 ((e K).hom a)
      refine ⟨L, hL, hKL, (e L).inv b, ?_⟩
      apply (ModuleCat.mono_iff_injective (e K).hom).mp inferInstance
      rw [hn, show (e L).hom ((e L).inv b) = b from congrArg (fun f => f b) (e L).inv_hom_id]
      exact hb
    · intro L hL hKL b hb
      have hb' : resH F 0 L K hKL ((e L).hom b) = 0 := by
        rw [← hn, hb, map_zero]
      obtain ⟨M, hM, hML, hm⟩ := h.2 L hL hKL _ hb'
      refine ⟨M, hM, hML, ?_⟩
      apply (ModuleCat.mono_iff_injective (e M).hom).mp inferInstance
      rw [hn, hm, map_zero]
  · constructor
    · intro a
      have hsub := subsingleton_homology_of_ne_zero ((F.obj K).homology 0) hq
      refine ⟨⟨Set.univ, isCompact_univ⟩, by simp, Set.subset_univ _, 0, ?_⟩
      rw [map_zero]
      exact hsub.elim _ _
    · intro L hL hKL b hb
      exact ⟨L, hL, Set.Subset.rfl, (subsingleton_homology_of_ne_zero ((F.obj L).homology 0) hq).elim _ _⟩

end PureTruncation
open PureTruncation

theorem pure_truncation_data :
  ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ F : KComplex R X, pureK F →
      objectwiseIso (truncArrow F) ∧ stalkQuasiIso (zeroArrow F) ∧
      (emptyDescent (truncKComplex F) ∧ compactContinuity (truncKComplex F) ∧
        lowerVanishing (truncKComplex F)) ∧
      (emptyDescent (zeroKComplex F) ∧ compactContinuity (zeroKComplex F) ∧
        lowerVanishing (zeroKComplex F)) := by
  intro R X _ _ _ _ F hF
  haveI : LocallyCompactSpace X := locallyCompactSpace_of_compact_t2 X
  have hs := strongLower_of_pureK F hF
  have ht := trunc_objectwise F hs
  have h := (mv_proved (R := R) (X := X)).1 (truncArrow F) ht
  exact ⟨ht, zero_stalk F hF ht,
    ⟨h.1.mp hF.1.1, h.2.2.mp hF.1.2.2, ⟨0, fun K i hi => truncBelow (F.obj K) i hi⟩⟩,
    ⟨zero_homology_empty F hF, zero_continuous F hF, zero_lower F⟩⟩

end ImplicitAtlas.Full.XP
