import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowParts
import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowPertParts
import ImplicitAtlas.Impl.Full.SA.SectionAtlas.Finite
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Windows.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.RegPert.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.Cofinal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.HomotopyPush.Basic

/-!
# Prop. 5.3.4 perturbation reduction on metrizable bases

Reduces `CanonicalWindowShadowMetrizableFor sign` to `CanonicalWindowShadowMetrizableRegularFor sign`
by combining:
1. `RegPert.proved` (`RegularPerturbations`),
2. `Cofinal.proved` (`PolyhedraCofinalMetrizable`),
3. `HomotopyPush.proved` (`SectionMatchHomotopyPush`).
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.AgreementParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPertParts

/-- Linear homotopy `t ↦ s + t • q` between `s` and `s + q`. -/
def linearHomotopy
    {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s q : VFC.Sec n r E) : SectionHomotopy r E where
  val y := s y.1 + y.2 • q y.1
  continuous_total := by
    rw [continuous_iff_continuousAt]
    intro y
    let e := trivializationAt (VFC.Rn r) E y.1
    have hy : y.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E y.1
    have hnb : Prod.fst ⁻¹' e.baseSet ∈ 𝓝 y :=
      (e.open_baseSet.preimage continuous_fst).mem_nhds hy
    have hsrc : (fun z : B × ℝ => (⟨z.1, s z.1 + z.2 • q z.1⟩ : TotalSpace (VFC.Rn r) E)) ⁻¹'
        e.source ∈ 𝓝 y := by
      filter_upwards [hnb] with z hz
      rw [Set.mem_preimage, e.mem_source]
      exact hz
    rw [e.toPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hsrc]
    let f : B × ℝ → B × VFC.Rn r :=
      fun z => (z.1, (e ⟨z.1, s z.1⟩).2 + z.2 • (e ⟨z.1, q z.1⟩).2)
    have heq : (fun z : B × ℝ => e ⟨z.1, s z.1 + z.2 • q z.1⟩) =ᶠ[𝓝 y] f := by
      filter_upwards [hnb] with z hz
      have hlin := e.linear ℝ hz
      exact Prod.ext (e.coe_fst (by rw [e.mem_source]; exact hz))
        (by rw [hlin.map_add, hlin.map_smul])
    have hs1 : ContinuousAt (fun z : B × ℝ => (⟨z.1, s z.1⟩ : TotalSpace (VFC.Rn r) E)) y :=
      (s.contMDiff.continuous.comp continuous_fst).continuousAt
    have hq1 : ContinuousAt (fun z : B × ℝ => (⟨z.1, q z.1⟩ : TotalSpace (VFC.Rn r) E)) y :=
      (q.contMDiff.continuous.comp continuous_fst).continuousAt
    have hes : ContinuousAt (fun z : B × ℝ => (e ⟨z.1, s z.1⟩).2) y :=
      continuous_snd.continuousAt.comp
        ((e.continuousOn.continuousAt (e.open_source.mem_nhds (by rw [e.mem_source]; exact hy))).comp hs1)
    have heq_cont : ContinuousAt (fun z : B × ℝ => (e ⟨z.1, q z.1⟩).2) y :=
      continuous_snd.continuousAt.comp
        ((e.continuousOn.continuousAt (e.open_source.mem_nhds (by rw [e.mem_source]; exact hy))).comp hq1)
    have hf : ContinuousAt f y :=
      continuousAt_fst.prod (hes.add (continuousAt_snd.smul heq_cont))
    exact hf.congr heq.symm

lemma linearHomotopy_zero_mem
    {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s q : VFC.Sec n r E) {W : Set B}
    (hSW : VFC.zeros s ⊆ W) (hq : VFC.localized s q W)
    (y : B × ℝ) (hz : (linearHomotopy s q).toMap r y ∈ zeroSectionSet r (E := E)) :
    y.1 ∈ W := by
  by_cases hqy : q y.1 = 0
  · apply hSW
    have hz' : s y.1 + y.2 • q y.1 = 0 := hz
    simpa [hqy] using hz'
  · exact hq.2.1 (subset_closure hqy)

lemma linearHomotopy_compactZeroTrack
    {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s q : VFC.Sec n r E) {W : Set B}
    (hcs : IsCompact (VFC.zeros s)) (hq : VFC.localized s q W) :
    compactZeroTrack (zeroSectionSet r (E := E)) ((linearHomotopy s q).toMap r) := by
  have hZ : IsClosed (zeroSectionSet r (E := E)) := by
    simpa only [compl_compl] using (isOpen_compl_zeroSectionSet r (E := E)).isClosed_compl
  have hclosed : IsClosed {y : B × ℝ | y.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      (linearHomotopy s q).toMap r y ∈ zeroSectionSet r (E := E)} :=
    (isClosed_Icc.preimage continuous_snd).inter
      (hZ.preimage ((linearHomotopy s q).toMap r).continuous)
  have hbox : IsCompact ((VFC.zeros s ∪ closure {x | q x ≠ 0}) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hcs.union hq.1).prod isCompact_Icc
  refine hbox.of_isClosed_subset hclosed ?_
  rintro ⟨x, t⟩ ⟨ht, hz⟩
  refine ⟨?_, ht⟩
  by_cases hqx : q x = 0
  · left
    have hz' : s x + t • q x = 0 := hz
    simpa [hqx] using hz'
  · right
    exact subset_closure hqx

/-- Reduction of the Prop. 5.3.4 window-shadow identity from arbitrary sections to regular
sections on metrizable Hausdorff manifolds. -/
theorem proved : CanonicalWindowShadowMetrizableReduction := by
  intro sign hreg B _ _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ι _ _ s _ A _ hor hcompact hpert d hdr D v hv
  intro W K hK hSK hKW
  obtain ⟨p, -, hp⟩ := hpert.1 W
  let q : VFC.Sec n r E := p 0
  have hq : VFC.localized s q W.val := hp 0
  let s' : VFC.Sec n r E := s + q
  have hcomp' : IsCompact (VFC.zeros s') :=
    XT3PertGen.isCompact_zeros_add (n := n) (r := r) hcompact hq
  haveI : CompactSpace ↥(VFC.zeros s') := isCompact_iff_compactSpace.1 hcomp'
  have hreg' : VFC.regular s' := hq.2.2
  have hpert' : VFC.perturbations s' := RegPert.proved B n r E s' hcomp' hreg'
  obtain ⟨m, ⟨A'⟩⟩ := SA.exists_finite_sectionAtlas s' hcomp'
  have hbd' : A'.toGA.boundary = ∅ := Data.boundary_eq_empty A'
  haveI : CompactSpace ↥A'.toGA.boundary := by
    rw [hbd']
    exact isCompact_iff_compactSpace.1 isCompact_empty
  obtain ⟨D'⟩ := Data.proved B n r E oB oE (Fin m) s' A' hor hcomp' hpert'
  obtain ⟨v', hv', _⟩ := Perturbation.proved B n r E oB oE (Fin m) s' A' hor hcomp' hpert' d hdr
  have hshad' : IsWindowShadow d (VFC.zeros s') (((sign n r : ℤ)) • D'.z d hdr) v' :=
    hreg B n r E oB oE (Fin m) s' A' hor hcomp' hpert' hreg' d hdr D' v' hv'
  let W' : VFC.Windows (VFC.zeros s') :=
    ⟨W.val, W.property.1, VFC.localized_subset s q W.property.2 hq⟩
  obtain ⟨-, c', hc', -⟩ := XT3PertGen.regular_fundamental oB oE hor s' d hdr hcomp' hreg'
  have h0loc : VFC.localized s' 0 W'.val := (VFC.localized_zero s' W'.val).2 hreg'
  have hv_eq : v.val W = v'.val W' := by
    have h1 := hv W q hq c' hc'
    have h2 : ∀ (t : VFC.Sec n r E) (ht : s' = t) (hsub : VFC.zeros t ⊆ W.val),
        VFC.push d (VFC.incl hsub) (ht ▸ c') = VFC.rep d s q W hq c' := by
      rintro _ rfl hsub
      rfl
    have hc0 : ∀ (t : VFC.Sec n r E) (ht : s' = t), VFC.fundamental oB oE t (ht ▸ c') := by
      rintro _ rfl
      exact hc'
    have hv'W' := hv' W' 0 h0loc ((add_zero s').symm ▸ c') (hc0 (s' + 0) (add_zero s').symm)
    have hpush := h2 (s' + 0) (add_zero s').symm (VFC.localized_subset s' 0 W'.property.2 h0loc)
    exact h1.trans (hpush.symm.trans hv'W'.symm)
  let H : SectionHomotopy r E := linearHomotopy s q
  have hTrack : compactZeroTrack (zeroSectionSet r (E := E)) (H.toMap r) :=
    linearHomotopy_compactZeroTrack s q hcompact hq
  let Z : Set B := Prod.fst '' {y : B × ℝ | y.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    H.toMap r y ∈ zeroSectionSet r (E := E)}
  have hZc : IsCompact Z := hTrack.image continuous_fst
  have hZW : Z ⊆ W.val := by
    rintro _ ⟨y, ⟨_, hz⟩, rfl⟩
    exact linearHomotopy_zero_mem s q W.property.2 hq y hz
  haveI : CompactSpace ↥K := (NeighborhoodShadow.polyhedralComparison_proved.1 ↥K hK).1
  have hKc : IsCompact K := isCompact_iff_compactSpace.2 inferInstance
  have hC : IsCompact (K ∪ Z) := hKc.union hZc
  obtain ⟨L, hL, hLc, hCL, hLW⟩ :=
    Cofinal.proved B n (K ∪ Z) hC ⟨W.val, W.property.1, Set.union_subset hKW hZW⟩
  have hKL : K ⊆ L := Set.subset_union_left.trans (hCL.trans interior_subset)
  have hZL : Z ⊆ L := Set.subset_union_right.trans (hCL.trans interior_subset)
  have hSL : VFC.zeros s ⊆ L := hSK.trans hKL
  have hS'L : VFC.zeros s' ⊆ L := by
    intro x hx
    apply hZL
    refine ⟨(x, 1), ⟨⟨zero_le_one, le_rfl⟩, ?_⟩, rfl⟩
    change s x + (1 : ℝ) • q x = 0
    simpa [s'] using hx
  have hLsub : ∀ y : B × ℝ, y.2 ∈ Set.Icc (0 : ℝ) 1 →
      H.toMap r y ∈ zeroSectionSet r (E := E) → y.1 ∈ L :=
    fun y ht hz => hZL ⟨y, ⟨ht, hz⟩, rfl⟩
  have hpush_z := HomotopyPush.proved B n r E oB oE hor ι (Fin m) s s' A A' D D' d hdr H
    (fun x => by simp [H, linearHomotopy])
    (fun x => by simp [H, linearHomotopy, s'])
    hTrack L hLc hLsub hSL hS'L
  have hpush_sign :
      steenrodPushH ℚ (VFC.incl hSL) (d : ℤ) (((sign n r : ℤ)) • D.z d hdr) =
        steenrodPushH ℚ (VFC.incl hS'L) (d : ℤ) (((sign n r : ℤ)) • D'.z d hdr) := by
    rw [map_zsmul, map_zsmul, hpush_z]
  have hW'L : v'.val W' =
      throughPolyhedron d (VFC.zeros s') (((sign n r : ℤ)) • D'.z d hdr) W' L hL hS'L hLW :=
    hshad' W' L hL hS'L hLW
  have hroute := NeighborhoodShadow.Windows.route_push NeighborhoodShadow.polyhedralComparison_proved
    hK hL d (VFC.incl hSK) (VFC.incl hKW) (VFC.incl hSL) (VFC.incl hLW)
    (ContinuousMap.id ↥(VFC.zeros s)) (VFC.incl hKL) (ContinuousMap.id ↥W.val) rfl rfl
    (((sign n r : ℤ)) • D.z d hdr)
  rw [VFC.push_id, steenrodPushH_id] at hroute
  rw [hv_eq, hW'L]
  change VFC.push d (VFC.incl hLW)
      (polyhedralImage ↥L hL d
        (steenrodPushH ℚ (VFC.incl hS'L) (d : ℤ) (((sign n r : ℤ)) • D'.z d hdr))) =
    throughPolyhedron d (VFC.zeros s) (((sign n r : ℤ)) • D.z d hdr) W K hK hSK hKW
  rw [← hpush_sign]
  exact hroute.symm

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert
end
