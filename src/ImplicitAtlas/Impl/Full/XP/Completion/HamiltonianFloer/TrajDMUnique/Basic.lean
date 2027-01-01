import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Specs.Full.HF.TrajDMUniqueSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Basic

noncomputable section

open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajDMUniqueSplit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Basic

private lemma total_sigma_eq_of_proj {n : ℕ} (P : DM.CurvePatch 0 n)
    {z : P.T} {b : P.B} (hproj : P.F.proj z = b) :
    (⟨P.obj (P.F.proj z), (P.realise (P.F.proj z)).symm ⟨z, rfl⟩⟩ :
      DM.UniversalCurve (DM.markedRelation 0 n)) =
    ⟨P.obj b, (P.realise b).symm ⟨z, hproj⟩⟩ := by
  cases hproj
  rfl

private lemma range_total_mem_of_range_base {n : ℕ} (P : DM.CurvePatch 0 n)
    (p : DM.PointedClasses 0 n)
    (hx : DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 n) p ∈ Set.range P.base) :
    p ∈ Set.range P.total := by
  induction p using Quotient.inductionOn with
  | h q =>
    rcases q with ⟨M, z⟩
    obtain ⟨b, hb⟩ := hx
    have hq : DM.DMcoarsePoint (DM.markedRelation 0 n) (P.obj b) =
        DM.DMcoarsePoint (DM.markedRelation 0 n) M := hb
    obtain ⟨f, hf, _hm⟩ := Quotient.exact hq
    obtain ⟨e, _he⟩ := (DM.iso_mem_iff).1 hf
    let z' : P.T := (P.realise b (e.symm.hom z)).val
    have hproj : P.F.proj z' = b := (P.realise b (e.symm.hom z)).property
    refine ⟨z', ?_⟩
    show Quotient.mk (DM.UniversalCurve.setoid (DM.markedRelation 0 n))
      ⟨P.obj (P.F.proj z'), (P.realise (P.F.proj z')).symm ⟨z', rfl⟩⟩ =
      Quotient.mk (DM.UniversalCurve.setoid (DM.markedRelation 0 n)) ⟨M, z⟩
    rw [total_sigma_eq_of_proj P hproj]
    have hpt_eq : (P.realise b).symm ⟨z', hproj⟩ = e.symm.hom z := by
      have : (⟨z', hproj⟩ : ↥(P.F.fibre b)) = P.realise b (e.symm.hom z) := rfl
      rw [this, Homeomorph.symm_apply_apply]
    rw [hpt_eq]
    exact Quotient.sound ⟨e.hom, (DM.iso_mem_iff).2 ⟨e, rfl⟩, e.hom_mark, by
      show e.hom (e.symm.hom z) = z
      exact e.hom.apply_symm_apply z⟩

private lemma crossRatioMark_comp_total (hEU : ThreeMarkMapExistsUnique) {n : ℕ} (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (t : MarkTriple n) (l : Fin n) (z : P.T) :
    canonicalCrossRatioMark hEU n hn t l
      (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 n) (P.total z)) =
      canonicalCrossRatioPt hEU n hn t (P.total (P.F.mark l (P.F.proj z))) := by
  let b := P.F.proj z
  let w := P.F.mark l b
  have hw_proj : P.F.proj w = b := P.F.mark_section l b
  have hw_val : (P.realise b ((P.obj b).val.mark l)).val = w := P.mark b l
  have hw_pt : (P.realise b).symm ⟨w, hw_proj⟩ = (P.obj b).val.mark l := by
    apply (P.realise b).injective
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext hw_val.symm
  change canonicalThreeMarkMap hEU hn (P.obj b) t ((P.obj b).val.mark l) =
    canonicalCrossRatioPt hEU n hn t
      (Quotient.mk _ ⟨P.obj (P.F.proj w), (P.realise (P.F.proj w)).symm ⟨w, rfl⟩⟩)
  rw [total_sigma_eq_of_proj P hw_proj, hw_pt]
  rfl

private lemma continuousAt_of_open_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {π : X → Y} {g : Y → Z} (hopen : IsOpenMap π) (hcomp : Continuous (g ∘ π))
    {x₀ : X} {y₀ : Y} (hx₀ : π x₀ = y₀) : ContinuousAt g y₀ := by
  rw [ContinuousAt, tendsto_nhds]
  intro U hU hy₀
  have hV_open : IsOpen ((g ∘ π) ⁻¹' U) := hU.preimage hcomp
  have hx₀_V : x₀ ∈ (g ∘ π) ⁻¹' U := by
    simpa only [Set.mem_preimage, Function.comp_apply, hx₀] using hy₀
  refine Filter.mem_of_superset ((hopen _ hV_open).mem_nhds ⟨x₀, hx₀_V, hx₀⟩) ?_
  rintro y ⟨x, hx, rfl⟩
  exact hx

private lemma pointsTop_eq_induced (hEU : ThreeMarkMapExistsUnique)
    (hInj : ∀ (n : ℕ) (hn : 3 ≤ n), Function.Injective (canonicalCrossRatioTuple hEU n hn))
    (hCont : CrossRatioContinuityStep)
    (D : DM.CurveMetrics) {n : ℕ} (hn : 3 ≤ n)
    (P : DM.StableClasses 0 n → DM.CurvePatch 0 n)
    (hAtlas : DM.atlasComparison D P) :
    (D.points 0 n).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced (canonicalCrossRatioTuple hEU n hn) inferInstance := by
  letI : TopologicalSpace (DM.PointedClasses 0 n) :=
    (D.points 0 n).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  haveI : CompactSpace (DM.PointedClasses 0 n) := hAtlas.2.2.1
  haveI : T2Space (DM.PointedClasses 0 n) := hAtlas.2.2.2.1
  haveI : T2Space AN.RiemannSphere := AN.riemannSphereSurface.hausdorff
  haveI : T2Space (MarkTriple n → AN.RiemannSphere) := inferInstance
  haveI : T2Space (MarkTriple n × Fin n → AN.RiemannSphere) := inferInstance
  have hcont_tuple : Continuous (canonicalCrossRatioTuple hEU n hn) := by
    refine continuous_prod_mk.2 ⟨?_, ?_⟩
    · refine continuous_pi fun t => ?_
      rw [continuous_iff_continuousAt]
      intro p
      set x := DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 n) p
      have hPx := hAtlas.2.2.2.2.2.1 x
      obtain ⟨z₀, hz₀⟩ := range_total_mem_of_range_base (P x) p hPx.1
      exact continuousAt_of_open_comp hPx.2.2.2.2.1 (hCont hEU n hn (P x) t) hz₀
    · refine continuous_pi fun q => ?_
      rw [continuous_iff_continuousAt]
      intro p
      set x := DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 n) p
      have hPx := hAtlas.2.2.2.2.2.1 x
      obtain ⟨z₀, hz₀⟩ := range_total_mem_of_range_base (P x) p hPx.1
      have hcomp : Continuous ((fun r => canonicalCrossRatioMark hEU n hn q.1 q.2
          (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 n) r)) ∘ (P x).total) := by
        have heq : ((fun r => canonicalCrossRatioMark hEU n hn q.1 q.2
            (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 n) r)) ∘ (P x).total) =
            (fun z => canonicalCrossRatioPt hEU n hn q.1 ((P x).total z)) ∘
              ((P x).F.mark q.2 ∘ (P x).F.proj) := by
          funext z
          exact crossRatioMark_comp_total hEU hn (P x) q.1 q.2 z
        rw [heq]
        exact (hCont hEU n hn (P x) q.1).comp
          (((P x).F.mark_continuous q.2).comp (P x).F.proj_continuous)
      exact continuousAt_of_open_comp hPx.2.2.2.2.1 hcomp hz₀
  exact (hcont_tuple.isClosedEmbedding (hInj n hn)).isInducing.eq_induced

theorem proved : Genus0TopologyUniqueStep := by
  obtain ⟨hEU, hInj'⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.Basic.proved
  have hCont :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Basic.proved
  intro C A hData C' A' hAtlas' _hFib' r hr
  have hn : 3 ≤ 2 + r := by
    unfold DM.stableRange at hr
    omega
  rw [pointsTop_eq_induced hEU hInj' hCont C' hn (A' 0 (2 + r) hr) (hAtlas' r hr),
      pointsTop_eq_induced hEU hInj' hCont C hn (A 0 (2 + r) hr) (hData.atlas r hr)]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Basic
