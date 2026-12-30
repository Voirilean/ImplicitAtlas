import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AfterBridge
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Atlas
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Remark
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

/-! Pardon, Definitions 9.1.1 and 9.1.3 and (B.1.9).
Identify the two topologies of a compatible metric system with the canonical
ones, then use one versal cover for the ordered change of labels. -/

open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open private stableRange_of_isStable from ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

namespace ImplicitAtlas.Impl.Full.GW.DMClassify.Basic

/-- A compact topology presented by open charts agrees with any Hausdorff
topology for which all these charts are continuous. -/
private theorem eq_of_charts {Z : Type*} {t s : TopologicalSpace Z}
    (hk : @CompactSpace Z t) (ht : @T2Space Z s)
    (cover : ∀ z : Z, ∃ (B : Type) (u : TopologicalSpace B) (p : B → Z),
      z ∈ range p ∧ @IsOpenMap B Z u t p ∧ @Continuous B Z u s p) :
    t = s := by
  letI := t
  have h : @Continuous Z Z t s id := by
    refine @Continuous.mk Z Z t s id (fun U hU => ?_)
    change IsOpen U
    refine isOpen_iff_mem_nhds.mpr ?_
    intro z hz
    obtain ⟨B,u,p,⟨b,rfl⟩,ho,hp⟩ := cover z
    letI := u
    exact Filter.mem_of_superset ((ho _ (@IsOpen.preimage B Z u s p hp U hU)).mem_nhds ⟨b,hz,rfl⟩)
      (image_preimage_subset p U)
  have hc := @Continuous.isClosedMap Z Z t s hk ht id h
  apply le_antisymm
  · exact continuous_id_iff_le.mp h
  · intro U hU
    have h' := hc _ hU.isClosed_compl
    rw [image_id] at h'
    exact (@isClosed_compl_iff Z s U).mp h'

variable {X : Type} [TopologicalSpace X] (D : GraphMetrics X)

/-- Equality with the canonical coarse and pointed topologies, using the
holomorphic atlas supplied by the given metric system. -/
theorem topologies (hD : D.DMCompatible) (g k : ℕ) (h : stableRange g k) :
    (D.curves.curves g k).toUniformSpace.toTopologicalSpace = WT.dmTopology g k ∧
    (D.curves.points g k).toUniformSpace.toTopologicalSpace = pointedTopology g k := by
  obtain ⟨A,ha⟩ := hD.1
  obtain ⟨hol,atlas,_,_⟩ := ha g k h
  have hc := atlas.2.2.2.2.2.1
  obtain ⟨ht,ht'⟩ := separated_all g k h
  constructor
  · refine eq_of_charts atlas.1 ht ?_
    intro x
    let P := A g k h x
    exact ⟨P.B,P.topB,P.base,(hc x).1,(hc x).2.2.1,
      continuous_dmTopology_base g k P (hol x)⟩
  · refine eq_of_charts atlas.2.2.1 ht' ?_
    intro z
    let x := UniversalCurve.coarseProjQuot (markedRelation g k) z
    let P := A g k h x
    obtain ⟨b,hb⟩ := (hc x).1
    obtain ⟨w,_,hw⟩ := paired_lift P b (z := z) hb
    exact ⟨P.T,P.topT,P.total,⟨w,hw⟩,(hc x).2.2.2.2.1,total_cont P (hol x)⟩

/-- All holomorphic patches classify continuously, and the action on
auxiliary labels is continuous for the original compatible metrics. -/
theorem proved :
    ∀ {X : Type} [TopologicalSpace X] (D : GraphMetrics X), D.DMCompatible →
    (∀ (g k : ℕ) (P : DM.CurvePatch g k), CurvePatchHolomorphic P →
      (letI := D.curves.curves g k
       Continuous P.base) ∧
      (letI := D.curves.points g k
       Continuous P.total)) ∧
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) := by
  intro X _ D hD
  constructor
  · intro g k P hp
    by_cases h : stableRange g k
    · obtain ⟨hd,hd'⟩ := topologies D hD g k h
      rw [hd,hd']
      exact ⟨continuous_dmTopology_base g k P hp, total_cont P hp⟩
    · have empty (b : P.B) : False :=
        h (stableRange_of_isStable (P.obj b).val (P.obj b).property)
      letI := D.curves.curves g k
      letI := D.curves.points g k
      exact ⟨continuous_iff_continuousAt.mpr (fun b => (empty b).elim),
        continuous_iff_continuousAt.mpr (fun w => (empty (P.F.proj w)).elim)⟩
  · intro g n r σ
    by_cases h : stableRange g (n+r)
    · obtain ⟨hd,hd'⟩ := topologies D hD g (n+r) h
      obtain ⟨A,ha⟩ := versal_charts
      obtain ⟨B,hB⟩ := hD.1
      have hk : @CompactSpace _ (WT.dmTopology g (n+r)) := by
        rw [← hd]
        exact (hB g (n+r) h).2.1.1
      have hc := atlas_of_cover (A g (n+r) h) (ha g (n+r) h) hk
        (separated_all g (n+r) h).1 hd hd'
      refine reorder_cont (A := A) h hc ?_ σ
      intro x y
      exact Label.descend (all_changes g n r r h h _ _
        (ha g (n+r) h x).1 (ha g (n+r) h y).1)
    · letI := D.curves.curves g (n+r)
      refine continuous_iff_continuousAt.mpr fun x => ?_
      obtain ⟨a,rfl⟩ := Quotient.exists_rep x
      exact (h (stableRange_of_isStable a.val a.property)).elim

end ImplicitAtlas.Impl.Full.GW.DMClassify.Basic
