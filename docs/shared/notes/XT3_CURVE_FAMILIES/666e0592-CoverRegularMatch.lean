import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverGrid
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRegularDisc

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


variable {M X Y : Type} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
    {p : M → X} {B : Set X} {d : ℕ}

theorem regular_lift_equal
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    {u v : Y → M} {U : Set Y} (hc : IsPreconnected U)
    (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (he : ∀ y ∈ U, p (u y) = p (v y)) (hr : ∀ y ∈ U, p (u y) ∈ B)
    {a b : Y} (ha : a ∈ U) (hb : b ∈ U) (h : u a = v a) : u b = v b := by
  classical
  choose T hT using hT
  have hp : IsCoveringMap (restricted p B) := IsCoveringMap.mk _ (fun _ => Fin d) T hT
  haveI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc
  let s : U → ↥(p ⁻¹' B) := fun y => ⟨u y,hr y y.property⟩
  let t : U → ↥(p ⁻¹' B) := fun y => ⟨v y,show p (v y) ∈ B from (he y y.property) ▸ hr y y.property⟩
  have hs : Continuous s :=
    (continuousOn_iff_continuous_restrict.mp hu).subtype_mk _
  have ht : Continuous t :=
    (continuousOn_iff_continuous_restrict.mp hv).subtype_mk _
  have hh := hp.eq_of_comp_eq hs ht
    (funext fun y => Subtype.ext (he y y.property)) ⟨a,ha⟩ (Subtype.ext h)
  exact congrArg Subtype.val (congrFun hh ⟨b,hb⟩)

variable {J : Type} {W V : J → Set Y} {s : Finset Y}

theorem transition_of_table
    {M' X' : Type} [TopologicalSpace M'] [TopologicalSpace X'] {p' : M' → X'} {B' : Set X'}
    {u : J → Fin d → Y → M} {f : Y → X}
    {u' : J → Fin d → Y → M'} {f' : Y → X'}
    (hs : ∀ j k, samples (V j ∩ V k) (W j ∩ W k) s)
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    (hT' : ∀ x : B', ∃ T : Trivialization (Fin d) (restricted p' B'), x ∈ T.baseSet)
    (hu : ∀ j i, ContinuousOn (u j i) (W j)) (hu' : ∀ j i, ContinuousOn (u' j i) (W j))
    (he : ∀ j i y, y ∈ W j → p (u j i y) = f y)
    (he' : ∀ j i y, y ∈ W j → p' (u' j i y) = f' y)
    (hr : ∀ j, MapsTo f (W j) B) (hr' : ∀ j, MapsTo f' (W j) B')
    (ht : table s u = table s u') :
    ∀ j k i l y, y ∈ V j ∩ V k → u j i y = u k l y → u' j i y = u' k l y := by
  intro j k i l y hy h
  obtain ⟨a,ha,L,hL,hc,ha',hy'⟩ := hs j k y hy
  have e := regular_lift_equal hT hc ((hu j i).mono (hL.trans inter_subset_left))
    ((hu k l).mono (hL.trans inter_subset_right))
    (fun z hz => (he j i z (hL hz).1).trans (he k l z (hL hz).2).symm)
    (fun z hz => (he j i z (hL hz).1).symm ▸ hr j (hL hz).1) hy' ha' h
  have htab := congrFun (congrFun (congrFun (congrFun (congrFun ht j) k) i) l) ⟨a,ha⟩
  have e' : u' j i a = u' k l a := by simpa [table,e] using htab
  exact regular_lift_equal hT' hc ((hu' j i).mono (hL.trans inter_subset_left))
    ((hu' k l).mono (hL.trans inter_subset_right))
    (fun z hz => (he' j i z (hL hz).1).trans (he' k l z (hL hz).2).symm)
    (fun z hz => (he' j i z (hL hz).1).symm ▸ hr' j (hL hz).1) ha' hy' e'

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
