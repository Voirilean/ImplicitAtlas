import Mathlib
import ImplicitAtlas.Specs.Full.GA.Restriction

/-!
# Validity of the restriction to the boundary (card GA05, proofs)

Pardon Def. 3.2.3: the restriction of an atlas with boundary to `∂X` is an atlas of dimension
`d - 1` without boundary.  Compatibility, openness of the regular loci, covering, the regular lifts
with freeness are inherited from `A`; the half-space local models restrict to the interior models
of the boundary thickenings (`boundaryLocalProjection`).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : Atlas X ι d)

/-- The graph of the boundary footprints is the graph of `ψ_{IJ}` on points of the boundary. -/
theorem foot_boundary_iff {I J : Finset ι} (y : ↥(A.charts.bd J)) (x : ↥(A.charts.bd I)) :
    Foot (boundaryTransitions A) I J y x ↔ Foot A.transitions I J y.val x.val := by
  constructor
  · rintro ⟨h, z, hψ⟩
    have h2 := congrArg Subtype.val hψ
    exact ⟨h, z, h2⟩
  · rintro ⟨h, z, hψ⟩
    exact ⟨h, z, Subtype.ext hψ⟩

theorem boundary_compatible : Compatible (boundaryTransitions A) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := A.compatible
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I x y
    rw [foot_boundary_iff]
    exact (c1 I x.val y.val).trans Subtype.ext_iff.symm
  · intro I J K hIJ hJK z x
    rw [foot_boundary_iff, c2 I J K hIJ hJK z.val x.val]
    constructor
    · rintro ⟨y', hy1, hy2⟩
      have hbd : y' ∈ A.charts.bd J := (foot_bd_iff A hy1).1 z.property
      exact ⟨⟨y', hbd⟩, (foot_boundary_iff A z ⟨y', hbd⟩).2 hy1,
        (foot_boundary_iff A ⟨y', hbd⟩ x).2 hy2⟩
    · rintro ⟨y, hy1, hy2⟩
      exact ⟨y.val, (foot_boundary_iff A z y).1 hy1, (foot_boundary_iff A y x).1 hy2⟩
  · intro I J h y x hf a
    exact c3 I J h y.val x.val ((foot_boundary_iff A y x).1 hf) a
  · intro I
    exact Set.eq_univ_of_forall fun x => (Set.ext_iff.1 (c4 I) x.val).2 (Set.mem_univ _)
  · intro I J K hIJ hIK
    ext x
    exact Set.ext_iff.1 (c5 I J K hIJ hIK) x.val
  · intro I J K hJK y x hf
    exact c6 I J K hJK y.val x.val ((foot_boundary_iff A y x).1 hf)
  · intro I J y x _
    exact ⟨fun h => absurd h (Set.not_mem_empty _), fun h => absurd h (Set.not_mem_empty _)⟩

theorem boundary_reg_open (I : Finset ι) : IsOpen ((boundaryCharts A).reg I) :=
  (A.reg_open I).preimage continuous_subtype_val

theorem boundary_covering (x : ↥A.boundary) :
    ∃ (I : Finset ι) (y : (boundaryCharts A).space I), y ∈ (boundaryCharts A).reg I ∧
      Foot (boundaryTransitions A) ∅ I y ((boundaryPre A).base x) := by
  obtain ⟨I, y, hyreg, hf⟩ := A.covering x.val
  have hbd : y ∈ A.charts.bd I := (foot_bd_iff A hf).2 x.property
  exact ⟨I, ⟨y, hbd⟩, hyreg, (foot_boundary_iff A ⟨y, hbd⟩ _).2 hf⟩

/-! ### The local models restrict to the boundary -/

/-- At a boundary point, the half-space model of `A` restricts to an interior model of the
boundary thickening, of dimension one less. -/
theorem boundaryLocalProjection {I J : Finset ι} (y : ↥(A.charts.bd J))
    (hp : LocalProjection A.charts d I J y.val) :
    LocalProjection (boundaryCharts A) (d - 1) I J y := by
  classical
  rcases hp with ⟨m, hm, e, he, h⟩ | ⟨m, hm, e, he, hbd, h⟩
  · exact absurd y.property (h y.val he).2
  · refine Or.inl ⟨m, by omega, ?_⟩
    let emb : VFC.Rn m × E A.lab (J \ I) → (Set.Ici (0 : ℝ) × VFC.Rn m) × E A.lab (J \ I) :=
      fun p => ((⟨0, le_refl (0 : ℝ)⟩, p.1), p.2)
    have hemb : Continuous emb :=
      Continuous.prod_mk (Continuous.prod_mk continuous_const continuous_fst) continuous_snd
    have hzero : ∀ z : ↥(A.charts.bd J), z.val ∈ e.source → (e z.val).1.1.val = 0 :=
      fun z hz => ((h z.val hz).2).1 z.property
    have hembz : ∀ z : ↥(A.charts.bd J), z.val ∈ e.source →
        emb ((e z.val).1.2, (e z.val).2) = e z.val := by
      intro z hz
      have h0 : (e z.val).1.1 = ⟨0, le_refl (0 : ℝ)⟩ := Subtype.ext (hzero z hz)
      exact Prod.ext (Prod.ext h0.symm rfl) rfl
    have hsymm : ∀ p, emb p ∈ e.target → e.symm (emb p) ∈ A.charts.bd J := by
      intro p hp
      have hs : e.symm (emb p) ∈ e.source := e.map_target hp
      refine ((h _ hs).2).2 ?_
      rw [e.right_inv hp]
    let e' : PartialHomeomorph ↥(A.charts.bd J) (VFC.Rn m × E A.lab (J \ I)) :=
      { toFun := fun z => ((e z.val).1.2, (e z.val).2)
        invFun := fun p => if hp : emb p ∈ e.target then ⟨e.symm (emb p), hsymm p hp⟩ else y
        source := {z | z.val ∈ e.source}
        target := {p | emb p ∈ e.target}
        map_source' := by
          intro z hz
          show emb ((e z.val).1.2, (e z.val).2) ∈ e.target
          rw [hembz z hz]
          exact e.map_source hz
        map_target' := by
          intro p hp
          show (if hp' : emb p ∈ e.target then
            (⟨e.symm (emb p), hsymm p hp'⟩ : ↥(A.charts.bd J)) else y).val ∈ e.source
          rw [dif_pos (show emb p ∈ e.target from hp)]
          exact e.map_target hp
        left_inv' := by
          intro z hz
          have hmem : emb ((e z.val).1.2, (e z.val).2) ∈ e.target := by
            rw [hembz z hz]
            exact e.map_source hz
          show (if hp' : emb ((e z.val).1.2, (e z.val).2) ∈ e.target then
            (⟨e.symm (emb ((e z.val).1.2, (e z.val).2)), hsymm _ hp'⟩ : ↥(A.charts.bd J))
              else y) = z
          rw [dif_pos hmem]
          apply Subtype.ext
          show e.symm (emb ((e z.val).1.2, (e z.val).2)) = z.val
          rw [hembz z hz]
          exact e.left_inv hz
        right_inv' := by
          intro p hp
          show ((e (if hp' : emb p ∈ e.target then
            (⟨e.symm (emb p), hsymm p hp'⟩ : ↥(A.charts.bd J)) else y).val).1.2,
            (e (if hp' : emb p ∈ e.target then
              (⟨e.symm (emb p), hsymm p hp'⟩ : ↥(A.charts.bd J)) else y).val).2) = p
          rw [dif_pos (show emb p ∈ e.target from hp)]
          show ((e (e.symm (emb p))).1.2, (e (e.symm (emb p))).2) = p
          rw [e.right_inv hp]
        open_source := e.open_source.preimage continuous_subtype_val
        open_target := e.open_target.preimage hemb
        continuousOn_toFun := by
          have hc : ContinuousOn (fun z : ↥(A.charts.bd J) => e z.val)
              {z | z.val ∈ e.source} :=
            e.continuousOn.comp continuous_subtype_val.continuousOn (fun z hz => hz)
          exact hc.fst.snd.prod hc.snd
        continuousOn_invFun := by
          refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
          have hc : ContinuousOn (fun p => e.symm (emb p)) {p | emb p ∈ e.target} :=
            e.continuousOn_symm.comp hemb.continuousOn (fun p hp => hp)
          refine hc.congr ?_
          intro p hp
          show (if hp' : emb p ∈ e.target then
            (⟨e.symm (emb p), hsymm p hp'⟩ : ↥(A.charts.bd J)) else y).val = e.symm (emb p)
          rw [dif_pos (show emb p ∈ e.target from hp)] }
    refine ⟨e', he, ?_⟩
    intro z hz
    exact ⟨(h z.val hz).1, fun hz' => absurd hz' (Set.not_mem_empty _)⟩

/-- **Pardon Def. 3.2.3**: the restriction of an atlas to its boundary is an atlas of dimension
`d - 1`. -/
theorem boundaryRestrictionValid : BoundaryRestrictionValid A := by
  refine ⟨boundary_compatible A, boundary_reg_open A, ?_, boundary_covering A⟩
  intro I J h y x hf hx
  obtain ⟨hyreg, hlp, hfree⟩ := A.lifts I J h y.val x.val
    ((foot_boundary_iff A y x).1 hf) hx
  exact ⟨hyreg, boundaryLocalProjection A y hlp, fun g hg hact =>
    hfree g hg (congrArg Subtype.val hact)⟩

/-- The atlas on `∂X` of dimension `d - 1` obtained by restriction. -/
def Atlas.boundaryRestriction : Atlas ↥A.boundary ι (d - 1) :=
  boundaryAtlas A (boundaryRestrictionValid A)

/-- The restricted atlas has no boundary and the same labels. -/
theorem boundaryRestriction_boundaryless : (Atlas.boundaryRestriction A).Boundaryless :=
  fun _ => rfl

theorem boundaryRestriction_lab : (Atlas.boundaryRestriction A).lab = A.lab := rfl

end ImplicitAtlas.Full.GA

end
