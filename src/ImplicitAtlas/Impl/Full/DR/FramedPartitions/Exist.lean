import ImplicitAtlas.Impl.Full.DR.FramedPartitions.Charts
import ImplicitAtlas.Impl.Full.DR.FramedPartitions.FramesAux
import ImplicitAtlas.Impl.Full.DR.FramedPartitions.LevelRefine

/-!
# Existence of a framed partition

Proof of `frameExistence` (Pardon A.9.11--12): from `finiteLocal` on a compact Hausdorff
space we build a finite chart cover with a closed subcover, take Boolean atoms, and refine
further by the level sets of the change-of-frame matrices on overlaps so that the frames
descend across overlaps.
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace ImplicitAtlas.Full.DR

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {F : HA.OnCompacts R X}

theorem frameExistence_build (hl : finiteLocal F) :
    ∃ (P : SA.Pieces X) (a : Frames F P), a.descends := by
  classical
  by_cases hX : Nonempty X
  · -- main case: `X` nonempty
    let cc : ChartCover F := Classical.choice (exists_chartCover (F := F) hl)
    letI : Fintype cc.ι := cc.fintype
    letI : DecidableEq cc.ι := cc.decEq
    let Fam0 : Finset (Set X) := Finset.univ.image cc.C
    let P0 : SA.Pieces X := FramedAux.piecesOfAtoms Fam0
    have hCmem : ∀ i : cc.ι, cc.C i ∈ Fam0 := by
      intro i
      simp [Fam0]
    have exists_chart_for_piece : ∀ v : ↥P0.parts,
        ∃ i : cc.ι, closure v.val ⊆ (cc.chart i).U := by
      intro v
      by_cases hne : v.val.Nonempty
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨i, hi⟩ := cc.cover_C x
        have hvsub : v.val ⊆ cc.C i :=
          FramedAux.atom_subset_of_meets (Fam := Fam0) v.property (hCmem i) ⟨x, hx, hi⟩
        exact ⟨i, (closure_minimal hvsub (cc.isClosed_C i)).trans (cc.subset_C i)⟩
      · have hempty : v.val = ∅ := by
          apply Set.eq_empty_iff_forall_not_mem.mpr
          intro x hx
          exact hne ⟨x, hx⟩
        obtain ⟨x0⟩ := hX
        obtain ⟨i, _⟩ := cc.cover_C x0
        exact ⟨i, by rw [hempty]; simp⟩
    let chartOf : ↥P0.parts → cc.ι := fun v => Classical.choose (exists_chart_for_piece v)
    have chartOf_spec : ∀ v : ↥P0.parts,
        closure v.val ⊆ (cc.chart (chartOf v)).U := fun v =>
      Classical.choose_spec (exists_chart_for_piece v)
    let a0 : Frames F P0 := fun v => (cc.chart (chartOf v)).frame (chartOf_spec v)
    -- the overlaps and the change-of-frame functions between all pairs of coarse pieces
    let Pair := ↥P0.parts × ↥P0.parts
    let Kpair : Pair → KSet X := fun p =>
      ⟨closure p.1.val ∩ closure p.2.val,
        isClosed_closure.isCompact.inter isClosed_closure.isCompact⟩
    let β : Pair → Type := fun p =>
      (Fin (a0 p.1).rank → R) ≃ₗ[R] (Fin (a0 p.2).rank → R)
    let Tpair : (p : Pair) → ↥(Kpair p).1 → β p := fun p x =>
      (a0 p.1).change (a0 p.2) x.val
        (Set.inter_subset_left x.2) (Set.inter_subset_right x.2)
    have hTloc : ∀ p : Pair, IsLocallyConstant (Tpair p) := by
      intro p
      exact Frame.isLocallyConstant_change (F := F) (a0 p.1) (a0 p.2) (Kpair p)
        Set.inter_subset_left Set.inter_subset_right
    let SepProp (p : Pair) (vals : Finset (β p)) (V : β p → Set X) : Prop :=
      (∀ y : ↥(Kpair p).1, Tpair p y ∈ vals) ∧
      (∀ t ∈ vals, IsOpen (V t)) ∧
      (∀ t ∈ vals, FramedAux.levelSet (Kpair p) (Tpair p) t ⊆ V t) ∧
      (∀ t ∈ vals, closure (V t) ∩ (Kpair p).1 =
        FramedAux.levelSet (Kpair p) (Tpair p) t)
    have hexLevel : ∀ p : Pair, ∃ (vals : Finset (β p)) (V : β p → Set X),
        SepProp p vals V := fun p =>
      FramedAux.exists_levelSeparation (Kpair p) (Tpair p) (hTloc p)
    let vals : (p : Pair) → Finset (β p) := fun p => Classical.choose (hexLevel p)
    have hVexists : ∀ p : Pair, ∃ V : β p → Set X, SepProp p (vals p) V := fun p =>
      Classical.choose_spec (hexLevel p)
    let Vf : (p : Pair) → β p → Set X := fun p => Classical.choose (hVexists p)
    have hSep : ∀ p : Pair, SepProp p (vals p) (Vf p) := fun p =>
      Classical.choose_spec (hVexists p)
    let Fam : Finset (Set X) :=
      Finset.univ.biUnion (fun p : Pair =>
        (vals p).image (fun t : β p => (Vf p t)ᶜ))
    have hFam : ∀ (p : Pair) (t : β p), t ∈ vals p → (Vf p t)ᶜ ∈ Fam := by
      intro p t ht
      simp only [Fam, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨p, t, ht, rfl⟩
    let D : SA.Pieces X := FramedAux.refineByAtoms P0 Fam
    let hPD : P0 ≤ D := FramedAux.le_refineByAtoms P0 Fam
    let a : Frames F D := a0.refine hPD
    refine ⟨D, a, ?_⟩
    intro v w x y hvx hvy kwx kwy
    let p : Pair := (SA.Pieces.coarseOf hPD v, SA.Pieces.coarseOf hPD w)
    have hxK : x ∈ (Kpair p).1 := by
      refine ⟨?_, ?_⟩
      · exact closure_mono (SA.Pieces.subset_coarseOf hPD v) hvx
      · exact closure_mono (SA.Pieces.subset_coarseOf hPD w) kwx
    have hyK : y ∈ (Kpair p).1 := by
      refine ⟨?_, ?_⟩
      · exact closure_mono (SA.Pieces.subset_coarseOf hPD v) hvy
      · exact closure_mono (SA.Pieces.subset_coarseOf hPD w) kwy
    have hconst : Tpair p ⟨y, hyK⟩ = Tpair p ⟨x, hxK⟩ :=
      FramedAux.refineByAtoms_level_const (P := P0) (Fam := Fam)
        (K := Kpair p) (f := Tpair p) (vals := vals p) (V := Vf p)
        (fun t ht => hFam p t ht) ((hSep p).2.1) ((hSep p).2.2.1)
        ((hSep p).2.2.2) ((hSep p).1) v.property hvx hvy hxK hyK
    have hstepx : (a v).change (a w) x hvx kwx = Tpair p ⟨x, hxK⟩ :=
      Frame.change_restrict' (a0 (SA.Pieces.coarseOf hPD v))
        (a0 (SA.Pieces.coarseOf hPD w))
        (closure_mono (SA.Pieces.subset_coarseOf hPD v))
        (closure_mono (SA.Pieces.subset_coarseOf hPD w)) x hvx kwx
    have hstepy : (a v).change (a w) y hvy kwy = Tpair p ⟨y, hyK⟩ :=
      Frame.change_restrict' (a0 (SA.Pieces.coarseOf hPD v))
        (a0 (SA.Pieces.coarseOf hPD w))
        (closure_mono (SA.Pieces.subset_coarseOf hPD v))
        (closure_mono (SA.Pieces.subset_coarseOf hPD w)) y hvy kwy
    calc
      (a v).change (a w) x hvx kwx = Tpair p ⟨x, hxK⟩ := hstepx
      _ = Tpair p ⟨y, hyK⟩ := hconst.symm
      _ = (a v).change (a w) y hvy kwy := hstepy.symm
  · -- degenerate case: `X` is empty, use the empty partition
    haveI : IsEmpty X := ⟨fun x => hX ⟨x⟩⟩
    let P : SA.Pieces X :=
      { parts := ∅
        pairwiseDisjoint := by intro E hE; simp at hE
        covers := by intro x; exact isEmptyElim x }
    let a : Frames F P := fun v => False.elim (by
      have hmem : v.val ∈ (∅ : Finset (Set X)) := v.property
      exact (Finset.not_mem_empty v.val) hmem)
    refine ⟨P, a, ?_⟩
    intro v
    exact False.elim (by
      have hmem : v.val ∈ (∅ : Finset (Set X)) := v.property
      exact (Finset.not_mem_empty v.val) hmem)

theorem frameExistence_proof : frameExistence F := fun hfl =>
  frameExistence_build (F := F) hfl.2

end ImplicitAtlas.Full.DR
end
