import ImplicitAtlas.Impl.Full.DR.FramedPartitions.FramesAux
import ImplicitAtlas.Impl.Full.DR.FramedPartitions.LevelRefine

/-!
# Comparison of framed partitions

Proof of `frameComparison` (Pardon A.9.11--12): two framed partitions admit a common
refinement on which the change-of-frame matrices are constant on the closures of the pieces,
so the two subpresheaves of `sections` coincide.
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace ImplicitAtlas.Full.DR

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {F : HA.OnCompacts R X}

theorem frameComparison_proof : frameComparison F := by
  classical
  intro hfl P Q a b
  have hl : finiteLocal F := hfl.2
  let R0 : SA.Pieces X := P.commonRefinement Q
  let hPR : P ≤ R0 := SA.Pieces.le_commonRefinement_left P Q
  let hQR : Q ≤ R0 := SA.Pieces.le_commonRefinement_right P Q
  let aR : Frames F R0 := a.refine hPR
  let bR : Frames F R0 := b.refine hQR
  let K : ↥R0.parts → KSet X := fun u =>
    ⟨closure u.val, isClosed_closure.isCompact⟩
  let β : ↥R0.parts → Type := fun u =>
    (Fin (aR u).rank → R) ≃ₗ[R] (Fin (bR u).rank → R)
  let T : (u : ↥R0.parts) → ↥(K u).1 → β u := fun u x =>
    (aR u).change (bR u) x.val x.2 x.2
  have hTloc : ∀ u : ↥R0.parts, IsLocallyConstant (T u) := by
    intro u
    exact Frame.isLocallyConstant_change (aR u) (bR u) (K u)
      (Set.Subset.refl _) (Set.Subset.refl _)
  let SepProp (u : ↥R0.parts) (vals : Finset (β u)) (V : β u → Set X) : Prop :=
    (∀ y : ↥(K u).1, T u y ∈ vals) ∧
    (∀ t ∈ vals, IsOpen (V t)) ∧
    (∀ t ∈ vals, FramedAux.levelSet (K u) (T u) t ⊆ V t) ∧
    (∀ t ∈ vals, closure (V t) ∩ (K u).1 = FramedAux.levelSet (K u) (T u) t)
  have hexLevel : ∀ u : ↥R0.parts, ∃ (vals : Finset (β u)) (V : β u → Set X),
      SepProp u vals V := fun u =>
    FramedAux.exists_levelSeparation (K u) (T u) (hTloc u)
  let vals : (u : ↥R0.parts) → Finset (β u) := fun u => Classical.choose (hexLevel u)
  have hVexists : ∀ u : ↥R0.parts, ∃ V : β u → Set X, SepProp u (vals u) V := fun u =>
    Classical.choose_spec (hexLevel u)
  let Vf : (u : ↥R0.parts) → β u → Set X := fun u => Classical.choose (hVexists u)
  have hSep : ∀ u : ↥R0.parts, SepProp u (vals u) (Vf u) := fun u =>
    Classical.choose_spec (hVexists u)
  let Fam : Finset (Set X) :=
    Finset.univ.biUnion (fun u : ↥R0.parts =>
      (vals u).image (fun t : β u => (Vf u t)ᶜ))
  have hFam : ∀ (u : ↥R0.parts) (t : β u), t ∈ vals u → (Vf u t)ᶜ ∈ Fam := by
    intro u t ht
    simp only [Fam, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨u, t, ht, rfl⟩
  let D : SA.Pieces X := FramedAux.refineByAtoms R0 Fam
  let hRD : R0 ≤ D := FramedAux.le_refineByAtoms R0 Fam
  let hPD : P ≤ D := hPR.trans hRD
  let hQD : Q ≤ D := hQR.trans hRD
  refine ⟨D, hPD, hQD, ?_⟩
  apply Frames.sections_eq_of_change_const a b hPD hQD
  intro v x y hx hy
  have hvne : v.val.Nonempty := nonempty_of_mem_closure hx
  let u : ↥R0.parts := SA.Pieces.coarseOf hRD v
  have hvu : closure v.val ⊆ closure u.val :=
    closure_mono (SA.Pieces.subset_coarseOf hRD v)
  let EA : ↥P.parts := SA.Pieces.coarseOf hPR u
  let EB : ↥Q.parts := SA.Pieces.coarseOf hQR u
  have hvEA : v.val ⊆ EA.val := fun z hz =>
    SA.Pieces.subset_coarseOf hPR u (SA.Pieces.subset_coarseOf hRD v hz)
  have hvEB : v.val ⊆ EB.val := fun z hz =>
    SA.Pieces.subset_coarseOf hQR u (SA.Pieces.subset_coarseOf hRD v hz)
  have hcoarseA : SA.Pieces.coarseOf hPD v = EA :=
    SA.Pieces.coarseOf_eq_of_subset hPD v EA hvEA hvne
  have hcoarseB : SA.Pieces.coarseOf hQD v = EB :=
    SA.Pieces.coarseOf_eq_of_subset hQD v EB hvEB hvne
  have hsubA : closure v.val ⊆ closure EA.val := closure_mono hvEA
  have hsubB : closure v.val ⊆ closure EB.val := closure_mono hvEB
  have h1A : closure u.val ⊆ closure EA.val :=
    closure_mono (SA.Pieces.subset_coarseOf hPR u)
  have h1B : closure u.val ⊆ closure EB.val :=
    closure_mono (SA.Pieces.subset_coarseOf hQR u)
  have hframeA : (a.refine hPD) v = (aR u).restrict hvu := by
    rw [Frames.refine_apply_eq_restrict_of_coarse a hPD v EA hcoarseA hsubA]
    dsimp [aR, Frames.refine]
    rw [Frame.restrict_restrict_eq]
  have hframeB : (b.refine hQD) v = (bR u).restrict hvu := by
    rw [Frames.refine_apply_eq_restrict_of_coarse b hQD v EB hcoarseB hsubB]
    dsimp [bR, Frames.refine]
    rw [Frame.restrict_restrict_eq]
  have hxK : x ∈ (K u).1 := hvu hx
  have hyK : y ∈ (K u).1 := hvu hy
  -- the change of frame of the restricted `R0` frames at `x` and at `y`
  have hxchange : ((aR u).restrict hvu).change ((bR u).restrict hvu) x hx hx =
      T u ⟨x, hvu hx⟩ := by
    rw [Frame.change_restrict' (aR u) (bR u) hvu hvu x hx hx]
  have hychange : ((aR u).restrict hvu).change ((bR u).restrict hvu) y hy hy =
      T u ⟨y, hvu hy⟩ := by
    rw [Frame.change_restrict' (aR u) (bR u) hvu hvu y hy hy]
  have hTconst : T u ⟨y, hyK⟩ = T u ⟨x, hxK⟩ :=
    FramedAux.refineByAtoms_level_const (P := R0) (Fam := Fam)
      (K := K u) (f := T u) (vals := vals u) (V := Vf u)
      (fun t ht => hFam u t ht) ((hSep u).2.1) ((hSep u).2.2.1)
      ((hSep u).2.2.2) ((hSep u).1) v.property hx hy hxK hyK
  rw [hframeA, hframeB]
  rw [hxchange, hychange]
  rw [show T u ⟨x, hvu hx⟩ = T u ⟨x, hxK⟩ from congrArg (T u) (Subtype.ext rfl)]
  rw [show T u ⟨y, hvu hy⟩ = T u ⟨y, hyK⟩ from congrArg (T u) (Subtype.ext rfl)]
  exact hTconst.symm

end ImplicitAtlas.Full.DR
end
