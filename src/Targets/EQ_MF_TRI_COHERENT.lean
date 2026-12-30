import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFTriCoherent.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_TRI_COHERENT :
  let Tri := fun (M : PLCellsData) (B : Set M.space)
      (T : Set ((n : ℕ) × ((simplexCells n).space → M.space))) =>
    T.Finite ∧
    (∀ p ∈ T, Function.Injective p.2 ∧ Set.range p.2 ⊆ B ∧
      IsPLMap (simplexCells p.1).emb (fun v => M.emb (p.2 v)) ∧
      (∃ g : M.space → (simplexCells p.1).space,
        (∀ v, g (p.2 v) = v) ∧
        IsPLMap (fun x : Set.range p.2 => M.emb x.val)
          (fun x => (simplexCells p.1).emb (g x.val))) ∧
      ∀ s : (simplexCells p.1).S,
        (⟨simplexFaceIndex.child p.1 s, p.2 ∘ simplexFaceIndex.incl p.1 s⟩ ∈ T)) ∧
    ∀ x ∈ B, ∃! p, p ∈ T ∧ ∃ v : (simplexCells p.1).space,
      (∀ j, 0 < v.val j) ∧ p.2 v = x
  ∀ {I : Type} (Y : MFSet I) (φ : simplexFaceIndex.Hom Y.toFaceIndex), φ.Valid →
    ∃ T : ∀ i : I, Set ((n : ℕ) × ((simplexCells n).space → Y.toFaceIndex.cell i)),
      (∀ i, Tri (Y.obj i) Set.univ (T i)) ∧
      (∀ i, ∀ p ∈ T i, ∃ s : Y.toFaceIndex.face i,
        ∀ v : (simplexCells p.1).space, (∀ j, 0 < v.val j) → (Y.obj i).strat (p.2 v) = s) ∧
      (∀ i (s : Y.toFaceIndex.face i),
        (fun p : (n : ℕ) × ((simplexCells n).space → Y.toFaceIndex.cell (Y.child i s)) =>
          (⟨p.1, Y.incl i s ∘ p.2⟩ : (n : ℕ) × ((simplexCells n).space → Y.toFaceIndex.cell i))) ''
          (T (Y.child i s)) = {p ∈ T i | Set.range p.2 ⊆ (Y.obj i).closedFace s}) ∧
      ∀ n, (⟨n, ⇑(φ.cellMap n)⟩ ∈ T (φ.toFun n)) :=
  @ImplicitAtlas.Full.EQ.MFTriCoherent.proved
