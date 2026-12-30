import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFPLTriCore.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_PL_TRI_CORE :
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
  ∀ (M : PLCellsData), M.IsPLCells →
    let B : Set M.space := {x | M.strat x ≠ M.top}
    ∀ T, Tri M B T → ∃ U, Tri M Set.univ U ∧
      (∀ p ∈ U, ∃ L : Euc (p.1 + 1) →ᵃ[ℝ] Euc M.amb,
        ∀ v, M.emb (p.2 v) = L v.val) ∧
      ∀ q ∈ T, ∀ p ∈ U,
        (∃ v : (simplexCells p.1).space, (∀ j, 0 < v.val j) ∧ p.2 v ∈ Set.range q.2) →
        ∃ L : Euc (p.1 + 1) →ᵃ[ℝ] Euc (q.1 + 1),
          ∀ v, ∃ w, q.2 w = p.2 v ∧ w.val = L v.val :=
  @ImplicitAtlas.Full.EQ.MFPLTriCore.proved
