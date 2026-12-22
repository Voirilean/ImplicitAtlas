import ImplicitAtlas.Specs.VirtualPush

open CategoryTheory
open scoped Classical DirectSum
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)

theorem verify_d27_zero (q : ℤ) (σ : BarFlag (Finset ι) 0)
    (x : (barTerm (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) σ).X q) :
    (virtualPush A).f q (barTotalIn (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) 0 q
      (cast (congrArg (BarColumn (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) 0) (show q = q + ((0 : ℕ) : ℤ) by simp))
        (barIn (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) 0 q σ x))) =
    (partialPush A (σ 0) (σ (Fin.last 0))).f q x := virtualPush_zero A q σ x
theorem verify_d27_succ (p : ℕ) (q : ℤ) (σ : BarFlag (Finset ι) (p+1))
    (x : (barTerm (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) σ).X (q + ((p+1 : ℕ) : ℤ))) :
    (virtualPush A).f q (barTotalIn (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) (p+1) q
      (barIn (virtualDiagram A ⟨Set.univ, isCompact_univ⟩) (p+1) _ σ x)) = 0 := virtualPush_succ A p q σ x

end ImplicitAtlas
end
