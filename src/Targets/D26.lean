import ImplicitAtlas.Specs.VirtualCochains

open CategoryTheory
open scoped Classical DirectSum
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)

theorem verify_d26_obj (K : KSet X) :
    (virtualCochains A).obj K = barTotal (virtualDiagram A K) := rfl
theorem verify_d26_res (K L : KSet X) (h : L.val ⊆ K.val) (p : ℕ) (q : ℤ)
    (σ : BarFlag (Finset ι) p) (x : (barTerm (virtualDiagram A K) σ).X (q + (p : ℤ))) :
    ((virtualCochains A).res K L h).f q
      (barTotalIn (virtualDiagram A K) p q (barIn (virtualDiagram A K) p _ σ x)) =
    barTotalIn (virtualDiagram A L) p q (barIn (virtualDiagram A L) p _ σ
      (((partialVirtual A (σ 0) (σ (Fin.last p))).res K L h).f (q + (p : ℤ)) x)) := virtualCochains_res A K L h p q σ x

end ImplicitAtlas
end
