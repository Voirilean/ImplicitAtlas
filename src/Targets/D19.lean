import ImplicitAtlas.Specs.VirtualDiagram

open CategoryTheory
noncomputable section
namespace ImplicitAtlas


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)
  {I J I' J' I'' J'' : Finset ι}


theorem verify_d19_map (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (K : KSet X) :
    partialTransition A h g k K =
      (chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).map
        (relativeMap (deformationSupport A I J K)ᶜ (deformationSupport A I' J' K)ᶜ
          (deformationMap A h g k) (fun p hp hy => hp ((deformationMap_support A h g k K p).mp hy))) := rfl

theorem verify_d19_obj (K : KSet X) (e : I ⊆ J) :
    (virtualDiagram A K).obj I J e = (partialVirtual A I J).obj K := rfl

theorem verify_d19_diagram (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (K : KSet X) (e : I ⊆ J) :
    (virtualDiagram A K).map e g h k = partialTransition A h g k K := rfl

theorem verify_d19_partialTransition_res (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) (K L : KSet X) (u : L.1 ⊆ K.1) :
    partialTransition A h g k K ≫ (partialVirtual A I' J').res K L u =
      (partialVirtual A I J).res K L u ≫ partialTransition A h g k L := partialTransition_res A h g k K L u


end ImplicitAtlas
end
