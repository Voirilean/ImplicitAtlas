import ImplicitAtlas.Specs.PartialVirtual

open CategoryTheory
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)
  (I J : Finset ι)

variable (K L : KSet X) (h : L.1 ⊆ K.1)

include h in
theorem verify_d16_support :
    deformationSupport A I J L ⊆ deformationSupport A I J K :=
  deformationSupport_mono A I J K L h
theorem verify_d16_obj :
    (partialVirtual A I J).obj K = (chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).obj
      (relativeChains (deformationSupport A I J K)ᶜ) := rfl
theorem verify_d16_res :
    (partialVirtual A I J).res K L h = (chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).map
      (relativeMap (deformationSupport A I J K)ᶜ (deformationSupport A I J L)ᶜ
        (ContinuousMap.id _) (fun _ hx hy => hx (deformationSupport_mono A I J K L h hy))) := rfl

end ImplicitAtlas
end
