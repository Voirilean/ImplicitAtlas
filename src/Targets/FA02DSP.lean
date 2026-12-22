import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.TensorFamily
import ImplicitAtlas.Impl.Full.FA.ProductSlot

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} {a b : FlowFactors t}

example (c : Coarsens a b) (h : c.IsProd) :
    ∃ k : Fin b.m,
      (∀ i : Fin (b.m + 1), (c.ιa i).val = if i.val ≤ k.val then i.val else i.val + 1) ∧
      (∀ i : Fin b.m, i < k → b.factor i = a.factor (i.castSucc.cast h.1)) ∧
      (∀ i : Fin b.m, k < i → b.factor i = a.factor (i.succ.cast h.1)) ∧
      ∃ d : ProdDatum (b.factor k) (a.factor (k.castSucc.cast h.1)) (a.factor (k.succ.cast h.1)),
        d.k.val = (a.factor (k.castSucc.cast h.1)).n ∧
        (⟨_, d.q⟩ : P.total) = ⟨_, a.label (k.succ.cast h.1).castSucc⟩ :=
  c.product_slot h

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
