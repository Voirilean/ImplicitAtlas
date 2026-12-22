import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.TensorFamily
import ImplicitAtlas.Impl.Full.FA.InnerFaceSlot

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} {a b : FlowFactors t}

example (c : Coarsens a b) (h : c.IsFace) :
    ∃ (r : ℕ) (i : Fin b.m),
      0 < r ∧ r < b.ell ∧
      (∀ x : Fin (a.ell + 1), (c.ιj x).val = if x.val < r then x.val else x.val + 1) ∧
      (b.a i.castSucc).val < r ∧ r < (b.a i.succ).val ∧
      (∀ j : Fin b.m, j ≠ i → b.factor j = a.factor (j.cast h.1)) ∧
      ∃ d : FaceDatum (b.factor i) (a.factor (i.cast h.1)),
        d.k.val = r - (b.a i.castSucc).val :=
  c.inner_face_slot h

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
