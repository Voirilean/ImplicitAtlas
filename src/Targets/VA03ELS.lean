import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.PathSign
open CategoryTheory AlgebraicTopology
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000
example  :
  (∀ (p q : ℕ) (π : HA.LatticePath p q),
    π.invCount + (∑ k : Fin (p+q),
      if (π.pos k.succ).1.val = (π.pos k.castSucc).1.val + 1
      then (π.pos k.castSucc).2.val else 0) = p * q)
  ∧ (∀ π : HA.LatticePath 1 1, (-1 : ℤ) ^ (1 + π.invCount) =
    if (π.pos ⟨1, by decide⟩).1.val = 1 then 1 else -1) := by
  exact shuffle_path_complement

end ImplicitAtlas.Full.VA
end
