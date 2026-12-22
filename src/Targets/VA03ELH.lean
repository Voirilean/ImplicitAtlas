import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.HorizontalFaces
open CategoryTheory AlgebraicTopology
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000
example  :
  ∀ (p q : ℕ) (M : Type) [AddCommGroup M] (F : (Fin (p + 1 + q + 1) → Fin (p+2) × Fin (q+2)) → M),
  (∑ π : HA.LatticePath (p+1) (q+1), ∑ i : Fin (p+1+q+2),
    if ¬ Function.Surjective (fun k => (π.pos (i.succAbove k)).1) then
      ((-1 : ℤ) ^ ((p+1)*(q+1) + π.invCount + i.val)) • F (fun k => π.pos (i.succAbove k))
    else 0) = 
      ∑ j : Fin (p+2), ∑ ρ : HA.LatticePath p (q+1),
        ((-1 : ℤ) ^ (p*(q+1) + ρ.invCount + j.val)) • F (fun k =>
        let z := ρ.pos (Fin.cast (show p+1+q+1 = p+(q+1)+1 by omega) k)
        (j.succAbove z.1, z.2)) := by
  exact shuffle_horizontal_faces

end ImplicitAtlas.Full.VA
end
