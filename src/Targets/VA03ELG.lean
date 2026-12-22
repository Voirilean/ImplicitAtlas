import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.AffineFaces
open CategoryTheory AlgebraicTopology
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000
example  :
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (σ : C(HA.stdSimplex (p+1), X)) (τ : C(HA.stdSimplex (q+1), Y)),
    ∃ F : (Fin (p + 1 + q + 1) → Fin (p+2) × Fin (q+2)) → C(HA.stdSimplex (p+1+q), X × Y),
      (∀ (π : HA.LatticePath (p+1) (q+1)) (i : Fin (p+1+q+2)),
        F (fun k => π.pos (i.succAbove k)) =
        (HA.shuffleSimplex π σ τ).comp (SimplexCategory.toTop.map (SimplexCategory.δ i))) ∧
      (∀ (j : Fin (p+2)) (ρ : HA.LatticePath p (q+1)),
        F (fun k =>
        let z := ρ.pos (Fin.cast (show p+1+q+1 = p+(q+1)+1 by omega) k)
        (j.succAbove z.1, z.2)) =
        cast (congrArg (fun n => C(HA.stdSimplex n, X × Y))
          (show p+(q+1) = p+1+q by omega))
        (HA.shuffleSimplex ρ (σ.comp (SimplexCategory.toTop.map (SimplexCategory.δ j))) τ)) ∧
      (∀ (j : Fin (q+2)) (ρ : HA.LatticePath (p+1) q),
        F (fun k => ((ρ.pos k).1, j.succAbove (ρ.pos k).2)) =
        HA.shuffleSimplex ρ σ (τ.comp (SimplexCategory.toTop.map (SimplexCategory.δ j)))) := by
  exact shuffle_affine_faces

end ImplicitAtlas.Full.VA
end
