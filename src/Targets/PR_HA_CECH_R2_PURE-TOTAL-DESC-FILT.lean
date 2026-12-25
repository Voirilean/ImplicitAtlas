import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.TotalDescent.Filtration.Basic
noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_r2_pure_total_desc_filt :
 ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ (A : KColumns R X) (n : ℕ),
      ∃ P : KFiltration (A.total n) (n+1), ∀ j : Fin (n+1),
        P.graded j = objectwiseShift (A.col (n - j.val)) (-((n - j.val : ℕ) : ℤ)) :=
  pureTotalFiltration
end ImplicitAtlas.Full.XP
