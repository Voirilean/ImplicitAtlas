import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Rigid
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Near

/-! # Laws of the Gromov neighbourhood basis (Pardon Def. 9.1.3) -/

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Basic

theorem proved {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X) (hD : D.DMCompatible)
    (hr : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    (J : TameJ M) (β : H₂ X) (g n : ℕ) :
    (∀ a : StableMap J β g n, Nonempty (DM.Rigidification a.domain)) ∧
      ChoiceIndependent D J β g n ∧
      DM.nearRefines (gromovBasis (J := J) (β := β) (g := g) (n := n) D) :=
  ⟨Rigid.proved M D hD J β g n, Choice.proved M D hD hr J β g n,
    Near.proved M D hD hr J β g n⟩

end ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Basic
