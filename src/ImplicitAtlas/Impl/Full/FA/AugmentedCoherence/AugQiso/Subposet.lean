import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Subposet.Basic

/-!
# Subposet vertex inclusion lemma for homotopy colimits

Given a homotopy diagram `F` on a finite poset `S` and an element `m : S`, if
- every term `F.obj a b h` with `¬ b ≤ m` is acyclic, and
- every right-shrinking map `F.map h h' le_rfl r` with `b ≤ m` is a quasi-isomorphism,
then the vertex inclusion `HA.vertexIncl F m` is a quasi-isomorphism.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Impl.Full.XP.HocolimFiltration

/-- If every term `F(a, b)` with `¬ b ≤ m` is acyclic and every right-shrinking map with `b ≤ m`
is a quasi-isomorphism, then `HA.vertexIncl F m` is a quasi-isomorphism. -/
theorem vertexIncl_quasiIso_of_acyclic
    {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]
    (F : HA.Diagram R S) (m : S)
    (hacyc : ∀ (a b : S) (h : a ≤ b), ¬ b ≤ m → ∀ q : ℤ, Subsingleton ((F.obj a b h).homology q))
    (hshrink : ∀ (a b b' : S) (h : a ≤ b) (h' : a ≤ b') (r : b' ≤ b), b ≤ m →
      HA.isQuasiIso (F.map h h' le_rfl r)) :
    HA.isQuasiIso (HA.vertexIncl F m) := by
  classical
  have hFT_shrink : RightShrinkQuasiIso (restrictDiagram F m) := fun {_ t _} h h' r =>
    hshrink _ _ _ h h' r t.2
  have h1 : isQuasiIso (vertexIncl (restrictDiagram F m) (downTop m)) :=
    vertexIncl_quasiIso (restrictDiagram F m) (downTop m) (downTop_isTop m) hFT_shrink
  have h2 : isQuasiIso (totalIncl F m) := totalIncl_quasiIso F m hacyc
  rw [← vertexIncl_comp_totalIncl F m]
  exact isQuasiIso_comp h1 h2

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

end
