import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-!
# Parts of the purity half of Pardon, Lemma 4.3.1

Pardon, arXiv:1309.2370, proof of Lemma 4.3.1: the deformation space `X_{I,J}` is a manifold
with corners of dimension `d + dim E_A + #I`, and near the support over a point it is a product
of a `(d + dim E_A)`-dimensional normal direction with the (convex) set of allowed deformation
parameters.  Purity is then local homology (there: Poincaré–Lefschetz duality and Künneth; here:
local product charts, excision, homotopy invariance and Mayer–Vietoris).
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace ImplicitAtlas.Full.XP.PurityParts

/-- Mayer–Vietoris locality: a map of pairs which induces isomorphisms on relative rational
singular homology over every non-empty finite intersection of a finite open cover of the target
induces isomorphisms globally. -/
def RelativeHomologyLocalStatement : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (A : Set X) (B : Set Y)
    (hf : Set.MapsTo f A B) (κ : Type) [Fintype κ] (U : κ → Set Y), (∀ i, IsOpen (U i)) →
    (⋃ i, U i) = Set.univ →
    (∀ Q : Finset κ, Q.Nonempty → ∀ q : ℕ,
      Function.Bijective (HomologicalComplex.homologyMap
        (ImplicitAtlas.Full.HA.pairMap ℚ
          (Subtype.val ⁻¹' A : Set ↥(f ⁻¹' ⋂ i ∈ Q, U i))
          (Subtype.val ⁻¹' B : Set ↥(⋂ i ∈ Q, U i))
          ⟨Set.MapsTo.restrict f (f ⁻¹' ⋂ i ∈ Q, U i) (⋂ i ∈ Q, U i) (Set.mapsTo_preimage _ _),
            f.continuous.restrict (Set.mapsTo_preimage _ _)⟩
          (fun _ hx => hf hx)) q)) →
    ∀ q : ℕ, Function.Bijective (HomologicalComplex.homologyMap
      (ImplicitAtlas.Full.HA.pairMap ℚ A B f hf) q)

/-- On a Hausdorff space locally modelled on open subsets of half-space products in `ℝⁿ`, the
relative homology `H_q(M, M ∖ Z)` of every closed set `Z` vanishes in high degrees. -/
def HighDegreeVanishingStatement : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M],
    (∀ p : M, ∃ (W : Set M) (O : Set (Fin n → ℝ)) (β : Set (Fin n)), IsOpen W ∧ p ∈ W ∧
      IsOpen O ∧ Nonempty (↥W ≃ₜ ↥(O ∩ {v : Fin n → ℝ | ∀ i ∈ β, 0 ≤ v i}))) →
    ∀ Z : Set M, IsClosed Z → ∀ q : ℕ, 2 * n + 2 ≤ q →
      IsZero ((ImplicitAtlas.Full.HA.singularPair ℚ Zᶜ).homology q)

/-- The local homology of `ℝⁿ` at the origin vanishes outside degree `n`. -/
def EuclideanLocalHomologyStatement : Prop :=
  ∀ n q : ℕ, q ≠ n →
    IsZero ((ImplicitAtlas.Full.HA.singularPair ℚ ({0}ᶜ : Set (Fin n → ℝ))).homology q)

/-- The local structure of the deformation space (submersion axiom): it has half-space charts of
one dimension everywhere, and near the support over a point `x ∈ V_I ∩ V_J` there is one open set
`W` which, over every `Q ⊆ I` with `x ∈ V_Q` (where the parameters in `Q` are positive), is a
product chart: an open subset of `ℝ^{d + dim E_A} × T_Q` containing `{0} × T_Q`, preserving the
deformation parameters and carrying the support over `x` to `{0} × T_Q`. -/
def DeformationLocalStatement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d) (I J : Finset ι), I ⊆ J →
    (∃ n : ℕ, ∀ p : ↥(deformation A I J),
      ∃ (W : Set ↥(deformation A I J)) (O : Set (Fin n → ℝ)) (β : Set (Fin n)), IsOpen W ∧
        p ∈ W ∧ IsOpen O ∧
        Nonempty (↥W ≃ₜ ↥(O ∩ {v : Fin n → ℝ | ∀ i ∈ β, 0 ≤ v i}))) ∧
    (∀ x : X, x ∈ PhaseOne.regularFoot A I → x ∈ PhaseOne.regularFoot A J →
      ∃ (n : ℕ) (W : Set ↥(deformation A I J)), (n : ℤ) = d + ∑ a, (A.charts.dim a : ℤ) ∧
        IsOpen W ∧ deformationSupport A I J ⟨{x}, isCompact_singleton⟩ ⊆ W ∧
        ∀ Q : Finset ι, Q ⊆ I → x ∈ PhaseOne.regularFoot A Q →
          ∃ O : Set ((Fin n → ℝ) × (ι → ℝ)), IsOpen O ∧
            (∀ t : ι → ℝ, (∀ a, 0 ≤ t a) → (∀ a ∉ I, t a = 0) → (∀ a ∈ Q, 0 < t a) →
              ((0 : Fin n → ℝ), t) ∈ O) ∧
            ∃ h : ↥(W ∩ {p : ↥(deformation A I J) | ∀ a ∈ Q, 0 < p.val.2.1 a}) ≃ₜ
                ↥(O ∩ {z : (Fin n → ℝ) × (ι → ℝ) |
                  (∀ a, 0 ≤ z.2 a) ∧ (∀ a ∉ I, z.2 a = 0) ∧ ∀ a ∈ Q, 0 < z.2 a}),
              ∀ w, (h w).val.2 = w.val.val.2.1 ∧
                (w.val ∈ deformationSupport A I J ⟨{x}, isCompact_singleton⟩ ↔
                  (h w).val.1 = 0))

end ImplicitAtlas.Full.XP.PurityParts
end
