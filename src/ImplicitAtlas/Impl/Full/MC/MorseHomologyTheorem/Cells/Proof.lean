import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Specs.Full.MC.MorseCellFiltration
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Formula

/-!
# The descending cells give a cell filtration of the singular chains, with signed counts of
trajectories as boundary coefficients
-/

noncomputable section
open CategoryTheory Set
open scoped Classical Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}
  {F : GradientFlow J f}

/-- The signs of the trajectories leaving a critical point, one index down. -/
theorem signs (hMS : IsMorseSmale F) (k : ℕ) (r : CritIdx F (k+1)) :
    ∃ σ : (p : CritIdx F k) → (frame hMS (k+1)).Meet r p → ℤ,
      (∀ p x, σ p x = 1 ∨ σ p x = -1) ∧
      ∀ [Fintype (CritIdx F k)],
        Bnd (level F (k+1)) (level F k) k (bd ℤ k ((frame hMS (k+1)).cellX hMS r) -
          ∑ p, (∑ᶠ x : (frame hMS (k+1)).Meet r p, σ p x) • (frame hMS k).cellX hMS p) := by
  haveI := critIdx_finite hMS k
  haveI := Fintype.ofFinite (CritIdx F k)
  obtain ⟨σ, hσ, h⟩ := (frame hMS (k+1)).boundary r (frame hMS k) hMS
  refine ⟨σ, hσ, fun {inst} => ?_⟩
  convert h

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f),
      IsMorseSmale F → ∀ (I A : Type) [Fintype I] (lab : I → X × A)
        (e : I ≃ ↥(criticalLocus E f)),
      (∀ i, (lab i).1 = (e i).val) → (∀ i j, (lab i).2 = (lab j).2) →
      ∃ C : CellFiltration (Comparison.chains X ℤ) (vertexIndex E f lab),
      ∃ ε : ∀ q p : I, vertexIndex E f lab q - vertexIndex E f lab p = 1 →
          MorseSpace J f 0 A (lab q) (lab p) → ℤ,
        (∀ q p h u, ε q p h u = 1 ∨ ε q p h u = -1) ∧
        ∀ (k : ℕ) (q : {i : I // vertexIndex E f lab i = ((k + 1 : ℕ) : ℤ)}),
          ∃ b ∈ C.F (k + 1) (k + 1), ∃ w ∈ C.F k k,
            ((Comparison.chains X ℤ).d (k + 1) k).hom (C.cell (k + 1) q) =
              (∑ p : {i : I // vertexIndex E f lab i = (k : ℤ)},
                (∑ᶠ u : MorseSpace J f 0 A (lab q.1) (lab p.1),
                  ε q.1 p.1 (by have h1 := q.2; have h2 := p.2; omega) u) • C.cell k p) +
              ((Comparison.chains X ℤ).d (k + 1) k).hom b + w := by
  intro E _ _ X _ _ M J f F hMS I A _ lab e hlab hlabA
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.finite
  have hlab2 : ∀ (q p : I) (k : ℕ) (hp : vertexIndex E f lab p = (k : ℤ)),
      lab p = ((idx (F := F) lab e hlab k ⟨p, hp⟩).1, (lab q).2) := fun q p k hp =>
    Prod.ext rfl (hlabA p q)
  set tr : ∀ (q p : I) (k : ℕ) (hq : vertexIndex E f lab q = ((k+1 : ℕ) : ℤ))
      (hp : vertexIndex E f lab p = (k : ℤ)),
      MorseSpace J f 0 A (lab q) (lab p) ≃
        (frame hMS (k+1)).Meet (idx lab e hlab (k+1) ⟨q, hq⟩) (idx lab e hlab k ⟨p, hp⟩) :=
    fun q p k hq hp =>
      (Equiv.cast (congrArg (MorseSpace J f 0 A (lab q)) (hlab2 q p k hp))).trans
        ((frame hMS (k+1)).meetEquiv (idx lab e hlab (k+1) ⟨q, hq⟩) (lab q).2
          (idx lab e hlab k ⟨p, hp⟩) hMS).symm with htr
  have hnext : ∀ q p : I, vertexIndex E f lab q - vertexIndex E f lab p = 1 →
      vertexIndex E f lab q = ((morseIndex E f (lab p).1 + 1 : ℕ) : ℤ) := by
    intro q p h
    have h2 : vertexIndex E f lab p = (morseIndex E f (lab p).1 : ℤ) := rfl
    push_cast
    omega
  choose S hS hSb using signs (F := F) hMS
  refine ⟨filtration lab e hlab hMS, fun q p h u =>
    S (morseIndex E f (lab p).1) (idx lab e hlab _ ⟨q, hnext q p h⟩) (idx lab e hlab _ ⟨p, rfl⟩)
      (tr q p _ (hnext q p h) rfl u), fun q p h u => hS _ _ _ _, fun k q => ?_⟩
  have hsum : ∀ (p : {i : I // vertexIndex E f lab i = (k : ℤ)})
      (h : vertexIndex E f lab q.1 - vertexIndex E f lab p.1 = 1),
      (∑ᶠ u : MorseSpace J f 0 A (lab q.1) (lab p.1),
        S (morseIndex E f (lab p.1).1) (idx lab e hlab _ ⟨q.1, hnext q.1 p.1 h⟩)
          (idx lab e hlab _ ⟨p.1, rfl⟩) (tr q.1 p.1 _ (hnext q.1 p.1 h) rfl u)) =
      ∑ᶠ x : (frame hMS (k+1)).Meet (idx lab e hlab (k+1) q) (idx lab e hlab k p),
        S k (idx lab e hlab (k+1) q) (idx lab e hlab k p) x := by
    rintro ⟨p, hp⟩ h
    have hk : morseIndex E f (lab p).1 = k := by
      unfold vertexIndex at hp
      exact_mod_cast hp
    subst hk
    exact finsum_comp_equiv (tr q.1 p _ q.2 hp)
      (f := fun x => S _ (idx lab e hlab _ q) (idx lab e hlab _ ⟨p, hp⟩) x)
  haveI := critIdx_finite (F := F) hMS k
  letI := Fintype.ofFinite (CritIdx F k)
  obtain ⟨b, hb, w, hw, he⟩ := hSb k (idx lab e hlab (k+1) q)
  refine ⟨b, hb, w, hw, ?_⟩
  show bd ℤ k ((frame hMS (k+1)).cellX hMS (idx lab e hlab (k+1) q)) =
    (∑ p : {i : I // vertexIndex E f lab i = (k : ℤ)},
      (∑ᶠ u : MorseSpace J f 0 A (lab q.1) (lab p.1),
        S (morseIndex E f (lab p.1).1) (idx lab e hlab _ ⟨q.1, hnext q.1 p.1
            (by have h1 := q.2; have h2 := p.2; omega)⟩)
          (idx lab e hlab _ ⟨p.1, rfl⟩) (tr q.1 p.1 _ (hnext q.1 p.1
            (by have h1 := q.2; have h2 := p.2; omega)) rfl u)) •
          (frame hMS k).cellX hMS (idx lab e hlab k p)) + bd ℤ k b + w
  have hs : (∑ p : {i : I // vertexIndex E f lab i = (k : ℤ)},
      (∑ᶠ u : MorseSpace J f 0 A (lab q.1) (lab p.1),
        S (morseIndex E f (lab p.1).1) (idx lab e hlab _ ⟨q.1, hnext q.1 p.1
            (by have h1 := q.2; have h2 := p.2; omega)⟩)
          (idx lab e hlab _ ⟨p.1, rfl⟩) (tr q.1 p.1 _ (hnext q.1 p.1
            (by have h1 := q.2; have h2 := p.2; omega)) rfl u)) •
          (frame hMS k).cellX hMS (idx lab e hlab k p)) =
      ∑ p : CritIdx F k, (∑ᶠ x : (frame hMS (k+1)).Meet (idx lab e hlab (k+1) q) p,
        S k (idx lab e hlab (k+1) q) p x) • (frame hMS k).cellX hMS p := by
    rw [← Equiv.sum_comp (idx (F := F) lab e hlab k)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsum p (by have h1 := q.2; have h2 := p.2; omega)]
  rw [hs, add_assoc, ← he]
  abel

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end
