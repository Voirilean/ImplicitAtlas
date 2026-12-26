import ImplicitAtlas.Specs.Full.MC.MorseSingularComparison

/-! Finite cell filtrations of a chain complex of abelian groups: the algebraic form of the
filtration of a closed manifold by the unstable cells of a Morse–Smale function
(Salamon, *Morse theory, the Conley index and Floer homology*, 1990; Audin–Damian, Ch. 4). -/

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.MC

/-- A filtration `0 = F 0 ⊆ F 1 ⊆ ⋯ ⊆ F (top+1) = K` by subcomplexes, together with cells:
the relative homology `H_n(F (k+1), F k)` vanishes for `n ≠ k` and is free on the classes of
`cell k p`, `ind p = k`, for `n = k`. -/
structure CellFiltration (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) {P : Type} (ind : P → ℤ) where
  top : ℕ
  F : ℕ → (n : ℕ) → Submodule ℤ (K.X n)
  mono : ∀ (k n : ℕ), F k n ≤ F (k + 1) n
  bot : ∀ n, F 0 n = ⊥
  full : ∀ n, F (top + 1) n = ⊤
  d_mem : ∀ (k n : ℕ) (x : K.X (n + 1)), x ∈ F k (n + 1) → (K.d (n + 1) n).hom x ∈ F k n
  cell : (k : ℕ) → {p : P // ind p = (k : ℤ)} → K.X k
  cell_mem : ∀ (k : ℕ) p, cell k p ∈ F (k + 1) k
  cell_cycle : ∀ (k : ℕ) (p : {p : P // ind p = ((k + 1 : ℕ) : ℤ)}),
    (K.d (k + 1) k).hom (cell (k + 1) p) ∈ F (k + 1) k
  generate : ∀ (k n : ℕ) (z : K.X n), z ∈ F (k + 1) n → (K.d n (n - 1)).hom z ∈ F k (n - 1) →
    ∃ a : {p : P // ind p = (n : ℤ)} →₀ ℤ, ∃ b ∈ F (k + 1) (n + 1), ∃ w ∈ F k n,
      (n ≠ k → a = 0) ∧
        z = Finsupp.linearCombination ℤ (cell n) a + (K.d (n + 1) n).hom b + w
  independent : ∀ (k : ℕ) (a : {p : P // ind p = (k : ℤ)} →₀ ℤ), ∀ b ∈ F (k + 1) (k + 1), ∀ w ∈ F k k,
    Finsupp.linearCombination ℤ (cell k) a = (K.d (k + 1) k).hom b + w → a = 0

end ImplicitAtlas.Full.MC
end
