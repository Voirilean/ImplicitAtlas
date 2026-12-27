import ImplicitAtlas.Specs.Full.GW.GromovBubblingData

/-!
# Energy concentration on the universal curve

McDuff–Salamon, proof of Theorem 5.3.1: the energy of a marked sequence concentrating at a
point of the universal curve, passage to subsequences, and the potential which has to drop
when marks are added by bubbling.
-/

noncomputable section
open Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace ImplicitAtlas.Full.GW.Bubbling

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {β : H₂ X} {g n : ℕ}
  {D : GraphMetrics X} {a : ℕ → StableMap J β g n}

/-- Energy of the `k`-th map over the ball of radius `δ` about `q` in the universal curve. -/
def Marked.ballEnergy (S : Marked D a) (q : DM.PointedClasses g (n + S.ℓ)) (δ : ℝ) (k : ℕ) :
    ℝ≥0∞ :=
  letI := D.curves.points g (n + S.ℓ)
  surfaceEnergy J (a (S.idx k)).domain.curve.surface
    ((a (S.idx k)).u ∘ (a (S.idx k)).domain.curve.ν)
    {w : (a (S.idx k)).domain.curve.N |
      dist (intoUniversal (S.L k).curve ((a (S.idx k)).domain.curve.ν w)) q < δ}

/-- Energy concentrating at `q` along all large `k`. -/
def Marked.concentration (S : Marked D a) (q : DM.PointedClasses g (n + S.ℓ)) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 < δ), liminf (S.ballEnergy q δ) atTop

/-- Pass to a subsequence, keeping the marks. -/
def Marked.sub (S : Marked D a) (φ : ℕ → ℕ) (hφ : StrictMono φ) : Marked D a where
  idx k := S.idx (φ k)
  mono := S.mono.comp hφ
  ℓ := S.ℓ
  L k := S.L (φ k)
  C := S.C
  conv := S.conv.comp hφ.tendsto_atTop

/-- The sum of `2 ⌊2 m / h⌋ - 1` over finitely many points with concentrating energy `m`,
maximised over subsequences. Splitting a point into two points of energy at least `h`, or
removing at least `h / 2` of its energy, lowers the sum. -/
def Marked.potential (S : Marked D a) (h : ℝ) : ℕ∞ :=
  ⨆ (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Finset (DM.PointedClasses g (n + S.ℓ))),
    ∑ q ∈ Q, ((2 * Nat.floor (2 * ((S.sub φ hφ).concentration q).toReal / h) - 1 : ℕ) : ℕ∞)

/-- Concentrating energies are zero or at least `h`, for every marked sequence. -/
def Quantized (D : GraphMetrics X) (J : TameJ M) (h : ℝ) : Prop :=
  ∀ (β : H₂ X) (g n : ℕ) (a : ℕ → StableMap J β g n) (S : Marked D a)
    (q : DM.PointedClasses g (n + S.ℓ)),
    S.concentration q = 0 ∨ ENNReal.ofReal h ≤ S.concentration q

end ImplicitAtlas.Full.GW.Bubbling
end
