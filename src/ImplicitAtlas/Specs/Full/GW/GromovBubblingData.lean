import ImplicitAtlas.Specs.Full.GW.GromovAnalysis

/-!
# Intermediate data for Gromov compactness

McDuff–Salamon, Theorem 5.3.1, in the form used here: first add marked points until the
marked domains converge in the Deligne–Mumford space, then until no energy concentrates
in the universal curve; the maps then converge to a map on the limit curve.
-/

noncomputable section
open Filter
open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Full.GW.Bubbling

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {β : H₂ X} {g n : ℕ}

/-- Extra marks along a subsequence whose marked domains converge in the Deligne–Mumford
space to the class of `C`. -/
structure Marked (D : GraphMetrics X) (a : ℕ → StableMap J β g n) where
  idx : ℕ → ℕ
  mono : StrictMono idx
  ℓ : ℕ
  L : ∀ k, ExtraMarks (a (idx k)) ℓ
  C : DM.StableMarked g (n + ℓ)
  conv : letI := D.curves.curves g (n + ℓ)
    Tendsto (fun k => DM.DMcoarsePoint (DM.markedRelation g (n + ℓ)) (L k).curve) atTop
      (𝓝 (DM.DMcoarsePoint (DM.markedRelation g (n + ℓ)) C))

variable {D : GraphMetrics X} {a : ℕ → StableMap J β g n}

/-- The limit marked curve has no nontrivial automorphism. -/
def Marked.Rigid (S : Marked D a) : Prop :=
  Subsingleton (DM.automorphismGroup (DM.markedRelation g (n + S.ℓ)) S.C.val)

/-- Energy does not concentrate: a small ball of the universal curve carries little energy. -/
def Marked.NoConcentration (S : Marked D a) : Prop :=
  letI := D.curves.points g (n + S.ℓ)
  ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
    ∀ z : (a (S.idx k)).domain.curve.C,
      surfaceEnergy J (a (S.idx k)).domain.curve.surface
        ((a (S.idx k)).u ∘ (a (S.idx k)).domain.curve.ν)
        {w : (a (S.idx k)).domain.curve.N |
          dist (intoUniversal (S.L k).curve ((a (S.idx k)).domain.curve.ν w))
            (intoUniversal (S.L k).curve z) < δ} ≤ η

/-- The maps are equicontinuous with respect to the metric of the universal curve. -/
def Marked.Equicontinuous (S : Marked D a) : Prop :=
  letI := D.curves.points g (n + S.ℓ)
  ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
    ∀ z w : (a (S.idx k)).domain.curve.C,
      dist (intoUniversal (S.L k).curve z) (intoUniversal (S.L k).curve w) < δ →
        ((a (S.idx k)).u z, (a (S.idx k)).u w) ∈ N

/-- A limit map on the limit curve: the graphs converge along a further subsequence, and
every component carrying a nonconstant map is seen on a nonconstant component of the limit. -/
structure LimitMap (S : Marked D a) where
  ψ : ℕ → ℕ
  ψmono : StrictMono ψ
  u : S.C.val.curve.C → X
  cont : Continuous u
  hol : IsHolomorphicOnNormalization J S.C.val.curve.surface S.C.val.curve.ν u
  graph_tendsto : letI := D.product g (n + S.ℓ)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      graphClose (S.L (ψ k)).image (graph u (intoUniversal S.C)) ε
  visible : letI := D.curves.points g (n + S.ℓ)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ A : Set (a (S.idx (ψ k))).domain.curve.N, IsClopen A → IsConnected A →
        (∃ x ∈ A, ∃ y ∈ A, (a (S.idx (ψ k))).u ((a (S.idx (ψ k))).domain.curve.ν x) ≠
          (a (S.idx (ψ k))).u ((a (S.idx (ψ k))).domain.curve.ν y)) →
        ∃ B : Set S.C.val.curve.N, IsClopen B ∧ IsConnected B ∧
          (∃ x ∈ B, ∃ y ∈ B, u (S.C.val.curve.ν x) ≠ u (S.C.val.curve.ν y)) ∧
          ∀ p ∈ B, ∃ z ∈ A,
            dist (intoUniversal (S.L (ψ k)).curve ((a (S.idx (ψ k))).domain.curve.ν z))
              (intoUniversal S.C (S.C.val.curve.ν p)) < ε

end ImplicitAtlas.Full.GW.Bubbling
end
