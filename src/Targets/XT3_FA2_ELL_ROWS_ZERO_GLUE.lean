import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue.Basic

open MeasureTheory ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_ELL_ROWS_ZERO_GLUE :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ),
      D.Admissible k δb δm →
      ∀ (s : ℕ → SectionFamily D.A ι) (f : ℕ → D.E → PlaneCoord → ι → ℝ) (C : ℝ),
        (∀ n, D.IsPuncturedSobolevSection D.src k 2 (s n)) →
        (∀ n e, IsEndSobolevVec (D.endData e).region k (f n e)) →
        (∀ n e, ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
          s n (D.endData e).chartIdx ((D.endData e).change y) =
            ((D.endData e).srcFrame y).mulVec (f n e y)) →
        (∀ n, D.puncturedSobolevNorm k 2 (s n) ≤ C) →
        (∀ n e, endSobolevNormVec (D.endData e).region k (f n e) ≤ C) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
            D.puncturedSobolevNorm (k - 1) 2 (s (φ i) - s (φ j)) < ε) ∧
          (∀ (e : D.E) (a b : ℝ),
            (CylinderRegion.finite a b).strip ⊆ (D.endData e).region.strip →
            ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
              endSobolevNormVec (CylinderRegion.finite a b) (k - 1) (f (φ i) e - f (φ j) e) < ε) :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue.proved
