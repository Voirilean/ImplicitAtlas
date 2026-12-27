import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.DM.ForgetStabilize.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem verify_XT3_GWGB_CHOICE_FORGET :
    ∀ (D : ImplicitAtlas.Full.DM.CurveMetrics),
    ((∃ A : ImplicitAtlas.Full.DM.CurveCharts,
        ∀ g k (h : ImplicitAtlas.Full.DM.stableRange g k),
          ImplicitAtlas.Full.DM.atlasComparison D (A g k h) ∧
          ImplicitAtlas.Full.DM.lastSectionComparison D g k) ∧
      ContinuousFibres D) →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves g (n+r)
      Continuous (ImplicitAtlas.Full.DM.reorderClass (g := g) (n := n) σ)) →
    (∀ (g k : ℕ), ImplicitAtlas.Full.DM.stableRange g k →
      ∃ G : ImplicitAtlas.Full.DM.PointedClasses g (k+1) → ImplicitAtlas.Full.DM.PointedClasses g k,
        (letI := D.points g (k+1); letI := D.points g k; Continuous G) ∧
        ∀ (B : ImplicitAtlas.Full.DM.StableMarked g (k+1))
          (s : ImplicitAtlas.Full.DM.Stabilization (n := k) (r := 1) B.val) (w : B.val.curve.C),
          G (intoUniversal B w) = intoUniversal s.target (s.contract w)) ∧
    (∀ (g n r : ℕ), ImplicitAtlas.Full.DM.stableRange g (n+r) →
      ∀ σ : Equiv.Perm (Fin r),
        ∃ P : ImplicitAtlas.Full.DM.PointedClasses g (n+r) →
            ImplicitAtlas.Full.DM.PointedClasses g (n+r),
          (letI := D.points g (n+r); Continuous P) ∧
          ∀ (q : ImplicitAtlas.Full.DM.StableMarked g (n+r)) (w : q.val.curve.C),
            P (intoUniversal q w) = intoUniversal (ImplicitAtlas.Full.DM.reindexStable q σ) w) :=
  @ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.proved
