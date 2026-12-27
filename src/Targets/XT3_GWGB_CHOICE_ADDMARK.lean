import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SmoothPoint
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceAddMark

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem verify_XT3_GWGB_CHOICE_ADDMARK :
    ∀ (D : ImplicitAtlas.Full.DM.CurveMetrics),
    ((∃ A : ImplicitAtlas.Full.DM.CurveCharts,
        ∀ g k (h : ImplicitAtlas.Full.DM.stableRange g k),
          ImplicitAtlas.Full.DM.atlasComparison D (A g k h) ∧
          ImplicitAtlas.Full.DM.lastSectionComparison D g k) ∧
      ContinuousFibres D) →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves g (n+r)
      Continuous (ImplicitAtlas.Full.DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (g m : ℕ), ImplicitAtlas.Full.DM.stableRange g m →
    ∀ (p : ImplicitAtlas.Full.DM.StableMarked g m),
      Subsingleton (ImplicitAtlas.Full.DM.automorphismGroup
        (ImplicitAtlas.Full.DM.markedRelation g m) p.val) →
    ∀ (y v : p.val.curve.C) (hy : y ∉ p.val.curve.nodes) (hym : y ∉ Set.range p.val.mark)
      (c : ℕ → ImplicitAtlas.Full.DM.StableMarked g m) (z w : ∀ j, (c j).val.curve.C),
      (letI := D.points g m;
        Filter.Tendsto (fun j => intoUniversal (c j) (z j)) Filter.atTop
          (nhds (intoUniversal p y))) →
      (letI := D.points g m;
        Filter.Tendsto (fun j => intoUniversal (c j) (w j)) Filter.atTop
          (nhds (intoUniversal p v))) →
      (∀ᶠ j in Filter.atTop, z j ∉ (c j).val.curve.nodes ∧ z j ∉ Set.range (c j).val.mark) ∧
      ∀ hz : ∀ j, z j ∉ (c j).val.curve.nodes ∧ z j ∉ Set.range (c j).val.mark,
        letI := D.points g (m+1)
        Filter.Tendsto
          (fun j => intoUniversal
            ⟨ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint.addMark (c j) (z j) (hz j).1 (hz j).2,
              ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint.stable_addMark (c j) (z j) (hz j).1 (hz j).2⟩ (w j))
          Filter.atTop
          (nhds (intoUniversal
            ⟨ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint.addMark p y hy hym, ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint.stable_addMark p y hy hym⟩ v)) :=
  @ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceAddMark.proved
