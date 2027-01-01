import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitSplit

/-!
# Flat 3-child split contract for `XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN` (`TrajCompactLimitDomainStep`)

Pardon, arXiv:1309.2370v6, §§9.1, B.9, C.9.

Decomposes `ImplicitAtlas.Full.HF.TrajCompactLimitSplit.TrajCompactLimitDomainStep` into three
mutually independent (`dependsOn = []`) flat `PROOF` obligations:

1. `TrajCompactLimitDomainTreeStep` (`XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN_TREE`):
   Dual-tree uniformization of any rigid stable genus-0 curve `C_lim : DM.StableMarked 0 (2 + r)`
   (`0 < r`) into a `FloerCylinderTree k` with rigid `FloerAuxMarks tree r` matching `C_lim`, plus
   the combinatorial stability/uniqueness lemmas on any `FloerAuxMarks T r`.
2. `TrajCompactLimitDomainCrossRatioStep` (`XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN_CROSSRATIO`):
   For each auxiliary mark `j : Fin r`, constructs the continuous cross-ratio stabilization map
   `Φ : DM.PointedClasses 0 (2 + r) → AN.RiemannSphere` sending earlier pieces and `negPoint` to
   `0`, later pieces and `posPoint` to `∞`, and punctured points of piece `pj` to `z / z_j`.
3. `TrajCompactLimitDomainApproxStep` (`XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN_APPROX`):
   Universal-curve marked-section convergence and fibre approximation in `C.points 0 (2 + r)` along
   any sequence converging in `C.curves 0 (2 + r)`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter

namespace ImplicitAtlas.Full.HF.TrajCompactLimitDomainSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

/-- Child 1 (`XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN_TREE`): dual-tree uniformization of any rigid
stable genus-0 curve into a `FloerCylinderTree` with rigid `FloerAuxMarks`, together with the
combinatorial stability and cylinder-coordinate uniqueness lemmas on any `FloerAuxMarks`. -/
noncomputable def TrajCompactLimitDomainTreeStep : Prop :=
  TreePresentationAll →
    (∀ (r : ℕ), 0 < r → ∀ (C_lim : DM.StableMarked 0 (2 + r)),
      Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2 + r)) C_lim.val) →
      ∃ (k : ℕ) (tree : AN.FloerCylinderTree k) (L : FloerAuxMarks tree r),
        L.Rigid ∧
        DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) L.markedCurve =
          DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) C_lim) ∧
    (∀ (k r : ℕ) (T : AN.FloerCylinderTree k) (L : FloerAuxMarks T r),
      (∀ j : Fin r, ∃ q : T.Preimage,
        q ∈ T.puncturedNorm (T.pieceOf q.1) ∧
        L.presentation.curve.symm (T.curveMk q) = L.y j) ∧
      (∀ i : Fin k, ∃ (j : Fin r) (q : T.Preimage),
        q ∈ T.puncturedNorm i ∧
        L.presentation.curve.symm (T.curveMk q) = L.y j) ∧
      (∀ (q : T.Preimage), q.1 ≠ T.main (T.pieceOf q.1) →
        ∃ (j₁ j₂ : Fin r) (q₁ q₂ : T.Preimage),
          j₁ ≠ j₂ ∧
          q₁ ∈ T.puncturedNorm (T.pieceOf q.1) ∧
          q₂ ∈ T.puncturedNorm (T.pieceOf q.1) ∧
          L.presentation.curve.symm (T.curveMk q₁) = L.y j₁ ∧
          L.presentation.curve.symm (T.curveMk q₂) = L.y j₂ ∧
          T.cylinder (T.pieceOf q.1) q₁.1 q₁.2 = T.cylinder (T.pieceOf q.1) q.1 q.2 ∧
          T.cylinder (T.pieceOf q.1) q₂.1 q₂.2 = T.cylinder (T.pieceOf q.1) q.1 q.2) ∧
      (∀ (i : Fin k) (x₀ : AN.RiemannSphere),
        x₀ ≠ T.negEnd i → x₀ ≠ T.posEnd i →
        (∀ (nd : Fin T.nBubble) (s : Fin 2), (T.main i, x₀) ≠ T.bubbleNode nd s) →
        ∀ (q : T.Preimage), q ∈ T.puncturedNorm i →
          T.cylinder i q.1 q.2 = T.cylinder i (T.main i) x₀ →
          q = (T.main i, x₀)))

/-- Child 2 (`XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN_CROSSRATIO`): continuous cross-ratio map
`PointedClasses 0 (2 + r) → AN.RiemannSphere` centered at auxiliary mark `j`. -/
noncomputable def TrajCompactLimitDomainCrossRatioStep : Prop :=
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (r : ℕ), 0 < r → ∀ (j : Fin r),
      ∃ Φ : DM.PointedClasses 0 (2 + r) → AN.RiemannSphere,
        (letI := C.points 0 (2 + r)
         Continuous Φ) ∧
        ∀ (l : ℕ) (T : AN.FloerCylinderTree l) (L : FloerAuxMarks T r) (qj : T.Preimage),
          qj ∈ T.puncturedNorm (T.pieceOf qj.1) →
          L.presentation.curve.symm (T.curveMk qj) = L.y j →
          let pj := T.pieceOf qj.1
          ∀ (q : T.Preimage),
            (T.pieceOf q.1 < pj → Φ (L.point q) = OnePoint.some 0) ∧
            (pj < T.pieceOf q.1 → Φ (L.point q) = OnePoint.infty) ∧
            (q = T.negPoint pj → Φ (L.point q) = OnePoint.some 0) ∧
            (q = T.posPoint pj → Φ (L.point q) = OnePoint.infty) ∧
            (q ∈ T.puncturedNorm pj →
              Φ (L.point q) = OnePoint.some
                ((T.cylinder pj q.1 q.2).coord / (T.cylinder pj qj.1 qj.2).coord))

/-- Child 3 (`XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN_APPROX`): universal-curve marked-section
convergence and fibre approximation along any convergent sequence in `C.curves 0 (2 + r)`. -/
noncomputable def TrajCompactLimitDomainApproxStep : Prop :=
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (r : ℕ), 0 < r →
      ∀ (seq : ℕ → DM.StableMarked 0 (2 + r)) (lim : DM.StableMarked 0 (2 + r)),
        (letI := C.curves 0 (2 + r)
         Tendsto (fun m => DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) (seq m))
           atTop (𝓝 (DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) lim))) →
        (letI := C.points 0 (2 + r)
         (∀ a : Fin (2 + r),
            Tendsto (fun m => GW.intoUniversal (seq m) ((seq m).val.mark a))
              atTop (𝓝 (GW.intoUniversal lim (lim.val.mark a)))) ∧
         (∀ z : lim.val.curve.C,
            ∃ p : ∀ m : ℕ, (seq m).val.curve.C,
              Tendsto (fun m => GW.intoUniversal (seq m) (p m))
                atTop (𝓝 (GW.intoUniversal lim z))))

end ImplicitAtlas.Full.HF.TrajCompactLimitDomainSplit
end
