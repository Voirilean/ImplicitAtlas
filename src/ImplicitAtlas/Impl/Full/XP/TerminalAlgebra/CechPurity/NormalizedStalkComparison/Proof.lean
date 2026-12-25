import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.Truncation.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.ConeInvariance.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.StalkCriterion.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.ConeLongExact.Proof

/-!
# Normalized stalk comparison: final assembly

This module is the thin assembly point of the `NormalizedStalkComparison` series
(HA layer, Čech R2, stalk step).  It collects the statements that were proved
separately in the sub-modules and packages them into the single conjunction
required by `PR_HA_CECH_R2_STALK`.

## Assembly map

| statement | source theorem | module |
| --- | --- | --- |
| `CompactCech.AcyclicStalksStatement R X` | `cech_norm_acyclic` | `...NormalizedStalkComparison.Truncation.Proof` (Lemma A.4.17, downward truncation induction on top of Lemma A.4.16) |
| `CompactCech.StalkwiseInvarianceStatement R X` | `cech_norm_stalkwise` | `...NormalizedStalkComparison.ConeInvariance.Proof` (mapping cone + Lemma A.4.9, Lemma A.4.18) |
| `CompactCech.QuasiIsoOnStalksStatement R X` | `cech_norm_stalk_criterion` | `...NormalizedStalkComparison.StalkCriterion.Proof` (self comparison, Lemma A.4.19) |
| `CompactCech.LongExactSequenceStatement R X` | `cech_norm_long_exact` | `...NormalizedStalkComparison.ConeLongExact.Proof` (`coneMap` and exactness, Lemma A.4.20) |

The supporting modules `Bridge` and `ConePres` supply the bridge
`shKThree G ↔ compactContinuity (moduleKComplex G)` and the preservation of
`emptyDescent`, `compactContinuity`, `lowerVanishing` and `acyclicStalks` under `kCone`.
-/

namespace ImplicitAtlas.Full.XP

/-- Final assembly for `PR_HA_CECH_R2_STALK`: the four normalized-stalk statements
for compact Čech cohomology on a compact Hausdorff space, taken conjunctively. -/
theorem cech_norm_stalk :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      ImplicitAtlas.Full.HA.CompactCech.AcyclicStalksStatement R X ∧
      ImplicitAtlas.Full.HA.CompactCech.StalkwiseInvarianceStatement R X ∧
      ImplicitAtlas.Full.HA.CompactCech.QuasiIsoOnStalksStatement R X ∧
      ImplicitAtlas.Full.HA.CompactCech.LongExactSequenceStatement R X := by
  intro R _ X _ _ _
  exact ⟨cech_norm_acyclic R X, cech_norm_stalkwise R X, cech_norm_stalk_criterion R X,
    cech_norm_long_exact R X⟩

end ImplicitAtlas.Full.XP
