import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic

/-!
# `LocalChartAnalysis`: the local Sobolev analysis on plane domains

Pardon, arXiv:1309.2370v6, Appendix B.1 ((B.1.5)–(B.1.8)), B.4 (p. 142), C.1.6 and (C.1.10).

`ImplicitAtlas.Full.EL.LocalChartAnalysis` (`Specs/Full/EL/NormalizedSobolev.lean`) is the
conjunction of the five plane obligations of the local theory.  Every constituent has been
proved elsewhere; this file only assembles them, with no new mathematics:

* uniqueness of the weak first derivative and of the weak word derivative, and agreement of the
  infimum norm with every admissible jet — `weakFirstUnique_ae`, `weakWordUnique_ae`,
  `weakJetNormAgreement_ae` (`Specs/Full/EL/SobolevLegality.lean`);
* for every open `U ⊆ ℝ²`, every `k` and every Sobolev exponent `p`:
  * the Banach structure on the actual a.e. classes — `chartClassBanach`
    (`Impl/Full/EL/SobolevChartBanach/Basic.lean`);
  * invariance of `W^{k,p}(U)` and of its norm under a.e. equivalence — `chartCalculus.1`
    (`Impl/Full/EL/SobolevChartCalculus/Basic.lean`);
  * the interior estimate `W^{k,p} ↪ C^ℓ` on relatively compact open cores for the `C^ℓ`
    representatives, uniformly in the class — `interiorChartEstimate`
    (`Impl/Full/EL/SobolevChartEmbedding/InteriorEstimate.lean`);
* the existence of a `C^ℓ` representative for every `f ∈ W^{k,p}(U)` when `(k - ℓ) p > 2` —
  `representativeEmbedding` (`…/LocalChart/Representative/Basic.lean`).

The last item is Pardon's embedding `W^{k,p}(X) ↪ C^ℓ(X)` for `(k - ℓ) p > dim X = 2`; it asserts
only the existence of an a.e. representative of class `C^ℓ` on `U`, with no conclusion on `∂U`.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (chartClassBanach)
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (chartCalculus)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate (interiorChartEstimate)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)

/-- **Pardon B.1 · `LocalChartAnalysis`.**  The five local obligations of the Sobolev analysis on
plane domains: weak-derivative uniqueness (first and word), agreement of the infimum norm with
every admissible jet, the Banach structure of `W^{k,p}(U)` together with its a.e. invariance and
the interior estimate `W^{k,p} ↪ C^ℓ` (`(k - ℓ) p > 2`), and the existence of a `C^ℓ`
representative for every `f ∈ W^{k,p}(U)` (Pardon (B.1.7), (B.1.8), (C.1.10)). -/
theorem localChartAnalysis : ImplicitAtlas.Full.EL.LocalChartAnalysis :=
  ⟨weakFirstUnique_ae, weakWordUnique_ae, weakJetNormAgreement_ae,
    fun U hU k p hp =>
      ⟨chartClassBanach U hU k p hp, chartCalculus.1 U hU k p hp,
        fun l hl => interiorChartEstimate U hU k l p hp hl⟩,
    representativeEmbedding⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart
