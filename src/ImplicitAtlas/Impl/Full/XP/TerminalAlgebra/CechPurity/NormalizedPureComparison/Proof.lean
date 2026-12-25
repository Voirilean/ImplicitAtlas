import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedSelfComparison.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedQuasiIso.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.Truncation.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.TotalDescent.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.TotalMaps.Proof

/-!
# Proposition A.5.4: the three arrows of (A.5.3) for pure homotopy K-sheaves

Pardon, p. 125.  The augmentation is bijective by A.4.14, the truncation arrow is an objectwise
quasi-isomorphism (A.4.12), and the degree-zero arrow is a quasi-isomorphism on stalks (A.4.18).
For finitely many columns the same three facts hold for the total complexes.
-/

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
namespace ImplicitAtlas.Full.XP

theorem cech_norm_pure :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.PureComparisonStatement R X ∧
        CompactCech.PureColumnsComparisonStatement R X := by
  intro R _ X _ _ _
  have hself := (cech_norm_self R X).1
  have hq := cech_norm_quasi_iso R X
  have hs := (cech_norm_stalk R X).2.1
  constructor
  · intro F hF q
    obtain ⟨ht, hz, htd, hzd⟩ := pure_truncation_data R X F hF
    exact ⟨hself F hF.1.1 hF.1.2.1 q,
      hq _ _ (truncArrow F) ht q,
      hs _ _ hzd.1 htd.1 hzd.2.1 htd.2.1 hzd.2.2 htd.2.2 (zeroArrow F) hz q⟩
  · intro A n hA q
    have hd := fun p hp => pure_truncation_data R X (A.col p) (hA p hp)
    have htot := (pure_total_descent R X A n).1 (fun p hp => (hA p hp).1)
    have htr := (pure_total_descent R X A.trunc n).2 (fun p hp => (hd p hp).2.2.1)
    have hzr := (pure_total_descent R X A.zero n).2 (fun p hp => (hd p hp).2.2.2)
    have h1 := (pure_total_maps R X A A.trunc A.truncHom n).1 (fun p hp => (hd p hp).1)
    have h2 := (pure_total_maps R X A.zero A.trunc A.zeroHom n).2 (fun p hp => (hd p hp).2.1)
    exact ⟨hself (A.total n) htot.1 htot.2.1 q,
      hq _ _ (colTruncArrow A n) h1 q,
      hs _ _ hzr.1 htr.1 hzr.2.1 htr.2.1 hzr.2.2 htr.2.2 (colZeroArrow A n) h2 q⟩

end ImplicitAtlas.Full.XP
