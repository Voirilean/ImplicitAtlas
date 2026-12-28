import ImplicitAtlas.Specs.Full.EL.FloerGluingSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.Stabilization

/-!
# Compactly supported surjective stabilizations for Floer modelled data

Wraps `SameStage.exists_compactSupport_stabilization` to deliver
`Nonempty (FloerCompactStabilization m)` for every `m : FloerModelledDatum T p q k δ`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage

/-- Every `FloerModelledDatum` admits a compactly supported surjective stabilization
(Pardon §C.13.5, [FH93, Prop. 9]). -/
theorem compactStabilization {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) :
    Nonempty (FloerCompactStabilization m) := by
  obtain ⟨n, L, hsurj, hbasis⟩ :=
    exists_compactSupport_stabilization m.tgt m.op m.fredholm
  refine ⟨{
    n := n
    L := L
    surj := hsurj
    away := fun a => ?_
  }⟩
  have hmem : L a ∈ compactSupportTarget m.tgt := by
    have ha : a = ∑ i : Fin n, a i • (Pi.single i (1 : ℝ) : FamilyDet.Aux n) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [ha, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [LinearMap.map_smul]
      exact Submodule.smul_mem _ (a i) (hbasis i)
  exact hmem

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

end
