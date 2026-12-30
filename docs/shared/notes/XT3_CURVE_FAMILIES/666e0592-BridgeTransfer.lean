import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeLimit
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeRead
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeOld

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)


theorem through_node (h : stableRange g n) (P : CurvePatch g n)
    (hp : WT.HolomorphicPatch P) (b : P.B) (x : (P.obj b).val.curve.C)
    (hx : x ∈ (P.obj b).val.curve.nodes) :
    letI := WT.dmTopology g (n+1)
    ContinuousWithinAt ((forgetLast h).symm ∘ P.total) (ordinary P) (P.realise b x).val := by
  letI := WT.dmTopology g (n+1)
  obtain ⟨A,j,hρ,hx',hks⟩ := choose_old g n h (P.obj b) x hx
  obtain ⟨L⟩ := KSChart.classify g n h A.data A.b0 hks (P.toData hp) b A.iso0
  let z := (P.realise b x).val
  have hz : P.F.proj z = b := (P.realise b x).property
  have he : L.u z = (origin A j).val := by
    have ha : A.iso0.hom (origin A j) = x := (origin_node A j).trans hx'
    have ht : L.u (P.realise b (A.iso0.hom (origin A j))).val = (origin A j).val :=
      L.central (origin A j)
    rwa [ha] at ht
  have hn : P.F.proj ⁻¹' L.U ∈ 𝓝 z :=
    (L.isOpen.preimage P.F.proj_continuous).mem_nhds (by
      show P.F.proj z ∈ L.U
      rw [hz]
      exact L.mem)
  have hc : ContinuousAt L.u z := L.holTotal.continuousOn.continuousAt hn
  let l := 𝓝[ordinary P] z
  have hm : Filter.map L.u l ≤ 𝓝 (origin A j).val := by
    rw [← he]
    exact hc.continuousWithinAt
  have hev : ∀ᶠ t in l, (A.obj (A.proj (L.u t))).val.curve.nodes = ∅ ∧
      point A (L.u t) = P.total t := by
    filter_upwards [nhdsWithin_le_nhds hn,self_mem_nhdsWithin] with t ht ht'
    exact read A P hp b A.iso0 L t ht' ht
  have hl := limit A j h hρ (Filter.map L.u l) hm (eventually_map.mpr (hev.mono fun _ a => a.1))
  have ht : Tendsto (((forgetLast h).symm ∘ point A) ∘ L.u) l
      (𝓝 ((forgetLast h).symm (point A (origin A j).val))) := hl.comp (show Tendsto L.u l (Filter.map L.u l) from le_rfl)
  have hc' : point A (origin A j).val = P.total (P.realise b x).val := by
    rw [point_central,total_realise,hx',intoUniversal]
  rw [hc'] at ht
  exact ht.congr' (hev.mono fun _ a => congrArg (forgetLast h).symm a.2)


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

