import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.StableSmooth
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.OrdinaryDrop
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Induction

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
variable {g n : ℕ}

theorem drop_in_family (h : stableRange g n) (Q : CurvePatch g (n+1))
    (hQ : WT.HolomorphicPatch Q) (c : Q.B) (hs : (Q.obj c).val.curve.nodes = ∅) :
    letI := pointedTopology g n
    ContinuousAt (forgetLast h ∘ Q.base) c := by
  letI := pointedTopology g n
  have ht := stable_smooth h (dropAux (n := n) (r := 1) (Q.obj c).val) hs
  obtain ⟨P,hP,U,f,u,ho,hc,hf,hu,he⟩ :=
    Move.drop_locally (n := n) (k := 1) rfl h (Q.toData hQ) c ht
  let s : Q.B → Q.T := Q.F.mark (Fin.last n)
  have hcont : Continuous s := (Q.toData hQ).sections (Fin.last n) |>.continuous
  have hx : Q.F.proj (s c) = c := Q.F.mark_section _ _
  have hm : Q.F.proj ⁻¹' U ∈ 𝓝 (s c) :=
    (ho.preimage Q.F.proj_continuous).mem_nhds (show Q.F.proj (s c) ∈ U by rw [hx];exact hc)
  have huc : ContinuousAt u (s c) := hu.continuousAt hm
  apply ((total_cont P hP.1).continuousAt.comp (huc.comp hcont.continuousAt)).congr
  filter_upwards [ho.mem_nhds hc] with b hb
  obtain ⟨i,hi⟩ := he b hb
  let st : Stabilization (n := n) (r := 1) (Q.obj b).val :=
    ⟨h,P.obj (f b),i.hom,Contraction.iso i⟩
  have hy : u (s b) = (P.realise (f b) (i.hom ((Q.obj b).val.mark (Fin.last n)))).val := by
    have hm' : (Q.realise b ((Q.obj b).val.mark (Fin.last n))).val = s b := Q.mark _ _
    rw [← hm']
    exact hi _
  change P.total (u (s b)) = forgetLast h (DMcoarsePoint _ (Q.obj b))
  rw [hy,total_realise,forgetLast_apply h _ st]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
