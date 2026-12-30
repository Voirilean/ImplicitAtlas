import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TwoLimit
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bases

/-! Hausdorffness of the coarse moduli space from two-family properness
and a covering by versal charts. Neither compactness nor a metric is used. -/
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation

variable {g n : ℕ}

theorem isom_closed (hg : stableRange g n) (P Q : CurvePatch g n)
    (hp : WT.HolomorphicPatch P) (hq : WT.HolomorphicPatch Q) :
    IsClosed {x : P.B × Q.B | P.base x.1 = Q.base x.2} := by
  haveI : FirstCountableTopology P.B := firstCountable_of_charted (BaseModel g n) P.B
  haveI : FirstCountableTopology Q.B := firstCountable_of_charted (BaseModel g n) Q.B
  refine isClosed_of_closure_subset ?_
  rintro ⟨b,d⟩ hx
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp hx
  have hi : ∀ k, Nonempty (MarkedCurve.Iso (P.obj (z k).1).val (Q.obj (z k).2).val) :=
    fun k => markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq (markedRelation g n)
      (P.obj (z k).1) (Q.obj (z k).2)).mp (hz k))
  obtain ⟨_,e,_,_⟩ := limit_iso hg (P.toData hp) (Q.toData hq) b d
    (fun k => (z k).1) (fun k => (z k).2) ht.fst_nhds ht.snd_nhds (fun k => (hi k).some)
  exact (DMcoarsePoint_eq (markedRelation g n) (P.obj b) (Q.obj d)).mpr
    (markedIso_iff_nonemptyIso.mpr ⟨e⟩)

theorem coarse_t2 (hg : stableRange g n)
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base) :
    @T2Space _ (WT.dmTopology g n) := by
  letI := WT.dmTopology g n
  refine ⟨fun x y hne => ?_⟩
  obtain ⟨P,hp,b,rfl⟩ := hc x
  obtain ⟨Q,hq,d,rfl⟩ := hc y
  have hn := (isom_closed hg P Q hp.1 hq.1).isOpen_compl.mem_nhds
    (show (b,d) ∈ {z : P.B × Q.B | P.base z.1 = Q.base z.2}ᶜ from hne)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨S,hS,hoS,hb⟩ := mem_nhds_iff.mp hU
  obtain ⟨T,hT,hoT,hd⟩ := mem_nhds_iff.mp hV
  refine ⟨P.base '' S, Q.base '' T, versalBase_isOpenMap g n P hp _ hoS,
    versalBase_isOpenMap g n Q hq _ hoT, ⟨b,hb,rfl⟩, ⟨d,hd,rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨b',hb',rfl⟩ ⟨d',hd',he⟩
  exact hUV (show (b',d') ∈ U ×ˢ V from ⟨hS hb', hT hd'⟩) he.symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation
