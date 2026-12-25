import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.CompleteGroupAction
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.Fullness.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly

private def curvePatchFromFull {g n : ℕ} (Pc : FullPatchCore g n) : CurvePatch g n :=
  let C := Pc.toPatchCore
  let F := C.toCurveFamilyData
  { B := F.B
    T := F.T
    F := F.F
    geom := F.geom
    hol := F.hol
    proper := F.proper
    sections := F.sections
    obj := F.obj
    realise := F.realise
    mark := F.mark
    norm := F.norm
    descent := F.descent
    G := C.G
    grp := C.grp
    fin := C.fin
    baseAction := C.baseAction
    totalAction := C.totalAction
    actB := C.actB
    actT := C.actT
    equivariant := C.equivariant
    lift := C.lift
    transport := C.transport
    full := Pc.full }

private theorem holomorphicFromFull {g n : ℕ} (Pc : FullPatchCore g n) :
    WT.HolomorphicPatch (curvePatchFromFull Pc) :=
  Pc.toPatchCore.toCurveFamilyData.holNorm

private theorem KSNodesRestrict {g n : ℕ} (F : CurveFamilyData g n)
    (h : ∀ x : F.B, KSInjective F x ∧ (F.obj x).val.curve.nodes = ∅)
    (U : Set F.B) (hU : IsOpen U) :
    ∀ x : (restrictData F U hU).B,
      KSInjective (restrictData F U hU) x ∧
      ((restrictData F U hU).obj x).val.curve.nodes = ∅ :=
  fun x => ⟨restrict_KSInjective F U hU x (h x.1).1, (h x.1).2⟩

/-- Deligne–Mumford: assemble the same restricted universal family, with its
    full finite automorphism group, into a versal chart containing the given point. -/
theorem versalPatch_of_family :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
    (∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
    ∃ (F : CurveFamilyData g n) (b : F.B),
      (∀ x : F.B, KSInjective F x ∧ (F.obj x).val.curve.nodes = ∅) ∧
      Nonempty (MarkedCurve.Iso (F.obj b).val A.val)) →
    (∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification F Q b c e) ∧
      ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L₁.U ∩ L₂.U ∧
        Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V)) →
    ∃ P : CurvePatch g n, VersalPatch P ∧ DMcoarsePoint (markedRelation g n) A ∈ Set.range P.base :=
  by
    intro g n hg A hnodes hKSFAM hUNIV
    obtain ⟨F, b, hF, he⟩ := hKSFAM g n hg A hnodes
    obtain ⟨V, hV, hbV, Pc, hPcData, hA, hcentral⟩ :=
      CompleteGroupAction.patchCore_of_univ_full_centre g n hg A hnodes F b hF he hUNIV
    have hPc : ∀ x : Pc.toCurveFamilyData.B,
        KSInjective Pc.toCurveFamilyData x ∧ (Pc.toCurveFamilyData.obj x).val.curve.nodes = ∅ := by
      rw [hPcData]
      exact KSNodesRestrict F hF V hV
    obtain ⟨W, hW, hbW, hinv, hfull⟩ :=
      Fullness.full_near_centre g n hg Pc.toCurveFamilyData Pc.centre hPc hUNIV
        Pc.G Pc.actB Pc.actT Pc.equivariant Pc.fix_centre Pc.lift Pc.transport Pc.faithful hcentral
    obtain ⟨Pc', hPc'Data, hPc'G, y, ⟨ey⟩⟩ :=
      fullPatchCore_of_full_on_open g n Pc W hW hbW hinv hfull
    have hPc' : ∀ x : Pc'.toPatchCore.toCurveFamilyData.B,
        KSInjective Pc'.toPatchCore.toCurveFamilyData x ∧
        (Pc'.toPatchCore.toCurveFamilyData.obj x).val.curve.nodes = ∅ := by
      rw [hPc'Data]
      exact KSNodesRestrict Pc.toCurveFamilyData hPc W hW
    let P : CurvePatch g n := curvePatchFromFull Pc'
    have hP : WT.HolomorphicPatch P := holomorphicFromFull Pc'
    have hVersal : VersalPatch P := by
      apply ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Basic.versalPatch_of_classification g n P hP
      intro Q z c e
      exact (hUNIV g n hg Pc'.toPatchCore.toCurveFamilyData z (hPc' z).2 (hPc' z).1 Q c e).1
    obtain ⟨eA⟩ := hA
    let e := ey.trans eA
    refine ⟨P, hVersal, ⟨y, ?_⟩⟩
    change DMcoarsePoint (markedRelation g n) (Pc'.obj y) = DMcoarsePoint (markedRelation g n) A
    exact (DMcoarsePoint_eq (markedRelation g n) (Pc'.obj y) A).2
      ⟨e.hom, Set.mem_range.mpr ⟨e, rfl⟩, e.hom_mark⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly
