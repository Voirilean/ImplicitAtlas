import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Nodal
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodalChart
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Basic

/-! Preserve Kodaira--Spencer injectivity at the specified point.
Adapted from Charts.{Node,Smooth}.Assembly.Basic. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.KSChart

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

private theorem KSRestrict {g n : ℕ} (F : CurveFamilyData g n)
    (h : ∀ x : F.B, KSInjective F x) (U : Set F.B) (hU : IsOpen U) :
    ∀ x : (restrictData F U hU).B, KSInjective (restrictData F U hU) x :=
  fun x => restrict_KSInjective F U hU x (h x.1)

private theorem KSNodesRestrict {g n : ℕ} (F : CurveFamilyData g n)
    (h : ∀ x : F.B, KSInjective F x ∧ (F.obj x).val.curve.nodes = ∅)
    (U : Set F.B) (hU : IsOpen U) :
    ∀ x : (restrictData F U hU).B,
      KSInjective (restrictData F U hU) x ∧
      ((restrictData F U hU).obj x).val.curve.nodes = ∅ :=
  fun x => ⟨restrict_KSInjective F U hU x (h x.1).1, (h x.1).2⟩

theorem exists_chart (g n : ℕ) (hg : stableRange g n) (A : StableMarked g n) :
    ∃ (P : CurvePatch g n) (hp : VersalPatch P) (b : P.B),
      KSInjective (P.toData hp.1) b ∧ Nonempty (MarkedCurve.Iso (P.obj b).val A.val) := by
  rcases Set.eq_empty_or_nonempty A.val.curve.nodes with hnodes | hnodes
  · have hUNIV := Smooth.Universality.exists_unique_classification
    obtain ⟨F, b, hF, he⟩ := Smooth.KSFamily.exists_ksFamily g n hg A hnodes
    obtain ⟨V, hV, hbV, Pc, hPcData, hA, hcentral⟩ :=
      Smooth.Assembly.CompleteGroupAction.patchCore_of_univ_full_centre g n hg A hnodes F b hF he hUNIV
    have hPc : ∀ x : Pc.toCurveFamilyData.B,
        KSInjective Pc.toCurveFamilyData x ∧ (Pc.toCurveFamilyData.obj x).val.curve.nodes = ∅ := by
      rw [hPcData]
      exact KSNodesRestrict F hF V hV
    obtain ⟨W, hW, hbW, hinv, hfull⟩ :=
      Smooth.Assembly.Fullness.full_near_centre g n hg Pc.toCurveFamilyData Pc.centre hPc hUNIV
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
      apply Compat.Basic.versalPatch_of_classification g n P hP
      intro Q z c e
      exact (hUNIV g n hg Pc'.toPatchCore.toCurveFamilyData z (hPc' z).2 (hPc' z).1 Q c e).1
    obtain ⟨eA⟩ := hA
    let e := ey.trans eA
    exact ⟨P,hVersal,y,(hPc' y).1,⟨e⟩⟩
  · have hUNIV : ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
          (F.obj b).val.curve.nodes.Nonempty → KSInjective F b →
          ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
            Nonempty (LocalClassification F Q b c e) ∧
            ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L₁.U ∩ L₂.U ∧
              Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V) := by
      intro k m h F b hn hks Q c e
      exact ⟨Shrink.nodal k m h F b hn hks Q c e,
        Node.Universality.Uniqueness.classification_germ_unique_nodal k m h F b hn hks Q c e⟩
    obtain ⟨F, b, hF, he⟩ := nodalKS g n hg A hnodes
    obtain ⟨V, hV, hbV, Pc, hPcData, hA, hcentral⟩ :=
      Node.Assembly.GroupAction.patchCore_of_univ_nodal g n hg A hnodes F b hF he hUNIV
    have hPc : ∀ x : Pc.toCurveFamilyData.B, KSInjective Pc.toCurveFamilyData x := by
      rw [hPcData]
      exact KSRestrict F hF V hV
    obtain ⟨W, hW, hbW, hinv, hfull⟩ :=
      Node.Assembly.Fullness.full_near_centre_nodal g n hg Pc.toCurveFamilyData Pc.centre (hPc Pc.centre)
        Pc.G Pc.actB Pc.actT Pc.equivariant Pc.fix_centre Pc.lift Pc.transport Pc.faithful hcentral
    obtain ⟨Pc', hPc'Data, hPc'G, y, ⟨ey⟩⟩ :=
      fullPatchCore_of_full_on_open g n Pc W hW hbW hinv hfull
    have hPc' : ∀ x : Pc'.toPatchCore.toCurveFamilyData.B,
        KSInjective Pc'.toPatchCore.toCurveFamilyData x := by
      rw [hPc'Data]
      exact KSRestrict Pc.toCurveFamilyData hPc W hW
    let P : CurvePatch g n := curvePatchFromFull Pc'
    have hP : WT.HolomorphicPatch P := holomorphicFromFull Pc'
    have hVersal : VersalPatch P := by
      apply Compat.Basic.versalPatch_of_classification g n P hP
      intro Q z c e
      by_cases hz : (Pc'.toPatchCore.toCurveFamilyData.obj z).val.curve.nodes = ∅
      · exact (Smooth.Universality.exists_unique_classification g n hg
          Pc'.toPatchCore.toCurveFamilyData z hz (hPc' z) Q c e).1
      · exact (hUNIV g n hg Pc'.toPatchCore.toCurveFamilyData z
          (Set.nonempty_iff_ne_empty.2 hz) (hPc' z) Q c e).1
    obtain ⟨eA⟩ := hA
    let e := ey.trans eA
    exact ⟨P,hVersal,y,hPc' y,⟨e⟩⟩

theorem classify (g n : ℕ) (hg : stableRange g n)
    (F : CurveFamilyData g n) (b : F.B) (hks : KSInjective F b)
    (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val) :
    Nonempty (LocalClassification F Q b c e) := by
  rcases Set.eq_empty_or_nonempty (F.obj b).val.curve.nodes with hn | hn
  · exact (Smooth.Universality.exists_unique_classification g n hg F b hn hks Q c e).1
  exact Shrink.nodal g n hg F b hn hks Q c e

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.KSChart
