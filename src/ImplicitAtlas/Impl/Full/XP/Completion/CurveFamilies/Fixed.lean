import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodalChart
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Basic

/-! Fixed type variant of the group action and patch construction.
Adapted from Node.Assembly.GroupAction 22–210 and Node.Assembly.Basic 28–111.
Only the one type under consideration requires a nodal classification.
Pardon 9.2.1(iv), Deligne–Mumford §1. -/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open Set TopologicalSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Fixed

/-- From the local classification at a nodal fibre, the automorphism group of the central fibre acts
holomorphically and equivariantly on an open neighbourhood of the centre. -/
theorem patchCore_of_univ_nodal :
    ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes.Nonempty →
    ∀ (F : CurveFamilyData g n) (b : F.B),
    (∀ x : F.B, KSInjective F x) →
    Nonempty (MarkedCurve.Iso (F.obj b).val A.val) →
    (∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes.Nonempty → KSInjective F b →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification F Q b c e) ∧
      ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L₁.U ∩ L₂.U ∧
        Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V)) →
    ∃ (V : Set F.B) (hV : IsOpen V) (_hVb : b ∈ V) (Pc : PatchCore g n),
      Pc.toCurveFamilyData = ImplicitAtlas.Full.DM.Impl.Deformation.restrictData F V hV ∧
      Nonempty (MarkedCurve.Iso (Pc.obj Pc.centre).val A.val) ∧
      (∀ α : MarkedCurve.Iso (Pc.obj Pc.centre).val (Pc.obj Pc.centre).val,
        ∃ γ : Pc.G, ∀ x : (Pc.obj Pc.centre).val.curve.C,
          γ • (Pc.realise Pc.centre x).val = (Pc.realise Pc.centre (α.hom x)).val) := by
  intro g n _ A hA F b hF hiso hUNIV
  classical
  have hbn : (F.obj b).val.curve.nodes.Nonempty := by
    obtain ⟨i⟩ := hiso
    obtain ⟨p, hp⟩ := hA
    exact ⟨i.symm.hom p, (i.symm.mem_nodes_iff p).2 hp⟩
  let G : Type := automorphismGroup (markedRelation g n) (F.obj b).val
  haveI : Finite G := (F.obj b).property
  have hlift : ∀ γ : G, ∃ e : MarkedCurve.Iso (F.obj b).val (F.obj b).val, e.hom = γ.val :=
    fun γ => iso_mem_iff.mp γ.property.1
  choose lft hlft using hlift
  let e : (γ : G) → MarkedCurve.Iso (F.obj b).val (F.obj b).val := fun γ => (lft γ).symm
  have he : ∀ (γ : G) x, (e γ).hom x = γ.val.symm x := by
    intro γ x
    show (lft γ).hom.symm x = _
    rw [hlft]
    rfl
  have huniv := fun γ : G => hUNIV F b hbn (hF b) F b (e γ)
  let L : (γ : G) → LocalClassification F F b b (e γ) := fun γ => Classical.choice (huniv γ).1
  -- the classifying maps act on the central fibre by `γ`
  have hcen : ∀ (γ : G) x,
      (L γ).u (F.realise b x).val = (F.realise b (γ.val x)).val := by
    intro γ x
    have h := (L γ).central (γ.val x)
    rwa [he, Equiv.symm_apply_apply] at h
  -- composition of two classifying maps
  let comp : (δ γ : G) → LocalClassification F F b b (e (δ * γ)) := fun δ γ =>
    { U := (L γ).U ∩ (L γ).f ⁻¹' (L δ).U
      isOpen := (L γ).holBase.continuousOn.isOpen_inter_preimage (L γ).isOpen (L δ).isOpen
      mem := ⟨(L γ).mem, by
        show (L γ).f b ∈ (L δ).U
        rw [(L γ).base_eq]
        exact (L δ).mem⟩
      f := (L δ).f ∘ (L γ).f
      u := (L δ).u ∘ (L γ).u
      base_eq := by
        show (L δ).f ((L γ).f b) = b
        rw [(L γ).base_eq, (L δ).base_eq]
      holBase := (L δ).holBase.comp ((L γ).holBase.mono inter_subset_left) (fun x hx => hx.2)
      holTotal := (L δ).holTotal.comp
        ((L γ).holTotal.mono (preimage_mono inter_subset_left)) (fun z hz => by
          show F.F.proj ((L γ).u z) ∈ (L δ).U
          rw [(L γ).over z hz.1]
          exact hz.2)
      over := fun z hz => by
        have h1 : F.F.proj ((L γ).u z) = (L γ).f (F.F.proj z) := (L γ).over z hz.1
        have h2 : (L γ).u z ∈ F.F.proj ⁻¹' (L δ).U := by
          show F.F.proj ((L γ).u z) ∈ (L δ).U
          rw [h1]
          exact hz.2
        show F.F.proj ((L δ).u ((L γ).u z)) = (L δ).f ((L γ).f (F.F.proj z))
        rw [(L δ).over _ h2, h1]
      fibre := fun a ha => by
        obtain ⟨i, hi⟩ := (L γ).fibre a ha.1
        obtain ⟨j, hj⟩ := (L δ).fibre ((L γ).f a) ha.2
        refine ⟨i.trans j, fun x => ?_⟩
        show (L δ).u ((L γ).u (F.realise a x).val) = _
        rw [hi, hj]
        rfl
      central := fun x => by
        show (L δ).u ((L γ).u (F.realise b ((e (δ * γ)).hom x)).val) = (F.realise b x).val
        rw [he, hcen, hcen]
        have h : δ.val (γ.val ((δ * γ).val.symm x)) = x :=
          Equiv.apply_symm_apply (δ * γ).val x
        rw [h] }
  -- the identity is a classifying map for the neutral element
  let idc : LocalClassification F F b b (e 1) :=
    { U := univ
      isOpen := isOpen_univ
      mem := mem_univ b
      f := id
      u := id
      base_eq := rfl
      holBase := contMDiffOn_id
      holTotal := contMDiffOn_id
      over := fun _ _ => rfl
      fibre := fun a _ => ⟨MarkedCurve.Iso.refl _, fun _ => rfl⟩
      central := fun x => by
        show (F.realise b ((e 1).hom x)).val = (F.realise b x).val
        rw [he]
        rfl }
  have hmul := fun δ γ : G => (huniv (δ * γ)).2 (L (δ * γ)) (comp δ γ)
  choose Vm hVmo hVmb hVmsub hVmf hVmu using hmul
  obtain ⟨V1, hV1o, hV1b, _, hV1f, hV1u⟩ := (huniv 1).2 (L 1) idc
  let W : Set F.B := (⋂ γ : G, (L γ).U) ∩ V1 ∩ ⋂ δ : G, ⋂ γ : G, Vm δ γ
  have hWo : IsOpen W :=
    ((isOpen_iInter_of_finite fun γ => (L γ).isOpen).inter hV1o).inter
      (isOpen_iInter_of_finite fun δ => isOpen_iInter_of_finite fun γ => hVmo δ γ)
  have hbW : b ∈ W := ⟨⟨mem_iInter.mpr fun γ => (L γ).mem, hV1b⟩,
    mem_iInter.mpr fun δ => mem_iInter.mpr fun γ => hVmb δ γ⟩
  have hWU : ∀ x ∈ W, ∀ γ : G, x ∈ (L γ).U := fun x hx γ => mem_iInter.mp hx.1.1 γ
  have hW1 : ∀ x ∈ W, x ∈ V1 := fun x hx => hx.1.2
  have hWm : ∀ x ∈ W, ∀ δ γ : G, x ∈ Vm δ γ := fun x hx δ γ =>
    mem_iInter.mp (mem_iInter.mp hx.2 δ) γ
  let V : Set F.B := W ∩ ⋂ γ : G, (W ∩ (L γ).f ⁻¹' W)
  have hV : IsOpen V :=
    hWo.inter (isOpen_iInter_of_finite fun γ =>
      ((L γ).holBase.continuousOn.mono fun x hx => hWU x hx γ).isOpen_inter_preimage hWo hWo)
  have hVW : ∀ x ∈ V, x ∈ W := fun x hx => hx.1
  have hVf : ∀ x ∈ V, ∀ γ : G, (L γ).f x ∈ W := fun x hx γ => (mem_iInter.mp hx.2 γ).2
  have hbV : b ∈ V := ⟨hbW, mem_iInter.mpr fun γ => ⟨hbW, by
    show (L γ).f b ∈ W
    rw [(L γ).base_eq]
    exact hbW⟩⟩
  have hfmul : ∀ (δ γ : G), ∀ x ∈ W, (L (δ * γ)).f x = (L δ).f ((L γ).f x) :=
    fun δ γ x hx => hVmf δ γ (hWm x hx δ γ)
  have humul : ∀ (δ γ : G) (z : F.T), F.F.proj z ∈ W → (L (δ * γ)).u z = (L δ).u ((L γ).u z) :=
    fun δ γ z hz => hVmu δ γ (hWm _ hz δ γ)
  have hinv : ∀ (δ : G), ∀ x ∈ V, (L δ).f x ∈ V := by
    intro δ x hx
    refine ⟨hVf x hx δ, mem_iInter.mpr fun γ => ⟨hVf x hx δ, ?_⟩⟩
    show (L γ).f ((L δ).f x) ∈ W
    rw [← hfmul γ δ x (hVW x hx)]
    exact hVf x hx (γ * δ)
  have hover : ∀ (γ : G) (z : F.T), F.F.proj z ∈ V → F.F.proj ((L γ).u z) = (L γ).f (F.F.proj z) :=
    fun γ z hz => (L γ).over z (hWU _ (hVW _ hz) γ)
  -- the restricted family and the action on it
  let Vo : Opens F.B := restrictBase F V hV
  let Wo : Opens F.T := restrictTotal F V hV
  let R : CurveFamilyData g n := restrictData F V hV
  let baseAct : MulAction G ↥Vo :=
    { smul := fun γ x => ⟨(L γ).f x.1, hinv γ x.1 x.2⟩
      one_smul := fun x => Subtype.ext (hV1f (hW1 _ (hVW _ x.2)))
      mul_smul := fun δ γ x => Subtype.ext (hfmul δ γ x.1 (hVW _ x.2)) }
  let totalAct : MulAction G ↥Wo :=
    { smul := fun γ z => ⟨(L γ).u z.1, by
        show F.F.proj ((L γ).u z.1) ∈ V
        rw [hover γ z.1 z.2]
        exact hinv γ _ z.2⟩
      one_smul := fun z => Subtype.ext (hV1u (hW1 _ (hVW _ z.2)))
      mul_smul := fun δ γ z => Subtype.ext (humul δ γ z.1 (hVW _ z.2)) }
  have hsubB : ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
      (Subtype.val : ↥Vo → F.B) :=
    contMDiff_subtype_val (U := Vo)
  have hsubT : ContMDiff 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω
      (Subtype.val : ↥Wo → F.T) :=
    contMDiff_subtype_val (U := Wo)
  have hfib : ∀ (γ : G) (x : ↥Vo), ∃ i : MarkedCurve.Iso (F.obj x.1).val
      (F.obj ((L γ).f x.1)).val,
      ∀ y, (L γ).u (F.realise x.1 y).val = (F.realise ((L γ).f x.1) (i.hom y)).val :=
    fun γ x => (L γ).fibre x.1 (hWU _ (hVW _ x.2) γ)
  choose iso hisoc using hfib
  letI : MulAction G ↥Vo := baseAct
  letI : MulAction G ↥Wo := totalAct
  let Pc : PatchCore g n :=
    { toCurveFamilyData := R
      centre := ⟨b, hbV⟩
      G := G
      baseAction := baseAct
      totalAction := totalAct
      actB := fun γ x =>
        (contMDiffWithinAt_opens_iff Vo (fun y : ↥Vo => γ • y) univ x).2
          (((L γ).holBase.comp_contMDiff hsubB (fun y => hWU _ (hVW _ y.2) γ)) x)
      actT := fun γ z =>
        (contMDiffWithinAt_opens_iff Wo (fun ζ : ↥Wo => γ • ζ) univ z).2
          (((L γ).holTotal.comp_contMDiff hsubT (fun ζ => hWU _ (hVW _ ζ.2) γ)) z)
      equivariant := fun γ z => Subtype.ext (hover γ z.1 z.2)
      fix_centre := fun γ => Subtype.ext (L γ).base_eq
      lift := fun γ x => iso γ x
      transport := fun γ x y => Subtype.ext (hisoc γ x y)
      faithful := fun γ h => by
        refine Subtype.ext (Equiv.ext fun y => ?_)
        have h1 : (L γ).u (F.realise b y).val = (F.realise b y).val :=
          congrArg Subtype.val (h y)
        rw [hcen] at h1
        exact (F.realise b).injective (Subtype.ext h1) }
  refine ⟨V, hV, hbV, Pc, rfl, hiso, ?_⟩
  intro α
  let γ : G := autToMarkedAut g n (F.obj b).val α
  refine ⟨γ, fun x => Subtype.ext (hcen γ x)⟩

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

/-- Deligne–Mumford: at a nodal stable curve, the Kodaira–Spencer injective family and the local
classification property assemble into a versal chart with its full finite automorphism group,
containing the given point. -/
theorem versalPatch_of_family :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes.Nonempty →
    (∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes.Nonempty → KSInjective F b →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification F Q b c e) ∧
      ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L₁.U ∩ L₂.U ∧
        Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V)) →
    ∃ P : CurvePatch g n, VersalPatch P ∧ DMcoarsePoint (markedRelation g n) A ∈ Set.range P.base :=
  by
    intro g n hg A hnodes hUNIV
    obtain ⟨F, b, hF, he⟩ := nodalKS g n hg A hnodes
    obtain ⟨V, hV, hbV, Pc, hPcData, hA, hcentral⟩ :=
      patchCore_of_univ_nodal g n hg A hnodes F b hF he hUNIV
    have hPc : ∀ x : Pc.toCurveFamilyData.B, KSInjective Pc.toCurveFamilyData x := by
      rw [hPcData]
      exact KSRestrict F hF V hV
    obtain ⟨W, hW, hbW, hinv, hfull⟩ :=
      Assembly.Fullness.full_near_centre_nodal g n hg Pc.toCurveFamilyData Pc.centre (hPc Pc.centre)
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
      apply Charts.Compat.Basic.versalPatch_of_classification g n P hP
      intro Q z c e
      by_cases hz : (Pc'.toPatchCore.toCurveFamilyData.obj z).val.curve.nodes = ∅
      · exact (Charts.Smooth.Universality.exists_unique_classification g n hg
          Pc'.toPatchCore.toCurveFamilyData z hz (hPc' z) Q c e).1
      · exact (hUNIV Pc'.toPatchCore.toCurveFamilyData z
          (Set.nonempty_iff_ne_empty.2 hz) (hPc' z) Q c e).1
    obtain ⟨eA⟩ := hA
    let e := ey.trans eA
    refine ⟨P, hVersal, ⟨y, ?_⟩⟩
    change DMcoarsePoint (markedRelation g n) (Pc'.obj y) = DMcoarsePoint (markedRelation g n) A
    exact (DMcoarsePoint_eq (markedRelation g n) (Pc'.obj y) A).2
      ⟨e.hom, Set.mem_range.mpr ⟨e, rfl⟩, e.hom_mark⟩

theorem cover {g n : ℕ} (hg : stableRange g n)
    (hn : ∀ (F : CurveFamilyData g n) (b : F.B),
      (F.obj b).val.curve.nodes.Nonempty → KSInjective F b →
      ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
        Nonempty (LocalClassification F Q b c e)) :
    ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ Set.range P.base := by
  intro x
  obtain ⟨B,rfl⟩ := Quotient.exists_rep x
  rcases Set.eq_empty_or_nonempty B.val.curve.nodes with hB|hB
  · exact Charts.Smooth.Basic.exists_versal_smooth g n hg B hB
  apply versalPatch_of_family g n hg B hB
  intro F b hN hK Q c e
  exact ⟨hn F b hN hK Q c e,
    Universality.Uniqueness.classification_germ_unique_nodal g n hg F b hN hK Q c e⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Fixed
