import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore

/-!
# The group action construction with its central fullness witness

Pardon, arXiv:1309.2370v6, Definition 9.2.1(iv); Deligne–Mumford 1969, §1, Lemmas (1.3), (1.4).

Every element `γ` of the finite automorphism group of the central fibre is classified by a local
holomorphic map `(f_γ, u_γ)` of the family to itself.  Uniqueness of germs of classifying maps
gives `f_1 = id` and `f_{δγ} = f_δ ∘ f_γ` (and the same for `u`) on one open set `W` around the
centre, and the points of `W` all of whose translates lie in `W` form an invariant open set.
This reuses the accepted construction of GroupAction.Basic, retaining explicitly the
central fullness witness needed by Fullness.full_near_centre. The group is the actual
automorphism group of the selected central fibre, and the same action is used throughout.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open Set TopologicalSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.CompleteGroupAction

/-- From the local classification of the family, the automorphism group of the central fibre acts
holomorphically and equivariantly on an open neighbourhood of the centre. -/
theorem patchCore_of_univ_full_centre :
    ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
    ∀ (F : CurveFamilyData g n) (b : F.B),
    (∀ x : F.B, KSInjective F x ∧ (F.obj x).val.curve.nodes = ∅) →
    Nonempty (MarkedCurve.Iso (F.obj b).val A.val) →
    (∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification F Q b c e) ∧
      ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L₁.U ∩ L₂.U ∧
        Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V)) →
    ∃ (V : Set F.B) (hV : IsOpen V) (hVb : b ∈ V) (Pc : PatchCore g n),
      Pc.toCurveFamilyData = ImplicitAtlas.Full.DM.Impl.Deformation.restrictData F V hV ∧
      Nonempty (MarkedCurve.Iso (Pc.obj Pc.centre).val A.val) ∧
      (∀ α : MarkedCurve.Iso (Pc.obj Pc.centre).val (Pc.obj Pc.centre).val,
        ∃ γ : Pc.G, ∀ x : (Pc.obj Pc.centre).val.curve.C,
          γ • (Pc.realise Pc.centre x).val = (Pc.realise Pc.centre (α.hom x)).val) := by
  intro g n hg A _ F b hF hiso hUNIV
  classical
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
  have huniv := fun γ : G => hUNIV g n hg F b (hF b).2 (hF b).1 F b (e γ)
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

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.CompleteGroupAction

