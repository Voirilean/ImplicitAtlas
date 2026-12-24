import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

/-!
# The classifying map of a chart is injective near the centre

Deligne–Mumford 1969 §1, Proposition (1.5).  If the classifying map identifies points arbitrarily
close to the centre, then a fixed element `δ` of the finite group of the chart does so.  It fixes
the centre, it acts as the identity on the central fibre because the projection is open, and hence
`δ = 1` by the uniqueness in the fullness of the chart.
-/

noncomputable section
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Injective.Basic

theorem f_injective_near_c (g n : ℕ)
    (P : ImplicitAtlas.Full.DM.CurveFamilyData g n) (Q : ImplicitAtlas.Full.DM.CurvePatch g n)
    (hQ : ImplicitAtlas.Full.WT.HolomorphicPatch Q) (b : P.B) (c : Q.B)
    (e : ImplicitAtlas.Full.GW.MarkedCurve.Iso (P.obj b).val (Q.obj c).val)
    (L : ImplicitAtlas.Full.DM.LocalClassification P (Q.toData hQ) b c e) :
    ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L.U ∧ Set.InjOn L.f V := by
  haveI := Q.geom.base_hausdorff
  haveI := P.geom.total_hausdorff
  let Bad : Q.G → Set Q.B → Prop := fun δ V => ∃ a ∈ V, δ • a ∈ V ∧ δ • a ≠ a ∧
    ∀ w : Q.T, Q.F.proj w = a → L.u (δ • w) = L.u w
  have key : ∀ V : Set Q.B, V ⊆ L.U → ¬ Set.InjOn L.f V → ∃ δ, Bad δ V := by
    intro V hVU hV
    simp only [Set.InjOn, not_forall] at hV
    obtain ⟨a₁, ha₁, a₂, ha₂, hf, hne⟩ := hV
    obtain ⟨i₁, hi₁⟩ : ∃ i : ImplicitAtlas.Full.GW.MarkedCurve.Iso (Q.obj a₁).val
        (P.obj (L.f a₁)).val,
        ∀ x, L.u (Q.realise a₁ x).val = (P.realise (L.f a₁) (i.hom x)).val :=
      L.fibre a₁ (hVU ha₁)
    have h₂ : ∃ i : ImplicitAtlas.Full.GW.MarkedCurve.Iso (Q.obj a₂).val (P.obj (L.f a₁)).val,
        ∀ x, L.u (Q.realise a₂ x).val = (P.realise (L.f a₁) (i.hom x)).val := by
      rw [hf]
      exact L.fibre a₂ (hVU ha₂)
    obtain ⟨i₂, hi₂⟩ := h₂
    obtain ⟨δ, ⟨hδ, hδx⟩, -⟩ := Q.full a₁ a₂ (i₁.trans i₂.symm)
    refine ⟨δ, a₁, ha₁, by rw [hδ]; exact ha₂, by rw [hδ]; exact Ne.symm hne,
      fun w hw => ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, (Q.realise a₁ x).val = w :=
      ⟨(Q.realise a₁).symm ⟨w, hw⟩, by rw [Homeomorph.apply_symm_apply]⟩
    rw [← hx, hδx, hi₂, hi₁]
    exact congrArg (fun y => (P.realise (L.f a₁) y).val) (i₂.hom.apply_symm_apply (i₁.hom x))
  by_contra hcon
  have hbad : ∀ V : Set Q.B, IsOpen V → c ∈ V → ∃ δ, Bad δ (V ∩ L.U) := by
    intro V hV hcV
    exact key _ Set.inter_subset_right fun hinj =>
      hcon ⟨V ∩ L.U, hV.inter L.isOpen, ⟨hcV, L.mem⟩, Set.inter_subset_right, hinj⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Q.G, ∀ V : Set Q.B, IsOpen V → c ∈ V → Bad δ V := by
    by_contra h
    have h' : ∀ δ : Q.G, ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ ¬Bad δ V := by
      intro δ
      by_contra h''
      exact h ⟨δ, fun V hV hcV => by_contra fun hb => h'' ⟨V, hV, hcV, hb⟩⟩
    choose V hV hcV hnb using h'
    obtain ⟨δ, a, ha, hδa, hne, hu⟩ := hbad (⋂ δ, V δ) (isOpen_iInter_of_finite hV)
      (Set.mem_iInter.mpr hcV)
    exact hnb δ ⟨a, Set.mem_iInter.mp ha.1 δ, Set.mem_iInter.mp hδa.1 δ, hne, hu⟩
  have hfix : δ • c = c := by
    by_contra hne
    obtain ⟨W₁, W₂, hW₁, hW₂, h1, h2, hd⟩ := t2_separation hne
    have hcont : Continuous (fun a : Q.B => δ • a) := (Q.actB δ).continuous
    obtain ⟨a, ha, hδa, -, -⟩ := hδ (W₂ ∩ (fun a => δ • a) ⁻¹' W₁)
      (hW₂.inter (hW₁.preimage hcont)) ⟨h2, h1⟩
    exact Set.disjoint_left.mp hd ha.2 hδa.1
  have hopen : IsOpenMap Q.F.proj :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic.proj_isOpenMap
      g n (Q.toData hQ)
  have hUo : IsOpen (Q.F.proj ⁻¹' L.U) := L.isOpen.preimage Q.F.proj_continuous
  have hu : ContinuousOn L.u (Q.F.proj ⁻¹' L.U) := L.holTotal.continuousOn
  have hinv : ∀ z : Q.T, Q.F.proj z = c → L.u (δ • z) = L.u z := by
    intro z hz
    by_contra hne
    have hT : Continuous (fun w : Q.T => δ • w) := (Q.actT δ).continuous
    have hzU : z ∈ Q.F.proj ⁻¹' L.U := by
      rw [Set.mem_preimage, hz]
      exact L.mem
    have hδzU : δ • z ∈ Q.F.proj ⁻¹' L.U := by
      rw [Set.mem_preimage, Q.equivariant, hz, hfix]
      exact L.mem
    have h1 : ContinuousAt L.u z := hu.continuousAt (hUo.mem_nhds hzU)
    have h2 : ContinuousAt (fun w : Q.T => L.u (δ • w)) z :=
      ContinuousAt.comp (g := L.u) (hu.continuousAt (hUo.mem_nhds hδzU)) hT.continuousAt
    have hN : (fun w : Q.T => (L.u (δ • w), L.u w)) ⁻¹' (Set.diagonal P.T)ᶜ ∈ 𝓝 z :=
      (h2.prod h1).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)
    obtain ⟨W, hWsub, hWo, hcW⟩ := mem_nhds_iff.mp (hopen.image_mem_nhds hN)
    rw [hz] at hcW
    obtain ⟨a, ha, -, -, hau⟩ := hδ W hWo hcW
    obtain ⟨w, hw, hwa⟩ := hWsub ha
    exact hw (hau w hwa)
  have hid : ∀ x, δ • (Q.realise c x).val = (Q.realise c x).val := by
    intro x
    obtain ⟨i, hi⟩ : ∃ i : ImplicitAtlas.Full.GW.MarkedCurve.Iso (Q.obj c).val
        (P.obj (L.f c)).val,
        ∀ x, L.u (Q.realise c x).val = (P.realise (L.f c) (i.hom x)).val :=
      L.fibre c L.mem
    have hz : Q.F.proj (Q.realise c x).val = c := (Q.realise c x).property
    have hδz : Q.F.proj (δ • (Q.realise c x).val) = c := by
      rw [Q.equivariant, hz, hfix]
    obtain ⟨y, hy⟩ : ∃ y, (Q.realise c y).val = δ • (Q.realise c x).val :=
      ⟨(Q.realise c).symm ⟨_, hδz⟩, by rw [Homeomorph.apply_symm_apply]⟩
    have h := hinv _ hz
    rw [← hy, hi, hi] at h
    have hxy : y = x := i.hom.injective ((P.realise (L.f c)).injective (Subtype.ext h))
    rw [← hy, hxy]
  have h1 : δ = 1 := by
    refine (Q.full c c (ImplicitAtlas.Full.GW.MarkedCurve.Iso.refl _)).unique
      ⟨hfix, fun x => hid x⟩ ?_
    exact ⟨one_smul _ _, fun x => one_smul _ _⟩
  obtain ⟨a, -, -, hne, -⟩ := hδ Set.univ isOpen_univ trivial
  exact hne (by rw [h1, one_smul])

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Injective.Basic
