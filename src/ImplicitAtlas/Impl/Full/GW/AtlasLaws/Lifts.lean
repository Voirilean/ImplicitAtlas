import ImplicitAtlas.Impl.Full.GW.AtlasLaws.Free

/-!
The transversality axioms (vi)–(ix) of Pardon, Definition 3.1.1, for the Gromov–Witten
atlas (Theorem 9.2.10): regular points lift to regular points, the covering group of the added
labels acts freely there, the regular locus is open, and the added coordinates of the Kuranishi
map are locally a projection.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasLaws

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open scoped Manifold ContDiff

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]
  {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {Idx : Type} [DecidableEq Idx] {data : Idx → ThickeningDatum g n atlas J}
  {hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I)}
  {τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)}
  {h : ChartLaws data β hs τ} {hst : ForgetStableStatement data β}
  {hb : ForgetBijection hst} {hf : FootLaws data β hs h hst hb}
  {D : GraphMetrics X}

theorem isOpenEmbedding_swap {A B C T : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace T] {f : T → A × B}
    (hf : Topology.IsOpenEmbedding f) (χ : A ≃ₜ C) :
    Topology.IsOpenEmbedding (fun t => ((f t).2, χ (f t).1)) :=
  ((Homeomorph.prodComm A B).trans ((Homeomorph.refl B).prodCongr χ)).isOpenEmbedding.comp hf

theorem reg_open (hτ : ∀ I, Vertical.TopologyFor D (τ I))
    (hR : Vertical.RegularityPackage data β D) (c : ℤ) (hc : FirstChernNumber J β c)
    (I : Finset Idx) :
    @IsOpen _ ((gwCharts data β hs h).topology I) ((gwCharts data β hs h).reg I) := by
  have h1 := ((hR.2 c hc τ hτ).1 I).1
  have h2 : @Continuous _ _ ((gwCharts data β hs h).topology I) (τ I) (chartPt data β hs I) :=
    continuous_induced_dom
  exact @Continuous.isOpen_preimage _ _ ((gwCharts data β hs h).topology I) (τ I) _ h2 _ h1

theorem lifts (hτ : ∀ I, Vertical.TopologyFor D (τ I))
    (hR : Vertical.RegularityPackage data β D) (c : ℤ) (hc : FirstChernNumber J β c)
    (I K : Finset Idx) (hIK : I ⊆ K) (y : ChartSpace data β hs K)
    (x : ChartSpace data β hs I)
    (hfoot : GA.Foot (gwFootprints data β hs h hst hb hf) I K y x)
    (hx : x ∈ (gwCharts data β hs h).reg I) :
    y ∈ (gwCharts data β hs h).reg K ∧
      GA.LocalProjection (gwCharts data β hs h)
        (virtualDimension g n (Module.finrank ℝ V) c) I K y ∧
      ∀ γ : GA.Gamma (gwLabels data) K,
        GA.gammaRes (gwLabels data) hIK γ = GA.gammaOne (gwLabels data) I →
          (gwCharts data β hs h).act K γ y = y → γ = GA.gammaOne (gwLabels data) K := by
  obtain ⟨_, hz, he⟩ := (foot_iff I K y x).1 hfoot
  have hy : forget (hst I K hIK) (chartPt data β hs K y) hz
      ∈ Vertical.locus J β (FinFam data I) := by
    rw [show forget (hst I K hIK) (chartPt data β hs K y) hz = chartPt data β hs I x from he]
    exact hx
  obtain ⟨_, hP⟩ := (hR.2 c hc τ hτ).2 I K hIK
  obtain ⟨hmodel, hm, U, hUo, hU, Y, tY, e, hsub⟩ := hP (chartPt data β hs K y) hz hy
  have hreg : chartPt data β hs K y ∈ Vertical.locus J β (FinFam data K) := by
    rcases K.eq_empty_or_nonempty with rfl | hK
    · have hI : I = ∅ := Finset.subset_empty.1 hIK
      subst hI
      rw [forget_self] at hy
      exact hy
    · haveI : Nonempty ↥K := hK.coe_sort
      obtain ⟨b, hbx, S, _, hSreg, _⟩ := hmodel
      exact ⟨b, hbx, Vertical.Slice.regular_implies_vertical S _ hSreg (thickAut_trivial b)⟩
  refine ⟨hreg, Or.inl ?_, ?_⟩
  · have hdim : Module.finrank ℝ (Coeff (FinFam data I))
        = GA.dimE (gwLabels data) I := by
      haveI : ∀ i : ↥I, Module.Finite ℝ (FinFam data I i).E :=
        fun i => (data i.1).obstruction.finite_real
      rw [Module.finrank_pi_fintype]
      unfold GA.dimE
      rw [← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact finrank_euclideanSpace_fin.symm
    refine ⟨(virtualDimension g n (Module.finrank ℝ V) c
      + (Module.finrank ℝ (Coeff (FinFam data I)) : ℤ)).toNat, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg hm, hdim]
    obtain ⟨U', hU'o, hU'mem, -, f, φ, hfemb, hfπ⟩ := hsub
    letI := τ K
    let ψ : _ ≃ₗ[ℝ] GA.E (gwLabels data) (K \ I) :=
      φ.trans (LinearEquiv.piCongrRight fun a : ↥(K \ I) => (data a.val).obstruction.coords)
    let Ψ := ψ.toContinuousLinearEquiv
    have H0c : @Continuous _ _ ((gwCharts data β hs h).topology K) (τ K)
        (chartPt data β hs K) := continuous_induced_dom
    have H0s : @Continuous _ _ (τ K) ((gwCharts data β hs h).topology K)
        (chartPt data β hs K).symm := by
      refine continuous_induced_rng.2 ?_
      have hid : chartPt data β hs K ∘ (chartPt data β hs K).symm = id :=
        funext (chartPt data β hs K).apply_symm_apply
      rw [hid]
      exact continuous_id
    let H0 : (gwCharts data β hs h).space K ≃ₜ GWSpace data β K :=
      { toEquiv := chartPt data β hs K
        continuous_toFun := H0c
        continuous_invFun := H0s }
    let Wset : Set ((gwCharts data β hs h).space K) := H0 ⁻¹' (Subtype.val '' (e ⁻¹' U'))
    have hWo : IsOpen Wset :=
      (hUo.isOpenMap_subtype_val _ (hU'o.preimage e.continuous)).preimage H0.continuous
    have hyW : y ∈ Wset := ⟨⟨_, hU⟩, hU'mem, rfl⟩
    have hWU : ∀ w : ↥Wset, H0 w.val ∈ U := by
      rintro ⟨w, a, _, ha⟩
      show H0 w ∈ U
      rw [← ha]
      exact a.2
    let v : ↥Wset → ↥U := fun w => ⟨H0 w.val, hWU w⟩
    have hUval : Topology.IsOpenEmbedding (Subtype.val : ↥U → GWSpace data β K) :=
      hUo.isOpenEmbedding_subtypeVal
    have hWval : Topology.IsOpenEmbedding
        (Subtype.val : ↥Wset → (gwCharts data β hs h).space K) :=
      hWo.isOpenEmbedding_subtypeVal
    have hv : Topology.IsOpenEmbedding v :=
      (Topology.IsOpenEmbedding.of_comp_iff v hUval).1 (H0.isOpenEmbedding.comp hWval)
    have hWU' : ∀ w : ↥Wset, e (v w) ∈ U' := by
      rintro ⟨w, a, ha1, ha2⟩
      have hva : v ⟨w, a, ha1, ha2⟩ = a := Subtype.ext ha2.symm
      rw [hva]
      exact ha1
    let u : ↥Wset → ↥U' := fun w => ⟨e (v w), hWU' w⟩
    have hu : Topology.IsOpenEmbedding u :=
      (Topology.IsOpenEmbedding.of_comp_iff u hU'o.isOpenEmbedding_subtypeVal).1
        (e.isOpenEmbedding.comp hv)
    let G := fun w => ((f (u w)).2, Ψ (f (u w)).1)
    have hG : Topology.IsOpenEmbedding G :=
      isOpenEmbedding_swap (hfemb.comp hu) Ψ.toHomeomorph
    haveI : Nonempty ↥Wset := ⟨⟨y, hyW⟩⟩
    let P := (hWval.toPartialHomeomorph Subtype.val).symm.trans (hG.toPartialHomeomorph G)
    have hsrc : P.source = Wset := by
      simp [P, PartialHomeomorph.trans_source]
    have hPz : ∀ z (hzW : z ∈ Wset), P z = G ⟨z, hzW⟩ := by
      intro z hzW
      have h1 : (hWval.toPartialHomeomorph Subtype.val).symm z = ⟨z, hzW⟩ :=
        hWval.toPartialHomeomorph_left_inv Subtype.val (x := ⟨z, hzW⟩)
      show G ((hWval.toPartialHomeomorph Subtype.val).symm z) = _
      rw [h1]
    refine ⟨P, by rw [hsrc]; exact hyW, fun z hzP => ?_⟩
    rw [hsrc] at hzP
    refine ⟨?_, Set.not_mem_empty _⟩
    rw [hPz z hzP]
    show Ψ (f (u ⟨z, hzP⟩)).1 = GA.added (gwCharts data β hs h) I K z
    funext a
    have h3 := hfπ (u ⟨z, hzP⟩)
    change Vertical.sectionDiff data I K (e.symm (u ⟨z, hzP⟩).val).val
      = φ (f (u ⟨z, hzP⟩)).1 at h3
    have h4 : e.symm (u ⟨z, hzP⟩).val = v ⟨z, hzP⟩ := e.symm_apply_apply _
    rw [h4] at h3
    show (data a.val).obstruction.coords (φ (f (u ⟨z, hzP⟩)).1 a) = _
    rw [← h3]
    rfl
  · intro γ hγ hfix
    let γ' : ThickenedMap.Gamma (FinFam data K) := γ
    have hpt : γ' • chartPt data β hs K y = chartPt data β hs K y := by
      have h1 := congrArg (chartPt data β hs K) hfix
      change chartPt data β hs K ((chartPt data β hs K).symm
        (γ' • chartPt data β hs K y)) = _ at h1
      rwa [Equiv.apply_symm_apply] at h1
    exact free_of_regular hIK (hst I K hIK) _ hz hy γ'
      (fun k hk => congrFun hγ ⟨k.1, hk⟩) hpt

end ImplicitAtlas.Impl.Full.GW.AtlasLaws
