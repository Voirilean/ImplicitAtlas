import ImplicitAtlas.Specs.Full.GW.SmoothOrientStages
import ImplicitAtlas.Specs.Full.GW.SmoothOrientChartStages
import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachStages
import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachSolStages
import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreStages
import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreOpStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Dim.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT.BanachIFT
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.InvDomain.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.OpenWitness
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.PullbackDiffeo
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.VarySmoothOne

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART: Witness Charts at Smooth Regular Points

Proves `ImplicitAtlas.Full.GW.SmoothOrient.ChartExistence` (Pardon arXiv:1309.2370v6,
Appendix B.13) by transparently assembling the Banach slice (`Triv`, `Op.Geom`, `Op.Pde`,
`Op.Tuple`, `Nhds`, `Fred`, `Readout`, `Dim`), applying the Banach implicit function theorem
(`banach_ift`), shrinking to an open neighborhood where smoothness, divisor transversality,
auxiliary incidence, and derivative injectivity hold at every point (`OpenWitness`), and
upgrading the continuous injection to a `PartialHomeomorph` via invariance of domain (`InvDomain`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachSolStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.OpenWitness

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Main

private lemma banachExtends_mono {g k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : CurvePatch g k} {B₁ B₂ : Set E} (hsub : B₁ ⊆ B₂)
    {b : E → P.B} {U G : E × P.T → X} {N : Set (E × P.T)}
    (h : BanachExtends (V := V) P B₂ b U G N) :
    BanachExtends (V := V) P B₁ b U G N :=
  ⟨h.1, h.2.1, fun q hqN hqB hproj => h.2.2 q hqN (hsub hqB) hproj⟩

private lemma continuousOn_subtype_of_top_eq {α β : Type*} [TopologicalSpace α]
    {p : β → Prop} {τ₁ : TopologicalSpace β} {τ₂ : TopologicalSpace (Subtype p)}
    (h : τ₂ = @instTopologicalSpaceSubtype β p τ₁)
    {s : Set α} {f : α → Subtype p}
    (hf : @ContinuousOn α β _ τ₁ (fun a => (f a).val) s) :
    @ContinuousOn α (Subtype p) _ τ₂ f s := by
  subst h
  letI : TopologicalSpace β := τ₁
  exact continuousOn_iff_continuous_restrict.mpr
    ((continuousOn_iff_continuous_restrict.mp hf).subtype_mk _)

private lemma mem_nhds_subtype_of_top_eq {β : Type*}
    {p : β → Prop} {τ₁ : TopologicalSpace β} {τ₂ : TopologicalSpace (Subtype p)}
    (h : τ₂ = @instTopologicalSpaceSubtype β p τ₁)
    {x : Subtype p} {U : Set β} {S : Set (Subtype p)}
    (hU : U ∈ @nhds β τ₁ x.val)
    (hsub : Subtype.val ⁻¹' U ⊆ S) :
    S ∈ @nhds (Subtype p) τ₂ x := by
  subst h
  letI : TopologicalSpace β := τ₁
  exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hU) hsub

private lemma realise_eq_cast {g n ℓ : ℕ} {P : CurvePatch g (n + ℓ)} {b₁ b₂ : P.B}
    (hb : b₁ = b₂) {C : MarkedCurve g n}
    (e : MarkedCurve.Iso C (dropAux (P.obj b₁).val)) (q : C.curve.C) :
    (P.realise b₁ (e.hom q)).val = (P.realise b₂ ((hb ▸ e).hom q)).val := by
  subst hb
  rfl

private def assembleOperator {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}
    (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom)
    (tuple : SmoothBanachOpTuple setup triv geom pde) :
    SmoothBanachOperator setup triv := by
  let hB_sub : tuple.B ⊆ geom.B_geom := tuple.B_sub.trans pde.B_pde_sub
  let F : ParamSpace setup → setup.M.Y × (Fin setup.S.stab.ℓ → Fin 2 → ℝ) :=
    fun w => (pde.F_pde w, geom.F_inc w)
  have hDiff1 : DifferentiableAt ℝ pde.F_pde 0 :=
    (pde.contDiffOn_F_pde.differentiableOn (by simp)).differentiableAt
      (pde.isOpen_B_pde.mem_nhds pde.zero_mem_B_pde)
  have hDiff2 : DifferentiableAt ℝ geom.F_inc 0 :=
    (geom.contDiffOn_F_inc.differentiableOn (by simp)).differentiableAt
      (geom.isOpen_B_geom.mem_nhds geom.zero_mem_B_geom)
  have hF_deriv : fderiv ℝ F 0 = (fderiv ℝ pde.F_pde 0).prod (fderiv ℝ geom.F_inc 0) :=
    (hDiff1.hasFDerivAt.prod hDiff2.hasFDerivAt).fderiv
  exact
    { B := tuple.B
      isOpen_B := tuple.isOpen_B
      zero_mem_B := tuple.zero_mem_B
      F := F
      F_zero := Prod.ext pde.F_pde_zero geom.F_inc_zero
      contDiffOn_F :=
        (pde.contDiffOn_F_pde.mono tuple.B_sub).prod (geom.contDiffOn_F_inc.mono hB_sub)
      F_vert_pde := fun u e => by
        rw [hF_deriv]
        exact pde.F_pde_vert u e
      F_vert_inc_indep := fun u e => by
        rw [hF_deriv]
        exact geom.F_inc_vert_indep u e
      F_vert_inc_ker := fun u => by
        rw [hF_deriv]
        exact geom.F_inc_vert_ker u
      F_vert_inc_surj := by
        simpa [hF_deriv] using geom.F_inc_vert_surj
      b := geom.b
      κ := geom.κ
      U := geom.U
      contMDiffOn_b := geom.contMDiffOn_b.mono hB_sub
      contDiffOn_κ := fun φ => (geom.contDiffOn_κ φ).mono hB_sub
      smooth_zero := geom.smooth_zero
      mark_zero := geom.mark_zero
      extends_on := fun w hw q hq => by
        rcases geom.extends_on w (hB_sub hw) q hq with ⟨N, G, hmem, hExt⟩
        exact ⟨N, G, hmem, banachExtends_mono hB_sub hExt⟩
      deriv_inj_zero := fun δ _ hb hκ hG =>
        geom.deriv_inj_zero_geom δ hb hκ (fun q hq N G hmem hExt =>
          hG q hq N G hmem (banachExtends_mono hB_sub hExt))
      toTuple := tuple.toTuple
      toTuple_zero := tuple.toTuple_zero
      toTuple_base := tuple.toTuple_base
      toTuple_param := tuple.toTuple_param
      toTuple_map := tuple.toTuple_map
      toTuple_moduli_iff := tuple.toTuple_moduli_iff
      toTuple_continuousOn := tuple.toTuple_continuousOn
      toTuple_injOn := tuple.toTuple_injOn }

set_option maxHeartbeats 800000 in
theorem proved : ImplicitAtlas.Full.GW.SmoothOrient.ChartExistence := by
  classical
  intro V X _ _ _ _ W atlas J β D g n hD hHol Idx _ data
  intro hChart hInc hGluing c hc τ hTop hT2 A
  dsimp only [ImplicitAtlas.Full.GW.SmoothOrient.AtRegular]
  intro hOpen hLoc hEucl x hx
  letI := τ A
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  let m : ℕ :=
    (virtualDimension g n (Module.finrank ℝ V) c +
      (Module.finrank ℝ (Coeff (FinFam data A)) : ℤ)).toNat
  -- Step 1: Build `setup : SmoothSliceSetup x`.
  obtain ⟨a, ha_class, S, hS_asm, hS_reg, hS_comp⟩ := (hLoc x.val x.property).1
  obtain ⟨a', ha'_class, ha'_smooth⟩ := id hx
  have ha_smooth : a.val.domain.curve.nodes = ∅ := by
    have hab : a.classOf = a'.classOf := ha_class.trans ha'_class.symm
    obtain ⟨e⟩ := Quotient.exact (s := thickenedSetoid J β (FinFam data A)) hab
    ext pt
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hpt
    have hpt' : e.hom.hom pt ∈ a'.val.domain.curve.nodes := (e.hom.mem_nodes_iff pt).mpr hpt
    rw [ha'_smooth] at hpt'
    exact hpt'
  have hhol_P : CurvePatchHolomorphic S.P := by
    obtain ⟨xP, hxP⟩ := S.fromAtlas
    rw [hxP]
    exact hHol g (n + S.stab.ℓ) S.stab.range_ok xP
  obtain ⟨k, p, M, ch, hMoving, hSurj⟩ := id hS_reg
  have hvert_surj : Function.Surjective (fun v : {w : M.U × M.E // ∀ i,
      M.ξ w.1 (S.stab.y i) ∈ S.stab.D.tangent (a.val.u (S.stab.y i))} =>
        fderiv ℝ ch.F ch.center v.val) := by
    intro y
    obtain ⟨v, hv⟩ := hSurj (y, 0)
    exact ⟨v, congrArg Prod.fst hv⟩
  let setup : SmoothSliceSetup x :=
    { τ := τ A
      τ_sub := rfl
      locus_nhds := hOpen.mem_nhds x.property
      a := a
      a_class := ha_class
      a_smooth := ha_smooth
      S := S
      S_assembled := hS_asm
      S_regular := hS_reg
      S_comp := hS_comp
      hol_P := hhol_P
      k := k
      p := p
      M := M
      ch := ch
      moving := hMoving
      vert_surj := hvert_surj }
  letI : IsManifold 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.B :=
    isManifold_real_of_complex
  letI : IsManifold 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.T :=
    isManifold_real_of_complex
  -- Step 2: Transparently assemble `triv`, `geom`, `pde`, `tuple`, `op`, `core`.
  obtain ⟨triv⟩ :=
    Banach.Sol.Core.Triv.Main.proved
      W atlas J β D g n hD hHol Idx data hChart hInc hGluing c hc τ hTop hT2 A hOpen hLoc hEucl
      x hx setup
  obtain ⟨geom⟩ :=
    Banach.Sol.Core.Op.Geom.Main.proved
      W atlas J β D g n hD hHol Idx data hChart hInc hGluing c hc τ hTop hT2 A hOpen hLoc hEucl
      x hx setup triv
  obtain ⟨pde⟩ :=
    Banach.Sol.Core.Op.Pde.Main.proved
      W atlas J β D g n hD hHol Idx data hChart hInc hGluing c hc τ hTop hT2 A hOpen hLoc hEucl
      x hx setup triv geom
  obtain ⟨tuple⟩ :=
    Banach.Sol.Core.Op.Tuple.Main.proved
      W atlas J β D g n hD hHol Idx data hChart hInc hGluing c hc τ hTop hT2 A hOpen hLoc hEucl
      x hx setup triv geom pde
  let op : SmoothBanachOperator setup triv := assembleOperator geom pde tuple
  have hNhds :=
    Banach.Sol.Core.Nhds.Main.proved
      W atlas J β D g n hD hHol Idx data hChart hInc hGluing c hc τ hTop hT2 A hOpen hLoc hEucl
      x hx setup triv op
  let core : SmoothBanachCore x :=
    { τ := setup.τ
      τ_sub := setup.τ_sub
      locus_nhds := setup.locus_nhds
      a := setup.a
      a_class := setup.a_class
      a_smooth := setup.a_smooth
      S := setup.S
      S_assembled := setup.S_assembled
      S_regular := setup.S_regular
      S_comp := setup.S_comp
      hol_P := setup.hol_P
      k := setup.k
      p := setup.p
      M := setup.M
      ch := setup.ch
      moving := setup.moving
      vert_surj := setup.vert_surj
      B := op.B
      isOpen_B := op.isOpen_B
      zero_mem_B := op.zero_mem_B
      F := op.F
      F_zero := op.F_zero
      contDiffOn_F := op.contDiffOn_F
      F_vert_pde := op.F_vert_pde
      F_vert_inc_indep := op.F_vert_inc_indep
      F_vert_inc_ker := op.F_vert_inc_ker
      F_vert_inc_surj := op.F_vert_inc_surj
      b := op.b
      κ := op.κ
      U := op.U
      contMDiffOn_b := op.contMDiffOn_b
      contDiffOn_κ := op.contDiffOn_κ
      smooth_zero := op.smooth_zero
      mark_zero := op.mark_zero
      extends_on := op.extends_on
      deriv_inj_zero := op.deriv_inj_zero
      toTuple := op.toTuple
      toTuple_zero := op.toTuple_zero
      toTuple_base := op.toTuple_base
      toTuple_param := op.toTuple_param
      toTuple_map := op.toTuple_map
      toTuple_moduli_iff := op.toTuple_moduli_iff
      toTuple_continuousOn := op.toTuple_continuousOn
      toTuple_injOn := op.toTuple_injOn
      toTuple_nhds := hNhds }
  -- Step 3: Fredholm surjectivity and finite-dimensional kernel.
  obtain ⟨hsurj, hfin⟩ :=
    Banach.Sol.Fred.Main.proved
      W atlas J β D g n hD hHol Idx data hChart hInc hGluing c hc τ hTop hT2 A hOpen hLoc hEucl
      x hx core
  -- Step 4: Transparently build `B'`, `readout`, and `s : BanachSlicePre x`.
  let E := ParamSpace setup
  let H := setup.M.Y × (Fin setup.S.stab.ℓ → Fin 2 → ℝ)
  rcases core.S_comp with ⟨h₀, U_sol, V', hU_open, hV'_open, hc_mem, f, hf0, hf_same⟩
  rcases mem_nhds_iff.mp core.locus_nhds with ⟨W_loc, hW_sub, hW_open, hx_W⟩
  let U₀_sub : Set ↥U_sol := f ⁻¹' ((Subtype.val : ↥V' → ThickenedMapSpace J β (FinFam data A)) ⁻¹' W_loc)
  have hU₀_sub_open : IsOpen U₀_sub :=
    (hW_open.preimage continuous_subtype_val).preimage f.continuous
  let U₀ : Set core.S.Solutions := Subtype.val '' U₀_sub
  have hU₀_open : IsOpen U₀ := hU_open.isOpenMap_subtype_val U₀_sub hU₀_sub_open
  have hU₀_subset : U₀ ⊆ U_sol := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hc_U₀ : (⟨core.S.center, h₀⟩ : core.S.Solutions) ∈ U₀ := by
    refine ⟨⟨⟨core.S.center, h₀⟩, hc_mem⟩, ?_, rfl⟩
    change (f ⟨⟨core.S.center, h₀⟩, hc_mem⟩).val ∈ W_loc
    simpa [hf0] using hx_W
  rcases isOpen_induced_iff.mp hU₀_open with ⟨G_tup, hGtup_open, hGtup_eq⟩
  let Z : Set E := {w ∈ core.B | core.F w = 0}
  have hcont_Z : Continuous (fun w : ↥Z => core.toTuple w.1) :=
    continuousOn_iff_continuous_restrict.mp core.toTuple_continuousOn
  have hpre_open : IsOpen ((fun w : ↥Z => core.toTuple w.1) ⁻¹' G_tup) :=
    hGtup_open.preimage hcont_Z
  rcases isOpen_induced_iff.mp hpre_open with ⟨O_E, hOE_open, hOE_eq⟩
  let B' : Set E := core.B ∩ O_E
  have hB'_open : IsOpen B' := core.isOpen_B.inter hOE_open
  have hB'_sub : B' ⊆ core.B := Set.inter_subset_left
  have hB'_geom : B' ⊆ geom.B_geom := hB'_sub.trans (tuple.B_sub.trans pde.B_pde_sub)
  have h0_Z : (0 : E) ∈ Z := ⟨core.zero_mem_B, core.F_zero⟩
  have h0_B' : (0 : E) ∈ B' := by
    refine ⟨core.zero_mem_B, ?_⟩
    have hmem : (⟨0, h0_Z⟩ : ↥Z) ∈ (Subtype.val : ↥Z → E) ⁻¹' O_E := by
      rw [hOE_eq]
      change core.toTuple 0 ∈ G_tup
      rw [core.toTuple_zero]
      have : (⟨core.S.center, h₀⟩ : core.S.Solutions) ∈
          (Subtype.val : core.S.Solutions → AN.GWTuple core.S.input) ⁻¹' G_tup := by
        rw [hGtup_eq]
        exact hc_U₀
      exact this
    exact hmem
  have hB'_to_U₀ : ∀ (w : E) (hwB' : w ∈ B') (hwF : core.F w = 0),
      (⟨core.toTuple w, (core.toTuple_moduli_iff w (hB'_sub hwB')).mpr hwF⟩ : core.S.Solutions) ∈ U₀ := by
    intro w hwB' hwF
    have hwZ : w ∈ Z := ⟨hwB'.1, hwF⟩
    have hmem : (⟨w, hwZ⟩ : ↥Z) ∈ (Subtype.val : ↥Z → E) ⁻¹' O_E := hwB'.2
    rw [hOE_eq] at hmem
    have : (⟨core.toTuple w, (core.toTuple_moduli_iff w hwB'.1).mpr hwF⟩ : core.S.Solutions) ∈
        (Subtype.val : core.S.Solutions → AN.GWTuple core.S.input) ⁻¹' G_tup := hmem
    rwa [hGtup_eq] at this
  have hU₀_to_W : ∀ (t : core.S.Solutions) (ht : t ∈ U₀),
      (f ⟨t, hU₀_subset ht⟩).val ∈ W_loc := by
    intro t ht
    rcases ht with ⟨z, hz, hzt⟩
    have hzeq : z = ⟨t, hU₀_subset ⟨z, hz, hzt⟩⟩ := Subtype.ext hzt
    simpa [hzeq] using hz
  let readout : E → ↥(locus J β (FinFam data A)) := fun w =>
    if hw : w ∈ B' ∧ core.F w = 0 then
      let t : core.S.Solutions := ⟨core.toTuple w, (core.toTuple_moduli_iff w hw.1.1).mpr hw.2⟩
      let ht : t ∈ U₀ := hB'_to_U₀ w hw.1 hw.2
      ⟨(f ⟨t, hU₀_subset ht⟩).val, hW_sub (hU₀_to_W t ht)⟩
    else x
  have hreadout_val : ∀ w (hwB' : w ∈ B') (hwF : core.F w = 0),
      (readout w).val =
        (f ⟨⟨core.toTuple w, (core.toTuple_moduli_iff w hwB'.1).mpr hwF⟩,
          hU₀_subset (hB'_to_U₀ w hwB' hwF)⟩).val := by
    intro w hwB' hwF
    dsimp only [readout]
    rw [dif_pos ⟨hwB', hwF⟩]
  have hreadout_zero : readout 0 = x := by
    apply Subtype.ext
    rw [hreadout_val 0 h0_B' core.F_zero]
    have hteq :
        (⟨⟨core.toTuple 0, (core.toTuple_moduli_iff 0 h0_B'.1).mpr core.F_zero⟩,
          hU₀_subset (hB'_to_U₀ 0 h0_B' core.F_zero)⟩ : ↥U_sol) =
        ⟨⟨core.S.center, h₀⟩, hc_mem⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      exact core.toTuple_zero
    rw [hteq, hf0]
  have hcont_readout : ContinuousOn readout {w ∈ B' | core.F w = 0} := by
    refine continuousOn_subtype_of_top_eq core.τ_sub ?_
    rw [continuousOn_iff_continuous_restrict]
    let Z' : Set E := {w ∈ B' | core.F w = 0}
    have hZ'_sub : Z' ⊆ Z := fun w hw => ⟨hB'_sub hw.1, hw.2⟩
    have hcont_tup : Continuous (fun w : ↥Z' => core.toTuple w.1) :=
      (continuousOn_iff_continuous_restrict.mp (core.toTuple_continuousOn.mono hZ'_sub))
    have hcont_sol : Continuous (fun w : ↥Z' =>
        (⟨core.toTuple w.1, (core.toTuple_moduli_iff w.1 w.2.1.1).mpr w.2.2⟩ : core.S.Solutions)) :=
      hcont_tup.subtype_mk _
    have hcont_U : Continuous (fun w : ↥Z' =>
        (⟨⟨core.toTuple w.1, (core.toTuple_moduli_iff w.1 w.2.1.1).mpr w.2.2⟩,
          hU₀_subset (hB'_to_U₀ w.1 w.2.1 w.2.2)⟩ : ↥U_sol)) :=
      hcont_sol.subtype_mk _
    have hcont_f : Continuous (fun w : ↥Z' =>
        (f ⟨⟨core.toTuple w.1, (core.toTuple_moduli_iff w.1 w.2.1.1).mpr w.2.2⟩,
          hU₀_subset (hB'_to_U₀ w.1 w.2.1 w.2.2)⟩).val) :=
      continuous_subtype_val.comp (f.continuous.comp hcont_U)
    refine hcont_f.congr fun w => ?_
    exact (hreadout_val w.1 w.2.1 w.2.2).symm
  have hinj_readout : Set.InjOn readout {w ∈ B' | core.F w = 0} := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hval : (readout w₁).val = (readout w₂).val := congrArg Subtype.val heq
    rw [hreadout_val w₁ hw₁.1 hw₁.2, hreadout_val w₂ hw₂.1 hw₂.2] at hval
    have hf_eq :
        f ⟨⟨core.toTuple w₁, (core.toTuple_moduli_iff w₁ hw₁.1.1).mpr hw₁.2⟩,
          hU₀_subset (hB'_to_U₀ w₁ hw₁.1 hw₁.2)⟩ =
        f ⟨⟨core.toTuple w₂, (core.toTuple_moduli_iff w₂ hw₂.1.1).mpr hw₂.2⟩,
          hU₀_subset (hB'_to_U₀ w₂ hw₂.1 hw₂.2)⟩ := Subtype.ext hval
    have hz_eq := f.injective hf_eq
    have ht_eq : core.toTuple w₁ = core.toTuple w₂ :=
      congrArg (fun z : ↥U_sol => z.1.1) hz_eq
    exact core.toTuple_injOn ⟨hw₁.1.1, hw₁.2⟩ ⟨hw₂.1.1, hw₂.2⟩ ht_eq
  have hnhds_readout : ∀ U ∈ 𝓝 (0 : E),
      readout '' (U ∩ {w ∈ B' | core.F w = 0}) ∈ 𝓝 x := by
    intro U hU
    have hW : U ∩ B' ∈ 𝓝 (0 : E) := Filter.inter_mem hU (hB'_open.mem_nhds h0_B')
    have hT : {t : core.S.Solutions | ∃ w ∈ (U ∩ B') ∩ Z, core.toTuple w = t.val} ∈
        𝓝 (⟨core.S.center, h₀⟩ : core.S.Solutions) := core.toTuple_nhds h₀ (U ∩ B') hW
    have hTU₀ : {t : core.S.Solutions | ∃ w ∈ (U ∩ B') ∩ Z, core.toTuple w = t.val} ∩ U₀ ∈
        𝓝 (⟨core.S.center, h₀⟩ : core.S.Solutions) :=
      Filter.inter_mem hT (hU₀_open.mem_nhds hc_U₀)
    let T₀ : Set ↥U_sol :=
      (Subtype.val : ↥U_sol → core.S.Solutions) ⁻¹'
        ({t : core.S.Solutions | ∃ w ∈ (U ∩ B') ∩ Z, core.toTuple w = t.val} ∩ U₀)
    have hT₀_nhds : T₀ ∈ 𝓝 (⟨⟨core.S.center, h₀⟩, hc_mem⟩ : ↥U_sol) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hTU₀
    have hfT₀_nhds : f '' T₀ ∈ 𝓝 (f ⟨⟨core.S.center, h₀⟩, hc_mem⟩) :=
      f.isOpenMap.image_mem_nhds hT₀_nhds
    have hV_nhds : (Subtype.val : ↥V' → ThickenedMapSpace J β (FinFam data A)) '' (f '' T₀) ∈ 𝓝 x.val := by
      have h := hV'_open.isOpenMap_subtype_val.image_mem_nhds hfT₀_nhds
      simpa [hf0] using h
    refine mem_nhds_subtype_of_top_eq core.τ_sub hV_nhds ?_
    rintro y ⟨_, ⟨z, hzT₀, rfl⟩, hyz⟩
    rcases hzT₀.1 with ⟨w, ⟨⟨hwU, hwB'⟩, _, hwF⟩, hwt⟩
    refine ⟨w, ⟨hwU, hwB', hwF⟩, ?_⟩
    apply Subtype.ext
    rw [hreadout_val w hwB' hwF, ← hyz]
    have hzeq :
        (⟨⟨core.toTuple w, (core.toTuple_moduli_iff w hwB'.1).mpr hwF⟩,
          hU₀_subset (hB'_to_U₀ w hwB' hwF)⟩ : ↥U_sol) = z := by
      apply Subtype.ext
      apply Subtype.ext
      exact hwt
    rw [hzeq]
  have hrep_of_zero : ∀ w ∈ B', core.F w = 0 →
      ∃ (r : StableThickened J β (FinFam data A))
        (h : MarkedCurve.Iso r.val.domain (dropAux (setup.S.P.obj (geom.b w)).val)),
        r.classOf = (readout w).val ∧ r.val.param = geom.κ w ∧
        ∀ q, r.val.u q = geom.U (w, (setup.S.P.realise (geom.b w) (h.hom q)).val) := by
    intro w hwB' hwF
    let t : core.S.Solutions := ⟨core.toTuple w, (core.toTuple_moduli_iff w hwB'.1).mpr hwF⟩
    let ht : t ∈ U₀ := hB'_to_U₀ w hwB' hwF
    have hsame := hf_same ⟨t, hU₀_subset ht⟩
    rcases hsame with ⟨r, hr_class, e, hr_param, hr_u, _, _⟩
    have hbase : t.val.base = geom.b w := core.toTuple_base w hwB'.1
    have hparam : core.S.coeff t.val.param = geom.κ w := core.toTuple_param w hwB'.1
    let he' : MarkedCurve.Iso r.val.domain (dropAux (setup.S.P.obj (geom.b w)).val) :=
      hbase ▸ e
    refine ⟨r, he', ?_, ?_, ?_⟩
    · rw [hreadout_val w hwB' hwF]
      exact hr_class
    · exact hr_param.symm.trans hparam
    · intro q
      have huq := (hr_u q).symm
      have hmap := core.toTuple_map w hwB'.1 (setup.S.P.realise t.val.base (e.hom q))
      have hrel := realise_eq_cast hbase e q
      rw [huq, hmap, hrel]
      rfl
  let sPre : BanachSlicePre x :=
    { E := E
      H := H
      B := B'
      isOpen_B := hB'_open
      zero_mem_B := h0_B'
      F := core.F
      F_zero := core.F_zero
      contDiffOn_F := core.contDiffOn_F.mono hB'_sub
      surj_fderiv := hsurj
      finDim_ker := hfin
      ℓ := setup.S.stab.ℓ
      P := setup.S.P
      Div := setup.S.stab.D
      hol_P := setup.hol_P
      b := geom.b
      κ := geom.κ
      U := geom.U
      contMDiffOn_b := core.contMDiffOn_b.mono hB'_sub
      contDiffOn_κ := fun φ => (core.contDiffOn_κ φ).mono hB'_sub
      readout := readout
      readout_zero := hreadout_zero
      continuousOn_readout := hcont_readout
      injOn_readout := hinj_readout
      nhds_readout := hnhds_readout
      rep_of_zero := hrep_of_zero
      smooth_zero := core.smooth_zero
      mark_zero := core.mark_zero
      extends_on := fun w hwB' q hq => by
        obtain ⟨N, G, hmem, hext⟩ := core.extends_on w (hB'_sub hwB') q hq
        exact ⟨N, G, hmem, banachExtends_mono hB'_sub hext⟩
      deriv_inj_zero := fun δ hF hb hκ hG =>
        core.deriv_inj_zero δ hF hb hκ fun q hq N G hmem hext =>
          hG q hq N G hmem (banachExtends_mono hB'_sub hext) }
  -- Step 5: Kernel dimension equals `m`, then apply Banach IFT.
  have hdim : Module.finrank ℝ (LinearMap.ker (fderiv ℝ core.F 0)) = m :=
    Banach.Dim.Main.proved
      W atlas J β D g n hD hHol Idx data hChart hInc hGluing c hc τ hTop hT2 A hOpen hLoc hEucl
      x hx sPre
  obtain ⟨D_ift⟩ := banach_ift hB'_open h0_B' core.F_zero (core.contDiffOn_F.mono hB'_sub)
    hsurj hfin hdim
  -- Step 6: Build `fd : FibreDiffeo`, `B_u`, and all open sets for every-point witnesses.
  letI : T2Space X := W.hausdorff
  obtain ⟨fd⟩ := buildFibreDiffeo setup triv triv.smooth_π_N
  obtain ⟨R₁, hR₁_open, h0R₁, _, hvary⟩ :=
    exists_vary_contMDiffOn_one setup.M setup.ch.toCoordinates
  let B_u : Set (ParamSpace setup) := triv.Ω_B ×ˢ R₁ ×ˢ Set.univ
  have hBu_open : IsOpen B_u := triv.isOpen_Ω_B.prod (hR₁_open.prod isOpen_univ)
  have h0_Bu : (0 : ParamSpace setup) ∈ B_u := ⟨triv.zero_mem_Ω_B, h0R₁, mem_univ _⟩
  have hU_sm : ContMDiffOn (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
      𝓘(ℝ, V) 1 geom.U (B_u ×ˢ triv.W_T) := by
    have hU_eq : geom.U = fun p =>
        vary setup.ch.toCoordinates p.1.2.1 (setup.a.val.domain.curve.ν (triv.π_N p.2)) := by
      funext p; exact geom.U_def p.1 p.2
    rw [hU_eq]
    exact contMDiffOn_U setup triv hvary (B := B_u) (fun w hw => hw.2.1)
  obtain ⟨O_inj, hOinj_open, h0_Oinj, hOinj_sub, hγ_inj⟩ := exists_open_gamma_deriv_inj D_ift
  obtain ⟨Ω_d, hΩd_open, h0_Ωd, _, hb0_inj⟩ := exists_open_b0_deriv_inj setup triv
  obtain ⟨U_tr, hUtr_open, h0_Utr, hUtr_R₁, hbdry, htrans⟩ :=
    exists_open_transverse_vary setup hR₁_open h0R₁ hvary
  obtain ⟨O_exp, U_exp, hOexp_open, hexp_c1, hUexp_open, h0_Uexp, hmem_Oexp, hexp_inj⟩ :=
    exists_open_exp_deriv_inj setup
  -- Open neighborhood `B_mk ∋ 0` where all `n` original markings avoid `Div.carrier`.
  let B_base : Set (ParamSpace setup) := B_u ∩ geom.B_geom ∩ (fd.Ω₀ ×ˢ Set.univ ×ˢ Set.univ)
  have hBbase_open : IsOpen B_base :=
    (hBu_open.inter geom.isOpen_B_geom).inter (fd.isOpen_Ω₀.prod (isOpen_univ.prod isOpen_univ))
  have h0_Bbase : (0 : ParamSpace setup) ∈ B_base :=
    ⟨⟨h0_Bu, geom.zero_mem_B_geom⟩, ⟨fd.zero_mem_Ω₀, mem_univ _, mem_univ _⟩⟩
  have hmark_open : ∀ i : Fin n,
      ∃ B_i : Set (ParamSpace setup), IsOpen B_i ∧ (0 : ParamSpace setup) ∈ B_i ∧
        ∀ w ∈ B_i, geom.U (w, setup.S.P.F.mark (Fin.castAdd setup.S.stab.ℓ i) (geom.b w)) ∉
          setup.S.stab.D.carrier := by
    intro i
    let gi : ParamSpace setup → X := fun w =>
      geom.U (w, setup.S.P.F.mark (Fin.castAdd setup.S.stab.ℓ i) (geom.b w))
    have hgi_cont : ContinuousOn gi B_base := by
      have hpair : ContinuousOn
          (fun w : ParamSpace setup =>
            (w, setup.S.P.F.mark (Fin.castAdd setup.S.stab.ℓ i) (geom.b w))) B_base :=
        continuousOn_id.prod
          ((setup.S.P.sections (Fin.castAdd setup.S.stab.ℓ i)).continuous.comp_continuousOn
            (geom.contMDiffOn_b.continuousOn.mono (fun _ hw => hw.1.2)))
      refine hU_sm.continuousOn.comp hpair fun w hw => ⟨hw.1.1, ?_⟩
      have hb_VB : geom.b w ∈ fd.V_B := by
        rw [geom.b_def w]
        exact fd.b₀_maps hw.2.1
      have hproj : setup.S.P.F.proj (setup.S.P.F.mark (Fin.castAdd setup.S.stab.ℓ i) (geom.b w)) =
          geom.b w := by
        rw [← setup.S.P.mark (geom.b w) (Fin.castAdd setup.S.stab.ℓ i)]
        exact (setup.S.P.realise (geom.b w)
          ((setup.S.P.obj (geom.b w)).val.mark (Fin.castAdd setup.S.stab.ℓ i))).property
      exact (fd.fibre_smooth (geom.b w) hb_VB _ hproj).2
    have hgi0 : gi 0 ∉ setup.S.stab.D.carrier := by
      rcases geom.smooth_zero with ⟨r₀, h₀_iso, _, _, htr₀, _, hru₀⟩
      intro hmem
      have hmk : (setup.S.P.realise (geom.b 0) (h₀_iso.hom (r₀.val.domain.mark i))).val =
          setup.S.P.F.mark (Fin.castAdd setup.S.stab.ℓ i) (geom.b 0) := by
        rw [h₀_iso.hom_mark i]
        exact setup.S.P.mark (geom.b 0) (Fin.castAdd setup.S.stab.ℓ i)
      have hmem' : r₀.val.u (r₀.val.domain.mark i) ∈ setup.S.stab.D.carrier := by
        rw [hru₀ (r₀.val.domain.mark i), hmk]
        exact hmem
      exact (htr₀.2.2 (r₀.val.domain.mark i) hmem').1 (Or.inr ⟨i, rfl⟩)
    refine ⟨B_base ∩ gi ⁻¹' setup.S.stab.D.carrierᶜ,
      hgi_cont.isOpen_inter_preimage hBbase_open setup.S.stab.D.compact.isClosed.isOpen_compl,
      ⟨h0_Bbase, hgi0⟩, fun _ hw => hw.2⟩
  choose B_mk_i hBmki_open h0_Bmki hBmki_prop using hmark_open
  let B_mk : Set (ParamSpace setup) := ⋂ i : Fin n, B_mk_i i
  have hBmk_open : IsOpen B_mk := isOpen_iInter_of_finite hBmki_open
  have h0_Bmk : (0 : ParamSpace setup) ∈ B_mk := mem_iInter.mpr h0_Bmki
  let B_good : Set (ParamSpace setup) :=
    ((fd.Ω₀ ∩ Ω_d) ×ˢ (U_tr ∩ U_exp) ×ˢ Set.univ) ∩ B_mk
  have hBgood_open : IsOpen B_good :=
    ((fd.isOpen_Ω₀.inter hΩd_open).prod ((hUtr_open.inter hUexp_open).prod isOpen_univ)).inter
      hBmk_open
  have h0_Bgood : (0 : ParamSpace setup) ∈ B_good :=
    ⟨⟨⟨fd.zero_mem_Ω₀, h0_Ωd⟩, ⟨h0_Utr, h0_Uexp⟩, mem_univ _⟩, h0_Bmk⟩
  have hBgood_Bu : B_good ⊆ B_u := fun w hw =>
    ⟨fd.Ω₀_sub hw.1.1.1, hUtr_R₁ hw.1.2.1.1, mem_univ _⟩
  -- Step 7: Shrink parameter domain `O' ⊆ D_ift.O` and apply `InvDomain`.
  let O' : Set (SmoothOrient.Par m) := O_inj ∩ D_ift.γ ⁻¹' B_good
  have hO'_open : IsOpen O' :=
    (D_ift.contDiffOn_γ.continuousOn.mono hOinj_sub).isOpen_inter_preimage hOinj_open hBgood_open
  have h0_O' : (0 : SmoothOrient.Par m) ∈ O' := ⟨h0_Oinj, by simpa [D_ift.γ_zero] using h0_Bgood⟩
  have hO'_sub : O' ⊆ D_ift.O := fun _ hv => hOinj_sub hv.1
  let ψ : SmoothOrient.Par m → ↥(locus J β (FinFam data A)) := fun v => readout (D_ift.γ v)
  have hψ0 : ψ 0 = x := by simp [ψ, D_ift.γ_zero, hreadout_zero]
  have hψ_cont : ContinuousOn ψ O' :=
    hcont_readout.comp (D_ift.contDiffOn_γ.continuousOn.mono hO'_sub)
      fun v hv => ⟨D_ift.γ_mem v (hO'_sub hv), D_ift.F_γ v (hO'_sub hv)⟩
  have hψ_inj : Set.InjOn ψ O' := fun v₁ hv₁ v₂ hv₂ heq =>
    D_ift.injOn_γ (hO'_sub hv₁) (hO'_sub hv₂)
      (hinj_readout ⟨D_ift.γ_mem v₁ (hO'_sub hv₁), D_ift.F_γ v₁ (hO'_sub hv₁)⟩
        ⟨D_ift.γ_mem v₂ (hO'_sub hv₂), D_ift.F_γ v₂ (hO'_sub hv₂)⟩ heq)
  obtain ⟨e, hx_src, he_sub, he_symm⟩ :=
    InvDomain.Main.proved
      W atlas J β D g n hD hHol Idx data hChart hInc hGluing c hc τ hTop hT2 A hOpen hLoc hEucl
      x O' ψ hO'_open h0_O' hψ0 hψ_cont hψ_inj
  -- Step 8: Verify `z ∈ smoothPart` and `SmoothAt e z` for every `z ∈ e.source`.
  refine ⟨e, e.source, e.open_source, hx_src, fun z hz => ?_⟩
  have hez_O' : e z ∈ O' := he_sub (e.map_source hz)
  have hez_O : e z ∈ D_ift.O := hO'_sub hez_O'
  have hγ_B' : D_ift.γ (e z) ∈ B' := D_ift.γ_mem (e z) hez_O
  have hγ_F : core.F (D_ift.γ (e z)) = 0 := D_ift.F_γ (e z) hez_O
  have hγ_good : D_ift.γ (e z) ∈ B_good := hez_O'.2
  -- Representative at `z` shows `z ∈ smoothPart`.
  have hz_smoothPart : z ∈ smoothPart J β (FinFam data A) := by
    obtain ⟨r, h_iso, hr_class, _, _⟩ := hrep_of_zero (D_ift.γ (e z)) hγ_B' hγ_F
    have hb_VB : geom.b (D_ift.γ (e z)) ∈ fd.V_B := by
      rw [geom.b_def]
      exact fd.b₀_maps hγ_good.1.1.1
    have hnodes : r.val.domain.curve.nodes = ∅ :=
      nodes_empty_of_fibreDiffeo setup triv fd hb_VB r h_iso
    refine ⟨r, ?_, hnodes⟩
    rw [hr_class]
    have h1 : e.symm (e z) = readout (D_ift.γ (e z)) := he_symm (e z) (e.map_source hz)
    rw [← h1, e.left_inv hz]
  refine ⟨hz_smoothPart, hz, setup.S.stab.ℓ, setup.S.P, setup.S.stab.D, e.target,
    fun v => geom.b (D_ift.γ v), fun v => geom.κ (D_ift.γ v),
    fun q => geom.U (D_ift.γ q.1, q.2),
    setup.hol_P, e.open_target, e.map_source hz, subset_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ContMDiffOn` for `b ∘ γ` on `e.target`.
    exact (geom.contMDiffOn_b.mono hB'_geom).comp
      (D_ift.contDiffOn_γ.contMDiffOn.mono (he_sub.trans hO'_sub))
      (fun v hv => D_ift.γ_mem v (hO'_sub (he_sub hv)))
  · -- `ContDiffOn` for `φ ∘ κ ∘ γ` on `e.target`.
    intro φ
    exact ((geom.contDiffOn_κ φ).mono hB'_geom).comp (D_ift.contDiffOn_γ.mono (he_sub.trans hO'_sub))
      (fun v hv => D_ift.γ_mem v (hO'_sub (he_sub hv)))
  · -- Every `v ∈ e.target` has a smooth, transverse representative.
    intro v hv
    have hv_O' : v ∈ O' := he_sub hv
    have hv_O : v ∈ D_ift.O := hO'_sub hv_O'
    have hw_B' : D_ift.γ v ∈ B' := D_ift.γ_mem v hv_O
    have hw_F : core.F (D_ift.γ v) = 0 := D_ift.F_γ v hv_O
    have hw_good : D_ift.γ v ∈ B_good := hv_O'.2
    obtain ⟨r, h_iso, hr_class, hr_param, hr_u⟩ := hrep_of_zero (D_ift.γ v) hw_B' hw_F
    have hb_VB : geom.b (D_ift.γ v) ∈ fd.V_B := by
      rw [geom.b_def]
      exact fd.b₀_maps hw_good.1.1.1
    have hnodes : r.val.domain.curve.nodes = ∅ :=
      nodes_empty_of_fibreDiffeo setup triv fd hb_VB r h_iso
    have htr : TransverseToDivisor setup.S.stab.D r.val.domain r.val.u :=
      transverse_of_fibreDiffeo setup triv geom fd (hB'_geom hw_B') hw_good.1.1.1 r h_iso hr_u
        r.val.smooth (hbdry _ hw_good.1.2.1.1)
        (fun i => hBmki_prop i _ (mem_iInter.mp hw_good.2 i))
        (htrans _ hw_good.1.2.1.1)
    refine ⟨r, h_iso, ?_, hnodes, htr, hr_param, hr_u⟩
    rw [hr_class, he_symm v hv]
  · -- Auxiliary markings land in `Div.interior` via `geom.F_inc_eq_zero_iff`.
    intro v hv j
    have hv_O : v ∈ D_ift.O := hO'_sub (he_sub hv)
    have hw_B' : D_ift.γ v ∈ B' := D_ift.γ_mem v hv_O
    have hw_Finc : geom.F_inc (D_ift.γ v) = 0 := congrArg Prod.snd (D_ift.F_γ v hv_O)
    exact (geom.F_inc_eq_zero_iff (D_ift.γ v) (hB'_geom hw_B')).mp hw_Finc j
  · -- Local `C¹` extension `Extends` on `e.target ×ˢ triv.W_T`.
    intro p hp
    have hb_VB : geom.b (D_ift.γ (e z)) ∈ fd.V_B := by
      rw [geom.b_def]
      exact fd.b₀_maps hγ_good.1.1.1
    have hp_WT : p ∈ triv.W_T := (fd.fibre_smooth _ hb_VB p hp).2
    refine ⟨e.target ×ˢ triv.W_T, fun q => geom.U (D_ift.γ q.1, q.2),
      ⟨e.map_source hz, hp_WT⟩, e.open_target.prod triv.isOpen_W_T, ?_, fun _ _ _ _ => rfl⟩
    have hlift : ContMDiffOn
        (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
        (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) 1
        (fun q : SmoothOrient.Par m × setup.S.P.T => (D_ift.γ q.1, q.2))
        (e.target ×ˢ triv.W_T) := by
      have h1 : ContMDiffOn
          (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
          𝓘(ℝ, ParamSpace setup) 1
          (fun q : SmoothOrient.Par m × setup.S.P.T => D_ift.γ q.1) (e.target ×ˢ triv.W_T) :=
        D_ift.contDiffOn_γ.contMDiffOn.comp contMDiffOn_fst
          (fun q hq => hO'_sub (he_sub hq.1))
      exact h1.prod_mk contMDiffOn_snd
    exact hU_sm.comp hlift (fun q hq => ⟨hBgood_Bu (he_sub hq.1).2, hq.2⟩)
  · -- Derivative injectivity at `e z` via `OpenWitness.deriv_inj_at_point`.
    intro δ hb hκ hU
    exact deriv_inj_at_point setup triv geom fd D_ift e.open_target (he_sub.trans hO'_sub)
      hBu_open (fun v hv => hBgood_Bu (he_sub hv).2) hU_sm
      hOexp_open hexp_c1 (e.map_source hz) (hγ_inj (e z) hez_O'.1) hγ_good.1.1.1
      (hb0_inj _ hγ_good.1.1.2) (hmem_Oexp _ hγ_good.1.2.1.2)
      (hexp_inj _ hγ_good.1.2.1.2) δ hb hκ hU

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Main
end
