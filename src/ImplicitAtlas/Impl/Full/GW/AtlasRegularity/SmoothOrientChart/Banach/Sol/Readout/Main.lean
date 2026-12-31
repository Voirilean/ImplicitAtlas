import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachSolStages

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_SOL_READOUT

由光滑正则点处的 `SmoothBanachCore` 以及线性化算子 `fderiv ℝ c.F 0` 的满射性与有限维核条件，
结合 `Slice.Comparison` 局部同胚与正则轨 `locus` 的邻域性质，收缩开集 `B` 并组装完整的
`BanachSlicePre`（包含 `readout` 的连续性、单射性、局部满射性与代表元读出）。
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachSolStages
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Readout.Main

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

private lemma banachExtends_mono {g k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : CurvePatch g k} {B₁ B₂ : Set E} (hsub : B₁ ⊆ B₂)
    {b : E → P.B} {U G : E × P.T → X} {N : Set (E × P.T)}
    (h : BanachExtends (V := V) P B₂ b U G N) :
    BanachExtends (V := V) P B₁ b U G N :=
  ⟨h.1, h.2.1, fun q hqN hqB hproj => h.2.2 q hqN (hsub hqB) hproj⟩

private theorem buildBanachSlicePre_nonempty {g n : ℕ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} (c : SmoothBanachCore x)
    (hsurj : Function.Surjective (fderiv ℝ c.F 0))
    (hfin : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ c.F 0))) :
    Nonempty (BanachSlicePre x) := by
  classical
  let E := BaseModel g (n + c.S.stab.ℓ) × c.M.U × c.M.E
  let H := c.M.Y × (Fin c.S.stab.ℓ → Fin 2 → ℝ)
  letI : TopologicalSpace (ThickenedMapSpace J β α) := c.τ
  -- 解包 `Slice.Comparison` 与 `locus` 的开邻域
  rcases c.S_comp with ⟨h₀, U_sol, V', hU_open, hV'_open, hc_mem, f, hf0, hf_same⟩
  -- 在 `c.τ` 中取包含 `x.val` 且落入 `locus` 的开集 `W_loc`
  rcases mem_nhds_iff.mp c.locus_nhds with ⟨W_loc, hW_sub, hW_open, hx_W⟩
  -- `U₀ ⊆ U_sol` 为 `f` 落入 `W_loc` 的开子集
  let U₀_sub : Set ↥U_sol := f ⁻¹' ((Subtype.val : ↥V' → ThickenedMapSpace J β α) ⁻¹' W_loc)
  have hU₀_sub_open : IsOpen U₀_sub :=
    (hW_open.preimage continuous_subtype_val).preimage f.continuous
  let U₀ : Set c.S.Solutions := Subtype.val '' U₀_sub
  have hU₀_open : IsOpen U₀ := hU_open.isOpenMap_subtype_val U₀_sub hU₀_sub_open
  have hU₀_subset : U₀ ⊆ U_sol := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hc_U₀ : (⟨c.S.center, h₀⟩ : c.S.Solutions) ∈ U₀ := by
    refine ⟨⟨⟨c.S.center, h₀⟩, hc_mem⟩, ?_, rfl⟩
    change (f ⟨⟨c.S.center, h₀⟩, hc_mem⟩).val ∈ W_loc
    simpa [hf0] using hx_W
  -- 将 `U₀` 提升为 `AN.GWTuple` 中的开集 `G_tup`，再沿 `toTuple` 拉回为 `E` 中的开集 `O_E`
  rcases isOpen_induced_iff.mp hU₀_open with ⟨G_tup, hGtup_open, hGtup_eq⟩
  let Z : Set E := {w ∈ c.B | c.F w = 0}
  have hcont_Z : Continuous (fun w : ↥Z => c.toTuple w.1) :=
    continuousOn_iff_continuous_restrict.mp c.toTuple_continuousOn
  have hpre_open : IsOpen ((fun w : ↥Z => c.toTuple w.1) ⁻¹' G_tup) :=
    hGtup_open.preimage hcont_Z
  rcases isOpen_induced_iff.mp hpre_open with ⟨O_E, hOE_open, hOE_eq⟩
  -- 收缩后的开邻域 `B' = c.B ∩ O_E`
  let B' : Set E := c.B ∩ O_E
  have hB'_open : IsOpen B' := c.isOpen_B.inter hOE_open
  have hB'_sub : B' ⊆ c.B := Set.inter_subset_left
  have h0_Z : (0 : E) ∈ Z := ⟨c.zero_mem_B, c.F_zero⟩
  have h0_B' : (0 : E) ∈ B' := by
    refine ⟨c.zero_mem_B, ?_⟩
    have hmem : (⟨0, h0_Z⟩ : ↥Z) ∈ (Subtype.val : ↥Z → E) ⁻¹' O_E := by
      rw [hOE_eq]
      change c.toTuple 0 ∈ G_tup
      rw [c.toTuple_zero]
      have : (⟨c.S.center, h₀⟩ : c.S.Solutions) ∈
          (Subtype.val : c.S.Solutions → AN.GWTuple c.S.input) ⁻¹' G_tup := by
        rw [hGtup_eq]
        exact hc_U₀
      exact this
    exact hmem
  -- 任取 `w ∈ B'` 且 `c.F w = 0`，其 `toTuple w` 落入 `U₀` 且 `f` 像落入 `W_loc ⊆ locus`
  have hB'_to_U₀ : ∀ (w : E) (hwB' : w ∈ B') (hwF : c.F w = 0),
      (⟨c.toTuple w, (c.toTuple_moduli_iff w (hB'_sub hwB')).mpr hwF⟩ : c.S.Solutions) ∈ U₀ := by
    intro w hwB' hwF
    have hwZ : w ∈ Z := ⟨hwB'.1, hwF⟩
    have hmem : (⟨w, hwZ⟩ : ↥Z) ∈ (Subtype.val : ↥Z → E) ⁻¹' O_E := hwB'.2
    rw [hOE_eq] at hmem
    have : (⟨c.toTuple w, (c.toTuple_moduli_iff w hwB'.1).mpr hwF⟩ : c.S.Solutions) ∈
        (Subtype.val : c.S.Solutions → AN.GWTuple c.S.input) ⁻¹' G_tup := hmem
    rwa [hGtup_eq] at this
  have hU₀_to_W : ∀ (t : c.S.Solutions) (ht : t ∈ U₀),
      (f ⟨t, hU₀_subset ht⟩).val ∈ W_loc := by
    intro t ht
    rcases ht with ⟨z, hz, hzt⟩
    have hzeq : z = ⟨t, hU₀_subset ⟨z, hz, hzt⟩⟩ := Subtype.ext hzt
    simpa [hzeq] using hz
  -- 构造 `readout`
  let readout : E → ↥(locus J β α) := fun w =>
    if hw : w ∈ B' ∧ c.F w = 0 then
      let t : c.S.Solutions := ⟨c.toTuple w, (c.toTuple_moduli_iff w hw.1.1).mpr hw.2⟩
      let ht : t ∈ U₀ := hB'_to_U₀ w hw.1 hw.2
      ⟨(f ⟨t, hU₀_subset ht⟩).val, hW_sub (hU₀_to_W t ht)⟩
    else x
  have hreadout_val : ∀ w (hwB' : w ∈ B') (hwF : c.F w = 0),
      (readout w).val =
        (f ⟨⟨c.toTuple w, (c.toTuple_moduli_iff w hwB'.1).mpr hwF⟩,
          hU₀_subset (hB'_to_U₀ w hwB' hwF)⟩).val := by
    intro w hwB' hwF
    simp [readout, hwB', hwF]
  -- 1. `readout 0 = x`
  have hreadout_zero : readout 0 = x := by
    apply Subtype.ext
    rw [hreadout_val 0 h0_B' c.F_zero]
    have hteq :
        (⟨⟨c.toTuple 0, (c.toTuple_moduli_iff 0 h0_B'.1).mpr c.F_zero⟩,
          hU₀_subset (hB'_to_U₀ 0 h0_B' c.F_zero)⟩ : ↥U_sol) =
        ⟨⟨c.S.center, h₀⟩, hc_mem⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      exact c.toTuple_zero
    rw [hteq, hf0]
  -- 2. `continuousOn_readout`
  have hcont_readout : @ContinuousOn E ↥(locus J β α) _ τR readout {w ∈ B' | c.F w = 0} := by
    refine continuousOn_subtype_of_top_eq c.τ_sub ?_
    rw [continuousOn_iff_continuous_restrict]
    let Z' : Set E := {w ∈ B' | c.F w = 0}
    have hZ'_sub : Z' ⊆ Z := fun w hw => ⟨hB'_sub hw.1, hw.2⟩
    have hcont_tup : Continuous (fun w : ↥Z' => c.toTuple w.1) :=
      (continuousOn_iff_continuous_restrict.mp (c.toTuple_continuousOn.mono hZ'_sub))
    have hcont_sol : Continuous (fun w : ↥Z' =>
        (⟨c.toTuple w.1, (c.toTuple_moduli_iff w.1 w.2.1.1).mpr w.2.2⟩ : c.S.Solutions)) :=
      hcont_tup.subtype_mk _
    have hcont_U : Continuous (fun w : ↥Z' =>
        (⟨⟨c.toTuple w.1, (c.toTuple_moduli_iff w.1 w.2.1.1).mpr w.2.2⟩,
          hU₀_subset (hB'_to_U₀ w.1 w.2.1 w.2.2)⟩ : ↥U_sol)) :=
      hcont_sol.subtype_mk _
    have hcont_f : Continuous (fun w : ↥Z' =>
        (f ⟨⟨c.toTuple w.1, (c.toTuple_moduli_iff w.1 w.2.1.1).mpr w.2.2⟩,
          hU₀_subset (hB'_to_U₀ w.1 w.2.1 w.2.2)⟩).val) :=
      continuous_subtype_val.comp (f.continuous.comp hcont_U)
    refine hcont_f.congr fun w => ?_
    exact (hreadout_val w.1 w.2.1 w.2.2).symm
  -- 3. `injOn_readout`
  have hinj_readout : Set.InjOn readout {w ∈ B' | c.F w = 0} := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hval : (readout w₁).val = (readout w₂).val := congrArg Subtype.val heq
    rw [hreadout_val w₁ hw₁.1 hw₁.2, hreadout_val w₂ hw₂.1 hw₂.2] at hval
    have hf_eq :
        f ⟨⟨c.toTuple w₁, (c.toTuple_moduli_iff w₁ hw₁.1.1).mpr hw₁.2⟩,
          hU₀_subset (hB'_to_U₀ w₁ hw₁.1 hw₁.2)⟩ =
        f ⟨⟨c.toTuple w₂, (c.toTuple_moduli_iff w₂ hw₂.1.1).mpr hw₂.2⟩,
          hU₀_subset (hB'_to_U₀ w₂ hw₂.1 hw₂.2)⟩ := Subtype.ext hval
    have hz_eq := f.injective hf_eq
    have ht_eq : c.toTuple w₁ = c.toTuple w₂ :=
      congrArg (fun z : ↥U_sol => z.1.1) hz_eq
    exact c.toTuple_injOn ⟨hw₁.1.1, hw₁.2⟩ ⟨hw₂.1.1, hw₂.2⟩ ht_eq
  -- 4. `nhds_readout`
  have hnhds_readout : ∀ U ∈ 𝓝 (0 : E),
      readout '' (U ∩ {w ∈ B' | c.F w = 0}) ∈ @nhds _ τR x := by
    intro U hU
    have hW : U ∩ B' ∈ 𝓝 (0 : E) := Filter.inter_mem hU (hB'_open.mem_nhds h0_B')
    have hT : {t : c.S.Solutions | ∃ w ∈ (U ∩ B') ∩ Z, c.toTuple w = t.val} ∈
        𝓝 (⟨c.S.center, h₀⟩ : c.S.Solutions) := c.toTuple_nhds h₀ (U ∩ B') hW
    have hTU₀ : {t : c.S.Solutions | ∃ w ∈ (U ∩ B') ∩ Z, c.toTuple w = t.val} ∩ U₀ ∈
        𝓝 (⟨c.S.center, h₀⟩ : c.S.Solutions) :=
      Filter.inter_mem hT (hU₀_open.mem_nhds hc_U₀)
    let T₀ : Set ↥U_sol :=
      (Subtype.val : ↥U_sol → c.S.Solutions) ⁻¹'
        ({t : c.S.Solutions | ∃ w ∈ (U ∩ B') ∩ Z, c.toTuple w = t.val} ∩ U₀)
    have hT₀_nhds : T₀ ∈ 𝓝 (⟨⟨c.S.center, h₀⟩, hc_mem⟩ : ↥U_sol) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hTU₀
    have hfT₀_nhds : f '' T₀ ∈ 𝓝 (f ⟨⟨c.S.center, h₀⟩, hc_mem⟩) :=
      f.isOpenMap.image_mem_nhds hT₀_nhds
    have hV_nhds : (Subtype.val : ↥V' → ThickenedMapSpace J β α) '' (f '' T₀) ∈ 𝓝 x.val := by
      have h := hV'_open.isOpenMap_subtype_val.image_mem_nhds hfT₀_nhds
      simpa [hf0] using h
    refine mem_nhds_subtype_of_top_eq c.τ_sub hV_nhds ?_
    rintro y ⟨_, ⟨z, hzT₀, rfl⟩, hyz⟩
    rcases hzT₀.1 with ⟨w, ⟨⟨hwU, hwB'⟩, _, hwF⟩, hwt⟩
    refine ⟨w, ⟨hwU, hwB', hwF⟩, ?_⟩
    apply Subtype.ext
    rw [hreadout_val w hwB' hwF, ← hyz]
    have hzeq :
        (⟨⟨c.toTuple w, (c.toTuple_moduli_iff w hwB'.1).mpr hwF⟩,
          hU₀_subset (hB'_to_U₀ w hwB' hwF)⟩ : ↥U_sol) = z := by
      apply Subtype.ext
      apply Subtype.ext
      exact hwt
    rw [hzeq]
  -- 5. `rep_of_zero`
  have hrep_of_zero : ∀ w ∈ B', c.F w = 0 →
      ∃ (r : StableThickened J β α)
        (h : MarkedCurve.Iso r.val.domain (dropAux (c.S.P.obj (c.b w)).val)),
        r.classOf = (readout w).val ∧ r.val.param = c.κ w ∧
        ∀ q, r.val.u q = c.U (w, (c.S.P.realise (c.b w) (h.hom q)).val) := by
    intro w hwB' hwF
    let t : c.S.Solutions := ⟨c.toTuple w, (c.toTuple_moduli_iff w hwB'.1).mpr hwF⟩
    let ht : t ∈ U₀ := hB'_to_U₀ w hwB' hwF
    have hsame := hf_same ⟨t, hU₀_subset ht⟩
    rcases hsame with ⟨r, hr_class, e, hr_param, hr_u, _, _⟩
    have hbase : t.val.base = c.b w := c.toTuple_base w hwB'.1
    have hparam : c.S.coeff t.val.param = c.κ w := c.toTuple_param w hwB'.1
    let he' : MarkedCurve.Iso r.val.domain (dropAux (c.S.P.obj (c.b w)).val) :=
      hbase ▸ e
    refine ⟨r, he', ?_, ?_, ?_⟩
    · rw [hreadout_val w hwB' hwF]
      exact hr_class
    · exact hr_param.symm.trans hparam
    · intro q
      have huq := (hr_u q).symm
      have hmap := c.toTuple_map w hwB'.1 (c.S.P.realise t.val.base (e.hom q))
      have hrel := realise_eq_cast hbase e q
      rw [huq, hmap, hrel]
  exact
    ⟨{ E := E
       H := H
       B := B'
       isOpen_B := hB'_open
       zero_mem_B := h0_B'
       F := c.F
       F_zero := c.F_zero
       contDiffOn_F := c.contDiffOn_F.mono hB'_sub
       surj_fderiv := hsurj
       finDim_ker := hfin
       ℓ := c.S.stab.ℓ
       P := c.S.P
       Div := c.S.stab.D
       hol_P := c.hol_P
       b := c.b
       κ := c.κ
       U := c.U
       contMDiffOn_b := c.contMDiffOn_b.mono hB'_sub
       contDiffOn_κ := fun φ => (c.contDiffOn_κ φ).mono hB'_sub
       readout := readout
       readout_zero := hreadout_zero
       continuousOn_readout := hcont_readout
       injOn_readout := hinj_readout
       nhds_readout := hnhds_readout
       rep_of_zero := hrep_of_zero
       smooth_zero := c.smooth_zero
       mark_zero := c.mark_zero
       extends_on := fun w hwB' q hq => by
         obtain ⟨N, G, hmem, hext⟩ := c.extends_on w (hB'_sub hwB') q hq
         exact ⟨N, G, hmem, banachExtends_mono hB'_sub hext⟩
       deriv_inj_zero := fun δ hF hb hκ hG =>
         c.deriv_inj_zero δ hF hb hκ fun q hq N G hmem hext =>
           hG q hq N G hmem (banachExtends_mono hB'_sub hext) }⟩

theorem proved : SmoothBanachReadout := by
  intro V X _ _ _ _ W atlas J β D g n hD hatlas Idx _ data hco hinc hgl c hc τ htop hT2 A
  dsimp only [ImplicitAtlas.Full.GW.SmoothOrient.AtRegular]
  intro _ _ _ x _ core hsurj hfin
  exact buildBanachSlicePre_nonempty core hsurj hfin

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Readout.Main
end
