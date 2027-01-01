import ImplicitAtlas.Specs.Full.GW.EquivariantLocalStageBanachSplit
import ImplicitAtlas.Impl.Full.GW.EquivariantLocalStageParts.BanachTrivFibre.FibreTrivSmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv.T2Chart

/-!
# `XT3_GW_ELS_BT_FIBRE` — Smooth (`C^∞`) Ehresmann Fibre Trivialization and Continuous Section

Proves `SmoothFibreDataStage`: given a `ThreeMarkChartFamily e x`, transports a `C^∞` Ehresmann
local fibre trivialization from a Hausdorff smooth versal chart `P` (via `exists_smooth_versal_t2`
and `P.compatible tf.Q`) to `tf.Q`, and extracts the induced continuous local section `sec z c₀`.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.EquivariantLocalStageBanachSplit
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv

namespace ImplicitAtlas.Impl.Full.GW.EquivariantLocalStageParts.BanachTrivFibre.Main

private lemma nodes_empty_of_iso {g k : ℕ} {Γ Γ' : MarkedCurve g k}
    (e : MarkedCurve.Iso Γ Γ') (h : Γ.curve.nodes = ∅) :
    Γ'.curve.nodes = ∅ := by
  ext c
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨a, b, hne, ha, hb⟩
  let a' := e.lift.symm a
  let b' := e.lift.symm b
  have hne' : a' ≠ b' := fun heq => hne (e.lift.symm.injective heq)
  have hν_eq : Γ.curve.ν a' = Γ.curve.ν b' := by
    apply e.hom.injective
    rw [e.hom_ν a', e.hom_ν b', Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply,
      ha, hb]
  have hmem : Γ.curve.ν a' ∈ Γ.curve.nodes := ⟨a', b', hne', rfl, hν_eq.symm⟩
  rw [h] at hmem
  exact hmem

private lemma build_smoothFibreData {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(locus J β α)]
    {e : ChartOf J β α m} {x : ↥(locus J β α)}
    (tf : ThreeMarkChartFamily e x) :
    Nonempty (SmoothFibreData tf) := by
  classical
  let b₀ : tf.Q.B := tf.a_Q (e x)
  haveI : IsManifold 𝓘(ℝ, TotalModel g (n + 3)) ∞ tf.Q.T := isManifold_real_of_complex_general
  haveI : IsManifold 𝓘(ℝ, BaseModel g (n + 3)) ∞ tf.Q.B := isManifold_real_of_complex_general
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ tf.r₀.val.domain.curve.N := isManifold_real_of_complex
  have hnodes_b₀ : (tf.Q.obj b₀).val.curve.nodes = ∅ :=
    nodes_empty_of_iso (k := n) tf.iso₀ tf.r₀_smooth
  have hstable : stableRange g (n + 3) := by
    unfold stableRange
    omega
  obtain ⟨P, hP, b_P, hT2_P, -, ⟨e_iso⟩⟩ :=
    exists_smooth_versal_t2 g (n + 3) hstable (tf.Q.obj b₀) hnodes_b₀
  haveI : T2Space P.T := hT2_P
  haveI : IsManifold 𝓘(ℝ, TotalModel g (n + 3)) ∞ P.T := isManifold_real_of_complex_general
  haveI : IsManifold 𝓘(ℝ, BaseModel g (n + 3)) ∞ P.B := isManifold_real_of_complex_general
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (P.obj b_P).val.curve.N := isManifold_real_of_complex
  have hnodes_bP : (P.obj b_P).val.curve.nodes = ∅ :=
    nodes_empty_of_iso e_iso.symm hnodes_b₀
  have hP_hol : CurvePatchHolomorphic P := hP.1
  obtain ⟨trivP⟩ := exists_smooth_fibre_triv P hP_hol b_P hnodes_bP
  -- Holomorphic transition (f, u) from P to tf.Q matching e_iso at b_P ↦ b₀.
  obtain ⟨f, u, hbP_src, hfbP, hu_src, hu_tgt, hf_hol, hf_symm_hol, hu_hol, hu_symm_hol,
    hu_central, hu_fibres⟩ := hP.2 tf.Q tf.hQ.1 b_P b₀ e_iso
  let U_P' : Set P.B := trivP.U_B ∩ f.source
  have hU_P'_open : IsOpen U_P' := trivP.isOpen_U_B.inter f.open_source
  have hbP_U_P' : b_P ∈ U_P' := ⟨trivP.mem_U_B, hbP_src⟩
  let V_B : Set tf.Q.B := f '' U_P'
  have hV_B_open : IsOpen V_B := f.isOpen_image_of_subset_source hU_P'_open inter_subset_right
  have hb₀_V_B : b₀ ∈ V_B := ⟨b_P, hbP_U_P', hfbP⟩
  have hV_B_sub_tgt : V_B ⊆ f.target := by
    rintro _ ⟨a, ha, rfl⟩
    exact f.map_source ha.2
  have hf_symm_mem_UP' : ∀ b ∈ V_B, f.symm b ∈ U_P' := by
    rintro _ ⟨a, ha, rfl⟩
    rw [f.left_inv ha.2]
    exact ha
  -- Biholomorphism between the normalizations of tf.r₀ and P.obj b_P.
  let e_N : tf.r₀.val.domain.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (P.obj b_P).val.curve.N :=
    tf.iso₀.lift.trans e_iso.lift.symm
  have he_N_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e_N :=
    contMDiffOn_univ.mp (contMDiffOn_real_of_hol_general isOpen_univ e_N.contMDiff.contMDiffOn)
  have hf_symm_smooth : ContMDiffOn 𝓘(ℝ, BaseModel g (n + 3)) 𝓘(ℝ, BaseModel g (n + 3)) ∞
      f.symm f.target :=
    contMDiffOn_real_of_hol_general f.open_target hf_symm_hol
  have hu_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + 3)) 𝓘(ℝ, TotalModel g (n + 3)) ∞
      u u.source :=
    contMDiffOn_real_of_hol_general u.open_source hu_hol
  -- Transported C^∞ fibre trivialization on tf.Q.
  let triv : tf.Q.B × tf.r₀.val.domain.curve.N → tf.Q.T :=
    fun z => u (trivP.triv (f.symm z.1, e_N z.2))
  have htriv_proj : ∀ b ∈ V_B, ∀ p : tf.r₀.val.domain.curve.N,
      tf.Q.F.proj (triv (b, p)) = b := by
    intro b hb p
    let a := f.symm b
    have ha : a ∈ U_P' := hf_symm_mem_UP' b hb
    have hfa : f a = b := f.right_inv (hV_B_sub_tgt hb)
    obtain ⟨i, hi⟩ := hu_fibres a ha.2
    let qP : P.F.fibre a := ⟨trivP.triv (a, e_N p), trivP.triv_proj a ha.1 (e_N p)⟩
    obtain ⟨c, hc⟩ := (P.realise a).surjective qP
    have hqP_eq : trivP.triv (a, e_N p) = (P.realise a c).val := congrArg Subtype.val hc.symm
    change tf.Q.F.proj (u (trivP.triv (a, e_N p))) = b
    rw [hqP_eq, hi c]
    exact (tf.Q.realise (f a) (i.hom c)).property.trans hfa
  have htriv_smooth :
      ContMDiffOn (𝓘(ℝ, BaseModel g (n + 3)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, TotalModel g (n + 3)) ∞
        triv (V_B ×ˢ Set.univ) := by
    rintro ⟨b, p⟩ ⟨hb, -⟩
    have ha : f.symm b ∈ U_P' := hf_symm_mem_UP' b hb
    have hf_at : ContMDiffAt (𝓘(ℝ, BaseModel g (n + 3)).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, BaseModel g (n + 3)) ∞ (fun w : tf.Q.B × tf.r₀.val.domain.curve.N => f.symm w.1)
        (b, p) :=
      (hf_symm_smooth.contMDiffAt (f.open_target.mem_nhds (hV_B_sub_tgt hb))).comp (b, p)
        contMDiffAt_fst
    have he_at : ContMDiffAt (𝓘(ℝ, BaseModel g (n + 3)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun w : tf.Q.B × tf.r₀.val.domain.curve.N => e_N w.2) (b, p) :=
      he_N_smooth.contMDiffAt.comp (b, p) contMDiffAt_snd
    have hpair_at : ContMDiffAt (𝓘(ℝ, BaseModel g (n + 3)).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, BaseModel g (n + 3)).prod 𝓘(ℝ, ℂ)) ∞
        (fun w : tf.Q.B × tf.r₀.val.domain.curve.N => (f.symm w.1, e_N w.2)) (b, p) :=
      hf_at.prod_mk he_at
    have htrivP_at : ContMDiffAt (𝓘(ℝ, BaseModel g (n + 3)).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, TotalModel g (n + 3)) ∞ trivP.triv (f.symm b, e_N p) :=
      trivP.contMDiffOn_triv.contMDiffAt
        ((trivP.isOpen_U_B.prod isOpen_univ).mem_nhds ⟨ha.1, mem_univ _⟩)
    have hmem_usrc : trivP.triv (f.symm b, e_N p) ∈ u.source := by
      rw [hu_src]
      change P.F.proj (trivP.triv (f.symm b, e_N p)) ∈ f.source
      rw [trivP.triv_proj (f.symm b) ha.1 (e_N p)]
      exact ha.2
    have hu_at : ContMDiffAt 𝓘(ℝ, TotalModel g (n + 3)) 𝓘(ℝ, TotalModel g (n + 3)) ∞
        u (trivP.triv (f.symm b, e_N p)) :=
      hu_smooth.contMDiffAt (u.open_source.mem_nhds hmem_usrc)
    exact (hu_at.comp (b, p) (htrivP_at.comp (b, p) hpair_at)).contMDiffWithinAt
  have hν_inj : Function.Injective tf.r₀.val.domain.curve.ν := fun a b h => by
    by_contra hne
    have hmem : tf.r₀.val.domain.curve.ν a ∈ tf.r₀.val.domain.curve.nodes :=
      ⟨a, b, hne, rfl, h.symm⟩
    rw [tf.r₀_smooth] at hmem
    exact hmem
  have htriv_central_N : ∀ p : tf.r₀.val.domain.curve.N,
      triv (b₀, p) = (tf.Q.realise b₀ (tf.iso₀.hom (tf.r₀.val.domain.curve.ν p))).val := by
    intro p
    have hfsymm_b₀ : f.symm b₀ = b_P := by
      rw [← hfbP, f.left_inv hbP_src]
    change u (trivP.triv (f.symm b₀, e_N p)) = _
    rw [hfsymm_b₀, trivP.triv_central (e_N p), hu_central]
    congr 2
    have h1 : e_iso.hom ((P.obj b_P).val.curve.ν (e_N p)) =
        (tf.Q.obj b₀).val.curve.ν (e_iso.lift (e_N p)) := e_iso.hom_ν (e_N p)
    have h2 : e_iso.lift (e_N p) = tf.iso₀.lift p := by
      change e_iso.lift (e_iso.lift.symm (tf.iso₀.lift p)) = tf.iso₀.lift p
      exact e_iso.lift.apply_symm_apply (tf.iso₀.lift p)
    rw [h1, h2]
    exact (tf.iso₀.hom_ν p).symm
  have htriv_central : ∀ c : tf.r₀.val.domain.curve.C, ∃ p : tf.r₀.val.domain.curve.N,
      tf.r₀.val.domain.curve.ν p = c ∧
      triv (b₀, p) = (tf.Q.realise b₀ (tf.iso₀.hom c)).val := by
    intro c
    obtain ⟨p, rfl⟩ := tf.r₀.val.domain.curve.ν_surjective c
    exact ⟨p, rfl, htriv_central_N p⟩
  have htriv_bij : ∀ b (hb : b ∈ V_B),
      Function.Bijective (fun p : tf.r₀.val.domain.curve.N =>
        (⟨triv (b, p), htriv_proj b hb p⟩ : tf.Q.F.fibre b)) := by
    intro b hb
    let a := f.symm b
    have ha : a ∈ U_P' := hf_symm_mem_UP' b hb
    have hfa : f a = b := f.right_inv (hV_B_sub_tgt hb)
    obtain ⟨i, hi⟩ := hu_fibres a ha.2
    let φ_fib : P.F.fibre a → tf.Q.F.fibre b := fun q =>
      ⟨u q.val, by
        obtain ⟨c, hc⟩ := (P.realise a).surjective q
        have hq_eq : q.val = (P.realise a c).val := congrArg Subtype.val hc.symm
        rw [hq_eq, hi c]
        exact (tf.Q.realise (f a) (i.hom c)).property.trans hfa⟩
    have hφ_bij : Function.Bijective φ_fib := by
      let cast_fib : tf.Q.F.fibre (f a) ≃ tf.Q.F.fibre b :=
        { toFun := fun q => ⟨q.val, q.property.trans hfa⟩
          invFun := fun q => ⟨q.val, q.property.trans hfa.symm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let ψ : (P.obj a).val.curve.C ≃ tf.Q.F.fibre b :=
        i.hom.trans ((tf.Q.realise (f a)).toEquiv.trans cast_fib)
      have hcomp : φ_fib ∘ (P.realise a) = ψ := by
        funext c
        apply Subtype.ext
        exact hi c
      have hφ_eq : φ_fib = ψ ∘ (P.realise a).symm := by
        funext q
        have := congrFun hcomp ((P.realise a).symm q)
        simpa using this
      rw [hφ_eq]
      exact ψ.bijective.comp (P.realise a).symm.bijective
    have hcomp_eq : (fun p : tf.r₀.val.domain.curve.N =>
        (⟨triv (b, p), htriv_proj b hb p⟩ : tf.Q.F.fibre b)) =
        φ_fib ∘ (fun q : (P.obj b_P).val.curve.N =>
          (⟨trivP.triv (a, q), trivP.triv_proj a ha.1 q⟩ : P.F.fibre a)) ∘ e_N := by
      funext p
      rfl
    rw [hcomp_eq]
    exact hφ_bij.comp ((trivP.triv_bij a ha.1).comp e_N.bijective)
  -- Shrink U to an open neighborhood of x in tf.U mapping into tf.O_Q ∩ tf.a_Q ⁻¹' V_B.
  let W_O : Set (Par m) := tf.O_Q ∩ tf.a_Q ⁻¹' V_B
  have hW_O_open : IsOpen W_O :=
    tf.contMDiffOn_a_Q.continuousOn.isOpen_inter_preimage tf.isOpen_O_Q hV_B_open
  have hex_WO : e x ∈ W_O := ⟨tf.mem_O_Q, hb₀_V_B⟩
  let W_e : Set ↥(locus J β α) := e.source ∩ e ⁻¹' W_O
  have hW_e_open : IsOpen W_e :=
    e.continuousOn.isOpen_inter_preimage e.open_source hW_O_open
  have hx_We : x ∈ W_e := ⟨tf.U_sub (mem_of_mem_nhds tf.U_nhds), hex_WO⟩
  let U : Set ↥(locus J β α) := interior tf.U ∩ W_e
  have hU_open : IsOpen U := isOpen_interior.inter hW_e_open
  have hx_U : x ∈ U := ⟨mem_interior_iff_mem_nhds.mpr tf.U_nhds, hx_We⟩
  have hU_sub : U ⊆ tf.U := inter_subset_left.trans interior_subset
  have himg_VB : ∀ z ∈ U, tf.a_Q (e z) ∈ V_B := fun _ hz => hz.2.2.2
  -- Define continuous local section sec z c₀ := triv (tf.a_Q (e z), p_of_c c₀).
  let p_of_c : tf.r₀.val.domain.curve.C → tf.r₀.val.domain.curve.N :=
    fun c => Classical.choose (tf.r₀.val.domain.curve.ν_surjective c)
  have hp_of_c_ν : ∀ c, tf.r₀.val.domain.curve.ν (p_of_c c) = c :=
    fun c => Classical.choose_spec (tf.r₀.val.domain.curve.ν_surjective c)
  let sec : ↥(locus J β α) → tf.r₀.val.domain.curve.C → tf.Q.T :=
    fun z c₀ => triv (tf.a_Q (e z), p_of_c c₀)
  have hsec_cont : ∀ c₀, ContinuousOn (fun z => sec z c₀) U := by
    intro c₀
    have hae_cont : ContinuousOn (fun z => tf.a_Q (e z)) U :=
      tf.contMDiffOn_a_Q.continuousOn.comp (e.continuousOn.mono (hU_sub.trans tf.U_sub))
        (fun z hz => hz.2.2.1)
    have hpair_cont : ContinuousOn (fun z => (tf.a_Q (e z), p_of_c c₀)) U :=
      hae_cont.prod continuousOn_const
    exact htriv_smooth.continuousOn.comp hpair_cont (fun z hz => ⟨himg_VB z hz, mem_univ _⟩)
  have hsec_proj : ∀ z ∈ U, ∀ c₀, tf.Q.F.proj (sec z c₀) = tf.a_Q (e z) :=
    fun z hz c₀ => htriv_proj (tf.a_Q (e z)) (himg_VB z hz) (p_of_c c₀)
  have hsec_central : ∀ c₀, sec x c₀ = (tf.Q.realise (tf.a_Q (e x)) (tf.iso₀.hom c₀)).val := by
    intro c₀
    change triv (b₀, p_of_c c₀) = (tf.Q.realise b₀ (tf.iso₀.hom c₀)).val
    rw [htriv_central_N (p_of_c c₀), hp_of_c_ν c₀]
  have hsec_mem_chart : ∀ c₀, ∀ᶠ z in 𝓝 x,
      tf.U_Q (e z, sec z c₀) ∈ (chartAt V (tf.r₀.val.u c₀)).source := by
    intro c₀
    let q₀ : tf.Q.T := sec x c₀
    have hq₀_proj : tf.Q.F.proj q₀ = tf.a_Q (e x) := hsec_proj x hx_U c₀
    obtain ⟨N_ext, G, hmem_ext, hN_open, hG_c1, hG_eq⟩ :=
      tf.extends_on (e x) tf.mem_O_Q q₀ hq₀_proj
    have hG_at_x : G (e x, q₀) = tf.r₀.val.u c₀ := by
      rw [hG_eq (e x, q₀) hmem_ext tf.mem_O_Q hq₀_proj, show q₀ = sec x c₀ from rfl,
        hsec_central c₀, ← tf.r₀_u c₀]
    have hpair_at : ContinuousAt (fun z => (e z, sec z c₀)) x :=
      (e.continuousOn.continuousAt (e.open_source.mem_nhds (tf.U_sub (mem_of_mem_nhds tf.U_nhds)))).prod
        ((hsec_cont c₀).continuousAt (hU_open.mem_nhds hx_U))
    have hG_at : ContinuousAt G (e x, q₀) :=
      hG_c1.continuousOn.continuousAt (hN_open.mem_nhds hmem_ext)
    have hcomp_at : ContinuousAt (fun z => G (e z, sec z c₀)) x :=
      hG_at.comp (f := fun z => (e z, sec z c₀)) hpair_at
    have hev_U : ∀ᶠ z in 𝓝 x, z ∈ U := hU_open.mem_nhds hx_U
    have hev_N : ∀ᶠ z in 𝓝 x, (e z, sec z c₀) ∈ N_ext :=
      hpair_at.eventually (hN_open.mem_nhds hmem_ext)
    have hev_chart : ∀ᶠ z in 𝓝 x, G (e z, sec z c₀) ∈ (chartAt V (tf.r₀.val.u c₀)).source :=
      hcomp_at.eventually ((chartAt V (tf.r₀.val.u c₀)).open_source.mem_nhds
        (hG_at_x.symm ▸ mem_chart_source V (tf.r₀.val.u c₀)))
    filter_upwards [hev_U, hev_N, hev_chart] with z hzU hzN hzC
    have heq := hG_eq (e z, sec z c₀) hzN hzU.2.2.1 (hsec_proj z hzU c₀)
    rwa [heq] at hzC
  have hsec_from_triv : ∀ c₀, ∃ p₀ : tf.r₀.val.domain.curve.N,
      tf.r₀.val.domain.curve.ν p₀ = c₀ ∧ ∀ z ∈ U, sec z c₀ = triv (tf.a_Q (e z), p₀) :=
    fun c₀ => ⟨p_of_c c₀, hp_of_c_ν c₀, fun _ _ => rfl⟩
  exact ⟨{
    U := U
    isOpen_U := hU_open
    mem_U := hx_U
    U_sub := hU_sub
    V_B := V_B
    isOpen_V_B := hV_B_open
    img_sub_V_B := himg_VB
    triv := triv
    contMDiffOn_triv := htriv_smooth
    triv_proj := htriv_proj
    triv_central := htriv_central
    triv_bij := htriv_bij
    sec := sec
    sec_cont := hsec_cont
    sec_proj := hsec_proj
    sec_central := hsec_central
    sec_mem_chart := hsec_mem_chart
    sec_from_triv := hsec_from_triv
  }⟩

theorem proved : SmoothFibreDataStage := by
  unfold SmoothFibreDataStage
  unfold Statement
  unfold AtRegular
  dsimp only
  intros
  apply build_smoothFibreData

end ImplicitAtlas.Impl.Full.GW.EquivariantLocalStageParts.BanachTrivFibre.Main
end
