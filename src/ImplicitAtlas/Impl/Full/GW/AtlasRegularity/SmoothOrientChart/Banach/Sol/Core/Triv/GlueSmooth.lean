import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.EmbedRetract
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.LocalProj
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract.Glue

/-!
# Smooth Gluing of Local Fibre Projections into `SmoothFibreTriv`

Using a finite smooth bump cover of the compact central fibre `P.F.fibre s`, averages the
embedded local projections `ι ∘ π_k : P.T → ℝ^Ndim` and composes with the tubular retraction
`ρ : ℝ^Ndim → a.domain.curve.N` to construct `SmoothFibreTriv setup`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract

/-- Smooth nonnegative bump function on `P.T` supported inside a closed set `K ⊆ U`
and equal to `1` on an open neighborhood `O ∋ p`. -/
lemma exists_smooth_bump_T {g m : ℕ} (P : CurvePatch g m) (p : P.T)
    {U : Set P.T} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ (O K : Set P.T) (χ : P.T → ℝ),
      IsOpen O ∧ p ∈ O ∧ IsClosed K ∧ K ⊆ U ∧
      ContMDiff 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ q, 0 ≤ χ q) ∧
      (∀ q ∈ O, χ q = 1) ∧
      (∀ q, q ∉ K → χ q = 0) := by
  classical
  haveI : T2Space P.T := P.geom.total_hausdorff
  haveI : IsManifold 𝓘(ℝ, TotalModel g m) ∞ P.T := isManifold_real_of_complex
  let e := chartAt (TotalModel g m) p
  have hp_src : p ∈ e.source := mem_chart_source _ p
  let V : Set (TotalModel g m) := e.target ∩ e.symm ⁻¹' U
  have hV_open : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hp_V : e p ∈ V := ⟨e.map_source hp_src, by simpa [e.left_inv hp_src] using hp⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV_open (e p) hp_V
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hcb_V : closedBall (e p) r ⊆ V := (closedBall_subset_ball (half_lt_self hε)).trans hball
  let b : ContDiffBump (e p) := ⟨r / 2, r, by positivity, half_lt_self hr⟩
  let O : Set P.T := e.source ∩ e ⁻¹' ball (e p) (r / 2)
  let K : Set P.T := e.symm '' closedBall (e p) r
  let χ : P.T → ℝ := fun q => if q ∈ e.source then b (e q) else 0
  have hO_open : IsOpen O := e.continuousOn_toFun.isOpen_inter_preimage e.open_source isOpen_ball
  have hp_O : p ∈ O := ⟨hp_src, mem_ball_self (by positivity)⟩
  have hK_closed : IsClosed K :=
    ((isCompact_closedBall (e p) r).image_of_continuousOn
      (e.continuousOn_invFun.mono (fun _ h => (hcb_V h).1))).isClosed
  have hK_sub : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hcb_V hz).2
  have hχ_zero : ∀ q, q ∉ K → χ q = 0 := by
    intro q hq
    by_cases hqs : q ∈ e.source
    · have hnot : e q ∉ closedBall (e p) r := fun hmem => hq ⟨e q, hmem, e.left_inv hqs⟩
      have hnot' : e q ∉ ball (e p) r := fun h => hnot (ball_subset_closedBall h)
      have hb0 : b (e q) = 0 := b.zero_of_le_dist (by simpa [mem_ball] using hnot')
      simp [χ, hqs, hb0]
    · simp [χ, hqs]
  have hχ_sm : ContMDiff 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, ℝ) ∞ χ := by
    intro q
    by_cases hqs : q ∈ e.source
    · have h1 : ContMDiffAt 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, TotalModel g m) ∞ e q :=
        (contMDiffOn_chart (I := 𝓘(ℝ, TotalModel g m)) (x := p)).contMDiffAt
          (e.open_source.mem_nhds hqs)
      have h2 : ContMDiffAt 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, ℝ) ∞ (b ∘ e) q :=
        (b.contDiff.contMDiff.contMDiffAt).comp q h1
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hqs] with y hy
      simp [χ, hy]
    · have hqK : q ∉ K := by
        rintro ⟨z, hz, rfl⟩
        exact hqs (e.map_target (hcb_V hz).1)
      have h0 : ContMDiffAt 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, ℝ) ∞ (fun _ : P.T => (0 : ℝ)) q :=
        contMDiffAt_const
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hqK] with y hy
      exact hχ_zero y hy
  refine ⟨O, K, χ, hO_open, hp_O, hK_closed, hK_sub, hχ_sm, ?_, ?_, hχ_zero⟩
  · intro q
    by_cases hqs : q ∈ e.source
    · simpa [χ, hqs] using b.nonneg (x := e q)
    · simp [χ, hqs]
  · intro q hq
    have h1 : b (e q) = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hq.2)
    simp [χ, hq.1, h1]

/-- Any smooth bump `χ` vanishing outside a closed set `K ⊆ W` multiplies a `C^∞` map `f` on `W`
into a globally `C^∞` map `q ↦ χ q • f q`. -/
lemma contMDiff_bump_smul {g m Ndim : ℕ} (P : CurvePatch g m)
    {W K : Set P.T} (hW : IsOpen W) (hK : IsClosed K) (hKW : K ⊆ W)
    {χ : P.T → ℝ} (hχ_sm : ContMDiff 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ_zero : ∀ q, q ∉ K → χ q = 0)
    {f : P.T → EuclideanSpace ℝ (Fin Ndim)}
    (hf_sm : ContMDiffOn 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, EuclideanSpace ℝ (Fin Ndim)) ∞ f W) :
    ContMDiff 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, EuclideanSpace ℝ (Fin Ndim)) ∞
      (fun q => χ q • f q) := by
  intro q
  by_cases hqW : q ∈ W
  · exact (hχ_sm q).smul (hf_sm.contMDiffAt (hW.mem_nhds hqW))
  · have hqK : q ∉ K := fun h => hqW (hKW h)
    refine (contMDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin Ndim)))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hqK] with y hy
    simp [hχ_zero y hy]

/-- Construct `SmoothFibreTriv setup` by smoothly gluing local fibre projections via a Whitney
embedding and tubular retraction of `setup.a.val.domain.curve.N`. -/
theorem build_smoothFibreTriv {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι_idx : Type} [Fintype ι_idx] {α : ι_idx → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} (setup : SmoothSliceSetup x) :
    Nonempty (SmoothFibreTriv setup) := by
  classical
  let P := setup.S.P
  let s := setup.S.s
  let ℓ := setup.S.stab.ℓ
  let N₀ := setup.a.val.domain.curve.N
  haveI : T2Space P.T := P.geom.total_hausdorff
  haveI : T2Space P.B := P.geom.base_hausdorff
  haveI : Nonempty N₀ := by
    obtain ⟨c₀⟩ := setup.a.val.domain.curve.connected.toNonempty
    obtain ⟨z₀, -⟩ := setup.a.val.domain.curve.ν_surjective c₀
    exact ⟨z₀⟩
  obtain ⟨Ndim, emb, ret, ε, hε, hemb_sm, hret_sm, hret_left⟩ := exists_smooth_embed_retract N₀
  -- Step 1: Marked local projections around the `ℓ` auxiliary marks on the central fibre.
  let pMark : Fin ℓ → P.T := fun j => P.F.mark (Fin.natAdd n j) s
  have hpMark_inj : Function.Injective pMark := fun j₁ j₂ h => by
    have h' := P.F.distinct s h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h'))
  have hex_mark := fun j : Fin ℓ => exists_markedLocalNormProj setup j
  choose Lm Bm hBm_open hs_Bm hBm_prop using hex_mark
  -- Shrink each `Lm j` into pairwise disjoint open neighborhoods (using `T2Space P.T`).
  have hsep : ∀ j : Fin ℓ, ∃ U : Set P.T, IsOpen U ∧ pMark j ∈ U ∧ U ⊆ (Lm j).W ∧
      ∀ j' : Fin ℓ, j' ≠ j → pMark j' ∉ U := by
    intro j
    let S_other : Set P.T := {q | ∃ j' : Fin ℓ, j' ≠ j ∧ q = pMark j'}
    have hS_closed : IsClosed S_other := by
      have hfin : S_other.Finite :=
        (Set.finite_univ.image pMark).subset (by rintro q ⟨j', -, rfl⟩; exact ⟨j', trivial, rfl⟩)
      exact hfin.isClosed
    refine ⟨(Lm j).W \ S_other, (Lm j).hW_open.sdiff hS_closed, ⟨(Lm j).hp_W, ?_⟩,
      diff_subset, fun j' hj' hmem => hmem.2 ⟨j', hj', rfl⟩⟩
    rintro ⟨j', hj', heq⟩
    exact hj' (hpMark_inj heq.symm)
  choose Um hUm_open hp_Um hUm_sub hUm_disj using hsep
  choose Om Km χm hOm_open hp_Om hKm_closed hKm_sub hχm_sm hχm_nn hχm_one hχm_zero using
    fun j : Fin ℓ => exists_smooth_bump_T P (pMark j) (hUm_open j) (hp_Um j)
  -- Step 2: Cover the compact remainder `K_rem := fibre s \ ⋃ j, Om j` with unmarked bumps
  -- disjoint from all `pMark j`.
  let K_rem : Set P.T := P.F.fibre s \ ⋃ j : Fin ℓ, Om j
  have hF_comp : IsCompact (P.F.fibre s) := P.proper {s} isCompact_singleton
  have hK_rem_comp : IsCompact K_rem := hF_comp.diff (isOpen_iUnion hOm_open)
  have hS_all_closed : IsClosed (Set.range pMark) := (Set.finite_range pMark).isClosed
  have hex_unm : ∀ p ∈ K_rem, ∃ (Lp : LocalNormProj setup p) (O K : Set P.T) (χ : P.T → ℝ),
      IsOpen O ∧ p ∈ O ∧ IsClosed K ∧ K ⊆ Lp.W \ Set.range pMark ∧
      ContMDiff 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ q, 0 ≤ χ q) ∧ (∀ q ∈ O, χ q = 1) ∧ (∀ q, q ∉ K → χ q = 0) := by
    intro p hp
    obtain ⟨Lp⟩ := exists_localNormProj setup hp.1
    have hp_not_mark : p ∉ Set.range pMark := by
      rintro ⟨j, rfl⟩
      exact hp.2 (mem_iUnion.mpr ⟨j, hp_Om j⟩)
    obtain ⟨O, K, χ, hO, hpO, hK, hKsub, hχsm, hχnn, hχ1, hχ0⟩ :=
      exists_smooth_bump_T P p (Lp.hW_open.sdiff hS_all_closed) ⟨Lp.hp_W, hp_not_mark⟩
    exact ⟨Lp, O, K, χ, hO, hpO, hK, hKsub, hχsm, hχnn, hχ1, hχ0⟩
  let hcov_rem : K_rem ⊆ ⋃ (p : K_rem), (Classical.choose (Classical.choose_spec (hex_unm p.1 p.2))) := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hex_unm p hp))))).2.1⟩
  obtain ⟨fin_rem, hfin_rem⟩ := hK_rem_comp.elim_finite_subcover
    (fun p : K_rem => Classical.choose (Classical.choose_spec (hex_unm p.1 p.2)))
    (fun p : K_rem => (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hex_unm p.1 p.2))))).1)
    hcov_rem
  let Lu (p : K_rem) : LocalNormProj setup p.1 := Classical.choose (hex_unm p.1 p.2)
  let Ou (p : K_rem) : Set P.T := Classical.choose (Classical.choose_spec (hex_unm p.1 p.2))
  let Ku (p : K_rem) : Set P.T :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_unm p.1 p.2)))
  let χu (p : K_rem) : P.T → ℝ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hex_unm p.1 p.2))))
  have hu_spec (p : K_rem) := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (hex_unm p.1 p.2))))
  -- Step 3: Form the smooth weighted average `E : P.T → ℝ^Ndim` on `W₀ = {q | 0 < denom q}`.
  let denom : P.T → ℝ := fun q => (∑ j : Fin ℓ, χm j q) + (∑ p ∈ fin_rem, χu p q)
  let num : P.T → EuclideanSpace ℝ (Fin Ndim) := fun q =>
    (∑ j : Fin ℓ, χm j q • emb ((Lm j).π q)) +
    (∑ p ∈ fin_rem, χu p q • emb ((Lu p).π q))
  let E : P.T → EuclideanSpace ℝ (Fin Ndim) := fun q => (denom q)⁻¹ • num q
  have hdenom_sm : ContMDiff 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, ℝ) ∞ denom :=
    (ContMDiff.sum fun j _ => hχm_sm j).add (ContMDiff.sum fun p _ => (hu_spec p).2.2.2.2.1)
  have hnum_sm : ContMDiff 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin Ndim)) ∞ num := by
    refine (ContMDiff.sum fun j _ => ?_).add (ContMDiff.sum fun p _ => ?_)
    · exact contMDiff_bump_smul P (Lm j).hW_open (hKm_closed j) ((hKm_sub j).trans (hUm_sub j))
        (hχm_sm j) (hχm_zero j) (hemb_sm.comp_contMDiffOn (Lm j).hπ_sm)
    · exact contMDiff_bump_smul P (Lu p).hW_open (hu_spec p).2.2.1
        ((hu_spec p).2.2.2.1.trans diff_subset)
        (hu_spec p).2.2.2.2.1 (hu_spec p).2.2.2.2.2.2.2
        (hemb_sm.comp_contMDiffOn (Lu p).hπ_sm)
  let W₀ : Set P.T := denom ⁻¹' Ioi (0 : ℝ)
  have hW₀_open : IsOpen W₀ := isOpen_Ioi.preimage hdenom_sm.continuous
  have hE_sm : ContMDiffOn 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin Ndim)) ∞ E W₀ := by
    intro q hq
    have hpos : 0 < denom q := hq
    have hinv : ContMDiffAt 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, ℝ) ∞ (fun y => (denom y)⁻¹) q :=
      (contDiffAt_inv ℝ (ne_of_gt hpos)).contMDiffAt.comp q (hdenom_sm q)
    exact (hinv.smul (hnum_sm q)).contMDiffWithinAt
  have hF_sub_W₀ : P.F.fibre s ⊆ W₀ := by
    intro q hq
    have hnn1 : 0 ≤ ∑ j : Fin ℓ, χm j q := Finset.sum_nonneg fun j _ => hχm_nn j q
    have hnn2 : 0 ≤ ∑ p ∈ fin_rem, χu p q :=
      Finset.sum_nonneg fun p _ => (hu_spec p).2.2.2.2.2.1 q
    by_cases hqO : q ∈ ⋃ j : Fin ℓ, Om j
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hqO
      have hge : 1 ≤ ∑ j' : Fin ℓ, χm j' q := by
        calc (1 : ℝ) = χm j q := (hχm_one j q hj).symm
          _ ≤ ∑ j' : Fin ℓ, χm j' q :=
            Finset.single_le_sum (fun j' _ => hχm_nn j' q) (Finset.mem_univ j)
      change 0 < (∑ j' : Fin ℓ, χm j' q) + (∑ p ∈ fin_rem, χu p q)
      linarith
    · have hqK : q ∈ K_rem := ⟨hq, hqO⟩
      obtain ⟨p, hp_mem, hqp⟩ := mem_iUnion₂.mp (hfin_rem hqK)
      have hge : 1 ≤ ∑ p' ∈ fin_rem, χu p' q := by
        calc (1 : ℝ) = χu p q := ((hu_spec p).2.2.2.2.2.2.1 q hqp).symm
          _ ≤ ∑ p' ∈ fin_rem, χu p' q :=
            Finset.single_le_sum (fun p' _ => (hu_spec p').2.2.2.2.2.1 q) hp_mem
      change 0 < (∑ j' : Fin ℓ, χm j' q) + (∑ p' ∈ fin_rem, χu p' q)
      linarith
  -- Step 4: On the central fibre, `E (realise s (iso.hom c)) = emb z` where `ν z = c`.
  have hν_inj : Function.Injective setup.a.val.domain.curve.ν := by
    intro z₁ z₂ h
    by_contra hne
    have hmem : setup.a.val.domain.curve.ν z₁ ∈ setup.a.val.domain.curve.nodes :=
      ⟨z₁, z₂, hne, rfl, h.symm⟩
    rw [setup.a_smooth] at hmem
    exact hmem
  have hE_central : ∀ (z : N₀),
      E (P.realise s (setup.S.iso.hom (setup.a.val.domain.curve.ν z))).val = emb z := by
    intro z
    let q := (P.realise s (setup.S.iso.hom (setup.a.val.domain.curve.ν z))).val
    have hqF : q ∈ P.F.fibre s := (P.realise s _).property
    have hpos : 0 < denom q := hF_sub_W₀ hqF
    have hterm_m : ∀ j : Fin ℓ, χm j q • emb ((Lm j).π q) = χm j q • emb z := by
      intro j
      by_cases hqK : q ∈ Km j
      · have hqW : q ∈ (Lm j).W := hUm_sub j (hKm_sub j hqK)
        have hν := (Lm j).hπ_central q hqW (setup.a.val.domain.curve.ν z) rfl
        rw [hν_inj hν]
      · simp [hχm_zero j q hqK]
    have hterm_u : ∀ p ∈ fin_rem, χu p q • emb ((Lu p).π q) = χu p q • emb z := by
      intro p _
      by_cases hqK : q ∈ Ku p
      · have hqW : q ∈ (Lu p).W := ((hu_spec p).2.2.2.1 hqK).1
        have hν := (Lu p).hπ_central q hqW (setup.a.val.domain.curve.ν z) rfl
        rw [hν_inj hν]
      · have h0 : χu p q = 0 := (hu_spec p).2.2.2.2.2.2.2 q hqK
        rw [h0, zero_smul, zero_smul]
    have hnum_eq : num q = denom q • emb z := by
      dsimp only [num, denom]
      rw [Finset.sum_congr rfl (fun j _ => hterm_m j), Finset.sum_congr rfl hterm_u,
        ← Finset.sum_smul, ← Finset.sum_smul, ← add_smul]
    change (denom q)⁻¹ • num q = emb z
    rw [hnum_eq, inv_smul_smul₀ (ne_of_gt hpos)]
  -- Step 5: Define `W_T` and extract base neighborhood `V_B` via properness + mark isolation.
  let U_tub : Set (EuclideanSpace ℝ (Fin Ndim)) := Metric.thickening ε (Set.range emb)
  have hU_tub_open : IsOpen U_tub := Metric.isOpen_thickening
  let W_T : Set P.T := W₀ ∩ E ⁻¹' U_tub
  have hW_T_open : IsOpen W_T := hE_sm.continuousOn.isOpen_inter_preimage hW₀_open hU_tub_open
  have hF_sub_W_T : P.F.fibre s ⊆ W_T := by
    intro q hq
    refine ⟨hF_sub_W₀ hq, ?_⟩
    let c : setup.a.val.domain.curve.C := setup.S.iso.hom.symm ((P.realise s).symm ⟨q, hq⟩)
    obtain ⟨z, hz⟩ := setup.a.val.domain.curve.ν_surjective c
    have hq_eq : (P.realise s (setup.S.iso.hom (setup.a.val.domain.curve.ν z))).val = q := by
      simp [hz, c]
    show E q ∈ U_tub
    rw [← hq_eq, hE_central z]
    exact Metric.self_subset_thickening hε (Set.range emb) ⟨z, rfl⟩
  obtain ⟨V₀, hV₀_open, hs_V₀, hV₀_sub⟩ := proper_fibre_nhds P s W_T hW_T_open hF_sub_W_T
  -- Isolating open neighborhood `M_j` around each `pMark j` where only `χm j` is nonzero.
  let M_mark (j : Fin ℓ) : Set P.T :=
    Om j ∩ (⋂ (j' : Fin ℓ) (_ : j' ≠ j), (Km j')ᶜ) ∩ (⋂ p ∈ fin_rem, (Ku p)ᶜ)
  have hM_open : ∀ j : Fin ℓ, IsOpen (M_mark j) := fun j =>
    ((hOm_open j).inter (isOpen_iInter_of_finite fun j' =>
      isOpen_iInter_of_finite fun _ => (hKm_closed j').isOpen_compl)).inter
      (isOpen_biInter_finset fun p _ => (hu_spec p).2.2.1.isOpen_compl)
  have hp_M : ∀ j : Fin ℓ, pMark j ∈ M_mark j := fun j => by
    refine ⟨⟨hp_Om j, mem_iInter.mpr fun j' => mem_iInter.mpr fun hj' hK => ?_⟩,
      mem_iInter₂.mpr fun p _ hK => ?_⟩
    · exact hUm_disj j' j hj'.symm (hKm_sub j' hK)
    · exact ((hu_spec p).2.2.2.1 hK).2 ⟨j, rfl⟩
  let V_B : Set P.B :=
    V₀ ∩ (⋂ j : Fin ℓ, Bm j) ∩ (⋂ j : Fin ℓ, (P.F.mark (Fin.natAdd n j)) ⁻¹' M_mark j)
  have hV_B_open : IsOpen V_B :=
    (hV₀_open.inter (isOpen_iInter_of_finite hBm_open)).inter
      (isOpen_iInter_of_finite fun j => (hM_open j).preimage (P.F.mark_continuous _))
  have hs_V_B : s ∈ V_B :=
    ⟨⟨hs_V₀, mem_iInter.mpr hs_Bm⟩, mem_iInter.mpr hp_M⟩
  let bc := buildLocalBaseChart P s hV_B_open hs_V_B
  let π_N : P.T → N₀ := fun q => ret (E q)
  have hπ_N_sm : ContMDiffOn 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, ℂ) ∞ π_N W_T :=
    hret_sm.comp (hE_sm.mono inter_subset_left) (fun _ h => h.2)
  refine ⟨{
    Ω_B := bc.Ω_B
    isOpen_Ω_B := bc.isOpen_Ω_B
    zero_mem_Ω_B := bc.zero_mem_Ω_B
    b₀ := bc.b₀
    b₀_zero := bc.b₀_zero
    contMDiffOn_b₀ := bc.contMDiffOn_b₀
    mfderiv_b₀_inj := bc.mfderiv_b₀_inj
    W_T := W_T
    isOpen_W_T := hW_T_open
    fibre_sub_W_T := fun t ht q hq => hV₀_sub (by
      show P.F.proj q ∈ V₀
      rw [hq]; exact (bc.b₀_mem t ht).1.1)
    π_N := π_N
    contMDiffOn_π_N := hπ_N_sm.of_le (by norm_num)
    smooth_π_N := hπ_N_sm
    π_N_central := fun c => by
      obtain ⟨z, rfl⟩ := setup.a.val.domain.curve.ν_surjective c
      show setup.a.val.domain.curve.ν
        (ret (E (P.realise s (setup.S.iso.hom (setup.a.val.domain.curve.ν z))).val)) = _
      rw [hE_central z, hret_left z]
    π_N_mark := fun t ht j => by
      let b := bc.b₀ t
      have hbV : b ∈ V_B := bc.b₀_mem t ht
      have hbBm : b ∈ Bm j := mem_iInter.mp hbV.1.2 j
      let q := P.F.mark (Fin.natAdd n j) b
      have hqM : q ∈ M_mark j := mem_iInter.mp hbV.2 j
      have hχj : χm j q = 1 := hχm_one j q hqM.1.1
      have hχ_other_m : ∀ j' : Fin ℓ, j' ≠ j → χm j' q = 0 := fun j' hj' =>
        hχm_zero j' q (mem_iInter.mp (mem_iInter.mp hqM.1.2 j') hj')
      have hχ_other_u : ∀ p ∈ fin_rem, χu p q = 0 := fun p hp =>
        (hu_spec p).2.2.2.2.2.2.2 q (mem_iInter₂.mp hqM.2 p hp)
      have hdenom1 : denom q = 1 := by
        dsimp only [denom]
        rw [Finset.sum_eq_single j (fun j' _ hj' => hχ_other_m j' hj') (by simp),
          Finset.sum_eq_zero hχ_other_u, hχj, add_zero]
      have hnum_eq : num q = emb ((Lm j).π q) := by
        dsimp only [num]
        rw [Finset.sum_eq_single j (fun j' _ hj' => by rw [hχ_other_m j' hj', zero_smul])
          (by simp), Finset.sum_eq_zero (fun p hp => by rw [hχ_other_u p hp, zero_smul]),
          hχj, one_smul, add_zero]
      have hEq : E q = emb ((Lm j).π q) := by
        change (denom q)⁻¹ • num q = emb ((Lm j).π q)
        rw [hdenom1, inv_one, one_smul, hnum_eq]
      show setup.a.val.domain.curve.ν (ret (E q)) = setup.S.stab.y j
      rw [hEq, hret_left ((Lm j).π q)]
      exact (hBm_prop j b hbBm).2
  }⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv
