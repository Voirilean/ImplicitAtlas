import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TwoHol

/-! Two-family convergence across the necks, adapting
Node.IsomProper.Assembly.Basic 1051–1336. The finite sets used for separation
are the nodes of the target, not the source.
Deligne–Mumford, Theorem 1.11, as used for Pardon 9.1.1.
The source family F over b and target family R over d are independent. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation


variable {g n : ℕ} (F R : CurveFamilyData g n)

/-- The limit of a sequence of isomorphisms, read on the normalization of the central fibre. -/
theorem two_lift (b : F.B) (d : R.B) (a : ℕ → F.B) (c : ℕ → R.B) (ha : Tendsto a atTop (𝓝 b))
    (hc : Tendsto c atTop (𝓝 d)) (S : ℕ → F.T → R.T) (T : ℕ → R.T → F.T) (hS : BiFam F R a c S) (hT : BiFam R F c a T)
    (hTS : ∀ k y, F.F.proj y = a k → T k (S k y) = y)
    (hST : ∀ k y, R.F.proj y = c k → S k (T k y) = y)
    (f : F.T → R.T) (f' : R.T → F.T) (hf : Converges F R b d a S f) (hf' : Converges R F d b c T f') :
    ∃ Φ : (F.obj b).val.curve.N → (R.obj d).val.curve.N, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Φ ∧
      ∀ z, Tendsto (fun z : ℕ × F.T => S z.1 z.2) (Lf F a (mu F b z)) (𝓝 (mu R d (Φ z))) := by
  classical
  letI := F.geom.total_hausdorff
  letI := F.geom.base_hausdorff
  letI := R.geom.total_hausdorff
  letI := R.geom.base_hausdorff
  set N := (F.obj b).val.curve.N with hN
  set B : Set N := (F.obj b).val.curve.branchPoints with hBdef
  have hB : B.Finite := finite_branch F b
  have hBiff : ∀ z : N, z ∉ B ↔ mu F b z ∈ Sm F := by
    intro z
    rw [hBdef, mem_branch_iff, not_not]
  set M := (R.obj d).val.curve.N with hM
  set D : Set M := (R.obj d).val.curve.branchPoints with hDdef
  have hD : D.Finite := finite_branch R d
  have hDiff : ∀ z : M, z ∉ D ↔ mu R d z ∈ Sm R := by
    intro z
    rw [hDdef, mem_branch_iff, not_not]
  -- the two limits are inverse to each other on smooth points
  have inv : ∀ (F R : CurveFamilyData g n) (b : F.B) (d : R.B), ∀ (a : ℕ → F.B) (c : ℕ → R.B), Tendsto a atTop (𝓝 b) → ∀ (S : ℕ → F.T → R.T) (T : ℕ → R.T → F.T), BiFam F R a c S →
      (∀ k y, F.F.proj y = a k → T k (S k y) = y) → ∀ (f : F.T → R.T) (f' : R.T → F.T), Converges F R b d a S f →
      Converges R F d b c T f' → ∀ p, F.F.proj p = b → p ∈ Sm F → f' (f p) = p := by
    intro F R b d a c ha S T hS hTS f f' hf hf' p hp hs
    letI := F.geom.total_hausdorff
    have := neBot_Lf F b a ha hp
    obtain ⟨h1, h2, h3⟩ := hf p hp hs
    have hm : Tendsto (fun z : ℕ × F.T => (z.1, S z.1 z.2)) (Lf F a p) (Lf R c (f p)) := by
      refine tendsto_Lf R _ _ (tendsto_fst_Lf F a p) h3 ?_
      filter_upwards [eventually_Lf F a p] with z hz
      exact hS.proj _ _ hz
    have h4 := (hf' _ h1 h2).2.2.comp hm
    have h5 : Tendsto (fun z : ℕ × F.T => T z.1 (S z.1 z.2)) (Lf F a p) (𝓝 p) := by
      refine (tendsto_snd_Lf F a p).congr' ?_
      filter_upwards [eventually_Lf F a p] with z hz
      exact (hTS _ _ hz).symm
    exact tendsto_nhds_unique h4 h5
  have mk : ∀ (F R : CurveFamilyData g n) (b : F.B) (d : R.B), ∀ (f : F.T → R.T), (∀ p, F.F.proj p = b → p ∈ Sm F → R.F.proj (f p) = d) →
      ∃ Ft : (F.obj b).val.curve.N → (R.obj d).val.curve.N, ∀ z, mu F b z ∈ Sm F → mu R d (Ft z) = f (mu F b z) := by
    intro F R b d f h
    have hx : ∀ z : (F.obj b).val.curve.N, ∃ w : (R.obj d).val.curve.N, mu F b z ∈ Sm F → mu R d w = f (mu F b z) := by
      intro z
      by_cases hz : mu F b z ∈ Sm F
      · obtain ⟨w, hw⟩ := mu_surj R d (h _ (proj_mu F b z) hz)
        exact ⟨w, fun _ => hw⟩
      · exact ⟨(R.norm d).symm (Classical.choice (R.geom.norm d).surface.nonempty), fun h => absurd h hz⟩
    choose Ft hFt using hx
    exact ⟨Ft, hFt⟩
  obtain ⟨Ft, hFt⟩ := mk F R b d f fun p hp hs => (hf p hp hs).1
  obtain ⟨Gt, hGt⟩ := mk R F d b f' fun p hp hs => (hf' p hp hs).1
  have hFs : ∀ z ∉ B, Ft z ∉ D := by
    intro z hz
    rw [hBiff] at hz
    rw [hDiff]
    rw [hFt z hz]
    exact (hf _ (proj_mu F b z) hz).2.1
  have hGs : ∀ z ∉ D, Gt z ∉ B := by
    intro z hz
    rw [hDiff] at hz
    rw [hBiff]
    rw [hGt z hz]
    exact (hf' _ (proj_mu R d z) hz).2.1
  have hGF : ∀ z ∉ B, Gt (Ft z) = z := by
    intro z hz
    have hzs := (hBiff z).1 hz
    have hFzs := (hDiff _).1 (hFs z hz)
    have h1 : mu F b (Gt (Ft z)) = mu F b z := by
      rw [hGt _ hFzs, hFt z hzs]
      exact inv F R b d a c ha S T hS hTS f f' hf hf' _ (proj_mu F b z) hzs
    exact mu_smooth_unique F b ((hBiff _).1 (hGs _ (hFs z hz))) h1
  have hFG : ∀ z ∉ D, Ft (Gt z) = z := by
    intro z hz
    have hzs := (hDiff z).1 hz
    have hGzs := (hBiff _).1 (hGs z hz)
    have h1 : mu R d (Ft (Gt z)) = mu R d z := by
      rw [hFt _ hGzs, hGt z hzs]
      exact inv R F d b c a hc T S hT hST f' f hf' hf _ (proj_mu R d z) hzs
    exact mu_smooth_unique R d ((hDiff _).1 (hFs _ (hGs z hz))) h1
  have hFth : ∀ z ∉ B, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Ft z := fun z hz =>
    two_hol F R ha hS hf Ft hFt z ((hBiff z).1 hz)
  have hGth : ∀ z ∉ D, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Gt z := fun z hz =>
    two_hol R F hc hT hf' Gt hGt z ((hDiff z).1 hz)
  obtain ⟨Φ, hΦh, hΦ⟩ := two_extension hB hD Ft Gt hFth (fun z hz => (hGth z hz).continuousAt)
    hGs hGF
  obtain ⟨Ψ, hΨh, hΨ⟩ := two_extension hD hB Gt Ft hGth (fun z hz => (hFth z hz).continuousAt)
    hFs hFG
  have hΨΦ : ∀ z, Ψ (Φ z) = z := by
    have h : (fun z => Ψ (Φ z)) = id := by
      refine Continuous.ext_on (dense_compl_finite hB) (hΨh.continuous.comp hΦh.continuous)
        continuous_id fun z hz => ?_
      show Ψ (Φ z) = z
      rw [hΦ z hz, hΨ _ (hFs z hz), hGF z hz]
    exact fun z => congrFun h z
  have hΦB : ∀ z ∈ B, Φ z ∈ D := by
    intro z hz
    by_contra h
    have h1 := hΨΦ z
    rw [hΨ _ h] at h1
    exact hGs _ h (h1.symm ▸ hz)
  refine ⟨Φ, hΦh, fun z₁ => ?_⟩
  by_cases hz₁ : z₁ ∉ B
  · have hs := (hBiff z₁).1 hz₁
    rw [hΦ z₁ hz₁, hFt z₁ hs]
    exact (hf _ (proj_mu F b z₁) hs).2.2
  rw [not_not] at hz₁
  set p : F.T := mu F b z₁ with hpdef
  have hp : F.F.proj p = b := proj_mu F b z₁
  have hpn : p ∉ Sm F := fun h => (hBiff z₁).2 h hz₁
  set Q : Set R.T := mu R d '' D with hQ
  have hQf : Q.Finite := hD.image _
  set q₁ : R.T := mu R d (Φ z₁) with hq₁
  have hq₁Q : q₁ ∈ Q := mem_image_of_mem _ (hΦB _ hz₁)
  -- limit points of the images of points tending to the node are nodes
  have claim : ∀ O : Set R.T, IsOpen O → Q ⊆ O →
      ∀ᶠ z in Lf F a p, S z.1 z.2 ∈ O := by
    intro O hO hQO
    by_contra h
    set Gf := Lf F a p ⊓ 𝓟 {z | S z.1 z.2 ∉ O} with hGf
    have : Gf.NeBot := frequently_mem_iff_neBot.1 (not_eventually.1 h)
    have hle : Gf ≤ Lf F a p := inf_le_left
    have hout : ∀ᶠ z in Gf, S z.1 z.2 ∉ O := mem_inf_of_right (mem_principal_self _)
    obtain ⟨K, hK, hKb⟩ : ∃ K : Set R.B, IsCompact K ∧ K ∈ 𝓝 d := by
      haveI : LocallyCompactSpace R.B := ChartedSpace.locallyCompactSpace (BaseModel g n) R.B
      exact exists_compact_mem_nhds d
    have hcG : Tendsto (fun z : ℕ × F.T => R.F.proj (S z.1 z.2)) Gf (𝓝 d) := by
      refine (hc.comp ((tendsto_fst_Lf F a p).mono_left hle)).congr' ?_
      filter_upwards [(eventually_Lf F a p).filter_mono hle] with z hz
      exact (hS.proj _ _ hz).symm
    have hmem : ∀ᶠ z in Gf, S z.1 z.2 ∈ R.F.proj ⁻¹' K ∩ Oᶜ :=
      (hcG.eventually hKb).and hout
    have hcomp : IsCompact (R.F.proj ⁻¹' K ∩ Oᶜ) :=
      (R.proper K hK).inter_right hO.isClosed_compl
    obtain ⟨y, hy, hcl⟩ := exists_clusterPt_frequently hcomp hmem.frequently
    obtain ⟨u, hu, huy⟩ := (mapClusterPt_iff_ultrafilter).1 hcl
    have huL : (u : Filter (ℕ × F.T)) ≤ Lf F a p := hu.trans hle
    have hyb : R.F.proj y = d := by
      have h1 := (R.F.proj_continuous.tendsto y).comp huy
      exact tendsto_nhds_unique h1 (hcG.mono_left hu)
    have hyQ : y ∈ Q := by
      by_cases hys : y ∈ Sm R
      · have hm : Tendsto (fun z : ℕ × F.T => (z.1, S z.1 z.2)) (u : Filter (ℕ × F.T))
            (Lf R c y) := by
          refine tendsto_Lf R _ _ ((tendsto_fst_Lf F a p).mono_left huL) huy ?_
          filter_upwards [(eventually_Lf F a p).filter_mono huL] with z hz
          exact hS.proj _ _ hz
        have h4 := (hf' y hyb hys).2.2.comp hm
        have h5 : Tendsto (fun z : ℕ × F.T => T z.1 (S z.1 z.2)) (u : Filter (ℕ × F.T)) (𝓝 p) := by
          refine ((tendsto_snd_Lf F a p).mono_left huL).congr' ?_
          filter_upwards [(eventually_Lf F a p).filter_mono huL] with z hz
          exact (hTS _ _ hz).symm
        have e : f' y = p := tendsto_nhds_unique h4 h5
        exact absurd (e ▸ (hf' y hyb hys).2.1) hpn
      · obtain ⟨w, hw⟩ := mu_surj R d hyb
        refine ⟨w, ?_, hw⟩
        exact mem_branch R d (by rw [hw]; exact hys)
    exact hy.2 (hQO hyQ)
  rw [_root_.tendsto_nhds]
  intro s hso hqs
  obtain ⟨W, hW, hWd⟩ := hQf.t2_separation
  set W' : R.T → Set R.T := fun q => if q = q₁ then W q ∩ s else W q with hW'
  have hW'o : ∀ q, IsOpen (W' q) := by
    intro q
    by_cases h : q = q₁
    · simp only [hW', if_pos h]; exact (hW q).2.inter hso
    · simp only [hW', if_neg h]; exact (hW q).2
  have hW'W : ∀ q, W' q ⊆ W q := by
    intro q
    by_cases h : q = q₁
    · simp only [hW', if_pos h]; exact inter_subset_left
    · simp only [hW', if_neg h]; exact subset_rfl
  have hW'm : ∀ q ∈ Q, q ∈ W' q := by
    intro q _
    by_cases h : q = q₁
    · simp only [hW', if_pos h]; exact ⟨(hW q).1, h ▸ hqs⟩
    · simp only [hW', if_neg h]; exact (hW q).1
  have hq₁s : W' q₁ ⊆ s := by
    simp only [hW', if_pos rfl]; exact inter_subset_right
  set O : Set R.T := ⋃ q ∈ Q, W' q with hOdef
  have hOo : IsOpen O := isOpen_biUnion fun q _ => hW'o q
  have hQO : Q ⊆ O := fun q hq => mem_biUnion hq (hW'm q hq)
  obtain ⟨U, hU, hev⟩ := eventually_Lf_iff F (claim O hOo hQO)
  obtain ⟨m, α, β, hpα, hαp, hbβ, hβb, hform⟩ := exists_node F b hp hpn
  have h0 : (0 : ℂ × ℂ × (Fin m → ℂ)) ∈ α.target := hαp ▸ α.map_source hpα
  have h0U : α.target ∩ α.symm ⁻¹' interior U ∈ 𝓝 (0 : ℂ × ℂ × (Fin m → ℂ)) := by
    refine inter_mem (α.open_target.mem_nhds h0)
      ((α.continuousAt_symm h0).preimage_mem_nhds ?_)
    rw [← hαp, α.left_inv hpα]
    exact interior_mem_nhds.2 hU
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 h0U
  set ε : ℝ := δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεδ : ε ≤ δ := by rw [hεdef]; linarith
  set Nk : ℕ → Set F.T := fun k =>
    {y | y ∈ α.source ∧ ‖(α y).1‖ < ε ∧ ‖(α y).2.1‖ < ε ∧ F.F.proj y = a k} with hNk
  have hsmall : ∀ᶠ k in atTop, a k ∈ β.source ∧ ‖(β (a k)).2‖ < δ := by
    have hβ : Tendsto (fun k => β (a k)) atTop (𝓝 0) := by
      rw [← hβb]
      exact (β.continuousAt hbβ).tendsto.comp ha
    have h2 := hβ.snd_nhds.norm
    simp only [Prod.snd_zero, norm_zero] at h2
    exact (ha.eventually (β.open_source.mem_nhds hbβ)).and (h2.eventually (gt_mem_nhds hδ))
  -- a point of the smooth part near `z₁`
  have hmeet : ∀ᶠ k in atTop, ∃ y ∈ Nk k, S k y ∈ W' q₁ := by
    have := neBot_punctured z₁
    have h1 : ∀ᶠ z in 𝓝[≠] z₁, z ∉ B := by
      have h2 : ((B \ {z₁})ᶜ : Set N) ∈ 𝓝 z₁ :=
        (hB.subset diff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
      filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with w hw hne hwB
      exact hw ⟨hwB, hne⟩
    set V : Set F.T := α.source ∩ α ⁻¹' {v | ‖v.1‖ < ε ∧ ‖v.2.1‖ < ε} with hV
    have hVo : IsOpen V := α.isOpen_inter_preimage
      ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.fst.norm continuous_const))
    have hpV : p ∈ V := by
      refine ⟨hpα, ?_⟩
      show ‖(α p).1‖ < ε ∧ ‖(α p).2.1‖ < ε
      rw [hαp]
      simpa using hε
    have h2 : ∀ᶠ z in 𝓝 z₁, mu F b z ∈ V :=
      (contMDiff_mu F b).continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV)
    have h3 : ∀ᶠ z in 𝓝 z₁, mu R d (Φ z) ∈ W' q₁ :=
      ((contMDiff_mu R d).continuous.comp hΦh.continuous).continuousAt.preimage_mem_nhds
        ((hW'o q₁).mem_nhds (hW'm q₁ hq₁Q))
    obtain ⟨z, hzB, hzV, hzW⟩ :=
      (h1.and (nhdsWithin_le_nhds (h2.and h3))).exists
    have hzs := (hBiff z).1 hzB
    have hfz : f (mu F b z) ∈ W' q₁ := by
      rw [← hFt z hzs, ← hΦ z hzB]
      exact hzW
    obtain ⟨y, hy, hyf⟩ := exists_approx F b a ha (proj_mu F b z)
    have hyL := tendsto_Lf F (fun k => k) y tendsto_id hy hyf
    have h4 := (hf _ (proj_mu F b z) hzs).2.2.comp hyL
    filter_upwards [hyf, hy.eventually (hVo.mem_nhds hzV),
      h4.eventually ((hW'o q₁).mem_nhds hfz)] with k hk1 hk2 hk3
    exact ⟨y k, ⟨hk2.1, hk2.2.1, hk2.2.2, hk1⟩, hk3⟩
  have hneck : ∀ᶠ k in atTop, ∀ y ∈ Nk k, S k y ∈ W' q₁ := by
    filter_upwards [hsmall, hev, hmeet] with k hk hkU hkm
    have hball : ball (0 : ℂ × ℂ × (Fin m → ℂ)) δ ⊆ α.target := fun v hv => (hδU hv).1
    obtain ⟨heq, htar⟩ := neck_eq F hform hball hεδ hk.1 hk.2
    have hpre : IsPreconnected (Nk k) := by
      rw [show Nk k = _ from heq]
      refine (isPreconnected_neck hε _).image _ fun q hq => ?_
      have hc : ContinuousAt (fun q : ℂ × ℂ => (q.1, q.2, (β (a k)).2)) q :=
        continuous_fst.continuousAt.prod (continuous_snd.continuousAt.prod continuousAt_const)
      have h2 : ContinuousAt (fun q : ℂ × ℂ => α.symm (q.1, q.2, (β (a k)).2)) q :=
        Filter.Tendsto.comp (α.continuousAt_symm (htar q hq.1 hq.2.1)) hc
      exact h2.continuousWithinAt
    have hsubfib : Nk k ⊆ F.F.proj ⁻¹' {a k} := fun y hy => hy.2.2.2
    have himg : IsPreconnected (S k '' Nk k) := hpre.image _ ((hS.cont k).mono hsubfib)
    have hinO : S k '' Nk k ⊆ O := by
      rintro _ ⟨y, hy, rfl⟩
      refine hkU y ?_ hy.2.2.2
      have h1 : α y ∈ ball (0 : ℂ × ℂ × (Fin m → ℂ)) δ := by
        rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
        have h2 : (α y).2.2 = (β (a k)).2 := by
          have h3 := (hform y hy.1).2
          rw [hy.2.2.2] at h3
          exact (congrArg Prod.snd h3).symm
        rw [h2]
        exact max_lt (lt_of_lt_of_le hy.2.1 hεδ) (max_lt (lt_of_lt_of_le hy.2.2.1 hεδ) hk.2)
      have h4 := (hδU h1).2
      rw [mem_preimage, α.left_inv hy.1] at h4
      exact interior_subset h4
    have hsub : S k '' Nk k ⊆ W' q₁ := by
      obtain ⟨y, hy, hyW⟩ := hkm
      refine himg.subset_left_of_subset_union (hW'o q₁)
        (isOpen_biUnion (s := Q \ {q₁}) (f := W') fun q _ => hW'o q) ?_ ?_
        ⟨_, mem_image_of_mem _ hy, hyW⟩
      · refine disjoint_iUnion₂_right.2 fun q hq => ?_
        exact (hWd hq₁Q hq.1 (fun e => hq.2 (mem_singleton_iff.2 e.symm))).mono (hW'W _) (hW'W _)
      · intro t ht
        obtain ⟨q, hqQ, hqt⟩ := mem_iUnion₂.1 (hinO ht)
        by_cases hqq : q = q₁
        · exact Or.inl (hqq ▸ hqt)
        · exact Or.inr (mem_biUnion (show q ∈ Q \ {q₁} from ⟨hqQ, hqq⟩) hqt)
    exact fun y hy => hsub (mem_image_of_mem _ hy)
  show ∀ᶠ z in Lf F a p, S z.1 z.2 ∈ s
  have hnear : ∀ᶠ z in Lf F a p, z.2 ∈ α.source ∧ ‖(α z.2).1‖ < ε ∧ ‖(α z.2).2.1‖ < ε := by
    refine (tendsto_snd_Lf F a p).eventually (p := fun y => y ∈ α.source ∧ ‖(α y).1‖ < ε ∧
      ‖(α y).2.1‖ < ε) ?_
    have h1 : Tendsto α (𝓝 p) (𝓝 0) := by
      rw [← hαp]
      exact α.continuousAt hpα
    have h2 := h1.fst_nhds.norm
    have h3 := h1.snd_nhds.fst_nhds.norm
    simp only [Prod.fst_zero, Prod.snd_zero, norm_zero] at h2 h3
    exact Filter.Eventually.and (α.open_source.mem_nhds hpα)
      ((h2.eventually (gt_mem_nhds hε)).and (h3.eventually (gt_mem_nhds hε)))
  filter_upwards [hnear, (tendsto_fst_Lf F a p).eventually hneck, eventually_Lf F a p]
    with z hz1 hz2 hz3
  exact hq₁s (hz2 z.2 ⟨hz1.1, hz1.2.1, hz1.2.2, hz3⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation
