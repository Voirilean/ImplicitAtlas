import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.MatchedCharts.LocalProduct
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.MatchedCharts.CentralCoordinates

/-!
# Matched unit product charts at corresponding smooth points of isomorphic nodal fibres

The nodal analogue of the smooth matched-pair construction: at a smooth point `x ∉ nodes` of the
central fibre, take product charts of `F` at `(F.realise b x).val` and of `Q` at
`(Q.realise c (e.hom x)).val` (`exists_product_chart_at_smooth`), compare them by the biholomorphic
coordinate change of the central fibres at smooth points (`centralCoordinateChange_smooth_point`),
and rescale a disc to the unit disc on both sides.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

/-- Matched adapted product charts of radius one at corresponding smooth points of isomorphic
nodal central fibres. -/
theorem existsMatchedPair_nodal :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∀ (x : (F.obj b).val.curve.C), x ∉ (F.obj b).val.curve.nodes →
    ∃ (V : Set F.B) (V' : Set Q.B) (W : Set F.T) (W' : Set Q.T)
      (φ : F.T → ℂ) (φ' : Q.T → ℂ)
      (ψ : ℂ → F.B → F.T) (ψ' : ℂ → Q.B → Q.T),
    (IsOpen V ∧ b ∈ V ∧ IsOpen W ∧ W ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
        ψ z t ∈ W ∧ F.F.proj (ψ z t) = t ∧ φ (ψ z t) = z) ∧
      (∀ y ∈ W, φ y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ (φ y) (F.F.proj y) = y)) ∧
    (IsOpen V' ∧ c ∈ V' ∧ IsOpen W' ∧ W' ⊆ Q.F.proj ⁻¹' V' ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ' W' ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × Q.B => ψ' p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
        ψ' z t ∈ W' ∧ Q.F.proj (ψ' z t) = t ∧ φ' (ψ' z t) = z) ∧
      (∀ y ∈ W', φ' y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' (φ' y) (Q.F.proj y) = y)) ∧
    ψ 0 b = (F.realise b x).val ∧
    ψ' 0 c = (Q.realise c (e.hom x)).val ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ y : (F.obj b).val.curve.C,
      (F.realise b y).val = ψ z b → (Q.realise c (e.hom y)).val = ψ' z c) ∧
    (∀ k : Fin n, (F.obj b).val.mark k = x →
       (∀ t ∈ V, ψ 0 t = F.F.mark k t) ∧
       (∀ t ∈ V', ψ' 0 t = Q.F.mark k t)) ∧
    (∀ k : Fin n, (F.obj b).val.mark k ≠ x →
       (∀ t ∈ V, F.F.mark k t ∉ W) ∧
       (∀ t ∈ V', Q.F.mark k t ∉ W')) := by
  intro g n hst F b Q c e x hx
  have hxF : (F.realise b x).val ∈
      F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) :=
    (mem_smoothLocus_iff_not_mem_nodes F b x).2 hx
  have hxnodes' : e.hom x ∉ (Q.obj c).val.curve.nodes := by
    intro hmem
    exact hx ((e.mem_nodes_iff x).1 hmem)
  have hxQ : (Q.realise c (e.hom x)).val ∈
      Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) :=
    (mem_smoothLocus_iff_not_mem_nodes Q c (e.hom x)).2 hxnodes'
  have hpx : F.F.proj (F.realise b x).val = b := (F.realise b x).2
  have hpx' : Q.F.proj (Q.realise c (e.hom x)).val = c := (Q.realise c (e.hom x)).2
  obtain ⟨r, V, W, φ, ψ, hr, hVo, hbV, hWo, hxW, hWV, hφ, hψ, h1, h2, hφx, hm, hnm⟩ :=
    exists_product_chart_at_smooth g n hst F b (F.realise b x).val hpx hxF
  obtain ⟨r', V', W', φ', ψ', hr', hVo', hbV', hWo', hxW', hWV', hφ', hψ', h1', h2', hφx', hm',
    hnm'⟩ := exists_product_chart_at_smooth g n hst Q c (Q.realise c (e.hom x)).val hpx' hxQ
  have hc1 : ψ 0 b = (F.realise b x).val := by
    have h := (h2 _ hxW).2
    rwa [hφx, hpx] at h
  have hc1' : ψ' 0 c = (Q.realise c (e.hom x)).val := by
    have h := (h2' _ hxW').2
    rwa [hφx', hpx'] at h
  obtain ⟨h, h0s, h00, hsr, htr, hh, hhs, hmatch⟩ :=
    centralCoordinateChange_smooth_point g n F b Q c e x hx r r' V V' W W' φ φ' ψ ψ' hr hr'
      ⟨hVo, hbV, hWo, hWV, hφ, hψ, h1, h2⟩ ⟨hVo', hbV', hWo', hWV', hφ', hψ', h1', h2'⟩ hc1 hc1'
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp h.open_source 0 h0s
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hnδ : ‖(δ : ℂ)‖ = δ := by
    simp [abs_of_pos hδ]
  have hδmem : ∀ z ∈ Metric.ball (0 : ℂ) 1, (δ : ℂ) * z ∈ Metric.ball (0 : ℂ) δ := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, hnδ]
    exact mul_lt_of_lt_one_right hδ hz
  have hdivmem : ∀ w ∈ Metric.ball (0 : ℂ) δ, w / (δ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_div, hnδ, div_lt_one hδ]
    exact hw
  have hmul : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : ℂ => (δ : ℂ) * w) :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hdiv : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : ℂ => w / (δ : ℂ)) :=
    (contDiff_id.div_const _).contMDiff
  have hhm : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h h.source := hh.contMDiffOn
  have hhsm : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h.symm h.target := hhs.contMDiffOn
  have hO : IsOpen (h.target ∩ h.symm ⁻¹' Metric.ball (0 : ℂ) δ) :=
    h.symm.isOpen_inter_preimage Metric.isOpen_ball
  refine ⟨V, V', W ∩ φ ⁻¹' Metric.ball 0 δ,
    W' ∩ φ' ⁻¹' (h.target ∩ h.symm ⁻¹' Metric.ball 0 δ),
    fun y => φ y / δ, fun y => h.symm (φ' y) / δ,
    fun z t => ψ (δ * z) t, fun z t => ψ' (h (δ * z)) t,
    ⟨hVo, hbV, hφ.continuousOn.isOpen_inter_preimage hWo Metric.isOpen_ball,
      inter_subset_left.trans hWV, ?_, ?_, ?_, ?_⟩,
    ⟨hVo', hbV', hφ'.continuousOn.isOpen_inter_preimage hWo' hO,
      inter_subset_left.trans hWV', ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdiv.comp_contMDiffOn (hφ.mono inter_subset_left)
  · have hinner : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
        (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) ω (fun p : ℂ × F.B => ((δ : ℂ) * p.1, p.2)) :=
      (hmul.comp contMDiff_fst).prod_mk contMDiff_snd
    exact hψ.comp hinner.contMDiffOn fun p hp => ⟨hsr (hsub (hδmem _ hp.1)), hp.2⟩
  · intro z hz t ht
    obtain ⟨k1, k2, k3⟩ := h1 _ (hsr (hsub (hδmem z hz))) t ht
    refine ⟨⟨k1, ?_⟩, k2, ?_⟩
    · show φ (ψ (δ * z) t) ∈ Metric.ball (0 : ℂ) δ
      rw [k3]
      exact hδmem z hz
    · show φ (ψ (δ * z) t) / δ = z
      rw [k3]
      exact mul_div_cancel_left₀ z hδ'
  · intro y hy
    refine ⟨hdivmem _ hy.2, ?_⟩
    show ψ (δ * (φ y / δ)) (F.F.proj y) = y
    rw [mul_div_cancel₀ _ hδ']
    exact (h2 y hy.1).2
  · exact hdiv.comp_contMDiffOn
      (hhsm.comp (hφ'.mono inter_subset_left) fun y hy => hy.2.1)
  · have hinner : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
        (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) ω (fun p : ℂ × Q.B => (h (δ * p.1), p.2))
        (Metric.ball (0 : ℂ) 1 ×ˢ V') :=
      (hhm.comp (hmul.comp contMDiff_fst).contMDiffOn
        fun p hp => hsub (hδmem _ hp.1)).prod_mk contMDiff_snd.contMDiffOn
    exact hψ'.comp hinner fun p hp => ⟨htr (h.map_source (hsub (hδmem _ hp.1))), hp.2⟩
  · intro z hz t ht
    have hs := hsub (hδmem z hz)
    have htg := h.map_source hs
    obtain ⟨k1, k2, k3⟩ := h1' _ (htr htg) t ht
    refine ⟨⟨k1, ?_⟩, k2, ?_⟩
    · show φ' (ψ' (h (δ * z)) t) ∈ h.target ∩ h.symm ⁻¹' Metric.ball (0 : ℂ) δ
      rw [k3]
      refine ⟨htg, ?_⟩
      show h.symm (h (δ * z)) ∈ Metric.ball (0 : ℂ) δ
      rw [h.left_inv hs]
      exact hδmem z hz
    · show h.symm (φ' (ψ' (h (δ * z)) t)) / δ = z
      rw [k3, h.left_inv hs]
      exact mul_div_cancel_left₀ z hδ'
  · intro y hy
    refine ⟨hdivmem _ hy.2.2, ?_⟩
    show ψ' (h (δ * (h.symm (φ' y) / δ))) (Q.F.proj y) = y
    rw [mul_div_cancel₀ _ hδ', h.right_inv hy.2.1]
    exact (h2' y hy.1).2
  · show ψ (δ * 0) b = (F.realise b x).val
    rw [mul_zero]
    exact hc1
  · show ψ' (h (δ * 0)) c = (Q.realise c (e.hom x)).val
    rw [mul_zero, h00]
    exact hc1'
  · intro z hz y hy
    exact hmatch _ (hsub (hδmem z hz)) y hy
  · intro k hk
    have hF : F.F.mark k b = (F.realise b x).val := by
      rw [← F.mark b k, hk]
    have hQ : Q.F.mark k c = (Q.realise c (e.hom x)).val := by
      rw [← Q.mark c k, ← e.hom_mark k, hk]
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · show ψ (δ * 0) t = F.F.mark k t
      rw [mul_zero]
      exact hm k hF t ht
    · show ψ' (h (δ * 0)) t = Q.F.mark k t
      rw [mul_zero, h00]
      exact hm' k hQ t ht
  · intro k hk
    have hF : F.F.mark k b ≠ (F.realise b x).val := fun h' =>
      hk ((F.realise b).injective (Subtype.ext ((F.mark b k).trans h')))
    have hQ : Q.F.mark k c ≠ (Q.realise c (e.hom x)).val := fun h' => by
      have k1 : (Q.obj c).val.mark k = e.hom x :=
        (Q.realise c).injective (Subtype.ext ((Q.mark c k).trans h'))
      rw [← e.hom_mark k] at k1
      exact hk (e.hom.injective k1)
    exact ⟨fun t ht hW => hnm k hF t ht hW.1, fun t ht hW => hnm' k hQ t ht hW.1⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

end
