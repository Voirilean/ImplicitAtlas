import ImplicitAtlas.Specs.Full.GW.SmoothOrientReadouts

/-! The parameter-preserving implicit function used on a fibre disc.
This formulation also gives uniqueness in a product neighbourhood. -/
noncomputable section
open Filter Set Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem implicit_disc (G : E × ℂ → F) (x : E) (z : ℂ) (h0 : G (x,z) = 0)
    (hG : ContDiffAt ℝ 1 G (x,z))
    (hd : Function.Bijective (fderiv ℝ (fun w => G (x,w)) z)) :
    ∃ t : E → ℂ, t x = z ∧ ContDiffAt ℝ 1 t x ∧
      (∀ᶠ v in 𝓝 x, G (v,t v) = 0) ∧
      ∀ᶠ p in 𝓝 (x,z), G p = 0 → p.2 = t p.1 := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ F
  let L := fderiv ℝ G (x,z)
  let A := (ContinuousLinearMap.fst ℝ E ℂ).prod L
  let Φ : E × ℂ → E × F := fun p => (p.1,G p)
  have hs : HasStrictFDerivAt Φ A (x,z) :=
    (hasStrictFDerivAt_fst (𝕜 := ℝ)).prod (hG.hasStrictFDerivAt le_rfl)
  have hL : L.comp (ContinuousLinearMap.inr ℝ E ℂ) = fderiv ℝ (fun w => G (x,w)) z :=
    ((hG.hasStrictFDerivAt le_rfl).hasFDerivAt.comp z
      ((hasFDerivAt_const x z).prod (hasFDerivAt_id z))).fderiv.symm
  have hinj : Function.Injective A := by
    intro p q he
    have h1 : p.1 = q.1 := (congrArg (fun v : E × F => v.1) he)
    have h2 : L p = L q := (congrArg (fun v : E × F => v.2) he)
    have hpq : ContinuousLinearMap.inr ℝ E ℂ (p.2 - q.2) = p - q :=
      Prod.ext (by change 0 = p.1 - q.1; rw [h1,sub_self]) rfl
    refine Prod.ext h1 (sub_eq_zero.mp (hd.1 ?_))
    rw [← hL,map_zero,ContinuousLinearMap.comp_apply,hpq,map_sub,h2,sub_self]
  have hsurj : Function.Surjective A := by
    rintro ⟨v,y⟩
    obtain ⟨w,hw⟩ := hd.2 (y - L (v,0))
    rw [← hL,ContinuousLinearMap.comp_apply] at hw
    refine ⟨(v,w),Prod.ext rfl ?_⟩
    change L (v,w) = y
    have hsplit : (v,w) = (v,(0 : ℂ)) + ContinuousLinearMap.inr ℝ E ℂ w := by ext <;> simp
    rw [hsplit,map_add,hw,add_sub_cancel]
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  have hdΦ : HasStrictFDerivAt Φ e.toContinuousLinearMap (x,z) := hs
  let H := hdΦ.toPartialHomeomorph Φ
  have hsrc : (x,z) ∈ H.source := hdΦ.mem_toPartialHomeomorph_source
  have heq : H (x,z) = (x,0) := Prod.ext rfl h0
  have hleft : H.symm (x,0) = (x,z) := by rw [← heq,H.left_inv hsrc]
  have hΦ : ContDiffAt ℝ 1 Φ (x,z) := contDiffAt_fst.prod hG
  have hH : ContDiffAt ℝ 1 H.symm (x,0) := by
    rw [← heq]
    exact hΦ.to_localInverse hdΦ.hasFDerivAt le_rfl
  refine ⟨fun v => (H.symm (v,0)).2,congrArg Prod.snd hleft,
    contDiffAt_snd.comp x (hH.comp x (contDiffAt_id.prod contDiffAt_const)),?_,?_⟩
  · have ht : (x,(0 : F)) ∈ H.target := heq ▸ H.map_source hsrc
    have hv : Tendsto (fun v : E => (v,(0 : F))) (𝓝 x) (𝓝 (x,0)) :=
      tendsto_id.prod_mk_nhds tendsto_const_nhds
    filter_upwards [hv.eventually (H.open_target.eventually_mem ht)] with v hv'
    have h1 : (H.symm (v,0)).1 = v := congrArg Prod.fst (H.right_inv hv')
    have h2 : G (H.symm (v,0)) = 0 := congrArg Prod.snd (H.right_inv hv')
    exact (congrArg G (show (v,(H.symm (v,0)).2) = H.symm (v,0) from Prod.ext h1.symm rfl)).trans h2
  · filter_upwards [H.open_source.mem_nhds hsrc] with p hp
    intro hg
    have h : H p = (p.1,0) := Prod.ext rfl hg
    exact congrArg Prod.snd ((H.left_inv hp).symm.trans (congrArg H.symm h))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
