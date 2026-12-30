import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TwoLift

/-! Passage from normalization limits to the curve isomorphism. Two-family
variant of Node.IsomProper.Assembly.Basic 1389–1501.
Deligne–Mumford, Theorem 1.11, as used for Pardon 9.1.1.
The source family F over b and target family R over d are independent. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation


variable {g n : ℕ} (F R : CurveFamilyData g n)
variable (a : ℕ → F.B) (c : ℕ → R.B) (e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (R.obj (c k)).val)

/-- Convergence at smooth points produces an isomorphism of the central fibres. -/
theorem two_iso (b : F.B) (d : R.B) (ha : Tendsto a atTop (𝓝 b)) (hc : Tendsto c atTop (𝓝 d))
    (f : F.T → R.T) (f' : R.T → F.T) (hf : Converges F R b d a (Bim F R a c e) f)
    (hf' : Converges R F d b c (Bim R F c a (fun k => (e k).symm)) f') :
    ∃ γ : MarkedCurve.Iso (F.obj b).val (R.obj d).val, ∀ z,
      Tendsto (fun z : ℕ × F.T => Bim F R a c e z.1 z.2) (Lf F a (mu F b z))
        (𝓝 (R.realise d (γ.hom ((F.obj b).val.curve.ν z))).val) := by
  classical
  letI := F.geom.total_hausdorff
  letI := R.geom.total_hausdorff
  set S := Bim F R a c e with hSdef
  set T := Bim R F c a (fun k => (e k).symm) with hTdef
  set N := (F.obj b).val.curve.N with hN
  set M := (R.obj d).val.curve.N with hM


  have hS : BiFam F R a c S := fam_Bim F R a c e
  have hT : BiFam R F c a T := fam_Bim R F c a (fun k => (e k).symm)
  have hTS : ∀ k y, F.F.proj y = a k → T k (S k y) = y := Bim_symm F R a c e
  have hST : ∀ k y, R.F.proj y = c k → S k (T k y) = y := Bim_symm' F R a c e
  obtain ⟨Φ, hΦh, hΦ⟩ := two_lift F R b d a c ha hc S T hS hT hTS hST f f' hf hf'
  obtain ⟨Ψ, hΨh, hΨ⟩ := two_lift R F d b c a hc ha T S hT hS hST hTS f' f hf' hf
  -- the limits are inverse to each other on the curve
  have inv : ∀ (F R : CurveFamilyData g n) (b : F.B) (d : R.B), ∀ (a : ℕ → F.B) (c : ℕ → R.B), Tendsto a atTop (𝓝 b) → ∀ (S : ℕ → F.T → R.T) (T : ℕ → R.T → F.T), BiFam F R a c S →
      (∀ k y, F.F.proj y = a k → T k (S k y) = y) → ∀ (Φ : (F.obj b).val.curve.N → (R.obj d).val.curve.N) (Ψ : (R.obj d).val.curve.N → (F.obj b).val.curve.N),
      (∀ z, Tendsto (fun z : ℕ × F.T => S z.1 z.2) (Lf F a (mu F b z)) (𝓝 (mu R d (Φ z)))) →
      (∀ z, Tendsto (fun z : ℕ × R.T => T z.1 z.2) (Lf R c (mu R d z)) (𝓝 (mu F b (Ψ z)))) →
      ∀ z, mu F b (Ψ (Φ z)) = mu F b z := by
    intro F R b d a c ha S T hS hTS Φ Ψ hΦ hΨ z
    letI := F.geom.total_hausdorff
    have := neBot_Lf F b a ha (proj_mu F b z)
    have hm : Tendsto (fun w : ℕ × F.T => (w.1, S w.1 w.2)) (Lf F a (mu F b z))
        (Lf R c (mu R d (Φ z))) := by
      refine tendsto_Lf R _ _ (tendsto_fst_Lf F a _) (hΦ z) ?_
      filter_upwards [eventually_Lf F a (mu F b z)] with w hw
      exact hS.proj _ _ hw
    have h4 := (hΨ (Φ z)).comp hm
    have h5 : Tendsto (fun w : ℕ × F.T => T w.1 (S w.1 w.2)) (Lf F a (mu F b z))
        (𝓝 (mu F b z)) := by
      refine (tendsto_snd_Lf F a _).congr' ?_
      filter_upwards [eventually_Lf F a (mu F b z)] with w hw
      exact (hTS _ _ hw).symm
    exact tendsto_nhds_unique h4 h5
  have h1 := inv F R b d a c ha S T hS hTS Φ Ψ hΦ hΨ
  have h2 := inv R F d b c a hc T S hT hST Ψ Φ hΨ hΦ
  have glob : ∀ (F R : CurveFamilyData g n) (b : F.B) (d : R.B), ∀ (Φ : (F.obj b).val.curve.N → (R.obj d).val.curve.N) (Ψ : (R.obj d).val.curve.N → (F.obj b).val.curve.N), Continuous Φ → Continuous Ψ → (∀ z, mu F b (Ψ (Φ z)) = mu F b z) →
      ∀ z, Ψ (Φ z) = z := by
    intro F R b d Φ Ψ hΦc hΨc h z
    have h' : (fun z => Ψ (Φ z)) = id := by
      refine Continuous.ext_on (dense_compl_finite (finite_branch F b)) (hΨc.comp hΦc) continuous_id fun z hz => ?_
      have hs : mu F b z ∈ Sm F := by
        by_contra hn
        exact hz (mem_branch F b hn)
      exact (mu_smooth_unique F b hs (h z).symm).symm
    exact congrFun h' z
  have hΨΦ := glob F R b d Φ Ψ hΦh.continuous hΨh.continuous h1
  have hΦΨ := glob R F d b Ψ Φ hΨh.continuous hΦh.continuous h2
  -- well defined on the curve
  have wd : ∀ (F R : CurveFamilyData g n) (b : F.B) (d : R.B), ∀ (a : ℕ → F.B), Tendsto a atTop (𝓝 b) → ∀ (S : ℕ → F.T → R.T) (Φ : (F.obj b).val.curve.N → (R.obj d).val.curve.N),
      (∀ z, Tendsto (fun z : ℕ × F.T => S z.1 z.2) (Lf F a (mu F b z)) (𝓝 (mu R d (Φ z)))) →
      ∀ z w, (F.obj b).val.curve.ν z = (F.obj b).val.curve.ν w →
        (R.obj d).val.curve.ν (Φ z) = (R.obj d).val.curve.ν (Φ w) := by
    intro F R b d a ha S Φ hΦ z w h
    letI := R.geom.total_hausdorff
    have := neBot_Lf F b a ha (proj_mu F b z)
    have hzw : mu F b z = mu F b w := (mu_eq_iff F b z w).2 h
    exact (mu_eq_iff R d _ _).1 (tendsto_nhds_unique (hΦ z) (hzw ▸ hΦ w))
  have wdΦ := wd F R b d a ha S Φ hΦ
  have wdΨ := wd R F d b c hc T Ψ hΨ
  set ν := (F.obj b).val.curve.ν with hν
  set σ : (F.obj b).val.curve.C → N := Function.surjInv (F.obj b).val.curve.ν_surjective with hσ
  have hσν : ∀ x, ν (σ x) = x := Function.surjInv_eq (F.obj b).val.curve.ν_surjective
  set ν' := (R.obj d).val.curve.ν with hν'
  set σ' : (R.obj d).val.curve.C → M := Function.surjInv (R.obj d).val.curve.ν_surjective with hσ'
  have hσν' : ∀ x, ν' (σ' x) = x := Function.surjInv_eq (R.obj d).val.curve.ν_surjective
  let h : (F.obj b).val.curve.C ≃ (R.obj d).val.curve.C :=
    { toFun := fun x => ν' (Φ (σ x))
      invFun := fun x => ν (Ψ (σ' x))
      left_inv := fun x => by
        have e1 := wdΨ (σ' (ν' (Φ (σ x)))) (Φ (σ x)) (hσν' _)
        show ν (Ψ (σ' (ν' (Φ (σ x))))) = x
        rw [e1, hΨΦ, hσν]
      right_inv := fun x => by
        have e1 := wdΦ (σ (ν (Ψ (σ' x)))) (Ψ (σ' x)) (hσν _)
        show ν' (Φ (σ (ν (Ψ (σ' x))))) = x
        rw [e1, hΦΨ, hσν'] }
  have hhν : ∀ z, h (ν z) = ν' (Φ z) := fun z => wdΦ (σ (ν z)) z (hσν _)
  let Φd : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ M :=
    { toFun := Φ
      invFun := Ψ
      left_inv := hΨΦ
      right_inv := hΦΨ
      contMDiff_toFun := hΦh
      contMDiff_invFun := hΨh }
  have hmark : ∀ i, h ((F.obj b).val.mark i) = (R.obj d).val.mark i := by
    intro i
    obtain ⟨z, hz⟩ := (F.obj b).val.curve.ν_surjective ((F.obj b).val.mark i)
    have hμz : mu F b z = F.F.mark i b := by
      rw [mu, hz]
      exact F.mark b i
    have := neBot_Lf F b a ha (proj_mu F b z)
    have hmL : Tendsto (fun k => (k, F.F.mark i (a k))) atTop (Lf F a (mu F b z)) := by
      refine tendsto_Lf F (fun k => k) (fun k => F.F.mark i (a k)) tendsto_id ?_
        (Eventually.of_forall fun k => F.F.mark_section i (a k))
      rw [hμz]
      exact (F.F.mark_continuous i).tendsto b |>.comp ha
    have h3 := (hΦ z).comp hmL
    have h4 : Tendsto (fun k => S k (F.F.mark i (a k))) atTop (𝓝 (R.F.mark i d)) := by
      refine ((R.F.mark_continuous i).tendsto d |>.comp hc).congr fun k => ?_
      show R.F.mark i (c k) = Bim F R a c e k (F.F.mark i (a k))
      rw [← F.mark (a k) i, Bim_realise, (e k).hom_mark, R.mark]
    have h5 : mu R d (Φ z) = R.F.mark i d := tendsto_nhds_unique h3 h4
    rw [← hz]
    rw [hhν]
    apply (R.realise d).injective
    exact Subtype.ext (h5.trans (R.mark d i).symm)
  refine ⟨{ lift := Φd, hom := h, hom_ν := hhν, hom_mark := hmark }, fun z => ?_⟩
  have e1 : (R.realise d (h (ν z))).val = mu R d (Φ z) := by
    rw [hhν]
    rfl
  show Tendsto _ _ (𝓝 (R.realise d (h (ν z))).val)
  rw [e1]
  exact hΦ z

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation
