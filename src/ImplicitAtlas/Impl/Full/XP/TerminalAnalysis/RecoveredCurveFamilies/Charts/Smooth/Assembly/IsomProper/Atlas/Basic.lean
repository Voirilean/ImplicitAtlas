import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Atlas
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.ProductCharts.Basic

/-!
# A disc atlas depending continuously on the base point

Deligne–Mumford, *The irreducibility of the space of curves of given genus*, §1.  Near a node-free
fibre the product charts of the family, rescaled to radius `4`, give a disc atlas of the
normalization of every nearby fibre, with parametrisations depending continuously on the base.
-/

noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
  (exists_product_chart exists_analytic_chart)

variable {g n : ℕ}

/-- The map from the normalization of the object over `a` to the total space. -/
def fibreMap (F : CurveFamilyData g n) (a : F.B) (z : (F.obj a).val.curve.N) : F.T :=
  (F.realise a ((F.obj a).val.curve.ν z)).val

theorem fibreMap_eq (F : CurveFamilyData g n) (a : F.B) (z : (F.obj a).val.curve.N) :
    fibreMap F a z = ((F.geom.norm a).ν (F.norm a z)).val := by
  unfold fibreMap
  rw [F.descent]

theorem contMDiff_fibreMap (F : CurveFamilyData g n) (a : F.B) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fibreMap F a) := by
  have h : fibreMap F a = (fun w => ((F.geom.norm a).ν w).val) ∘ (F.norm a) :=
    funext (fibreMap_eq F a)
  rw [h]
  exact (F.holNorm a).comp (F.norm a).contMDiff

theorem proj_fibreMap (F : CurveFamilyData g n) (a : F.B) (z : (F.obj a).val.curve.N) :
    F.F.proj (fibreMap F a z) = a :=
  (F.realise a ((F.obj a).val.curve.ν z)).property

theorem injective_fibreMap (F : CurveFamilyData g n) (a : F.B)
    (hn : (F.obj a).val.curve.nodes = ∅) : Function.Injective (fibreMap F a) := by
  intro z w h
  have h1 := (F.realise a).injective (Subtype.ext h)
  by_contra hne
  have h2 : (F.obj a).val.curve.ν z ∈ (F.obj a).val.curve.nodes := ⟨z, w, hne, rfl, h1.symm⟩
  rw [hn] at h2
  exact h2

theorem exists_fibreMap_eq (F : CurveFamilyData g n) (a : F.B) (y : F.T) (hy : F.F.proj y = a) :
    ∃ z, fibreMap F a z = y := by
  obtain ⟨z, hz⟩ := (F.obj a).val.curve.ν_surjective ((F.realise a).symm ⟨y, hy⟩)
  refine ⟨z, ?_⟩
  unfold fibreMap
  rw [hz, Homeomorph.apply_symm_apply]

/-- The fibre map is a holomorphic immersion. -/
theorem injective_mfderiv_fibreMap (F : CurveFamilyData g n) (a : F.B)
    (z₀ : (F.obj a).val.curve.N) :
    Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (fibreMap F a) z₀) := by
  let s := F.norm a z₀
  let G : (F.geom.norm a).surface.carrier → F.T := fun w => ((F.geom.norm a).ν w).val
  have h1 : (1 : WithTop ℕ∞) ≤ ω := le_top
  have hG : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) G s :=
    (F.holNorm a s).mdifferentiableAt h1
  have hN : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm a) z₀ :=
    ((F.norm a).contMDiff z₀).mdifferentiableAt h1
  have hNs : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm a).symm s :=
    ((F.norm a).symm.contMDiff s).mdifferentiableAt h1
  have hGinj : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) G s) := by
    have hr := (F.geom.norm a).immersion s
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) G s
        ((show ℂ →L[ℂ] TotalModel g n from
          mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) G s).restrictScalars ℝ) := by
      refine ⟨hG.hasMFDerivAt.1, ?_⟩
      have h := hG.hasMFDerivAt.2
      simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h ⊢
      exact h.restrictScalars ℝ
    change Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) G s) at hr
    rw [h2.mfderiv] at hr
    exact hr
  have hNinj : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm a) z₀) := by
    have hid : (F.norm a).symm ∘ (F.norm a) = id := funext (F.norm a).symm_apply_apply
    have hc : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (id : (F.obj a).val.curve.N → (F.obj a).val.curve.N) z₀ =
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm a).symm s).comp
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm a) z₀) := by
      rw [← hid]
      exact mfderiv_comp z₀ hNs hN
    rw [mfderiv_id] at hc
    intro u v huv
    have hu := congrArg (fun L => L u) hc
    have hv := congrArg (fun L => L v) hc
    simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.coe_comp',
      Function.comp_apply] at hu hv
    exact hu.trans ((congrArg _ huv).trans hv.symm)
  have h : fibreMap F a = G ∘ (F.norm a) := funext (fibreMap_eq F a)
  have hc := mfderiv_comp z₀ hG hN
  rw [h]
  intro u v huv
  apply hNinj
  apply hGinj
  have e := congrArg (fun L => L u) hc
  have e' := congrArg (fun L => L v) hc
  exact e.symm.trans (huv.trans e')

/-- A continuous map into a curve which is holomorphic after composition with a holomorphic
immersion is holomorphic. -/
theorem contMDiffAt_of_immersion {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) ω N] {m : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin m → ℂ) M] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω M] {ι : N → M}
    (hι : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin m → ℂ) ω ι) {f : ℂ → N} {w₀ : ℂ}
    (hinj : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin m → ℂ) ι (f w₀)))
    (hf : ContinuousAt f w₀) (hc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin m → ℂ) ω (ι ∘ f) w₀) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f w₀ := by
  have h1 : (1 : WithTop ℕ∞) ≤ ω := le_top
  let z₀ := f w₀
  let cz := chartAt ℂ z₀
  let cm := chartAt (Fin m → ℂ) (ι z₀)
  let u₀ := cz z₀
  let gm : ℂ → (Fin m → ℂ) := fun u => cm (ι (cz.symm u))
  have hgm : ContDiffAt ℂ ω gm u₀ := by
    have h := (contMDiffAt_iff.mp (hι z₀)).2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id] at h
    exact h.contDiffAt univ_mem
  have hinj' : Function.Injective (fderiv ℂ gm u₀) := by
    have hd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin m → ℂ) ι z₀ := (hι z₀).mdifferentiableAt h1
    have h := hd.mfderiv
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ] at h
    have hs : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin m → ℂ) ι z₀) := hinj
    rw [h] at hs
    exact hs
  have hv : fderiv ℂ gm u₀ 1 ≠ 0 := by
    intro h
    exact one_ne_zero (hinj' (h.trans (map_zero (fderiv ℂ gm u₀)).symm))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  let ℓ : (Fin m → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  let k : ℂ → ℂ := fun u => ℓ (gm u)
  have hk : ContDiffAt ℂ ω k u₀ := ℓ.contDiff.contDiffAt.comp u₀ hgm
  have hkd : HasDerivAt k ((fderiv ℂ gm u₀ 1) j) u₀ :=
    ℓ.hasFDerivAt.comp_hasDerivAt u₀ (hgm.differentiableAt h1).hasFDerivAt.hasDerivAt
  have hj0 : (fderiv ℂ gm u₀ 1) j ≠ 0 := hj
  obtain ⟨Φ, hu, hΦ, _, hΦs⟩ := exists_analytic_chart k u₀ hk
    (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hj0)) (hkd.hasFDerivAt_equiv hj0)
  have hcf : ContDiffAt ℂ ω (fun w => cm (ι (f w))) w₀ := by
    have h := (contMDiffAt_iff.mp hc).2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id] at h
    exact h.contDiffAt univ_mem
  have hsrc : ∀ᶠ w in 𝓝 w₀, f w ∈ cz.source :=
    hf.preimage_mem_nhds (cz.open_source.mem_nhds (mem_chart_source ℂ z₀))
  have hcont : ContinuousAt (fun w => cz (f w)) w₀ :=
    ContinuousAt.comp (g := cz) (cz.continuousAt (mem_chart_source ℂ z₀)) hf
  have hΦsrc : ∀ᶠ w in 𝓝 w₀, cz (f w) ∈ Φ.source :=
    hcont.preimage_mem_nhds (Φ.open_source.mem_nhds hu)
  have heq : (fun w => cz (f w)) =ᶠ[𝓝 w₀] fun w => Φ.symm (ℓ (cm (ι (f w)))) := by
    filter_upwards [hsrc, hΦsrc] with w hw hw'
    have e : Φ (cz (f w)) = ℓ (cm (ι (f w))) := by
      rw [hΦ]
      show ℓ (cm (ι (cz.symm (cz (f w))))) = ℓ (cm (ι (f w)))
      rw [cz.left_inv hw]
    rw [← e, Φ.left_inv hw']
  have hval : ℓ (cm (ι (f w₀))) = Φ u₀ := by
    rw [hΦ]
    show ℓ (cm (ι z₀)) = ℓ (cm (ι (cz.symm (cz z₀))))
    rw [cz.left_inv (mem_chart_source ℂ z₀)]
  have hsm : ContDiffAt ℂ ω (fun w => cz (f w)) w₀ := by
    have ht : ℓ (cm (ι (f w₀))) ∈ Φ.target := hval ▸ Φ.map_source hu
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    exact (hΦs _ ht).comp w₀ (ℓ.contDiff.contDiffAt.comp w₀ hcf)
  rw [contMDiffAt_iff]
  refine ⟨hf, ?_⟩
  simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id]
  exact hsm.contDiffWithinAt

/-- Near a base point of a smooth family there is a disc atlas of the nearby fibres with a fixed
index set and parametrisations depending continuously on the base point. -/
theorem uniform_disc_atlas :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (∀ x : F.B, (F.obj x).val.curve.nodes = ∅) →
      ∃ (V : Set F.B) (m : ℕ) (Ψ : Fin m → ℂ → F.B → F.T), IsOpen V ∧ b ∈ V ∧
        (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V)) ∧
        ∀ a ∈ V, ∃ A : HoloAtlas (F.obj a).val.curve.N, ∃ σ : A.J ≃ Fin m,
          ∀ j, ∀ w ∈ ball (0 : ℂ) 4,
            (F.realise a ((F.obj a).val.curve.ν (A.ψ j w))).val = Ψ (σ j) w a := by
  intro g n hg F b hn
  classical
  letI := F.geom.total_hausdorff
  letI := F.geom.base_hausdorff
  haveI : LocallyCompactSpace F.B := ChartedSpace.locallyCompactSpace (BaseModel g n) F.B
  have hx : ∀ x : {y : F.T // F.F.proj y = b}, _ :=
    fun x => exists_product_chart g n hg F b (hn b) x.1 x.2
  choose r V W φ ψ hr hVo hbV hWo hxW _hWV hφ hψ hmaps hleft hφx _ _ using hx
  have hr4 : ∀ x, (0 : ℝ) < r x / 4 := fun x => by have := hr x; positivity
  have hrC : ∀ x, (r x : ℂ) ≠ 0 := fun x => by exact_mod_cast (hr x).ne'
  let U : {y : F.T // F.F.proj y = b} → Set F.T :=
    fun x => W x ∩ (φ x) ⁻¹' ball 0 (r x / 4)
  have hUo : ∀ x, IsOpen (U x) := fun x =>
    (hφ x).continuousOn.isOpen_inter_preimage (hWo x) isOpen_ball
  have hK : IsCompact (F.F.proj ⁻¹' {b}) := F.proper _ isCompact_singleton
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo (fun y hy => by
    refine mem_iUnion.mpr ⟨⟨y, hy⟩, hxW _, ?_⟩
    show φ ⟨y, hy⟩ y ∈ ball (0:ℂ) _
    rw [hφx ⟨y, hy⟩]
    exact mem_ball_self (hr4 _))
  have hpm : IsProperMap F.F.proj :=
    isProperMap_iff_isCompact_preimage.mpr ⟨F.F.proj_continuous, fun K hK => F.proper K hK⟩
  let C : Set F.T := (⋃ x ∈ t, U x)ᶜ
  have hC : IsClosed (F.F.proj '' C) :=
    hpm.isClosedMap C (isOpen_biUnion fun x _ => hUo x).isClosed_compl
  have hbC : b ∉ F.F.proj '' C := by
    rintro ⟨y, hy, hyb⟩
    exact hy (ht hyb)
  let V₀ : Set F.B := (F.F.proj '' C)ᶜ ∩ ⋂ x ∈ t, V x
  have hV₀ : IsOpen V₀ :=
    hC.isOpen_compl.inter (isOpen_biInter_finset fun x _ => hVo x)
  have hbV₀ : b ∈ V₀ := ⟨hbC, mem_iInter₂.mpr fun x _ => hbV x⟩
  have hVx : ∀ a ∈ V₀, ∀ x ∈ t, a ∈ V x := fun a ha x hxt => mem_iInter₂.mp ha.2 x hxt
  have hmem : ∀ x, ∀ w ∈ ball (0:ℂ) 4, ((r x / 4 : ℝ) : ℂ) * w ∈ ball (0:ℂ) (r x) := by
    intro x w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr4 x).le]
    calc r x / 4 * ‖w‖ < r x / 4 * 4 := mul_lt_mul_of_pos_left hw (hr4 x)
      _ = r x := by ring
  let e : t ≃ Fin t.card := t.equivFin
  let Ψ : Fin t.card → ℂ → F.B → F.T :=
    fun j w a => ψ (e.symm j).1 (((r (e.symm j).1 / 4 : ℝ) : ℂ) * w) a
  refine ⟨V₀, t.card, Ψ, hV₀, hbV₀, fun j => ?_, fun a ha => ?_⟩
  · let x := (e.symm j).1
    have hxt : x ∈ t := (e.symm j).2
    have hm : Continuous fun q : ℂ × F.B => (((r x / 4 : ℝ) : ℂ) * q.1, q.2) :=
      (continuous_const.mul continuous_fst).prod_mk continuous_snd
    exact (hψ x).continuousOn.comp hm.continuousOn
      (fun q hq => ⟨hmem x q.1 hq.1, hVx q.2 hq.2 x hxt⟩)
  haveI : ConnectedSpace (F.obj a).val.curve.C := (F.obj a).val.curve.connected
  haveI : Nonempty (F.obj a).val.curve.N := by
    obtain ⟨c⟩ := (inferInstance : Nonempty (F.obj a).val.curve.C)
    obtain ⟨z, _⟩ := (F.obj a).val.curve.ν_surjective c
    exact ⟨z⟩
  let ι := fibreMap F a
  have hι : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω ι := contMDiff_fibreMap F a
  have hιc : Continuous ι := hι.continuous
  have hιi : Function.Injective ι := injective_fibreMap F a (hn a)
  let P : t → ℂ → (F.obj a).val.curve.N :=
    fun j w => Function.invFun ι (ψ j.1 (((r j.1 / 4 : ℝ) : ℂ) * w) a)
  let Q : t → (F.obj a).val.curve.N → ℂ := fun j y => φ j.1 (ι y) * (4 / (r j.1 : ℂ))
  have hP : ∀ j : t, ∀ w ∈ ball (0:ℂ) 4, ι (P j w) = ψ j.1 (((r j.1 / 4 : ℝ) : ℂ) * w) a := by
    intro j w hw
    apply Function.invFun_eq
    exact exists_fibreMap_eq F a _ (hmaps j.1 _ (hmem j.1 w hw) a (hVx a ha j.1 j.2)).2.1
  have hcancel : ∀ x : {y : F.T // F.F.proj y = b}, ∀ w : ℂ,
      ((r x / 4 : ℝ) : ℂ) * w * (4 / (r x : ℂ)) = w := by
    intro x w
    have h := hrC x
    push_cast
    field_simp
  have hcancel' : ∀ x : {y : F.T // F.F.proj y = b}, ∀ w : ℂ,
      ((r x / 4 : ℝ) : ℂ) * (w * (4 / (r x : ℂ))) = w := by
    intro x w
    rw [← mul_assoc]
    exact hcancel x w
  have hQP : ∀ j : t, ∀ w ∈ ball (0:ℂ) 4, Q j (P j w) = w := by
    intro j w hw
    show φ j.1 (ι (P j w)) * (4 / (r j.1 : ℂ)) = w
    rw [hP j w hw, (hmaps j.1 _ (hmem j.1 w hw) a (hVx a ha j.1 j.2)).2.2]
    exact hcancel j.1 w
  have hW : ∀ j : t, ∀ w ∈ ball (0:ℂ) 4, ι (P j w) ∈ W j.1 := by
    intro j w hw
    rw [hP j w hw]
    exact (hmaps j.1 _ (hmem j.1 w hw) a (hVx a ha j.1 j.2)).1
  have hback : ∀ j : t, ∀ y : (F.obj a).val.curve.N, ι y ∈ W j.1 → Q j y ∈ ball (0:ℂ) 4 →
      P j (Q j y) = y := by
    intro j y hy hQ
    apply hιi
    rw [hP j _ hQ]
    show ψ j.1 (((r j.1 / 4 : ℝ) : ℂ) * (φ j.1 (ι y) * (4 / (r j.1 : ℂ)))) a = ι y
    rw [hcancel']
    have h := (hleft j.1 (ι y) hy).2
    rwa [show F.F.proj (ι y) = a from proj_fibreMap F a y] at h
  have himg : ∀ j : t, ∀ O : Set ℂ, IsOpen O → O ⊆ ball 0 4 → IsOpen (P j '' O) := by
    intro j O hO hOs
    have hset : P j '' O =
        ι ⁻¹' (W j.1 ∩ (fun y => φ j.1 y * (4 / (r j.1 : ℂ))) ⁻¹' O) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨hW j w (hOs hw), ?_⟩
        show Q j (P j w) ∈ O
        rw [hQP j w (hOs hw)]
        exact hw
      · rintro ⟨hy, hyO⟩
        exact ⟨Q j y, hyO, hback j y hy (hOs hyO)⟩
    rw [hset]
    exact (((hφ j.1).continuousOn.mul continuousOn_const).isOpen_inter_preimage
      (hWo j.1) hO).preimage hιc
  have hPψ : ∀ j : t, ContinuousOn (fun w => ψ j.1 (((r j.1 / 4 : ℝ) : ℂ) * w) a)
      (ball 0 4) := by
    intro j
    have hm : Continuous fun w : ℂ => (((r j.1 / 4 : ℝ) : ℂ) * w, a) :=
      (continuous_const.mul continuous_id).prod_mk continuous_const
    exact (hψ j.1).continuousOn.comp hm.continuousOn
      (fun w hw => ⟨hmem j.1 w hw, hVx a ha j.1 j.2⟩)
  have hemb := hιc.isClosedEmbedding hιi
  have hPc : ∀ j : t, ContinuousOn (P j) (ball 0 4) := by
    intro j
    rw [hemb.isEmbedding.isInducing.continuousOn_iff]
    exact (hPψ j).congr (fun w hw => hP j w hw)
  have hPs : ∀ j : t, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (P j) (ball 0 4) := by
    intro j w hw
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hm : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) ω
        fun z : ℂ => (((r j.1 / 4 : ℝ) : ℂ) * z, a) :=
      (contDiff_const.mul contDiff_id).contMDiff.prod_mk contMDiff_const
    have hs : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
        (fun z => ψ j.1 (((r j.1 / 4 : ℝ) : ℂ) * z) a) (ball 0 4) :=
      (hψ j.1).comp hm.contMDiffOn (fun z hz => ⟨hmem j.1 z hz, hVx a ha j.1 j.2⟩)
    refine contMDiffAt_of_immersion (m := 3*g + n - 3 + 1) hι
      (injective_mfderiv_fibreMap F a _)
      ((hPc j).continuousAt (isOpen_ball.mem_nhds hw)) ?_
    refine (hs.contMDiffAt (isOpen_ball.mem_nhds hw)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact hP j z hz
  have hQs : ∀ j : t, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Q j) (P j '' ball 0 4) := by
    intro j
    have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => φ j.1 (ι y)) (P j '' ball 0 4) := by
      refine (hφ j.1).comp hι.contMDiffOn ?_
      rintro y ⟨w, hw, rfl⟩
      exact hW j w hw
    have h2 : ContDiff ℂ ω (fun z : ℂ => z * (4 / (r j.1 : ℂ))) :=
      contDiff_id.mul contDiff_const
    exact h2.contMDiff.comp_contMDiffOn h1
  refine ⟨{
    J := t
    ψ := P
    κ := Q
    κψ := hQP
    cont := hPc
    openImage := himg
    holo := fun f hf i j w hw hfw => ?_
    cover := fun y => ?_
    ψ_smooth := hPs
    κ_smooth := hQs }, e, fun j w hw => ?_⟩
  · have ho : IsOpen (P j '' ball 0 4) := himg j _ isOpen_ball Subset.rfl
    have h1 := (hPs i).contMDiffAt (isOpen_ball.mem_nhds hw)
    have h2 := (hQs j).contMDiffAt (ho.mem_nhds hfw)
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => Q j (f (P i z))) w :=
      h2.comp w ((hf (P i w)).comp w h1)
    exact h3.contDiffAt.differentiableAt le_top
  · have hyC : ι y ∉ C := fun h => ha.1 ⟨ι y, h, proj_fibreMap F a y⟩
    have hyU : ι y ∈ ⋃ x ∈ t, U x := not_not.mp hyC
    obtain ⟨x, hxt, hy1, hy2⟩ := mem_iUnion₂.mp hyU
    have hQ : Q ⟨x, hxt⟩ y ∈ ball (0:ℂ) 1 := by
      have h := mem_ball_zero_iff.mp hy2
      rw [mem_ball_zero_iff]
      show ‖φ x (ι y) * (4 / (r x : ℂ))‖ < 1
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr x).le]
      have h4 : ‖(4:ℂ)‖ = 4 := by norm_num
      have := hr x
      rw [h4, mul_div_assoc', div_lt_one this]
      linarith
    exact ⟨⟨x, hxt⟩, _, hQ,
      hback ⟨x, hxt⟩ y hy1 (ball_subset_ball (by norm_num) hQ)⟩
  · show ι (P j w) = ψ (e.symm (e j)).1 (((r (e.symm (e j)).1 / 4 : ℝ) : ℂ) * w) a
    rw [e.symm_apply_apply]
    exact hP j w hw

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper
