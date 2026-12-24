import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Cover

/-!
# Montel limits of lifts on a finite product cover

Deligne–Mumford 1969, §1, Lemma 1.4; Pardon, arXiv:1309.2370, Appendix B.1.3.

Read in the `i`-th product chart, a holomorphic lift over `a` becomes a holomorphic function of
the fibre coordinate `w ∈ ball 0 3`.  A uniform bound on radius `2` gives, by the Cauchy estimate
and Arzelà–Ascoli, a subsequence converging uniformly on radius `3/2` in all charts at once.  The
limits obey the transition law of the charts, hence glue to a lift over the central point; the
unit witnesses keep it nonzero.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

private lemma lim_chart_mdiff (D : ProductCover F b) (i : D.ι) :
    (D.chart i).MDifferentiable 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) :=
  ⟨(D.holo i).mdifferentiableOn le_top, (D.holo_symm i).mdifferentiableOn le_top⟩

private lemma lim_proj_pt (D : ProductCover F b) (i : D.ι) {a : F.B} (ha : a ∈ D.U) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 3) :
    (D.chart i).symm (chartAt (BaseModel g n) b a, w) ∈ (D.chart i).source ∧
      D.chart i ((D.chart i).symm (chartAt (BaseModel g n) b a, w)) =
        (chartAt (BaseModel g n) b a, w) ∧
      F.F.proj ((D.chart i).symm (chartAt (BaseModel g n) b a, w)) = a := by
  have ht := D.mem_target i a ha w hw
  have hs := (D.chart i).map_target ht
  have hx := (D.chart i).right_inv ht
  refine ⟨hs, hx, ?_⟩
  obtain ⟨h1, h2⟩ := D.base i _ hs
  rw [hx] at h2
  exact (chartAt (BaseModel g n) b).injOn h1 (D.subset_source ha) h2.symm

private lemma lim_chart_eq (D : ProductCover F b) (i : D.ι) {x : F.T}
    (hx : x ∈ (D.chart i).source) :
    D.chart i x = (chartAt (BaseModel g n) b (F.F.proj x), (D.chart i x).2) :=
  Prod.ext (D.base i x hx).2 rfl

private lemma lim_symm_eq (D : ProductCover F b) (i : D.ι) {x : F.T}
    (hx : x ∈ (D.chart i).source) :
    (D.chart i).symm (chartAt (BaseModel g n) b (F.F.proj x), (D.chart i x).2) = x := by
  rw [← lim_chart_eq D i hx]
  exact (D.chart i).left_inv hx

/-- A preimage of `x` in the normalization of the fibre over `a`. -/
private def lim_inv (a : F.B) (x : F.T) : (F.geom.norm a).surface.carrier :=
  haveI := (F.geom.norm a).surface.nonempty
  Function.invFun (fun z => ((F.geom.norm a).ν z).val) x

private lemma lim_nu_inv (a : F.B) (x : F.T) (hx : F.F.proj x = a) :
    ((F.geom.norm a).ν (lim_inv a x)).val = x := by
  haveI := (F.geom.norm a).surface.nonempty
  refine Function.invFun_eq (f := fun z => ((F.geom.norm a).ν z).val) ?_
  obtain ⟨z, hz⟩ := (F.geom.norm a).onto ⟨x, hx⟩
  exact ⟨z, congrArg Subtype.val hz⟩

private lemma lim_inv_nu (hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (a : F.B)
    (z : (F.geom.norm a).surface.carrier) : lim_inv a ((F.geom.norm a).ν z).val = z :=
  normalization_injective F a (hnodes a)
    (Subtype.ext (lim_nu_inv a ((F.geom.norm a).ν z).val ((F.geom.norm a).ν z).2))

/-- The coefficient of the lift in the `i`-th chart, as a function of the fibre coordinate. -/
private def lim_coeff (D : ProductCover F b) (a : F.B) (ξ : LiftVec F a) (i : D.ι) (w : ℂ) :
    BaseModel g n × ℂ :=
  D.coeff i a ξ (lim_inv a ((D.chart i).symm (chartAt (BaseModel g n) b a, w)))

private lemma lim_coeff_eq (D : ProductCover F b) {a : F.B} (ξ : LiftVec F a) (i : D.ι) {x : F.T}
    (hx : x ∈ (D.chart i).source) (hp : F.F.proj x = a) :
    lim_coeff D a ξ i (D.chart i x).2 =
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) x
        (show TotalModel g n from ξ (lim_inv a x)) := by
  subst hp
  unfold lim_coeff ProductCover.coeff
  rw [lim_symm_eq D i hx]
  exact congrArg (fun y => (show BaseModel g n × ℂ from
    mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) y
      (show TotalModel g n from ξ (lim_inv _ x)))) (lim_nu_inv _ x rfl)

private lemma lim_fst_deriv (D : ProductCover F b) (i : D.ι) {y : F.T}
    (hy : y ∈ (D.chart i).source) (u : TotalModel g n) :
    (show BaseModel g n × ℂ from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) y u).1 =
      (show BaseModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) (chartAt (BaseModel g n) b) (F.F.proj y)
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y u)) := by
  have h1 : (fun y' => (D.chart i y').1) =ᶠ[𝓝 y]
      (fun y' => chartAt (BaseModel g n) b (F.F.proj y')) := by
    filter_upwards [(D.chart i).open_source.mem_nhds hy] with y' hy'
    exact (D.base i y' hy').2
  have hΦ := (lim_chart_mdiff D i).mdifferentiableAt hy
  have he : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n)
      (chartAt (BaseModel g n) b) (F.F.proj y) :=
    mdifferentiableAt_atlas (chart_mem_atlas _ _) (D.base i y hy).1
  have hp : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y :=
    (F.hol y).mdifferentiableAt le_top
  have A := ((ContinuousLinearMap.fst ℂ (BaseModel g n) ℂ).hasMFDerivAt.comp y
    hΦ.hasMFDerivAt).mfderiv
  have B := (he.hasMFDerivAt.comp y hp.hasMFDerivAt).mfderiv
  have C := h1.mfderiv_eq (I := 𝓘(ℂ, TotalModel g n)) (I' := 𝓘(ℂ, BaseModel g n))
  exact congrArg (fun L => L u) (A.symm.trans (C.trans B))

private lemma lim_coeff_fst (D : ProductCover F b) {a : F.B} (ha : a ∈ D.U) {v : BaseModel g n}
    {ξ : LiftVec F a} (hl : IsLift F a v ξ) (i : D.ι) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 3) :
    (lim_coeff D a ξ i w).1 = (show BaseModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) (chartAt (BaseModel g n) b) a v) := by
  obtain ⟨hs, hx, hp⟩ := lim_proj_pt D i ha hw
  have h1 := lim_coeff_eq D ξ i hs hp
  rw [hx] at h1
  refine (congrArg (fun q : BaseModel g n × ℂ => q.1) h1).trans ?_
  refine (lim_fst_deriv D i hs _).trans ?_
  have h2 := hl.proj (lim_inv a ((D.chart i).symm (chartAt (BaseModel g n) b a, w)))
  have h3 := lim_nu_inv a _ hp
  have h4 := congrArg (fun y => (show BaseModel g n from
    mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y
      (show TotalModel g n from
        ξ (lim_inv a ((D.chart i).symm (chartAt (BaseModel g n) b a, w)))))) h3
  have h5 := h4.symm.trans h2
  have h6 := congrArg (fun c => (show BaseModel g n from
    mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) (chartAt (BaseModel g n) b) c v)) hp
  exact (congrArg (fun t => (show BaseModel g n from
    mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) (chartAt (BaseModel g n) b)
      (F.F.proj ((D.chart i).symm (chartAt (BaseModel g n) b a, w))) t)) h5).trans h6

private lemma lim_coeff_surface (D : ProductCover F b) {a : F.B} {v : BaseModel g n}
    {ξ : LiftVec F a} (hl : IsLift F a v ξ) (i : D.ι) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ∞ (fun z => D.coeff i a ξ z)
      ((fun z => ((F.geom.norm a).ν z).val) ⁻¹' (D.chart i).source) := by
  have h1 := (D.holo i).contMDiffOn_tangentMapWithin (m := ω) le_top
    (D.chart i).open_source.uniqueMDiffOn
  have h2 := h1.comp (hl.holo.contMDiffOn
    (s := (fun z => ((F.geom.norm a).ν z).val) ⁻¹' (D.chart i).source)) (fun z hz => hz)
  have h0 : ContMDiff (𝓘(ℂ, BaseModel g n × ℂ)).tangent 𝓘(ℂ, BaseModel g n × ℂ) ∞
      (fun p : TangentBundle 𝓘(ℂ, BaseModel g n × ℂ) (BaseModel g n × ℂ) => p.2) :=
    contMDiff_snd_tangentBundle_modelSpace _ _
  have h3 := h0.comp_contMDiffOn (h2.of_le (by exact_mod_cast le_top))
  refine h3.congr fun z hz => ?_
  show _ = (tangentMapWithin 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i)
    (D.chart i).source ⟨((F.geom.norm a).ν z).val, ξ z⟩).2
  unfold ProductCover.coeff tangentMapWithin
  rw [mfderivWithin_of_isOpen (D.chart i).open_source hz]

private lemma lim_coeff_differentiable (D : ProductCover F b)
    (hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) {a : F.B} (ha : a ∈ D.U)
    {v : BaseModel g n} {ξ : LiftVec F a} (hl : IsLift F a v ξ) (i : D.ι) :
    DifferentiableOn ℂ (lim_coeff D a ξ i) (ball (0 : ℂ) 3) := by
  intro w0 hw0
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨hs, hx, hp⟩ := lim_proj_pt D i ha hw0
  set x0 := (D.chart i).symm (chartAt (BaseModel g n) b a, w0) with hx0
  set z0 := lim_inv a x0 with hz0
  set ν' : (F.geom.norm a).surface.carrier → F.T := fun z => ((F.geom.norm a).ν z).val with hν'
  have hνz0 : ν' z0 = x0 := lim_nu_inv a x0 hp
  have hhol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω ν' := F.holNorm a
  set ψ := chartAt ℂ z0 with hψ
  set u0 := ψ z0 with hu0
  have hz0s : z0 ∈ ψ.source := mem_chart_source ℂ z0
  have hu0t : u0 ∈ ψ.target := ψ.map_source hz0s
  have hψu : ψ.symm u0 = z0 := ψ.left_inv hz0s
  set W : Set (F.geom.norm a).surface.carrier := ν' ⁻¹' (D.chart i).source with hW
  have hWo : IsOpen W := (D.chart i).open_source.preimage hhol.continuous
  have hz0W : z0 ∈ W := by
    show ν' z0 ∈ (D.chart i).source
    rw [hνz0]
    exact hs
  set O : Set ℂ := ψ.target ∩ ψ.symm ⁻¹' W with hO
  have hOo : IsOpen O := ψ.isOpen_inter_preimage_symm hWo
  have hu0O : u0 ∈ O := ⟨hu0t, by rw [mem_preimage, hψu]; exact hz0W⟩
  have hψs : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ.symm ψ.target := contMDiffOn_chart_symm
  set N : ℂ → BaseModel g n × ℂ := fun u => D.chart i (ν' (ψ.symm u)) with hN
  have hNc : ContDiffOn ℂ ω N O := by
    have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun u => ν' (ψ.symm u)) O :=
      hhol.comp_contMDiffOn (hψs.mono inter_subset_left)
    exact ((D.holo i).comp h1 (fun u hu => hu.2)).contDiffOn
  have hNat : ContDiffAt ℂ ω N u0 := hNc.contDiffAt (hOo.mem_nhds hu0O)
  have hNd : HasFDerivAt N (fderiv ℂ N u0) u0 := (hNat.differentiableAt le_top).hasFDerivAt
  have hinj : Function.Injective (fderiv ℂ N u0) := by
    have hψd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ.symm u0 :=
      (mdifferentiable_chart (I := 𝓘(ℂ, ℂ)) z0).mdifferentiableAt_symm hu0t
    have hνd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ν' (ψ.symm u0) :=
      (hhol _).mdifferentiableAt le_top
    have hΦd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i)
        (ν' (ψ.symm u0)) := by
      refine (lim_chart_mdiff D i).mdifferentiableAt ?_
      rw [hψu]
      exact hz0W
    have h1 := (hΦd.hasMFDerivAt.comp u0 (hνd.hasMFDerivAt.comp u0 hψd.hasMFDerivAt)).mfderiv
    have h2 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) N u0 = fderiv ℂ N u0 := mfderiv_eq_fderiv
    have hi1 : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ.symm u0) :=
      (mdifferentiable_chart (I := 𝓘(ℂ, ℂ)) z0).symm.mfderiv_injective hu0t
    have hi2 : Function.Injective
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ν' (ψ.symm u0)) := by
      have h3 := hνd.hasMFDerivAt
      have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν' (ψ.symm u0)
          ((show ℂ →L[ℂ] TotalModel g n from
            mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ν' (ψ.symm u0)).restrictScalars ℝ) := by
        refine ⟨h3.1, ?_⟩
        have h := h3.2
        simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h ⊢
        exact h.restrictScalars ℝ
      have hr : Function.Injective
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν' (ψ.symm u0)) :=
        (F.geom.norm a).immersion (ψ.symm u0)
      rw [h4.mfderiv] at hr
      exact hr
    have hi3 : Function.Injective (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ)
        (D.chart i) (ν' (ψ.symm u0))) := by
      refine (lim_chart_mdiff D i).mfderiv_injective ?_
      rw [hψu]
      exact hz0W
    rw [← h2]
    intro s t hst
    have e1 := congrArg (fun L => L s) h1
    have e2 := congrArg (fun L => L t) h1
    exact hi1 (hi2 (hi3 (e1.symm.trans (hst.trans e2))))
  set H : ℂ → ℂ := fun u => (N u).2 with hH
  have hHat : ContDiffAt ℂ ω H u0 := hNat.snd
  have hHs : HasStrictDerivAt H (deriv H u0) u0 := hHat.hasStrictDerivAt le_top
  have hd : deriv H u0 ≠ 0 := by
    intro hzero
    have h1 : HasDerivAt H ((fderiv ℂ N u0 1).2) u0 := hNd.snd.hasDerivAt
    have h2 : (fderiv ℂ N u0 1).2 = 0 := h1.deriv.symm.trans hzero
    have h3 : HasFDerivAt (fun u => (N u).1)
        ((ContinuousLinearMap.fst ℂ (BaseModel g n) ℂ).comp (fderiv ℂ N u0)) u0 := hNd.fst
    have h4 : HasFDerivAt (fun u => (N u).1) (0 : ℂ →L[ℂ] BaseModel g n) u0 := by
      refine (hasFDerivAt_const (chartAt (BaseModel g n) b a) u0).congr_of_eventuallyEq ?_
      filter_upwards [hOo.mem_nhds hu0O] with u hu
      have h5 := (D.base i _ (show ν' (ψ.symm u) ∈ (D.chart i).source from hu.2)).2
      rw [show F.F.proj (ν' (ψ.symm u)) = a from ((F.geom.norm a).ν (ψ.symm u)).2] at h5
      exact h5
    have h6 := congrArg (fun L => L (1 : ℂ)) (h3.unique h4)
    have h7 : fderiv ℂ N u0 1 = 0 := Prod.ext h6 h2
    exact one_ne_zero (hinj (h7.trans (map_zero (fderiv ℂ N u0)).symm))
  have hHu0 : H u0 = w0 := by
    show (D.chart i (ν' (ψ.symm u0))).2 = w0
    rw [hψu, hνz0, hx]
  set Ginv := hHs.localInverse H (deriv H u0) u0 hd with hGinv
  have hGd : DifferentiableAt ℂ Ginv w0 := by
    rw [← hHu0]
    exact (hHs.to_localInverse hd).hasDerivAt.differentiableAt
  have hGw0 : Ginv w0 = u0 := by
    rw [← hHu0]
    exact (hHs.hasStrictFDerivAt_equiv hd).localInverse_apply_image
  have hright : ∀ᶠ w in 𝓝 w0, H (Ginv w) = w := by
    rw [← hHu0]
    exact (hHs.hasStrictFDerivAt_equiv hd).eventually_right_inverse
  have hmemO : ∀ᶠ w in 𝓝 w0, Ginv w ∈ O := by
    refine hGd.continuousAt.eventually (hOo.mem_nhds ?_)
    rw [hGw0]
    exact hu0O
  set S : ℂ → BaseModel g n × ℂ := fun u => D.coeff i a ξ (ψ.symm u) with hS
  have hSd : DifferentiableAt ℂ S u0 := by
    have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ∞ S O :=
      (lim_coeff_surface D hl i).comp ((hψs.of_le (by exact_mod_cast le_top)).mono
        inter_subset_left) (fun u hu => hu.2)
    exact (h1.contDiffOn.contDiffAt (hOo.mem_nhds hu0O)).differentiableAt
      (by exact_mod_cast le_top)
  have heq : (lim_coeff D a ξ i) =ᶠ[𝓝 w0] (fun w => S (Ginv w)) := by
    filter_upwards [hright, hmemO] with w hw1 hw2
    have hmem : ν' (ψ.symm (Ginv w)) ∈ (D.chart i).source := hw2.2
    have hpr : F.F.proj (ν' (ψ.symm (Ginv w))) = a := ((F.geom.norm a).ν (ψ.symm (Ginv w))).2
    have h1 := lim_symm_eq D i hmem
    rw [hpr, show (D.chart i (ν' (ψ.symm (Ginv w)))).2 = w from hw1] at h1
    show D.coeff i a ξ (lim_inv a ((D.chart i).symm (chartAt (BaseModel g n) b a, w))) =
      D.coeff i a ξ (ψ.symm (Ginv w))
    rw [h1]
    exact congrArg (D.coeff i a ξ) (lim_inv_nu hnodes a _)
  have hSd' : DifferentiableAt ℂ S (Ginv w0) := by rw [hGw0]; exact hSd
  exact (hSd'.comp w0 hGd).congr_of_eventuallyEq heq

private lemma lim_trans (D : ProductCover F b) (i j : D.ι) {q : BaseModel g n × ℂ}
    (hq : q ∈ (D.chart j).target) (hqi : (D.chart j).symm q ∈ (D.chart i).source)
    (u : BaseModel g n × ℂ) :
    fderiv ℂ (fun q => D.chart i ((D.chart j).symm q)) q u =
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) ((D.chart j).symm q)
        (mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart j).symm q u) := by
  have h1 := (lim_chart_mdiff D j).mdifferentiableAt_symm hq
  have h2 := (lim_chart_mdiff D i).mdifferentiableAt hqi
  have h3 := (h2.hasMFDerivAt.comp q h1.hasMFDerivAt).mfderiv
  rw [← mfderiv_eq_fderiv]
  exact congrArg (fun L => L u) h3

private lemma lim_trans_apply (D : ProductCover F b) (i j : D.ι) {y : F.T}
    (hj : y ∈ (D.chart j).source) (hi : y ∈ (D.chart i).source) (u : TotalModel g n) :
    fderiv ℂ (fun q => D.chart i ((D.chart j).symm q)) (D.chart j y)
        (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart j) y u) =
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) y u := by
  have hl := (D.chart j).left_inv hj
  refine (lim_trans D i j ((D.chart j).map_source hj) (by rw [hl]; exact hi) _).trans ?_
  have h1 := congrArg (fun L => L u) ((lim_chart_mdiff D j).symm_comp_deriv hj)
  have h2 : (show TotalModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart j).symm (D.chart j y)
        (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart j) y u)) = u := h1
  refine (congrArg (fun t => (show BaseModel g n × ℂ from
    mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i)
      ((D.chart j).symm (D.chart j y)) t)) h2).trans ?_
  exact congrArg (fun p => (show BaseModel g n × ℂ from
    mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) p u)) hl

private lemma lim_mark_contDiffOn (D : ProductCover F b) (j : D.ι) (i0 : Fin n) :
    IsOpen ((chartAt (BaseModel g n) b).target ∩
        (chartAt (BaseModel g n) b).symm ⁻¹' (F.F.mark i0 ⁻¹' (D.chart j).source)) ∧
      ContDiffOn ℂ ω
        (fun p => D.chart j (F.F.mark i0 ((chartAt (BaseModel g n) b).symm p)))
        ((chartAt (BaseModel g n) b).target ∩
          (chartAt (BaseModel g n) b).symm ⁻¹' (F.F.mark i0 ⁻¹' (D.chart j).source)) := by
  refine ⟨(chartAt (BaseModel g n) b).isOpen_inter_preimage_symm
    ((D.chart j).open_source.preimage (F.F.mark_continuous i0)), ?_⟩
  have h1 : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω
      (fun p => F.F.mark i0 ((chartAt (BaseModel g n) b).symm p))
      ((chartAt (BaseModel g n) b).target ∩
        (chartAt (BaseModel g n) b).symm ⁻¹' (F.F.mark i0 ⁻¹' (D.chart j).source)) :=
    (F.sections i0).comp_contMDiffOn
      ((contMDiffOn_chart_symm (x := b)).mono inter_subset_left)
  exact ((D.holo j).comp h1 (fun q hq => hq.2)).contDiffOn

private lemma lim_mark_deriv (D : ProductCover F b) (j : D.ι) (i0 : Fin n) {c : F.B}
    (hc : c ∈ (chartAt (BaseModel g n) b).source) (hcj : F.F.mark i0 c ∈ (D.chart j).source)
    (u : BaseModel g n) :
    fderiv ℂ (fun p => D.chart j (F.F.mark i0 ((chartAt (BaseModel g n) b).symm p)))
        (chartAt (BaseModel g n) b c)
        (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) (chartAt (BaseModel g n) b) c u) =
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart j) (F.F.mark i0 c)
        (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i0) c u) := by
  set e := chartAt (BaseModel g n) b with he
  set m : BaseModel g n → BaseModel g n × ℂ := fun p => D.chart j (F.F.mark i0 (e.symm p)) with hm
  obtain ⟨hOo, hmc⟩ := lim_mark_contDiffOn D j i0
  have hcO : e c ∈ e.target ∩ e.symm ⁻¹' (F.F.mark i0 ⁻¹' (D.chart j).source) := by
    refine ⟨e.map_source hc, ?_⟩
    rw [mem_preimage, mem_preimage, e.left_inv hc]
    exact hcj
  have h1 : (fun q => D.chart j (F.F.mark i0 q)) =ᶠ[𝓝 c] (fun q => m (e q)) := by
    filter_upwards [e.open_source.mem_nhds hc] with q hq
    show _ = D.chart j (F.F.mark i0 (e.symm (e q)))
    rw [e.left_inv hq]
  have hmd : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n × ℂ) m (e c) :=
    ((hmc.contDiffAt (hOo.mem_nhds hcO)).differentiableAt le_top).mdifferentiableAt
  have hed : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) e c :=
    mdifferentiableAt_atlas (chart_mem_atlas _ _) hc
  have hmk : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i0) c :=
    (F.sections i0 c).mdifferentiableAt le_top
  have hΦ := (lim_chart_mdiff D j).mdifferentiableAt hcj
  have A := (hmd.hasMFDerivAt.comp c hed.hasMFDerivAt).mfderiv
  have B := (hΦ.hasMFDerivAt.comp c hmk.hasMFDerivAt).mfderiv
  have C := h1.mfderiv_eq (I := 𝓘(ℂ, BaseModel g n)) (I' := 𝓘(ℂ, BaseModel g n × ℂ))
  rw [← mfderiv_eq_fderiv]
  exact congrArg (fun L => L u) (A.symm.trans (C.symm.trans B))

private lemma lim_clm_apply {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {c : ℕ → V →L[ℂ] W} {c0 : V →L[ℂ] W}
    {u : ℕ → V} {u0 : V} (hc : Tendsto c atTop (𝓝 c0)) (hu : Tendsto u atTop (𝓝 u0)) :
    Tendsto (fun k => c k (u k)) atTop (𝓝 (c0 u0)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (c0, u0)).comp (hc.prod_mk_nhds hu)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- Bounded lifts with unit witnesses over points converging to `b` have a nonzero limit lift. -/
theorem limit_lifts :
    ∀ (g n : ℕ) (_hg : stableRange g n) (F : CurveFamilyData g n)
      (_hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B) (D : ProductCover F b)
      (a : ℕ → F.B), (∀ k, a k ∈ D.U) → Tendsto a atTop (𝓝 b) →
      ∀ (M : ℝ) (v : ℕ → BaseModel g n) (ξ : ∀ k, LiftVec F (a k)),
        (∀ k, IsLift F (a k) (v k) (ξ k) ∧ Bound D (a k) (ξ k) M ∧
          UnitWitness D (a k) (ξ k)) →
        ∃ (w : BaseModel g n) (η : LiftVec F b), IsLift F b w η ∧ ∃ z, η z ≠ 0 := by
  intro g n _ F hnodes b D a ha hab M v ξ h
  classical
  haveI := F.geom.total_hausdorff
  haveI := F.geom.base_hausdorff
  letI : Fintype D.ι := Fintype.ofFinite _
  letI : TopologicalSpace D.ι := ⊥
  haveI : DiscreteTopology D.ι := ⟨rfl⟩
  haveI : FirstCountableTopology D.ι := ⟨fun x => by
    rw [nhds_discrete]
    exact Filter.isCountablyGenerated_pure x⟩
  set e := chartAt (BaseModel g n) b with he
  have hbs : b ∈ e.source := mem_chart_source _ b
  choose wi wz hws hw1 hwn using fun k => (h k).2.2
  have hM : 0 ≤ M :=
    le_trans (norm_nonneg _) ((h 0).2.1 (wi 0) (wz 0) (hws 0) ((hw1 0).trans (by norm_num)))
  set f : ℕ → D.ι → ℂ → BaseModel g n × ℂ := fun k i w => lim_coeff D (a k) (ξ k) i w with hf
  have hdiff : ∀ k i, DifferentiableOn ℂ (f k i) (ball (0 : ℂ) 3) := fun k i =>
    lim_coeff_differentiable D hnodes (ha k) (h k).1 i
  have hbd : ∀ k i (w : ℂ), ‖w‖ ≤ 2 → ‖f k i w‖ ≤ M := by
    intro k i w hw
    have hw3 : w ∈ ball (0 : ℂ) 3 := by rw [mem_ball_zero_iff]; linarith
    obtain ⟨hs, hx, hp⟩ := lim_proj_pt D i (ha k) hw3
    have hν := lim_nu_inv (a k) _ hp
    refine (h k).2.1 i (lim_inv (a k) ((D.chart i).symm (chartAt (BaseModel g n) b (a k), w)))
      ?_ ?_
    · rw [hν]; exact hs
    · rw [hν, hx]; exact hw
  set K : Set ℂ := closedBall 0 (3/2) with hK
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hKball : K ⊆ ball (0 : ℂ) 3 := closedBall_subset_ball (by norm_num)
  have hlip : ∀ k i, ∀ x ∈ K, ∀ y ∈ K, ‖f k i y - f k i x‖ ≤ 2 * M * ‖y - x‖ := by
    intro k i x hx y hy
    refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := K) (C := 2 * M)
      (fun w hw => ?_) (fun w hw => ?_) (convex_closedBall (0 : ℂ) (3/2)) hx hy
    · exact (hdiff k i).differentiableAt (isOpen_ball.mem_nhds (hKball hw))
    · have hw' : ‖w‖ ≤ 3/2 := mem_closedBall_zero_iff.1 hw
      have hnear : ∀ z : ℂ, dist z w ≤ 1/2 → ‖z‖ ≤ 2 := by
        intro z hz
        have h1 := norm_le_insert' z w
        rw [← dist_eq_norm] at h1
        linarith
      have hsub : closedBall w (1/2) ⊆ ball (0 : ℂ) 3 := fun z hz => by
        rw [mem_ball_zero_iff]
        have := hnear z hz
        linarith
      have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (R := 1/2) (C := M)
        (f := f k i) (by norm_num) ((hdiff k i).diffContOnCl_ball hsub)
        (fun z hz => hbd k i z (hnear z (le_of_eq (mem_sphere.1 hz))))
      exact h2.trans (le_of_eq (by ring))
  have hcont : ∀ k, Continuous (fun w : K => fun i => f k i w.1) := fun k =>
    continuous_pi fun i => ((hdiff k i).continuousOn.mono hKball).restrict
  let Gk : ℕ → BoundedContinuousFunction K (D.ι → BaseModel g n × ℂ) := fun k =>
    BoundedContinuousFunction.mkOfCompact ⟨_, hcont k⟩
  have hGlip : ∀ k, LipschitzWith (Real.toNNReal (2 * M)) (Gk k) := by
    intro k
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact hlip k i y.1 y.2 x.1 x.2
  have heq : Equicontinuous ((↑) : range Gk → K → (D.ι → BaseModel g n × ℂ)) := by
    refine (Metric.uniformEquicontinuous_of_continuity_modulus (fun t => 2 * M * t) ?_ _
      ?_).equicontinuous
    · have := (continuous_const.mul continuous_id : Continuous fun t : ℝ => 2 * M * t).tendsto 0
      simpa using this
    · rintro x y ⟨G, k, rfl⟩
      have := (hGlip k).dist_le_mul x y
      rwa [Real.coe_toNNReal _ (by positivity)] at this
  have hcomp : IsCompact (closure (range Gk)) := by
    refine BoundedContinuousFunction.arzela_ascoli
      (closedBall (0 : D.ι → BaseModel g n × ℂ) M) (isCompact_closedBall _ _) (range Gk) ?_ heq
    rintro G x ⟨k, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM]
    intro i
    have hx : ‖(x : ℂ)‖ ≤ 3/2 := mem_closedBall_zero_iff.1 x.2
    exact hbd k i x.1 (by linarith)
  let wc : ℕ → ℂ := fun k => (D.chart (wi k) ((F.geom.norm (a k)).ν (wz k)).val).2
  have hseq : ∀ k, (Gk k, wc k, wi k) ∈
      closure (range Gk) ×ˢ (closedBall (0 : ℂ) 1 ×ˢ (univ : Set D.ι)) := fun k =>
    ⟨subset_closure (mem_range_self k), mem_closedBall_zero_iff.2 (hw1 k), mem_univ _⟩
  obtain ⟨⟨G, w1, i1⟩, hlim, σ, hσ, htend⟩ :=
    (hcomp.prod ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_univ)).tendsto_subseq hseq
  set Gt : D.ι → ℂ → BaseModel g n × ℂ := fun i w =>
    if hw : w ∈ K then G ⟨w, hw⟩ i else 0 with hGt
  have hu : ∀ i, TendstoUniformlyOn (fun k w => f (σ k) i w) (Gt i) atTop K := by
    intro i
    have h0 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 htend.fst_nhds
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 h0 ε hε] with k hk w hw
    have := hk ⟨w, hw⟩
    simp only [hGt, dif_pos hw]
    exact lt_of_le_of_lt (dist_le_pi_dist (G ⟨w, hw⟩) (Gk (σ k) ⟨w, hw⟩) i) this
  have hGc : ∀ i, ContinuousOn (Gt i) K := by
    intro i
    rw [continuousOn_iff_continuous_restrict]
    have : K.restrict (Gt i) = fun w => G w i := by
      funext w
      simp only [restrict_apply, hGt, dif_pos w.2]
    rw [this]
    exact (continuous_apply i).comp G.continuous
  have hGd : ∀ i, DifferentiableOn ℂ (Gt i) (ball (0 : ℂ) (3/2)) := fun i =>
    ((hu i).mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun k => (hdiff (σ k) i).mono (ball_subset_ball (by norm_num)))
      isOpen_ball
  have hev : ∀ i (w : ℕ → ℂ) (w0 : ℂ), Tendsto w atTop (𝓝 w0) → ‖w0‖ < 3/2 →
      Tendsto (fun k => f (σ k) i (w k)) atTop (𝓝 (Gt i w0)) := by
    intro i w w0 hw h0
    refine (hu i).tendsto_comp ((hGc i) w0 (mem_closedBall_zero_iff.2 h0.le))
      (tendsto_nhdsWithin_iff.2 ⟨hw, ?_⟩)
    exact hw.eventually (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 h0))
  have hab' : Tendsto (fun k => a (σ k)) atTop (𝓝 b) := hab.comp hσ.tendsto_atTop
  have hea : Tendsto (fun k => e (a (σ k))) atTop (𝓝 (e b)) :=
    (e.continuousAt hbs).tendsto.comp hab'
  set βk : ℕ → BaseModel g n := fun k =>
    mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) e (a (σ k)) (v (σ k)) with hβkdef
  set β : BaseModel g n := (Gt i1 0).1 with hβ
  have hβk : Tendsto βk atTop (𝓝 β) := by
    refine ((hev i1 (fun _ => 0) 0 tendsto_const_nhds (by norm_num)).fst_nhds).congr fun k => ?_
    exact lim_coeff_fst D (ha (σ k)) (h (σ k)).1 i1 (mem_ball_self three_pos)
  have hfst : ∀ j (w0 : ℂ), ‖w0‖ < 3/2 → (Gt j w0).1 = β := by
    intro j w0 hw0
    refine tendsto_nhds_unique ((hev j (fun _ => w0) w0 tendsto_const_nhds hw0).fst_nhds)
      (hβk.congr fun k => ?_)
    exact (lim_coeff_fst D (ha (σ k)) (h (σ k)).1 j
      (mem_ball_zero_iff.2 (hw0.trans (by norm_num)))).symm
  have hcov : ∀ z : (F.geom.norm b).surface.carrier,
      ∃ j, ((F.geom.norm b).ν z).val ∈ (D.chart j).source ∧
        ‖(D.chart j ((F.geom.norm b).ν z).val).2‖ < 1 := by
    intro z
    refine D.cover _ ?_
    rw [show F.F.proj ((F.geom.norm b).ν z).val = b from ((F.geom.norm b).ν z).2]
    exact D.mem
  choose J hJs hJn using hcov
  let η : LiftVec F b := fun z =>
    mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart (J z)).symm
      (D.chart (J z) ((F.geom.norm b).ν z).val)
      (Gt (J z) (D.chart (J z) ((F.geom.norm b).ν z).val).2)
  have hcons : ∀ (z : (F.geom.norm b).surface.carrier) (i : D.ι),
      ((F.geom.norm b).ν z).val ∈ (D.chart i).source →
      ‖(D.chart i ((F.geom.norm b).ν z).val).2‖ < 3/2 →
      (show BaseModel g n × ℂ from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i)
          ((F.geom.norm b).ν z).val (η z)) =
        Gt i (D.chart i ((F.geom.norm b).ν z).val).2 := by
    intro z i hi hin
    have hjs := hJs z
    have hjn := hJn z
    set j := J z with hj
    set x := ((F.geom.norm b).ν z).val with hx
    have hpx : F.F.proj x = b := ((F.geom.norm b).ν z).2
    set wj := (D.chart j x).2 with hwj
    have hwj3 : wj ∈ ball (0 : ℂ) 3 := by rw [mem_ball_zero_iff]; linarith
    set p0 : BaseModel g n × ℂ := (e b, wj) with hp0
    have hxp0 : D.chart j x = p0 := by rw [lim_chart_eq D j hjs, hpx]
    have hsymm : (D.chart j).symm p0 = x := by rw [← hxp0]; exact (D.chart j).left_inv hjs
    set p : ℕ → BaseModel g n × ℂ := fun k => (e (a (σ k)), wj) with hpdef
    have hp : Tendsto p atTop (𝓝 p0) := hea.prod_mk_nhds tendsto_const_nhds
    set y : ℕ → F.T := fun k => (D.chart j).symm (p k) with hydef
    have hp0t : p0 ∈ (D.chart j).target := D.mem_target j b D.mem wj hwj3
    have hy : Tendsto y atTop (𝓝 x) := by
      rw [← hsymm]
      exact ((D.chart j).continuousAt_symm hp0t).tendsto.comp hp
    have hyi : ∀ᶠ k in atTop, y k ∈ (D.chart i).source :=
      hy.eventually ((D.chart i).open_source.mem_nhds hi)
    have hwi : Tendsto (fun k => (D.chart i (y k)).2) atTop (𝓝 (D.chart i x).2) :=
      (((D.chart i).continuousAt hi).tendsto.comp hy).snd_nhds
    have hL := hev i _ _ hwi hin
    have hO : IsOpen ((D.chart j).target ∩ (D.chart j).symm ⁻¹' (D.chart i).source) :=
      (D.chart j).isOpen_inter_preimage_symm (D.chart i).open_source
    set T : BaseModel g n × ℂ → BaseModel g n × ℂ := fun q => D.chart i ((D.chart j).symm q)
      with hT
    have hTc : ContDiffOn ℂ ω T ((D.chart j).target ∩ (D.chart j).symm ⁻¹' (D.chart i).source) :=
      ((D.holo i).comp ((D.holo_symm j).mono inter_subset_left) (fun q hq => hq.2)).contDiffOn
    have hp0O : p0 ∈ (D.chart j).target ∩ (D.chart j).symm ⁻¹' (D.chart i).source :=
      ⟨hp0t, by rw [mem_preimage, hsymm]; exact hi⟩
    have hdT : Tendsto (fun k => fderiv ℂ T (p k)) atTop (𝓝 (fderiv ℂ T p0)) :=
      ((hTc.continuousOn_fderiv_of_isOpen hO le_top).continuousAt
        (hO.mem_nhds hp0O)).tendsto.comp hp
    have hR := lim_clm_apply hdT
      (hev j (fun _ => wj) wj tendsto_const_nhds (hjn.trans (by norm_num)))
    have heq' : ∀ᶠ k in atTop,
        fderiv ℂ T (p k) (f (σ k) j wj) = f (σ k) i (D.chart i (y k)).2 := by
      filter_upwards [hyi] with k hk
      obtain ⟨hs, hx', hpp⟩ := lim_proj_pt D j (ha (σ k)) hwj3
      have hs' : y k ∈ (D.chart j).source := hs
      have hpk : D.chart j (y k) = p k := hx'
      have hpp' : F.F.proj (y k) = a (σ k) := hpp
      have h1 : f (σ k) j wj = (show BaseModel g n × ℂ from
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart j) (y k)
            (show TotalModel g n from ξ (σ k) (lim_inv (a (σ k)) (y k)))) := by
        have := lim_coeff_eq D (ξ (σ k)) j hs' hpp'
        rw [hpk] at this
        exact this
      have h2 := lim_coeff_eq D (ξ (σ k)) i hk hpp'
      rw [h1, ← hpk]
      exact (lim_trans_apply D i j hs' hk _).trans h2.symm
    have hGG := tendsto_nhds_unique hL (hR.congr' heq')
    have hη : η z = mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart j).symm p0
        (Gt j wj) := by
      show mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart j).symm
        (D.chart j x) (Gt j wj) = _
      exact congrArg (fun q => (show TotalModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart j).symm q (Gt j wj))) hxp0
    rw [hη, hGG]
    have h3 := lim_trans D i j hp0t (by rw [hsymm]; exact hi) (Gt j wj)
    refine Eq.trans ?_ h3.symm
    exact congrArg (fun q => (show BaseModel g n × ℂ from
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) q
        (mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart j).symm p0
          (Gt j wj)))) hsymm.symm
  refine ⟨mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) e.symm (e b) β, η,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z0
    set j := J z0 with hj
    set ν' : (F.geom.norm b).surface.carrier → F.T := fun z => ((F.geom.norm b).ν z).val with hν'
    have hhol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω ν' := F.holNorm b
    have hs0 : ν' z0 ∈ (D.chart j).source := hJs z0
    have hn0 : ‖(D.chart j (ν' z0)).2‖ < 1 := hJn z0
    have hev' : ∀ᶠ z in 𝓝 z0, ν' z ∈ (D.chart j).source ∧ ‖(D.chart j (ν' z)).2‖ < 1 := by
      have h1 : ∀ᶠ z in 𝓝 z0, ν' z ∈ (D.chart j).source :=
        hhol.continuous.continuousAt.eventually ((D.chart j).open_source.mem_nhds hs0)
      have h2 : ContinuousAt (fun z => ‖(D.chart j (ν' z)).2‖) z0 :=
        (((D.chart j).continuousAt hs0).comp hhol.continuous.continuousAt).snd.norm
      exact h1.and (h2.eventually_lt_const hn0)
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω (fun z => D.chart j (ν' z)) z0 :=
      ((D.holo j).contMDiffAt ((D.chart j).open_source.mem_nhds hs0)).comp z0 (hhol z0)
    have h2 : ContMDiffAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω
        (fun q => Gt j q.2) (D.chart j (ν' z0)) := by
      have h3 : ContDiffOn ℂ ω (Gt j) (ball (0 : ℂ) (3/2)) :=
        ((hGd j).analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
      have h4 : ContDiffAt ℂ ω (Gt j) (D.chart j (ν' z0)).2 :=
        h3.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hn0.trans (by norm_num))))
      exact (h4.comp _ contDiffAt_snd).contMDiffAt
    have htb : ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, BaseModel g n × ℂ)).tangent ω
        (fun z => (⟨D.chart j (ν' z), Gt j (D.chart j (ν' z)).2⟩ :
          TangentBundle 𝓘(ℂ, BaseModel g n × ℂ) (BaseModel g n × ℂ))) z0 := by
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨h1, (h2.comp z0 h1).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)⟩
      show (trivializationAt (BaseModel g n × ℂ) (TangentSpace 𝓘(ℂ, BaseModel g n × ℂ))
        (D.chart j (ν' z0))
        (⟨D.chart j (ν' z), Gt j (D.chart j (ν' z)).2⟩ :
          TangentBundle 𝓘(ℂ, BaseModel g n × ℂ) (BaseModel g n × ℂ))).2 =
        Gt j (D.chart j (ν' z)).2
      rw [TangentBundle.trivializationAt_apply]
      simp
    have htm := (D.holo_symm j).contMDiffOn_tangentMapWithin (m := ω) le_top
      (D.chart j).open_target.uniqueMDiffOn
    have hopen : IsOpen ((Bundle.TotalSpace.proj : TangentBundle 𝓘(ℂ, BaseModel g n × ℂ)
        (BaseModel g n × ℂ) → BaseModel g n × ℂ) ⁻¹' (D.chart j).target) :=
      (D.chart j).open_target.preimage (FiberBundle.continuous_proj _ _)
    have hcomp' := (htm.contMDiffAt (hopen.mem_nhds
      (show D.chart j (ν' z0) ∈ (D.chart j).target from (D.chart j).map_source hs0))).comp z0 htb
    refine hcomp'.congr_of_eventuallyEq ?_
    filter_upwards [hev'] with z hz
    have hη : η z = mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart j).symm
        (D.chart j (ν' z)) (Gt j (D.chart j (ν' z)).2) := by
      have h5 := hcons z j hz.1 (hz.2.trans (by norm_num))
      have h6 := congrArg (fun L => L (η z)) ((lim_chart_mdiff D j).symm_comp_deriv hz.1)
      refine h6.symm.trans ?_
      exact congrArg (fun t => (show TotalModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart j).symm
          (D.chart j (ν' z)) t)) h5
    show (⟨ν' z, η z⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T) =
      tangentMapWithin 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart j).symm
        (D.chart j).target ⟨D.chart j (ν' z), Gt j (D.chart j (ν' z)).2⟩
    unfold tangentMapWithin
    rw [mfderivWithin_of_isOpen (D.chart j).open_target ((D.chart j).map_source hz.1)]
    exact Bundle.TotalSpace.ext ((D.chart j).left_inv hz.1).symm (heq_of_eq hη)
  · intro z z' hzz'
    rw [normalization_injective F b (hnodes b) hzz']
  · intro z
    have hs := hJs z
    have hn := hJn z
    have h1 := lim_fst_deriv D (J z) hs (η z)
    rw [hcons z (J z) hs (hn.trans (by norm_num)), hfst (J z) _ (hn.trans (by norm_num))] at h1
    have hpx : F.F.proj ((F.geom.norm b).ν z).val = b := ((F.geom.norm b).ν z).2
    set t : BaseModel g n := mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
      ((F.geom.norm b).ν z).val (η z) with ht
    have h2 : β = (show BaseModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) e b t) :=
      h1.trans (congrArg (fun c => (show BaseModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) e c t)) hpx)
    have h3 := congrArg (fun L => L t)
      ((mdifferentiable_chart (I := 𝓘(ℂ, BaseModel g n)) b).symm_comp_deriv hbs)
    refine h3.symm.trans ?_
    exact congrArg (fun s => (show BaseModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) e.symm (e b) s)) h2.symm
  · intro i0 z hz
    have hs := hJs z
    have hn := hJn z
    set j := J z with hj
    set x := ((F.geom.norm b).ν z).val with hx
    set y : ℕ → F.T := fun k => F.F.mark i0 (a (σ k)) with hydef
    have hy : Tendsto y atTop (𝓝 x) := by
      rw [hz]
      exact ((F.F.mark_continuous i0).tendsto b).comp hab'
    have hys : ∀ᶠ k in atTop, y k ∈ (D.chart j).source :=
      hy.eventually ((D.chart j).open_source.mem_nhds hs)
    have hpy : ∀ k, F.F.proj (y k) = a (σ k) := fun k => F.F.mark_section i0 _
    have hwj : Tendsto (fun k => (D.chart j (y k)).2) atTop (𝓝 (D.chart j x).2) :=
      (((D.chart j).continuousAt hs).tendsto.comp hy).snd_nhds
    have hL := hev j _ _ hwj (hn.trans (by norm_num))
    set m : BaseModel g n → BaseModel g n × ℂ := fun p => D.chart j (F.F.mark i0 (e.symm p))
      with hm
    obtain ⟨hOo, hmc⟩ := lim_mark_contDiffOn D j i0
    have hbO : e b ∈ e.target ∩ e.symm ⁻¹' (F.F.mark i0 ⁻¹' (D.chart j).source) := by
      refine ⟨e.map_source hbs, ?_⟩
      rw [mem_preimage, mem_preimage, e.left_inv hbs, ← hz]
      exact hs
    have hdm : Tendsto (fun k => fderiv ℂ m (e (a (σ k)))) atTop (𝓝 (fderiv ℂ m (e b))) :=
      ((hmc.continuousOn_fderiv_of_isOpen hOo le_top).continuousAt
        (hOo.mem_nhds hbO)).tendsto.comp hea
    have hR := lim_clm_apply hdm hβk
    have heq' : ∀ᶠ k in atTop, fderiv ℂ m (e (a (σ k))) (βk k) =
        f (σ k) j (D.chart j (y k)).2 := by
      filter_upwards [hys] with k hk
      have h1 := lim_coeff_eq D (ξ (σ k)) j hk (hpy k)
      have h2 := (h (σ k)).1.marks i0 (lim_inv (a (σ k)) (y k)) (lim_nu_inv _ _ (hpy k))
      have h3 := lim_mark_deriv D j i0 (D.subset_source (ha (σ k))) hk (v (σ k))
      refine h3.trans (Eq.trans ?_ h1.symm)
      exact congrArg (fun t => (show BaseModel g n × ℂ from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart j) (y k) t)) h2.symm
    have hGG := tendsto_nhds_unique hL (hR.congr' heq')
    have h4 := hcons z j hs (hn.trans (by norm_num))
    have hmbs : F.F.mark i0 b ∈ (D.chart j).source := hz ▸ hs
    have h5 := lim_mark_deriv D j i0 hbs hmbs
      (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) e.symm (e b) β)
    have h6 : (show BaseModel g n from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) e b
        (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) e.symm (e b) β)) = β := by
      have := (mdifferentiable_chart (I := 𝓘(ℂ, BaseModel g n)) b).comp_symm_deriv
        (e.map_source hbs)
      rw [e.left_inv hbs] at this
      exact congrArg (fun L => L β) this
    refine (lim_chart_mdiff D j).mfderiv_injective hs ?_
    refine h4.trans (hGG.trans ?_)
    have h7 : fderiv ℂ m (e b) β = (show BaseModel g n × ℂ from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart j) (F.F.mark i0 b)
          (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i0) b
            (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) e.symm (e b) β))) :=
      (congrArg (fun s => fderiv ℂ m (e b) s) h6.symm).trans h5
    refine h7.trans ?_
    exact congrArg (fun q => (show BaseModel g n × ℂ from
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart j) q
        (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i0) b
          (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) e.symm (e b) β)))) hz.symm
  · have hi1 : ∀ᶠ k in atTop, wi (σ k) = i1 := by
      have := htend.snd_nhds.snd_nhds
      rw [nhds_discrete, tendsto_pure] at this
      exact this
    have hw1' : ‖w1‖ ≤ 1 := mem_closedBall_zero_iff.1 hlim.2.1
    have hn1 : ‖Gt i1 w1‖ = 1 := by
      have hL := hev i1 (fun k => wc (σ k)) w1 htend.snd_nhds.fst_nhds
        (lt_of_le_of_lt hw1' (by norm_num))
      refine tendsto_nhds_unique hL.norm (tendsto_const_nhds.congr' ?_)
      filter_upwards [hi1] with k hk
      have h1 := lim_coeff_eq D (ξ (σ k)) (wi (σ k)) (hws (σ k))
        ((F.geom.norm (a (σ k))).ν (wz (σ k))).2
      rw [lim_inv_nu hnodes] at h1
      rw [← hk]
      show 1 = ‖f (σ k) (wi (σ k)) (wc (σ k))‖
      have h2 : f (σ k) (wi (σ k)) (wc (σ k)) = D.coeff (wi (σ k)) (a (σ k)) (ξ (σ k))
          (wz (σ k)) := h1
      rw [h2]
      exact (hwn (σ k)).symm
    have hw13 : w1 ∈ ball (0 : ℂ) 3 := mem_ball_zero_iff.2 (lt_of_le_of_lt hw1' (by norm_num))
    obtain ⟨hs, hx, hp⟩ := lim_proj_pt D i1 D.mem hw13
    set z1 := lim_inv b ((D.chart i1).symm (chartAt (BaseModel g n) b b, w1)) with hz1
    have hν : ((F.geom.norm b).ν z1).val =
        (D.chart i1).symm (chartAt (BaseModel g n) b b, w1) := lim_nu_inv b _ hp
    refine ⟨z1, fun h0 => ?_⟩
    have h1 := hcons z1 i1 (by rw [hν]; exact hs)
      (by rw [hν, hx]; exact lt_of_le_of_lt hw1' (by norm_num))
    rw [h0, hν, hx] at h1
    have h2 : (0 : BaseModel g n × ℂ) = Gt i1 w1 :=
      (map_zero (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i1)
        ((D.chart i1).symm (chartAt (BaseModel g n) b b, w1)))).symm.trans h1
    rw [← h2, norm_zero] at hn1
    exact zero_ne_one hn1

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness
