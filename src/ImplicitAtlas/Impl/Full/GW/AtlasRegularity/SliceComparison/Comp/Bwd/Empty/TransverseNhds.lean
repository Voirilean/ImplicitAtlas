import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartSolve

/-!
# Transverse Neighborhood Around the Slice Center (`IsEmpty ι`)

For an assembled B.1 slice `S` with empty thickening index set `IsEmpty ι`, proves:
1. `holomorphic_of_isModuliPoint`: every `t : S.Solutions` is `J`-holomorphic on its
   normalization (since the empty-sum perturbation vanishes identically);
2. `exists_transverse_nhds`: there is an open neighborhood `W₁` of `⟨S.center, hc⟩` in
   `S.Solutions` together with adapted codimension-2 charts `(c_j, p_j)` for `S.stab.D`
   around each auxiliary mark `j : Fin S.stab.ℓ`, such that every `t ∈ W₁` hits `S.stab.D`
   transversely inside `(c_j, p_j)` at `S.P.F.mark (Fin.natAdd n j) t.val.base`.
-/
noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SliceHomeoBwdStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartSolve

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.TransverseNhds

section Main

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}

/-- An adapted local codimension-2 chart for `D` at an interior point. -/
structure LocalDivChart (J : TameJ M) (D : IncidenceDivisor E X) where
  c : PartialHomeomorph X E
  hc : letI := J.ac.manifold; c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X
  p_lin : E →L[ℝ] ℝ × ℝ
  hchar : ∀ x ∈ c.source, (x ∈ D.carrier ↔ p_lin (c x) = 0) ∧ x ∉ D.bdry

/-- When `IsEmpty ι`, any assembled slice `S` has zero perturbation, so every `t : S.Solutions`
is `J`-holomorphic on its normalization. -/
theorem holomorphic_of_isModuliPoint {ι : Type} [Fintype ι] [IsEmpty ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α} (S : Slice a)
    (hAssem : S.Assembled) (t : S.Solutions) :
    IsHolomorphicOnNormalization J (S.P.geom.norm t.val.base).surface
      (S.P.geom.norm t.val.base).ν t.val.map := by
  obtain ⟨hx, hsmooth, _, _, _, _, heq⟩ := t.property
  obtain ⟨χ, _, _, hχeq⟩ := hAssem
  refine ⟨hsmooth, fun z v => ?_⟩
  have h0 := heq z v
  have hlam : S.input.perturbation.pullback t.val.param t.val.base
      (fun i => (t.val.pts i).1) (fun i => ⟨hx i, (t.val.pts i).2⟩) z
      (t.val.map ((S.P.geom.norm t.val.base).ν z)) v = 0 := by
    change S.lam.pullback t.val.param t.val.base
      (fun i => (t.val.pts i).1) (fun i => ⟨hx i, (t.val.pts i).2⟩) z
      (t.val.map ((S.P.geom.norm t.val.base).ν z)) v = 0
    rw [hχeq]
    have hsum : S.sum (fun i => (t.val.pts i).1) t.val.param t.val.base z
        (t.val.map ((S.P.geom.norm t.val.base).ν z)) v = 0 := by
      unfold Slice.sum
      exact Finset.sum_of_isEmpty _
    rw [hsum, smul_zero]
  dsimp only [AN.gwResidual, Slice.input] at h0
  change AN.antilinearPart _ _ _ _ + S.lam.pullback _ _ _ _ _ _ _ = 0 at h0
  have hlam' : S.lam.pullback t.val.param t.val.base
      (fun i => (t.val.pts i).1) (fun i => ⟨hx i, (t.val.pts i).2⟩) z
      (t.val.map ((S.P.geom.norm t.val.base).ν z)) v = 0 := hlam
  rw [hlam', add_zero] at h0
  exact h0

private lemma center_norm_eq {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α} (S : Slice a)
    (q : (S.P.geom.norm S.s).surface.carrier) :
    let Φ := S.iso.lift.trans (S.P.norm S.s)
    (S.P.geom.norm S.s).ν q =
      S.P.realise S.s (S.iso.hom (a.domain.curve.ν (Φ.symm q))) := by
  intro Φ
  have h1 : S.iso.hom (a.domain.curve.ν (Φ.symm q)) =
      (S.P.obj S.s).val.curve.ν (S.iso.lift (Φ.symm q)) := S.iso.hom_ν (Φ.symm q)
  have h2 : S.P.norm S.s (S.iso.lift (Φ.symm q)) = q := Φ.apply_symm_apply q
  rw [h1, S.P.descent S.s, h2]

private lemma center_map_comp_norm {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α} (S : Slice a)
    (q : (S.P.geom.norm S.s).surface.carrier) :
    let Φ := S.iso.lift.trans (S.P.norm S.s)
    S.center.map ((S.P.geom.norm S.s).ν q) = a.u (a.domain.curve.ν (Φ.symm q)) := by
  intro Φ
  rw [center_norm_eq S q]
  simp [Slice.center, Φ]

private lemma mark_natAdd_eq {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α} (S : Slice a)
    (j : Fin S.stab.ℓ) :
    S.P.realise S.s (S.iso.hom (S.stab.y j)) =
      ⟨S.P.F.mark (Fin.natAdd n j) S.s, S.P.F.mark_section _ _⟩ := by
  apply Subtype.ext
  have hadd : (addMarks a.domain S.stab.ℓ S.stab.y S.stab.legal).mark (Fin.natAdd n j) =
      S.stab.y j := by
    change Sum.elim a.domain.mark S.stab.y
      (finSumFinEquiv.symm (Fin.natAdd n j)) = S.stab.y j
    have : finSumFinEquiv.symm (Fin.natAdd n j) = Sum.inr j := by
      apply finSumFinEquiv.injective; simp
    rw [this]; rfl
  rw [← hadd, S.iso.hom_mark (Fin.natAdd n j), S.P.mark S.s (Fin.natAdd n j)]

private lemma center_aux_mark_smooth {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α} (S : Slice a)
    (j : Fin S.stab.ℓ) :
    S.P.F.mark (Fin.natAdd n j) S.s ∈
      S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) := by
  by_contra hns
  obtain ⟨q₁, q₂, hne, hlifts⟩ := (S.P.geom.norm S.s).two_lifts
    ⟨S.P.F.mark (Fin.natAdd n j) S.s, S.P.F.mark_section _ _⟩ hns
  let Φ := S.iso.lift.trans (S.P.norm S.s)
  have h1 : (S.P.geom.norm S.s).ν q₁ = S.P.realise S.s (S.iso.hom (S.stab.y j)) := by
    rw [mark_natAdd_eq S j]; exact (hlifts q₁).mpr (Or.inl rfl)
  have h2 : (S.P.geom.norm S.s).ν q₂ = S.P.realise S.s (S.iso.hom (S.stab.y j)) := by
    rw [mark_natAdd_eq S j]; exact (hlifts q₂).mpr (Or.inr rfl)
  rw [center_norm_eq S q₁] at h1
  rw [center_norm_eq S q₂] at h2
  have hc1 : a.domain.curve.ν (Φ.symm q₁) = S.stab.y j :=
    S.iso.hom.injective ((S.P.realise S.s).injective h1)
  have hc2 : a.domain.curve.ν (Φ.symm q₂) = S.stab.y j :=
    S.iso.hom.injective ((S.P.realise S.s).injective h2)
  have hspec : S.stab.y j ∉ specialPoints a.domain :=
    (S.stab.transverse.2.2 (S.stab.y j) (S.stab.hits j).1).1
  exact hspec (Or.inl ⟨Φ.symm q₁, Φ.symm q₂, fun heq => hne (Φ.symm.injective heq), hc1, hc2⟩)

set_option maxHeartbeats 1600000 in
/-- Open neighborhood `W₁` of `⟨S.center, hc⟩` in `S.Solutions` on which every auxiliary mark
`Fin.natAdd n j` hits `S.stab.D` transversely inside an adapted chart `dc j`. -/
theorem exists_transverse_nhds {ι : Type} [Fintype ι] [IsEmpty ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α} (S : Slice a)
    (hol : atlas.Holomorphic) (hAssem : S.Assembled) (hC1 : PerturbedC1Close)
    (hc : S.center.IsModuliPoint S.input) :
    ∃ (W₁ : Set S.Solutions) (dc : Fin S.stab.ℓ → LocalDivChart J S.stab.D),
      IsOpen W₁ ∧ (⟨S.center, hc⟩ : S.Solutions) ∈ W₁ ∧
      ∀ t ∈ W₁, ∀ j : Fin S.stab.ℓ,
        let pt : S.P.F.fibre t.val.base :=
          ⟨S.P.F.mark (Fin.natAdd n j) t.val.base, S.P.F.mark_section _ _⟩
        t.val.map pt ∈ (dc j).c.source ∧
        (dc j).p_lin ((dc j).c (t.val.map pt)) = 0 ∧
        ∀ w_n : (S.P.geom.norm t.val.base).surface.carrier,
          ((S.P.geom.norm t.val.base).ν w_n).val = pt.1 →
          Function.Surjective ((dc j).p_lin.comp
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (dc j).c (t.val.map ((S.P.geom.norm t.val.base).ν w_n))).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (t.val.map ∘ (S.P.geom.norm t.val.base).ν) w_n))) := by
  letI := J.ac.manifold
  letI : FiniteDimensional ℝ E := J.ac.finite
  have hP_hol : CurvePatchHolomorphic S.P := by
    obtain ⟨x, hx⟩ := S.fromAtlas
    rw [hx]
    exact hol g (n + S.stab.ℓ) S.stab.range_ok x
  have hu₀_hol : IsHolomorphicOnNormalization J (S.P.geom.norm S.s).surface
      (S.P.geom.norm S.s).ν S.center.map :=
    holomorphic_of_isModuliPoint S hAssem ⟨S.center, hc⟩
  -- For each `j`, build an adapted chart `dc j` and apply `ChartSolve` on `S.P`.
  have hstep : ∀ j : Fin S.stab.ℓ,
      ∃ (dcj : LocalDivChart J S.stab.D) (U_B : Set S.P.B) (δ : ℝ),
        IsOpen U_B ∧ S.s ∈ U_B ∧ 0 < δ ∧
        ∀ t : S.Solutions, t.val.base ∈ U_B →
          S.metric.hausdorffEdist t.val.graph S.center.graph < ENNReal.ofReal δ →
          let pt : S.P.F.fibre t.val.base :=
            ⟨S.P.F.mark (Fin.natAdd n j) t.val.base, S.P.F.mark_section _ _⟩
          t.val.map pt ∈ dcj.c.source ∧
          dcj.p_lin (dcj.c (t.val.map pt)) = 0 ∧
          ∀ w_n : (S.P.geom.norm t.val.base).surface.carrier,
            ((S.P.geom.norm t.val.base).ν w_n).val = pt.1 →
            Function.Surjective (dcj.p_lin.comp
              ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) dcj.c (t.val.map ((S.P.geom.norm t.val.base).ν w_n))).comp
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (t.val.map ∘ (S.P.geom.norm t.val.base).ν) w_n))) := by
    intro j
    let p₀ : S.P.T := S.P.F.mark (Fin.natAdd n j) S.s
    have hp₀_proj : S.P.F.proj p₀ = S.s := S.P.F.mark_section _ _
    have hp₀_smooth := center_aux_mark_smooth S j
    have hu₀_val : S.center.map ⟨p₀, hp₀_proj⟩ = a.u (S.stab.y j) := by
      rw [← mark_natAdd_eq S j]
      simp [Slice.center]
    have hx₀_int : S.center.map ⟨p₀, hp₀_proj⟩ ∈ S.stab.D.interior := by
      rw [hu₀_val]; exact S.stab.hits j
    -- Extract adapted codimension-2 chart at `x₀ := S.center.map ⟨p₀, hp₀_proj⟩`.
    obtain ⟨c, hc_atlas, hx₀_src, p_lin, hp_surj, hnorm_surj, htang, hbranch⟩ :=
      S.stab.D.localModel _ hx₀_int.1
    have hchar_both : ∀ x ∈ c.source, (x ∈ S.stab.D.carrier ↔ p_lin (c x) = 0) ∧ x ∉ S.stab.D.bdry := by
      rcases hbranch with ⟨_, hok⟩ | ⟨hbd, _⟩
      · exact hok
      · exact (hx₀_int.2 hbd).elim
    let dcj : LocalDivChart J S.stab.D :=
      { c := c
        hc := hc_atlas
        p_lin := p_lin
        hchar := hchar_both }
    have hu₀_zero : p_lin (c (S.center.map ⟨p₀, hp₀_proj⟩)) = 0 :=
      (hchar_both _ hx₀_src).1.mp hx₀_int.1
    -- Prove transversality of `S.center.map` at `p₀` in `(c, p_lin)`.
    have htrans₀ : ∀ w₀ : (S.P.geom.norm S.s).surface.carrier,
        ((S.P.geom.norm S.s).ν w₀).val = p₀ →
        Function.Surjective (p_lin.comp
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (S.center.map ((S.P.geom.norm S.s).ν w₀))).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (S.center.map ∘ (S.P.geom.norm S.s).ν) w₀))) := by
      intro w₀ hw₀
      let Φ := S.iso.lift.trans (S.P.norm S.s)
      have hν_w₀ : (S.P.geom.norm S.s).ν w₀ = ⟨p₀, hp₀_proj⟩ := Subtype.ext hw₀
      have hval_w₀ : S.center.map ((S.P.geom.norm S.s).ν w₀) = a.u (S.stab.y j) := by
        rw [hν_w₀, hu₀_val]
      have hΦsymm_w₀ : Φ.symm w₀ = branchAt a.domain (S.stab.y j) := by
        have h1 : a.domain.curve.ν (Φ.symm w₀) = S.stab.y j := by
          have := hν_w₀
          rw [center_norm_eq S w₀, ← mark_natAdd_eq S j] at this
          exact S.iso.hom.injective ((S.P.realise S.s).injective this)
        exact (branchAt_unique a.domain (S.stab.y j)
          (S.stab.transverse.2.2 (S.stab.y j) (S.stab.hits j).1).1 (Φ.symm w₀) h1).symm
      have hrange_c : LinearMap.range (curveDerivative a.domain a.u (S.stab.y j)) ⊔
          S.stab.D.tangent (a.u (S.stab.y j)) = ⊤ :=
        (normalDerivative_surjective_iff S.stab.D a.domain a.u (S.stab.y j)).mp
          (S.stab.transverse.2.2 (S.stab.y j) (S.stab.hits j).1).2
      have hΦdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm w₀ :=
        (contMDiff_real_of_complex Φ.symm.contMDiff).mdifferentiable (by simp) w₀
      have hΦdiff' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (branchAt a.domain (S.stab.y j)) :=
        (contMDiff_real_of_complex Φ.contMDiff).mdifferentiable (by simp) _
      have hudiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) (Φ.symm w₀) :=
        a.smooth.mdifferentiable (by simp) _
      have hdΦ_surj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm w₀) := by
        intro v
        have hΦw₀ : Φ (branchAt a.domain (S.stab.y j)) = w₀ := by
          rw [← hΦsymm_w₀, Φ.apply_symm_apply]
        refine ⟨hΦw₀ ▸ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (branchAt a.domain (S.stab.y j)) v, ?_⟩
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
          (branchAt a.domain (S.stab.y j))
          ((contMDiff_real_of_complex Φ.symm.contMDiff).mdifferentiable (by simp) _) hΦdiff'
        have hid : Φ.symm ∘ Φ = id := funext Φ.symm_apply_apply
        rw [hid, mfderiv_id] at hcomp
        have happly := congrArg (fun f : TangentSpace 𝓘(ℝ, ℂ) (branchAt a.domain (S.stab.y j)) →L[ℝ]
            TangentSpace 𝓘(ℝ, ℂ) (branchAt a.domain (S.stab.y j)) => f v) hcomp.symm
        have hcast_eq : ∀ {q₁ q₂ : (S.P.geom.norm S.s).surface.carrier} (hq : q₁ = q₂) (w : ℂ),
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q₂ (hq ▸ w) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm q₁ w := by
          rintro q₁ _ rfl w; rfl
        rw [hcast_eq hΦw₀]
        simpa [ContinuousLinearMap.comp_apply] using happly
      -- Deduce `range (mfderiv (S.center.map ∘ ν) w₀) ⊔ D.tangent x₀ = ⊤`.
      have hmap_eq : (S.center.map ∘ (S.P.geom.norm S.s).ν) =
          (a.u ∘ a.domain.curve.ν) ∘ Φ.symm := funext fun q => center_map_comp_norm S q
      have hsup : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
            (S.center.map ∘ (S.P.geom.norm S.s).ν) w₀).toLinearMap ⊔
          S.stab.D.tangent (S.center.map ((S.P.geom.norm S.s).ν w₀)) = ⊤ := by
        rw [hval_w₀]
        apply top_unique
        rw [← hrange_c]
        refine sup_le ?_ le_sup_right
        rintro y ⟨v, rfl⟩
        obtain ⟨u, hu⟩ := hdΦ_surj v
        refine Submodule.mem_sup_left ⟨u, ?_⟩
        rw [hmap_eq]
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E))
          w₀ hudiff hΦdiff
        have hcast : curveDerivative a.domain a.u (S.stab.y j) v =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) (branchAt a.domain (S.stab.y j)) v := by
          simp [curveDerivative]; rfl
        rw [hcast, hcomp]
        change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) (Φ.symm w₀)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm w₀ u) = _
        rw [hu]
        have hmf : ∀ {b₁ b₂ : a.domain.curve.surface.carrier} (_ : b₁ = b₂) (z : ℂ),
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) b₁ z =
              mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.u ∘ a.domain.curve.ν) b₂ z := by
          rintro b₁ _ rfl z; rfl
        exact hmf hΦsymm_w₀ v
      -- Combine `hsup` with `hnorm_surj` and `htang` (at `⟨p₀, hp₀_proj⟩ = ν w₀`).
      intro target
      let normal : TangentSpace 𝓘(ℝ, E) (S.center.map ((S.P.geom.norm S.s).ν w₀)) →L[ℝ] ℝ × ℝ :=
        p_lin.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (S.center.map ((S.P.geom.norm S.s).ν w₀)))
      have hnorm_surj' : Function.Surjective normal := by
        change Function.Surjective (p_lin.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => c y)
          (S.center.map ((S.P.geom.norm S.s).ν w₀))))
        rw [hν_w₀]
        simpa only [modelWithCornersSelf_coe, id_eq] using hnorm_surj
      have htang' : S.stab.D.tangent (S.center.map ((S.P.geom.norm S.s).ν w₀)) =
          LinearMap.ker normal.toLinearMap := by
        change S.stab.D.tangent (S.center.map ((S.P.geom.norm S.s).ν w₀)) =
          LinearMap.ker (p_lin.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => c y)
            (S.center.map ((S.P.geom.norm S.s).ν w₀)))).toLinearMap
        rw [hν_w₀]
        simpa only [modelWithCornersSelf_coe, id_eq] using htang
      obtain ⟨w, hw⟩ := hnorm_surj' target
      have hw_mem : w ∈ LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
            (S.center.map ∘ (S.P.geom.norm S.s).ν) w₀).toLinearMap ⊔
          S.stab.D.tangent (S.center.map ((S.P.geom.norm S.s).ν w₀)) := by
        rw [hsup]; trivial
      obtain ⟨y₁, ⟨u, rfl⟩, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hw_mem
      rw [htang', LinearMap.mem_ker] at hy₂
      refine ⟨u, ?_⟩
      rw [map_add] at hw
      have hy₂' : normal y₂ = 0 := hy₂
      rw [hy₂', add_zero] at hw
      exact hw
    -- Apply `ChartSolve.exists_unique_transverse_intersection` on `S.P`.
    obtain ⟨W_p, U_B₀, δ, hWp_open, hp₀_Wp, _, hUB₀_open, hs_UB₀, hδ_pos, hsolve⟩ :=
      exists_unique_transverse_intersection hP_hol J hC1 S.metric hp₀_proj hp₀_smooth
        Set.univ isOpen_univ (mem_univ _) S.center.map hu₀_hol c hc_atlas p_lin
        c.source S.stab.D.carrier c.open_source Subset.rfl hx₀_src hu₀_zero
        (fun x hx => (hchar_both x hx).1) htrans₀
    let U_B : Set S.P.B := U_B₀ ∩ (S.P.F.mark (Fin.natAdd n j)) ⁻¹' W_p
    have hUB_open : IsOpen U_B :=
      hUB₀_open.inter (hWp_open.preimage (S.P.F.mark_continuous (Fin.natAdd n j)))
    have hs_UB : S.s ∈ U_B := ⟨hs_UB₀, hp₀_Wp⟩
    refine ⟨dcj, U_B, δ, hUB_open, hs_UB, hδ_pos, fun t ht_UB ht_hd => ?_⟩
    have ht_hol := holomorphic_of_isModuliPoint S hAssem t
    obtain ⟨w, hw_Wp, hw_car, hw_src, hw_trans, hw_uniq⟩ :=
      hsolve t.val.base ht_UB.1 t.val.map ht_hol ht_hd
    intro pt
    have hpt_car : t.val.map pt ∈ S.stab.D.carrier :=
      (t.property.choose_spec.2.2.1 j).1
    have hpt_eq : pt = w := hw_uniq pt ht_UB.2 hpt_car
    rw [hpt_eq]
    exact ⟨hw_src, (hchar_both _ hw_src).1.mp hw_car, hw_trans⟩
  choose dc U_B δ hUB_open hs_UB hδ_pos hgood using hstep
  -- Intersect over all `j : Fin S.stab.ℓ` to get an open neighborhood `W₁` in `S.Solutions`.
  let W_j : Fin S.stab.ℓ → Set S.Solutions := fun j =>
    (fun t : S.Solutions => t.val.base) ⁻¹' U_B j ∩
    {t : S.Solutions | S.metric.hausdorffEdist t.val.graph S.center.graph < ENNReal.ofReal (δ j)}
  have hWj_open : ∀ j, IsOpen (W_j j) := fun j => by
    refine IsOpen.inter ?_ ?_
    · exact (hUB_open j).preimage
        ((AN.GWTuple.continuous_base (I := S.input)).comp continuous_subtype_val)
    · exact (@Continuous.isOpen_preimage (AN.GWTuple S.input) (Set (S.P.T × X)) _
          S.metric.hausdorffTopology AN.GWTuple.graph
          (AN.GWTuple.continuous_graph (I := S.input))
          (@EMetric.ball (Set (S.P.T × X)) S.metric.setPseudoEMetric
            S.center.graph (ENNReal.ofReal (δ j)))
          (@EMetric.isOpen_ball (Set (S.P.T × X)) S.metric.setPseudoEMetric _ _)).preimage
        continuous_subtype_val
  have hWj_mem : ∀ j, (⟨S.center, hc⟩ : S.Solutions) ∈ W_j j := fun j => by
    refine ⟨hs_UB j, ?_⟩
    change S.metric.hausdorffEdist S.center.graph S.center.graph < ENNReal.ofReal (δ j)
    letI : PseudoEMetricSpace (Set (S.P.T × X)) := S.metric.setPseudoEMetric
    change edist S.center.graph S.center.graph < ENNReal.ofReal (δ j)
    rw [edist_self]
    exact ENNReal.ofReal_pos.mpr (hδ_pos j)
  refine ⟨⋂ j, W_j j, dc, isOpen_iInter_of_finite hWj_open, mem_iInter.mpr hWj_mem, ?_⟩
  intro t ht j
  have htj := mem_iInter.mp ht j
  exact hgood j t htj.1 htj.2

end Main

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.TransverseNhds
end
