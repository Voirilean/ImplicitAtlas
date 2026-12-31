import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.NodeVanish
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.TangentOps

/-!
# Assembled nodal perturbation for Pardon (B.1.9)

Proves smoothness of `lamVal`, verifies pullback agreement on normalised fibres,
and packages the result as `AN.NodalPerturbation` with cutoff `χ`.
-/

set_option maxHeartbeats 800000
noncomputable section
open scoped Manifold ContDiff Topology Bundle Classical
open Set Filter Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

section AssemblePerturbation

private theorem isManifold_pi_self {κ E M : Type*} [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] :
    IsManifold (ModelWithCorners.pi (fun _ : κ => 𝓘(ℝ, E))) ∞ (κ → M) := by
  have hG : HasGroupoid (κ → M) (contDiffGroupoid ∞ (ModelWithCorners.pi (fun _ : κ => 𝓘(ℝ, E)))) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    rcases he with ⟨f, hf, rfl⟩; rcases he' with ⟨g, hg, rfl⟩
    have hcomp : ∀ j, ((f j).symm.trans (g j)) ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) :=
      fun j => HasGroupoid.compatible (hf j (mem_univ j)) (hg j (mem_univ j))
    refine ⟨contDiffOn_pi.mpr fun j => ?_, contDiffOn_pi.mpr fun j => ?_⟩
    · exact (hcomp j).1.comp (contDiff_apply ℝ E j).contDiffOn fun x hx =>
        ⟨⟨hx.1.1 j (mem_univ j), hx.1.2 j (mem_univ j)⟩, ⟨x j, rfl⟩⟩
    · exact (hcomp j).2.comp (contDiff_apply ℝ E j).contDiffOn fun x hx =>
        ⟨⟨hx.1.1 j (mem_univ j), hx.1.2 j (mem_univ j)⟩, ⟨x j, rfl⟩⟩
  exact @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ hG

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {g n ℓ : ℕ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Smoothness (`AN.IsSmoothVerticalForm`) of `lamVal e`. -/
theorem lamVal_smooth
    {P : CurvePatch g (n + ℓ)} [IsManifold 𝓘(ℝ, TotalModel g (n + ℓ)) ∞ P.T]
    [IsManifold 𝓘(ℝ, V) ∞ X]
    {α : ι → ThickeningDatum g n atlas J}
    (index : Vertical.Labels α ≃ Fin (∑ i, (α i).r))
    (lift : ∀ i, Vertical.Relabelling P (α i))
    (hlift_open : ∀ i, ContMDiffOn
      ((ModelWithCorners.pi (fun _ : Fin (α i).r => 𝓘(ℝ, TotalModel g (n + ℓ)))).prod
        𝓘(ℝ, TotalModel g (n + ℓ)))
      𝓘(ℝ, TotalModel g (n + (α i).r)) ∞
      (fun q : (Fin (α i).r → P.T) × P.T => (lift i).lift q.1 q.2)
      {q | (P.F.proj q.2, q.1) ∈ (lift i).domain})
    (χ : P.B × (Fin (∑ i, (α i).r) → P.T) → ℝ)
    (hχ_sm : ContMDiff
      (𝓘(ℝ, BaseModel g (n + ℓ)).prod
        (ModelWithCorners.pi (fun _ : Fin (∑ i, (α i).r) => 𝓘(ℝ, TotalModel g (n + ℓ)))))
      𝓘(ℝ, ℝ) ∞ χ)
    (hχ_supp : tsupport χ ⊆ {q | ∀ i, (q.1, selPts index i q.2) ∈ (lift i).domain})
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coeff : E ≃ₗ[ℝ] Coeff α) (e : E) :
    AN.IsSmoothVerticalForm (lamVal index lift hlift_open χ coeff e) := by
  classical
  let N := ∑ i, (α i).r
  let IB := 𝓘(ℝ, BaseModel g (n + ℓ))
  let IC := 𝓘(ℝ, TotalModel g (n + ℓ))
  let IX := 𝓘(ℝ, V)
  letI : IsManifold IB ∞ P.B := P.geom.base
  letI : IsManifold IC ∞ P.T := P.geom.total
  letI : IsManifold IX ∞ X := J.ac.manifold
  let W_all : Set (P.B × (Fin N → P.T)) := {q | ∀ i, (q.1, selPts index i q.2) ∈ (lift i).domain}
  have hsel_cont : ∀ i, Continuous (selPts (P := P) index i) := fun i =>
    continuous_pi fun j => continuous_apply (index ⟨i, j⟩)
  have hsel_sm : ∀ i, ContMDiff (ModelWithCorners.pi (fun _ : Fin N => IC))
      (ModelWithCorners.pi (fun _ : Fin (α i).r => IC)) ∞ (selPts (P := P) index i) := fun i =>
    contMDiff_pi_reindex (fun j => index ⟨i, j⟩)
  have hW_open : IsOpen W_all := by
    have : W_all = ⋂ i : ι, (fun q : P.B × (Fin N → P.T) => (q.1, selPts index i q.2)) ⁻¹'
        (lift i).domain := by ext q; simp [W_all]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      (lift i).isOpen.preimage (continuous_fst.prod_mk ((hsel_cont i).comp continuous_snd))
  let M_amb := (Fin N → P.T) × TangentBundle IC P.T × X
  let IM_amb := (ModelWithCorners.pi (fun _ : Fin N => IC)).prod (IC.tangent.prod IX)
  let S_dom : Set M_amb :=
    {p | P.F.InFibreProduct IB IC p.1 p.2.1.proj ∧ p.2.1.snd ∈ P.F.vertical IB IC p.2.1.proj}
  choose gi hgi_sm hgi_eq using fun i => (α i).perturbation.form.smooth (coeff e i)
  let g_fn : M_amb → TangentBundle IX X := fun p =>
    if h : P.F.InFibreProduct IB IC p.1 p.2.1.proj ∧
        p.2.1.snd ∈ P.F.vertical IB IC p.2.1.proj then
      ⟨p.2.2, lamVal index lift hlift_open χ coeff e ⟨(p.1, p.2.1.proj), h.1⟩ p.2.2 ⟨p.2.1.snd, h.2⟩⟩
    else ⟨p.2.2, 0⟩
  refine ⟨g_fn, ?_, fun t c h x v => by simp [g_fn, IB, IC, h, v.property]⟩
  intro p₀ hp₀
  have hproj_base : ContMDiff IM_amb IB ∞ (fun p : M_amb => P.F.proj p.2.1.proj) :=
    P.geom.projection.comp ((Bundle.contMDiff_proj (TangentSpace IC)).comp
      (contMDiff_fst.comp contMDiff_snd))
  have hbase_X : ContMDiff IM_amb IX ∞ (fun p : M_amb => p.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  by_cases hdom₀_p : (P.F.proj p₀.2.1.proj, p₀.1) ∈ W_all
  · let O_dom : Set M_amb := {p | (P.F.proj p.2.1.proj, p.1) ∈ W_all}
    have hO_open : IsOpen O_dom :=
      hW_open.preimage (hproj_base.continuous.prod_mk continuous_fst)
    have hχ_on : ContMDiffOn IM_amb 𝓘(ℝ, ℝ) ∞
        (fun p : M_amb => χ (P.F.proj p.2.1.proj, p.1)) (S_dom ∩ O_dom) :=
      (hχ_sm.comp (hproj_base.prod_mk contMDiff_fst)).contMDiffOn
    have hterm_sm : ∀ i ∈ (Finset.univ : Finset ι),
        ContMDiffOn IM_amb IX.tangent ∞
          (fun p : M_amb => (⟨p.2.2,
            if h : P.F.InFibreProduct IB IC p.1 p.2.1.proj ∧
                p.2.1.snd ∈ P.F.vertical IB IC p.2.1.proj then
              termForm index lift hlift_open coeff i e ⟨(p.1, p.2.1.proj), h.1⟩ p.2.2 ⟨p.2.1.snd, h.2⟩
            else 0⟩ : TangentBundle IX X))
          (S_dom ∩ O_dom) := by
      intro i _
      letI : IsManifold 𝓘(ℝ, TotalModel g (n + (α i).r)) ∞ (α i).C := (α i).family.geom.total
      let U_i_open : Set ((Fin (α i).r → P.T) × P.T) :=
        {q | (P.F.proj q.2, q.1) ∈ (lift i).domain}
      have hUi_open : IsOpen U_i_open :=
        (lift i).isOpen.preimage
          ((P.geom.projection.continuous.comp continuous_snd).prod_mk continuous_fst)
      haveI : (ModelWithCorners.pi (fun _ : Fin (α i).r => IC)).Boundaryless :=
        ⟨by ext x; exact ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩⟩
      haveI : IsManifold (ModelWithCorners.pi (fun _ : Fin (α i).r => IC)) ∞ (Fin (α i).r → P.T) :=
        isManifold_pi_self
      have hptm := contMDiffOn_param_tangentMap
        (I₁ := ModelWithCorners.pi (fun _ : Fin (α i).r => IC))
        (I₂ := IC) (IN := 𝓘(ℝ, TotalModel g (n + (α i).r))) hUi_open (hlift_open i)
      have hpair_sm : ContMDiff IM_amb
          ((ModelWithCorners.pi (fun _ : Fin (α i).r => IC)).prod IC.tangent) ∞
          (fun p : M_amb => (selPts index i p.1, p.2.1)) :=
        ((hsel_sm i).comp contMDiff_fst).prod_mk (contMDiff_fst.comp contMDiff_snd)
      have hlift_tan : ContMDiffOn IM_amb 𝓘(ℝ, TotalModel g (n + (α i).r)).tangent ∞
          (fun p : M_amb =>
            (⟨(lift i).lift (selPts index i p.1) p.2.1.proj,
              mfderiv IC 𝓘(ℝ, TotalModel g (n + (α i).r)) ((lift i).lift (selPts index i p.1))
                p.2.1.proj p.2.1.snd⟩ :
              TangentBundle 𝓘(ℝ, TotalModel g (n + (α i).r)) (α i).C))
          (S_dom ∩ O_dom) :=
        hptm.comp hpair_sm.contMDiffOn fun p hp => hp.2 i
      let emptyPt : Fin 0 → (α i).C := fun k => Fin.elim0 k
      have harg_sm : ContMDiffOn IM_amb
          ((ModelWithCorners.pi (fun _ : Fin 0 => 𝓘(ℝ, TotalModel g (n + (α i).r)))).prod
            (𝓘(ℝ, TotalModel g (n + (α i).r)).tangent.prod IX)) ∞
          (fun p : M_amb =>
            (emptyPt,
             (⟨(lift i).lift (selPts index i p.1) p.2.1.proj,
               mfderiv IC 𝓘(ℝ, TotalModel g (n + (α i).r)) ((lift i).lift (selPts index i p.1))
                 p.2.1.proj p.2.1.snd⟩ :
               TangentBundle 𝓘(ℝ, TotalModel g (n + (α i).r)) (α i).C),
             p.2.2))
          (S_dom ∩ O_dom) :=
        contMDiffOn_const.prod_mk (hlift_tan.prod_mk hbase_X.contMDiffOn)
      have hgi_comp : ContMDiffOn IM_amb IX.tangent ∞
          (fun p : M_amb =>
            gi i (emptyPt,
              (⟨(lift i).lift (selPts index i p.1) p.2.1.proj,
                mfderiv IC 𝓘(ℝ, TotalModel g (n + (α i).r)) ((lift i).lift (selPts index i p.1))
                  p.2.1.proj p.2.1.snd⟩ :
                TangentBundle 𝓘(ℝ, TotalModel g (n + (α i).r)) (α i).C),
              p.2.2))
          (S_dom ∩ O_dom) := by
        refine (hgi_sm i).comp harg_sm fun p hp => ?_
        have hprops := relabel_deriv_props (lift i) (hlift_open i)
          (P.F.proj p.2.1.proj) (selPts index i p.1) (fun j => (hp.1.1.2 (index ⟨i, j⟩)).2)
          (hp.2 i) p.2.1.proj rfl hp.1.1.1
        exact ⟨⟨hprops.choose, fun k => Fin.elim0 k⟩, hprops.choose_spec.1 ⟨p.2.1.snd, hp.1.2⟩⟩
      refine hgi_comp.congr fun p hp => ?_
      have hprops := relabel_deriv_props (lift i) (hlift_open i)
        (P.F.proj p.2.1.proj) (selPts index i p.1) (fun j => (hp.1.1.2 (index ⟨i, j⟩)).2)
        (hp.2 i) p.2.1.proj rfl hp.1.1.1
      have heq := hgi_eq i emptyPt ((lift i).lift (selPts index i p.1) p.2.1.proj)
        ⟨hprops.choose, fun k => Fin.elim0 k⟩ p.2.2
        ⟨mfderiv IC 𝓘(ℝ, TotalModel g (n + (α i).r)) ((lift i).lift (selPts index i p.1))
          p.2.1.proj p.2.1.snd, hprops.choose_spec.1 ⟨p.2.1.snd, hp.1.2⟩⟩
      have hp1 : P.F.InFibreProduct IB IC p.1 p.2.1.proj ∧
          p.2.1.snd ∈ P.F.vertical IB IC p.2.1.proj := hp.1
      rw [dif_pos hp1]
      simp only [termForm, dif_pos (hp.2 i)]
      dsimp only [LinearMap.comp_apply, LinearMap.codRestrict, LinearMap.domRestrict,
        LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe]
      exact heq.symm
    have hsum_sm := contMDiffOn_tangent_sum (Finset.univ : Finset ι) hbase_X.contMDiffOn hterm_sm
    have hsmul_sm := contMDiffOn_tangent_smul hχ_on hsum_sm
    have hg_on : ContMDiffOn IM_amb IX.tangent ∞ g_fn (S_dom ∩ O_dom) := by
      refine hsmul_sm.congr fun p hp => ?_
      have hp1 : P.F.InFibreProduct IB IC p.1 p.2.1.proj ∧
          p.2.1.snd ∈ P.F.vertical IB IC p.2.1.proj := hp.1
      simp only [g_fn, lamVal, dif_pos hp1, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.smul_apply, LinearMap.sum_apply]
    exact (hg_on p₀ ⟨hp₀, hdom₀_p⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hO_open.mem_nhds hdom₀_p)))
  · let O_zero : Set M_amb := {p | (P.F.proj p.2.1.proj, p.1) ∉ tsupport χ}
    have hO_open : IsOpen O_zero :=
      (isClosed_tsupport χ).isOpen_compl.preimage (hproj_base.continuous.prod_mk continuous_fst)
    have hp₀_zero : p₀ ∈ O_zero := fun hmem => hdom₀_p (hχ_supp hmem)
    have hg_on : ContMDiffOn IM_amb IX.tangent ∞ g_fn (S_dom ∩ O_zero) := by
      refine (contMDiffOn_tangent_zero hbase_X.contMDiffOn).congr fun p hp => ?_
      have hχ0 : χ (P.F.proj p.2.1.proj, p.1) = 0 := image_eq_zero_of_nmem_tsupport hp.2
      have hp1 : P.F.InFibreProduct IB IC p.1 p.2.1.proj ∧
          p.2.1.snd ∈ P.F.vertical IB IC p.2.1.proj := hp.1
      simp only [g_fn, lamVal, dif_pos hp1, hχ0, LinearMap.coe_mk, AddHom.coe_mk,
        zero_smul, LinearMap.zero_apply]
    exact (hg_on p₀ ⟨hp₀, hp₀_zero⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hO_open.mem_nhds hp₀_zero)))

omit [DecidableEq ι] in
/-- Pullback formula matching `Slice.Assembled`. -/
theorem lamVal_pullback_eq
    {P : CurvePatch g (n + ℓ)} {α : ι → ThickeningDatum g n atlas J}
    (index : Vertical.Labels α ≃ Fin (∑ i, (α i).r))
    (lift : ∀ i, Vertical.Relabelling P (α i))
    (hlift_open : ∀ i, ContMDiffOn
      ((ModelWithCorners.pi (fun _ : Fin (α i).r => 𝓘(ℝ, TotalModel g (n + ℓ)))).prod
        𝓘(ℝ, TotalModel g (n + ℓ)))
      𝓘(ℝ, TotalModel g (n + (α i).r)) ∞
      (fun q : (Fin (α i).r → P.T) × P.T => (lift i).lift q.1 q.2)
      {q | (P.F.proj q.2, q.1) ∈ (lift i).domain})
    (χ : P.B × (Fin (∑ i, (α i).r) → P.T) → ℝ)
    (hχ_dom : ∀ b t, χ (b, t) ≠ 0 → ∀ i, (b, selPts index i t) ∈ (lift i).domain)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coeff : E ≃ₗ[ℝ] Coeff α)
    (lam : AN.NodalPerturbation P.geom J.ac (∑ i, (α i).r) E)
    (hval : lam.value = lamVal index lift hlift_open χ coeff) :
    ∀ e b t ht z x v,
      lam.pullback e b t ht z x v =
        χ (b, t) • ∑ i,
          let f := fun q => (lift i).lift (selPts index i t) ((P.geom.norm b).ν q).val
          let w := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r)) f z v
          if h : f z ∈ (α i).family.regular ∧ w ∈ (α i).family.vertical (f z) then
            (α i).lam (coeff e i) ((α i).family.atRegular (f z) h.1) x ⟨w, h.2⟩
          else 0 := by
  classical
  intro e b t ht z x v
  by_cases hχ0 : χ (b, t) = 0
  · rw [hχ0, zero_smul]
    unfold AN.NodalPerturbation.pullback
    dsimp only
    split_ifs with hc
    · have hpr : P.F.proj ((P.geom.norm b).ν z).val = b := ((P.geom.norm b).ν z).property
      simp [hval, lamVal, hpr, hχ0]
    · rfl
  · have hdom_all : ∀ i, (b, selPts index i t) ∈ (lift i).domain := hχ_dom b t hχ0
    have hpr : P.F.proj ((P.geom.norm b).ν z).val = b := ((P.geom.norm b).ν z).property
    unfold AN.NodalPerturbation.pullback
    dsimp only
    split_ifs with hc
    · simp only [hval, lamVal, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        LinearMap.sum_apply, hpr]
      congr 1; apply Finset.sum_congr rfl; intro i _
      simp only [termForm, hpr, dif_pos (hdom_all i)]
      dsimp only [LinearMap.comp_apply, LinearMap.codRestrict, LinearMap.domRestrict,
        LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe]
      have hsm_at : MDifferentiableAt 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + (α i).r))
          ((lift i).lift (selPts index i t)) ((P.geom.norm b).ν z).val :=
        (relabel_smooth_at (lift i) (hlift_open i) (selPts index i t) ((P.geom.norm b).ν z).val
          (hpr.symm ▸ hdom_all i)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp z hsm_at ((P.geom.norm b).smooth.mdifferentiableAt (by simp))
      have hw_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r))
            (fun q => (lift i).lift (selPts index i t) ((P.geom.norm b).ν q).val) z v =
          mfderiv 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + (α i).r))
            ((lift i).lift (selPts index i t)) ((P.geom.norm b).ν z).val
            ((P.geom.norm b).dν z v).val :=
        congrArg (fun L => L v) hcomp
      have hprops := relabel_deriv_props (lift i) (hlift_open i)
        b (selPts index i t) (fun j => (ht (index ⟨i, j⟩)).2) (hdom_all i)
        ((P.geom.norm b).ν z).val hpr hc
      have hcond : (lift i).lift (selPts index i t) ((P.geom.norm b).ν z).val ∈ (α i).family.regular ∧
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r))
            (fun q => (lift i).lift (selPts index i t) ((P.geom.norm b).ν q).val) z v ∈
            (α i).family.vertical ((lift i).lift (selPts index i t) ((P.geom.norm b).ν z).val) :=
        ⟨hprops.choose, hw_eq.symm ▸ hprops.choose_spec.1 ((P.geom.norm b).dν z v)⟩
      rw [dif_pos hcond]
      exact congrArg ((α i).lam (coeff e i) ((α i).family.atRegular _ hprops.choose) x)
        (Subtype.ext hw_eq.symm)
    · have hsum0 : (∑ i : ι,
          let f := fun q => (lift i).lift (selPts index i t) ((P.geom.norm b).ν q).val
          let w := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r)) f z v
          if h : f z ∈ (α i).family.regular ∧ w ∈ (α i).family.vertical (f z) then
            (α i).lam (coeff e i) ((α i).family.atRegular (f z) h.1) x ⟨w, h.2⟩
          else (0 : TangentSpace 𝓘(ℝ, V) x)) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        obtain ⟨m, ψ, hcomm, hreg_iff⟩ :=
          relabel_fibre_iso (lift i) b (selPts index i t) (fun j => (ht (index ⟨i, j⟩)).2) (hdom_all i)
        have hnot_reg : (lift i).lift (selPts index i t) ((P.geom.norm b).ν z).val ∉ (α i).family.regular := by
          rw [hcomm z]
          intro hreg
          exact hc ((hreg_iff z).mpr hreg)
        exact dif_neg (fun h => hnot_reg h.1)
      rw [hsum0, smul_zero]

/-- Construct the assembled nodal perturbation and its cutoff `χ`. -/
theorem build_assembled_perturbation
    (P : CurvePatch g (n + ℓ))
    (α : ι → ThickeningDatum g n atlas J)
    (index : Vertical.Labels α ≃ Fin (∑ i, (α i).r))
    (s : P.B) (t₀ : Fin (∑ i, (α i).r) → P.T)
    (lift : ∀ i, Vertical.Relabelling P (α i))
    (hdom₀ : ∀ i, (s, selPts index i t₀) ∈ (lift i).domain)
    (hlift_open : ∀ i, ContMDiffOn
      ((ModelWithCorners.pi (fun _ : Fin (α i).r => 𝓘(ℝ, TotalModel g (n + ℓ)))).prod
        𝓘(ℝ, TotalModel g (n + ℓ)))
      𝓘(ℝ, TotalModel g (n + (α i).r)) ∞
      (fun q : (Fin (α i).r → P.T) × P.T => (lift i).lift q.1 q.2)
      {q | (P.F.proj q.2, q.1) ∈ (lift i).domain})
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (coeff : E ≃ₗ[ℝ] Coeff α) :
    ∃ (lam : AN.NodalPerturbation P.geom J.ac (∑ i, (α i).r) E)
      (χ : P.B × (Fin (∑ i, (α i).r) → P.T) → ℝ),
      (∀ᶠ q in 𝓝 (s, t₀), χ q = 1) ∧
      (∀ b t, χ (b, t) ≠ 0 → ∀ i, (b, selPts index i t) ∈ (lift i).domain) ∧
      (∀ e b t ht z x v,
        lam.pullback e b t ht z x v =
          χ (b, t) • ∑ i,
            let f := fun q => (lift i).lift (selPts index i t) ((P.geom.norm b).ν q).val
            let w := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r)) f z v
            if h : f z ∈ (α i).family.regular ∧ w ∈ (α i).family.vertical (f z) then
              (α i).lam (coeff e i) ((α i).family.atRegular (f z) h.1) x ⟨w, h.2⟩
            else 0) := by
  classical
  letI : IsManifold 𝓘(ℝ, BaseModel g (n + ℓ)) ∞ P.B := P.geom.base
  letI : IsManifold 𝓘(ℝ, TotalModel g (n + ℓ)) ∞ P.T := P.geom.total
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  haveI : T2Space P.B := P.geom.base_hausdorff
  haveI : T2Space P.T := P.geom.total_hausdorff
  haveI : FiniteDimensional ℝ (BaseModel g (n + ℓ)) := P.geom.base_finite
  haveI : FiniteDimensional ℝ (TotalModel g (n + ℓ)) := P.geom.total_finite
  let W_all : Set (P.B × (Fin (∑ i, (α i).r) → P.T)) :=
    {q | ∀ i, (q.1, selPts index i q.2) ∈ (lift i).domain}
  have hW_open : IsOpen W_all := by
    have : W_all = ⋂ i : ι, (fun q : P.B × (Fin (∑ i, (α i).r) → P.T) =>
        (q.1, selPts index i q.2)) ⁻¹' (lift i).domain := by ext q; simp [W_all]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      (lift i).isOpen.preimage (continuous_fst.prod_mk
        ((continuous_pi fun j => continuous_apply (index ⟨i, j⟩)).comp continuous_snd))
  obtain ⟨χ, hχ_sm, hχ_one, hχ_cpt, hχ_supp⟩ :=
    exists_prod_pi_cutoff (E₁ := BaseModel g (n + ℓ)) (E₂ := TotalModel g (n + ℓ))
      s t₀ hW_open hdom₀
  have hχ_dom : ∀ b t, χ (b, t) ≠ 0 → ∀ i, (b, selPts index i t) ∈ (lift i).domain :=
    fun b t hne => hχ_supp (subset_tsupport χ hne)
  let lam : AN.NodalPerturbation P.geom J.ac (∑ i, (α i).r) E :=
    { finite := inferInstance
      value := lamVal index lift hlift_open χ coeff
      antilinear := lamVal_antilinear index lift hlift_open χ coeff
      smooth := lamVal_smooth index lift hlift_open χ hχ_sm hχ_supp coeff
      zero_near_nodes := lamVal_zero_near_nodes index lift hlift_open χ hχ_cpt hχ_supp coeff }
  exact ⟨lam, χ, hχ_one, hχ_dom,
    lamVal_pullback_eq index lift hlift_open χ hχ_dom coeff lam rfl⟩

end AssemblePerturbation

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build
