import ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Regular
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.LiftDeriv

/-!
# Chart-independent time derivative of the perturbation term

Using the matching `C¹` lift curves `γ, γ₀ : ℝ → M₁.U` from `LiftDeriv` and the `C²` regularity of
`b₁.φ`, we show that the chart-evaluated time derivative of each perturbation term
`(α i).pulled a.domain (vary f (t • u)) (f.φ (t • u) i) (M.coeff (f.center.2 + t • e) i) z w`
exists at `t = 0` and agrees for `(M, f, u, e)` and `(M₀, f₀, v, e₀)`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

section PertDeriv

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

private lemma contMDiffAt_comp_of_on
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
    {g : M' → M''} {f : M → M'} {S : Set M'} {U : Set M} {x : M} {m : WithTop ℕ∞}
    (hg : ContMDiffOn I' I'' ∞ g S) (hf : ContMDiffAt I I' m f x)
    (hU_open : IsOpen U) (hxU : x ∈ U) (hmap : ∀ q ∈ U, f q ∈ S)
    (hm : m ≤ (∞ : WithTop ℕ∞)) :
    ContMDiffAt I I'' m (fun q => g (f q)) x :=
  (((hg (f x) (hmap x hxU)).of_le hm).comp x hf.contMDiffWithinAt hmap).contMDiffAt
    (hU_open.mem_nhds hxU)

private lemma differentiableAt_comp_chart_symm
    {U V X : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    {Φ : U × X → V} {u₀ : U} {x₀ : X}
    (hΦ : MDifferentiableAt (𝓘(ℝ, U).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) Φ (u₀, x₀)) :
    DifferentiableAt ℝ (fun q : U × V => Φ (q.1, (chartAt V x₀).symm q.2)) (u₀, chartAt V x₀ x₀) := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm (chartAt V x₀ x₀) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (H := V) (x := x₀) (n := (1 : WithTop ℕ∞))).contMDiffAt
      ((chartAt V x₀).open_target.mem_nhds ((chartAt V x₀).map_source (mem_chart_source V x₀)))).mdifferentiableAt le_rfl
  have hfst : MDifferentiableAt 𝓘(ℝ, U × V) 𝓘(ℝ, U) Prod.fst (u₀, chartAt V x₀ x₀) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have hsnd : MDifferentiableAt 𝓘(ℝ, U × V) 𝓘(ℝ, V) Prod.snd (u₀, chartAt V x₀ x₀) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have hpair : MDifferentiableAt 𝓘(ℝ, U × V) (𝓘(ℝ, U).prod 𝓘(ℝ, V))
      (fun q : U × V => (q.1, (chartAt V x₀).symm q.2)) (u₀, chartAt V x₀ x₀) :=
    hfst.prod_mk (hsymm.comp (u₀, chartAt V x₀ x₀) hsnd)
  have hΦ' : MDifferentiableAt (𝓘(ℝ, U).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) Φ
      (u₀, (chartAt V x₀).symm (chartAt V x₀ x₀)) := by
    rw [(chartAt V x₀).left_inv (mem_chart_source V x₀)]; exact hΦ
  exact mdifferentiableAt_iff_differentiableAt.mp (hΦ'.comp (u₀, chartAt V x₀ x₀) hpair)

private lemma psi_tb_contMDiffAt {a : ThickenedMap J β α} (i : ι)
    [IsManifold 𝓘(ℝ, DM.TotalModel g (n + (α i).r)) ∞ (α i).C]
    {k' : ℕ} {M₁ : Model a k' 2} (b₁ : Chart M₁)
    (hφ₁ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U)) 𝓘(ℝ, DM.TotalModel g (n + (α i).r)) 2
      (fun q : a.domain.curve.N × M₁.U => b₁.φ q.2 i (a.domain.curve.ν q.1))
      (Set.univ ×ˢ b₁.radius))
    (z : a.domain.curve.N) (w : TangentSpace 𝓘(ℝ, ℂ) z) :
    ContMDiffAt 𝓘(ℝ, M₁.U) 𝓘(ℝ, DM.TotalModel g (n + (α i).r)).tangent 1
      (fun u₁ : M₁.U =>
        (⟨b₁.φ u₁ i (a.domain.curve.ν z),
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel g (n + (α i).r))
            (fun q : a.domain.curve.N => b₁.φ u₁ i (a.domain.curve.ν q)) z w⟩ :
          TangentBundle 𝓘(ℝ, DM.TotalModel g (n + (α i).r)) (α i).C)) 0 := by
  classical
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let d := α i
  let IC := 𝓘(ℝ, DM.TotalModel g (n + d.r))
  let E_C := DM.TotalModel g (n + d.r)
  let c₀ := a.φ i (a.domain.curve.ν z)
  let ch_N := chartAt ℂ z
  let ch_C := chartAt E_C c₀
  let e_C := trivializationAt E_C (TangentSpace IC : d.C → Type) c₀
  let h_loc : M₁.U × ℂ → E_C := fun q => ch_C (b₁.φ q.1 i (a.domain.curve.ν (ch_N.symm q.2)))
  have hh_c2 : ContDiffAt ℝ 2 h_loc (0, ch_N z) := by
    have h1 : ContMDiffAt (𝓘(ℝ, M₁.U × ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U)) ∞
        (fun q : M₁.U × ℂ => (ch_N.symm q.2, q.1)) (0, ch_N z) := by
      have ha : ContMDiffAt (𝓘(ℝ, M₁.U × ℂ)) 𝓘(ℝ, ℂ) ∞
          (fun q : M₁.U × ℂ => ch_N.symm q.2) (0, ch_N z) :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := z) (n := ∞)).contMDiffAt
          (ch_N.open_target.mem_nhds (ch_N.map_source (mem_chart_source ℂ z)))).comp (0, ch_N z)
          contDiff_snd.contMDiff.contMDiffAt
      exact ha.prod_mk contDiff_fst.contMDiff.contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U)) IC 2
        (fun q : a.domain.curve.N × M₁.U => b₁.φ q.2 i (a.domain.curve.ν q.1)) (ch_N.symm (ch_N z), 0) := by
      rw [ch_N.left_inv (mem_chart_source ℂ z)]
      exact hφ₁.contMDiffAt ((isOpen_univ.prod b₁.isOpen).mem_nhds ⟨mem_univ _, b₁.zero_mem⟩)
    have h3 : ContMDiffAt IC IC ∞ ch_C (b₁.φ 0 i (a.domain.curve.ν (ch_N.symm (ch_N z)))) := by
      rw [ch_N.left_inv (mem_chart_source ℂ z), b₁.extendsMap.1]
      exact (contMDiffOn_chart (I := IC) (H := E_C) (x := c₀) (n := ∞)).contMDiffAt
        (ch_C.open_source.mem_nhds (mem_chart_source E_C c₀))
    have h21 : ContMDiffAt (𝓘(ℝ, M₁.U × ℂ)) IC 2
        (fun q : M₁.U × ℂ => b₁.φ q.1 i (a.domain.curve.ν (ch_N.symm q.2))) (0, ch_N z) :=
      h2.comp (0, ch_N z) (h1.of_le (WithTop.coe_le_coe.mpr le_top))
    exact contMDiffAt_iff_contDiffAt.mp ((h3.of_le (WithTop.coe_le_coe.mpr le_top)).comp (0, ch_N z) h21)
  let wC : ℂ := w
  let ψ_tb : M₁.U → TangentBundle IC d.C := fun u₁ =>
    ⟨b₁.φ u₁ i (a.domain.curve.ν z),
      mfderiv 𝓘(ℝ, ℂ) IC (fun q : a.domain.curve.N => b₁.φ u₁ i (a.domain.curve.ν q)) z w⟩
  let v_C : M₁.U → E_C := fun u₁ => fderiv ℝ h_loc (u₁, ch_N z) (0, wC)
  have hv_C_c1 : ContDiffAt ℝ 1 v_C 0 := by
    have hfd : ContDiffAt ℝ 1 (fun q : M₁.U × ℂ => fderiv ℝ h_loc q (0, wC)) (0, ch_N z) :=
      (hh_c2.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    exact hfd.comp (0 : M₁.U) (contDiffAt_id.prod contDiffAt_const)
  have hbase_c1 : ContMDiffAt 𝓘(ℝ, M₁.U) IC 1 (fun u₁ => b₁.φ u₁ i (a.domain.curve.ν z)) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, M₁.U) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U)) 1
        (fun u₁ : M₁.U => (z, u₁)) 0 := contMDiffAt_const.prod_mk contMDiffAt_id
    have h2 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U)) IC 1
        (fun q : a.domain.curve.N × M₁.U => b₁.φ q.2 i (a.domain.curve.ν q.1)) (z, 0) :=
      (hφ₁.contMDiffAt ((isOpen_univ.prod b₁.isOpen).mem_nhds ⟨mem_univ _, b₁.zero_mem⟩)).of_le
        (by norm_num)
    exact h2.comp (0 : M₁.U) h1
  have hpair_c1 : ContMDiffAt 𝓘(ℝ, M₁.U) (IC.prod IC) 1
      (fun u₁ => (b₁.φ u₁ i (a.domain.curve.ν z), v_C u₁)) 0 :=
    hbase_c1.prod_mk (contMDiffAt_iff_contDiffAt.mpr hv_C_c1)
  have hmem0 : (b₁.φ 0 i (a.domain.curve.ν z), v_C 0) ∈ e_C.target := by
    rw [b₁.extendsMap.1]; exact e_C.mem_target.2 (mem_chart_source E_C c₀)
  have hsymm_c1 : ContMDiffAt (IC.prod IC) IC.tangent 1 e_C.toPartialHomeomorph.symm
      (b₁.φ 0 i (a.domain.curve.ν z), v_C 0) :=
    ((Trivialization.contMDiffOn_symm (IB := IC) (n := ∞) e_C).contMDiffAt
      (e_C.open_target.mem_nhds hmem0)).of_le (WithTop.coe_le_coe.mpr le_top)
  refine (hsymm_c1.comp (0 : M₁.U) hpair_c1).congr_of_eventuallyEq ?_
  have hrad : ∀ᶠ u₁ in 𝓝 (0 : M₁.U), u₁ ∈ b₁.radius := b₁.isOpen.mem_nhds b₁.zero_mem
  have hsrcC : ∀ᶠ u₁ in 𝓝 (0 : M₁.U), b₁.φ u₁ i (a.domain.curve.ν z) ∈ ch_C.source :=
    hbase_c1.continuousAt.eventually
      (ch_C.open_source.mem_nhds (by dsimp only; rw [b₁.extendsMap.1]; exact mem_chart_source E_C c₀))
  have hloc_diff : ∀ᶠ u₁ in 𝓝 (0 : M₁.U), DifferentiableAt ℝ h_loc (u₁, ch_N z) := by
    have h1 := (hh_c2.eventually (by norm_num) : ∀ᶠ q in 𝓝 (0, ch_N z), ContDiffAt ℝ 2 h_loc q)
    exact ((continuousAt_id.prod continuousAt_const).eventually h1).mono fun _ h =>
      h.differentiableAt (by norm_num)
  filter_upwards [hrad, hsrcC, hloc_diff] with u₁ hu₁_r hu₁_s hu₁_d
  have hψ_mem : ψ_tb u₁ ∈ e_C.source := e_C.mem_source.2 hu₁_s
  have heC_eq : e_C (ψ_tb u₁) = (b₁.φ u₁ i (a.domain.curve.ν z), v_C u₁) := by
    have h2 : (e_C (ψ_tb u₁)).2 = v_C u₁ := by
      have htriv : (e_C (ψ_tb u₁)).2 =
          mfderiv IC IC ch_C (b₁.φ u₁ i (a.domain.curve.ν z))
            (mfderiv 𝓘(ℝ, ℂ) IC (fun q : a.domain.curve.N => b₁.φ u₁ i (a.domain.curve.ν q)) z w) :=
        triv_snd_eq_mfderiv c₀ (b₁.φ u₁ i (a.domain.curve.ν z)) hu₁_s _
      rw [htriv]
      have hch_d : MDifferentiableAt IC IC ch_C (b₁.φ u₁ i (a.domain.curve.ν z)) :=
        ((contMDiffOn_chart (I := IC) (H := E_C) (x := c₀) (n := ∞)).contMDiffAt
          (ch_C.open_source.mem_nhds hu₁_s)).mdifferentiableAt (by simp)
      have hφ_d : MDifferentiableAt 𝓘(ℝ, ℂ) IC
          (fun q : a.domain.curve.N => b₁.φ u₁ i (a.domain.curve.ν q)) z :=
        ((hφ₁.contMDiffAt ((isOpen_univ.prod b₁.isOpen).mem_nhds ⟨mem_univ z, hu₁_r⟩)).comp z
          (contMDiffAt_id.prod_mk contMDiffAt_const)).mdifferentiableAt (by norm_num)
      have hcomp_mf := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := IC) (I'' := IC) z hch_d hφ_d
      have hcomp_apply : mfderiv IC IC ch_C (b₁.φ u₁ i (a.domain.curve.ν z))
          (mfderiv 𝓘(ℝ, ℂ) IC (fun q : a.domain.curve.N => b₁.φ u₁ i (a.domain.curve.ν q)) z w) =
          mfderiv 𝓘(ℝ, ℂ) IC (ch_C ∘ fun q : a.domain.curve.N => b₁.φ u₁ i (a.domain.curve.ν q)) z w :=
        (congrArg (fun L => L w) hcomp_mf).symm
      rw [hcomp_apply, mfderiv, if_pos (hch_d.comp z hφ_d), modelWithCornersSelf_coe, range_id,
        fderivWithin_univ]
      change fderiv ℝ (fun y : ℂ => h_loc (u₁, y)) (ch_N z) wC = fderiv ℝ h_loc (u₁, ch_N z) (0, wC)
      have hin : HasFDerivAt (fun y : ℂ => (u₁, y)) (ContinuousLinearMap.inr ℝ M₁.U ℂ) (ch_N z) :=
        (hasFDerivAt_const u₁ (ch_N z)).prod (hasFDerivAt_id (ch_N z))
      exact congrArg (fun L => L wC) (hu₁_d.hasFDerivAt.comp (ch_N z) hin).fderiv
    exact Prod.ext rfl h2
  dsimp only [Function.comp_apply]
  rw [← heC_eq]
  exact (e_C.left_inv hψ_mem).symm

/-- For a fixed parameter `e_fixed : (α i).E`, the chart-evaluated perturbation term along two
matching lift curves `γ, γ₀` with identical velocity `w'` and `M.ξ u = M₀.ξ v` has the same
derivative at `t = 0`. -/
theorem exists_common_pert_deriv_fixed {a : ThickenedMap J β α} (i : ι)
    {k' : ℕ} {M₁ : Model a k' 2} (b₁ : Chart M₁)
    (hφ₁ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U)) 𝓘(ℝ, DM.TotalModel g (n + (α i).r)) 2
      (fun q : a.domain.curve.N × M₁.U => b₁.φ q.2 i (a.domain.curve.ν q.1))
      (Set.univ ×ˢ b₁.radius))
    {k : ℕ} {p : ℝ} {M : Model a k p} (f : Chart M) (u : M.U)
    {k₀ : ℕ} {M₀ : Model a k₀ 2} (f₀ : Chart M₀) (v : M₀.U)
    (hξ : M.ξ u = M₀.ξ v)
    {γ γ₀ : ℝ → M₁.U} {w' : M₁.U}
    (hγ0 : γ 0 = 0) (hγ₀0 : γ₀ 0 = 0)
    (hγ_d : HasDerivAt γ w' 0) (hγ₀_d : HasDerivAt γ₀ w' 0)
    (hmatch : ∀ᶠ t in 𝓝 (0 : ℝ), f.φ (t • u) i = b₁.φ (γ t) i)
    (hmatch₀ : ∀ᶠ t in 𝓝 (0 : ℝ), f₀.φ (t • v) i = b₁.φ (γ₀ t) i)
    (e_fixed : (α i).E) (z : a.domain.curve.N) (w : TangentSpace 𝓘(ℝ, ℂ) z) :
    ∃ dP : V,
      HasDerivAt (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary f.toCoordinates (t • u) (a.domain.curve.ν z))
          ((α i).pulledForm a.domain (vary f.toCoordinates (t • u)) (f.φ (t • u) i) e_fixed z w) : V))
        dP 0 ∧
      HasDerivAt (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary f₀.toCoordinates (t • v) (a.domain.curve.ν z))
          ((α i).pulledForm a.domain (vary f₀.toCoordinates (t • v)) (f₀.φ (t • v) i) e_fixed z w) : V))
        dP 0 := by
  classical
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let d := α i
  letI : IsManifold 𝓘(ℝ, DM.TotalModel g (n + d.r)) ∞ d.C := d.family.geom.total
  let IC := 𝓘(ℝ, DM.TotalModel g (n + d.r))
  let E_C := DM.TotalModel g (n + d.r)
  let x₀ := a.u (a.domain.curve.ν z)
  let c₀ := a.φ i (a.domain.curve.ν z)
  obtain ⟨U_away, hU_open, hU_sub, hU_zero⟩ := d.perturbation.away
  by_cases hc₀_away : c₀ ∈ U_away
  · -- Case 1: c₀ ∈ U_away ⇒ pulledForm vanishes identically near t = 0
    have hzero_case : ∀ {k₁ : ℕ} {p₁ : ℝ} {M' : Model a k₁ p₁} (f' : Chart M') (u' : M'.U)
        (γr : ℝ → M₁.U) (hγr0 : γr 0 = 0) (hγr_c : ContinuousAt γr 0)
        (hm : ∀ᶠ t in 𝓝 (0 : ℝ), f'.φ (t • u') i = b₁.φ (γr t) i),
        HasDerivAt (fun t : ℝ =>
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))
            (d.pulledForm a.domain (vary f'.toCoordinates (t • u')) (f'.φ (t • u') i) e_fixed z w) : V))
          0 0 := by
      intro k₁ p₁ M' f' u' γr hγr0 hγr_c hm
      have hcb : ContinuousAt (fun t : ℝ => b₁.φ (γr t) i (a.domain.curve.ν z)) 0 := by
        have h1 : ContinuousAt (fun q : a.domain.curve.C × M₁.U => b₁.φ q.2 i q.1) (a.domain.curve.ν z, γr 0) := by
          simpa [hγr0] using (b₁.extendsMap.2 i).1.continuousAt
            (prod_mem_nhds univ_mem (b₁.isOpen.mem_nhds b₁.zero_mem))
        exact ContinuousAt.comp (f := fun t => (a.domain.curve.ν z, γr t)) h1 (continuousAt_const.prod hγr_c)
      have haway_t : ∀ᶠ t in 𝓝 (0 : ℝ), b₁.φ (γr t) i (a.domain.curve.ν z) ∈ U_away :=
        hcb.eventually (hU_open.mem_nhds (by simpa [hγr0, b₁.extendsMap.1] using hc₀_away))
      refine (hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq ?_
      filter_upwards [hm, haway_t] with t hmt hawt
      rw [hmt]
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))
        (if hc : b₁.φ (γr t) i (a.domain.curve.ν z) ∈ d.family.regular ∧ _ then
          d.lam e_fixed (d.family.atRegular _ hc.1) _ _ else 0) = 0
      split_ifs with hc
      · rw [hU_zero e_fixed _ hc.1 hawt _, LinearMap.zero_apply, map_zero]
      · exact map_zero _
    exact ⟨0, hzero_case f u γ hγ0 hγ_d.continuousAt hmatch,
      hzero_case f₀ v γ₀ hγ₀0 hγ₀_d.continuousAt hmatch₀⟩
  · -- Case 2: c₀ ∉ U_away ⇒ c₀ ∈ d.family.regular
    have hc₀_reg : c₀ ∈ d.family.regular := by
      by_contra hnr
      exact hc₀_away (hU_sub (Or.inl hnr))
    obtain ⟨g_sm, hg_sm, hg_eq⟩ := d.perturbation.form.smooth e_fixed
    let e_X := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x₀
    -- Tangent bundle section u₁ ↦ ⟨b₁.φ u₁ i (ν z), mfderiv (b₁.φ u₁ i ∘ ν) z w⟩ is C¹ at 0
    let ψ_tb : M₁.U → TangentBundle IC d.C := fun u₁ =>
      ⟨b₁.φ u₁ i (a.domain.curve.ν z),
        mfderiv 𝓘(ℝ, ℂ) IC (fun q : a.domain.curve.N => b₁.φ u₁ i (a.domain.curve.ν q)) z w⟩
    have hψ_tb_c1 : ContMDiffAt 𝓘(ℝ, M₁.U) IC.tangent 1 ψ_tb 0 :=
      psi_tb_contMDiffAt i b₁ hφ₁ z w
    -- Map Ψ : M₁.U × X → (Fin 0 → d.C) × TangentBundle IC d.C × X
    let Ψ : M₁.U × X → (Fin 0 → d.C) × TangentBundle IC d.C × X :=
      fun q => (Fin.elim0, ψ_tb q.1, q.2)
    have hΨ_c1 : ContMDiffAt (𝓘(ℝ, M₁.U).prod 𝓘(ℝ, V))
        ((ModelWithCorners.pi (fun _ : Fin 0 => IC)).prod (IC.tangent.prod 𝓘(ℝ, V))) 1 Ψ (0, x₀) :=
      contMDiffAt_const.prod_mk ((hψ_tb_c1.comp (0, x₀) contMDiffAt_fst).prod_mk contMDiffAt_snd)
    -- Open neighbourhood of (0, x₀) mapped by Ψ into S = domain of g_sm
    let S_dom : Set ((Fin 0 → d.C) × TangentBundle IC d.C × X) :=
      {p | d.family.F.InFibreProduct 𝓘(ℝ, DM.BaseModel g (n + d.r)) IC p.1 p.2.1.proj ∧
        p.2.1.snd ∈ d.family.F.vertical 𝓘(ℝ, DM.BaseModel g (n + d.r)) IC p.2.1.proj}
    have hΨ_in_S : ∀ᶠ q : M₁.U × X in 𝓝 (0, x₀), Ψ q ∈ S_dom := by
      have hrad : ∀ᶠ q : M₁.U × X in 𝓝 (0, x₀), q.1 ∈ b₁.radius :=
        continuousAt_fst.eventually (b₁.isOpen.mem_nhds b₁.zero_mem)
      have hreg : ∀ᶠ q : M₁.U × X in 𝓝 (0, x₀), b₁.φ q.1 i (a.domain.curve.ν z) ∈ d.family.regular := by
        have hc : ContinuousAt (fun q : M₁.U × X => b₁.φ q.1 i (a.domain.curve.ν z)) (0, x₀) := by
          have h1 : ContinuousAt (fun q : a.domain.curve.C × M₁.U => b₁.φ q.2 i q.1) (a.domain.curve.ν z, 0) :=
            (b₁.extendsMap.2 i).1.continuousAt (prod_mem_nhds univ_mem (b₁.isOpen.mem_nhds b₁.zero_mem))
          exact ContinuousAt.comp (g := fun q : a.domain.curve.C × M₁.U => b₁.φ q.2 i q.1)
            (f := fun q : M₁.U × X => (a.domain.curve.ν z, q.1)) h1
            (continuousAt_const.prod continuousAt_fst)
        exact hc.eventually (d.family.geom.open_smooth.mem_nhds (by simpa [b₁.extendsMap.1] using hc₀_reg))
      filter_upwards [hrad, hreg] with q hqr hqreg
      exact ⟨⟨hqreg, fun j => Fin.elim0 j⟩,
        ChartEquivariance.movingIdentification_deriv_mem_vertical ((b₁.extendsMap.2 i).2 q.1 hqr) z w⟩
    -- Φ : M₁.U × X → V is ContMDiffAt 1 at (0, x₀)
    let Φ : M₁.U × X → V := fun q => (e_X (g_sm (Ψ q))).2
    have hΦ_md : MDifferentiableAt (𝓘(ℝ, M₁.U).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) Φ (0, x₀) := by
      obtain ⟨U_S, hUS_sub, hUS_open, hUS_mem⟩ := eventually_nhds_iff.mp hΨ_in_S
      have hgΨ_c1 : ContMDiffAt (𝓘(ℝ, M₁.U).prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent 1 (fun q => g_sm (Ψ q)) (0, x₀) :=
        contMDiffAt_comp_of_on hg_sm hΨ_c1 hUS_open hUS_mem hUS_sub (WithTop.coe_le_coe.mpr le_top)
      have hg0_mem : g_sm (Ψ (0, x₀)) ∈ e_X.source := by
        have h0S := hUS_sub (0, x₀) hUS_mem
        have heq := hg_eq Fin.elim0 (b₁.φ 0 i (a.domain.curve.ν z)) h0S.1 x₀ ⟨(ψ_tb 0).2, h0S.2⟩
        change (g_sm (Fin.elim0, ⟨b₁.φ 0 i (a.domain.curve.ν z), (ψ_tb 0).2⟩, x₀)) ∈ e_X.source
        rw [heq]
        exact e_X.mem_source.2 (mem_chart_source V x₀)
      have heX_c1 : ContMDiffAt 𝓘(ℝ, V).tangent (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 1 e_X (g_sm (Ψ (0, x₀))) :=
        ((Trivialization.contMDiffOn (IB := 𝓘(ℝ, V)) (n := ∞) e_X).contMDiffAt
          (e_X.open_source.mem_nhds hg0_mem)).of_le (WithTop.coe_le_coe.mpr le_top)
      exact ((heX_c1.comp (0, x₀) hgΨ_c1).snd).mdifferentiableAt le_rfl
    -- Local representation Φ_loc : M₁.U × V → V via chartAt V x₀
    let ch_X : PartialHomeomorph X V := chartAt V x₀
    let Φ_loc : M₁.U × V → V := fun q => Φ (q.1, ch_X.symm q.2)
    have hΦ_loc_diff : DifferentiableAt ℝ Φ_loc (0, ch_X x₀) :=
      differentiableAt_comp_chart_symm hΦ_md
    -- Derivative along any (f', u', γ') with γ' 0 = 0, HasDerivAt γ' w' 0, M'.ξ u' = M.ξ u
    let dP : V := fderiv ℝ Φ_loc (0, ch_X x₀) (w', mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch_X x₀ (M.ξ u (a.domain.curve.ν z)))
    have hcurve : ∀ {k₁ : ℕ} {p₁ : ℝ} {M' : Model a k₁ p₁} (f' : Chart M') (u' : M'.U)
        (γr : ℝ → M₁.U) (hγr0 : γr 0 = 0) (hγr_d : HasDerivAt γr w' 0)
        (hm : ∀ᶠ t in 𝓝 (0 : ℝ), f'.φ (t • u') i = b₁.φ (γr t) i)
        (hξ' : M'.ξ u' = M.ξ u),
        HasDerivAt (fun t : ℝ =>
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))
            (d.pulledForm a.domain (vary f'.toCoordinates (t • u')) (f'.φ (t • u') i) e_fixed z w) : V))
          dP 0 := by
      intro k₁ p₁ M' f' u' γr hγr0 hγr_d hm hξ'
      -- Step A: HasDerivAt (fun t => Φ_loc (γr t, ch_X (vary f' (t • u') (ν z)))) dP 0
      have hv_d : HasDerivAt (fun t : ℝ => ch_X (vary f'.toCoordinates (t • u') (a.domain.curve.ν z)))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch_X x₀ (M.ξ u (a.domain.curve.ν z))) 0 := by
        have hch := hasDerivAt_ch_exp_ray f'.toCoordinates
          (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, V)) (chart_mem_atlas V x₀))
          (mem_chart_source V x₀) (M'.ξ u' (a.domain.curve.ν z))
        rw [hξ'] at hch
        convert hch using 1
        funext t; simp [vary, map_smul, x₀, ch_X, hξ']
      have hpair_d : HasDerivAt (fun t : ℝ => (γr t, ch_X (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))))
          (w', mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch_X x₀ (M.ξ u (a.domain.curve.ν z))) 0 :=
        hγr_d.prod hv_d
      have hΦ_at : HasFDerivAt Φ_loc (fderiv ℝ Φ_loc (0, ch_X x₀))
          (γr 0, ch_X (vary f'.toCoordinates ((0 : ℝ) • u') (a.domain.curve.ν z))) := by
        rw [hγr0, zero_smul, vary_zero]; exact hΦ_loc_diff.hasFDerivAt
      have hcomp_d : HasDerivAt (fun t : ℝ => Φ_loc (γr t, ch_X (vary f'.toCoordinates (t • u') (a.domain.curve.ν z)))) dP 0 := by
        simpa [Function.comp, dP] using hΦ_at.comp_hasDerivAt (0 : ℝ) hpair_d
      -- Step B: Eventually equal to the chart-evaluated pulledForm
      refine hcomp_d.congr_of_eventuallyEq ?_
      have hrad_b : ∀ᶠ t in 𝓝 (0 : ℝ), γr t ∈ b₁.radius :=
        hγr_d.continuousAt.eventually (b₁.isOpen.mem_nhds (hγr0.symm ▸ b₁.zero_mem))
      have hreg_t : ∀ᶠ t in 𝓝 (0 : ℝ), b₁.φ (γr t) i (a.domain.curve.ν z) ∈ d.family.regular := by
        have hcb : ContinuousAt (fun t : ℝ => b₁.φ (γr t) i (a.domain.curve.ν z)) 0 := by
          have h1 : ContinuousAt (fun q : a.domain.curve.C × M₁.U => b₁.φ q.2 i q.1) (a.domain.curve.ν z, γr 0) := by
            simpa [hγr0] using (b₁.extendsMap.2 i).1.continuousAt
              (prod_mem_nhds univ_mem (b₁.isOpen.mem_nhds b₁.zero_mem))
          exact ContinuousAt.comp (g := fun q : a.domain.curve.C × M₁.U => b₁.φ q.2 i q.1)
            (f := fun t => (a.domain.curve.ν z, γr t)) h1
            (continuousAt_const.prod hγr_d.continuousAt)
        exact hcb.eventually (d.family.geom.open_smooth.mem_nhds (by simpa [hγr0, b₁.extendsMap.1] using hc₀_reg))
      have hsrc_X : ∀ᶠ t in 𝓝 (0 : ℝ), vary f'.toCoordinates (t • u') (a.domain.curve.ν z) ∈ (chartAt V x₀).source := by
        have hcont : ContinuousAt (fun t : ℝ => vary f'.toCoordinates (t • u') (a.domain.curve.ν z)) 0 := by
          simpa [vary, map_smul, x₀] using continuousAt_exp_ray f'.toCoordinates x₀ (M'.ξ u' (a.domain.curve.ν z))
        exact hcont.eventually ((chartAt V x₀).open_source.mem_nhds (by simp [vary, f'.toCoordinates.based, x₀, mem_chart_source]))
      filter_upwards [hm, hrad_b, hreg_t, hsrc_X] with t hmt htb htreg htsrc
      rw [hmt]
      have hmov := (b₁.extendsMap.2 i).2 (γr t) htb
      have hv_vert := ChartEquivariance.movingIdentification_deriv_mem_vertical hmov z w
      have hpulled : d.pulledForm a.domain (vary f'.toCoordinates (t • u')) (b₁.φ (γr t) i) e_fixed z w =
          d.lam e_fixed (d.family.atRegular _ htreg)
            (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))
            ⟨mfderiv 𝓘(ℝ, ℂ) IC (fun q : a.domain.curve.N => b₁.φ (γr t) i (a.domain.curve.ν q)) z w, hv_vert⟩ := by
        unfold ThickeningDatum.pulledForm
        exact dif_pos ⟨htreg, hv_vert⟩
      rw [hpulled]
      have hge := hg_eq Fin.elim0 (b₁.φ (γr t) i (a.domain.curve.ν z))
        ⟨htreg, fun j => Fin.elim0 j⟩
        (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))
        ⟨mfderiv 𝓘(ℝ, ℂ) IC (fun q : a.domain.curve.N => b₁.φ (γr t) i (a.domain.curve.ν q)) z w, hv_vert⟩
      have hval1 : Φ_loc (γr t, ch_X (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))) =
          (e_X (g_sm (Fin.elim0,
            ⟨b₁.φ (γr t) i (a.domain.curve.ν z),
              mfderiv 𝓘(ℝ, ℂ) IC (fun q : a.domain.curve.N => b₁.φ (γr t) i (a.domain.curve.ν q)) z w⟩,
            vary f'.toCoordinates (t • u') (a.domain.curve.ν z)))).2 := by
        dsimp only [Φ_loc, Φ, Ψ, ψ_tb]
        rw [ch_X.left_inv htsrc]
      rw [hval1, ← triv_snd_eq_mfderiv x₀ _ htsrc]
      exact (congrArg (fun p => (e_X p).2) hge).symm
    exact ⟨dP, hcurve f u γ hγ0 hγ_d hmatch rfl, hcurve f₀ v γ₀ hγ₀0 hγ₀_d hmatch₀ hξ.symm⟩

/-- Full perturbation derivative compatibility for `M.coeff (f.center.2 + t • e) i`. -/
theorem exists_common_pert_deriv {a : ThickenedMap J β α} (i : ι)
    {k' : ℕ} {M₁ : Model a k' 2} (b₁ : Chart M₁)
    (hφ₁ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U)) 𝓘(ℝ, DM.TotalModel g (n + (α i).r)) 2
      (fun q : a.domain.curve.N × M₁.U => b₁.φ q.2 i (a.domain.curve.ν q.1))
      (Set.univ ×ˢ b₁.radius))
    {k : ℕ} {p : ℝ} {M : Model a k p} (f : Chart M) (u : M.U) (e : M.E)
    {k₀ : ℕ} {M₀ : Model a k₀ 2} (f₀ : Chart M₀) (v : M₀.U) (e₀ : M₀.E)
    (hξ : M.ξ u = M₀.ξ v) (hce : M.coeff e = M₀.coeff e₀)
    {γ γ₀ : ℝ → M₁.U} {w' : M₁.U}
    (hγ0 : γ 0 = 0) (hγ₀0 : γ₀ 0 = 0)
    (hγ_d : HasDerivAt γ w' 0) (hγ₀_d : HasDerivAt γ₀ w' 0)
    (hmatch : ∀ᶠ t in 𝓝 (0 : ℝ), f.φ (t • u) i = b₁.φ (γ t) i)
    (hmatch₀ : ∀ᶠ t in 𝓝 (0 : ℝ), f₀.φ (t • v) i = b₁.φ (γ₀ t) i)
    (z : a.domain.curve.N) (w : TangentSpace 𝓘(ℝ, ℂ) z) :
    ∃ dP : V,
      HasDerivAt (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary f.toCoordinates (t • u) (a.domain.curve.ν z))
          ((α i).pulled a.domain (vary f.toCoordinates (t • u)) (f.φ (t • u) i)
            (M.coeff (f.center.2 + t • e) i) z w) : V))
        dP 0 ∧
      HasDerivAt (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary f₀.toCoordinates (t • v) (a.domain.curve.ν z))
          ((α i).pulled a.domain (vary f₀.toCoordinates (t • v)) (f₀.φ (t • v) i)
            (M₀.coeff (f₀.center.2 + t • e₀) i) z w) : V))
        dP 0 := by
  obtain ⟨dP₁, hd₁, hd₁₀⟩ := exists_common_pert_deriv_fixed i b₁ hφ₁ f u f₀ v hξ
    hγ0 hγ₀0 hγ_d hγ₀_d hmatch hmatch₀ (a.param i) z w
  obtain ⟨dP₂, hd₂, hd₂₀⟩ := exists_common_pert_deriv_fixed i b₁ hφ₁ f u f₀ v hξ
    hγ0 hγ₀0 hγ_d hγ₀_d hmatch hmatch₀ (M.coeff e i) z w
  let v₂ : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
    (a.u (a.domain.curve.ν z))
    ((α i).pulledForm a.domain a.u (a.φ i) (M.coeff e i) z w)
  have hcombine : ∀ {k₁ : ℕ} {p₁ : ℝ} {M' : Model a k₁ p₁} (f' : Chart M') (u' : M'.U) (e' : M'.E)
      (hce' : M'.coeff e' i = M.coeff e i)
      (h1 : HasDerivAt (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))
          ((α i).pulledForm a.domain (vary f'.toCoordinates (t • u')) (f'.φ (t • u') i) (a.param i) z w) : V))
        dP₁ 0)
      (h2 : HasDerivAt (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))
          ((α i).pulledForm a.domain (vary f'.toCoordinates (t • u')) (f'.φ (t • u') i) (M.coeff e i) z w) : V))
        dP₂ 0),
      HasDerivAt (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))
          ((α i).pulled a.domain (vary f'.toCoordinates (t • u')) (f'.φ (t • u') i)
            (M'.coeff (f'.center.2 + t • e') i) z w) : V))
        (dP₁ + v₂) 0 := by
    intro k₁ p₁ M' f' u' e' hce' h1 h2
    have hsmul : HasDerivAt (fun t : ℝ => t •
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))
          ((α i).pulledForm a.domain (vary f'.toCoordinates (t • u')) (f'.φ (t • u') i) (M.coeff e i) z w) : V))
        v₂ 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul h2
      convert h using 1
      dsimp only [id_eq]
      rw [zero_smul, zero_add, one_smul]
      have h0 : (0 : ℝ) • u' = 0 := zero_smul ℝ u'
      rw [h0, vary_zero, f'.extendsMap.1]
    have hadd := h1.add hsmul
    have heq : (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))
          ((α i).pulled a.domain (vary f'.toCoordinates (t • u')) (f'.φ (t • u') i)
            (M'.coeff (f'.center.2 + t • e') i) z w) : V)) =
      fun t =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))
          ((α i).pulledForm a.domain (vary f'.toCoordinates (t • u')) (f'.φ (t • u') i) (a.param i) z w) : V) +
        t • (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary f'.toCoordinates (t • u') (a.domain.curve.ν z))
          ((α i).pulledForm a.domain (vary f'.toCoordinates (t • u')) (f'.φ (t • u') i) (M.coeff e i) z w) : V) := by
      funext t
      have hc : M'.coeff (f'.center.2 + t • e') i = a.param i + t • M.coeff e i := by
        simp [Chart.center, map_add, map_smul, hce']
      rw [hc, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
      rfl
    rw [heq]
    exact hadd
  exact ⟨dP₁ + v₂, hcombine f u e rfl hd₁ hd₂, hcombine f₀ v e₀ (congrFun hce.symm i) hd₁₀ hd₂₀⟩

end PertDeriv

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat
