import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.Cutoff
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.FibreDeriv

/-!
# Pointwise perturbation form, antilinearity, and vanishing near nodes

Defines the per-summand vertical form `termForm` and assembled linear map `lamVal`,
and proves antilinearity and vanishing on an open neighborhood of the nodal locus.
-/

noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

section NodeVanish

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {g n ℓ : ℕ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Select the `i`-th tuple of auxiliary points from the concatenated tuple. -/
def selPts {P : CurvePatch g (n + ℓ)} {α : ι → ThickeningDatum g n atlas J}
    (index : Vertical.Labels α ≃ Fin (∑ i, (α i).r))
    (i : ι) (t : Fin (∑ i, (α i).r) → P.T) : Fin (α i).r → P.T :=
  fun j => t (index ⟨i, j⟩)

/-- Per-summand vertical form pulled back along `lift i`. -/
def termForm
    {P : CurvePatch g (n + ℓ)} {α : ι → ThickeningDatum g n atlas J}
    (index : Vertical.Labels α ≃ Fin (∑ i, (α i).r))
    (lift : ∀ i, Vertical.Relabelling P (α i))
    (hlift_open : ∀ i, ContMDiffOn
      ((ModelWithCorners.pi (fun _ : Fin (α i).r => 𝓘(ℝ, TotalModel g (n + ℓ)))).prod
        𝓘(ℝ, TotalModel g (n + ℓ)))
      𝓘(ℝ, TotalModel g (n + (α i).r)) ∞
      (fun q : (Fin (α i).r → P.T) × P.T => (lift i).lift q.1 q.2)
      {q | (P.F.proj q.2, q.1) ∈ (lift i).domain})
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coeff : E ≃ₗ[ℝ] Coeff α)
    (i : ι) (e : E)
    (p : {p : (Fin (∑ i, (α i).r) → P.T) × P.T //
      P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + ℓ)) p.1 p.2})
    (x : X) :
    P.F.vertical 𝓘(ℝ, BaseModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + ℓ)) p.val.2 →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, V) x := by
  classical
  exact
    if hdom : (P.F.proj p.val.2, selPts index i p.val.1) ∈ (lift i).domain then
      let hprops := relabel_deriv_props (lift i) (hlift_open i)
        (P.F.proj p.val.2) (selPts index i p.val.1) (fun j => (p.property.2 (index ⟨i, j⟩)).2)
        hdom p.val.2 rfl p.property.1
      let dL : P.F.vertical 𝓘(ℝ, BaseModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + ℓ)) p.val.2 →ₗ[ℝ]
          (α i).family.vertical ((lift i).lift (selPts index i p.val.1) p.val.2) :=
        LinearMap.codRestrict ((α i).family.vertical _)
          ((mfderiv 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + (α i).r))
            ((lift i).lift (selPts index i p.val.1)) p.val.2).toLinearMap.domRestrict _)
          (fun v => hprops.choose_spec.1 v)
      ((α i).lam (coeff e i)
        ((α i).family.atRegular ((lift i).lift (selPts index i p.val.1) p.val.2) hprops.choose)
        x).comp dL
    else 0

/-- Assembled vertical form `e ↦ χ(b, t) • ∑ i, termForm i e`. -/
def lamVal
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
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coeff : E ≃ₗ[ℝ] Coeff α) :
    E →ₗ[ℝ] AN.VerticalForms P.F 𝓘(ℝ, BaseModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + ℓ))
      𝓘(ℝ, V) (∑ i, (α i).r) X :=
  { toFun := fun e p x =>
      χ (P.F.proj p.val.2, p.val.1) • ∑ i : ι, termForm index lift hlift_open coeff i e p x
    map_add' := fun e₁ e₂ => by
      funext p x; ext v
      simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        ← smul_add, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro i _
      simp only [termForm]
      split_ifs with hdom
      · simp only [LinearMap.comp_apply, map_add]
        exact congrArg (fun F : AN.VerticalForms _ _ _ _ _ _ => F _ x _)
          ((α i).perturbation.form.value.map_add (coeff e₁ i) (coeff e₂ i))
      · simp
    map_smul' := fun r e => by
      funext p x; ext v
      simp only [Pi.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply, RingHom.id_apply]
      rw [smul_comm]
      congr 1
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl; intro i _
      simp only [termForm]
      split_ifs with hdom
      · simp only [LinearMap.comp_apply, map_smul]
        exact congrArg (fun F : AN.VerticalForms _ _ _ _ _ _ => F _ x _)
          ((α i).perturbation.form.value.map_smul r (coeff e i))
      · simp }

/-- Antilinearity of `lamVal`. -/
theorem lamVal_antilinear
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
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coeff : E ≃ₗ[ℝ] Coeff α) :
    ∀ e p x v,
      lamVal index lift hlift_open χ coeff e p x (P.geom.j p.val.2 p.property.1 v) =
        -J.ac.endo x (lamVal index lift hlift_open χ coeff e p x v) := by
  classical
  intro e p x v
  simp only [lamVal, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum]
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  congr 1; apply Finset.sum_congr rfl; intro i _
  simp only [termForm]
  split_ifs with hdom
  · simp only [LinearMap.comp_apply]
    have hprops := relabel_deriv_props (lift i) (hlift_open i)
      (P.F.proj p.val.2) (selPts index i p.val.1) (fun j => (p.property.2 (index ⟨i, j⟩)).2)
      hdom p.val.2 rfl p.property.1
    have hj := hprops.choose_spec.2 v (hprops.choose_spec.1 v)
    refine (congrArg ((α i).lam (coeff e i) ((α i).family.atRegular _ hprops.choose) x)
      (Subtype.ext hj)).trans ?_
    exact (α i).perturbation.form.antilinear (coeff e i)
      ((α i).family.atRegular _ hprops.choose) x _
  · show (0 : TangentSpace 𝓘(ℝ, V) x) = -(J.ac.endo x) (0 : TangentSpace 𝓘(ℝ, V) x)
    rw [map_zero, neg_zero]

omit [DecidableEq ι] in
/-- Vanishing of `lamVal` on an open neighborhood of the nodal locus. -/
theorem lamVal_zero_near_nodes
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
    (hχ_cpt : IsCompact (tsupport χ))
    (hχ_supp : tsupport χ ⊆ {q | ∀ i, (q.1, selPts index i q.2) ∈ (lift i).domain})
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coeff : E ≃ₗ[ℝ] Coeff α) :
    ∃ U : Set P.T, IsOpen U ∧
      (P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + ℓ)))ᶜ ⊆ U ∧
      ∀ e (p : {p : (Fin (∑ i, (α i).r) → P.T) × P.T //
        P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + ℓ)) p.1 p.2}),
        p.val.2 ∈ U → ∀ x, lamVal index lift hlift_open χ coeff e p x = 0 := by
  classical
  let N := ∑ i, (α i).r
  let IB := 𝓘(ℝ, BaseModel g (n + ℓ))
  let IC := 𝓘(ℝ, TotalModel g (n + ℓ))
  haveI : T2Space P.B := P.geom.base_hausdorff
  have hsel_cont : ∀ i, Continuous (selPts (P := P) index i) := fun i =>
    continuous_pi fun j => continuous_apply (index ⟨i, j⟩)
  let K_fib : Set (P.B × (Fin N → P.T)) := tsupport χ ∩ {q | ∀ j, P.F.proj (q.2 j) = q.1}
  have hfib_closed : IsClosed {q : P.B × (Fin N → P.T) | ∀ j, P.F.proj (q.2 j) = q.1} := by
    have : {q : P.B × (Fin N → P.T) | ∀ j, P.F.proj (q.2 j) = q.1} =
        ⋂ j : Fin N, {q : P.B × (Fin N → P.T) | P.F.proj (q.2 j) = q.1} := by ext q; simp
    rw [this]
    exact isClosed_iInter fun j => isClosed_eq
      (P.geom.projection.continuous.comp ((continuous_apply j).comp continuous_snd)) continuous_fst
  have hK_cpt : IsCompact K_fib := hχ_cpt.inter_right hfib_closed
  choose U_i hU_i_open hU_i_sub hU_i_zero using fun i => (α i).perturbation.away
  have hlocal : ∀ c ∈ (P.F.smoothLocus IB IC)ᶜ, ∀ q ∈ K_fib,
      ∃ Vq : Set (P.B × (Fin N → P.T)), ∃ Wq : Set P.T,
        IsOpen Vq ∧ IsOpen Wq ∧ q ∈ Vq ∧ c ∈ Wq ∧
        ∀ q' ∈ Vq, ∀ c' ∈ Wq, P.F.proj c' = q'.1 →
          ∀ i, (lift i).lift (selPts index i q'.2) c' ∈ U_i i := by
    intro c hc q hq
    rcases q with ⟨b, t⟩
    by_cases hcb : P.F.proj c = b
    · have hdom_all : ∀ i, (b, selPts index i t) ∈ (lift i).domain := fun i => hχ_supp hq.1 i
      have h_in_Ui : ∀ i, (lift i).lift (selPts index i t) c ∈ U_i i := by
        intro i
        obtain ⟨m, ψ, hcomm, hreg_iff⟩ :=
          relabel_fibre_iso (lift i) b (selPts index i t) (fun j => hq.2 (index ⟨i, j⟩)) (hdom_all i)
        obtain ⟨z, hz⟩ := (P.geom.norm b).onto ⟨c, hcb⟩
        have hcz : ((P.geom.norm b).ν z).val = c := congrArg Subtype.val hz
        have hnot_reg : (lift i).lift (selPts index i t) c ∉ (α i).family.regular := by
          rw [← hcz, hcomm z]
          intro hreg
          exact hc (hcz ▸ (hreg_iff z).mpr hreg)
        exact hU_i_sub i (Or.inl hnot_reg)
      have hcont_i : ∀ i, ContinuousAt
          (fun r : (P.B × (Fin N → P.T)) × P.T => (lift i).lift (selPts index i r.1.2) r.2)
          ((b, t), c) := by
        intro i
        have hopen_i : IsOpen {r : (Fin (α i).r → P.T) × P.T |
            (P.F.proj r.2, r.1) ∈ (lift i).domain} :=
          (lift i).isOpen.preimage
            ((P.geom.projection.continuous.comp continuous_snd).prod_mk continuous_fst)
        have hmem_i : (selPts index i t, c) ∈ {r : (Fin (α i).r → P.T) × P.T |
            (P.F.proj r.2, r.1) ∈ (lift i).domain} := by
          simpa [hcb] using hdom_all i
        have hsm_at := ((hlift_open i).contMDiffAt (hopen_i.mem_nhds hmem_i)).continuousAt
        have hmap : Continuous
            (fun r : (P.B × (Fin N → P.T)) × P.T => (selPts index i r.1.2, r.2)) :=
          ((hsel_cont i).comp (continuous_snd.comp continuous_fst)).prod_mk continuous_snd
        exact ContinuousAt.comp
          (g := fun r : (Fin (α i).r → P.T) × P.T => (lift i).lift r.1 r.2)
          (f := fun r : (P.B × (Fin N → P.T)) × P.T => (selPts index i r.1.2, r.2))
          hsm_at hmap.continuousAt
      have hnhds_inter : (⋂ i : ι, (fun r : (P.B × (Fin N → P.T)) × P.T =>
          (lift i).lift (selPts index i r.1.2) r.2) ⁻¹' U_i i) ∈ 𝓝 ((b, t), c) :=
        Filter.iInter_mem.mpr fun i =>
          (hcont_i i).preimage_mem_nhds ((hU_i_open i).mem_nhds (h_in_Ui i))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds_inter
      obtain ⟨Vq0, hVq0, Wq0, hWq0, hsub⟩ := hnhds_inter
      obtain ⟨Vq, hVq_sub, hVq_open, hqVq⟩ := mem_nhds_iff.mp hVq0
      obtain ⟨Wq, hWq_sub, hWq_open, hcWq⟩ := mem_nhds_iff.mp hWq0
      refine ⟨Vq, Wq, hVq_open, hWq_open, hqVq, hcWq, fun q' hq' c' hc' _ i => ?_⟩
      exact mem_iInter.mp (hsub (mk_mem_prod (hVq_sub hq') (hWq_sub hc'))) i
    · obtain ⟨B₁, B₂, hB₁, hB₂, hcb₁, hbb₂, hdisj⟩ := t2_separation hcb
      refine ⟨Prod.fst ⁻¹' B₂, P.F.proj ⁻¹' B₁, hB₂.preimage continuous_fst,
        hB₁.preimage P.geom.projection.continuous, hbb₂, hcb₁, fun q' hq' c' hc' heq => ?_⟩
      exact False.elim (Set.disjoint_left.mp hdisj hc' (heq.symm ▸ hq'))
  have hcov : ∀ c ∈ (P.F.smoothLocus IB IC)ᶜ, ∃ Wc : Set P.T, IsOpen Wc ∧ c ∈ Wc ∧
      ∀ q' ∈ K_fib, ∀ c' ∈ Wc, P.F.proj c' = q'.1 →
        ∀ i, (lift i).lift (selPts index i q'.2) c' ∈ U_i i := by
    intro c hc
    choose Vq Wq hVq hWq hqVq hcWq hprop using fun q (hq : q ∈ K_fib) => hlocal c hc q hq
    obtain ⟨F, hF⟩ := hK_cpt.elim_finite_subcover (fun q : K_fib => Vq q.1 q.2)
      (fun q => hVq q.1 q.2) (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hqVq q hq⟩)
    refine ⟨⋂ q ∈ F, Wq q.1 q.2, isOpen_biInter_finset fun q _ => hWq q.1 q.2,
      mem_iInter₂.mpr fun q _ => hcWq q.1 q.2, fun q' hq' c' hc' heq i => ?_⟩
    obtain ⟨q, hqF, hq'V⟩ := mem_iUnion₂.mp (hF hq')
    exact hprop q.1 q.2 q' hq'V c' (mem_iInter₂.mp hc' q hqF) heq i
  choose Wc hWc_open hcWc hWc_prop using hcov
  refine ⟨⋃ c : ↥((P.F.smoothLocus IB IC)ᶜ), Wc c.1 c.2,
    isOpen_iUnion fun c => hWc_open c.1 c.2,
    fun c hc => mem_iUnion.mpr ⟨⟨c, hc⟩, hcWc c hc⟩, fun e p hp x => ?_⟩
  obtain ⟨⟨c, hc⟩, hpc⟩ := mem_iUnion.mp hp
  by_cases hsupp : (P.F.proj p.val.2, p.val.1) ∈ tsupport χ
  · have hqK : (P.F.proj p.val.2, p.val.1) ∈ K_fib := ⟨hsupp, fun j => (p.property.2 j).2⟩
    have hUi := hWc_prop c hc (P.F.proj p.val.2, p.val.1) hqK p.val.2 hpc rfl
    ext v
    simp only [lamVal, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.zero_apply]
    have hsum0 : (∑ i : ι, termForm index lift hlift_open coeff i e p x v) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      simp only [termForm]
      split_ifs with hdom
      · simp only [LinearMap.comp_apply]
        have hprops := relabel_deriv_props (lift i) (hlift_open i)
          (P.F.proj p.val.2) (selPts index i p.val.1) (fun j => (p.property.2 (index ⟨i, j⟩)).2)
          hdom p.val.2 rfl p.property.1
        have h0 := hU_i_zero i (coeff e i) _ hprops.choose (hUi i) x
        show (α i).perturbation.form.value (coeff e i) _ x _ = 0
        rw [h0]; rfl
      · rfl
    rw [hsum0, smul_zero]
  · have hχ0 : χ (P.F.proj p.val.2, p.val.1) = 0 := image_eq_zero_of_nmem_tsupport hsupp
    ext v
    simp [lamVal, hχ0]

end NodeVanish

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build
