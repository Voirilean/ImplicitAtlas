import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.LocalPatch

/-!
# Gluing local patches into a single non-equivariant extension (Pardon Lemma 9.2.9)

Covers the compact support `Oᶜ ⊆ a.domain.curve.N` of a single smooth `(0,1)`-form `η` by
finitely many `LocalPatchData` patches and glues them using `q(c) = realCutoff (S c) / S c`.
-/

set_option maxHeartbeats 800000
noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExtension

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {g n r : ℕ}

/-- A single non-equivariant smooth `(0,1)`-form on `F.C × X` extending `η` and vanishing
near `F.regularᶜ ∪ F.markedLocus`. -/
structure SingleExtension {a : StableMap J β g n} {D : IncidenceDivisor V X}
    {F : ThickeningFamily g n r} {φ : a.domain.curve.C → F.C}
    (fd : FibreData a D F φ) (η : NormalizedSections J a.domain a.u) where
  form : AN.VerticalForms F.F 𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, V) 0 X
  antilinear : ∀ p x v,
    form p x (F.geom.j p.val.2 p.property.1 v) = -J.ac.endo x (form p x v)
  smooth : letI := F.geom.total; letI := J.ac.manifold;
    AN.IsSmoothVerticalForm form
  away : ∃ U : Set F.C, IsOpen U ∧ F.regularᶜ ∪ F.markedLocus ⊆ U ∧
    ∀ z (hz : z ∈ F.regular), z ∈ U → ∀ x, form (F.atRegular z hz) x = 0
  pullback_eq : ∀ z (hc : fd.liftMap z ∈ F.regular) v,
    form (F.atRegular (fd.liftMap z) hc) (a.u (a.domain.curve.ν z))
      ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) fd.liftMap z v,
        fd.liftMap_deriv_vertical z v⟩ = η z v

/-- Smoothness of `c ↦ if 0 < S c then realCutoff (S c) / S c else 0` when `S ≥ 0` is smooth. -/
private theorem contMDiff_cutoff_div {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {S : M → ℝ} (hS_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ S) (hS_nn : ∀ c, 0 ≤ S c) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun c => if 0 < S c then realCutoff (S c) / S c else 0) := by
  intro c
  by_cases hpos : 0 < S c
  · have hopen : IsOpen {x : M | 0 < S x} := isOpen_lt continuous_const hS_sm.continuous
    have hnum : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => realCutoff (S x)) c :=
      contDiff_realCutoff.contMDiff.contMDiffAt.comp c (hS_sm c)
    have hinv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => (S x)⁻¹) c :=
      (contDiffAt_inv ℝ hpos.ne').contMDiffAt.comp c (hS_sm c)
    have hdiv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => realCutoff (S x) / S x) c := by
      simpa only [div_eq_mul_inv] using hnum.mul hinv
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hpos] with x hx
    exact if_pos hx
  · have hlt : S c < 1 / 4 := lt_of_le_of_lt (not_lt.mp hpos) (by norm_num)
    have hopen : IsOpen {x : M | S x < 1 / 4} := isOpen_lt hS_sm.continuous continuous_const
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hlt] with x hx
    split_ifs with hxp
    · rw [realCutoff_eq_zero (hS_nn x) hx.le, zero_div]
    · rfl

/-- Construct a `SingleExtension` for any smooth `(0,1)`-form `η` vanishing near nodes, marks,
and `D`-intersections. -/
theorem exists_single_extension {a : StableMap J β g n} {D : IncidenceDivisor V X}
    {F : ThickeningFamily g n r} {φ : a.domain.curve.C → F.C}
    (fd : FibreData a D F φ)
    (hmarked_closed : IsClosed F.markedLocus)
    {η : NormalizedSections J a.domain a.u}
    (hη : SmoothForm (unthickened (atlas := atlas) a) η)
    {O : Set a.domain.curve.N} (hO_open : IsOpen O)
    (hO_sp : a.domain.curve.ν ⁻¹' specialPoints a.domain ⊆ O)
    (hO_D : a.domain.curve.ν ⁻¹' (a.u ⁻¹' D.carrier) ⊆ O)
    (hO_zero : ∀ z ∈ O, η z = 0) :
    Nonempty (SingleExtension fd η) := by
  classical
  let IB := 𝓘(ℝ, BaseModel g (n + r))
  let IC := 𝓘(ℝ, TotalModel g (n + r))
  let IX := 𝓘(ℝ, V)
  letI : IsManifold IC ∞ F.C := F.geom.total
  letI : IsManifold IX ∞ X := J.ac.manifold
  letI : T2Space F.C := F.geom.total_hausdorff
  obtain ⟨hform, H, hH⟩ := hη
  let K_N : Set a.domain.curve.N := Oᶜ
  have hKN_comp : IsCompact K_N := hO_open.isClosed_compl.isCompact
  have hpatch : ∀ z ∈ K_N, ∃ P : LocalPatchData fd η, fd.liftMap z ∈ P.B_C := by
    intro z hz
    have hsp : a.domain.curve.ν z ∉ specialPoints a.domain := fun h => hz (hO_sp h)
    have hD : a.domain.curve.ν z ∉ a.u ⁻¹' D.carrier := fun h => hz (hO_D h)
    exact exists_local_patch (atlas := atlas) fd hmarked_closed hform H hH z
      (fd.liftMap_not_mem_markedLocus hsp hD)
  choose P hP using fun z : ↥K_N => hpatch z.val z.property
  have hcover : K_N ⊆ ⋃ z : ↥K_N, fd.liftMap ⁻¹' (P z).B_C := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hP ⟨z, hz⟩⟩
  obtain ⟨t, ht⟩ := hKN_comp.elim_finite_subcover (fun z : ↥K_N => fd.liftMap ⁻¹' (P z).B_C)
    (fun z => (P z).hB_open.preimage fd.liftMap_smooth.continuous) hcover
  let S : F.C → ℝ := fun c => ∑ i ∈ t, (P i).χ_C c
  have hS_sm : ContMDiff IC 𝓘(ℝ, ℝ) ∞ S := by
    have hsum : ∀ s : Finset ↥K_N, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun c => ∑ i ∈ s, (P i).χ_C c) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using contMDiff_const (c := (0 : ℝ))
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (P a).hχ_sm.add ih
    exact hsum t
  have hS_nn : ∀ c, 0 ≤ S c := fun c => Finset.sum_nonneg fun i _ => (P i).hχ_nn c
  let q : F.C → ℝ := fun c => if 0 < S c then realCutoff (S c) / S c else 0
  have hq_sm : ContMDiff IC 𝓘(ℝ, ℝ) ∞ q := contMDiff_cutoff_div hS_sm hS_nn
  let form : AN.VerticalForms F.F IB IC IX 0 X := fun p x =>
    ∑ i ∈ t, (q p.val.2 * (P i).χ_C p.val.2) • (P i).form p x
  refine ⟨⟨form, ?_, ?_, ?_, ?_⟩⟩
  · intro p x v
    simp only [form, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(P i).antilinear p x v, smul_neg]
  · let M_amb := (Fin 0 → F.C) × TangentBundle IC F.C × X
    let IM_amb := (ModelWithCorners.pi (fun _ : Fin 0 => IC)).prod (IC.tangent.prod IX)
    let S_dom : Set M_amb :=
      {p | F.F.InFibreProduct IB IC p.1 p.2.1.proj ∧ p.2.1.snd ∈ F.vertical p.2.1.proj}
    choose gi hgi_sm hgi_eq using fun i : ↥K_N => (P i).smooth
    let g_fn : M_amb → TangentBundle IX X := fun p =>
      ⟨p.2.2, ∑ i ∈ t, q p.2.1.proj • (gi i p).2⟩
    have hbase_X : ContMDiff IM_amb IX ∞ (fun p : M_amb => p.2.2) :=
      contMDiff_snd.comp contMDiff_snd
    have hq_amb : ContMDiffOn IM_amb 𝓘(ℝ, ℝ) ∞ (fun p : M_amb => q p.2.1.proj) S_dom :=
      (hq_sm.comp ((Bundle.contMDiff_proj (TangentSpace IC)).comp (contMDiff_fst.comp contMDiff_snd))).contMDiffOn
    have hgi_base : ∀ i (p : M_amb), p ∈ S_dom → (gi i p).1 = p.2.2 := by
      intro i p hp
      have h := hgi_eq i p.1 p.2.1.proj hp.1 p.2.2 ⟨p.2.1.snd, hp.2⟩
      exact congrArg Bundle.TotalSpace.proj h
    have hterm_sm : ∀ i ∈ t, ContMDiffOn IM_amb IX.tangent ∞
        (fun p : M_amb => (⟨p.2.2, q p.2.1.proj • (gi i p).2⟩ : TangentBundle IX X)) S_dom := by
      intro i _
      have hgi_re : ContMDiffOn IM_amb IX.tangent ∞
          (fun p : M_amb => (⟨p.2.2, (gi i p).2⟩ : TangentBundle IX X)) S_dom := by
        refine (hgi_sm i).congr fun p hp => ?_
        have hb := hgi_base i p hp
        rcases hgi_p : gi i p with ⟨x', v'⟩
        simp only [hgi_p] at hb
        subst hb; rfl
      exact contMDiffOn_tangent_smul hq_amb hgi_re
    refine ⟨g_fn, contMDiffOn_tangent_sum t hbase_X.contMDiffOn hterm_sm, fun pt c h x v => ?_⟩
    simp only [g_fn, form, LinearMap.sum_apply, LinearMap.smul_apply]
    ext
    · rfl
    · refine heq_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      have h := hgi_eq i pt c h x v
      rw [h]
      exact (mul_smul (q c) ((P i).χ_C c) ((P i).form ⟨(pt, c), _⟩ x v)).symm
  · let K_supp : Set F.C := ⋃ i ∈ t, tsupport (P i).χ_C
    have hK_closed : IsClosed K_supp :=
      t.finite_toSet.isClosed_biUnion fun i _ => isClosed_tsupport _
    refine ⟨K_suppᶜ, hK_closed.isOpen_compl, ?_, ?_⟩
    · intro c hc hmem
      obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hmem
      have hsub := (P i).hW_sub ((P i).hχ_supp hi)
      rcases hc with hnr | hmk
      · exact hnr hsub.1
      · exact hsub.2 hmk
    · intro z hz hzU x
      ext v
      dsimp only [form, ThickeningFamily.atRegular]
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot : z ∉ tsupport (P i).χ_C := fun h => hzU (mem_iUnion₂.mpr ⟨i, hi, h⟩)
      rw [LinearMap.smul_apply, image_eq_zero_of_nmem_tsupport hnot, mul_zero, zero_smul]
  · intro z hc v
    have hterm : ∀ i ∈ t,
        (q (fd.liftMap z) * (P i).χ_C (fd.liftMap z)) •
          (P i).form (F.atRegular (fd.liftMap z) hc) (a.u (a.domain.curve.ν z))
            ⟨mfderiv 𝓘(ℝ, ℂ) IC fd.liftMap z v, fd.liftMap_deriv_vertical z v⟩ =
        (q (fd.liftMap z) * (P i).χ_C (fd.liftMap z)) • η z v := by
      intro i _
      by_cases hmem : fd.liftMap z ∈ (P i).W_C
      · rw [(P i).pullback_eq z hc v hmem]
      · have hχ0 : (P i).χ_C (fd.liftMap z) = 0 :=
          image_eq_zero_of_nmem_tsupport fun hs => hmem ((P i).hχ_supp hs)
        simp [hχ0]
    dsimp only [form]
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    change ∑ i ∈ t, (q (fd.liftMap z) * (P i).χ_C (fd.liftMap z)) •
        (P i).form (F.atRegular (fd.liftMap z) hc) (a.u (a.domain.curve.ν z))
          ⟨mfderiv 𝓘(ℝ, ℂ) IC fd.liftMap z v, fd.liftMap_deriv_vertical z v⟩ = η z v
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    by_cases hzO : z ∈ O
    · have h0 : η z v = 0 := by rw [hO_zero z hzO]; rfl
      rw [h0, smul_zero]
    · have hzK : z ∈ K_N := hzO
      obtain ⟨i₀, hi₀t, hi₀B⟩ := mem_iUnion₂.mp (ht hzK)
      have hS_ge : 1 ≤ S (fd.liftMap z) := by
        calc (1 : ℝ) = (P i₀).χ_C (fd.liftMap z) := ((P i₀).hB_one _ hi₀B).symm
          _ ≤ ∑ i ∈ t, (P i).χ_C (fd.liftMap z) :=
            Finset.single_le_sum (fun i _ => (P i).hχ_nn _) hi₀t
      have hS_pos : 0 < S (fd.liftMap z) := lt_of_lt_of_le zero_lt_one hS_ge
      have hq_eq : q (fd.liftMap z) = (S (fd.liftMap z))⁻¹ := by
        simp only [q, if_pos hS_pos, realCutoff_eq_one (by linarith : (3 / 4 : ℝ) ≤ S (fd.liftMap z)),
          one_div]
      have hsum : ∑ i ∈ t, q (fd.liftMap z) * (P i).χ_C (fd.liftMap z) = 1 := by
        rw [← Finset.mul_sum, hq_eq]
        exact inv_mul_cancel₀ hS_pos.ne'
      rw [hsum, one_smul]

end ImplicitAtlas.Impl.Full.GW.PerturbationExtension
