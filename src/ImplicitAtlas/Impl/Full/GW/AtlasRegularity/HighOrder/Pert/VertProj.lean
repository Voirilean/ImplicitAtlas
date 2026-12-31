import Mathlib
import ImplicitAtlas.Specs.Full.GW.ThickeningDatum
import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts

/-!
# Smooth local vertical projection and open extension of `λ_α(e)`

Near any regular point `c₀ ∈ P.regular` of a `ThickeningFamily`, the projection `P.F.proj` is a
smooth submersion, so there exists a smooth bundle projection `projTB` onto `P.vertical` on an open
neighborhood `U_c ⊆ P.regular` of `c₀`. Composing `IsSmoothVerticalForm` with `projTB` extends
`α.lam e` to a `C^∞` map on the open set `(proj ⁻¹' U_c) ×ˢ univ`.
-/

noncomputable section

set_option maxHeartbeats 800000

open scoped Manifold ContDiff Topology
open Set Filter Matrix
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.VertProj

/-! ### Smooth kernel projection on finite-dimensional normed spaces -/

/-- Given a smooth family of linear maps `L : U → (ET →L[ℝ] EB)` between finite-dimensional real
normed spaces with `L x₀` surjective, there is an open neighborhood `U₁ ⊆ U` of `x₀` and a smooth
projection `P_vert : ET × ET → ET` onto `ker (L x)` for `x ∈ U₁`. -/
theorem exists_smooth_ker_proj {ET EB : Type*}
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {U : Set ET} (hU : IsOpen U) {x₀ : ET} (hx₀ : x₀ ∈ U)
    {L : ET → ET →L[ℝ] EB} (hL : ContDiffOn ℝ ∞ L U)
    (hsurj : Function.Surjective (L x₀)) :
    ∃ U₁ : Set ET, IsOpen U₁ ∧ x₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      ∃ P : ET × ET → ET,
        ContDiffOn ℝ ∞ P (U₁ ×ˢ Set.univ) ∧
        (∀ x ∈ U₁, ∀ v : ET, L x (P (x, v)) = 0) ∧
        (∀ x ∈ U₁, ∀ v : ET, L x v = 0 → P (x, v) = v) := by
  classical
  -- Choose a right inverse R₀ : EB →L[ℝ] ET of L x₀
  obtain ⟨R₀_lin, hR₀_lin⟩ := (L x₀).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  let R₀ : EB →L[ℝ] ET := R₀_lin.toContinuousLinearMap
  have hLR₀ : ∀ w : EB, L x₀ (R₀ w) = w := fun w => LinearMap.congr_fun hR₀_lin w
  let d := Module.finrank ℝ EB
  let b : Basis (Fin d) ℝ EB := Module.finBasis ℝ EB
  let A_mat : ET → Matrix (Fin d) (Fin d) ℝ := fun x i j => b.repr (L x (R₀ (b j))) i
  have hA_cd : ∀ i j, ContDiffOn ℝ ∞ (fun x => A_mat x i j) U := fun i j => by
    have h1 : ContDiffOn ℝ ∞ (fun x => L x (R₀ (b j))) U :=
      hL.clm_apply contDiffOn_const
    let coord_i : EB →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
    exact coord_i.contDiff.comp_contDiffOn h1
  have hA_id : A_mat x₀ = 1 := by
    ext i j
    simp only [A_mat, hLR₀, b.repr_self, Finsupp.single_apply, Matrix.one_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hdet_cd : ContDiffOn ℝ ∞ (fun x => (A_mat x).det) U := by
    have hdef : (fun x => (A_mat x).det) =
        fun x => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, A_mat x (σ i) i := by
      funext x
      simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hdef]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
    suffices ∀ s : Finset (Fin d), ContDiffOn ℝ ∞ (fun x => ∏ i ∈ s, A_mat x (σ i) i) U from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | @insert a t ha ih =>
      simpa [Finset.prod_insert ha] using (hA_cd (σ a) a).mul ih
  have hdet_x₀ : (A_mat x₀).det = 1 := by rw [hA_id, Matrix.det_one]
  let U₁ : Set ET := U ∩ {x | (A_mat x).det ≠ 0}
  have hU₁_open : IsOpen U₁ :=
    hdet_cd.continuousOn.isOpen_inter_preimage hU isOpen_ne
  have hx₀U₁ : x₀ ∈ U₁ := ⟨hx₀, by change (A_mat x₀).det ≠ 0; rw [hdet_x₀]; exact one_ne_zero⟩
  have hU₁U : U₁ ⊆ U := inter_subset_left
  -- Adjugate matrix entries are ContDiffOn ℝ ∞ on U
  have hadj_cd : ∀ i j, ContDiffOn ℝ ∞ (fun x => (A_mat x).adjugate i j) U := by
    intro i j
    have hdef : (fun x => (A_mat x).adjugate i j) =
        fun x => ((A_mat x).updateRow j (Pi.single i 1)).det := by
      funext x
      rw [Matrix.adjugate_apply]
    rw [hdef]
    have hupd : ∀ r c, ContDiffOn ℝ ∞ (fun x => (A_mat x).updateRow j (Pi.single i 1) r c) U := by
      intro r c
      by_cases h : r = j
      · subst h; simp [Matrix.updateRow_self]; exact contDiffOn_const
      · simp [Matrix.updateRow_ne h]; exact hA_cd r c
    have hdet_upd : (fun x => ((A_mat x).updateRow j (Pi.single i 1)).det) =
        fun x => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin d, (A_mat x).updateRow j (Pi.single i 1) (σ r) r := by
      funext x
      simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hdet_upd]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
    suffices ∀ s : Finset (Fin d), ContDiffOn ℝ ∞
        (fun x => ∏ r ∈ s, (A_mat x).updateRow j (Pi.single i 1) (σ r) r) U from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | @insert a t ha ih =>
      simpa [Finset.prod_insert ha] using (hupd (σ a) a).mul ih
  -- Smooth inverse action: B_inv x w = ∑ i, (det A_mat x)⁻¹ * (∑ j, adj(A_mat x) i j * (b.repr w j)) • b i
  let B_inv : ET → EB → EB := fun x w =>
    ∑ i : Fin d, ((A_mat x).det⁻¹ * ∑ j : Fin d, (A_mat x).adjugate i j * b.repr w j) • b i
  let P : ET × ET → ET := fun q => q.2 - R₀ (B_inv q.1 (L q.1 q.2))
  refine ⟨U₁, hU₁_open, hx₀U₁, hU₁U, P, ?_, ?_, ?_⟩
  · -- ContDiffOn ℝ ∞ P (U₁ ×ˢ Set.univ)
    have hL_prod : ContDiffOn ℝ ∞ (fun q : ET × ET => L q.1 q.2) (U₁ ×ˢ Set.univ) :=
      ((hL.mono hU₁U).comp contDiffOn_fst (fun q hq => hq.1)).clm_apply contDiffOn_snd
    have hdet_inv : ContDiffOn ℝ ∞ (fun q : ET × ET => ((A_mat q.1).det)⁻¹) (U₁ ×ˢ Set.univ) :=
      ((hdet_cd.mono hU₁U).comp contDiffOn_fst (fun q hq => hq.1)).inv (fun q hq => hq.1.2)
    have hB_cd : ContDiffOn ℝ ∞ (fun q : ET × ET => B_inv q.1 (L q.1 q.2)) (U₁ ×ˢ Set.univ) := by
      refine ContDiffOn.sum fun i _ => ?_
      refine ContDiffOn.smul ?_ contDiffOn_const
      refine hdet_inv.mul (ContDiffOn.sum fun j _ => ?_)
      have hadj_q : ContDiffOn ℝ ∞ (fun q : ET × ET => (A_mat q.1).adjugate i j) (U₁ ×ˢ Set.univ) :=
        ((hadj_cd i j).mono hU₁U).comp contDiffOn_fst (fun q hq => hq.1)
      let coord_j : EB →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap
      exact hadj_q.mul (coord_j.contDiff.comp_contDiffOn hL_prod)
    exact contDiffOn_snd.sub (R₀.contDiff.comp_contDiffOn hB_cd)
  · -- L x (P (x, v)) = 0 for x ∈ U₁
    intro x hx v
    change L x (v - R₀ (B_inv x (L x v))) = 0
    rw [map_sub, sub_eq_zero]
    symm
    -- Show L x (R₀ (B_inv x w)) = w for all w : EB
    suffices ∀ w : EB, L x (R₀ (B_inv x w)) = w from this (L x v)
    intro w
    apply b.repr.injective
    ext k
    have h1 : b.repr (L x (R₀ (B_inv x w))) k =
        ∑ i : Fin d, ((A_mat x).det⁻¹ * ∑ j : Fin d, (A_mat x).adjugate i j * b.repr w j) * A_mat x k i := by
      simp only [B_inv, map_sum, _root_.map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A_mat]
    rw [h1]
    have h2 : (∑ i : Fin d, ((A_mat x).det⁻¹ * ∑ j : Fin d, (A_mat x).adjugate i j * b.repr w j) *
        A_mat x k i) =
        (A_mat x).det⁻¹ * ∑ j : Fin d, ((A_mat x * (A_mat x).adjugate) k j) * b.repr w j := by
      simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h2, Matrix.mul_adjugate]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hsum : (∑ j : Fin d, (A_mat x).det * (if k = j then (1 : ℝ) else 0) * b.repr w j) =
        (A_mat x).det * b.repr w k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hx.2, one_mul]
  · -- L x v = 0 → P (x, v) = v
    intro x _ v hv
    change v - R₀ (B_inv x (L x v)) = v
    rw [hv]
    have h0 : B_inv x 0 = 0 := by simp [B_inv]
    rw [h0, map_zero, sub_zero]

/-! ### Smooth bundle vertical projection on `ThickeningFamily` -/

section BundleProj

variable {g n r : ℕ}

/-- Near any regular point `c₀ ∈ P.regular`, there is an open neighborhood `U_c ⊆ P.regular` of `c₀`
and a smooth bundle projection `projTB` on `proj ⁻¹' U_c` onto `P.vertical`. -/
theorem exists_smooth_vertProj (P : ThickeningFamily g n r) {c₀ : P.C} (hc₀ : c₀ ∈ P.regular) :
    letI : IsManifold 𝓘(ℝ, TotalModel g (n + r)) ∞ P.C := P.geom.total
    ∃ U_c : Set P.C, IsOpen U_c ∧ c₀ ∈ U_c ∧ U_c ⊆ P.regular ∧
      ∃ projTB : TangentBundle 𝓘(ℝ, TotalModel g (n + r)) P.C →
          TangentBundle 𝓘(ℝ, TotalModel g (n + r)) P.C,
        ContMDiffOn 𝓘(ℝ, TotalModel g (n + r)).tangent 𝓘(ℝ, TotalModel g (n + r)).tangent ∞
          projTB (Bundle.TotalSpace.proj ⁻¹' U_c) ∧
        (∀ p : TangentBundle 𝓘(ℝ, TotalModel g (n + r)) P.C, p.proj ∈ U_c →
          (projTB p).proj = p.proj ∧ (projTB p).snd ∈ P.vertical p.proj) ∧
        (∀ c ∈ U_c, ∀ v : TangentSpace 𝓘(ℝ, TotalModel g (n + r)) c,
          v ∈ P.vertical c → projTB ⟨c, v⟩ = ⟨c, v⟩) := by
  letI : IsManifold 𝓘(ℝ, BaseModel g (n + r)) ∞ P.M := P.geom.base
  letI : IsManifold 𝓘(ℝ, TotalModel g (n + r)) ∞ P.C := P.geom.total
  let ET := TotalModel g (n + r)
  let EB := BaseModel g (n + r)
  let eC := chartAt ET c₀
  let eM := chartAt EB (P.F.proj c₀)
  let trivC := trivializationAt ET (TangentSpace 𝓘(ℝ, ET) : P.C → Type) c₀
  let π_loc : ET → EB := eM ∘ P.F.proj ∘ eC.symm
  -- Open neighborhood U_0 of c₀ in P.C where c ∈ eC.source, P.F.proj c ∈ eM.source, c ∈ P.regular
  let U₀_C : Set P.C := eC.source ∩ P.F.proj ⁻¹' eM.source ∩ P.regular
  have hU₀_C_open : IsOpen U₀_C :=
    (eC.open_source.inter (P.F.proj_continuous.isOpen_preimage _ eM.open_source)).inter
      P.geom.open_smooth
  have hc₀_U₀ : c₀ ∈ U₀_C := ⟨⟨mem_chart_source ET c₀, mem_chart_source EB (P.F.proj c₀)⟩, hc₀⟩
  let U₀ : Set ET := eC.target ∩ eC.symm ⁻¹' U₀_C
  have hU₀_open : IsOpen U₀ := eC.symm.isOpen_inter_preimage hU₀_C_open
  have hx₀_U₀ : eC c₀ ∈ U₀ := by
    refine ⟨mem_chart_target ET c₀, ?_⟩
    show eC.symm (eC c₀) ∈ U₀_C
    rw [eC.left_inv (mem_chart_source ET c₀)]
    exact hc₀_U₀
  -- π_loc is ContDiffOn ℝ ∞ on U₀
  have hπ_cd : ContDiffOn ℝ ∞ π_loc U₀ := by
    have h1 : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, ET) ∞ eC.symm U₀ :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ET))).mono inter_subset_left
    have h2 : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, EB) ∞ (P.F.proj ∘ eC.symm) U₀ :=
      P.geom.projection.comp_contMDiffOn h1
    have h3 : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, EB) ∞ (eM ∘ P.F.proj ∘ eC.symm) U₀ :=
      (contMDiffOn_chart (I := 𝓘(ℝ, EB))).comp h2 (fun x hx => hx.2.1.2)
    exact contMDiffOn_iff_contDiffOn.1 h3
  have hL_cd : ContDiffOn ℝ ∞ (fderiv ℝ π_loc) U₀ :=
    hπ_cd.fderiv_of_isOpen hU₀_open (by simp)
  -- Relate fderiv ℝ π_loc (eC c) to mfderiv P.F.proj c via chain rule
  have hderiv_rel : ∀ c ∈ U₀_C,
      fderiv ℝ π_loc (eC c) =
        (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) eM (P.F.proj c)).comp
          ((mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj c).comp
            (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC.symm (eC c))) := by
    intro c hc
    have hceC : c ∈ eC.source := hc.1.1
    have hceM : P.F.proj c ∈ eM.source := hc.1.2
    have hxc : eC c ∈ eC.target := eC.map_source hceC
    have hsymm_eq : eC.symm (eC c) = c := eC.left_inv hceC
    have hd1 : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC.symm (eC c) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ET)) (n := ∞)).mdifferentiableOn (mod_cast le_top) _ hxc).mdifferentiableAt
        (eC.open_target.mem_nhds hxc)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj (eC.symm (eC c)) :=
      (P.geom.projection.mdifferentiable (mod_cast le_top)) _
    have hd3 : MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB) eM (P.F.proj (eC.symm (eC c))) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, EB)) (n := ∞)).mdifferentiableOn (mod_cast le_top) _
        (by rwa [hsymm_eq])).mdifferentiableAt (eM.open_source.mem_nhds (by rwa [hsymm_eq]))
    rw [← mfderiv_eq_fderiv]
    have hcomp1 := mfderiv_comp (eC c) hd3 (hd2.comp (eC c) hd1)
    have hcomp2 := mfderiv_comp (eC c) hd2 hd1
    change mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) (eM ∘ (P.F.proj ∘ eC.symm)) (eC c) = _
    rw [hcomp1, hcomp2]
    simp only [Function.comp_apply]
    generalize eC.symm (eC c) = c' at hsymm_eq ⊢
    subst hsymm_eq
    rfl
  have hL_surj : Function.Surjective (fderiv ℝ π_loc (eC c₀)) := by
    rw [hderiv_rel c₀ hc₀_U₀]
    have h1 : Function.Surjective (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC.symm (eC c₀)) :=
      (mdifferentiable_chart (I := 𝓘(ℝ, ET)) c₀).symm.mfderiv_surjective (mem_chart_target ET c₀)
    have h3 : Function.Surjective (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) eM (P.F.proj c₀)) :=
      (mdifferentiable_chart (I := 𝓘(ℝ, EB)) (P.F.proj c₀)).mfderiv_surjective
        (mem_chart_source EB (P.F.proj c₀))
    exact h3.comp (hc₀.comp h1)
  obtain ⟨U₁, hU₁_open, hx₀_U₁, hU₁_U₀, P_loc, hP_cd, hP_ker, hP_id⟩ :=
    exists_smooth_ker_proj hU₀_open hx₀_U₀ hL_cd hL_surj
  -- Define U_c = U₀_C ∩ eC ⁻¹' U₁
  let U_c : Set P.C := U₀_C ∩ eC ⁻¹' U₁
  have hU_c_open : IsOpen U_c := by
    have hEq : U_c = (eC.source ∩ eC ⁻¹' U₁) ∩ U₀_C := by
      ext c
      simp only [U_c, U₀_C, mem_inter_iff, mem_preimage]
      tauto
    rw [hEq]
    exact (eC.isOpen_inter_preimage hU₁_open).inter hU₀_C_open
  have hc₀_Uc : c₀ ∈ U_c := ⟨hc₀_U₀, hx₀_U₁⟩
  have hUc_reg : U_c ⊆ P.regular := fun _ hc => hc.1.2
  -- Define projTB on TangentBundle via trivC
  let projTB : TangentBundle 𝓘(ℝ, ET) P.C → TangentBundle 𝓘(ℝ, ET) P.C := fun p =>
    trivC.toPartialHomeomorph.symm (p.proj, P_loc (eC p.proj, (trivC p).2))
  -- Helper: relate trivC and mfderiv eC / mfderiv eC.symm
  have htriv_snd : ∀ c ∈ U_c, ∀ v : TangentSpace 𝓘(ℝ, ET) c,
      (trivC ⟨c, v⟩).2 = mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC c v := by
    intro c hc v
    have hceC : c ∈ eC.source := hc.1.1.1
    have hbase : c ∈ trivC.baseSet := hceC
    have hmf : mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC c = trivC.continuousLinearMapAt ℝ c := by
      rw [mfderiv_chartAt_eq_tangentCoordChange hceC]
      exact (TangentBundle.trivializationAt_continuousLinearMapAt hbase).symm
    rw [hmf]
    exact (congrFun (trivC.coe_linearMapAt_of_mem (R := ℝ) hbase) v).symm
  have hsymm_inv' : ∀ c ∈ U_c, ∀ v : TangentSpace 𝓘(ℝ, ET) c,
      (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC.symm (eC c))
        ((mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC c) v) = v := by
    intro c hc v
    have hceC : c ∈ eC.source := hc.1.1.1
    have hxc : eC c ∈ eC.target := eC.map_source hceC
    have hd1 : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC c :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, ET)) (n := ∞)).mdifferentiableOn (mod_cast le_top) c hceC).mdifferentiableAt
        (eC.open_source.mem_nhds hceC)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC.symm (eC c) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ET)) (n := ∞)).mdifferentiableOn (mod_cast le_top) (eC c) hxc).mdifferentiableAt
        (eC.open_target.mem_nhds hxc)
    have hev : (eC.symm ∘ eC) =ᶠ[𝓝 c] id := by
      filter_upwards [eC.open_source.mem_nhds hceC] with y hy
      exact eC.left_inv hy
    have hcomp := mfderiv_comp c hd2 hd1
    have hid : mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) (eC.symm ∘ eC) c = ContinuousLinearMap.id ℝ _ := by
      rw [hev.mfderiv_eq, mfderiv_id]
    rw [hid] at hcomp
    exact (DFunLike.congr_fun hcomp v).symm
  have htriv_symm_snd : ∀ c ∈ U_c, ∀ w : ET,
      (trivC.toPartialHomeomorph.symm (c, w)).proj = c ∧
      mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC c (trivC.toPartialHomeomorph.symm (c, w)).snd = w := by
    intro c hc w
    have hceC : c ∈ eC.source := hc.1.1.1
    have hbase : c ∈ trivC.baseSet := hceC
    have hmem : (c, w) ∈ trivC.target := trivC.mem_target.2 hbase
    have hproj : (trivC.toPartialHomeomorph.symm (c, w)).proj = c := by
      have hrl := trivC.right_inv hmem
      have hp := congrArg Prod.fst hrl
      simpa [trivC.coe_fst (trivC.toPartialHomeomorph.map_target hmem)] using hp
    refine ⟨hproj, ?_⟩
    have hrl := congrArg Prod.snd (trivC.right_inv hmem)
    have hpt : trivC.toPartialHomeomorph.symm (c, w) =
        ⟨c, (trivC.toPartialHomeomorph.symm (c, w)).snd⟩ := by
      cases hq : trivC.toPartialHomeomorph.symm (c, w) with
      | mk b v =>
        simp only [hq] at hproj
        subst hproj
        rfl
    have hts := htriv_snd c hc (trivC.toPartialHomeomorph.symm (c, w)).snd
    rw [← hts, ← hpt]
    exact hrl
  refine ⟨U_c, hU_c_open, hc₀_Uc, hUc_reg, projTB, ?_, ?_, ?_⟩
  · -- ContMDiffOn ∞ projTB (proj ⁻¹' U_c)
    have htriv_cd : ContMDiffOn 𝓘(ℝ, ET).tangent (𝓘(ℝ, ET).prod 𝓘(ℝ, ET)) ∞
        (fun p : TangentBundle 𝓘(ℝ, ET) P.C => trivC p)
        (Bundle.TotalSpace.proj ⁻¹' U_c) :=
      (Trivialization.contMDiffOn (IB := 𝓘(ℝ, ET)) (n := ∞) trivC).mono
        (fun p hp => trivC.mem_source.2 hp.1.1.1)
    have hproj_cd : ContMDiffOn 𝓘(ℝ, ET).tangent 𝓘(ℝ, ET) ∞
        (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, ET) P.C → P.C)
        (Bundle.TotalSpace.proj ⁻¹' U_c) :=
      ((contMDiff_fst : ContMDiff (𝓘(ℝ, ET).prod 𝓘(ℝ, ET)) 𝓘(ℝ, ET) ∞ Prod.fst).comp_contMDiffOn
        htriv_cd).congr (fun p hp => trivC.coe_fst (trivC.mem_source.2 hp.1.1.1))
    have heC_cd : ContMDiffOn 𝓘(ℝ, ET).tangent 𝓘(ℝ, ET) ∞
        (fun p : TangentBundle 𝓘(ℝ, ET) P.C => eC p.proj)
        (Bundle.TotalSpace.proj ⁻¹' U_c) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ET))).comp hproj_cd (fun p hp => hp.1.1.1)
    have hsnd_cd : ContMDiffOn 𝓘(ℝ, ET).tangent 𝓘(ℝ, ET) ∞
        (fun p : TangentBundle 𝓘(ℝ, ET) P.C => (trivC p).2)
        (Bundle.TotalSpace.proj ⁻¹' U_c) :=
      (contMDiff_snd : ContMDiff (𝓘(ℝ, ET).prod 𝓘(ℝ, ET)) 𝓘(ℝ, ET) ∞ Prod.snd).comp_contMDiffOn
        htriv_cd
    have hP_md : ContMDiffOn (𝓘(ℝ, ET).prod 𝓘(ℝ, ET)) 𝓘(ℝ, ET) ∞ P_loc (U₁ ×ˢ Set.univ) := by
      rw [contMDiffOn_iff]
      refine ⟨hP_cd.continuousOn, fun x y => ?_⟩
      simpa using hP_cd
    have hP_comp : ContMDiffOn 𝓘(ℝ, ET).tangent 𝓘(ℝ, ET) ∞
        (fun p : TangentBundle 𝓘(ℝ, ET) P.C => P_loc (eC p.proj, (trivC p).2))
        (Bundle.TotalSpace.proj ⁻¹' U_c) :=
      hP_md.comp (heC_cd.prod_mk hsnd_cd) (fun p hp => ⟨hp.2, mem_univ _⟩)
    exact (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, ET)) (n := ∞) trivC).comp
      (hproj_cd.prod_mk hP_comp) (fun p hp => trivC.mem_target.2 hp.1.1.1)
  · -- (projTB p).proj = p.proj ∧ (projTB p).snd ∈ P.vertical p.proj
    intro p hp
    obtain ⟨hproj, hmf⟩ := htriv_symm_snd p.proj hp (P_loc (eC p.proj, (trivC p).2))
    refine ⟨hproj, ?_⟩
    rw [hproj]
    show (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj p.proj) (projTB p).snd = 0
    have hker : fderiv ℝ π_loc (eC p.proj) (P_loc (eC p.proj, (trivC p).2)) = 0 :=
      hP_ker (eC p.proj) hp.2 (trivC p).2
    rw [hderiv_rel p.proj hp.1] at hker
    change (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) eM (P.F.proj p.proj))
      ((mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj p.proj)
        ((mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC.symm (eC p.proj))
          (P_loc (eC p.proj, (trivC p).2)))) = 0 at hker
    have hme_inj : Function.Injective (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) eM (P.F.proj p.proj)) :=
      (mdifferentiable_chart (I := 𝓘(ℝ, EB)) (P.F.proj c₀)).mfderiv_injective hp.1.1.2
    apply hme_inj
    rw [map_zero, ← hker]
    congr 2
    rw [← hmf, hsymm_inv' p.proj hp]
  · -- v ∈ P.vertical c → projTB ⟨c, v⟩ = ⟨c, v⟩
    intro c hc v hv
    have hker : fderiv ℝ π_loc (eC c) (trivC ⟨c, v⟩).2 = 0 := by
      rw [hderiv_rel c hc.1, htriv_snd c hc v]
      change (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) eM (P.F.proj c))
        ((mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj c)
          ((mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC.symm (eC c))
            ((mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ET) eC c) v))) = 0
      rw [hsymm_inv' c hc v]
      have hv0 : mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj c v = 0 := hv
      rw [hv0, map_zero]
    have hPid : P_loc (eC c, (trivC ⟨c, v⟩).2) = (trivC ⟨c, v⟩).2 :=
      hP_id (eC c) hc.2 _ hker
    show trivC.toPartialHomeomorph.symm (c, P_loc (eC c, (trivC ⟨c, v⟩).2)) = ⟨c, v⟩
    rw [hPid]
    have hsrc : (⟨c, v⟩ : TangentBundle 𝓘(ℝ, ET) P.C) ∈ trivC.source :=
      trivC.mem_source.2 hc.1.1.1
    have hpair : (c, (trivC ⟨c, v⟩).2) = trivC ⟨c, v⟩ := by
      ext
      · exact (trivC.coe_fst hsrc).symm
      · rfl
    rw [hpair]
    exact trivC.left_inv hsrc

/-- Near any regular point `c₀ ∈ α.family.regular`, `α.lam e` extends to a `C^∞` map on the open
set `(proj ⁻¹' U_c) ×ˢ univ ⊆ TangentBundle P.C × X`. -/
theorem exists_smooth_lam_ext {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W}
    (α : ThickeningDatum g n atlas J) (e : α.E) {c₀ : α.C} (hc₀ : c₀ ∈ α.family.regular) :
    letI : IsManifold 𝓘(ℝ, TotalModel g (n + α.r)) ∞ α.C := α.family.geom.total
    letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
    ∃ (U_c : Set α.C) (hU_reg : U_c ⊆ α.family.regular),
      IsOpen U_c ∧ c₀ ∈ U_c ∧
      ∃ g_ext : TangentBundle 𝓘(ℝ, TotalModel g (n + α.r)) α.C × X → TangentBundle 𝓘(ℝ, V) X,
        ContMDiffOn (𝓘(ℝ, TotalModel g (n + α.r)).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent ∞
          g_ext ((Bundle.TotalSpace.proj ⁻¹' U_c) ×ˢ Set.univ) ∧
        ∀ (c : α.C) (hc : c ∈ U_c) (v : TangentSpace 𝓘(ℝ, TotalModel g (n + α.r)) c)
          (hv : v ∈ α.family.vertical c) (x : X),
          g_ext (⟨c, v⟩, x) = ⟨x, α.lam e (α.family.atRegular c (hU_reg hc)) x ⟨v, hv⟩⟩ := by
  letI : IsManifold 𝓘(ℝ, TotalModel g (n + α.r)) ∞ α.C := α.family.geom.total
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  let ET := TotalModel g (n + α.r)
  obtain ⟨U_c, hU_open, hc₀_Uc, hU_reg, projTB, hP_cd, hP_vert, hP_id⟩ :=
    exists_smooth_vertProj α.family hc₀
  obtain ⟨g, hg_cd, hg_eq⟩ := α.perturbation.form.smooth e
  let g_ext : TangentBundle 𝓘(ℝ, ET) α.C × X → TangentBundle 𝓘(ℝ, V) X :=
    fun q => g (Fin.elim0, projTB q.1, q.2)
  refine ⟨U_c, hU_reg, hU_open, hc₀_Uc, g_ext, ?_, ?_⟩
  · have hconst : ContMDiffOn (𝓘(ℝ, ET).tangent.prod 𝓘(ℝ, V))
        (ModelWithCorners.pi (fun _ : Fin 0 => 𝓘(ℝ, ET))) ∞
        (fun _ : TangentBundle 𝓘(ℝ, ET) α.C × X => (Fin.elim0 : Fin 0 → α.C))
        ((Bundle.TotalSpace.proj ⁻¹' U_c) ×ˢ Set.univ) :=
      contMDiffOn_const
    have hP_fst : ContMDiffOn (𝓘(ℝ, ET).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, ET).tangent ∞
        (fun q : TangentBundle 𝓘(ℝ, ET) α.C × X => projTB q.1)
        ((Bundle.TotalSpace.proj ⁻¹' U_c) ×ˢ Set.univ) :=
      hP_cd.comp (contMDiff_fst.contMDiffOn) (fun q hq => hq.1)
    have hsnd : ContMDiffOn (𝓘(ℝ, ET).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
        (fun q : TangentBundle 𝓘(ℝ, ET) α.C × X => q.2)
        ((Bundle.TotalSpace.proj ⁻¹' U_c) ×ˢ Set.univ) :=
      contMDiff_snd.contMDiffOn
    refine hg_cd.comp (hconst.prod_mk (hP_fst.prod_mk hsnd)) fun q hq => ?_
    obtain ⟨hproj, hvert⟩ := hP_vert q.1 hq.1
    change α.family.F.InFibreProduct _ _ Fin.elim0 (projTB q.1).proj ∧
      (projTB q.1).snd ∈ α.family.vertical (projTB q.1).proj
    rw [hproj]
    exact ⟨⟨hU_reg hq.1, fun i => Fin.elim0 i⟩, hvert⟩
  · intro c hc v hv x
    change g (Fin.elim0, projTB ⟨c, v⟩, x) = _
    rw [hP_id c hc v hv]
    exact hg_eq Fin.elim0 c ⟨hU_reg hc, fun i => Fin.elim0 i⟩ x ⟨v, hv⟩

end BundleProj

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.VertProj
