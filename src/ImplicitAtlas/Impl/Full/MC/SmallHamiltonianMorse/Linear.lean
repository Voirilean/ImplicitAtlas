import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.Proof

/-!
# Linear algebra for the Conley–Zehnder index of a small autonomous Hamiltonian

A symplectic frame adapted to a compatible complex structure, the splitting of a
nondegenerate symmetric form, the exponential flow of the linearization, and the
crossing form computation of its Conley–Zehnder index.
-/

noncomputable section
open scoped Topology ContDiff
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.MC.SmallHamiltonianMorse

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

attribute [local instance 2000] t2_normed

/-! ### A symplectic frame adapted to a compatible complex structure -/

section Frame

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J : E →ₗ[ℝ] E)
  (hsk : ∀ v w, om v w = -om w v) (hJ : ∀ v, J (J v) = -v) (hcomp : ∀ v w, om (J v) (J w) = om v w)
  (hpos : ∀ v, v ≠ 0 → 0 < om v (J v))

include hsk hJ hcomp hpos

theorem exists_frame_aux (W : Submodule ℝ E) (hW : ∀ w ∈ W, J w ∈ W) :
    ∃ (n : ℕ) (e : Fin n → E), (∀ i, e i ∈ W) ∧
      (∀ i j, om (e i) (J (e j)) = if i = j then 1 else 0) ∧ (∀ i j, om (e i) (e j) = 0) ∧
      W ≤ Submodule.span ℝ (range e ∪ range fun i => J (e i)) := by
  induction' h : Module.finrank ℝ W using Nat.strong_induction_on with m ih generalizing W
  ·
    have hself : ∀ v, om v v = 0 := fun v => by
      have := hsk v v
      linarith
    by_cases hbot : W = ⊥
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        hbot ▸ bot_le⟩
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    set c := om w (J w) with hc
    have hcpos : 0 < c := hpos w hw0
    set a : E := (Real.sqrt c)⁻¹ • w with ha
    have haW : a ∈ W := W.smul_mem _ hw
    have hsq : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hcpos).ne'
    have haa : om a (J a) = 1 := by
      rw [ha, _root_.map_smul J, _root_.map_smul om, LinearMap.smul_apply, _root_.map_smul (om w),
        smul_eq_mul, smul_eq_mul, ← hc, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hcpos.le,
        inv_mul_cancel₀ hcpos.ne']
    set W' : Submodule ℝ E := W ⊓ LinearMap.ker (om a) ⊓ LinearMap.ker ((om a).comp J) with hW'
    have hmem : ∀ u, u ∈ W' ↔ u ∈ W ∧ om a u = 0 ∧ om a (J u) = 0 := by
      intro u
      simp only [hW', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply, and_assoc]
    have hW'J : ∀ u ∈ W', J u ∈ W' := by
      intro u hu
      obtain ⟨h1, h2, h3⟩ := (hmem u).mp hu
      refine (hmem _).mpr ⟨hW u h1, h3, ?_⟩
      rw [hJ, map_neg, h2, neg_zero]
    have hlt : Module.finrank ℝ W' < m := by
      rw [← h]
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_)
      · exact inf_le_left.trans inf_le_left
      · intro heq
        rw [← heq] at haW
        have := ((hmem a).mp haW).2.2
        rw [haa] at this
        exact one_ne_zero this
    obtain ⟨n, e, he, h1, h2, h3⟩ := ih _ hlt W' hW'J rfl
    have heW : ∀ i, e i ∈ W := fun i => ((hmem _).mp (he i)).1
    have hea : ∀ i, om a (e i) = 0 := fun i => ((hmem _).mp (he i)).2.1
    have heaJ : ∀ i, om a (J (e i)) = 0 := fun i => ((hmem _).mp (he i)).2.2
    have hrev : ∀ i, om (e i) (J a) = 0 := by
      intro i
      rw [← hcomp, hJ, map_neg, hsk, neg_neg]
      exact heaJ i
    have hrev' : ∀ i, om (e i) a = 0 := fun i => by rw [hsk, hea, neg_zero]
    refine ⟨n + 1, Fin.cons a e, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases haW heW i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero, haa, if_pos rfl]
      · rw [Fin.cons_zero, Fin.cons_succ, heaJ, if_neg (Fin.succ_ne_zero j).symm]
      · rw [Fin.cons_succ, Fin.cons_zero, hrev, if_neg (Fin.succ_ne_zero i)]
      · rw [Fin.cons_succ, Fin.cons_succ, h1]
        simp only [Fin.succ_inj]
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero, hself]
      · rw [Fin.cons_zero, Fin.cons_succ, hea]
      · rw [Fin.cons_succ, Fin.cons_zero, hrev']
      · rw [Fin.cons_succ, Fin.cons_succ, h2]
    · intro u hu
      set S := Submodule.span ℝ (range (Fin.cons a e : Fin (n + 1) → E) ∪
        range fun i => J ((Fin.cons a e : Fin (n + 1) → E) i)) with hS
      have haS : a ∈ S := Submodule.subset_span (Or.inl ⟨0, Fin.cons_zero _ _⟩)
      have hJaS : J a ∈ S := Submodule.subset_span (Or.inr ⟨0, by simp⟩)
      have hW'S : W' ≤ S := by
        refine h3.trans (Submodule.span_le.mpr ?_)
        rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact Submodule.subset_span (Or.inl ⟨i.succ, Fin.cons_succ _ _ _⟩)
        · exact Submodule.subset_span (Or.inr ⟨i.succ, by simp⟩)
      set u' := u - (om a (J u)) • a - (om a u) • J a with hu'
      have hu'W : u' ∈ W' := by
        refine (hmem _).mpr ⟨?_, ?_, ?_⟩
        · exact W.sub_mem (W.sub_mem hu (W.smul_mem _ haW)) (W.smul_mem _ (hW a haW))
        · simp only [hu', map_sub, _root_.map_smul, smul_eq_mul, hself, haa]
          ring
        · simp only [hu', map_sub, _root_.map_smul, smul_eq_mul, hJ, map_neg, hself, haa]
          ring
      have : u = u' + (om a (J u)) • a + (om a u) • J a := by
        rw [hu']
        abel
      rw [this]
      exact S.add_mem (S.add_mem (hW'S hu'W) (S.smul_mem _ haS)) (S.smul_mem _ hJaS)

/-- A symplectic isomorphism from the standard symplectic space. -/
theorem exists_symplectic_frame :
    ∃ (n : ℕ) (T : CZ.V n ≃ₗ[ℝ] E), ∀ v w, om (T v) (T w) = CZ.std v w := by
  obtain ⟨n, e, -, h1, h2, h3⟩ := exists_frame_aux om J hsk hJ hcomp hpos ⊤ (fun _ _ => trivial)
  have h1' : ∀ i j, om (J (e i)) (e j) = -(if j = i then 1 else 0) := fun i j => by
    rw [hsk, h1]
  have h4 : ∀ i j, om (J (e i)) (J (e j)) = 0 := fun i j => by rw [hcomp, h2]
  let T : CZ.V n →ₗ[ℝ] E :=
    { toFun := fun v => ∑ i, ((v i).re • e i + (v i).im • J (e i))
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.add_apply, Complex.add_re, Complex.add_im, add_smul, add_smul]
        abel
      map_smul' := fun r v => by
        change (∑ i, (((r • v) i).re • e i + ((r • v) i).im • J (e i))) =
          r • ∑ i, ((v i).re • e i + (v i).im • J (e i))
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, smul_add,
          mul_smul, mul_smul] }
  have hT : ∀ v, T v = ∑ i, ((v i).re • e i + (v i).im • J (e i)) := fun _ => rfl
  have hom : ∀ v w, om (T v) (T w) = CZ.std v w := by
    intro v w
    have hleft : ∀ (i : Fin n), om (e i) (T w) = (w i).im := by
      intro i
      rw [hT, map_sum]
      simp only [map_add, _root_.map_smul, smul_eq_mul, h1, h2, mul_zero, zero_add, mul_ite,
        mul_one]
      rw [Finset.sum_ite_eq]
      simp
    have hright : ∀ (i : Fin n), om (J (e i)) (T w) = -(w i).re := by
      intro i
      rw [hT, map_sum]
      simp only [map_add, _root_.map_smul, smul_eq_mul, h1', h4, mul_zero, add_zero, mul_neg,
        mul_ite, mul_one, Finset.sum_neg_distrib]
      rw [Finset.sum_ite_eq']
      simp
    rw [hT v, map_sum, LinearMap.sum_apply, CZ.std]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, LinearMap.add_apply, _root_.map_smul om, _root_.map_smul om, LinearMap.smul_apply,
      LinearMap.smul_apply, hleft, hright, smul_eq_mul, smul_eq_mul]
    ring
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun v hv => ?_
    have h := hom v (fun i => Complex.I * v i)
    rw [hv, map_zero, LinearMap.zero_apply] at h
    have h' : ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) = 0 := by
      rw [h, CZ.std]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.I_mul_re, Complex.I_mul_im]
      ring
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      add_nonneg (sq_nonneg (v j).re) (sq_nonneg (v j).im)).mp h' i (Finset.mem_univ i)
    have hre : (v i).re = 0 := by
      nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    have him : (v i).im = 0 := by
      nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    exact Complex.ext hre him
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    refine h3.trans (Submodule.span_le.mpr ?_)
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨Pi.single i 1, ?_⟩
      rw [hT, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    · refine ⟨Pi.single i Complex.I, ?_⟩
      rw [hT, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
  exact ⟨n, LinearEquiv.ofBijective T ⟨hinj, hsurj⟩, hom⟩

end Frame

/-! ### The splitting of a nondegenerate symmetric form -/

theorem exists_splitting {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (h : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hs : ∀ v w, h v w = h w v) (hnd : ∀ v, (∀ w, h v w = 0) → v = 0)
    (k : ℕ) (hk : k = sSup {k | ∃ W : Submodule ℝ E, Module.finrank ℝ W = k ∧
      ∀ v ∈ W, v ≠ 0 → h v v < 0}) :
    ∃ N P : Submodule ℝ E, Module.finrank ℝ N = k ∧ N ⊔ P = ⊤ ∧
      Module.finrank ℝ N + Module.finrank ℝ P = Module.finrank ℝ E ∧
      (∀ v ∈ N, v ≠ 0 → h v v < 0) ∧ (∀ v ∈ P, v ≠ 0 → 0 < h v v) := by
  set S : Set ℕ := {k | ∃ W : Submodule ℝ E, Module.finrank ℝ W = k ∧
    ∀ v ∈ W, v ≠ 0 → h v v < 0} with hS
  have hbdd : BddAbove S := ⟨Module.finrank ℝ E, fun n ⟨W, hW, _⟩ => hW ▸ Submodule.finrank_le W⟩
  have hne : S.Nonempty := ⟨0, ⊥, finrank_bot ℝ E, fun v hv hv0 => absurd hv hv0⟩
  obtain ⟨N, hN, hneg⟩ : k ∈ S := hk ▸ Nat.sSup_mem hne hbdd
  set B : LinearMap.BilinForm ℝ E := h with hB
  have hrefl : B.IsRefl := fun x y hxy => by
    change h y x = 0
    rw [hs]
    exact hxy
  have hres : (B.restrict N).Nondegenerate := by
    intro x hx
    by_contra hx0
    have h1 : h (x : E) x = 0 := hx x
    have h2 := hneg x x.2 (fun h => hx0 (Subtype.ext h))
    linarith
  have hcompl := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hrefl hres
  set P := B.orthogonal N with hP
  have horth : ∀ n ∈ N, ∀ x ∈ P, h n x = 0 := fun n hn x hx => hx n hn
  have hnonneg : ∀ y ∈ P, 0 ≤ h y y := by
    intro y hy
    by_contra hlt
    rw [not_le] at hlt
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hlt
      exact lt_irrefl _ hlt
    have hyN : y ∉ N := by
      intro hyN
      have : y ∈ N ⊓ P := ⟨hyN, hy⟩
      rw [hcompl.inf_eq_bot] at this
      exact hy0 (by simpa using this)
    have hmem : k + 1 ∈ S := by
      refine ⟨N ⊔ Submodule.span ℝ {y}, ?_, ?_⟩
      · have hdisj : N ⊓ Submodule.span ℝ {y} = ⊥ := by
          rw [eq_bot_iff]
          rintro z ⟨hz, hzy⟩
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hzy
          rcases eq_or_ne a 0 with rfl | ha
          · simp
          · exact absurd ((N.smul_mem_iff ha).mp hz) hyN
        have h := Submodule.finrank_sup_add_finrank_inf_eq N (Submodule.span ℝ {y})
        rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hy0, hN] at h
        exact h
      · intro v hv hv0
        obtain ⟨n, hn, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
        have hny : h n y = 0 := horth n hn y hy
        have hyn : h y n = 0 := by rw [hs, hny]
        have hexp : h (n + a • y) (n + a • y) = h n n + a ^ 2 * h y y := by
          simp only [map_add, _root_.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, hny, hyn]
          ring
        rw [hexp]
        rcases eq_or_ne n 0 with rfl | hn0
        · have ha : a ≠ 0 := by
            rintro rfl
            simp at hv0
          have : 0 < a ^ 2 := by positivity
          simp only [map_zero, LinearMap.zero_apply, zero_add]
          exact mul_neg_of_pos_of_neg this hlt
        · have h1 := hneg n hn hn0
          have h2 : a ^ 2 * h y y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hlt.le
          linarith
    have := le_csSup hbdd hmem
    rw [← hk] at this
    omega
  refine ⟨N, P, hN, hcompl.sup_eq_top, Submodule.finrank_add_eq_of_isCompl hcompl, hneg, ?_⟩
  intro x hx hx0
  refine lt_of_le_of_ne (hnonneg x hx) fun hzero => hx0 (hnd x fun z => ?_)
  have hP0 : ∀ z ∈ P, h x z = 0 := by
    intro z hz
    by_contra hxz
    have hzz := hnonneg z hz
    have h1 : ∀ t : ℝ, 0 ≤ 2 * t * h x z + t ^ 2 * h z z := by
      intro t
      have h1 := hnonneg (x + t • z) (P.add_mem hx (P.smul_mem _ hz))
      have hexp : h (x + t • z) (x + t • z) = 2 * t * h x z + t ^ 2 * h z z := by
        have hxx : h x x = 0 := hzero.symm
        have hzx : h z x = h x z := hs z x
        simp only [map_add, _root_.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hxx, hzx]
        ring
      rwa [hexp] at h1
    have hsq : (h x z) ^ 2 ≤ 0 := by
      rcases eq_or_lt_of_le hzz with hc | hc
      · have := h1 (-(h x z))
        rw [← hc] at this
        nlinarith
      · have := h1 (-(h x z) / h z z)
        have e : 2 * (-(h x z) / h z z) * h x z + (-(h x z) / h z z) ^ 2 * h z z =
            -((h x z) ^ 2 / h z z) := by
          field_simp
          ring
        rw [e, Left.nonneg_neg_iff] at this
        have := mul_nonpos_of_nonpos_of_nonneg this hc.le
        rwa [div_mul_cancel₀ _ hc.ne'] at this
    exact hxz (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _)))
  have hz : z ∈ N ⊔ P := hcompl.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨n, hn, p, hp, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add, hP0 p hp, add_zero, hs]
  exact horth n hn x hx

/-! ### The exponential of the linearization -/

section Exp

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem eventually_exp_nondeg (A : F →L[ℝ] F) (hA : Function.Injective A) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v, NormedSpace.exp ℝ (s • A) v = v → s = 0 ∨ v = 0 := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  set e := (LinearEquiv.ofInjectiveEndo A.toLinearMap hA).toContinuousLinearEquiv with he
  have heA : ∀ v, e v = A v := fun _ => rfl
  set K := ‖(e.symm : F →L[ℝ] F)‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  have hbound : ∀ v, ‖v‖ ≤ K * ‖A v‖ := by
    intro v
    have := (e.symm : F →L[ℝ] F).le_opNorm (A v)
    rwa [← heA, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, heA] at this
  have hder : HasDerivAt (fun s : ℝ => NormedSpace.exp ℝ (s • A)) A 0 := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)
    rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have hc : (0 : ℝ) < (2 * (K + 1))⁻¹ := by positivity
  have h := (hasDerivAt_iff_isLittleO.mp hder).def hc
  filter_upwards [h] with s hs v hv
  rw [zero_smul, NormedSpace.exp_zero, sub_zero] at hs
  rcases eq_or_ne s 0 with h0 | h0
  · exact Or.inl h0
  right
  have h1 := (NormedSpace.exp ℝ (s • A) - 1 - s • A).le_opNorm v
  have h2 : (NormedSpace.exp ℝ (s • A) - 1 - s • A) v = -(s • A v) := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, hv, sub_self, zero_sub, ContinuousLinearMap.smul_apply]
  rw [h2, norm_neg, norm_smul] at h1
  have h3 : ‖s‖ * ‖A v‖ ≤ ‖s‖ * ((2 * (K + 1))⁻¹ * ‖v‖) := by
    refine h1.trans ((mul_le_mul_of_nonneg_right hs (norm_nonneg v)).trans (le_of_eq ?_))
    ring
  have h4 : ‖A v‖ ≤ (2 * (K + 1))⁻¹ * ‖v‖ := le_of_mul_le_mul_left h3 (norm_pos_iff.mpr h0)
  have h5 : K * ((2 * (K + 1))⁻¹ * ‖v‖) ≤ ‖v‖ / 2 := by
    rw [← mul_assoc, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    rw [mul_inv, ← mul_assoc, mul_comm K, mul_assoc]
    refine mul_le_of_le_one_right (by norm_num) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have h6 : ‖v‖ ≤ ‖v‖ / 2 :=
    (hbound v).trans ((mul_le_mul_of_nonneg_left h4 hK0).trans h5)
  exact norm_le_zero_iff.mp (by linarith)

/-- A differentiable one parameter group is the exponential of its generator. -/
theorem eq_exp_of_group (A : F →L[ℝ] F) (D : ℝ → F →L[ℝ] F) (h0 : D 0 = 1)
    (hg : ∀ s t, D (s + t) = (D s).comp (D t)) (hd : ∀ v, HasDerivAt (fun h => D h v) (A v) 0)
    (s : ℝ) : D s = NormedSpace.exp ℝ (s • A) := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  refine ContinuousLinearMap.ext fun v => ?_
  set w : ℝ → F := fun t => NormedSpace.exp ℝ ((-t) • A) (D t v) with hw
  have hwd : ∀ t, HasDerivAt w 0 t := by
    intro t
    have h1 : HasDerivAt (fun r => D r v) (A (D t v)) t := by
      have h2 : HasDerivAt (fun h => D h (D t v)) (A (D t v)) (t - t) := by
        rw [sub_self]
        exact hd _
      have h3 := h2.comp_sub_const t t
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      change D r v = D (r - t) (D t v)
      rw [← ContinuousLinearMap.comp_apply, ← hg, sub_add_cancel]
    have h4 : HasDerivAt (fun r : ℝ => NormedSpace.exp ℝ ((-r) • A))
        (-(NormedSpace.exp ℝ ((-t) • A) * A)) t := by
      have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (-t)).scomp t (hasDerivAt_neg t)
      rwa [neg_one_smul] at h
    have h5 := h4.clm_apply h1
    rwa [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply, neg_add_cancel] at h5
  have hconst : w s = w 0 := is_const_of_deriv_eq_zero (fun t => (hwd t).differentiableAt)
    (fun t => (hwd t).deriv) s 0
  have hw0 : w 0 = v := by
    change NormedSpace.exp ℝ ((-(0:ℝ)) • A) (D 0 v) = v
    rw [neg_zero, zero_smul, NormedSpace.exp_zero, h0]
    rfl
  have hinv : NormedSpace.exp ℝ (s • A) * NormedSpace.exp ℝ ((-s) • A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute, neg_smul, add_neg_cancel, NormedSpace.exp_zero]
    exact ((Commute.refl A).smul_left s).smul_right (-s)
  calc D s v = (NormedSpace.exp ℝ (s • A) * NormedSpace.exp ℝ ((-s) • A)) (D s v) := by
        rw [hinv]
        rfl
    _ = NormedSpace.exp ℝ (s • A) (w s) := rfl
    _ = NormedSpace.exp ℝ (s • A) v := by rw [hconst, hw0]

theorem hasDerivAt_exp_apply (A : F →L[ℝ] F) (x : F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ℝ (s • A) x) (A (NormedSpace.exp ℝ (t • A) x)) t := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).clm_apply (hasDerivAt_const t x)
  rwa [map_zero, add_zero, ContinuousLinearMap.mul_apply] at h

/-- The exponential of a skew endomorphism preserves the form. -/
theorem exp_preserves (om : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (A : F →L[ℝ] F)
    (h : ∀ x y, om (A x) y + om x (A y) = 0) (s : ℝ) (x y : F) :
    om (NormedSpace.exp ℝ (s • A) x) (NormedSpace.exp ℝ (s • A) y) = om x y := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  set Ω : F →L[ℝ] F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (F →L[ℝ] ℝ)).toLinearMap.comp om) with hΩ
  have hΩa : ∀ a b, Ω a b = om a b := fun _ _ => rfl
  set f : ℝ → ℝ := fun t => Ω (NormedSpace.exp ℝ (t • A) x) (NormedSpace.exp ℝ (t • A) y) with hf
  have hfd : ∀ t, HasDerivAt f 0 t := by
    intro t
    have h1 := (Ω.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_apply A x t)).clm_apply
      (hasDerivAt_exp_apply A y t)
    have h2 := h (NormedSpace.exp ℝ (t • A) x) (NormedSpace.exp ℝ (t • A) y)
    rw [← hΩa, ← hΩa] at h2
    simp only [Function.comp_apply] at h1
    rw [h2] at h1
    exact h1
  have hconst : f s = f 0 := is_const_of_deriv_eq_zero (fun t => (hfd t).differentiableAt)
    (fun t => (hfd t).deriv) s 0
  have h0 : f 0 = om x y := by
    change Ω (NormedSpace.exp ℝ ((0:ℝ) • A) x) (NormedSpace.exp ℝ ((0:ℝ) • A) y) = om x y
    rw [zero_smul, NormedSpace.exp_zero]
    rfl
  exact hconst.trans h0

/-- **The Conley–Zehnder index of the exponential path** of a small Hamiltonian
linearization is the number of negative directions of the Hessian. -/
theorem regularIndex_exp (om h : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (A : F →L[ℝ] F)
    (hsk : ∀ x y, om x y = -om y x) (hAh : ∀ u w, om (A u) w = h u w) (hs : ∀ v w, h v w = h w v)
    (ε : ℝ) (hε : 0 < ε)
    (hnd : ∀ s, 0 < s → s ≤ ε → ∀ v, NormedSpace.exp ℝ (s • A) v = v → v = 0)
    {n : ℕ} (T : CZ.V n ≃ₗ[ℝ] F) (hT : ∀ v w, om (T v) (T w) = CZ.std v w)
    (N P : Submodule ℝ F) (hsum : N ⊔ P = ⊤)
    (hdim : Module.finrank ℝ N + Module.finrank ℝ P = Module.finrank ℝ F)
    (hN : ∀ v ∈ N, v ≠ 0 → h v v < 0) (hP : ∀ v ∈ P, v ≠ 0 → 0 < h v v)
    (k : ℕ) (hk : Module.finrank ℝ N = k)
    (B : ℝ → CZ.Mat n) (hB : ∀ t v, B t v = T.symm (NormedSpace.exp ℝ ((t * ε) • A) (T v))) :
    CZ.index B (k : ℤ) := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  set S : F →L[ℝ] CZ.V n := LinearMap.toContinuousLinearMap T.symm.toLinearMap with hS
  have hSa : ∀ x, S x = T.symm x := fun _ => rfl
  have hder : ∀ v t, HasDerivAt (fun s => B s v)
      (T.symm (ε • A (NormedSpace.exp ℝ ((t * ε) • A) (T v)))) t := by
    intro v t
    have h1 := (hasDerivAt_exp_apply A (T v) (t * ε)).scomp t (hasDerivAt_mul_const ε)
    have h2 := S.hasFDerivAt.comp_hasDerivAt t h1
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s => hB s v)
  have hskew : ∀ x y, om (A x) y + om x (A y) = 0 := by
    intro x y
    rw [hsk x (A y), hAh, hAh, hs, add_neg_cancel]
  have hsymp : ∀ t v w, CZ.std (B t v) (B t w) = CZ.std v w := by
    intro t v w
    rw [← hT, ← hT, hB, hB, T.apply_symm_apply, T.apply_symm_apply,
      exp_preserves om A hskew]
  have hB0 : B 0 = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    rw [hB, zero_mul, zero_smul, NormedSpace.exp_zero]
    exact T.symm_apply_apply v
  have hno : ∀ t, 0 < t → t ≤ 1 → ¬ CZ.crossing B t := by
    rintro t ht ht1 ⟨v, hv0, hv⟩
    rw [hB] at hv
    have h1 : NormedSpace.exp ℝ ((t * ε) • A) (T v) = T v := by
      have := congrArg T hv
      rwa [T.apply_symm_apply] at this
    have h2 := hnd (t * ε) (mul_pos ht hε) (mul_le_of_le_one_left hε.le ht1) _ h1
    exact hv0 (T.injective (h2.trans (map_zero T).symm))
  have hreg : CZ.regularIndex B (k : ℤ) := by
    refine ⟨fun v => ?_, fun t _ => hsymp t, hB0, hno 1 one_pos le_rfl, ∅,
      fun _ => (Module.finrank ℝ N : ℤ) - Module.finrank ℝ P, ?_, ?_, by simp, ?_⟩
    · refine contDiff_one_iff_deriv.mpr ⟨fun t => (hder v t).differentiableAt, ?_⟩
      have hd : deriv (fun s => B s v) =
          fun t => S (ε • A (NormedSpace.exp ℝ ((t * ε) • A) (T v))) :=
        funext fun t => (hder v t).deriv
      rw [hd]
      have hc0 : Continuous fun s : ℝ => NormedSpace.exp ℝ (s • A) (T v) :=
        continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_apply A (T v) s).continuousAt
      have hc : Continuous fun t : ℝ => NormedSpace.exp ℝ ((t * ε) • A) (T v) :=
        hc0.comp (continuous_id.mul continuous_const)
      exact S.continuous.comp ((A.continuous.comp hc).const_smul ε)
    · intro t
      simp only [Finset.not_mem_empty, false_iff, not_and]
      intro ht
      exact hno t ht.1 ht.2.le
    · refine ⟨N.map T.symm.toLinearMap, P.map T.symm.toLinearMap, ?_, ?_, ?_, ?_⟩
      · rw [← Submodule.map_sup, hsum, Submodule.map_top, hB0, sub_self, LinearMap.ker_zero,
          LinearEquiv.range]
      · intro v hv hv0
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
        have hx0 : x ≠ 0 := by
          rintro rfl
          exact hv0 (map_zero _)
        rw [(hder _ 0).deriv, zero_mul, zero_smul, NormedSpace.exp_zero,
          ContinuousLinearMap.one_apply, ← hT]
        change 0 < om (T (T.symm x)) (T (T.symm (ε • A (T (T.symm x)))))
        rw [T.apply_symm_apply, T.apply_symm_apply, _root_.map_smul, smul_eq_mul, hsk, hAh]
        exact mul_pos hε (neg_pos.mpr (hN x hx hx0))
      · intro v hv hv0
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
        have hx0 : x ≠ 0 := by
          rintro rfl
          exact hv0 (map_zero _)
        rw [(hder _ 0).deriv, zero_mul, zero_smul, NormedSpace.exp_zero,
          ContinuousLinearMap.one_apply, ← hT]
        change om (T (T.symm x)) (T (T.symm (ε • A (T (T.symm x))))) < 0
        rw [T.apply_symm_apply, T.apply_symm_apply, _root_.map_smul, smul_eq_mul, hsk, hAh]
        exact mul_neg_of_pos_of_neg hε (neg_neg_of_pos (hP x hx hx0))
      · rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
    · have h2n : Module.finrank ℝ F = 2 * n := by
        rw [← T.finrank_eq, Module.finrank_pi_fintype]
        simp [Complex.finrank_real_complex, mul_comm]
      rw [Finset.sum_empty, mul_zero, add_zero]
      change _ = (Module.finrank ℝ N : ℤ) - (Module.finrank ℝ P : ℤ)
      have e1 : (Module.finrank ℝ N : ℤ) = k := by exact_mod_cast hk
      have e2 : (Module.finrank ℝ N : ℤ) + Module.finrank ℝ P = 2 * n := by
        exact_mod_cast hdim.trans h2n
      linarith
  refine ⟨fun _ => B, ?_, ?_, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, hreg⟩
  · intro v
    have hc : Continuous fun t => B t v :=
      continuous_iff_continuousAt.mpr fun t => (hder v t).continuousAt
    exact (hc.comp continuous_snd).continuousOn
  · intro _ _ t _
    exact hsymp t

end Exp

end ImplicitAtlas.Impl.Full.MC.SmallHamiltonianMorse
