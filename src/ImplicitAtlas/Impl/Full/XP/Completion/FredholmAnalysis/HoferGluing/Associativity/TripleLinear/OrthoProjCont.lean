import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.LocalConst
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner

/-!
# Continuous `L²`-orthogonal projection onto stabilized kernels along a triple-gluing family

Given a `TripleGluingFamily F` whose stabilized operator `stabilizedValue (F.path τ).val (F.M τ)`
is surjective at every `τ : Interval`, and assuming for each `τ` and `x : D.K`:
1. `(3 / 4 : ℝ) * tripleL2Norm D x ≤ gluedL2Norm (F.inner τ) (F.G τ x)`, and
2. `∃ z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap, gluedL2Norm (F.inner τ) (F.G τ x - z.val) ≤ (1 / 4 : ℝ) * tripleL2Norm D x`,

constructs the unique continuous family `Ψ : Interval → (D.K →L[ℝ] Aux D.n × F.W)` satisfying
`TripleOrthogonalProj F τ (Ψ τ)` and the uniform `1 / 2` `L²` lower bound at every `τ : Interval`.
-/

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open scoped Topology unitInterval

section InnerAlgebra

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
  {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
  {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
  (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)

/-- The combined `ℓ² ⊕ L²` bilinear form on `Aux D.n × F.W` at parameter `τ`. -/
def tripleGluedInner (τ : Interval) (u v : Aux D.n × F.W) : ℝ :=
  (stdAuxInnerProduct D.n).inner u.1 v.1 + F.inner τ u.2 v.2

theorem tripleGluedInner_symm (τ : Interval) (u v : Aux D.n × F.W) :
    tripleGluedInner F τ u v = tripleGluedInner F τ v u := by
  unfold tripleGluedInner
  rw [(stdAuxInnerProduct D.n).symm, F.inner_symm]

theorem tripleGluedInner_nonneg (τ : Interval) (u : Aux D.n × F.W) :
    0 ≤ tripleGluedInner F τ u u :=
  add_nonneg ((stdAuxInnerProduct D.n).nonneg u.1) (F.inner_nonneg τ u.2)

theorem tripleGluedInner_eq_zero_iff (τ : Interval) (u : Aux D.n × F.W) :
    tripleGluedInner F τ u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h1 := (stdAuxInnerProduct D.n).nonneg u.1
    have h2 := F.inner_nonneg τ u.2
    unfold tripleGluedInner at h
    have ha : (stdAuxInnerProduct D.n).inner u.1 u.1 = 0 := by linarith
    have hw : F.inner τ u.2 u.2 = 0 := by linarith
    exact Prod.ext (((stdAuxInnerProduct D.n).pos u.1).mp ha) ((F.inner_pos τ u.2).mp hw)
  · rintro rfl
    simp only [tripleGluedInner, Prod.fst_zero, Prod.snd_zero, map_zero, LinearMap.zero_apply,
      ContinuousLinearMap.zero_apply, add_zero]

theorem tripleGluedInner_self_eq_sq (τ : Interval) (u : Aux D.n × F.W) :
    tripleGluedInner F τ u u = (gluedL2Norm (F.inner τ) u) ^ 2 := by
  have h1 : (stdAuxInnerProduct D.n).inner u.1 u.1 = ∑ i : Fin D.n, (u.1 i) ^ 2 := by
    change (∑ i : Fin D.n, u.1 i * u.1 i) = ∑ i : Fin D.n, (u.1 i) ^ 2
    refine Finset.sum_congr rfl fun i _ => (sq (u.1 i)).symm
  unfold tripleGluedInner gluedL2Norm
  rw [h1, Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (F.inner_nonneg τ u.2))]

theorem gluedL2Norm_eq_sqrt (τ : Interval) (u : Aux D.n × F.W) :
    gluedL2Norm (F.inner τ) u = Real.sqrt (tripleGluedInner F τ u u) := by
  have hnn : 0 ≤ gluedL2Norm (F.inner τ) u := Real.sqrt_nonneg _
  rw [tripleGluedInner_self_eq_sq, Real.sqrt_sq hnn]

theorem tripleGluedInner_add_left (τ : Interval) (u₁ u₂ v : Aux D.n × F.W) :
    tripleGluedInner F τ (u₁ + u₂) v = tripleGluedInner F τ u₁ v + tripleGluedInner F τ u₂ v := by
  unfold tripleGluedInner
  simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
    ContinuousLinearMap.add_apply]
  ring

theorem tripleGluedInner_sub_left (τ : Interval) (u₁ u₂ v : Aux D.n × F.W) :
    tripleGluedInner F τ (u₁ - u₂) v = tripleGluedInner F τ u₁ v - tripleGluedInner F τ u₂ v := by
  unfold tripleGluedInner
  simp only [Prod.fst_sub, Prod.snd_sub, map_sub, LinearMap.sub_apply,
    ContinuousLinearMap.sub_apply]
  ring

theorem tripleGluedInner_add_right (τ : Interval) (u v₁ v₂ : Aux D.n × F.W) :
    tripleGluedInner F τ u (v₁ + v₂) = tripleGluedInner F τ u v₁ + tripleGluedInner F τ u v₂ := by
  rw [tripleGluedInner_symm, tripleGluedInner_add_left,
    tripleGluedInner_symm F τ v₁ u, tripleGluedInner_symm F τ v₂ u]

theorem tripleGluedInner_sub_right (τ : Interval) (u v₁ v₂ : Aux D.n × F.W) :
    tripleGluedInner F τ u (v₁ - v₂) = tripleGluedInner F τ u v₁ - tripleGluedInner F τ u v₂ := by
  rw [tripleGluedInner_symm, tripleGluedInner_sub_left,
    tripleGluedInner_symm F τ v₁ u, tripleGluedInner_symm F τ v₂ u]

theorem tripleGluedInner_smul_left (τ : Interval) (c : ℝ) (u v : Aux D.n × F.W) :
    tripleGluedInner F τ (c • u) v = c * tripleGluedInner F τ u v := by
  unfold tripleGluedInner
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem tripleGluedInner_smul_right (τ : Interval) (c : ℝ) (u v : Aux D.n × F.W) :
    tripleGluedInner F τ u (c • v) = c * tripleGluedInner F τ u v := by
  rw [tripleGluedInner_symm, tripleGluedInner_smul_left, tripleGluedInner_symm]

/-- Continuous linear functional `u ↦ tripleGluedInner F τ u v`. -/
def tripleGluedInnerCLM (τ : Interval) (v : Aux D.n × F.W) : (Aux D.n × F.W) →L[ℝ] ℝ :=
  ((∑ i : Fin D.n, (v.1 i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D.n => ℝ) i)).comp
      (ContinuousLinearMap.fst ℝ (Aux D.n) F.W)) +
    (F.inner τ v.2).comp (ContinuousLinearMap.snd ℝ (Aux D.n) F.W)

theorem tripleGluedInnerCLM_apply (τ : Interval) (v u : Aux D.n × F.W) :
    tripleGluedInnerCLM F τ v u = tripleGluedInner F τ u v := by
  simp only [tripleGluedInnerCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, tripleGluedInner]
  rw [F.inner_symm τ v.2 u.2]
  congr 1
  change (∑ i : Fin D.n, v.1 i * u.1 i) = ∑ i : Fin D.n, u.1 i * v.1 i
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem continuous_tripleGluedInnerCLM {X : Type*} [TopologicalSpace X]
    (τ : X → Interval) (hτ : Continuous τ)
    (v : X → Aux D.n × F.W) (hv : Continuous v) :
    Continuous (fun x => tripleGluedInnerCLM F (τ x) (v x)) := by
  unfold tripleGluedInnerCLM
  have h1 : Continuous (fun x : X =>
      ∑ i : Fin D.n, ((v x).1 i) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D.n => ℝ) i)) :=
    continuous_finset_sum Finset.univ fun i _ =>
      ((continuous_apply i).comp (continuous_fst.comp hv)).smul continuous_const
  have h2 : Continuous (fun x : X => F.inner (τ x) (v x).2) :=
    (F.continuous_inner.comp hτ).clm_apply (continuous_snd.comp hv)
  exact (h1.clm_comp continuous_const).add (h2.clm_comp continuous_const)

/-- Cauchy-Schwarz for `tripleGluedInner`. -/
theorem tripleGluedInner_sq_le (τ : Interval) (u v : Aux D.n × F.W) :
    (tripleGluedInner F τ u v) ^ 2 ≤
      tripleGluedInner F τ u u * tripleGluedInner F τ v v := by
  by_cases hv : tripleGluedInner F τ v v = 0
  · have hv0 : v = 0 := (tripleGluedInner_eq_zero_iff F τ v).mp hv
    subst hv0
    simp only [tripleGluedInner, Prod.fst_zero, Prod.snd_zero, map_zero, LinearMap.zero_apply,
      ContinuousLinearMap.zero_apply, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, le_refl]
  · have hvpos : 0 < tripleGluedInner F τ v v :=
      lt_of_le_of_ne (tripleGluedInner_nonneg F τ v) (Ne.symm hv)
    let t : ℝ := tripleGluedInner F τ u v / tripleGluedInner F τ v v
    have hnn : 0 ≤ tripleGluedInner F τ (u - t • v) (u - t • v) :=
      tripleGluedInner_nonneg F τ _
    have hexp : tripleGluedInner F τ (u - t • v) (u - t • v) =
        tripleGluedInner F τ u u - (tripleGluedInner F τ u v) ^ 2 / tripleGluedInner F τ v v := by
      rw [tripleGluedInner_sub_left, tripleGluedInner_sub_right, tripleGluedInner_sub_right,
        tripleGluedInner_smul_left, tripleGluedInner_smul_right, tripleGluedInner_smul_left,
        tripleGluedInner_smul_right, tripleGluedInner_symm F τ v u]
      dsimp only [t]
      field_simp [hv]
      ring
    rw [hexp] at hnn
    have hmul := mul_le_mul_of_nonneg_right (sub_nonneg.mp hnn) hvpos.le
    rw [div_mul_cancel₀ _ hv] at hmul
    exact hmul

/-- Triangle inequality for `gluedL2Norm (F.inner τ)`. -/
theorem gluedL2Norm_add_le (τ : Interval) (u v : Aux D.n × F.W) :
    gluedL2Norm (F.inner τ) (u + v) ≤ gluedL2Norm (F.inner τ) u + gluedL2Norm (F.inner τ) v := by
  rw [gluedL2Norm_eq_sqrt, gluedL2Norm_eq_sqrt, gluedL2Norm_eq_sqrt]
  have h1 := tripleGluedInner_nonneg F τ u
  have h2 := tripleGluedInner_nonneg F τ v
  have hcs : tripleGluedInner F τ u v ≤
      Real.sqrt (tripleGluedInner F τ u u) * Real.sqrt (tripleGluedInner F τ v v) := by
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le (tripleGluedInner_sq_le F τ u v)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [tripleGluedInner_add_left, tripleGluedInner_add_right, tripleGluedInner_add_right,
    tripleGluedInner_symm F τ v u, add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
  linarith

end InnerAlgebra

section ProjectionExistence

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
  {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
  {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
  (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)

structure KerWrap (K : Type) where
  val : K

instance {K : Type} [AddCommGroup K] : AddCommGroup (KerWrap K) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := congrArg KerWrap.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg KerWrap.mk (zero_add a.val)
  add_zero a := congrArg KerWrap.mk (add_zero a.val)
  neg_add_cancel a := congrArg KerWrap.mk (neg_add_cancel a.val)
  add_comm a b := congrArg KerWrap.mk (add_comm a.val b.val)
  sub_eq_add_neg a b := congrArg KerWrap.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a := congrArg KerWrap.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg KerWrap.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg KerWrap.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg KerWrap.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg KerWrap.mk (SubNegMonoid.zsmul_neg' n a.val)

instance {K : Type} [AddCommGroup K] [Module ℝ K] : Module ℝ (KerWrap K) where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg KerWrap.mk (one_smul ℝ x.val)
  mul_smul a b x := congrArg KerWrap.mk (mul_smul a b x.val)
  smul_zero a := congrArg KerWrap.mk (smul_zero a)
  smul_add a x y := congrArg KerWrap.mk (smul_add a x.val y.val)
  add_smul a b x := congrArg KerWrap.mk (add_smul a b x.val)
  zero_smul x := congrArg KerWrap.mk (zero_smul ℝ x.val)

def kerWrapEquiv (K : Type) [AddCommGroup K] [Module ℝ K] : KerWrap K ≃ₗ[ℝ] K where
  toFun := KerWrap.val
  invFun := KerWrap.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise existence of the continuous `L²`-orthogonal projection onto the stabilized kernel at `τ`. -/
theorem exists_orthoProjAt (τ : Interval) :
    ∃ P : (Aux D.n × F.W) →L[ℝ] (Aux D.n × F.W),
      (∀ v, P v ∈ LinearMap.ker (stabilizedValue (F.path τ).val (F.M τ).toLinearMap)) ∧
      (∀ v (z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap),
        tripleGluedInner F τ (v - P v) z.val = 0) := by
  let K := stabilizedKernel (F.path τ).val (F.M τ).toLinearMap
  haveI : FiniteDimensional ℝ K :=
    stabilized_finite (F.path τ).val (F.M τ).toLinearMap (F.path τ).property
  haveI : FiniteDimensional ℝ (KerWrap K) := (kerWrapEquiv K).symm.finiteDimensional
  let core : InnerProductSpace.Core ℝ (KerWrap K) :=
    { inner := fun x y => tripleGluedInner F τ x.val.val y.val.val
      conj_symm := fun x y => by
        simp only [starRingEnd_apply, star_trivial]
        exact tripleGluedInner_symm F τ y.val.val x.val.val
      nonneg_re := fun x => by
        simp only [RCLike.re_to_real]
        exact tripleGluedInner_nonneg F τ x.val.val
      definite := fun x hx => by
        have h0 : x.val.val = 0 := (tripleGluedInner_eq_zero_iff F τ x.val.val).mp hx
        cases x with
        | mk xv =>
          congr 1
          exact Subtype.ext h0
      add_left := fun x y z => tripleGluedInner_add_left F τ x.val.val y.val.val z.val.val
      smul_left := fun x y r => by
        simp only [starRingEnd_apply, star_trivial]
        exact tripleGluedInner_smul_left F τ r x.val.val y.val.val }
  letI : NormedAddCommGroup (KerWrap K) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (KerWrap K) := InnerProductSpace.ofCore core
  let b := stdOrthonormalBasis ℝ (KerWrap K)
  let P : (Aux D.n × F.W) →L[ℝ] (Aux D.n × F.W) :=
    ∑ j, (tripleGluedInnerCLM F τ (b j).val.val).smulRight (b j).val.val
  refine ⟨P, ?_, ?_⟩
  · intro v
    simp only [P, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b j).val.property
  · intro v z
    have hbasis : ∀ i, tripleGluedInner F τ (v - P v) (b i).val.val = 0 := by
      intro i
      rw [tripleGluedInner_sub_left]
      have hPv : tripleGluedInner F τ (P v) (b i).val.val =
          tripleGluedInner F τ v (b i).val.val := by
        rw [← tripleGluedInnerCLM_apply]
        simp only [P, ContinuousLinearMap.coe_sum', Finset.sum_apply,
          ContinuousLinearMap.smulRight_apply, map_sum, map_smul, smul_eq_mul]
        have horth : ∀ j, tripleGluedInnerCLM F τ (b i).val.val (b j).val.val =
            if j = i then 1 else 0 := by
          intro j
          rw [tripleGluedInnerCLM_apply]
          change @inner ℝ (KerWrap K) _ (b j) (b i) = if j = i then 1 else 0
          exact (orthonormal_iff_ite.mp b.orthonormal) j i
        simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, tripleGluedInnerCLM_apply]
      rw [hPv, sub_self]
    have hz : (⟨z⟩ : KerWrap K) = ∑ i, (b.repr ⟨z⟩ i) • b i := (b.sum_repr ⟨z⟩).symm
    have hzval : z.val = ∑ i, (b.repr ⟨z⟩ i) • (b i).val.val := by
      have h1 : z = ∑ i, (b.repr ⟨z⟩ i) • (b i).val := by
        simpa only [kerWrapEquiv, LinearEquiv.coe_symm_mk, map_sum, map_smul] using
          congrArg (kerWrapEquiv K) hz
      conv_lhs => rw [h1]
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [tripleGluedInner_symm, hzval, ← tripleGluedInnerCLM_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul, tripleGluedInnerCLM_apply, tripleGluedInner_symm, hbasis i, mul_zero]

/-- Uniqueness of the orthogonal projection vector onto `stabilizedKernel`. -/
theorem orthoProj_unique (τ : Interval) {v w₁ w₂ : Aux D.n × F.W}
    (hw₁ : w₁ ∈ LinearMap.ker (stabilizedValue (F.path τ).val (F.M τ).toLinearMap))
    (hw₂ : w₂ ∈ LinearMap.ker (stabilizedValue (F.path τ).val (F.M τ).toLinearMap))
    (ho₁ : ∀ z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap,
      tripleGluedInner F τ (v - w₁) z.val = 0)
    (ho₂ : ∀ z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap,
      tripleGluedInner F τ (v - w₂) z.val = 0) :
    w₁ = w₂ := by
  let z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap :=
    ⟨w₁ - w₂, Submodule.sub_mem _ hw₁ hw₂⟩
  have h0 : tripleGluedInner F τ (w₁ - w₂) (w₁ - w₂) = 0 := by
    have hsub : (v - w₂) - (v - w₁) = w₁ - w₂ := by abel
    calc tripleGluedInner F τ (w₁ - w₂) (w₁ - w₂)
        = tripleGluedInner F τ ((v - w₂) - (v - w₁)) z.val := by rw [hsub]
      _ = tripleGluedInner F τ (v - w₂) z.val - tripleGluedInner F τ (v - w₁) z.val :=
          tripleGluedInner_sub_left F τ (v - w₂) (v - w₁) z.val
      _ = 0 := by rw [ho₂ z, ho₁ z, sub_self]
  exact sub_eq_zero.mp ((tripleGluedInner_eq_zero_iff F τ (w₁ - w₂)).mp h0)

/-- Best-approximation property of orthogonal projection. -/
theorem orthoProj_dist_le (τ : Interval) {v w : Aux D.n × F.W}
    (hw : w ∈ LinearMap.ker (stabilizedValue (F.path τ).val (F.M τ).toLinearMap))
    (ho : ∀ z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap,
      tripleGluedInner F τ (v - w) z.val = 0)
    (z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap) :
    gluedL2Norm (F.inner τ) (v - w) ≤ gluedL2Norm (F.inner τ) (v - z.val) := by
  rw [gluedL2Norm_eq_sqrt, gluedL2Norm_eq_sqrt]
  refine Real.sqrt_le_sqrt ?_
  let d : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap :=
    ⟨w - z.val, Submodule.sub_mem _ hw z.property⟩
  have hsplit : v - z.val = (v - w) + d.val := by
    change v - z.val = (v - w) + (w - z.val)
    abel
  rw [hsplit, tripleGluedInner_add_left, tripleGluedInner_add_right, tripleGluedInner_add_right,
    tripleGluedInner_symm F τ d.val (v - w), ho d]
  linarith [tripleGluedInner_nonneg F τ d.val]

end ProjectionExistence

section ContinuityAndAssembly

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
  {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
  {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
  (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)

private theorem augmented_eq_add_triple (τ : Interval) :
    augmented (F.path τ).val (F.M τ).toLinearMap =
      (F.M τ).comp (ContinuousLinearMap.fst ℝ (Aux D.n) F.W) +
        (F.path τ).val.comp (ContinuousLinearMap.snd ℝ (Aux D.n) F.W) :=
  ContinuousLinearMap.ext fun _ => rfl

private theorem continuous_augmented_triple :
    Continuous (fun τ : Interval => augmented (F.path τ).val (F.M τ).toLinearMap) := by
  have h : (fun τ : Interval => augmented (F.path τ).val (F.M τ).toLinearMap) =
      fun τ => (F.M τ).comp (ContinuousLinearMap.fst ℝ (Aux D.n) F.W) +
        (F.path τ).val.comp (ContinuousLinearMap.snd ℝ (Aux D.n) F.W) :=
    funext fun τ => augmented_eq_add_triple F τ
  rw [h]
  exact (F.continuous_M.clm_comp continuous_const).add
    ((continuous_subtype_val.comp F.path.continuous).clm_comp continuous_const)

private theorem operatorIndex_path_const (τ : Interval) :
    operatorIndex (F.path 0).val = operatorIndex (F.path τ).val := by
  let B : Set.Icc (0 : ℝ) 1 → F.W →L[ℝ] F.Y := fun t =>
    (F.path ⟨t.1 * τ.1, mul_nonneg t.2.1 τ.2.1,
      mul_le_one₀ t.2.2 τ.2.1 τ.2.2⟩).val
  have hBcont : Continuous B := by
    have hmul : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        (⟨t.1 * τ.1, mul_nonneg t.2.1 τ.2.1,
          mul_le_one₀ t.2.2 τ.2.1 τ.2.2⟩ : Set.Icc (0 : ℝ) 1)) :=
      Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
    exact (continuous_subtype_val.comp F.path.continuous).comp hmul
  have hBfred : ∀ t, fredholmCondition (B t) := fun t => (F.path _).property
  have h := operatorIndex_eq_of_continuous_family hBcont hBfred
  have h0 : B ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = (F.path 0).val := by
    dsimp only [B]
    congr 2
    ext
    simp only [zero_mul, Set.Icc.coe_zero]
  have h1 : B ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = (F.path τ).val := by
    dsimp only [B]
    congr 2
    ext
    simp only [one_mul]
  rw [h0, h1] at h
  exact h

private theorem finrank_stabilizedKernel_eq
    (hsurj : ∀ τ : Interval,
      Function.Surjective (stabilizedValue (F.path τ).val (F.M τ).toLinearMap))
    (τ : Interval) :
    Module.finrank ℝ D.K =
      Module.finrank ℝ (stabilizedKernel (F.path τ).val (F.M τ).toLinearMap) := by
  have h0 : Module.finrank ℝ D.K =
      Module.finrank ℝ (stabilizedKernel (F.path 0).val (F.M 0).toLinearMap) :=
    F.leftIteratedEquiv.finrank_eq
  have hd0 := stabilized_dimension (F.path 0).val (F.M 0).toLinearMap (F.path 0).property (hsurj 0)
  have hdτ := stabilized_dimension (F.path τ).val (F.M τ).toLinearMap (F.path τ).property (hsurj τ)
  have hind := operatorIndex_path_const F τ
  have hcast : (Module.finrank ℝ (stabilizedKernel (F.path 0).val (F.M 0).toLinearMap) : ℤ) =
      (Module.finrank ℝ (stabilizedKernel (F.path τ).val (F.M τ).toLinearMap) : ℤ) := by
    rw [hd0, hdτ, hind]
  exact h0.trans (Int.ofNat.inj hcast)

/-- Positive definiteness of a Gram matrix built from a basis of `stabilizedKernel`. -/
private theorem gram_det_ne_zero {d : ℕ} (τ : Interval)
    (v : Fin d → Aux D.n × F.W)
    (hv_li : LinearIndependent ℝ v) :
    (Matrix.of (fun i j : Fin d => tripleGluedInner F τ (v i) (v j))).det ≠ 0 := by
  intro hdet
  let M : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of (fun i j => tripleGluedInner F τ (v i) (v j))
  obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let u : Aux D.n × F.W := ∑ j : Fin d, c j • v j
  have hu_zero : tripleGluedInner F τ u u = 0 := by
    have h1 : ∀ i : Fin d, tripleGluedInner F τ (v i) u = 0 := by
      intro i
      rw [← tripleGluedInnerCLM_apply, tripleGluedInnerCLM_apply, tripleGluedInner_symm]
      rw [← tripleGluedInnerCLM_apply]
      simp only [u, map_sum, map_smul, smul_eq_mul, tripleGluedInnerCLM_apply]
      have hi := congrFun hc_zero i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, Matrix.of_apply] at hi
      calc ∑ j : Fin d, c j * tripleGluedInner F τ (v j) (v i)
          = ∑ j : Fin d, tripleGluedInner F τ (v i) (v j) * c j :=
            Finset.sum_congr rfl fun j _ => by rw [tripleGluedInner_symm, mul_comm]
        _ = 0 := hi
    rw [← tripleGluedInnerCLM_apply]
    simp only [u, map_sum, map_smul, smul_eq_mul, tripleGluedInnerCLM_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h1 i, mul_zero]
  have hu : ∑ j : Fin d, c j • v j = 0 := (tripleGluedInner_eq_zero_iff F τ u).mp hu_zero
  have hc0 : ∀ j : Fin d, c j = 0 := Fintype.linearIndependent_iff.mp hv_li c hu
  exact hc_ne (funext hc0)

/-- Gram matrix formula for the orthogonal projection onto a finite-dimensional kernel with basis `v`. -/
private theorem orthoProj_eq_gram_sum {d : ℕ} (τ : Interval)
    (v : Fin d → stabilizedKernel (F.path τ).val (F.M τ).toLinearMap)
    (hv_basis : LinearIndependent ℝ (fun i => (v i).val))
    (hv_span : ∀ z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap,
      ∃ c : Fin d → ℝ, z.val = ∑ i, c i • (v i).val)
    (w : Aux D.n × F.W)
    (P : (Aux D.n × F.W) →L[ℝ] (Aux D.n × F.W))
    (hP_mem : P w ∈ LinearMap.ker (stabilizedValue (F.path τ).val (F.M τ).toLinearMap))
    (hP_ortho : ∀ z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap,
      tripleGluedInner F τ (w - P w) z.val = 0) :
    let G : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of (fun i j => tripleGluedInner F τ (v i).val (v j).val)
    P w = ∑ i : Fin d, (∑ j : Fin d, G⁻¹ i j * tripleGluedInner F τ w (v j).val) • (v i).val := by
  intro G
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr (gram_det_ne_zero F τ (fun i => (v i).val) hv_basis)
  let q : Aux D.n × F.W :=
    ∑ i : Fin d, (∑ j : Fin d, G⁻¹ i j * tripleGluedInner F τ w (v j).val) • (v i).val
  have hq_mem : q ∈ LinearMap.ker (stabilizedValue (F.path τ).val (F.M τ).toLinearMap) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v i).property
  have hq_ortho : ∀ z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap,
      tripleGluedInner F τ (w - q) z.val = 0 := by
    have hq_basis : ∀ l : Fin d, tripleGluedInner F τ (w - q) (v l).val = 0 := by
      intro l
      rw [tripleGluedInner_sub_left]
      have hql : tripleGluedInner F τ q (v l).val = tripleGluedInner F τ w (v l).val := by
        rw [← tripleGluedInnerCLM_apply]
        simp only [q, map_sum, map_smul, smul_eq_mul, tripleGluedInnerCLM_apply]
        have hswap :
            (∑ i : Fin d, (∑ j : Fin d, G⁻¹ i j * tripleGluedInner F τ w (v j).val) *
              tripleGluedInner F τ (v i).val (v l).val) =
            ∑ j : Fin d, (∑ i : Fin d, tripleGluedInner F τ (v l).val (v i).val * G⁻¹ i j) *
              tripleGluedInner F τ w (v j).val := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [tripleGluedInner_symm F τ (v l).val (v i).val]
          ring
        rw [hswap]
        have hmul : ∀ j : Fin d,
            (∑ i : Fin d, tripleGluedInner F τ (v l).val (v i).val * G⁻¹ i j) =
              if l = j then 1 else 0 := by
          intro j
          have hGinv : (G * G⁻¹) l j = (1 : Matrix (Fin d) (Fin d) ℝ) l j := by
            rw [Matrix.mul_nonsing_inv G hdet]
          simpa only [Matrix.mul_apply, G, Matrix.of_apply, Matrix.one_apply] using hGinv
        simp only [hmul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hql, sub_self]
    intro z
    obtain ⟨c, hc⟩ := hv_span z
    rw [tripleGluedInner_symm, hc, ← tripleGluedInnerCLM_apply, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul, smul_eq_mul, tripleGluedInnerCLM_apply, tripleGluedInner_symm, hq_basis l,
      mul_zero]
  exact orthoProj_unique F τ hP_mem hq_mem hP_ortho hq_ortho

/-- Bilinear `ContinuousLinearMap` version of `tripleGluedInner F τ`. -/
def tripleGluedInnerBilin (τ : Interval) : (Aux D.n × F.W) →L[ℝ] (Aux D.n × F.W) →L[ℝ] ℝ :=
  (∑ i : Fin D.n,
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D.n => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Aux D.n) F.W)).smulRight
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D.n => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Aux D.n) F.W))) +
    ((ContinuousLinearMap.compL ℝ (Aux D.n × F.W) F.W ℝ).flip
      (ContinuousLinearMap.snd ℝ (Aux D.n) F.W)).comp
      ((F.inner τ).comp (ContinuousLinearMap.snd ℝ (Aux D.n) F.W))

theorem tripleGluedInnerBilin_apply (τ : Interval) (u v : Aux D.n × F.W) :
    tripleGluedInnerBilin F τ u v = tripleGluedInner F τ u v := by
  simp only [tripleGluedInnerBilin, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, smul_eq_mul,
    tripleGluedInner]
  rfl

private theorem continuous_const_add_normed {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] (c : E) {f : X → E} (hf : Continuous f) :
    Continuous (fun x => c + f x) :=
  continuous_const.add hf

theorem continuous_tripleGluedInnerBilin :
    Continuous (tripleGluedInnerBilin F) := by
  unfold tripleGluedInnerBilin
  refine continuous_const_add_normed
    (E := (Aux D.n × F.W) →L[ℝ] (Aux D.n × F.W) →L[ℝ] ℝ) _ ?_
  have h1 : Continuous (fun τ : Interval =>
      (F.inner τ).comp (ContinuousLinearMap.snd ℝ (Aux D.n) F.W)) :=
    F.continuous_inner.clm_comp continuous_const
  exact continuous_const.clm_comp h1

/-- Abstract continuity of the Gram-formula orthogonal projection at `τ₀` over generic Banach spaces. -/
private theorem continuousAt_orthoProj_abstract
    {E Y K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (A : Interval → E →L[ℝ] Y) (hA_cont : Continuous A)
    (Gmap : Interval → K →L[ℝ] E) (hGmap_cont : Continuous Gmap)
    (inn : Interval → E →L[ℝ] E →L[ℝ] ℝ) (hinn_cont : Continuous inn)
    (hinn_symm : ∀ τ u v, inn τ u v = inn τ v u)
    (hinn_nonneg : ∀ τ u, 0 ≤ inn τ u u)
    (hinn_pos : ∀ τ u, inn τ u u = 0 ↔ u = 0)
    (P : ∀ τ : Interval, E →L[ℝ] E)
    (hP_mem : ∀ τ v, A τ (P τ v) = 0)
    (hP_ortho : ∀ τ v z, A τ z = 0 → inn τ (v - P τ v) z = 0)
    (τ₀ : Interval)
    (hfin₀ : FiniteDimensional ℝ (operatorKernel (A τ₀)))
    (Q₀ : Y →L[ℝ] E) (hQ₀ : SplitBy (A τ₀) Q₀) :
    ContinuousAt (fun τ : Interval => (P τ).comp (Gmap τ)) τ₀ := by
  haveI : FiniteDimensional ℝ (operatorKernel (A τ₀)) := hfin₀
  haveI : Module.Free ℝ (operatorKernel (A τ₀)) := Module.Free.of_divisionRing ℝ _
  have hcan₀ : CanCorrect (A τ₀) Q₀ := hQ₀.canCorrect
  let U : Set Interval := {τ : Interval | CanCorrect (A τ) Q₀}
  have hU_open : IsOpen U :=
    (isOpen_canCorrect (W := E) (Y := Y)).preimage (hA_cont.prod_mk continuous_const)
  have hτ₀U : τ₀ ∈ U := hcan₀
  let d : ℕ := Module.finrank ℝ (operatorKernel (A τ₀))
  let b₀ : Basis (Fin d) ℝ (operatorKernel (A τ₀)) := Module.finBasis ℝ (operatorKernel (A τ₀))
  let v : Fin d → Interval → E := fun i τ => project (A τ) (correct (A τ) Q₀) (b₀ i).val
  have hv_cont : ∀ i : Fin d, ContinuousOn (v i) U := fun i =>
    ((continuousOn_project (W := E) (Y := Y)).comp
      (hA_cont.prod_mk continuous_const).continuousOn (fun _ hτ => hτ)).clm_apply continuousOn_const
  let G : Interval → Matrix (Fin d) (Fin d) ℝ := fun τ =>
    Matrix.of fun i j => inn τ (v i τ) (v j τ)
  have hG_entry_cont : ∀ i j : Fin d, ContinuousOn (fun τ => G τ i j) U := fun i j =>
    ((hinn_cont.continuousOn.clm_apply (hv_cont i)).clm_apply (hv_cont j))
  have hG_cont : ContinuousOn G U :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hG_entry_cont i j
  have hv_ker : ∀ τ ∈ U, ∀ i : Fin d, A τ (v i τ) = 0 := fun τ hτ i =>
    hτ.split.project_mem (b₀ i).val
  have hv_basis : ∀ τ (hτ : τ ∈ U),
      LinearIndependent ℝ (fun i => v i τ) ∧
      ∀ z : E, A τ z = 0 → ∃ c : Fin d → ℝ, z = ∑ i, c i • v i τ := by
    intro τ hτ
    let e : operatorKernel (A τ₀) ≃ₗ[ℝ] operatorKernel (A τ) := kernelChange hcan₀ hτ
    let hbτ : Basis (Fin d) ℝ (operatorKernel (A τ)) := b₀.map e
    have hv_eq : ∀ i, (hbτ i).val = v i τ := fun i => by
      simp only [hbτ, Basis.map_apply, e, kernelChange, FamilyDet.compare, v]
      rfl
    refine ⟨?_, ?_⟩
    · have hli := LinearIndependent.map' hbτ.linearIndependent (Submodule.subtype _)
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
      have hfun : ((Submodule.subtype (LinearMap.ker (A τ).toLinearMap)) ∘ hbτ) = fun i => v i τ :=
        funext hv_eq
      rwa [hfun] at hli
    · intro z hz
      let z' : operatorKernel (A τ) := ⟨z, hz⟩
      refine ⟨fun i => hbτ.repr z' i, ?_⟩
      have hval := congrArg Subtype.val (hbτ.sum_repr z')
      simp only [Submodule.coe_sum, SetLike.val_smul, hv_eq] at hval
      exact hval.symm
  have hG_det_ne : ∀ τ ∈ U, (G τ).det ≠ 0 := by
    intro τ hτ hdet
    obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let u : E := ∑ j : Fin d, c j • v j τ
    have hu_zero : inn τ u u = 0 := by
      have h1 : ∀ i : Fin d, inn τ (v i τ) u = 0 := by
        intro i
        simp only [u, map_sum, map_smul, smul_eq_mul]
        have hi := congrFun hc_zero i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, G, Matrix.of_apply] at hi
        calc ∑ j : Fin d, c j * inn τ (v i τ) (v j τ)
            = ∑ j : Fin d, inn τ (v i τ) (v j τ) * c j :=
              Finset.sum_congr rfl fun j _ => mul_comm _ _
          _ = 0 := hi
      have h2 : inn τ u u = ∑ i : Fin d, c i * inn τ (v i τ) u := by
        change inn τ (∑ i : Fin d, c i • v i τ) u = _
        simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [h2]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [h1 i, mul_zero]
    have hu : ∑ j : Fin d, c j • v j τ = 0 := (hinn_pos τ u).mp hu_zero
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp (hv_basis τ hτ).1 c hu))
  have hG_inv_entry_cont : ∀ i j : Fin d, ContinuousOn (fun τ => (G τ)⁻¹ i j) U := by
    intro i j
    have hdet_cont : ContinuousOn (fun τ => (G τ).det) U := by
      have hdet_eq : (fun τ => (G τ).det) = fun τ =>
          ∑ π : Equiv.Perm (Fin d), (Equiv.Perm.sign π : ℝ) * ∏ a : Fin d, G τ (π a) a := by
        funext τ; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun π _ => by rw [Units.smul_def, zsmul_eq_mul]
      rw [hdet_eq]
      exact continuousOn_finset_sum _ fun π _ =>
        continuousOn_const.mul (continuousOn_finset_prod _ fun a _ => hG_entry_cont (π a) a)
    have hadj_cont : ContinuousOn (fun τ => (G τ).adjugate i j) U := by
      have hadj_eq : (fun τ => (G τ).adjugate i j) = fun τ =>
          ∑ π : Equiv.Perm (Fin d), (Equiv.Perm.sign π : ℝ) *
            ∏ b : Fin d, if π b = j then (if b = i then 1 else 0) else G τ (π b) b := by
        funext τ
        rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
        congr 1
        refine Finset.prod_congr rfl fun b _ => ?_
        by_cases hbj : π b = j
        · simp only [hbj, ↓reduceIte, Matrix.updateRow_self, Pi.single_apply]
        · simp only [hbj, ↓reduceIte, Matrix.updateRow_ne hbj]
      rw [hadj_eq]
      refine continuousOn_finset_sum _ fun π _ =>
        continuousOn_const.mul (continuousOn_finset_prod _ fun b _ => ?_)
      by_cases hbj : π b = j
      · simp only [hbj, ↓reduceIte]; exact continuousOn_const
      · simp only [hbj, ↓reduceIte]; exact hG_entry_cont (π b) b
    refine ((hdet_cont.inv₀ hG_det_ne).mul hadj_cont).congr fun τ _ => ?_
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  let Ψloc : Interval → (K →L[ℝ] E) := fun τ =>
    ∑ i : Fin d, ∑ j : Fin d,
      (((G τ)⁻¹ i j) • ((inn τ (v j τ)).comp (Gmap τ))).smulRight (v i τ)
  have hΨloc_cont : ContinuousOn Ψloc U := by
    refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
    have hclm : ContinuousOn (fun τ => (inn τ (v j τ)).comp (Gmap τ)) U :=
      (hinn_cont.continuousOn.clm_apply (hv_cont j)).clm_comp hGmap_cont.continuousOn
    have hsm : ContinuousOn (fun τ =>
        ((G τ)⁻¹ i j) • ((inn τ (v j τ)).comp (Gmap τ))) U :=
      (hG_inv_entry_cont i j).smul hclm
    have hsr : Continuous (fun p : (K →L[ℝ] ℝ) × E => p.1.smulRight p.2) :=
      (ContinuousLinearMap.smulRightL ℝ K E).continuous₂
    exact hsr.comp_continuousOn (hsm.prod (hv_cont i))
  have heq : ∀ τ ∈ U, (P τ).comp (Gmap τ) = Ψloc τ := by
    intro τ hτ
    have hdet : IsUnit (G τ).det := isUnit_iff_ne_zero.mpr (hG_det_ne τ hτ)
    ext x
    let w : E := Gmap τ x
    let q : E := Ψloc τ x
    have hq_eq : q = ∑ i : Fin d, (∑ j : Fin d, (G τ)⁻¹ i j * inn τ w (v j τ)) • v i τ := by
      simp only [q, Ψloc, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hinn_symm τ (v j τ) w]
    have hq_mem : A τ q = 0 := by
      rw [hq_eq, map_sum]
      refine Finset.sum_eq_zero fun i _ => by rw [map_smul, hv_ker τ hτ i, smul_zero]
    have hq_ortho : ∀ z : E, A τ z = 0 → inn τ (w - q) z = 0 := by
      have hq_basis : ∀ l : Fin d, inn τ (w - q) (v l τ) = 0 := by
        intro l
        rw [map_sub, ContinuousLinearMap.sub_apply]
        have hql : inn τ q (v l τ) = inn τ w (v l τ) := by
          rw [hq_eq]
          simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
          have hswap :
              (∑ i : Fin d, (∑ j : Fin d, (G τ)⁻¹ i j * inn τ w (v j τ)) * inn τ (v i τ) (v l τ)) =
              ∑ j : Fin d, (∑ i : Fin d, inn τ (v l τ) (v i τ) * (G τ)⁻¹ i j) * inn τ w (v j τ) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            rw [hinn_symm τ (v l τ) (v i τ)]; ring
          rw [hswap]
          have hmul : ∀ j : Fin d, (∑ i : Fin d, inn τ (v l τ) (v i τ) * (G τ)⁻¹ i j) =
              if l = j then 1 else 0 := fun j => by
            have hGinv : (G τ * (G τ)⁻¹) l j = (1 : Matrix (Fin d) (Fin d) ℝ) l j := by
              rw [Matrix.mul_nonsing_inv (G τ) hdet]
            simpa only [Matrix.mul_apply, G, Matrix.of_apply, Matrix.one_apply] using hGinv
          simp only [hmul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
        rw [hql, sub_self]
      intro z hz
      obtain ⟨c, rfl⟩ := (hv_basis τ hτ).2 z hz
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_eq_zero fun l _ => by rw [hq_basis l, mul_zero]
    have hdiff_ker : A τ (P τ w - q) = 0 := by rw [map_sub, hP_mem τ w, hq_mem, sub_self]
    have hdiff_zero : inn τ (P τ w - q) (P τ w - q) = 0 := by
      have hsub : (w - q) - (w - P τ w) = P τ w - q := by abel
      calc inn τ (P τ w - q) (P τ w - q)
          = inn τ ((w - q) - (w - P τ w)) (P τ w - q) := by rw [hsub]
        _ = inn τ (w - q) (P τ w - q) - inn τ (w - P τ w) (P τ w - q) := by
            rw [map_sub (inn τ), ContinuousLinearMap.sub_apply]
        _ = 0 := by rw [hq_ortho _ hdiff_ker, hP_ortho τ w _ hdiff_ker, sub_self]
    exact sub_eq_zero.mp ((hinn_pos τ (P τ w - q)).mp hdiff_zero)
  refine (hΨloc_cont.continuousAt (hU_open.mem_nhds hτ₀U)).congr ?_
  filter_upwards [hU_open.mem_nhds hτ₀U] with τ hτ
  exact (heq τ hτ).symm

/-- Continuity of the Gram-formula map `τ ↦ (x ↦ P_τ (F.G τ x))` on an open neighborhood of `τ₀`. -/
theorem continuousAt_orthoProj
    (hsurj : ∀ τ : Interval,
      Function.Surjective (stabilizedValue (F.path τ).val (F.M τ).toLinearMap))
    (P : Interval → (Aux D.n × F.W) →L[ℝ] (Aux D.n × F.W))
    (hP_mem : ∀ τ v, P τ v ∈ LinearMap.ker (stabilizedValue (F.path τ).val (F.M τ).toLinearMap))
    (hP_ortho : ∀ τ v (z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap),
      tripleGluedInner F τ (v - P τ v) z.val = 0)
    (τ₀ : Interval) :
    ContinuousAt (fun τ : Interval => (P τ).comp (F.G τ)) τ₀ := by
  obtain ⟨Q₀, hQ₀⟩ := exists_right_inverse (F.path τ₀).val (F.path τ₀).property
    (F.M τ₀).toLinearMap (hsurj τ₀)
  exact continuousAt_orthoProj_abstract
    (fun τ => augmented (F.path τ).val (F.M τ).toLinearMap)
    (continuous_augmented_triple F)
    F.G F.continuous_G
    (tripleGluedInnerBilin F) (continuous_tripleGluedInnerBilin F)
    (fun τ u v => by rw [tripleGluedInnerBilin_apply, tripleGluedInnerBilin_apply]; exact tripleGluedInner_symm F τ u v)
    (fun τ u => by rw [tripleGluedInnerBilin_apply]; exact tripleGluedInner_nonneg F τ u)
    (fun τ u => by rw [tripleGluedInnerBilin_apply]; exact tripleGluedInner_eq_zero_iff F τ u)
    P (fun _ v => hP_mem _ v)
    (fun τ v z hz => by rw [tripleGluedInnerBilin_apply]; exact hP_ortho τ v ⟨z, hz⟩)
    τ₀
    (finiteDimensional_ker_augmented (F.path τ₀).val (F.path τ₀).property (F.M τ₀).toLinearMap)
    Q₀ hQ₀

/-- `tripleL2Norm D x = 0 ↔ x = 0`. -/
theorem tripleL2Norm_eq_zero_iff (x : D.K) : tripleL2Norm D x = 0 ↔ x = 0 := by
  have hsq_nn : ∀ {p' q' : FloerEnd T} (m : FloerModelledDatum T p' q' k δ) (n : ℕ)
      (z : Aux n × m.W), 0 ≤ stabilizedL2NormSq m n z := by
    intro p' q' m n z
    unfold stabilizedL2NormSq floerL2NormSq
    have hl2 : 0 ≤ ∫ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1},
        m.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m.stage.map y)
          (Classical.choose (m.src.isRealization.exists_rep z.2) y)
          (Classical.choose (m.src.isRealization.exists_rep z.2) y) := by
      have h := l2Inner_nonneg m ⟨z.2, Submodule.mem_top⟩
      exact h
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2
  have hsq_zero : ∀ {p' q' : FloerEnd T} (m : FloerModelledDatum T p' q' k δ) (n : ℕ)
      (z : Aux n × m.W), stabilizedL2NormSq m n z = 0 ↔ z = 0 := by
    intro p' q' m n z
    constructor
    · intro h
      unfold stabilizedL2NormSq at h
      have h1 : 0 ≤ ∑ i : Fin n, (z.1 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ floerL2NormSq m z.2 := l2Inner_nonneg m ⟨z.2, Submodule.mem_top⟩
      have ha0 : ∑ i : Fin n, (z.1 i) ^ 2 = 0 := by linarith
      have hw0 : floerL2NormSq m z.2 = 0 := by linarith
      have ha : z.1 = 0 := by
        funext i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z.1 j))).mp ha0
          i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi
      have hw : z.2 = 0 := by
        have hpos : (⟨z.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ m.W)) = 0 :=
          (l2Inner_pos m ⟨z.2, Submodule.mem_top⟩).mp hw0
        exact congrArg Subtype.val hpos
      exact Prod.ext ha hw
    · rintro rfl
      unfold stabilizedL2NormSq
      have hw0 : floerL2NormSq m (0 : m.W) = 0 :=
        (l2Inner_pos m (0 : (⊤ : Submodule ℝ m.W))).mpr rfl
      simp only [Prod.fst_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero, Prod.snd_zero, hw0, add_zero]
  constructor
  · intro h
    unfold tripleL2Norm at h
    have hnn1 := hsq_nn D.m₁ D.C₁.n x.1.1
    have hnn2 := hsq_nn D.m₂ D.C₂.n x.2.1.1
    have hnn3 := hsq_nn D.m₃ D.C₃.n x.2.2.1
    have hsum0 : stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 +
        stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 +
        stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1 = 0 :=
      (Real.sqrt_eq_zero (by linarith)).mp h
    have h1 : x.1.1 = 0 := (hsq_zero D.m₁ D.C₁.n x.1.1).mp (by linarith)
    have h2 : x.2.1.1 = 0 := (hsq_zero D.m₂ D.C₂.n x.2.1.1).mp (by linarith)
    have h3 : x.2.2.1 = 0 := (hsq_zero D.m₃ D.C₃.n x.2.2.1).mp (by linarith)
    exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
  · rintro rfl
    unfold tripleL2Norm
    have h1 := (hsq_zero D.m₁ D.C₁.n 0).mpr rfl
    have h2 := (hsq_zero D.m₂ D.C₂.n 0).mpr rfl
    have h3 := (hsq_zero D.m₃ D.C₃.n 0).mpr rfl
    change Real.sqrt (stabilizedL2NormSq D.m₁ D.C₁.n 0 +
      stabilizedL2NormSq D.m₂ D.C₂.n 0 + stabilizedL2NormSq D.m₃ D.C₃.n 0) = 0
    rw [h1, h2, h3, add_zero, add_zero, Real.sqrt_zero]

/-- Assembly of the continuous orthogonal projection `Ψ` from surjectivity, the `3 / 4` preglued
lower bound, and the `1 / 4` kernel approximation bound. -/
theorem exists_continuous_tripleOrthoProj
    (hsurj : ∀ τ : Interval,
      Function.Surjective (stabilizedValue (F.path τ).val (F.M τ).toLinearMap))
    (hlower : ∀ (τ : Interval) (x : D.K),
      (3 / 4 : ℝ) * tripleL2Norm D x ≤ gluedL2Norm (F.inner τ) (F.G τ x))
    (happrox : ∀ (τ : Interval) (x : D.K),
      ∃ z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap,
        gluedL2Norm (F.inner τ) (F.G τ x - z.val) ≤ (1 / 4 : ℝ) * tripleL2Norm D x) :
    ∃ Ψ : Interval → (D.K →L[ℝ] Aux D.n × F.W),
      Continuous Ψ ∧
      (∀ τ : Interval, TripleOrthogonalProj F τ (Ψ τ)) ∧
      (∀ (τ : Interval) (x : D.K),
        (1 / 2 : ℝ) * tripleL2Norm D x ≤ gluedL2Norm (F.inner τ) (Ψ τ x)) := by
  choose P hP_mem hP_ortho using fun τ => exists_orthoProjAt F τ
  let Ψ : Interval → (D.K →L[ℝ] Aux D.n × F.W) := fun τ => (P τ).comp (F.G τ)
  have hΨ_cont : Continuous Ψ :=
    continuous_iff_continuousAt.mpr fun τ₀ => continuousAt_orthoProj F hsurj P hP_mem hP_ortho τ₀
  have hΨ_lower : ∀ (τ : Interval) (x : D.K),
      (1 / 2 : ℝ) * tripleL2Norm D x ≤ gluedL2Norm (F.inner τ) (Ψ τ x) := by
    intro τ x
    obtain ⟨z, hz⟩ := happrox τ x
    have hdist : gluedL2Norm (F.inner τ) (F.G τ x - Ψ τ x) ≤ (1 / 4 : ℝ) * tripleL2Norm D x :=
      (orthoProj_dist_le F τ (hP_mem τ (F.G τ x)) (hP_ortho τ (F.G τ x)) z).trans hz
    have htri : gluedL2Norm (F.inner τ) (F.G τ x) ≤
        gluedL2Norm (F.inner τ) (Ψ τ x) + gluedL2Norm (F.inner τ) (F.G τ x - Ψ τ x) := by
      have hadd : F.G τ x = Ψ τ x + (F.G τ x - Ψ τ x) := by abel
      conv_lhs => rw [hadd]
      exact gluedL2Norm_add_le F τ (Ψ τ x) (F.G τ x - Ψ τ x)
    linarith [hlower τ x]
  refine ⟨Ψ, hΨ_cont, fun τ => ?_, hΨ_lower⟩
  have hmem : ∀ x : D.K,
      Ψ τ x ∈ LinearMap.ker (stabilizedValue (F.path τ).val (F.M τ).toLinearMap) :=
    fun x => hP_mem τ (F.G τ x)
  have hortho : ∀ (x : D.K) (z : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap),
      (stdAuxInnerProduct D.n).inner ((F.G τ x).1 - (Ψ τ x).1) z.1.1 +
        F.inner τ ((F.G τ x).2 - (Ψ τ x).2) z.1.2 = 0 :=
    fun x z => hP_ortho τ (F.G τ x) z
  have hbij : Function.Bijective
      (fun x : D.K => (⟨Ψ τ x, hmem x⟩ : stabilizedKernel (F.path τ).val (F.M τ).toLinearMap)) := by
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op D.C₁.L) :=
      stabilized_finite D.m₁.op D.C₁.L D.m₁.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op D.C₂.L) :=
      stabilized_finite D.m₂.op D.C₂.L D.m₂.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op D.C₃.L) :=
      stabilized_finite D.m₃.op D.C₃.L D.m₃.fredholm
    haveI : FiniteDimensional ℝ D.K := inferInstance
    haveI : FiniteDimensional ℝ (stabilizedKernel (F.path τ).val (F.M τ).toLinearMap) :=
      stabilized_finite (F.path τ).val (F.M τ).toLinearMap (F.path τ).property
    let f : D.K →ₗ[ℝ] stabilizedKernel (F.path τ).val (F.M τ).toLinearMap :=
      (Ψ τ).toLinearMap.codRestrict _ hmem
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hΨ0 : Ψ τ x = 0 := congrArg Subtype.val hx
      have hnorm0 : gluedL2Norm (F.inner τ) (Ψ τ x) = 0 := by
        rw [hΨ0, gluedL2Norm_eq_sqrt, (tripleGluedInner_eq_zero_iff F τ 0).mpr rfl, Real.sqrt_zero]
      have hle := hΨ_lower τ x
      rw [hnorm0] at hle
      have hnn : 0 ≤ tripleL2Norm D x := Real.sqrt_nonneg _
      have ht0 : tripleL2Norm D x = 0 := by linarith
      exact (tripleL2Norm_eq_zero_iff (D := D) x).mp ht0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_stabilizedKernel_eq F hsurj τ)).mp hinj⟩
  exact ⟨hmem, hortho, hbij⟩

end ContinuityAndAssembly

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

end
