import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps

/-!
# Glued compactly supported stabilization and `L²`-orthogonal projection

Proves `FloerGluingLinearStab` (`XT3_FA2_HOFER_GLUE_LINEAR_STAB`, Pardon §C.13.5, (C.13.21)):
for any matching pair `(m₁, m₂)` of modelled Floer data, tube `A`, compactly supported
stabilizations `(C₁, C₂)`, and auxiliary inner product `I`, at all sufficiently long necks `L`
and for any pregluing diagram `d` with `d.L2Sub = ⊤`, there exist:
1. the canonical auxiliary equivalence `e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)`
   given by `Fin.addCases`,
2. a glued compactly supported stabilization `L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y`
   representing the cutoff-glued basis forms, and
3. the `L²`-orthogonal projection `proj` onto the finite-dimensional stabilized kernel
   `stabilizedKernel d.glued.op L₃` with respect to `gluedL2Inner d hL2 I`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.Stab

open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ENNReal ContDiff Topology Manifold

/-! ### 1. Auxiliary space identification -/

/-- Canonical linear equivalence `Aux n₁ × Aux n₂ ≃ₗ[ℝ] Aux (n₁ + n₂)` given by `Fin.addCases`. -/
def auxAddEquiv (n₁ n₂ : ℕ) : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂) where
  toFun p i := Fin.addCases p.1 p.2 i
  invFun a := (fun i => a (Fin.castAdd n₂ i), fun j => a (Fin.natAdd n₁ j))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv a := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_add' p q := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_smul' c p := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

/-! ### 2. `L²`-orthogonal projection onto the finite-dimensional stabilized kernel -/

section L2Projection

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

private structure KerInner (K : Type) where
  val : K

private instance {K : Type} [AddCommGroup K] : AddCommGroup (KerInner K) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := congrArg KerInner.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg KerInner.mk (zero_add a.val)
  add_zero a := congrArg KerInner.mk (add_zero a.val)
  neg_add_cancel a := congrArg KerInner.mk (neg_add_cancel a.val)
  add_comm a b := congrArg KerInner.mk (add_comm a.val b.val)
  sub_eq_add_neg a b := congrArg KerInner.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a := congrArg KerInner.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg KerInner.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg KerInner.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg KerInner.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg KerInner.mk (SubNegMonoid.zsmul_neg' n a.val)

private instance {K : Type} [AddCommGroup K] [Module ℝ K] : Module ℝ (KerInner K) where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg KerInner.mk (one_smul ℝ x.val)
  mul_smul c₁ c₂ x := congrArg KerInner.mk (mul_smul c₁ c₂ x.val)
  smul_zero c := congrArg KerInner.mk (smul_zero c)
  smul_add c x y := congrArg KerInner.mk (smul_add c x.val y.val)
  add_smul c₁ c₂ x := congrArg KerInner.mk (add_smul c₁ c₂ x.val)
  zero_smul x := congrArg KerInner.mk (zero_smul ℝ x.val)

private def kerInnerEquiv (K : Type) [AddCommGroup K] [Module ℝ K] : K ≃ₗ[ℝ] KerInner K where
  toFun x := ⟨x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma gluedL2Inner_symm (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u v = gluedL2Inner d hL2 I v u := by
  unfold gluedL2Inner
  rw [I.symm, d.inner_symm]

private lemma gluedL2Inner_add_left (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u₁ u₂ v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I (u₁ + u₂) v =
      gluedL2Inner d hL2 I u₁ v + gluedL2Inner d hL2 I u₂ v := by
  have hsum : (⟨(u₁ + u₂).2, hL2.symm ▸ Submodule.mem_top⟩ : d.L2Sub) =
      ⟨u₁.2, hL2.symm ▸ Submodule.mem_top⟩ + ⟨u₂.2, hL2.symm ▸ Submodule.mem_top⟩ := by
    ext; rfl
  simp only [gluedL2Inner, Prod.fst_add, map_add, LinearMap.add_apply, hsum]
  ring

private lemma gluedL2Inner_smul_left (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (c : ℝ) (u v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I (c • u) v = c * gluedL2Inner d hL2 I u v := by
  have hsm : (⟨(c • u).2, hL2.symm ▸ Submodule.mem_top⟩ : d.L2Sub) =
      c • ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩ := by
    ext; rfl
  simp only [gluedL2Inner, Prod.smul_fst, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul, hsm]
  ring

private lemma gluedL2Inner_sub_left (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u₁ u₂ v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I (u₁ - u₂) v =
      gluedL2Inner d hL2 I u₁ v - gluedL2Inner d hL2 I u₂ v := by
  rw [sub_eq_add_neg, gluedL2Inner_add_left, ← neg_one_smul ℝ u₂, gluedL2Inner_smul_left]
  ring

private lemma gluedL2Inner_nonneg (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u : Aux n × d.glued.W) :
    0 ≤ gluedL2Inner d hL2 I u u :=
  add_nonneg (I.nonneg u.1) (d.inner_nonneg _)

private lemma gluedL2Inner_pos (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h1 : 0 ≤ I.inner u.1 u.1 := I.nonneg u.1
    have h2 : 0 ≤ d.inner ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩
        ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩ := d.inner_nonneg _
    have hu1 : I.inner u.1 u.1 = 0 := by
      unfold gluedL2Inner at h; linarith
    have hu2 : d.inner ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩
        ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩ = 0 := by
      unfold gluedL2Inner at h; linarith
    have e1 : u.1 = 0 := (I.pos u.1).mp hu1
    have e2 : (⟨u.2, hL2.symm ▸ Submodule.mem_top⟩ : d.L2Sub) = 0 := (d.inner_pos _).mp hu2
    exact Prod.ext e1 (congrArg Subtype.val e2)
  · rintro rfl
    have h1 : I.inner 0 0 = 0 := (I.pos 0).mpr rfl
    have h2 : d.inner ⟨0, hL2.symm ▸ Submodule.mem_top⟩
        ⟨0, hL2.symm ▸ Submodule.mem_top⟩ = 0 :=
      (d.inner_pos ⟨0, hL2.symm ▸ Submodule.mem_top⟩).mpr (Subtype.ext rfl)
    simp [gluedL2Inner, h1, h2]

private def gluedL2Linear (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (w : Aux n × d.glued.W) : (Aux n × d.glued.W) →ₗ[ℝ] ℝ where
  toFun v := gluedL2Inner d hL2 I v w
  map_add' u₁ u₂ := gluedL2Inner_add_left d hL2 I u₁ u₂ w
  map_smul' c u := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact gluedL2Inner_smul_left d hL2 I c u w

/-- Existence of the `L²`-orthogonal projection onto the finite-dimensional stabilized kernel. -/
private theorem exists_gluedL2Proj (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (L₃ : Aux n →ₗ[ℝ] d.glued.Y) :
    ∃ proj : Aux n × d.glued.W →ₗ[ℝ] Aux n × d.glued.W,
      (∀ v, proj v ∈ LinearMap.ker (augmented d.glued.op L₃).toLinearMap) ∧
      (∀ v (z : stabilizedKernel d.glued.op L₃), gluedL2Inner d hL2 I (v - proj v) z.val = 0) := by
  let K := stabilizedKernel d.glued.op L₃
  haveI : FiniteDimensional ℝ K := stabilized_finite d.glued.op L₃ d.glued.fredholm
  haveI : FiniteDimensional ℝ (KerInner K) := (kerInnerEquiv K).finiteDimensional
  let core : InnerProductSpace.Core ℝ (KerInner K) :=
    { inner := fun x y => gluedL2Inner d hL2 I x.val.val y.val.val
      conj_symm := fun x y => by
        simp only [starRingEnd_apply, star_trivial]
        exact gluedL2Inner_symm d hL2 I y.val.val x.val.val
      nonneg_re := fun x => by
        simp only [RCLike.re_to_real]
        exact gluedL2Inner_nonneg d hL2 I x.val.val
      definite := fun x hx => by
        have h0 : x.val.val = 0 := (gluedL2Inner_pos d hL2 I x.val.val).mp hx
        cases x with
        | mk xv =>
          congr 1
          exact Subtype.ext h0
      add_left := fun x y z => gluedL2Inner_add_left d hL2 I x.val.val y.val.val z.val.val
      smul_left := fun x y r => by
        simp only [starRingEnd_apply, star_trivial]
        exact gluedL2Inner_smul_left d hL2 I r x.val.val y.val.val }
  letI : NormedAddCommGroup (KerInner K) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (KerInner K) := InnerProductSpace.ofCore core
  let b := stdOrthonormalBasis ℝ (KerInner K)
  let proj : Aux n × d.glued.W →ₗ[ℝ] Aux n × d.glued.W :=
    ∑ j, (gluedL2Linear d hL2 I (b j).val.val).smulRight (b j).val.val
  refine ⟨proj, ?_, ?_⟩
  · intro v
    simp only [proj, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smulRight_apply]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b j).val.property
  · intro v z
    have hbasis : ∀ i, gluedL2Inner d hL2 I (v - proj v) (b i).val.val = 0 := by
      intro i
      rw [gluedL2Inner_sub_left]
      have hproj : gluedL2Inner d hL2 I (proj v) (b i).val.val =
          gluedL2Inner d hL2 I v (b i).val.val := by
        have hlin : gluedL2Inner d hL2 I (proj v) (b i).val.val =
            gluedL2Linear d hL2 I (b i).val.val (proj v) := rfl
        rw [hlin]
        simp only [proj, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smulRight_apply,
          map_sum, _root_.map_smul, smul_eq_mul]
        have horth : ∀ j, gluedL2Linear d hL2 I (b i).val.val (b j).val.val =
            if j = i then 1 else 0 := by
          intro j
          change @inner ℝ (KerInner K) _ (b j) (b i) = if j = i then 1 else 0
          exact (orthonormal_iff_ite.mp b.orthonormal) j i
        simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        rfl
      rw [hproj, sub_self]
    have hz : (⟨z⟩ : KerInner K) = ∑ i, (b.repr ⟨z⟩ i) • b i := (b.sum_repr ⟨z⟩).symm
    have hzval : z.val = ∑ i, (b.repr ⟨z⟩ i) • (b i).val.val := by
      have h1 : z = ∑ i, (b.repr ⟨z⟩ i) • (b i).val := by
        simpa [kerInnerEquiv] using congrArg (kerInnerEquiv K).symm hz
      conv_lhs => rw [h1]
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [gluedL2Inner_symm, hzval]
    have hsum : gluedL2Inner d hL2 I (∑ i, (b.repr ⟨z⟩ i) • (b i).val.val) (v - proj v) =
        gluedL2Linear d hL2 I (v - proj v) (∑ i, (b.repr ⟨z⟩ i) • (b i).val.val) := rfl
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [_root_.map_smul, smul_eq_mul]
    change (b.repr ⟨z⟩ i) * gluedL2Inner d hL2 I (b i).val.val (v - proj v) = 0
    rw [gluedL2Inner_symm, hbasis i, mul_zero]

end L2Projection

/-! ### 3. Translation invariance of chart Sobolev spaces -/

section TranslateSobolev

private lemma chartWeakDerivWord_ae_zero (U : Set PlaneCoord) :
    ∀ (w : List PlaneCoord) {f : PlaneCoord → ℝ},
      f =ᵐ[volume.restrict U] 0 → chartWeakDerivWord U w f (fun _ => 0)
  | [], _, h => h
  | _ :: w, _, h => ⟨fun _ => 0, chartWeakDerivWord_ae_zero U w h,
      locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ => by simp⟩

private lemma locallyIntegrableOn_translate {U : Set PlaneCoord} (c : PlaneCoord)
    {f : PlaneCoord → ℝ} (hf : LocallyIntegrableOn f ((· + c) '' U) volume) :
    LocallyIntegrableOn (fun y => f (y + c)) U volume := by
  intro x hx
  have hxc : x + c ∈ (· + c) '' U := ⟨x, hx, rfl⟩
  obtain ⟨t, ht, hint⟩ := hf (x + c) hxc
  refine ⟨(· + c) ⁻¹' t, ?_, ?_⟩
  · have hcont : ContinuousWithinAt (· + c) U x := (continuous_add_right c).continuousWithinAt
    have hmaps : MapsTo (· + c) U ((· + c) '' U) := mapsTo_image (· + c) U
    exact hcont.tendsto_nhdsWithin hmaps ht
  · exact (measurePreserving_add_right volume c).integrableOn_comp_preimage
      (measurableEmbedding_addRight c) |>.mpr hint

private lemma isChartTestFunction_sub {U : Set PlaneCoord} (c : PlaneCoord)
    {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction U φ) :
    IsChartTestFunction ((· + c) '' U) (fun x => φ (x - c)) := by
  refine ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
  · exact hφ.2.1.comp_homeomorph (Homeomorph.subRight c)
  · intro x hx
    have hsupp : Function.support (fun z => φ (z - c)) =
        (Homeomorph.subRight c) ⁻¹' Function.support φ := rfl
    have htsupp : tsupport (fun z => φ (z - c)) =
        (Homeomorph.subRight c) ⁻¹' tsupport φ := by
      simp only [tsupport, hsupp, (Homeomorph.subRight c).preimage_closure]
    rw [htsupp] at hx
    exact ⟨x - c, hφ.2.2 hx, sub_add_cancel x c⟩

private lemma fderiv_sub_right (c : PlaneCoord) (φ : PlaneCoord → ℝ) (y : PlaneCoord) :
    fderiv ℝ (fun x => φ (x - c)) (y + c) = fderiv ℝ φ y := by
  by_cases hd : DifferentiableAt ℝ φ y
  · have hsub : HasFDerivAt (fun x : PlaneCoord => x - c)
        (ContinuousLinearMap.id ℝ PlaneCoord) (y + c) :=
      (hasFDerivAt_id (𝕜 := ℝ) (y + c)).sub_const c
    have hd' : HasFDerivAt φ (fderiv ℝ φ y) ((fun x : PlaneCoord => x - c) (y + c)) := by
      simpa only [add_sub_cancel_right] using hd.hasFDerivAt
    have hcomp : HasFDerivAt (fun x => φ (x - c))
        ((fderiv ℝ φ y).comp (ContinuousLinearMap.id ℝ PlaneCoord)) (y + c) :=
      hd'.comp (y + c) hsub
    simpa only [ContinuousLinearMap.comp_id] using hcomp.fderiv
  · have hnd : ¬ DifferentiableAt ℝ (fun x => φ (x - c)) (y + c) := by
      intro h
      apply hd
      have hadd : DifferentiableAt ℝ (fun z : PlaneCoord => z + c) y :=
        ((hasFDerivAt_id (𝕜 := ℝ) y).add_const c).differentiableAt
      have h2 : DifferentiableAt ℝ ((fun x => φ (x - c)) ∘ (fun z => z + c)) y :=
        h.comp y hadd
      have heq : ((fun x => φ (x - c)) ∘ (fun z => z + c)) = φ := by
        funext z; simp [Function.comp]
      rwa [heq] at h2
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]

private lemma map_restrict_add_right (U : Set PlaneCoord) (c : PlaneCoord) :
    Measure.map (· + c) (volume.restrict U) = volume.restrict ((· + c) '' U) := by
  ext s hs
  rw [Measure.map_apply (measurable_add_const c) hs,
    Measure.restrict_apply (measurable_add_const c hs),
    Measure.restrict_apply hs, ← measure_preimage_add_right volume c (s ∩ (· + c) '' U)]
  congr 1
  ext y
  simp

private lemma chartWeakDeriv_translate {U : Set PlaneCoord} (c v : PlaneCoord)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv ((· + c) '' U) v f g) :
    chartWeakDeriv U v (fun y => f (y + c)) (fun y => g (y + c)) := by
  refine ⟨locallyIntegrableOn_translate c h.1, locallyIntegrableOn_translate c h.2.1, ?_⟩
  intro φ hφ
  let ψ : PlaneCoord → ℝ := fun x => φ (x - c)
  have hψ : IsChartTestFunction ((· + c) '' U) ψ := isChartTestFunction_sub c hφ
  have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) c
  have hemb := measurableEmbedding_addRight c
  have hpre : (· + c) ⁻¹' ((· + c) '' U) = U := by
    ext y; simp
  have hL : (∫ y in U, f (y + c) * (fderiv ℝ φ y) v) =
      ∫ x in (· + c) '' U, f x * (fderiv ℝ ψ x) v := by
    rw [← hmp.setIntegral_preimage_emb hemb (fun x => f x * (fderiv ℝ ψ x) v) ((· + c) '' U), hpre]
    congr 1
    funext y
    simp only [ψ, fderiv_sub_right]
  have hR : (∫ y in U, g (y + c) * φ y) = ∫ x in (· + c) '' U, g x * ψ x := by
    rw [← hmp.setIntegral_preimage_emb hemb (fun x => g x * ψ x) ((· + c) '' U), hpre]
    congr 1
    funext y
    simp only [ψ, add_sub_cancel_right]
  rw [hL, hR]
  exact h.2.2 ψ hψ

private lemma chartWeakDerivWord_translate {U : Set PlaneCoord} (c : PlaneCoord) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord ((· + c) '' U) w f g →
      chartWeakDerivWord U w (fun y => f (y + c)) (fun y => g (y + c))
  | [], f, g, h => by
    have hemb := measurableEmbedding_addRight c
    have hmap := map_restrict_add_right U c
    have h1 : ∀ᵐ x ∂(Measure.map (· + c) (volume.restrict U)), f x = g x := by
      rw [hmap]; exact h
    exact ae_of_ae_map hemb.measurable.aemeasurable h1
  | v :: w, f, g, ⟨hmid, hw, hv⟩ =>
    ⟨fun y => hmid (y + c), chartWeakDerivWord_translate c w hw, chartWeakDeriv_translate c v hv⟩

private lemma isChartSobolev_translate {U : Set PlaneCoord} (c : PlaneCoord) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev ((· + c) '' U) m 2 f) :
    IsChartSobolev U m 2 (fun y => f (y + c)) := by
  obtain ⟨G, hG⟩ := hf
  refine ⟨fun ab y => G ab (y + c), fun ab hab => ?_⟩
  refine ⟨chartWeakDerivWord_translate c (chartDirectionWord ab) (hG ab hab).1, ?_⟩
  have hemb := measurableEmbedding_addRight c
  have hmap := map_restrict_add_right U c
  have hmpU : MeasurePreserving (· + c) (volume.restrict U) (volume.restrict ((· + c) '' U)) :=
    ⟨hemb.measurable, hmap⟩
  exact (hG ab hab).2.comp_measurePreserving hmpU

private lemma isChartSobolev_zero_scalar (U : Set PlaneCoord) (m : ℕ) :
    IsChartSobolev U m 2 (fun _ : PlaneCoord => (0 : ℝ)) :=
  ⟨fun _ _ => 0, fun ab _ => ⟨chartWeakDerivWord_ae_zero U (chartDirectionWord ab) EventuallyEq.rfl,
    Memℒp.zero⟩⟩

end TranslateSobolev

/-! ### 4. Shifted compactly supported forms belong to the glued target carrier -/

section ShiftedForms

private lemma tubeExpr_periodic_of_periodic {x : FloerOperatorDatum} (b : Bool)
    (B : FloerTube (floerOrbitAt x.raw.p x.raw.q b)) (f : FloerAlong x.raw)
    (hf : Function.Periodic f (planeDir 0)) :
    Function.Periodic (x.raw.tubeExpr b B f) (planeDir 0) := by
  haveI := x.raw.target.σ.manifold
  intro y
  have key : ∀ (t t' : FloerTime) (q q' : x.raw.target.M) (v v' : x.raw.target.E),
      t = t' → q = q' → v = v' →
      (mfderiv x.raw.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t) q v : Fin B.n → ℝ) =
        mfderiv x.raw.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t') q' v' := by
    rintro t _ q _ v _ rfl rfl rfl
    rfl
  have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
    show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
    simp [planeDir]
  have ec : (((y + planeDir 0) 0 : ℝ) : FloerTime) = ((y 0 : ℝ) : FloerTime) := by
    rw [e0]
    exact AddCircle.coe_add_period 1 (y 0)
  have href : reflectAt b (y + planeDir 0) = reflectAt b y + planeDir 0 := by
    cases b with
    | true => rfl
    | false =>
      have e1 : (y + planeDir 0) 1 = y 1 := by
        show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1
        simp [planeDir]
      simp only [reflectAt, Bool.false_eq_true, if_false, e1]
      abel
  exact key _ _ _ _ _ _ ec (outward_periodic x.raw.map b y) (by rw [href]; exact hf _)

private lemma isFloerTail_of_eq_zero_on {n m : ℕ} {δ R : ℝ} {q : PlaneCoord → Fin n → ℝ}
    (hq : ∀ y ∈ endStrip R, q y = 0) :
    IsFloerTail m δ R q := by
  refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
  · refine chartWeakDerivWord_ae_zero (endStrip R) (chartDirectionWord ab) ?_
    filter_upwards [ae_restrict_mem (Seminorm.isOpen_endStrip' R).measurableSet] with y hy
    simp [hq y hy]
  · simp [floerTailJetPow]

private lemma isLocalSobolev_congr {X : FloerCylinderInput} {m : ℕ} {f g : FloerAlong X}
    (hfg : AEEqOnPlane f g) (hf : X.IsLocalSobolev m f) : X.IsLocalSobolev m g := by
  intro P i
  refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
    m 2 ⟨by norm_num, by norm_num⟩ (fun y => P.expr f y i) (fun y => P.expr g y i) ?_ (hf P i)).1
  filter_upwards [ae_restrict_of_ae hfg] with y hy
  simp only [FloerPatch.expr, hy]

private lemma isFloerTail_of_compact_local {x : FloerOperatorDatum}
    (c : FloerNormChoice x.raw) (f : FloerAlong x.raw)
    (hper : IsPeriodicAE f)
    (hloc : x.raw.IsLocalSobolev (x.raw.k - 1) f)
    (R : ℝ) (hsupp : ∀ y : PlaneCoord, R ≤ |y 1| → f y = 0)
    (b : Bool) :
    IsFloerTail (x.raw.k - 1) x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f) := by
  set g : FloerAlong x.raw := fun y => f (y + (-⌊y 0⌋ : ℤ) • planeDir 0) with hg
  have hgf : ∀ᵐ y : PlaneCoord, g y = f y := by
    have h : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (y + n • planeDir 0) = f y :=
      ae_all_iff.2 fun n => Bound.Compact.Core.Shift.periodicAE_zsmul hper n
    filter_upwards [h] with y hy
    exact hy _
  have hgp : Function.Periodic g (planeDir 0) := by
    intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
      show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
      simp [planeDir]
    show f (y + planeDir 0 + (-⌊(y + planeDir 0) 0⌋ : ℤ) • planeDir 0) =
      f (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
    rw [e0, Int.floor_add_one]
    congr 1
    rw [neg_add, add_zsmul, neg_one_zsmul]
    abel
  have hg_loc : x.raw.IsLocalSobolev (x.raw.k - 1) g :=
    isLocalSobolev_congr (hgf.mono fun _ h => h.symm) hloc
  have hg_supp : ∀ y : PlaneCoord, R ≤ |y 1| → g y = 0 := by
    intro y hy
    refine hsupp (y + (-⌊y 0⌋ : ℤ) • planeDir 0) ?_
    have e1 : (y + (-⌊y 0⌋ : ℤ) • planeDir 0) 1 = y 1 := by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      show y 1 + ((-⌊y 0⌋ : ℤ) : ℝ) * (planeDir 0 : PlaneCoord) 1 = y 1
      simp [planeDir]
    rwa [e1]
  have hRfar : IsFloerTail (x.raw.k - 1) x.raw.δ (max c.cut (max R 0 + 1))
      (x.raw.tubeExpr b (c.tube b) g) := by
    refine isFloerTail_of_eq_zero_on fun y hy => ?_
    have hy1 : R ≤ |reflectAt b y 1| := by
      have h1 : R < y 1 := by
        have hgt : max c.cut (max R 0 + 1) < y 1 := hy
        have hle : R ≤ max R 0 := le_max_left R 0
        have hle2 : max R 0 + 1 ≤ max c.cut (max R 0 + 1) := le_max_right _ _
        linarith
      cases b with
      | true =>
        change R ≤ |y 1|
        exact le_trans h1.le (le_abs_self _)
      | false =>
        have e1 : reflectAt false y 1 = -(y 1) := by
          simp [reflectAt, planeDir]; ring
        rw [e1, abs_neg]
        exact le_trans h1.le (le_abs_self _)
    simp only [FloerCylinderInput.tubeExpr, hg_supp _ hy1, map_zero]
  obtain ⟨M', hM', hin⟩ := inward c b
  have hk4 : 4 ≤ x.raw.k - 1 := by
    have hk6 : 6 ≤ x.raw.k := x.raw.small.1
    omega
  have hg_tail : IsFloerTail (x.raw.k - 1) x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) g) :=
    tail_glue x.raw.small.2.1.le hM' _ (tubeExpr_periodic_of_periodic b (c.tube b) g hgp)
      (fun z hz => tube_local hk4 (Nat.sub_le _ _) b (c.tube b) M' hin g hg_loc z hz)
      hRfar (le_max_left _ _)
  refine tail_congr ?_ hg_tail
  have hgf_ref : ∀ᵐ y : PlaneCoord, g (reflectAt b y) = f (reflectAt b y) := by
    cases b with
    | true => exact hgf
    | false =>
      have href : ∀ y : PlaneCoord, reflectAt false y = refl1 y := by
        intro y; ext i; fin_cases i
        · simp [reflectAt, planeDir, refl1_zero]
        · simp [reflectAt, planeDir, refl1_one]; ring
      have hmp : MeasurePreserving refl1 (volume : Measure PlaneCoord) volume :=
        refl1.measurePreserving
      simpa only [href] using hmp.quasiMeasurePreserving.ae hgf
  filter_upwards [ae_restrict_of_ae hgf_ref] with y hy
  simp only [FloerCylinderInput.tubeExpr, hy]

/-- Unified membership lemma: shifting a compactly supported form from `m_src` into `m_dst`
along a shift `c_shift` where the geometric data `(J, u)` agree on the support yields an element
of `m_dst.tgt.choice.targetCarrier`. -/
private lemma shifted_mem_targetCarrier
    {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m_src : FloerModelledDatum T p₁ q₁ k δ) (m_dst : FloerModelledDatum T p₂ q₂ k δ)
    (c_shift : PlaneCoord)
    (η : FloerForms m_src.stage.includeData.1.raw)
    (hη : η ∈ m_src.tgt.choice.targetCarrier)
    (R : ℝ) (hR : ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0)
    (O O_zero : Set PlaneCoord) (hOo : IsOpen O) (hOz : IsOpen O_zero)
    (hcov : ∀ z : PlaneCoord, z ∈ O_zero ∨ z ∈ O)
    (hzero : ∀ y ∈ O_zero, η (y + c_shift) = 0)
    (hJ : ∀ y ∈ O, m_dst.stage.path.J (y 1) = m_src.stage.path.J (y 1 + c_shift 1))
    (hu : ∀ y ∈ O, m_dst.stage.includeData.1.raw.liftMap y =
      m_src.stage.includeData.1.raw.liftMap (y + c_shift)) :
    (fun y : PlaneCoord => η (y + c_shift)) ∈ m_dst.tgt.choice.targetCarrier := by
  haveI := T.σ.manifold
  set ηs : FloerForms m_dst.stage.includeData.1.raw := fun y => η (y + c_shift) with hηs
  have hper : IsPeriodicAE ηs := by
    filter_upwards [Seminorm.ae_shift c_shift hη.1] with y hy
    have heq : y + planeDir 0 + c_shift = y + c_shift + planeDir 0 := by abel
    simpa only [ηs, heq] using hy
  have hanti : AntiLinearForm m_dst.stage.includeData.1.raw ηs := by
    filter_upwards [Seminorm.ae_shift c_shift hη.2.1] with y hy v
    rcases hcov y with hz | hO
    · have h0 := hzero y hz
      have h0v : ηs y v = 0 := by
        change η (y + c_shift) v = 0
        rw [h0]; rfl
      have h0r : ηs y (planeRot v) = 0 := by
        change η (y + c_shift) (planeRot v) = 0
        rw [h0]; rfl
      rw [h0r, h0v, map_zero, neg_zero]
    · have hy' := hy v
      have hc1 : (y + c_shift) 1 = y 1 + c_shift 1 := rfl
      rw [hc1] at hy'
      change η (y + c_shift) (planeRot v) =
        -((m_dst.stage.path.J (y 1)).endo (m_dst.stage.includeData.1.raw.liftMap y)
          (η (y + c_shift) v))
      rw [hJ y hO, hu y hO]
      exact hy'
  refine ⟨hper, hanti, fun dir => ?_⟩
  have hloc : m_dst.stage.includeData.1.raw.IsLocalSobolev (k - 1)
      (fun y => ηs y (planeDir dir)) := by
    intro P j
    refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun z hz => ?_
    rcases hcov z with hz0 | hzO
    · refine ⟨O_zero, hOz, hz0, ?_⟩
      refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant O_zero hOz (k - 1) 2
        ⟨by norm_num, by norm_num⟩ (fun _ => (0 : ℝ))
        (fun y => P.expr (fun w => ηs w (planeDir dir)) y j) ?_
        (isChartSobolev_zero_scalar O_zero (k - 1))).1
      filter_upwards [ae_restrict_mem hOz.measurableSet] with y hy
      have h0 : ηs y (planeDir dir) = 0 := by
        change η (y + c_shift) (planeDir dir) = 0
        rw [hzero y hy]; rfl
      simp only [FloerPatch.expr, h0, map_zero, Pi.zero_apply]
    · have huc := outward_cont m_dst.stage.map true
      let b0 : T.M := P.base
      have hS : IsOpen ({y : PlaneCoord | m_dst.stage.map.outward true y ∈
          (extChartAt T.I b0).source} ∩ O) :=
        ((isOpen_extChartAt_source (I := T.I) b0).preimage huc).inter hOo
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hS z ⟨P.inPatch hz, hzO⟩
      have hclos : closedBall z (r / 2) ⊆
          {y : PlaneCoord | m_dst.stage.map.outward true y ∈
            (extChartAt T.I b0).source} ∩ O :=
        (closedBall_subset_ball (by linarith)).trans hsub
      let P' : FloerPatch m_src.stage.includeData.1.raw :=
        { base := P.base
          dim := P.dim
          frame := P.frame
          region := ball (z + c_shift) (r / 2)
          isOpen_region := isOpen_ball
          isCompact_closure :=
            (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
              closure_ball_subset_closedBall
          inPatch := fun w hw => by
            have hw1 : w ∈ closedBall (z + c_shift) (r / 2) := closure_ball_subset_closedBall hw
            have hwc : w - c_shift ∈ closedBall z (r / 2) := by
              rw [mem_closedBall, dist_eq_norm] at hw1 ⊢
              have : w - c_shift - z = w - (z + c_shift) := by abel
              rwa [this]
            have h1 := hclos hwc
            have h2 := hu (w - c_shift) h1.2
            rw [sub_add_cancel] at h2
            change m_src.stage.includeData.1.raw.liftMap w ∈ (extChartAt T.I b0).source
            rw [← h2]
            exact h1.1 }
      have hsrc : IsChartSobolev (ball (z + c_shift) (r / 2)) (k - 1) 2
          (fun w => P'.expr (fun u => η u (planeDir dir)) w j) :=
        (hη.2.2 dir).1 P' j
      have himg : (· + c_shift) '' ball z (r / 2) = ball (z + c_shift) (r / 2) := by
        ext w
        simp only [mem_image, mem_ball, dist_eq_norm]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have : y + c_shift - (z + c_shift) = y - z := by abel
          rwa [this]
        · intro hw
          refine ⟨w - c_shift, ?_, sub_add_cancel w c_shift⟩
          have : w - c_shift - z = w - (z + c_shift) := by abel
          rwa [this]
      rw [← himg] at hsrc
      have htr := isChartSobolev_translate c_shift hsrc
      refine ⟨ball z (r / 2), isOpen_ball, mem_ball_self (by linarith), ?_⟩
      refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (ball z (r / 2))
        isOpen_ball (k - 1) 2 ⟨by norm_num, by norm_num⟩
        (fun y => P'.expr (fun u => η u (planeDir dir)) (y + c_shift) j)
        (fun y => P.expr (fun u => ηs u (planeDir dir)) y j) ?_ htr).1
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hyO : y ∈ O := (hclos (ball_subset_closedBall hy)).2
      simp only [FloerPatch.expr, P', ηs]
      rw [hu y hyO]
      rfl
  refine ⟨hloc, fun b => ?_⟩
  have hper_dir : IsPeriodicAE (fun y => ηs y (planeDir dir)) := by
    filter_upwards [hper] with y hy
    exact congrArg (fun L => L (planeDir dir)) hy
  have hsupp_dir : ∀ y : PlaneCoord, R + |c_shift 1| ≤ |y 1| → ηs y (planeDir dir) = 0 := by
    intro y hy
    have h1 : R ≤ |(y + c_shift) 1| := by
      have hc1 : (y + c_shift) 1 = y 1 + c_shift 1 := rfl
      rw [hc1]
      have htri := abs_sub_abs_le_abs_sub (y 1) (-c_shift 1)
      simp only [sub_neg_eq_add, abs_neg] at htri
      linarith
    change η (y + c_shift) (planeDir dir) = 0
    rw [hR (y + c_shift) h1]
    rfl
  exact isFloerTail_of_compact_local m_dst.tgt.choice (fun y => ηs y (planeDir dir))
    hper_dir hloc (R + |c_shift 1|) hsupp_dir b

end ShiftedForms

/-! ### 5. Helper lemmas for finite sums in `FloerTargetModel` -/

section TargetModelSums

private lemma targetModel_rel_zero {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : FloerTargetModel x Y) :
    m.rel 0 0 := by
  obtain ⟨η, hη⟩ := m.isRealization.exists_rep 0
  have h0 := m.isRealization.rel_smul 0 0 η hη
  simpa using h0

private lemma targetModel_rel_sum {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : FloerTargetModel x Y)
    {ι : Type*} (s : Finset ι) (w : ι → Y) (η : ι → FloerForms x.raw)
    (h : ∀ i ∈ s, m.rel (w i) (η i)) :
    m.rel (∑ i ∈ s, w i) (fun y => ∑ i ∈ s, η i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using targetModel_rel_zero m
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq : (fun y => ∑ i ∈ insert a s, η i y) = η a + (fun y => ∑ i ∈ s, η i y) := by
      funext y
      simp [Finset.sum_insert ha]
    rw [heq]
    exact m.isRealization.rel_add _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma floerCut_eq_one_of_two_le {x : ℝ} (hx : 2 ≤ x) : floerCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

end TargetModelSums

/-! ### 6. Main theorem `proved : FloerGluingLinearStab` -/

theorem proved : FloerGluingLinearStab := by
  intro T p q r k δ m₁ m₂ _hm A C₁ C₂ I
  classical
  choose η₁ hη₁_rel R₁ hR₁ using fun i : Fin C₁.n => C₁.away (Pi.single i (1 : ℝ))
  choose η₂ hη₂_rel R₂ hR₂ using fun j : Fin C₂.n => C₂.away (Pi.single j (1 : ℝ))
  set Rmax : ℝ := (∑ i : Fin C₁.n, max (R₁ i) 0) + (∑ j : Fin C₂.n, max (R₂ j) 0) with hRmax
  have hR₁_le : ∀ i : Fin C₁.n, R₁ i ≤ Rmax := fun i => by
    have h1 : R₁ i ≤ max (R₁ i) 0 := le_max_left _ _
    have h2 : max (R₁ i) 0 ≤ ∑ i' : Fin C₁.n, max (R₁ i') 0 :=
      Finset.single_le_sum (f := fun i' => max (R₁ i') 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
    have h3 : 0 ≤ ∑ j : Fin C₂.n, max (R₂ j) 0 :=
      Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  have hR₂_le : ∀ j : Fin C₂.n, R₂ j ≤ Rmax := fun j => by
    have h1 : R₂ j ≤ max (R₂ j) 0 := le_max_left _ _
    have h2 : max (R₂ j) 0 ≤ ∑ j' : Fin C₂.n, max (R₂ j') 0 :=
      Finset.single_le_sum (f := fun j' => max (R₂ j') 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
    have h3 : 0 ≤ ∑ i : Fin C₁.n, max (R₁ i) 0 :=
      Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  have hRmax_nn : 0 ≤ Rmax :=
    add_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _)
      (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  refine ⟨Rmax + 3, fun L d hpre hL2 hL => ?_⟩
  rcases hpre with ⟨hshift, _, _, hHJ1, hHJ2, hu1, hu2, _⟩
  have hshift0 : d.shift 0 = 0 := by rw [hshift]; simp
  have hshift1 : d.shift 1 = -L := by rw [hshift]; simp
  have hnegshift0 : (-d.shift) 0 = 0 := by simp [hshift0]
  have hnegshift1 : (-d.shift) 1 = L := by simp [hshift1]
  have hη₁_mem : ∀ i : Fin C₁.n,
      (fun y : PlaneCoord => η₁ i (y + d.shift)) ∈ d.glued.tgt.choice.targetCarrier := by
    intro i
    refine shifted_mem_targetCarrier m₁ d.glued d.shift (η₁ i)
      (m₁.tgt.isRealization.rep_mem _ _ (hη₁_rel i)) (R₁ i) (hR₁ i)
      {y | 1 < y 1} {y | y 1 < 2}
      (isOpen_lt continuous_const cont1) (isOpen_lt cont1 continuous_const)
      (fun z => by
        rcases lt_or_ge (z 1) 2 with h | h
        · exact Or.inl h
        · exact Or.inr (show 1 < z 1 by linarith))
      (fun y hy => by
        refine hR₁ i (y + d.shift) ?_
        have h1 : (y + d.shift) 1 = y 1 - L := by
          change y 1 + d.shift 1 = y 1 - L; rw [hshift1]; ring
        rw [h1]
        have : R₁ i ≤ Rmax := hR₁_le i
        have : y 1 < 2 := hy
        have : Rmax + 3 ≤ L := hL
        rw [abs_of_neg (by linarith)]
        linarith)
      (fun y hy => by
        have hy' : 1 < y 1 := hy
        rw [hshift1, ← sub_eq_add_neg]
        exact (hHJ1 (y 1) (by linarith)).2)
      (fun y hy => by
        have hy' : 1 < y 1 := hy
        change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₁.stage.map.u ((((y + d.shift) 0 : ℝ) : FloerTime), (y + d.shift) 1)
        have e0 : (y + d.shift) 0 = y 0 := by change y 0 + d.shift 0 = y 0; rw [hshift0, add_zero]
        have e1 : (y + d.shift) 1 = y 1 - L := by
          change y 1 + d.shift 1 = y 1 - L; rw [hshift1]; ring
        rw [e0, e1]
        exact hu1 (y 0 : FloerTime) (y 1) (by linarith))
  have hη₂_mem : ∀ j : Fin C₂.n,
      (fun y : PlaneCoord => η₂ j (y - d.shift)) ∈ d.glued.tgt.choice.targetCarrier := by
    intro j
    have heq : (fun y : PlaneCoord => η₂ j (y - d.shift)) =
        (fun y : PlaneCoord => η₂ j (y + (-d.shift))) := by
      funext y; rw [sub_eq_add_neg]
    rw [heq]
    refine shifted_mem_targetCarrier m₂ d.glued (-d.shift) (η₂ j)
      (m₂.tgt.isRealization.rep_mem _ _ (hη₂_rel j)) (R₂ j) (hR₂ j)
      {y | y 1 < -1} {y | -2 < y 1}
      (isOpen_lt cont1 continuous_const) (isOpen_lt continuous_const cont1)
      (fun z => by
        rcases lt_or_ge (-2) (z 1) with h | h
        · exact Or.inl h
        · exact Or.inr (show z 1 < -1 by linarith))
      (fun y hy => by
        refine hR₂ j (y + (-d.shift)) ?_
        have h1 : (y + (-d.shift)) 1 = y 1 + L := by
          change y 1 + (-d.shift) 1 = y 1 + L; rw [hnegshift1]
        rw [h1]
        have : R₂ j ≤ Rmax := hR₂_le j
        have : -2 < y 1 := hy
        have : Rmax + 3 ≤ L := hL
        rw [abs_of_pos (by linarith)]
        linarith)
      (fun y hy => by
        have hy' : y 1 < -1 := hy
        rw [hnegshift1]
        exact (hHJ2 (y 1) (by linarith)).2)
      (fun y hy => by
        have hy' : y 1 < -1 := hy
        change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₂.stage.map.u ((((y + (-d.shift)) 0 : ℝ) : FloerTime), (y + (-d.shift)) 1)
        have e0 : (y + (-d.shift)) 0 = y 0 := by
          change y 0 + (-d.shift) 0 = y 0; rw [hnegshift0, add_zero]
        have e1 : (y + (-d.shift)) 1 = y 1 + L := by
          change y 1 + (-d.shift) 1 = y 1 + L; rw [hnegshift1]
        rw [e0, e1]
        exact hu2 (y 0 : FloerTime) (y 1) (by linarith))
  choose w₁ hw₁ using fun i : Fin C₁.n => d.glued.tgt.isRealization.surj _ (hη₁_mem i)
  choose w₂ hw₂ using fun j : Fin C₂.n => d.glued.tgt.isRealization.surj _ (hη₂_mem j)
  let L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y :=
    { toFun := fun a =>
        (∑ i : Fin C₁.n, a (Fin.castAdd C₂.n i) • w₁ i) +
        (∑ j : Fin C₂.n, a (Fin.natAdd C₁.n j) • w₂ j)
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum,
          smul_add] }
  let e := auxAddEquiv C₁.n C₂.n
  obtain ⟨proj, hproj_mem, hproj_ortho⟩ := exists_gluedL2Proj d hL2 I L₃
  refine ⟨L₃, e, proj, ⟨?_, ?_, ?_⟩, hproj_mem, hproj_ortho⟩
  · intro a
    refine ⟨fun y =>
      (∑ i : Fin C₁.n, a (Fin.castAdd C₂.n i) • η₁ i (y + d.shift)) +
      (∑ j : Fin C₂.n, a (Fin.natAdd C₁.n j) • η₂ j (y - d.shift)), ?_, Rmax + L, fun y hy => ?_⟩
    · have h1 := targetModel_rel_sum d.glued.tgt Finset.univ
        (fun i => a (Fin.castAdd C₂.n i) • w₁ i)
        (fun i => a (Fin.castAdd C₂.n i) • (fun y => η₁ i (y + d.shift)))
        (fun i _ => d.glued.tgt.isRealization.rel_smul _ _ _ (hw₁ i))
      have h2 := targetModel_rel_sum d.glued.tgt Finset.univ
        (fun j => a (Fin.natAdd C₁.n j) • w₂ j)
        (fun j => a (Fin.natAdd C₁.n j) • (fun y => η₂ j (y - d.shift)))
        (fun j _ => d.glued.tgt.isRealization.rel_smul _ _ _ (hw₂ j))
      exact d.glued.tgt.isRealization.rel_add _ _ _ _ h1 h2
    · have hs1 : ∑ i : Fin C₁.n, a (Fin.castAdd C₂.n i) • η₁ i (y + d.shift) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : R₁ i ≤ |(y + d.shift) 1| := by
          have hc1 : (y + d.shift) 1 = y 1 - L := by
            change y 1 + d.shift 1 = y 1 - L; rw [hshift1]; ring
          rw [hc1]
          have htri := abs_sub_abs_le_abs_sub (y 1) L
          have hL0 : 0 ≤ L := by linarith
          rw [abs_of_nonneg hL0] at htri
          linarith [hR₁_le i]
        rw [hR₁ i (y + d.shift) h1, smul_zero]
      have hs2 : ∑ j : Fin C₂.n, a (Fin.natAdd C₁.n j) • η₂ j (y - d.shift) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have h2 : R₂ j ≤ |(y - d.shift) 1| := by
          have hc1 : (y - d.shift) 1 = y 1 + L := by
            change y 1 - d.shift 1 = y 1 + L; rw [hshift1]; ring
          rw [hc1]
          have htri := abs_sub_abs_le_abs_sub (y 1) (-L)
          have hL0 : 0 ≤ L := by linarith
          simp only [sub_neg_eq_add, abs_neg, abs_of_nonneg hL0] at htri
          linarith [hR₂_le j]
        rw [hR₂ j (y - d.shift) h2, smul_zero]
      dsimp only
      rw [hs1, hs2, add_zero]
  · intro a₁ a₂ i
    rfl
  · intro a₁ a₂ η₁' η₂' h₁' h₂'
    have hrel_a₁ : m₁.tgt.rel (C₁.L a₁) (fun y => ∑ i : Fin C₁.n, a₁ i • η₁ i y) := by
      have ha₁ : a₁ = ∑ i : Fin C₁.n, a₁ i • (Pi.single i (1 : ℝ) : Aux C₁.n) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [ha₁, map_sum]
      simp_rw [_root_.map_smul]
      exact targetModel_rel_sum m₁.tgt Finset.univ
        (fun i => a₁ i • C₁.L (Pi.single i (1 : ℝ)))
        (fun i => a₁ i • η₁ i)
        (fun i _ => m₁.tgt.isRealization.rel_smul _ _ _ (hη₁_rel i))
    have hrel_a₂ : m₂.tgt.rel (C₂.L a₂) (fun y => ∑ j : Fin C₂.n, a₂ j • η₂ j y) := by
      have ha₂ : a₂ = ∑ j : Fin C₂.n, a₂ j • (Pi.single j (1 : ℝ) : Aux C₂.n) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [ha₂, map_sum]
      simp_rw [_root_.map_smul]
      exact targetModel_rel_sum m₂.tgt Finset.univ
        (fun j => a₂ j • C₂.L (Pi.single j (1 : ℝ)))
        (fun j => a₂ j • η₂ j)
        (fun j _ => m₂.tgt.isRealization.rel_smul _ _ _ (hη₂_rel j))
    have hae₁ : AEEqOnPlane (fun y => ∑ i : Fin C₁.n, a₁ i • η₁ i y) η₁' :=
      targetModel_rel_ae_eq m₁.tgt hrel_a₁ h₁'
    have hae₂ : AEEqOnPlane (fun y => ∑ j : Fin C₂.n, a₂ j • η₂ j y) η₂' :=
      targetModel_rel_ae_eq m₂.tgt hrel_a₂ h₂'
    refine ⟨fun y =>
      (∑ i : Fin C₁.n, a₁ i • η₁ i (y + d.shift)) +
      (∑ j : Fin C₂.n, a₂ j • η₂ j (y - d.shift)), ?_, ?_⟩
    · have hL₃e : L₃ (e.toLinearMap (a₁, a₂)) =
          (∑ i : Fin C₁.n, a₁ i • w₁ i) + (∑ j : Fin C₂.n, a₂ j • w₂ j) := by
        simp [L₃, e, auxAddEquiv]
      rw [hL₃e]
      have h1 := targetModel_rel_sum d.glued.tgt Finset.univ
        (fun i => a₁ i • w₁ i)
        (fun i => a₁ i • (fun y => η₁ i (y + d.shift)))
        (fun i _ => d.glued.tgt.isRealization.rel_smul _ _ _ (hw₁ i))
      have h2 := targetModel_rel_sum d.glued.tgt Finset.univ
        (fun j => a₂ j • w₂ j)
        (fun j => a₂ j • (fun y => η₂ j (y - d.shift)))
        (fun j _ => d.glued.tgt.isRealization.rel_smul _ _ _ (hw₂ j))
      exact d.glued.tgt.isRealization.rel_add _ _ _ _ h1 h2
    · filter_upwards [Seminorm.ae_shift d.shift hae₁, Seminorm.ae_shift (-d.shift) hae₂] with y hy₁ hy₂
      have hy₂' : (∑ j : Fin C₂.n, a₂ j • η₂ j (y - d.shift)) = η₂' (y - d.shift) := by
        simpa [sub_eq_add_neg] using hy₂
      rw [← hy₁, ← hy₂']
      have hcut1 : floerCut (y 1) • (∑ i : Fin C₁.n, a₁ i • η₁ i (y + d.shift)) =
          ∑ i : Fin C₁.n, a₁ i • η₁ i (y + d.shift) := by
        rcases lt_or_ge (y 1) 2 with hlt | hge
        · have hzero : ∑ i : Fin C₁.n, a₁ i • η₁ i (y + d.shift) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have h1 : R₁ i ≤ |(y + d.shift) 1| := by
              have hc1 : (y + d.shift) 1 = y 1 - L := by
                change y 1 + d.shift 1 = y 1 - L; rw [hshift1]; ring
              rw [hc1, abs_of_neg (by linarith [hR₁_le i])]
              linarith [hR₁_le i]
            rw [hR₁ i (y + d.shift) h1, smul_zero]
          rw [hzero, smul_zero]
        · rw [floerCut_eq_one_of_two_le hge, one_smul]
      have hcut2 : floerCut (-(y 1)) • (∑ j : Fin C₂.n, a₂ j • η₂ j (y - d.shift)) =
          ∑ j : Fin C₂.n, a₂ j • η₂ j (y - d.shift) := by
        rcases lt_or_ge (-2) (y 1) with hlt | hge
        · have hzero : ∑ j : Fin C₂.n, a₂ j • η₂ j (y - d.shift) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have h2 : R₂ j ≤ |(y - d.shift) 1| := by
              have hc1 : (y - d.shift) 1 = y 1 + L := by
                change y 1 - d.shift 1 = y 1 + L; rw [hshift1]; ring
              rw [hc1, abs_of_pos (by linarith [hR₂_le j])]
              linarith [hR₂_le j]
            rw [hR₂ j (y - d.shift) h2, smul_zero]
          rw [hzero, smul_zero]
        · rw [floerCut_eq_one_of_two_le (by linarith), one_smul]
      rw [hcut1, hcut2]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.Stab
