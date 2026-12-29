import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformKersSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Diagram.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabAlg.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.AuxHomotopy
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.Stab.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefect.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.L2Lower.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart.Basic

/-!
# C.13.5b.2.2: Compactly supported stabilization homotopy invariance on smooth end-constant pairs

Proves `FloerPathKersSmoothStabHom` (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_STAB`; [FH93, Thm. 10];
Pardon §C.13.5): for any smooth end-constant matching pair `(m₁, m₂)` with `stdAuxInnerProduct`,
any two compactly supported stabilizations `(C₁, C₂)` and `(C₁', C₂')` induce long-neck gluing
orientation isomorphisms satisfying `FloerGluingSignNatural`.

## Strategy
1. For any `τ ∈ [0, 1]`, form the affine stabilization path `(C₁ τ, C₂ τ)` interpolating
   `(C₁.addZero C₁'.n, C₂.addZero C₂'.n)` at `τ = 0` to `(C₁.append C₁', C₂.append C₂')` at `τ = 1`.
2. Using the coordinate scaling map `scaleR τ : (a, a') ↦ (a, τ • a')`, every kernel pair
   `x ∈ K₁(τ) × K₂(τ)` maps to `z ∈ K(C₁.append C₁') × K(C₂.append C₂')` with:
   - identical glued defect (`SurjDefect` on `(C₁.append C₁', C₂.append C₂')` applies uniformly in `τ`),
   - `‖z‖ ≤ ‖x‖`, and
   - `gluedL2NormSq (preglue x) = gluedL2NormSq (preglue z) + (1 - τ²) (‖a₁'‖₂² + ‖a₂'‖₂²)`
     (`L2Lower` on `(C₁.append C₁', C₂.append C₂')` applies uniformly in `τ`).
3. Padding the right inverse of `(C₁, C₂)` from `FloerPathKersSmoothRightInv` by zeros in the
   `(C₁', C₂')` auxiliary coordinates yields a uniform `L²`-bounded right inverse for `L₃(τ)` and
   global `SplitBy` right inverses `Q₁, Q₂, Q₃` valid for all `τ ∈ [0, 1]` simultaneously.
4. All kernels `K₃(τ)` and preglued kernel elements lie in a single fixed finite-dimensional
   subspace `E_big ⊆ Aux (n₁ + n₂) × d.glued.W`, so `gluedL2Inner` is automatically continuous on
   `E_big`, yielding continuity of the Gram/overlap matrices `G(τ), R(τ)` and positivity of
   `det(T 1) = (R 1).det / (G 1).det > 0`. Together with `AuxHomotopy.stabilizationScalar_ratio_pos_of_aux_path`,
   this proves `Φ(0) = Φ(1)` on every diagram `d` at `L ≥ L₀`.
5. Combining with `ChoiceIndep.StabAlg.proved` (`addZero` and `append` swap),
   `ChoiceIndep.Diagram.proved`, and `HoferLocal.PathIndependence.proved` yields
   `FloerGluingSignNatural`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 4000000

open scoped TensorProduct Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Stab

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.DetFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (auxKernelMove auxKernelMove_self stabilizationScalar_ratio_pos_of_aux_path
    orientation_val_eq_of_pos_ratio)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
  (exists_right_inverse correctionAnalysis)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart
  (push_refl_frame)

/-! ### 1. Basic helpers: self-transport, target equality, and `gluedL2Inner` algebra -/
section BasicHelpers

private theorem self_transport_orientation_eq_refl (h : PathLifting)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (t : FloerTransport m m) :
    t.orientation h = LinearEquiv.refl ℤ m.orientation := by
  have hloop : (transportConcat t (transportRev t)).orientation h =
      LinearEquiv.refl ℤ m.orientation := by
    rw [concat_orientation, rev_orientation]
    ext x
    simp
  exact (HoferLocal.PathIndependence.proved h T p q k δ m m t
    (transportConcat t (transportRev t))).trans hloop

private theorem targetModel_eq_of_ae {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : FloerTargetModel x Y)
    {w w' : Y} {η η' : FloerForms x.raw}
    (h : m.rel w η) (h' : m.rel w' η') (hae : AEEqOnPlane η η') : w = w' := by
  have hcar : η' ∈ m.choice.targetCarrier := m.isRealization.rep_mem w' η' h'
  exact m.rel_injective (m.ae_rep w η η' h hae hcar) h'

private theorem orientation_equiv_eq_of_eval_eq
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂}
    {Φ Φ' : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation}
    (v : determinantModel d.glued.op) (hv : v ≠ 0)
    (heq : ∀ (x₁ : m₁.orientation) (x₂ : m₂.orientation),
      ((Φ (x₁ ⊗ₜ[ℤ] x₂)).val v : ℝ) = ((Φ' (x₁ ⊗ₜ[ℤ] x₂)).val v : ℝ)) :
    Φ = Φ' := by
  have hfr : Module.finrank ℝ (determinantModel d.glued.op) = 1 :=
    determinantModel_rank d.glued.op d.glued.fredholm
  haveI : FiniteDimensional ℝ (determinantModel d.glued.op) :=
    FiniteDimensional.of_finrank_pos (by rw [hfr]; exact one_pos)
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x₁ x₂
  apply (orientationEvalEquiv hfr v hv).injective
  change (Φ (x₁ ⊗ₜ[ℤ] x₂)).val v = (Φ' (x₁ ⊗ₜ[ℤ] x₂)).val v
  exact Int.cast_injective (α := ℝ) (heq x₁ x₂)

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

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

private lemma gluedL2Inner_add_right (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v₁ v₂ : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u (v₁ + v₂) =
      gluedL2Inner d hL2 I u v₁ + gluedL2Inner d hL2 I u v₂ := by
  rw [gluedL2Inner_symm, gluedL2Inner_add_left, gluedL2Inner_symm, gluedL2Inner_symm d hL2 I v₂ u]

private lemma gluedL2Inner_sub_right (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v₁ v₂ : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u (v₁ - v₂) =
      gluedL2Inner d hL2 I u v₁ - gluedL2Inner d hL2 I u v₂ := by
  rw [gluedL2Inner_symm, gluedL2Inner_sub_left, gluedL2Inner_symm, gluedL2Inner_symm d hL2 I v₂ u]

private lemma gluedL2Inner_sum_left (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) {ι : Type*} (s : Finset ι) (f : ι → Aux n × d.glued.W)
    (v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I (∑ i ∈ s, f i) v = ∑ i ∈ s, gluedL2Inner d hL2 I (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : gluedL2Inner d hL2 I ((0 : ℝ) • v) v = 0 * gluedL2Inner d hL2 I v v :=
      gluedL2Inner_smul_left d hL2 I 0 v v
    simpa using h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, gluedL2Inner_add_left, ih, Finset.sum_insert ha]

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
    have hu1 : I.inner u.1 u.1 = 0 := by unfold gluedL2Inner at h; linarith
    have hu2 : d.inner ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩
        ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩ = 0 := by unfold gluedL2Inner at h; linarith
    exact Prod.ext ((I.pos u.1).mp hu1) (congrArg Subtype.val ((d.inner_pos _).mp hu2))
  · rintro rfl
    have h1 : I.inner 0 0 = 0 := (I.pos 0).mpr rfl
    have h2 : d.inner ⟨0, hL2.symm ▸ Submodule.mem_top⟩
        ⟨0, hL2.symm ▸ Submodule.mem_top⟩ = 0 :=
      (d.inner_pos ⟨0, hL2.symm ▸ Submodule.mem_top⟩).mpr (Subtype.ext rfl)
    simp [gluedL2Inner, h1, h2]

private lemma gluedL2NormSq_pythagoras (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v : Aux n × d.glued.W) (h : gluedL2Inner d hL2 I u v = 0) :
    gluedL2NormSq d hL2 I (u + v) = gluedL2NormSq d hL2 I u + gluedL2NormSq d hL2 I v := by
  unfold gluedL2NormSq
  rw [gluedL2Inner_add_left, gluedL2Inner_add_right, gluedL2Inner_add_right, h,
    gluedL2Inner_symm d hL2 I v u, h]
  ring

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

private def gluedL2Linear (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (w : Aux n × d.glued.W) : (Aux n × d.glued.W) →ₗ[ℝ] ℝ where
  toFun v := gluedL2Inner d hL2 I v w
  map_add' u₁ u₂ := gluedL2Inner_add_left d hL2 I u₁ u₂ w
  map_smul' c u := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact gluedL2Inner_smul_left d hL2 I c u w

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
        | mk xv => exact congrArg KerInner.mk (Subtype.ext h0)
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
        change gluedL2Linear d hL2 I (b i).val.val (proj v) = _
        simp only [proj, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smulRight_apply,
          map_sum, _root_.map_smul, smul_eq_mul]
        have horth : ∀ j, gluedL2Linear d hL2 I (b i).val.val (b j).val.val =
            if j = i then 1 else 0 := fun j =>
          (orthonormal_iff_ite.mp b.orthonormal) j i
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
    rw [gluedL2Inner_symm, hzval, gluedL2Inner_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [gluedL2Inner_smul_left, gluedL2Inner_symm, hbasis i, mul_zero]

end BasicHelpers

/-! ### 2. Affine stabilization path and coordinate scaling -/

section AffinePath

/-- Convert a linear map out of `Aux n` to a continuous linear map without slow `T2Space` search. -/
private def auxToCLM {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Aux n →ₗ[ℝ] Y) : Aux n →L[ℝ] Y :=
  { toLinearMap := f
    cont := by
      have h : (f : Aux n → Y) = fun a => ∑ i : Fin n, a i • f (Pi.single i 1) := by
        funext a
        have ha : a = ∑ i : Fin n, a i • (Pi.single i (1 : ℝ) : Aux n) := by
          funext j
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [ha]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul f (a i) _
      change Continuous (f : Aux n → Y)
      rw [h]
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const }

/-- Affine interpolation between `C.addZero C'.n` (at `τ = 0`) and `C.append C'` (at `τ = 1`). -/
private def affineStab {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ}
    (C C' : FloerCompactStabilization m) (τ : Interval) : FloerCompactStabilization m where
  n := C.n + C'.n
  L :=
    { toFun := fun a => (1 - (τ : ℝ)) • (C.addZero C'.n).L a + (τ : ℝ) • (C.append C').L a
      map_add' := fun a b => by simp only [map_add, smul_add]; abel
      map_smul' := fun c a => by simp only [map_smul, smul_add, smul_comm c, RingHom.id_apply] }
  surj := fun y => by
    obtain ⟨⟨a, w⟩, h⟩ := C.surj y
    let a0 : Aux (C.n + C'.n) := Fin.addCases (motive := fun _ => ℝ) a (0 : Aux C'.n)
    refine ⟨⟨a0, w⟩, ?_⟩
    have hL : (fun i : Fin C.n => a0 (Fin.castAdd C'.n i)) = a := by
      funext i; exact Fin.addCases_left i
    have hR : (fun j : Fin C'.n => a0 (Fin.natAdd C.n j)) = 0 := by
      funext j; exact Fin.addCases_right j
    change ((1 - (τ : ℝ)) • C.L (fun i => a0 (Fin.castAdd C'.n i)) +
      (τ : ℝ) • (C.L (fun i => a0 (Fin.castAdd C'.n i)) +
        C'.L (fun j => a0 (Fin.natAdd C.n j)))) + m.op w = y
    rw [hL, hR, map_zero, add_zero, ← add_smul, sub_add_cancel, one_smul]
    exact h
  away := fun a => by
    obtain ⟨η₀, hrel₀, R₀, hR₀⟩ := (C.addZero C'.n).away a
    obtain ⟨η₁, hrel₁, R₁, hR₁⟩ := (C.append C').away a
    refine ⟨(1 - (τ : ℝ)) • η₀ + (τ : ℝ) • η₁,
      m.tgt.isRealization.rel_add _ _ _ _
        (m.tgt.isRealization.rel_smul _ _ _ hrel₀)
        (m.tgt.isRealization.rel_smul _ _ _ hrel₁),
      max R₀ R₁, fun y hy => ?_⟩
    have h0 := hR₀ y ((le_max_left R₀ R₁).trans hy)
    have h1 := hR₁ y ((le_max_right R₀ R₁).trans hy)
    change (1 - (τ : ℝ)) • η₀ y + (τ : ℝ) • η₁ y = 0
    rw [h0, h1, smul_zero, smul_zero, add_zero]

private lemma affineStab_apply {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ}
    (C C' : FloerCompactStabilization m) (τ : Interval) (a : Aux (C.n + C'.n)) :
    (affineStab C C' τ).L a =
      C.L (fun i => a (Fin.castAdd C'.n i)) +
        (τ : ℝ) • C'.L (fun j => a (Fin.natAdd C.n j)) := by
  change (1 - (τ : ℝ)) • C.L (fun i => a (Fin.castAdd C'.n i)) +
    (τ : ℝ) • (C.L (fun i => a (Fin.castAdd C'.n i)) +
      C'.L (fun j => a (Fin.natAdd C.n j))) = _
  rw [smul_add, ← add_assoc, ← add_smul]
  simp

private lemma affineStab_zero_L {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (C C' : FloerCompactStabilization m) :
    (affineStab C C' 0).L = (C.addZero C'.n).L := by
  apply LinearMap.ext; intro a; simp [affineStab]; rfl

private lemma affineStab_one_L {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (C C' : FloerCompactStabilization m) :
    (affineStab C C' 1).L = (C.append C').L := by
  apply LinearMap.ext; intro a; simp [affineStab]; rfl

/-- Scale the right `n'` coordinates of `Aux (n + n')` by `τ`. -/
private def scaleR (n n' : ℕ) (τ : ℝ) (a : Aux (n + n')) : Aux (n + n') :=
  Fin.addCases (fun i => a (Fin.castAdd n' i)) (fun j => τ * a (Fin.natAdd n j))

private lemma scaleR_castAdd (n n' : ℕ) (τ : ℝ) (a : Aux (n + n')) (i : Fin n) :
    scaleR n n' τ a (Fin.castAdd n' i) = a (Fin.castAdd n' i) :=
  Fin.addCases_left i

private lemma scaleR_natAdd (n n' : ℕ) (τ : ℝ) (a : Aux (n + n')) (j : Fin n') :
    scaleR n n' τ a (Fin.natAdd n j) = τ * a (Fin.natAdd n j) :=
  Fin.addCases_right j

private lemma append_L_scaleR {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ}
    (C C' : FloerCompactStabilization m) (τ : Interval) (a : Aux (C.n + C'.n)) :
    (C.append C').L (scaleR C.n C'.n τ a) = (affineStab C C' τ).L a := by
  rw [affineStab_apply]
  change C.L (fun i => scaleR C.n C'.n τ a (Fin.castAdd C'.n i)) +
    C'.L (fun j => scaleR C.n C'.n τ a (Fin.natAdd C.n j)) = _
  have h1 : (fun i : Fin C.n => scaleR C.n C'.n τ a (Fin.castAdd C'.n i)) =
      fun i => a (Fin.castAdd C'.n i) := by
    funext i; exact scaleR_castAdd C.n C'.n τ a i
  have h2 : (fun j : Fin C'.n => scaleR C.n C'.n τ a (Fin.natAdd C.n j)) =
      (τ : ℝ) • fun j => a (Fin.natAdd C.n j) := by
    funext j; exact scaleR_natAdd C.n C'.n τ a j
  rw [h1, h2, map_smul]

private lemma norm_scaleR_le (n n' : ℕ) (τ : Interval) (a : Aux (n + n')) :
    ‖scaleR n n' τ a‖ ≤ ‖a‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg a)]
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [scaleR_castAdd]
    exact norm_le_pi_norm a (Fin.castAdd n' j)
  · rw [scaleR_natAdd, Real.norm_eq_abs, abs_mul, abs_of_nonneg τ.2.1]
    calc (τ : ℝ) * |a (Fin.natAdd n j)|
        ≤ 1 * |a (Fin.natAdd n j)| := mul_le_mul_of_nonneg_right τ.2.2 (abs_nonneg _)
      _ = ‖a (Fin.natAdd n j)‖ := by rw [one_mul, Real.norm_eq_abs]
      _ ≤ ‖a‖ := norm_le_pi_norm a (Fin.natAdd n j)

private lemma stdAuxInner_addCases_eq (n₁ n₂ : ℕ) (a₁ : Aux n₁) (a₂ : Aux n₂) :
    (stdAuxInnerProduct (n₁ + n₂)).inner (Fin.addCases a₁ a₂) (Fin.addCases a₁ a₂) =
      (∑ i : Fin n₁, (a₁ i) ^ 2) + (∑ j : Fin n₂, (a₂ j) ^ 2) := by
  let v : Aux (n₁ + n₂) := Fin.addCases (motive := fun _ => ℝ) a₁ a₂
  change (∑ i : Fin (n₁ + n₂), v i * v i) = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : v (Fin.castAdd n₂ i) = a₁ i := Fin.addCases_left i
    rw [hi, sq]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : v (Fin.natAdd n₁ j) = a₂ j := Fin.addCases_right j
    rw [hj, sq]

private lemma sum_sq_scaleR_diff (n n' : ℕ) (τ : ℝ) (a : Aux (n + n')) :
    (∑ i : Fin (n + n'), (a i) ^ 2) =
      (∑ i : Fin (n + n'), (scaleR n n' τ a i) ^ 2) +
        (1 - τ ^ 2) * (∑ j : Fin n', (a (Fin.natAdd n j)) ^ 2) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hL : (∑ i : Fin n, (scaleR n n' τ a (Fin.castAdd n' i)) ^ 2) =
      ∑ i : Fin n, (a (Fin.castAdd n' i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [scaleR_castAdd]
  have hR : (∑ j : Fin n', (scaleR n n' τ a (Fin.natAdd n j)) ^ 2) =
      τ ^ 2 * ∑ j : Fin n', (a (Fin.natAdd n j)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [scaleR_natAdd, mul_pow]
  rw [hL, hR]
  ring

private lemma pi_norm_sq_le_scaleR (n n' : ℕ) (τ : Interval) (a : Aux (n + n')) :
    ‖a‖ ^ 2 ≤ ‖scaleR n n' τ a‖ ^ 2 + (1 - (τ : ℝ) ^ 2) * (∑ j : Fin n', (a (Fin.natAdd n j)) ^ 2) := by
  have h1m : 0 ≤ 1 - (τ : ℝ) ^ 2 := by nlinarith [τ.2.1, τ.2.2]
  have hR_nonneg : 0 ≤ (1 - (τ : ℝ) ^ 2) * (∑ j : Fin n', (a (Fin.natAdd n j)) ^ 2) :=
    mul_nonneg h1m (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcoord : ∀ i : Fin (n + n'), (a i) ^ 2 ≤
      ‖scaleR n n' τ a‖ ^ 2 + (1 - (τ : ℝ) ^ 2) * (∑ j : Fin n', (a (Fin.natAdd n j)) ^ 2) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hle : |a (Fin.castAdd n' j)| ≤ ‖scaleR n n' τ a‖ := by
        rw [← scaleR_castAdd n n' τ a j, ← Real.norm_eq_abs]
        exact norm_le_pi_norm (scaleR n n' τ a) (Fin.castAdd n' j)
      have hsq : (a (Fin.castAdd n' j)) ^ 2 ≤ ‖scaleR n n' τ a‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      linarith
    · have hle : |(τ : ℝ) * a (Fin.natAdd n j)| ≤ ‖scaleR n n' τ a‖ := by
        rw [← scaleR_natAdd n n' τ a j, ← Real.norm_eq_abs]
        exact norm_le_pi_norm (scaleR n n' τ a) (Fin.natAdd n j)
      have hsq1 : ((τ : ℝ) * a (Fin.natAdd n j)) ^ 2 ≤ ‖scaleR n n' τ a‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      have hsq2 : (a (Fin.natAdd n j)) ^ 2 ≤ ∑ j' : Fin n', (a (Fin.natAdd n j')) ^ 2 :=
        Finset.single_le_sum (f := fun j' => (a (Fin.natAdd n j')) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hmul : (1 - (τ : ℝ) ^ 2) * (a (Fin.natAdd n j)) ^ 2 ≤
          (1 - (τ : ℝ) ^ 2) * ∑ j' : Fin n', (a (Fin.natAdd n j')) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq2 h1m
      nlinarith
  have hnorm_le : ‖a‖ ≤ Real.sqrt (‖scaleR n n' τ a‖ ^ 2 +
      (1 - (τ : ℝ) ^ 2) * (∑ j : Fin n', (a (Fin.natAdd n j)) ^ 2)) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hcoord i)
  have hnonneg : 0 ≤ ‖scaleR n n' τ a‖ ^ 2 +
      (1 - (τ : ℝ) ^ 2) * (∑ j : Fin n', (a (Fin.natAdd n j)) ^ 2) :=
    add_nonneg (sq_nonneg _) hR_nonneg
  calc ‖a‖ ^ 2 ≤ (Real.sqrt (‖scaleR n n' τ a‖ ^ 2 +
        (1 - (τ : ℝ) ^ 2) * (∑ j : Fin n', (a (Fin.natAdd n j)) ^ 2))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg a) hnorm_le 2
    _ = _ := Real.sq_sqrt hnonneg

end AffinePath

/-! ### 3. Core affine stabilization homotopy at fixed diagram `d` -/

section AffineHomotopy

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Padding an auxiliary right inverse `Q : Y →L[ℝ] Aux n × W` by zeros in the extra `n'`
coordinates gives a `SplitBy` right inverse for `augmented D (affineStab C C' τ).L` for every
`τ : Interval`. -/
private def padAuxCLM (n n' : ℕ) : Aux n →L[ℝ] Aux (n + n') :=
  auxToCLM
    { toFun := fun a => Fin.addCases a (0 : Aux n')
      map_add' := fun a b => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      map_smul' := fun c a => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }

private theorem splitBy_pad_affineStab
    {m : FloerModelledDatum T p q k δ}
    (C C' : FloerCompactStabilization m)
    (Q : m.Y →L[ℝ] Aux C.n × m.W)
    (hQ : SplitBy (augmented m.op C.L) Q) (τ : Interval) :
    SplitBy (augmented m.op (affineStab C C' τ).L)
      (((padAuxCLM C.n C'.n).prodMap (ContinuousLinearMap.id ℝ m.W)).comp Q) := by
  intro y
  let a0 : Aux (C.n + C'.n) := Fin.addCases (motive := fun _ => ℝ) (Q y).1 (0 : Aux C'.n)
  change (affineStab C C' τ).L a0 + m.op (Q y).2 = y
  rw [affineStab_apply]
  have h1 : (fun i : Fin C.n => a0 (Fin.castAdd C'.n i)) = (Q y).1 := by
    funext i; exact Fin.addCases_left i
  have h2 : (fun j : Fin C'.n => a0 (Fin.natAdd C.n j)) = 0 := by
    funext j; exact Fin.addCases_right j
  rw [h1, h2, map_zero, smul_zero, add_zero]
  exact hQ y

/-- Bilinear forms on finite-dimensional subspaces of a normed space are continuous. -/
private theorem continuous_bilin_on_finDim {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : Submodule ℝ V) [FiniteDimensional ℝ E]
    (B : V → V → ℝ)
    (hadd_l : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmul_l : ∀ c u v, B (c • u) v = c * B u v)
    (hadd_r : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmul_r : ∀ c u v, B u (c • v) = c * B u v)
    {X : Type*} [TopologicalSpace X]
    {f g : X → V} (hf : Continuous f) (hg : Continuous g)
    (hfE : ∀ x, f x ∈ E) (hgE : ∀ x, g x ∈ E) :
    Continuous (fun x => B (f x) (g x)) := by
  haveI : Module.Free ℝ E := Module.Free.of_divisionRing ℝ E
  haveI : T2Space E := inferInstanceAs (T2Space {v : V // v ∈ E})
  let b := Module.finBasis ℝ E
  let fE : X → E := fun x => ⟨f x, hfE x⟩
  let gE : X → E := fun x => ⟨g x, hgE x⟩
  have hfE_cont : Continuous fE := continuous_induced_rng.2 hf
  have hgE_cont : Continuous gE := continuous_induced_rng.2 hg
  have hB_exp : ∀ x, B (f x) (g x) =
      ∑ i, ∑ j, (b.repr (fE x) i * b.repr (gE x) j) * B (b i).val (b j).val := by
    intro x
    have hfx : f x = ∑ i, (b.repr (fE x) i) • (b i).val := by
      have h := congrArg Subtype.val (b.sum_repr (fE x)).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
    have hgx : g x = ∑ j, (b.repr (gE x) j) • (b j).val := by
      have h := congrArg Subtype.val (b.sum_repr (gE x)).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
    have hsum_l : ∀ (s : Finset (Fin (Module.finrank ℝ E)))
        (u : Fin (Module.finrank ℝ E) → V) (v : V),
        B (∑ i ∈ s, u i) v = ∑ i ∈ s, B (u i) v := by
      intro s u v
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have := hsmul_l 0 v v
        simpa using this
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, hadd_l, ih, Finset.sum_insert ha]
    have hsum_r : ∀ (s : Finset (Fin (Module.finrank ℝ E)))
        (u : V) (v : Fin (Module.finrank ℝ E) → V),
        B u (∑ j ∈ s, v j) = ∑ j ∈ s, B u (v j) := by
      intro s u v
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have := hsmul_r 0 u u
        simpa using this
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, hadd_r, ih, Finset.sum_insert ha]
    rw [hfx]
    rw [hsum_l Finset.univ (fun i => (b.repr (fE x) i) • (b i).val) (g x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsmul_l, hgx, hsum_r Finset.univ (b i).val (fun j => (b.repr (gE x) j) • (b j).val), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsmul_r]
    ring
  simp_rw [hB_exp]
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  have hc1 : Continuous (fun x => b.repr (fE x) i) :=
    (LinearMap.continuous_of_finiteDimensional
      ((Finsupp.lapply i).comp b.repr.toLinearMap)).comp hfE_cont
  have hc2 : Continuous (fun x => b.repr (gE x) j) :=
    (LinearMap.continuous_of_finiteDimensional
      ((Finsupp.lapply j).comp b.repr.toLinearMap)).comp hgE_cont
  exact (hc1.mul hc2).mul continuous_const

private def submoduleProdEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (S₁ : Submodule ℝ V₁) (S₂ : Submodule ℝ V₂) :
    (S₁ × S₂) ≃ₗ[ℝ] (S₁.prod S₂) where
  toFun p := ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
  invFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-dimensionality of `comap D (range L₀ ⊔ range L₁)` for a Fredholm operator `D`. -/
private theorem finiteDimensional_comap_sup {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) (hD : fredholmCondition D) {n : ℕ}
    (L₀ L₁ : Aux n →ₗ[ℝ] Y) :
    FiniteDimensional ℝ (Submodule.comap D.toLinearMap (LinearMap.range L₀ ⊔ LinearMap.range L₁)) := by
  let S : Submodule ℝ Y := LinearMap.range L₀ ⊔ LinearMap.range L₁
  haveI : FiniteDimensional ℝ (LinearMap.range L₀) := Module.Finite.range L₀
  haveI : FiniteDimensional ℝ (LinearMap.range L₁) := Module.Finite.range L₁
  haveI : FiniteDimensional ℝ S := Submodule.finiteDimensional_sup _ _
  haveI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  let f : Submodule.comap D.toLinearMap S →ₗ[ℝ] S :=
    { toFun := fun w => ⟨D w.1, w.2⟩
      map_add' := fun u v => Subtype.ext (map_add D u.1 v.1)
      map_smul' := fun c u => Subtype.ext (map_smul D c u.1) }
  haveI : FiniteDimensional ℝ (LinearMap.ker f) := by
    let e : LinearMap.ker f ≃ₗ[ℝ] operatorKernel D :=
      { toFun := fun x => ⟨x.1.1, by
          have hx : f x.1 = 0 := x.2
          exact congrArg Subtype.val hx⟩
        invFun := fun x => ⟨⟨x.1, by
          change D x.1 ∈ S
          have hx : D x.1 = 0 := x.2
          rw [hx]; exact S.zero_mem⟩, Subtype.ext x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.symm.finiteDimensional
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have hinj : Function.Injective (f.domRestrict K') := by
    intro x y hxy
    have hsub : (x : Submodule.comap D.toLinearMap S) - y ∈ LinearMap.ker f := by
      change f (x.1 - y.1) = 0
      rw [map_sub, sub_eq_zero]
      exact hxy
    have hmem : (x : Submodule.comap D.toLinearMap S) - y ∈ K' := K'.sub_mem x.2 y.2
    have h0 : (x : Submodule.comap D.toLinearMap S) - y = 0 := by
      have hinf : (x : Submodule.comap D.toLinearMap S) - y ∈ (⊥ : Submodule ℝ _) :=
        hK'.inf_eq_bot ▸ ⟨hsub, hmem⟩
      simpa using hinf
    exact Subtype.ext (sub_eq_zero.mp h0)
  haveI : FiniteDimensional ℝ K' := FiniteDimensional.of_injective (f.domRestrict K') hinj
  exact Module.Finite.equiv (Submodule.prodEquivOfIsCompl (LinearMap.ker f) K' hK')

/-- Core theorem: on any fixed diagram `d` at sufficiently long neck `L ≥ L₀`, the gluing
orientation isomorphism for `(C₁.addZero C₁'.n, C₂.addZero C₂'.n, std)` equals that for
`(C₁.append C₁', C₂.append C₂', std)`. -/
private theorem affine_stab_homotopy
    (hRightInv : FloerPathKersSmoothRightInv)
    (h : PathLifting)
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (hsm₁ : IsSmoothEndConstantMap m₁.stage.map)
    (hsm₂ : IsSmoothEndConstantMap m₂.stage.map)
    (A : FloerTube q)
    (C₁ C₁' : FloerCompactStabilization m₁) (C₂ C₂' : FloerCompactStabilization m₂) :
    ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂)
      (t_self : FloerTransport d.glued d.glued),
      d.IsPregluing A L → d.L2Sub = ⊤ → L₀ ≤ L →
      ∀ (S₀ S₁ : FloerStabilization d)
        (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
          stabilizedKernel d.glued.op S₀.L₃)
        (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
          stabilizedKernel d.glued.op S₁.L₃)
        (Φ₀ Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation),
        S₀.Matches (C₁.addZero C₁'.n) (C₂.addZero C₂'.n)
          (stdAuxInnerProduct ((C₁.addZero C₁'.n).n + (C₂.addZero C₂'.n).n)) →
        S₀.Glued κ₀ → FloerGluingFormula d S₀ κ₀ Φ₀ →
        S₁.Matches (C₁.append C₁') (C₂.append C₂')
          (stdAuxInnerProduct ((C₁.append C₁').n + (C₂.append C₂').n)) →
        S₁.Glued κ₁ → FloerGluingFormula d S₁ κ₁ Φ₁ →
        Φ₀ = Φ₁ := by
  let n₁ : ℕ := C₁.n + C₁'.n
  let n₂ : ℕ := C₂.n + C₂'.n
  let Istd := stdAuxInnerProduct (n₁ + n₂)
  -- Gather uniform thresholds independent of `τ ∈ [0, 1]`
  obtain ⟨C_rinv, hC_rinv_pos, L_rinv, hL_rinv⟩ :=
    hRightInv m₁ m₂ hm hsm₁ hsm₂ A C₁ C₂
  obtain ⟨c_app, L_low, hc_app_pos, hL_low⟩ :=
    Linear.L2Lower.proved m₁ m₂ hm A (C₁.append C₁') (C₂.append C₂') Istd
  let c₁ : ℝ := min c_app 1
  have hc₁_pos : 0 < c₁ := lt_min hc_app_pos zero_lt_one
  let δ_err : ℝ := Real.sqrt (c₁ / (4 * C_rinv))
  have hδ_err_pos : 0 < δ_err := Real.sqrt_pos.mpr (div_pos hc₁_pos (by linarith))
  have hδ_err_sq : C_rinv * δ_err ^ 2 = c₁ / 4 := by
    dsimp only [δ_err]
    rw [Real.sq_sqrt (le_of_lt (div_pos hc₁_pos (by linarith)))]
    field_simp [hC_rinv_pos.ne']
    ring
  obtain ⟨L_def, hL_def⟩ :=
    Linear.SurjDefect.proved m₁ m₂ hm A (C₁.append C₁') (C₂.append C₂') δ_err hδ_err_pos
  obtain ⟨L_sb, hL_sb⟩ :=
    Linear.Stab.proved m₁ m₂ hm A C₁ C₂ (stdAuxInnerProduct (C₁.n + C₂.n))
  obtain ⟨L_s0, hL_s0⟩ :=
    Linear.Stab.proved m₁ m₂ hm A (C₁.addZero C₁'.n) (C₂.addZero C₂'.n) Istd
  obtain ⟨L_s1, hL_s1⟩ :=
    Linear.Stab.proved m₁ m₂ hm A (C₁.append C₁') (C₂.append C₂') Istd
  refine ⟨max L_rinv (max L_low (max L_def (max L_sb (max L_s0 L_s1)))), ?_⟩
  intro L d t_self hd hL2 hL S₀ S₁ κ₀ κ₁ Φ₀ Φ₁ hM₀ hG₀ hF₀ hM₁ hG₁ hF₁
  have hL_r : L_rinv ≤ L := (le_max_left _ _).trans hL
  have hL_l : L_low ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_d : L_def ≤ L :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have hL_b : L_sb ≤ L :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hL
  have hL_0 : L_s0 ≤ L :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have hL_1 : L_s1 ≤ L :=
    (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  -- Obtain canonical glued stabilizations `L₃_base`, `L₃_0`, `L₃_1` on `d`
  obtain ⟨L₃_base, e_base, _, hbase_stab, _, _⟩ := hL_sb L d hd hL2 hL_b
  obtain ⟨L₃_0, e_0, _, h0_stab, _, _⟩ := hL_s0 L d hd hL2 hL_0
  obtain ⟨L₃_1, e_1, _, h1_stab, _, _⟩ := hL_s1 L d hd hL2 hL_1
  let e : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂) := Linear.Stab.auxAddEquiv n₁ n₂
  have he_0 : e_0 = e := LinearEquiv.ext fun p => funext fun i => h0_stab.2.1 p.1 p.2 i
  have he_1 : e_1 = e := LinearEquiv.ext fun p => funext fun i => h1_stab.2.1 p.1 p.2 i
  subst he_0 he_1
  -- Define the affine glued stabilization `L₃_aff τ`
  let L₃_0' : Aux (n₁ + n₂) →ₗ[ℝ] d.glued.Y := L₃_0
  let L₃_1' : Aux (n₁ + n₂) →ₗ[ℝ] d.glued.Y := L₃_1
  let L₃_aff : Interval → (Aux (n₁ + n₂) →ₗ[ℝ] d.glued.Y) :=
    fun τ => (1 - (τ : ℝ)) • L₃_0' + (τ : ℝ) • L₃_1'
  have hL₃_zero : L₃_aff 0 = L₃_0' := by ext a; simp [L₃_aff]
  have hL₃_one : L₃_aff 1 = L₃_1' := by ext a; simp [L₃_aff]
  -- `L₃_aff τ` satisfies `IsGluedStab d (affineStab C₁ C₁' τ) (affineStab C₂ C₂' τ) (L₃_aff τ) e`
  have hL₃_glued : ∀ (τ : Interval),
      IsGluedStab d (affineStab C₁ C₁' τ) (affineStab C₂ C₂' τ) (L₃_aff τ) e := by
    intro τ
    refine ⟨?_, fun _ _ _ => rfl, ?_⟩
    · intro a
      obtain ⟨η₀, hη₀, R₀, hR₀⟩ := h0_stab.1 a
      obtain ⟨η₁, hη₁, R₁, hR₁⟩ := h1_stab.1 a
      refine ⟨(1 - (τ : ℝ)) • η₀ + (τ : ℝ) • η₁,
        d.glued.tgt.isRealization.rel_add _ _ _ _
          (d.glued.tgt.isRealization.rel_smul _ _ _ hη₀)
          (d.glued.tgt.isRealization.rel_smul _ _ _ hη₁),
        max R₀ R₁, fun y hy => ?_⟩
      change (1 - (τ : ℝ)) • η₀ y + (τ : ℝ) • η₁ y = 0
      rw [hR₀ y ((le_max_left R₀ R₁).trans hy), hR₁ y ((le_max_right R₀ R₁).trans hy),
        smul_zero, smul_zero, add_zero]
    · intro a₁ a₂ η₁ η₂ hη₁ hη₂
      obtain ⟨η₁₀, hη₁₀⟩ := m₁.tgt.isRealization.exists_rep ((C₁.addZero C₁'.n).L a₁)
      obtain ⟨η₁₁, hη₁₁⟩ := m₁.tgt.isRealization.exists_rep ((C₁.append C₁').L a₁)
      obtain ⟨η₂₀, hη₂₀⟩ := m₂.tgt.isRealization.exists_rep ((C₂.addZero C₂'.n).L a₂)
      obtain ⟨η₂₁, hη₂₁⟩ := m₂.tgt.isRealization.exists_rep ((C₂.append C₂').L a₂)
      obtain ⟨η₃₀, hη₃₀, hae₃₀⟩ := h0_stab.2.2 a₁ a₂ η₁₀ η₂₀ hη₁₀ hη₂₀
      obtain ⟨η₃₁, hη₃₁, hae₃₁⟩ := h1_stab.2.2 a₁ a₂ η₁₁ η₂₁ hη₁₁ hη₂₁
      have hrel₁ : m₁.tgt.rel ((affineStab C₁ C₁' τ).L a₁)
          ((1 - (τ : ℝ)) • η₁₀ + (τ : ℝ) • η₁₁) :=
        m₁.tgt.isRealization.rel_add _ _ _ _
          (m₁.tgt.isRealization.rel_smul _ _ _ hη₁₀)
          (m₁.tgt.isRealization.rel_smul _ _ _ hη₁₁)
      have hrel₂ : m₂.tgt.rel ((affineStab C₂ C₂' τ).L a₂)
          ((1 - (τ : ℝ)) • η₂₀ + (τ : ℝ) • η₂₁) :=
        m₂.tgt.isRealization.rel_add _ _ _ _
          (m₂.tgt.isRealization.rel_smul _ _ _ hη₂₀)
          (m₂.tgt.isRealization.rel_smul _ _ _ hη₂₁)
      have hae₁ : AEEqOnPlane ((1 - (τ : ℝ)) • η₁₀ + (τ : ℝ) • η₁₁) η₁ :=
        targetModel_rel_ae_eq m₁.tgt hrel₁ hη₁
      have hae₂ : AEEqOnPlane ((1 - (τ : ℝ)) • η₂₀ + (τ : ℝ) • η₂₁) η₂ :=
        targetModel_rel_ae_eq m₂.tgt hrel₂ hη₂
      have hae₁_sh : AEEqOnPlane
          (fun y => ((1 - (τ : ℝ)) • η₁₀ + (τ : ℝ) • η₁₁) (y + d.shift))
          (fun y => η₁ (y + d.shift)) :=
        ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.ae_shift
          d.shift hae₁
      have hae₂_sh : AEEqOnPlane
          (fun y => ((1 - (τ : ℝ)) • η₂₀ + (τ : ℝ) • η₂₁) (y - d.shift))
          (fun y => η₂ (y - d.shift)) := by
        simpa [sub_eq_add_neg] using
          ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.ae_shift
            (-d.shift) hae₂
      refine ⟨(1 - (τ : ℝ)) • η₃₀ + (τ : ℝ) • η₃₁,
        d.glued.tgt.isRealization.rel_add _ _ _ _
          (d.glued.tgt.isRealization.rel_smul _ _ _ hη₃₀)
          (d.glued.tgt.isRealization.rel_smul _ _ _ hη₃₁), ?_⟩
      filter_upwards [hae₃₀, hae₃₁, hae₁_sh, hae₂_sh] with y hy₀ hy₁ h1y h2y
      simp only [Pi.add_apply, Pi.smul_apply] at h1y h2y ⊢
      rw [hy₀, hy₁, ← h1y, ← h2y]
      simp only [smul_add, smul_comm (floerCut _)]
      abel
  -- Embedding of base auxiliary coordinates `Aux (C₁.n + C₂.n) → Aux (n₁ + n₂)`
  let embedAux : Aux (C₁.n + C₂.n) →L[ℝ] Aux (n₁ + n₂) :=
    auxToCLM
      (e.toLinearMap.comp
        (((padAuxCLM C₁.n C₁'.n).toLinearMap.prodMap
          (padAuxCLM C₂.n C₂'.n).toLinearMap).comp e_base.symm.toLinearMap))
  have hembed_L₃ : ∀ (τ : Interval) (a : Aux (C₁.n + C₂.n)),
      L₃_aff τ (embedAux a) = L₃_base a := by
    intro τ a
    let a₁ := (e_base.symm a).1
    let a₂ := (e_base.symm a).2
    have ha_eq : e_base.toLinearMap (a₁, a₂) = a := e_base.apply_symm_apply a
    let a₁0 : Aux n₁ := Fin.addCases (motive := fun _ => ℝ) a₁ (0 : Aux C₁'.n)
    let a₂0 : Aux n₂ := Fin.addCases (motive := fun _ => ℝ) a₂ (0 : Aux C₂'.n)
    have hL₁_eq : (affineStab C₁ C₁' τ).L a₁0 = C₁.L a₁ := by
      rw [affineStab_apply]
      have h1 : (fun i : Fin C₁.n => a₁0 (Fin.castAdd C₁'.n i)) = a₁ := by
        funext i; exact Fin.addCases_left i
      have h2 : (fun j : Fin C₁'.n => a₁0 (Fin.natAdd C₁.n j)) = 0 := by
        funext j; exact Fin.addCases_right j
      rw [h1, h2, map_zero, smul_zero, add_zero]
    have hL₂_eq : (affineStab C₂ C₂' τ).L a₂0 = C₂.L a₂ := by
      rw [affineStab_apply]
      have h1 : (fun i : Fin C₂.n => a₂0 (Fin.castAdd C₂'.n i)) = a₂ := by
        funext i; exact Fin.addCases_left i
      have h2 : (fun j : Fin C₂'.n => a₂0 (Fin.natAdd C₂.n j)) = 0 := by
        funext j; exact Fin.addCases_right j
      rw [h1, h2, map_zero, smul_zero, add_zero]
    obtain ⟨η₁, hη₁⟩ := m₁.tgt.isRealization.exists_rep (C₁.L a₁)
    obtain ⟨η₂, hη₂⟩ := m₂.tgt.isRealization.exists_rep (C₂.L a₂)
    obtain ⟨η₃_b, hη₃_b, hae_b⟩ := hbase_stab.2.2 a₁ a₂ η₁ η₂ hη₁ hη₂
    obtain ⟨η₃_t, hη₃_t, hae_t⟩ := (hL₃_glued τ).2.2
      a₁0 a₂0 η₁ η₂ (hL₁_eq.symm ▸ hη₁) (hL₂_eq.symm ▸ hη₂)
    rw [ha_eq] at hη₃_b
    exact targetModel_eq_of_ae d.glued.tgt hη₃_t hη₃_b
      (Filter.EventuallyEq.trans hae_t (Filter.EventuallyEq.symm hae_b))
  have hembed_inner : ∀ a : Aux (C₁.n + C₂.n),
      Istd.inner (embedAux a) (embedAux a) =
        (stdAuxInnerProduct (C₁.n + C₂.n)).inner a a := by
    intro a
    let a₁ := (e_base.symm a).1
    let a₂ := (e_base.symm a).2
    have ha_eq : a = Fin.addCases a₁ a₂ := by
      funext i
      have h1 : e_base.toLinearMap (a₁, a₂) = a := e_base.apply_symm_apply a
      rw [← h1]
      exact hbase_stab.2.1 a₁ a₂ i
    let z₁ : Aux n₁ := Fin.addCases (motive := fun _ => ℝ) a₁ (0 : Aux C₁'.n)
    let z₂ : Aux n₂ := Fin.addCases (motive := fun _ => ℝ) a₂ (0 : Aux C₂'.n)
    have hem : embedAux a = Fin.addCases z₁ z₂ := rfl
    rw [hem, stdAuxInner_addCases_eq, ha_eq, stdAuxInner_addCases_eq]
    congr 1
    · rw [Fin.sum_univ_add]
      have hz1L : ∀ i : Fin C₁.n, z₁ (Fin.castAdd C₁'.n i) = a₁ i := Fin.addCases_left
      have hz1R : ∀ j : Fin C₁'.n, z₁ (Fin.natAdd C₁.n j) = 0 := Fin.addCases_right
      simp [hz1L, hz1R]
    · rw [Fin.sum_univ_add]
      have hz2L : ∀ i : Fin C₂.n, z₂ (Fin.castAdd C₂'.n i) = a₂ i := Fin.addCases_left
      have hz2R : ∀ j : Fin C₂'.n, z₂ (Fin.natAdd C₂.n j) = 0 := Fin.addCases_right
      simp [hz2L, hz2R]
  -- Base right inverse from `hRightInv` gives uniform surjectivity & `L²`-bounded right inverse for all `τ`
  obtain ⟨hsurj_base, hrinv_base⟩ := hL_rinv L d hd hL2 hL_r L₃_base e_base hbase_stab
  have hsurj₃ : ∀ τ : Interval, Function.Surjective (stabilizedValue d.glued.op (L₃_aff τ)) := by
    intro τ y
    obtain ⟨⟨a, w⟩, h⟩ := hsurj_base y
    refine ⟨⟨embedAux a, w⟩, ?_⟩
    change L₃_aff τ (embedAux a) + d.glued.op w = y
    rw [hembed_L₃ τ a]
    exact h
  -- Construct global `SplitBy` right inverses `Q₁_pad, Q₂_pad, Q₃_pad` valid for ALL `τ : Interval`
  obtain ⟨Q₁_base, hQ₁_base⟩ := exists_right_inverse m₁.op m₁.fredholm C₁.L C₁.surj
  obtain ⟨Q₂_base, hQ₂_base⟩ := exists_right_inverse m₂.op m₂.fredholm C₂.L C₂.surj
  obtain ⟨Q₃_base, hQ₃_base⟩ := exists_right_inverse d.glued.op d.glued.fredholm L₃_base hsurj_base
  let Q₁_pad : m₁.Y →L[ℝ] Aux n₁ × m₁.W :=
    ((padAuxCLM C₁.n C₁'.n).prodMap (ContinuousLinearMap.id ℝ m₁.W)).comp Q₁_base
  let Q₂_pad : m₂.Y →L[ℝ] Aux n₂ × m₂.W :=
    ((padAuxCLM C₂.n C₂'.n).prodMap (ContinuousLinearMap.id ℝ m₂.W)).comp Q₂_base
  let Q₃_pad : d.glued.Y →L[ℝ] Aux (n₁ + n₂) × d.glued.W :=
    (embedAux.prodMap (ContinuousLinearMap.id ℝ d.glued.W)).comp Q₃_base
  have hcan₁ : ∀ τ : Interval, CanCorrect (augmented m₁.op (affineStab C₁ C₁' τ).L) Q₁_pad :=
    fun τ => (splitBy_pad_affineStab C₁ C₁' Q₁_base hQ₁_base τ).canCorrect
  have hcan₂ : ∀ τ : Interval, CanCorrect (augmented m₂.op (affineStab C₂ C₂' τ).L) Q₂_pad :=
    fun τ => (splitBy_pad_affineStab C₂ C₂' Q₂_base hQ₂_base τ).canCorrect
  have hcan₃ : ∀ τ : Interval, CanCorrect (augmented d.glued.op (L₃_aff τ)) Q₃_pad := by
    intro τ
    refine SplitBy.canCorrect (fun y => ?_)
    change L₃_aff τ (embedAux (Q₃_base y).1) + d.glued.op (Q₃_base y).2 = y
    rw [hembed_L₃ τ (Q₃_base y).1]
    exact hQ₃_base y
  -- `L₃_aff τ (e (a₁, a₂)) = L₃_1 (e (scaleR a₁, scaleR a₂))`
  have hL₃_scaleR : ∀ (τ : Interval) (a₁ : Aux n₁) (a₂ : Aux n₂),
      L₃_aff τ (e.toLinearMap (a₁, a₂)) =
        L₃_1 (e.toLinearMap (scaleR C₁.n C₁'.n τ a₁, scaleR C₂.n C₂'.n τ a₂)) := by
    intro τ a₁ a₂
    obtain ⟨η₁, hη₁⟩ := m₁.tgt.isRealization.exists_rep ((affineStab C₁ C₁' τ).L a₁)
    obtain ⟨η₂, hη₂⟩ := m₂.tgt.isRealization.exists_rep ((affineStab C₂ C₂' τ).L a₂)
    obtain ⟨η₃_t, hη₃_t, hae_t⟩ := (hL₃_glued τ).2.2 a₁ a₂ η₁ η₂ hη₁ hη₂
    obtain ⟨η₃_1, hη₃_1, hae_1⟩ := h1_stab.2.2
      (scaleR C₁.n C₁'.n τ a₁) (scaleR C₂.n C₂'.n τ a₂) η₁ η₂
      ((append_L_scaleR C₁ C₁' τ a₁).symm ▸ hη₁)
      ((append_L_scaleR C₂ C₂' τ a₂).symm ▸ hη₂)
    exact targetModel_eq_of_ae d.glued.tgt hη₃_t hη₃_1
      (Filter.EventuallyEq.trans hae_t (Filter.EventuallyEq.symm hae_1))
  -- Orthogonal projection `proj τ` and bijective kernel gluing `κ τ` for EVERY `τ : Interval`
  choose proj hproj_mem hproj_ortho using
    fun τ : Interval => exists_gluedL2Proj d hL2 Istd (L₃_aff τ)
  have hκ_bij : ∀ τ : Interval,
      let P : (stabilizedKernel m₁.op (affineStab C₁ C₁' τ).L ×
               stabilizedKernel m₂.op (affineStab C₂ C₂' τ).L) →ₗ[ℝ]
              stabilizedKernel d.glued.op (L₃_aff τ) :=
        { toFun := fun x =>
            ⟨proj τ (d.preglueKernel e (affineStab C₁ C₁' τ).L (affineStab C₂ C₂' τ).L x),
              hproj_mem τ _⟩
          map_add' := fun x y => Subtype.ext (by
            have hpre : d.preglueKernel e (affineStab C₁ C₁' τ).L (affineStab C₂ C₂' τ).L (x + y) =
                d.preglueKernel e (affineStab C₁ C₁' τ).L (affineStab C₂ C₂' τ).L x +
                d.preglueKernel e (affineStab C₁ C₁' τ).L (affineStab C₂ C₂' τ).L y := by
              unfold FloerGluingDiagram.preglueKernel
              exact Prod.ext
                (map_add e.toLinearMap (x.1.val.1, x.2.val.1) (y.1.val.1, y.2.val.1))
                (map_add d.preglue (x.1.val.2, x.2.val.2) (y.1.val.2, y.2.val.2))
            dsimp only
            rw [hpre, map_add]; rfl)
          map_smul' := fun c x => Subtype.ext (by
            have hpre : d.preglueKernel e (affineStab C₁ C₁' τ).L (affineStab C₂ C₂' τ).L (c • x) =
                c • d.preglueKernel e (affineStab C₁ C₁' τ).L (affineStab C₂ C₂' τ).L x := by
              unfold FloerGluingDiagram.preglueKernel
              exact Prod.ext
                (map_smul e.toLinearMap c (x.1.val.1, x.2.val.1))
                (map_smul d.preglue c (x.1.val.2, x.2.val.2))
            dsimp only
            rw [hpre, map_smul]; rfl) }
      Function.Bijective P := by
    intro τ P
    haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op (affineStab C₁ C₁' τ).L) :=
      stabilized_finite m₁.op _ m₁.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op (affineStab C₂ C₂' τ).L) :=
      stabilized_finite m₂.op _ m₂.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel d.glued.op (L₃_aff τ)) :=
      stabilized_finite d.glued.op _ d.glued.fredholm
    haveI : Module.Free ℝ (stabilizedKernel m₁.op (affineStab C₁ C₁' τ).L) :=
      Module.Free.of_divisionRing ℝ _
    haveI : Module.Free ℝ (stabilizedKernel m₂.op (affineStab C₂ C₂' τ).L) :=
      Module.Free.of_divisionRing ℝ _
    have hdim_eq :
        Module.finrank ℝ (stabilizedKernel m₁.op (affineStab C₁ C₁' τ).L ×
          stabilizedKernel m₂.op (affineStab C₂ C₂' τ).L) =
        Module.finrank ℝ (stabilizedKernel d.glued.op (L₃_aff τ)) := by
      have h1 := stabilized_dimension m₁.op (affineStab C₁ C₁' τ).L m₁.fredholm (affineStab C₁ C₁' τ).surj
      have h2 := stabilized_dimension m₂.op (affineStab C₂ C₂' τ).L m₂.fredholm (affineStab C₂ C₂' τ).surj
      have h3 := stabilized_dimension d.glued.op (L₃_aff τ) d.glued.fredholm (hsurj₃ τ)
      have hidx : operatorIndex d.glued.op = operatorIndex m₁.op + operatorIndex m₂.op :=
        Linear.IndexAdd.proved m₁ m₂ d.glued hm d.gluedClass
      rw [Module.finrank_prod]
      have hf1 : Module.finrank ℝ (Aux (affineStab C₁ C₁' τ).n) = n₁ := Module.finrank_fin_fun ℝ
      have hf2 : Module.finrank ℝ (Aux (affineStab C₂ C₂' τ).n) = n₂ := Module.finrank_fin_fun ℝ
      have hf3 : Module.finrank ℝ (Aux (n₁ + n₂)) = n₁ + n₂ := Module.finrank_fin_fun ℝ
      rw [hf1] at h1
      rw [hf2] at h2
      rw [hf3] at h3
      omega
    -- Show `P` is injective using `L2Lower` + `SurjDefect` + `hRightInv` via `scaleR`
    have hinj : Function.Injective P := by
      rw [injective_iff_map_eq_zero]
      intro x hxP
      by_contra hx0
      have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      -- Build `z ∈ K(C₁.append C₁') × K(C₂.append C₂')` via `scaleR τ`
      let a₁ : Aux n₁ := x.1.val.1
      let a₂ : Aux n₂ := x.2.val.1
      let z₁ : stabilizedKernel m₁.op (C₁.append C₁').L :=
        ⟨(scaleR C₁.n C₁'.n τ a₁, x.1.val.2), by
          change (C₁.append C₁').L (scaleR C₁.n C₁'.n τ a₁) + m₁.op x.1.val.2 = 0
          rw [append_L_scaleR]
          exact x.1.property⟩
      let z₂ : stabilizedKernel m₂.op (C₂.append C₂').L :=
        ⟨(scaleR C₂.n C₂'.n τ a₂, x.2.val.2), by
          change (C₂.append C₂').L (scaleR C₂.n C₂'.n τ a₂) + m₂.op x.2.val.2 = 0
          rw [append_L_scaleR]
          exact x.2.property⟩
      let z : stabilizedKernel m₁.op (C₁.append C₁').L ×
              stabilizedKernel m₂.op (C₂.append C₂').L := (z₁, z₂)
      let vx := d.preglueKernel e (affineStab C₁ C₁' τ).L (affineStab C₂ C₂' τ).L x
      let vz := d.preglueKernel e (C₁.append C₁').L (C₂.append C₂').L z
      -- `‖z‖ ≤ ‖x‖`
      have hz_le_x : ‖z‖ ≤ ‖x‖ := by
        rw [Prod.norm_def, Prod.norm_def]
        exact max_le_max
          (max_le_max (norm_scaleR_le C₁.n C₁'.n τ a₁) le_rfl)
          (max_le_max (norm_scaleR_le C₂.n C₂'.n τ a₂) le_rfl)
      -- Defect of `vx` under `L₃_aff τ` equals defect of `vz` under `L₃_1`
      have hdef_eq : stabilizedValue d.glued.op (L₃_aff τ) vx =
          stabilizedValue d.glued.op L₃_1 vz := by
        change L₃_aff τ (e.toLinearMap (a₁, a₂)) + d.glued.op (d.preglue (x.1.val.2, x.2.val.2)) =
          L₃_1 (e.toLinearMap (scaleR C₁.n C₁'.n τ a₁, scaleR C₂.n C₂'.n τ a₂)) +
            d.glued.op (d.preglue (x.1.val.2, x.2.val.2))
        rw [hL₃_scaleR τ a₁ a₂]
      obtain ⟨η, hη_rel, hη_supp, hη_norm⟩ := hL_def L d hd hL_d L₃_1 e h1_stab z
      obtain ⟨w_b, hw_b_eq, hw_b_norm⟩ := hrinv_base _ η hη_rel hη_supp
      let w_pad : Aux (n₁ + n₂) × d.glued.W := (embedAux w_b.1, w_b.2)
      have hw_pad_eq : stabilizedValue d.glued.op (L₃_aff τ) w_pad =
          stabilizedValue d.glued.op (L₃_aff τ) vx := by
        rw [hdef_eq]
        change L₃_aff τ (embedAux w_b.1) + d.glued.op w_b.2 = _
        rw [hembed_L₃ τ w_b.1]
        exact hw_b_eq
      have hvw_ker : vx - w_pad ∈ LinearMap.ker (augmented d.glued.op (L₃_aff τ)).toLinearMap := by
        change stabilizedValue d.glued.op (L₃_aff τ) (vx - w_pad) = 0
        rw [map_sub, hw_pad_eq, sub_self]
      -- Since `P x = 0`, `proj τ vx = 0`, so `vx` is `L²`-orthogonal to `vx - w_pad`
      have hproj0 : proj τ vx = 0 := congrArg Subtype.val hxP
      have hortho : gluedL2Inner d hL2 Istd vx (vx - w_pad) = 0 := by
        have h := hproj_ortho τ vx ⟨vx - w_pad, hvw_ker⟩
        simpa [hproj0] using h
      have hpyth : gluedL2NormSq d hL2 Istd vx ≤ gluedL2NormSq d hL2 Istd w_pad := by
        have hdecomp : w_pad = vx - (vx - w_pad) := by abel
        have hneg : gluedL2Inner d hL2 Istd vx (-(vx - w_pad)) = 0 := by
          rw [gluedL2Inner_symm, ← neg_one_smul ℝ, gluedL2Inner_smul_left, gluedL2Inner_symm,
            hortho, mul_zero]
        have hp := gluedL2NormSq_pythagoras d hL2 Istd vx (-(vx - w_pad)) hneg
        rw [← sub_eq_add_neg, ← hdecomp] at hp
        have hnn : 0 ≤ gluedL2NormSq d hL2 Istd (-(vx - w_pad)) :=
          gluedL2Inner_nonneg d hL2 Istd (-(vx - w_pad))
        linarith
      -- Upper bound on `gluedL2NormSq w_pad`
      have hw_upper : gluedL2NormSq d hL2 Istd w_pad ≤ (c₁ / 4) * ‖x‖ ^ 2 := by
        have hnorm_eq : gluedL2NormSq d hL2 Istd w_pad =
            gluedL2NormSq d hL2 (stdAuxInnerProduct (C₁.n + C₂.n)) w_b := by
          unfold gluedL2NormSq gluedL2Inner
          dsimp only [w_pad]
          rw [hembed_inner w_b.1]
        rw [hnorm_eq]
        have hη_nn : 0 ≤ gluingNeckFormNorm d A η := by
          unfold gluingNeckFormNorm chartSobolevNormVec
          exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        have hη_sq : (gluingNeckFormNorm d A η) ^ 2 ≤ (δ_err * ‖x‖) ^ 2 := by
          have h1 : gluingNeckFormNorm d A η ≤ δ_err * ‖x‖ :=
            hη_norm.trans (mul_le_mul_of_nonneg_left hz_le_x hδ_err_pos.le)
          exact pow_le_pow_left₀ hη_nn h1 2
        calc gluedL2NormSq d hL2 (stdAuxInnerProduct (C₁.n + C₂.n)) w_b
            ≤ C_rinv * (gluingNeckFormNorm d A η) ^ 2 := hw_b_norm
          _ ≤ C_rinv * (δ_err * ‖x‖) ^ 2 := mul_le_mul_of_nonneg_left hη_sq hC_rinv_pos.le
          _ = (C_rinv * δ_err ^ 2) * ‖x‖ ^ 2 := by ring
          _ = (c₁ / 4) * ‖x‖ ^ 2 := by rw [hδ_err_sq]
      -- Lower bound on `gluedL2NormSq vx` via `L2Lower` on `vz`
      have hvx_lower : c₁ * ‖x‖ ^ 2 ≤ gluedL2NormSq d hL2 Istd vx := by
        let extra : ℝ := (1 - (τ : ℝ) ^ 2) *
          ((∑ j : Fin C₁'.n, (a₁ (Fin.natAdd C₁.n j)) ^ 2) +
           (∑ j : Fin C₂'.n, (a₂ (Fin.natAdd C₂.n j)) ^ 2))
        have h1m : 0 ≤ 1 - (τ : ℝ) ^ 2 := by nlinarith [τ.2.1, τ.2.2]
        have hextra_nn : 0 ≤ extra :=
          mul_nonneg h1m (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have hvx_eq : gluedL2NormSq d hL2 Istd vx = gluedL2NormSq d hL2 Istd vz + extra := by
          unfold gluedL2NormSq gluedL2Inner
          dsimp only [vx, vz, FloerGluingDiagram.preglueKernel, e, Linear.Stab.auxAddEquiv]
          change Istd.inner (Fin.addCases a₁ a₂) (Fin.addCases a₁ a₂) + _ =
            Istd.inner (Fin.addCases (scaleR C₁.n C₁'.n τ a₁) (scaleR C₂.n C₂'.n τ a₂))
              (Fin.addCases (scaleR C₁.n C₁'.n τ a₁) (scaleR C₂.n C₂'.n τ a₂)) + _ + extra
          rw [stdAuxInner_addCases_eq, stdAuxInner_addCases_eq,
            sum_sq_scaleR_diff C₁.n C₁'.n τ a₁, sum_sq_scaleR_diff C₂.n C₂'.n τ a₂]
          dsimp only [extra]
          ring
        have hvz_low : c_app * ‖z‖ ^ 2 ≤ gluedL2NormSq d hL2 Istd vz :=
          hL_low L d hd hL2 hL_l e (fun _ _ _ => rfl) z
        have hx_sq_le : ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 + extra := by
          have ha₁_le : ‖a₁‖ ^ 2 ≤ ‖z‖ ^ 2 + extra := by
            have h1 := pi_norm_sq_le_scaleR C₁.n C₁'.n τ a₁
            have h2 : ‖scaleR C₁.n C₁'.n τ a₁‖ ≤ ‖z‖ :=
              (le_max_left _ _).trans (le_max_left _ _)
            have h2sq : ‖scaleR C₁.n C₁'.n τ a₁‖ ^ 2 ≤ ‖z‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h2 2
            have h3 : (1 - (τ : ℝ) ^ 2) * (∑ j : Fin C₁'.n, (a₁ (Fin.natAdd C₁.n j)) ^ 2) ≤ extra := by
              dsimp only [extra]
              have hnn : 0 ≤ ∑ j : Fin C₂'.n, (a₂ (Fin.natAdd C₂.n j)) ^ 2 :=
                Finset.sum_nonneg fun _ _ => sq_nonneg _
              nlinarith
            linarith
          have ha₂_le : ‖a₂‖ ^ 2 ≤ ‖z‖ ^ 2 + extra := by
            have h1 := pi_norm_sq_le_scaleR C₂.n C₂'.n τ a₂
            have h2 : ‖scaleR C₂.n C₂'.n τ a₂‖ ≤ ‖z‖ :=
              (le_max_left _ _).trans (le_max_right _ _)
            have h2sq : ‖scaleR C₂.n C₂'.n τ a₂‖ ^ 2 ≤ ‖z‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h2 2
            have h3 : (1 - (τ : ℝ) ^ 2) * (∑ j : Fin C₂'.n, (a₂ (Fin.natAdd C₂.n j)) ^ 2) ≤ extra := by
              dsimp only [extra]
              have hnn : 0 ≤ ∑ j : Fin C₁'.n, (a₁ (Fin.natAdd C₁.n j)) ^ 2 :=
                Finset.sum_nonneg fun _ _ => sq_nonneg _
              nlinarith
            linarith
          have hw₁_le : ‖x.1.val.2‖ ^ 2 ≤ ‖z‖ ^ 2 + extra := by
            have h2 : ‖x.1.val.2‖ ≤ ‖z‖ := (le_max_right _ _).trans (le_max_left _ _)
            linarith [pow_le_pow_left₀ (norm_nonneg _) h2 2]
          have hw₂_le : ‖x.2.val.2‖ ^ 2 ≤ ‖z‖ ^ 2 + extra := by
            have h2 : ‖x.2.val.2‖ ≤ ‖z‖ := (le_max_right _ _).trans (le_max_right _ _)
            linarith [pow_le_pow_left₀ (norm_nonneg _) h2 2]
          have hx_le : ‖x‖ ≤ Real.sqrt (‖z‖ ^ 2 + extra) := by
            rw [Prod.norm_def]
            refine max_le ?_ ?_
            · rw [← Submodule.norm_coe, Prod.norm_def]
              exact max_le
                ((Real.sqrt_sq (norm_nonneg a₁)).symm ▸ Real.sqrt_le_sqrt ha₁_le)
                ((Real.sqrt_sq (norm_nonneg x.1.val.2)).symm ▸ Real.sqrt_le_sqrt hw₁_le)
            · rw [← Submodule.norm_coe, Prod.norm_def]
              exact max_le
                ((Real.sqrt_sq (norm_nonneg a₂)).symm ▸ Real.sqrt_le_sqrt ha₂_le)
                ((Real.sqrt_sq (norm_nonneg x.2.val.2)).symm ▸ Real.sqrt_le_sqrt hw₂_le)
          calc ‖x‖ ^ 2 ≤ (Real.sqrt (‖z‖ ^ 2 + extra)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg x) hx_le 2
            _ = ‖z‖ ^ 2 + extra := Real.sq_sqrt (add_nonneg (sq_nonneg _) hextra_nn)
        calc c₁ * ‖x‖ ^ 2
            ≤ c₁ * (‖z‖ ^ 2 + extra) := mul_le_mul_of_nonneg_left hx_sq_le hc₁_pos.le
          _ = c₁ * ‖z‖ ^ 2 + c₁ * extra := by ring
          _ ≤ c_app * ‖z‖ ^ 2 + 1 * extra :=
                add_le_add
                  (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
                  (mul_le_mul_of_nonneg_right (min_le_right _ _) hextra_nn)
          _ ≤ gluedL2NormSq d hL2 Istd vz + extra := by linarith
          _ = gluedL2NormSq d hL2 Istd vx := hvx_eq.symm
      -- Contradiction: `c₁ * ‖x‖^2 ≤ (c₁ / 4) * ‖x‖^2` with `0 < c₁` and `0 < ‖x‖^2`
      have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_norm_pos
      nlinarith
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩
  -- Build the family of linear equivalences `κ_aff τ` and canonical `FloerStabilization` `S_aff τ`
  let κ_aff : ∀ τ : Interval,
      (stabilizedKernel m₁.op (affineStab C₁ C₁' τ).L ×
       stabilizedKernel m₂.op (affineStab C₂ C₂' τ).L) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op (L₃_aff τ) :=
    fun τ => LinearEquiv.ofBijective _ (hκ_bij τ)
  let S_aff : Interval → FloerStabilization d := fun τ =>
    { n₁ := n₁
      n₂ := n₂
      L₁ := (affineStab C₁ C₁' τ).L
      L₂ := (affineStab C₂ C₂' τ).L
      L₃ := L₃_aff τ
      surj₁ := (affineStab C₁ C₁' τ).surj
      surj₂ := (affineStab C₂ C₂' τ).surj
      surj₃ := hsurj₃ τ
      away₁ := (affineStab C₁ C₁' τ).away
      away₂ := (affineStab C₂ C₂' τ).away
      away₃ := (hL₃_glued τ).1
      e := e
      e_apply := fun _ _ _ => rfl
      Λ_glued := (hL₃_glued τ).2.2
      innerF := Istd.inner
      innerF_symm := Istd.symm
      innerF_nonneg := Istd.nonneg
      innerF_pos := Istd.pos
      kernel_le := fun _ _ => hL2.symm ▸ Submodule.mem_top
      proj := proj τ
      proj_mem := fun x => hproj_mem τ _
      proj_ortho := fun x z => hproj_ortho τ _ z }
  have hS_aff_glued : ∀ τ : Interval, (S_aff τ).Glued (κ_aff τ) := fun _ _ => rfl
  -- Compare `S₀` with `S_aff 0` and `S₁` with `S_aff 1` via `ChoiceIndep.Diagram.proved`?
  -- Wait: on the SAME diagram `d`, compare `Φ₀` and `Φ₁` via `Formula.proved` on `S_aff 0` and `S_aff 1`!
  obtain ⟨Φ_a0, hΦ_a0, _⟩ := Formula.proved d (S_aff 0) (κ_aff 0)
  obtain ⟨Φ_a1, hΦ_a1, _⟩ := Formula.proved d (S_aff 1) (κ_aff 1)
  -- First show `Φ_a0 = Φ_a1` via `AuxHomotopy` + Gram matrix continuity on finite-dimensional `E_big`
  have hΦ_hom : Φ_a0 = Φ_a1 := by
    let M₁ : Interval → (Aux n₁ →L[ℝ] m₁.Y) := fun τ => auxToCLM (affineStab C₁ C₁' τ).L
    let M₂ : Interval → (Aux n₂ →L[ℝ] m₂.Y) := fun τ => auxToCLM (affineStab C₂ C₂' τ).L
    let M₃ : Interval → (Aux (n₁ + n₂) →L[ℝ] d.glued.Y) := fun τ => auxToCLM (L₃_aff τ)
    have hM₁_cont : Continuous M₁ := by
      have h : M₁ = fun τ : Interval =>
          (1 - (τ : ℝ)) • auxToCLM (n := n₁) (C₁.addZero C₁'.n).L +
          (τ : ℝ) • auxToCLM (n := n₁) (C₁.append C₁').L := by
        funext τ; ext a; rfl
      rw [h]
      exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have hM₂_cont : Continuous M₂ := by
      have h : M₂ = fun τ : Interval =>
          (1 - (τ : ℝ)) • auxToCLM (n := n₂) (C₂.addZero C₂'.n).L +
          (τ : ℝ) • auxToCLM (n := n₂) (C₂.append C₂').L := by
        funext τ; ext a; rfl
      rw [h]
      exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have hM₃_cont : Continuous M₃ := by
      have h : M₃ = fun τ : Interval =>
          (1 - (τ : ℝ)) • auxToCLM L₃_0' +
          (τ : ℝ) • auxToCLM L₃_1' := by
        funext τ; ext a; rfl
      rw [h]
      exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    -- Kernel moves along `τ ∈ [0, 1]`
    let mv₁ : ∀ τ : Interval,
        stabilizedKernel m₁.op (M₁ 0).toLinearMap ≃ₗ[ℝ]
        stabilizedKernel m₁.op (M₁ τ).toLinearMap :=
      fun τ => auxKernelMove m₁.op (M₁ 0).toLinearMap (M₁ τ).toLinearMap Q₁_pad (hcan₁ 0) (hcan₁ τ)
    let mv₂ : ∀ τ : Interval,
        stabilizedKernel m₂.op (M₂ 0).toLinearMap ≃ₗ[ℝ]
        stabilizedKernel m₂.op (M₂ τ).toLinearMap :=
      fun τ => auxKernelMove m₂.op (M₂ 0).toLinearMap (M₂ τ).toLinearMap Q₂_pad (hcan₂ 0) (hcan₂ τ)
    let mv₃ : ∀ τ : Interval,
        stabilizedKernel d.glued.op (M₃ 0).toLinearMap ≃ₗ[ℝ]
        stabilizedKernel d.glued.op (M₃ τ).toLinearMap :=
      fun τ => auxKernelMove d.glued.op (M₃ 0).toLinearMap (M₃ τ).toLinearMap Q₃_pad (hcan₃ 0) (hcan₃ τ)
    -- Continuity of `mv₁, mv₂, mv₃` in `τ`
    obtain ⟨_, _, hproj₁_cont, _⟩ := correctionAnalysis (Aux n₁ × m₁.W) m₁.Y
    obtain ⟨_, _, hproj₂_cont, _⟩ := correctionAnalysis (Aux n₂ × m₂.W) m₂.Y
    obtain ⟨_, _, hproj₃_cont, _⟩ := correctionAnalysis (Aux (n₁ + n₂) × d.glued.W) d.glued.Y
    have haug₁_cont : Continuous fun τ : Interval => augmented m₁.op (M₁ τ).toLinearMap := by
      have h : (fun τ : Interval => augmented m₁.op (M₁ τ).toLinearMap) =
          fun τ => (M₁ τ).comp (ContinuousLinearMap.fst ℝ (Aux n₁) m₁.W) +
            m₁.op.comp (ContinuousLinearMap.snd ℝ (Aux n₁) m₁.W) := by
        funext τ; exact ContinuousLinearMap.ext fun _ => rfl
      rw [h]; exact (hM₁_cont.clm_comp continuous_const).add continuous_const
    have haug₂_cont : Continuous fun τ : Interval => augmented m₂.op (M₂ τ).toLinearMap := by
      have h : (fun τ : Interval => augmented m₂.op (M₂ τ).toLinearMap) =
          fun τ => (M₂ τ).comp (ContinuousLinearMap.fst ℝ (Aux n₂) m₂.W) +
            m₂.op.comp (ContinuousLinearMap.snd ℝ (Aux n₂) m₂.W) := by
        funext τ; exact ContinuousLinearMap.ext fun _ => rfl
      rw [h]; exact (hM₂_cont.clm_comp continuous_const).add continuous_const
    have haug₃_cont : Continuous fun τ : Interval => augmented d.glued.op (M₃ τ).toLinearMap := by
      have h : (fun τ : Interval => augmented d.glued.op (M₃ τ).toLinearMap) =
          fun τ => (M₃ τ).comp (ContinuousLinearMap.fst ℝ (Aux (n₁ + n₂)) d.glued.W) +
            d.glued.op.comp (ContinuousLinearMap.snd ℝ (Aux (n₁ + n₂)) d.glued.W) := by
        funext τ; exact ContinuousLinearMap.ext fun _ => rfl
      rw [h]; exact (hM₃_cont.clm_comp continuous_const).add continuous_const
    have hmv₁_cont : ∀ x : stabilizedKernel m₁.op (M₁ 0).toLinearMap,
        Continuous fun τ : Interval => (mv₁ τ x).val :=
      fun _ => (hproj₁_cont.comp_continuous (haug₁_cont.prod_mk continuous_const) hcan₁).clm_apply
        continuous_const
    have hmv₂_cont : ∀ x : stabilizedKernel m₂.op (M₂ 0).toLinearMap,
        Continuous fun τ : Interval => (mv₂ τ x).val :=
      fun _ => (hproj₂_cont.comp_continuous (haug₂_cont.prod_mk continuous_const) hcan₂).clm_apply
        continuous_const
    have hmv₃_cont : ∀ x : stabilizedKernel d.glued.op (M₃ 0).toLinearMap,
        Continuous fun τ : Interval => (mv₃ τ x).val :=
      fun _ => (hproj₃_cont.comp_continuous (haug₃_cont.prod_mk continuous_const) hcan₃).clm_apply
        continuous_const
    -- Single fixed finite-dimensional subspace `E_big ⊆ Aux (n₁ + n₂) × d.glued.W` containing
    -- all `K₃(τ)` and all `d.preglueKernel` of `K₁(τ) × K₂(τ)`
    let W₁_fin : Submodule ℝ m₁.W :=
      Submodule.comap m₁.op.toLinearMap
        (LinearMap.range (C₁.addZero C₁'.n).L ⊔ LinearMap.range (C₁.append C₁').L)
    let W₂_fin : Submodule ℝ m₂.W :=
      Submodule.comap m₂.op.toLinearMap
        (LinearMap.range (C₂.addZero C₂'.n).L ⊔ LinearMap.range (C₂.append C₂').L)
    let W₃_ker : Submodule ℝ d.glued.W :=
      Submodule.comap d.glued.op.toLinearMap (LinearMap.range L₃_0 ⊔ LinearMap.range L₃_1)
    haveI : FiniteDimensional ℝ W₁_fin :=
      finiteDimensional_comap_sup m₁.op m₁.fredholm (C₁.addZero C₁'.n).L (C₁.append C₁').L
    haveI : FiniteDimensional ℝ W₂_fin :=
      finiteDimensional_comap_sup m₂.op m₂.fredholm (C₂.addZero C₂'.n).L (C₂.append C₂').L
    haveI : FiniteDimensional ℝ W₃_ker :=
      finiteDimensional_comap_sup d.glued.op d.glued.fredholm L₃_0 L₃_1
    haveI : FiniteDimensional ℝ ↥(W₁_fin.prod W₂_fin) :=
      Module.Finite.equiv (submoduleProdEquiv W₁_fin W₂_fin)
    let W₃_pre : Submodule ℝ d.glued.W := Submodule.map d.preglue (W₁_fin.prod W₂_fin)
    haveI : FiniteDimensional ℝ W₃_pre := Module.Finite.map _ d.preglue
    let W₃_big : Submodule ℝ d.glued.W := W₃_ker ⊔ W₃_pre
    haveI : FiniteDimensional ℝ W₃_big := Submodule.finiteDimensional_sup _ _
    let E_big : Submodule ℝ (Aux (n₁ + n₂) × d.glued.W) :=
      (⊤ : Submodule ℝ (Aux (n₁ + n₂))).prod W₃_big
    haveI : FiniteDimensional ℝ E_big := by
      haveI : FiniteDimensional ℝ (⊤ : Submodule ℝ (Aux (n₁ + n₂))) :=
        FiniteDimensional.of_injective (⊤ : Submodule ℝ (Aux (n₁ + n₂))).subtype Subtype.val_injective
      exact Module.Finite.equiv (submoduleProdEquiv _ _)
    have hK₃_mem : ∀ (τ : Interval) (z : stabilizedKernel d.glued.op (L₃_aff τ)), z.val ∈ E_big := by
      intro τ z
      refine ⟨Submodule.mem_top, Submodule.mem_sup_left ?_⟩
      change d.glued.op z.val.2 ∈ LinearMap.range L₃_0 ⊔ LinearMap.range L₃_1
      have hz : L₃_aff τ z.val.1 + d.glued.op z.val.2 = 0 := z.property
      have heq : d.glued.op z.val.2 =
          (-((1 - (τ : ℝ)) • L₃_0 z.val.1)) + (-((τ : ℝ) • L₃_1 z.val.1)) := by
        have h1 : d.glued.op z.val.2 = -(L₃_aff τ z.val.1) := eq_neg_of_add_eq_zero_right hz
        rw [h1]; change -((1 - (τ : ℝ)) • L₃_0 z.val.1 + (τ : ℝ) • L₃_1 z.val.1) = _
        abel
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨z.val.1, rfl⟩)))
        (Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨z.val.1, rfl⟩)))
    have hpre_mem : ∀ (τ : Interval)
        (x : stabilizedKernel m₁.op (affineStab C₁ C₁' τ).L ×
             stabilizedKernel m₂.op (affineStab C₂ C₂' τ).L),
        d.preglueKernel e (affineStab C₁ C₁' τ).L (affineStab C₂ C₂' τ).L x ∈ E_big := by
      intro τ x
      refine ⟨Submodule.mem_top, Submodule.mem_sup_right ?_⟩
      refine ⟨(x.1.val.2, x.2.val.2), ⟨?_, ?_⟩, rfl⟩
      · change m₁.op x.1.val.2 ∈
          LinearMap.range (C₁.addZero C₁'.n).L ⊔ LinearMap.range (C₁.append C₁').L
        have h1 : m₁.op x.1.val.2 = -((affineStab C₁ C₁' τ).L x.1.val.1) :=
          eq_neg_of_add_eq_zero_right x.1.property
        rw [h1]
        change -((1 - (τ : ℝ)) • (C₁.addZero C₁'.n).L x.1.val.1 +
          (τ : ℝ) • (C₁.append C₁').L x.1.val.1) ∈ _
        rw [neg_add]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨x.1.val.1, rfl⟩)))
          (Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨x.1.val.1, rfl⟩)))
      · change m₂.op x.2.val.2 ∈
          LinearMap.range (C₂.addZero C₂'.n).L ⊔ LinearMap.range (C₂.append C₂').L
        have h2 : m₂.op x.2.val.2 = -((affineStab C₂ C₂' τ).L x.2.val.1) :=
          eq_neg_of_add_eq_zero_right x.2.property
        rw [h2]
        change -((1 - (τ : ℝ)) • (C₂.addZero C₂'.n).L x.2.val.1 +
          (τ : ℝ) • (C₂.append C₂').L x.2.val.1) ∈ _
        rw [neg_add]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨x.2.val.1, rfl⟩)))
          (Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨x.2.val.1, rfl⟩)))
    -- Continuity of `τ ↦ d.preglueKernel e ... (mv₁ τ x₁, mv₂ τ x₂)`
    have hpre_cont : ∀ x : stabilizedKernel m₁.op (M₁ 0).toLinearMap ×
        stabilizedKernel m₂.op (M₂ 0).toLinearMap,
        Continuous fun τ : Interval =>
          d.preglueKernel e (M₁ τ).toLinearMap (M₂ τ).toLinearMap (mv₁ τ x.1, mv₂ τ x.2) := by
      intro x
      have h1 := hmv₁_cont x.1
      have h2 := hmv₂_cont x.2
      have haux : Continuous fun τ : Interval =>
          e.toLinearMap ((mv₁ τ x.1).val.1, (mv₂ τ x.2).val.1) := by
        refine continuous_pi fun i => ?_
        refine Fin.addCases (motive := fun j => Continuous fun τ : Interval =>
          e.toLinearMap ((mv₁ τ x.1).val.1, (mv₂ τ x.2).val.1) j) ?_ ?_ i
        · intro j
          have hcj : (fun τ : Interval =>
              e.toLinearMap ((mv₁ τ x.1).val.1, (mv₂ τ x.2).val.1) (Fin.castAdd n₂ j)) =
              fun τ => (mv₁ τ x.1).val.1 j := by
            funext τ
            change Fin.addCases (motive := fun _ => ℝ) (mv₁ τ x.1).val.1 (mv₂ τ x.2).val.1
              (Fin.castAdd n₂ j) = _
            exact Fin.addCases_left j
          rw [hcj]
          exact (continuous_apply j).comp h1.fst
        · intro j
          have hcj : (fun τ : Interval =>
              e.toLinearMap ((mv₁ τ x.1).val.1, (mv₂ τ x.2).val.1) (Fin.natAdd n₁ j)) =
              fun τ => (mv₂ τ x.2).val.1 j := by
            funext τ
            change Fin.addCases (motive := fun _ => ℝ) (mv₁ τ x.1).val.1 (mv₂ τ x.2).val.1
              (Fin.natAdd n₁ j) = _
            exact Fin.addCases_right j
          rw [hcj]
          exact (continuous_apply j).comp h2.fst
      -- Expand `d.preglue` in finite bases of `W₁_fin` and `W₂_fin` (avoids `T2Space` on products)
      have hsec : Continuous fun τ : Interval =>
          d.preglue ((mv₁ τ x.1).val.2, (mv₂ τ x.2).val.2) := by
        let g₁ : Interval → W₁_fin := fun τ =>
          ⟨(mv₁ τ x.1).val.2, by
            change m₁.op (mv₁ τ x.1).val.2 ∈
              LinearMap.range (C₁.addZero C₁'.n).L ⊔ LinearMap.range (C₁.append C₁').L
            have hx1 : m₁.op (mv₁ τ x.1).val.2 = -((affineStab C₁ C₁' τ).L (mv₁ τ x.1).val.1) :=
              eq_neg_of_add_eq_zero_right (mv₁ τ x.1).property
            rw [hx1]
            change -((1 - (τ : ℝ)) • (C₁.addZero C₁'.n).L (mv₁ τ x.1).val.1 +
              (τ : ℝ) • (C₁.append C₁').L (mv₁ τ x.1).val.1) ∈ _
            rw [neg_add]
            exact Submodule.add_mem _
              (Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨_, rfl⟩)))
              (Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨_, rfl⟩)))⟩
        let g₂ : Interval → W₂_fin := fun τ =>
          ⟨(mv₂ τ x.2).val.2, by
            change m₂.op (mv₂ τ x.2).val.2 ∈
              LinearMap.range (C₂.addZero C₂'.n).L ⊔ LinearMap.range (C₂.append C₂').L
            have hx2 : m₂.op (mv₂ τ x.2).val.2 = -((affineStab C₂ C₂' τ).L (mv₂ τ x.2).val.1) :=
              eq_neg_of_add_eq_zero_right (mv₂ τ x.2).property
            rw [hx2]
            change -((1 - (τ : ℝ)) • (C₂.addZero C₂'.n).L (mv₂ τ x.2).val.1 +
              (τ : ℝ) • (C₂.append C₂').L (mv₂ τ x.2).val.1) ∈ _
            rw [neg_add]
            exact Submodule.add_mem _
              (Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨_, rfl⟩)))
              (Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨_, rfl⟩)))⟩
        haveI : Module.Free ℝ W₁_fin := Module.Free.of_divisionRing ℝ _
        haveI : Module.Free ℝ W₂_fin := Module.Free.of_divisionRing ℝ _
        have hT2 : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Submodule ℝ X),
            T2Space S := by
          intro X _ _ S
          refine ⟨fun x y hxy => ?_⟩
          have hpos : 0 < dist x.val y.val := dist_pos.2 (Subtype.coe_ne_coe.2 hxy)
          refine ⟨Subtype.val ⁻¹' Metric.ball x.val (dist x.val y.val / 2),
            Subtype.val ⁻¹' Metric.ball y.val (dist x.val y.val / 2),
            Metric.isOpen_ball.preimage continuous_subtype_val,
            Metric.isOpen_ball.preimage continuous_subtype_val,
            Metric.mem_ball_self (half_pos hpos), Metric.mem_ball_self (half_pos hpos), ?_⟩
          rw [Set.disjoint_left]
          intro z hzx hzy
          have h1 : dist z.val x.val < dist x.val y.val / 2 := hzx
          have h2 : dist z.val y.val < dist x.val y.val / 2 := hzy
          have h3 := dist_triangle_left x.val y.val z.val
          linarith
        haveI : T2Space W₁_fin := hT2 m₁.W W₁_fin
        haveI : T2Space W₂_fin := hT2 m₂.W W₂_fin
        let b₁ := Module.finBasis ℝ W₁_fin
        let b₂ := Module.finBasis ℝ W₂_fin
        have hg₁_cont : Continuous g₁ := continuous_induced_rng.2 h1.snd
        have hg₂_cont : Continuous g₂ := continuous_induced_rng.2 h2.snd
        have hsec_eq : (fun τ : Interval => d.preglue ((mv₁ τ x.1).val.2, (mv₂ τ x.2).val.2)) =
            fun τ => (∑ i, b₁.repr (g₁ τ) i • d.preglue ((b₁ i).val, 0)) +
                     (∑ j, b₂.repr (g₂ τ) j • d.preglue (0, (b₂ j).val)) := by
          funext τ
          have hsplit : ((mv₁ τ x.1).val.2, (mv₂ τ x.2).val.2) =
              ((g₁ τ).val, (0 : m₂.W)) + ((0 : m₁.W), (g₂ τ).val) := by
            ext <;> simp [g₁, g₂]
          rw [hsplit, map_add]
          congr 1
          · have h1r : (g₁ τ).val = ∑ i, b₁.repr (g₁ τ) i • (b₁ i).val := by
              simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
                congrArg Subtype.val (b₁.sum_repr (g₁ τ)).symm
            rw [h1r]
            have hpair : (∑ i, b₁.repr (g₁ τ) i • (b₁ i).val, (0 : m₂.W)) =
                ∑ i, b₁.repr (g₁ τ) i • ((b₁ i).val, (0 : m₂.W)) := by
              ext <;> simp [Prod.fst_sum, Prod.snd_sum]
            rw [hpair, map_sum]
            exact Finset.sum_congr rfl fun i _ => map_smul d.preglue _ _
          · have h2r : (g₂ τ).val = ∑ j, b₂.repr (g₂ τ) j • (b₂ j).val := by
              simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
                congrArg Subtype.val (b₂.sum_repr (g₂ τ)).symm
            rw [h2r]
            have hpair : ((0 : m₁.W), ∑ j, b₂.repr (g₂ τ) j • (b₂ j).val) =
                ∑ j, b₂.repr (g₂ τ) j • ((0 : m₁.W), (b₂ j).val) := by
              ext <;> simp [Prod.fst_sum, Prod.snd_sum]
            rw [hpair, map_sum]
            exact Finset.sum_congr rfl fun j _ => map_smul d.preglue _ _
        rw [hsec_eq]
        refine (continuous_finset_sum _ fun i _ => ?_).add (continuous_finset_sum _ fun j _ => ?_)
        · exact ((LinearMap.continuous_of_finiteDimensional
            ((Finsupp.lapply i).comp b₁.repr.toLinearMap)).comp hg₁_cont).smul continuous_const
        · exact ((LinearMap.continuous_of_finiteDimensional
            ((Finsupp.lapply j).comp b₂.repr.toLinearMap)).comp hg₂_cont).smul continuous_const
      exact haux.prod_mk hsec
    -- Gram matrix argument for `0 < LinearMap.det (T 1).toLinearMap`
    haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op (M₁ 0).toLinearMap) :=
      stabilized_finite m₁.op _ m₁.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op (M₂ 0).toLinearMap) :=
      stabilized_finite m₂.op _ m₂.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel d.glued.op (M₃ 0).toLinearMap) :=
      stabilized_finite d.glued.op _ d.glued.fredholm
    haveI : Module.Free ℝ (stabilizedKernel m₁.op (M₁ 0).toLinearMap) :=
      Module.Free.of_divisionRing ℝ _
    haveI : Module.Free ℝ (stabilizedKernel m₂.op (M₂ 0).toLinearMap) :=
      Module.Free.of_divisionRing ℝ _
    haveI : Module.Free ℝ (stabilizedKernel d.glued.op (M₃ 0).toLinearMap) :=
      Module.Free.of_divisionRing ℝ _
    let k₁₀ : Frame (stabilizedKernel m₁.op (M₁ 0).toLinearMap) := Module.finBasis ℝ _
    let k₂₀ : Frame (stabilizedKernel m₂.op (M₂ 0).toLinearMap) := Module.finBasis ℝ _
    let f₁ : Frame (Aux n₁) := Module.finBasis ℝ _
    let f₂ : Frame (Aux n₂) := Module.finBasis ℝ _
    let K_src := stabilizedKernel m₁.op (M₁ 0).toLinearMap ×
      stabilizedKernel m₂.op (M₂ 0).toLinearMap
    haveI : Module.Free ℝ K_src := Module.Free.of_divisionRing ℝ _
    let u : Frame K_src := Module.finBasis ℝ K_src
    let dimK : ℕ := Module.finrank ℝ K_src
    let eK : Fin dimK → stabilizedKernel d.glued.op (M₃ 0).toLinearMap := fun j => κ_aff 0 (u j)
    let T_lin : Interval → (K_src ≃ₗ[ℝ] K_src) := fun τ =>
      (((mv₁ τ).prod (mv₂ τ)).trans (κ_aff τ)).trans ((mv₃ τ).symm.trans (κ_aff 0).symm)
    let G : Interval → Matrix (Fin dimK) (Fin dimK) ℝ := fun τ j i =>
      gluedL2Inner d hL2 Istd (mv₃ τ (eK i)).val (mv₃ τ (eK j)).val
    let R : Interval → Matrix (Fin dimK) (Fin dimK) ℝ := fun τ j i =>
      gluedL2Inner d hL2 Istd
        (d.preglueKernel e (M₁ τ).toLinearMap (M₂ τ).toLinearMap
          (mv₁ τ (u i).1, mv₂ τ (u i).2))
        (mv₃ τ (eK j)).val
    have hG_cont : Continuous G := by
      refine continuous_pi fun j => continuous_pi fun i => ?_
      exact continuous_bilin_on_finDim E_big (gluedL2Inner d hL2 Istd)
        (gluedL2Inner_add_left d hL2 Istd) (gluedL2Inner_smul_left d hL2 Istd)
        (gluedL2Inner_add_right d hL2 Istd)
        (fun c a b => by rw [gluedL2Inner_symm, gluedL2Inner_smul_left, gluedL2Inner_symm])
        (hmv₃_cont (eK i)) (hmv₃_cont (eK j))
        (fun τ => hK₃_mem τ (mv₃ τ (eK i))) (fun τ => hK₃_mem τ (mv₃ τ (eK j)))
    have hR_cont : Continuous R := by
      refine continuous_pi fun j => continuous_pi fun i => ?_
      exact continuous_bilin_on_finDim E_big (gluedL2Inner d hL2 Istd)
        (gluedL2Inner_add_left d hL2 Istd) (gluedL2Inner_smul_left d hL2 Istd)
        (gluedL2Inner_add_right d hL2 Istd)
        (fun c a b => by rw [gluedL2Inner_symm, gluedL2Inner_smul_left, gluedL2Inner_symm])
        (hpre_cont (u i)) (hmv₃_cont (eK j))
        (fun τ => hpre_mem τ (mv₁ τ (u i).1, mv₂ τ (u i).2))
        (fun τ => hK₃_mem τ (mv₃ τ (eK j)))
    have hG_det_ne : ∀ τ : Interval, (G τ).det ≠ 0 := by
      intro τ hdet0
      obtain ⟨c, hc_ne, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
      have hdot0 : dotProduct c ((G τ).mulVec c) = 0 := by rw [hmul0, dotProduct_zero]
      let w_sum : Aux (n₁ + n₂) × d.glued.W := ∑ j : Fin dimK, c j • (mv₃ τ (eK j)).val
      have hB_eq : gluedL2Inner d hL2 Istd w_sum w_sum = 0 := by
        rw [gluedL2Inner_sum_left]
        have h1 : (∑ j : Fin dimK, gluedL2Inner d hL2 Istd (c j • (mv₃ τ (eK j)).val) w_sum) =
            dotProduct c ((G τ).mulVec c) := by
          simp only [dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [gluedL2Inner_smul_left, gluedL2Inner_symm, gluedL2Inner_sum_left]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [gluedL2Inner_smul_left]
          dsimp only [G]
          ring
        rw [h1, hdot0]
      have hw0 : w_sum = 0 := (gluedL2Inner_pos d hL2 Istd w_sum).mp hB_eq
      have hker0 : (∑ j : Fin dimK, c j • mv₃ τ (eK j)) = 0 := by
        apply Subtype.ext
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using hw0
      have hu0 : (∑ j : Fin dimK, c j • u j) = 0 := by
        apply ((κ_aff 0).trans (mv₃ τ)).injective
        rw [map_zero, map_sum]
        simpa only [_root_.map_smul, LinearEquiv.trans_apply] using hker0
      have hc0 : c = 0 := by
        funext j
        have := congrArg (fun x => u.repr x j) hu0
        simpa [map_sum, _root_.map_smul, u.repr_self, Finsupp.single_apply] using this
      exact hc_ne hc0
    have hdet_eq : ∀ τ : Interval,
        LinearMap.det (T_lin τ).toLinearMap = (R τ).det / (G τ).det := by
      intro τ
      let C_mat : Matrix (Fin dimK) (Fin dimK) ℝ :=
        LinearMap.toMatrix u u (T_lin τ).toLinearMap
      have hGC : G τ * C_mat = R τ := by
        ext j i
        rw [Matrix.mul_apply]
        have hκ_exp : (κ_aff τ (mv₁ τ (u i).1, mv₂ τ (u i).2)).val =
            ∑ k : Fin dimK, C_mat k i • (mv₃ τ (eK k)).val := by
          have h1 : κ_aff τ (mv₁ τ (u i).1, mv₂ τ (u i).2) =
              mv₃ τ (κ_aff 0 (T_lin τ (u i))) := by
            dsimp only [T_lin, LinearEquiv.trans_apply, LinearEquiv.prod_apply]
            symm
            trans mv₃ τ ((mv₃ τ).symm (κ_aff τ (mv₁ τ (u i).1, mv₂ τ (u i).2)))
            · exact congrArg (mv₃ τ) ((κ_aff 0).apply_symm_apply _)
            · exact (mv₃ τ).apply_symm_apply _
          have h2 : T_lin τ (u i) = ∑ k : Fin dimK, C_mat k i • u k := by
            simpa only [C_mat, LinearMap.toMatrix_apply, LinearEquiv.coe_coe] using
              (u.sum_repr (T_lin τ (u i))).symm
          rw [h1, h2, map_sum, map_sum]
          simp only [Submodule.coe_sum, _root_.map_smul, Submodule.coe_smul_of_tower]
          rfl
        have ho := hproj_ortho τ
          (d.preglueKernel e (M₁ τ).toLinearMap (M₂ τ).toLinearMap
            (mv₁ τ (u i).1, mv₂ τ (u i).2))
          (mv₃ τ (eK j))
        rw [gluedL2Inner_sub_left] at ho
        have hReq : R τ j i = gluedL2Inner d hL2 Istd
            (κ_aff τ (mv₁ τ (u i).1, mv₂ τ (u i).2)).val (mv₃ τ (eK j)).val :=
          sub_eq_zero.mp ho
        rw [hReq, hκ_exp, gluedL2Inner_sum_left]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [gluedL2Inner_smul_left]
        dsimp only [G]
        ring
      have hdet_mul : (G τ).det * C_mat.det = (R τ).det := by
        rw [← Matrix.det_mul, hGC]
      rw [← LinearMap.det_toMatrix u (T_lin τ).toLinearMap]
      exact eq_div_of_mul_eq (hG_det_ne τ) (by rw [mul_comm]; exact hdet_mul)
    have hdetT_cont : Continuous fun τ : Interval => LinearMap.det (T_lin τ).toLinearMap := by
      simp_rw [hdet_eq]
      exact (continuous_id.matrix_det.comp hR_cont).div
        (continuous_id.matrix_det.comp hG_cont) hG_det_ne
    have hdetT_0 : LinearMap.det (T_lin 0).toLinearMap = 1 := by
      have h0 : T_lin 0 = LinearEquiv.refl ℝ K_src := by
        apply LinearEquiv.ext; rintro ⟨x1, x2⟩
        simp only [T_lin, mv₁, mv₂, mv₃, auxKernelMove_self, LinearEquiv.trans_apply,
          LinearEquiv.prod_apply, LinearEquiv.refl_apply, LinearEquiv.refl_symm]
        exact (κ_aff 0).symm_apply_apply (x1, x2)
      rw [h0]
      exact LinearMap.det_id
    have hdetT_ne : ∀ τ : Interval, LinearMap.det (T_lin τ).toLinearMap ≠ 0 := by
      intro τ
      rw [← LinearMap.det_toMatrix u (T_lin τ).toLinearMap]
      exact (LinearEquiv.isUnit_det (T_lin τ) u u).ne_zero
    have hdetT_1_pos : 0 < LinearMap.det (T_lin 1).toLinearMap := by
      haveI : PreconnectedSpace Interval := Subtype.preconnectedSpace isPreconnected_Icc
      by_contra hle
      have hmem : (0 : ℝ) ∈ Set.Icc (LinearMap.det (T_lin 1).toLinearMap)
          (LinearMap.det (T_lin 0).toLinearMap) := ⟨not_lt.mp hle, by rw [hdetT_0]; norm_num⟩
      obtain ⟨τ, hτ⟩ := intermediate_value_univ (1 : Interval) (0 : Interval) hdetT_cont hmem
      exact hdetT_ne τ hτ
    -- Apply `stabilizationScalar_ratio_pos_of_aux_path` to `M₁, M₂, M₃`
    let s₁₀ := stabilizationScalar m₁.op m₁.fredholm (M₁ 0).toLinearMap (hcan₁ 0).split.onto k₁₀ f₁
    let s₁₁ := stabilizationScalar m₁.op m₁.fredholm (M₁ 1).toLinearMap (hcan₁ 1).split.onto
      (push k₁₀ (mv₁ 1)) f₁
    let s₂₀ := stabilizationScalar m₂.op m₂.fredholm (M₂ 0).toLinearMap (hcan₂ 0).split.onto k₂₀ f₂
    let s₂₁ := stabilizationScalar m₂.op m₂.fredholm (M₂ 1).toLinearMap (hcan₂ 1).split.onto
      (push k₂₀ (mv₂ 1)) f₂
    let s₃₀ := stabilizationScalar d.glued.op d.glued.fredholm (M₃ 0).toLinearMap
      (hcan₃ 0).split.onto (joinedFrame (κ_aff 0) k₁₀ k₂₀) (joinedFrame e f₁ f₂)
    let s₃₁' := stabilizationScalar d.glued.op d.glued.fredholm (M₃ 1).toLinearMap
      (hcan₃ 1).split.onto (push (joinedFrame (κ_aff 0) k₁₀ k₂₀) (mv₃ 1)) (joinedFrame e f₁ f₂)
    let s₃₁ := stabilizationScalar d.glued.op d.glued.fredholm (M₃ 1).toLinearMap
      (hcan₃ 1).split.onto (joinedFrame (κ_aff 1) (push k₁₀ (mv₁ 1)) (push k₂₀ (mv₂ 1)))
      (joinedFrame e f₁ f₂)
    have hpos₁ : 0 < s₁₁ (s₁₀.symm 1) :=
      stabilizationScalar_ratio_pos_of_aux_path m₁.op m₁.fredholm M₁ hM₁_cont Q₁_pad hcan₁ k₁₀ f₁
    have hpos₂ : 0 < s₂₁ (s₂₀.symm 1) :=
      stabilizationScalar_ratio_pos_of_aux_path m₂.op m₂.fredholm M₂ hM₂_cont Q₂_pad hcan₂ k₂₀ f₂
    have hpos₃' : 0 < s₃₁' (s₃₀.symm 1) :=
      stabilizationScalar_ratio_pos_of_aux_path d.glued.op d.glued.fredholm M₃ hM₃_cont Q₃_pad
        hcan₃ (joinedFrame (κ_aff 0) k₁₀ k₂₀) (joinedFrame e f₁ f₂)
    -- Relate `s₃₁` to `s₃₁'` via `T_lin 1`
    let b₃ : Frame (stabilizedKernel d.glued.op (M₃ 1).toLinearMap) :=
      push (joinedFrame (κ_aff 0) k₁₀ k₂₀) (mv₃ 1)
    let conj : K_src ≃ₗ[ℝ] stabilizedKernel d.glued.op (M₃ 1).toLinearMap :=
      (κ_aff 0).trans (mv₃ 1)
    let eqv : stabilizedKernel d.glued.op (M₃ 1).toLinearMap ≃ₗ[ℝ]
        stabilizedKernel d.glued.op (M₃ 1).toLinearMap :=
      conj.symm.trans ((T_lin 1).trans conj)
    have heqv_apply : ∀ z : stabilizedKernel d.glued.op (M₃ 1).toLinearMap,
        eqv z = κ_aff 1 (mv₁ 1 ((κ_aff 0).symm ((mv₃ 1).symm z)).1,
          mv₂ 1 ((κ_aff 0).symm ((mv₃ 1).symm z)).2) := by
      intro z
      dsimp only [eqv, conj, T_lin, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
        LinearEquiv.prod_apply]
      trans mv₃ 1 ((mv₃ 1).symm (κ_aff 1 (mv₁ 1 ((κ_aff 0).symm ((mv₃ 1).symm z)).1,
        mv₂ 1 ((κ_aff 0).symm ((mv₃ 1).symm z)).2)))
      · exact congrArg (mv₃ 1) ((κ_aff 0).apply_symm_apply _)
      · exact (mv₃ 1).apply_symm_apply _
    haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op (affineStab C₁ C₁' 0).L) :=
      stabilized_finite m₁.op _ m₁.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op (affineStab C₂ C₂' 0).L) :=
      stabilized_finite m₂.op _ m₂.fredholm
    haveI : Module.Free ℝ (stabilizedKernel m₁.op (affineStab C₁ C₁' 0).L) :=
      Module.Free.of_divisionRing ℝ _
    haveI : Module.Free ℝ (stabilizedKernel m₂.op (affineStab C₂ C₂' 0).L) :=
      Module.Free.of_divisionRing ℝ _
    haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op (M₁ 1).toLinearMap) :=
      stabilized_finite m₁.op _ m₁.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op (M₂ 1).toLinearMap) :=
      stabilized_finite m₂.op _ m₂.fredholm
    haveI : FiniteDimensional ℝ (stabilizedKernel d.glued.op (M₃ 1).toLinearMap) :=
      stabilized_finite d.glued.op _ d.glued.fredholm
    have hjoined_push :
        ∀ {A₀ A₁ B₀ B₁ C₀ C₁ : Type}
          [AddCommGroup A₀] [Module ℝ A₀] [FiniteDimensional ℝ A₀]
          [AddCommGroup A₁] [Module ℝ A₁] [FiniteDimensional ℝ A₁]
          [AddCommGroup B₀] [Module ℝ B₀] [FiniteDimensional ℝ B₀]
          [AddCommGroup B₁] [Module ℝ B₁] [FiniteDimensional ℝ B₁]
          [AddCommGroup C₀] [Module ℝ C₀] [FiniteDimensional ℝ C₀]
          [AddCommGroup C₁] [Module ℝ C₁] [FiniteDimensional ℝ C₁]
          (f₁ : A₀ ≃ₗ[ℝ] A₁) (f₂ : B₀ ≃ₗ[ℝ] B₁) (f₃ : C₀ ≃ₗ[ℝ] C₁)
          (g₀ : (A₀ × B₀) ≃ₗ[ℝ] C₀) (g₁ : (A₁ × B₁) ≃ₗ[ℝ] C₁) (e : C₁ ≃ₗ[ℝ] C₁)
          (_ : ∀ a b, e (f₃ (g₀ (a, b))) = g₁ (f₁ a, f₂ b))
          (k₁ : Frame A₀) (k₂ : Frame B₀),
          joinedFrame g₁ (push k₁ f₁) (push k₂ f₂) =
            push (push (joinedFrame g₀ k₁ k₂) f₃) e := by
      intro A₀ A₁ B₀ B₁ C₀ C₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f₁ f₂ f₃ g₀ g₁ e he k₁ k₂
      have hd1 : Module.finrank ℝ A₀ = Module.finrank ℝ A₁ := f₁.finrank_eq
      have hd2 : Module.finrank ℝ B₀ = Module.finrank ℝ B₁ := f₂.finrank_eq
      have hd3 : Module.finrank ℝ A₀ + Module.finrank ℝ B₀ = Module.finrank ℝ C₁ := by
        have h := g₀.finrank_eq
        rw [Module.finrank_prod] at h
        exact h.trans f₃.finrank_eq
      refine DFunLike.ext _ _ fun i => ?_
      simp only [joinedFrame, push, Basis.reindex_apply, Basis.map_apply,
        Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
      by_cases hi : i.val < Module.finrank ℝ A₀
      · let j0 : Fin (Module.finrank ℝ A₀) := ⟨i.val, hi⟩
        let j1 : Fin (Module.finrank ℝ A₁) := ⟨i.val, hd1 ▸ hi⟩
        have hL : ∀ (h : Module.finrank ℝ C₁ = Module.finrank ℝ A₁ + Module.finrank ℝ B₁),
            finSumFinEquiv.symm (Fin.cast h i) = Sum.inl j1 :=
          fun _ => (Equiv.symm_apply_eq _).2 (Fin.ext rfl)
        have hR : ∀ (h1 : Module.finrank ℝ C₁ = Module.finrank ℝ C₁)
            (h2 : Module.finrank ℝ C₁ = Module.finrank ℝ C₀)
            (h3 : Module.finrank ℝ C₀ = Module.finrank ℝ A₀ + Module.finrank ℝ B₀),
            finSumFinEquiv.symm (Fin.cast h3 (Fin.cast h2 (Fin.cast h1 i))) = Sum.inl j0 :=
          fun _ _ _ => (Equiv.symm_apply_eq _).2 (Fin.ext rfl)
        rw [hL, hR]
        simp only [Basis.prod_apply, Sum.elim_inl, LinearMap.coe_inl, Function.comp_apply,
          Basis.reindex_apply, Basis.map_apply, finCongr_symm, finCongr_apply]
        have hj : Fin.cast hd1.symm j1 = j0 := Fin.ext rfl
        rw [hj, he, map_zero]
      · have hi2 : i.val - Module.finrank ℝ A₀ < Module.finrank ℝ B₀ := by omega
        let j0 : Fin (Module.finrank ℝ B₀) := ⟨i.val - Module.finrank ℝ A₀, hi2⟩
        let j1 : Fin (Module.finrank ℝ B₁) := ⟨i.val - Module.finrank ℝ A₁, by omega⟩
        have hL : ∀ (h : Module.finrank ℝ C₁ = Module.finrank ℝ A₁ + Module.finrank ℝ B₁),
            finSumFinEquiv.symm (Fin.cast h i) = Sum.inr j1 :=
          fun _ => (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [finSumFinEquiv, j1]; omega))
        have hR : ∀ (h1 : Module.finrank ℝ C₁ = Module.finrank ℝ C₁)
            (h2 : Module.finrank ℝ C₁ = Module.finrank ℝ C₀)
            (h3 : Module.finrank ℝ C₀ = Module.finrank ℝ A₀ + Module.finrank ℝ B₀),
            finSumFinEquiv.symm (Fin.cast h3 (Fin.cast h2 (Fin.cast h1 i))) = Sum.inr j0 :=
          fun _ _ _ => (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [finSumFinEquiv, j0]; omega))
        rw [hL, hR]
        simp only [Basis.prod_apply, Sum.elim_inr, LinearMap.coe_inr, Function.comp_apply,
          Basis.reindex_apply, Basis.map_apply, finCongr_symm, finCongr_apply]
        have hj : Fin.cast hd2.symm j1 = j0 := Fin.ext (by simp [j0, j1, hd1])
        rw [hj, he, map_zero]
    have hframe_eq : joinedFrame (κ_aff 1) (push k₁₀ (mv₁ 1)) (push k₂₀ (mv₂ 1)) =
        push b₃ eqv :=
      hjoined_push (mv₁ 1) (mv₂ 1) (mv₃ 1) (κ_aff 0) (κ_aff 1) eqv
        (fun a b => by
          rw [heqv_apply, (mv₃ 1).symm_apply_apply]
          have h0 : (κ_aff 0).symm ((κ_aff 0) (a, b)) = (a, b) := (κ_aff 0).symm_apply_apply (a, b)
          exact congrArg (κ_aff 1) (Prod.ext (congrArg (mv₁ 1) (congrArg Prod.fst h0))
            (congrArg (mv₂ 1) (congrArg Prod.snd h0))))
        k₁₀ k₂₀
    have hpos₃ : 0 < s₃₁ (s₃₀.symm 1) := by
      have hfc := stabilizationScalar_frameChange d.glued.op d.glued.fredholm (M₃ 1).toLinearMap
        (hcan₃ 1).split.onto b₃
        (joinedFrame (κ_aff 1) (push k₁₀ (mv₁ 1)) (push k₂₀ (mv₂ 1)))
        (joinedFrame e f₁ f₂) (joinedFrame e f₁ f₂) (s₃₀.symm 1)
      have hself : (joinedFrame e f₁ f₂).det (joinedFrame e f₁ f₂) = 1 :=
        Basis.det_self _
      have hdet_push :
          (joinedFrame (κ_aff 1) (push k₁₀ (mv₁ 1)) (push k₂₀ (mv₂ 1))).det b₃ =
          LinearMap.det (T_lin 1).symm.toLinearMap := by
        have h0 : (joinedFrame (κ_aff 1) (push k₁₀ (mv₁ 1)) (push k₂₀ (mv₂ 1))).det b₃ =
            (push b₃ eqv).det b₃ := congrArg (fun f => f.det b₃) hframe_eq
        haveI : FiniteDimensional ℝ (stabilizedKernel d.glued.op (M₃ 1).toLinearMap) :=
          stabilized_finite d.glued.op _ d.glued.fredholm
        have hpush_det : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
            (b : Frame V) (e : V ≃ₗ[ℝ] V), (push b e).det b = LinearMap.det e.symm.toLinearMap := by
          intro V _ _ _ b e
          have hpe : push b e = b.map e :=
            DFunLike.ext _ _ fun i => by simp [push, Basis.reindex_apply]
          rw [hpe, Basis.det_apply, ← LinearMap.det_toMatrix b e.symm.toLinearMap]
          congr 1
          ext a b'
          rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply, Basis.map_repr]
          rfl
        have h1 : (push b₃ eqv).det b₃ = LinearMap.det eqv.symm.toLinearMap :=
          hpush_det b₃ eqv
        have hmat : LinearMap.toMatrix (u.map conj) (u.map conj) eqv.symm.toLinearMap =
            LinearMap.toMatrix u u (T_lin 1).symm.toLinearMap := by
          ext a b
          simp only [eqv, LinearMap.toMatrix_apply, Basis.map_repr, Basis.map_apply,
            LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
            LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        have h2 : LinearMap.det eqv.symm.toLinearMap =
            LinearMap.det (T_lin 1).symm.toLinearMap := by
          rw [← LinearMap.det_toMatrix (u.map conj) eqv.symm.toLinearMap,
            ← LinearMap.det_toMatrix u (T_lin 1).symm.toLinearMap, hmat]
        exact h0.trans (h1.trans h2)
      have hdet_symm_pos : 0 < LinearMap.det (T_lin 1).symm.toLinearMap := by
        have hprod : LinearMap.det (T_lin 1).toLinearMap *
            LinearMap.det (T_lin 1).symm.toLinearMap = 1 := by
          rw [← LinearMap.det_comp]
          have hid : (T_lin 1).toLinearMap.comp (T_lin 1).symm.toLinearMap = LinearMap.id := by
            apply LinearMap.ext; intro z; exact (T_lin 1).apply_symm_apply z
          rw [hid, LinearMap.det_id]
        nlinarith
      have hdet_b3_pos :
          0 < (joinedFrame (κ_aff 1) (push k₁₀ (mv₁ 1)) (push k₂₀ (mv₂ 1))).det b₃ :=
        hdet_push.symm ▸ hdet_symm_pos
      change 0 < s₃₁ (s₃₀.symm 1)
      dsimp only [s₃₁]
      rw [hfc, hself, mul_one]
      exact mul_pos hdet_b3_pos hpos₃'
    -- Evaluate `Φ_a0` and `Φ_a1` at `s₃₀.symm 1`
    apply orientation_equiv_eq_of_eval_eq (s₃₀.symm 1) (symm_one_ne_zero s₃₀)
    intro x₁ x₂
    have h0 := hΦ_a0 k₁₀ f₁ k₂₀ f₂ x₁ x₂
    have h1 := hΦ_a1 (push k₁₀ (mv₁ 1)) f₁ (push k₂₀ (mv₂ 1)) f₂ x₁ x₂
    have hv₁ : x₁.val (s₁₀.symm 1) = x₁.val (s₁₁.symm 1) :=
      orientation_val_eq_of_pos_ratio s₁₀ s₁₁ hpos₁ x₁
    have hv₂ : x₂.val (s₂₀.symm 1) = x₂.val (s₂₁.symm 1) :=
      orientation_val_eq_of_pos_ratio s₂₀ s₂₁ hpos₂ x₂
    have hv₃ : (Φ_a1 (x₁ ⊗ₜ[ℤ] x₂)).val (s₃₀.symm 1) =
        (Φ_a1 (x₁ ⊗ₜ[ℤ] x₂)).val (s₃₁.symm 1) :=
      orientation_val_eq_of_pos_ratio s₃₀ s₃₁ hpos₃ (Φ_a1 (x₁ ⊗ₜ[ℤ] x₂))
    have hdim₁ : Module.finrank ℝ (stabilizedKernel m₁.op (M₁ 1).toLinearMap) =
        Module.finrank ℝ (stabilizedKernel m₁.op (M₁ 0).toLinearMap) :=
      (mv₁ 1).finrank_eq.symm
    change ((Φ_a0 (x₁ ⊗ₜ[ℤ] x₂)).val (s₃₀.symm 1) : ℝ) =
      ((Φ_a1 (x₁ ⊗ₜ[ℤ] x₂)).val (s₃₀.symm 1) : ℝ)
    rw [hv₃]
    have h0' : ((Φ_a0 (x₁ ⊗ₜ[ℤ] x₂)).val (s₃₀.symm 1) : ℝ) =
        (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel m₁.op (M₁ 0).toLinearMap) + n₁) * n₂) *
          ((x₁.val (s₁₀.symm 1) : ℝ) * (x₂.val (s₂₀.symm 1) : ℝ)) := h0
    have h1' : ((Φ_a1 (x₁ ⊗ₜ[ℤ] x₂)).val (s₃₁.symm 1) : ℝ) =
        (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel m₁.op (M₁ 1).toLinearMap) + n₁) * n₂) *
          ((x₁.val (s₁₁.symm 1) : ℝ) * (x₂.val (s₂₁.symm 1) : ℝ)) := h1
    rw [h0', h1', hdim₁, hv₁, hv₂]
  -- Now compare `Φ₀ = Φ_a0` and `Φ_a1 = Φ₁` using `ChoiceIndep.Diagram.proved` on `(d, d)`
  have hM_a0 : (S_aff 0).Matches (C₁.addZero C₁'.n) (C₂.addZero C₂'.n) Istd :=
    ⟨rfl, rfl, heq_of_eq (affineStab_zero_L C₁ C₁'), heq_of_eq (affineStab_zero_L C₂ C₂'), HEq.rfl⟩
  have hM_a1 : (S_aff 1).Matches (C₁.append C₁') (C₂.append C₂') Istd :=
    ⟨rfl, rfl, heq_of_eq (affineStab_one_L C₁ C₁'), heq_of_eq (affineStab_one_L C₂ C₂'), HEq.rfl⟩
  have ht_self : t_self.orientation h = LinearEquiv.refl ℤ d.glued.orientation :=
    self_transport_orientation_eq_refl h t_self
  have h0_eq : Φ₀ = Φ_a0 := by
    have hdiag0 := ChoiceIndep.Diagram.proved Formula.proved h m₁ m₂ A L
      (C₁.addZero C₁'.n) (C₂.addZero C₂'.n) Istd
      d d S₀ (S_aff 0) κ₀ (κ_aff 0) Φ₀ Φ_a0 hd hM₀ hG₀ hF₀ hd hM_a0 (hS_aff_glued 0) hΦ_a0 t_self
    rw [ht_self, LinearEquiv.trans_refl] at hdiag0
    exact hdiag0
  have h1_eq : Φ_a1 = Φ₁ := by
    have hdiag1 := ChoiceIndep.Diagram.proved Formula.proved h m₁ m₂ A L
      (C₁.append C₁') (C₂.append C₂') Istd
      d d (S_aff 1) S₁ (κ_aff 1) κ₁ Φ_a1 Φ₁ hd hM_a1 (hS_aff_glued 1) hΦ_a1 hd hM₁ hG₁ hF₁ t_self
    rw [ht_self, LinearEquiv.trans_refl] at hdiag1
    exact hdiag1
  exact h0_eq.trans (hΦ_hom.trans h1_eq)

end AffineHomotopy

/-! ### 4. Main theorem `proved : FloerPathKersSmoothStabHom` -/

theorem proved : FloerPathKersSmoothStabHom := by
  intro _hPreglue hLinear hRightInv h T p q r k δ m₁ m₂ hm hsm₁ hsm₂ A C₁ C₁' C₂ C₂'
  let C₁_0z := C₁.addZero C₁'.n
  let C₂_0z := C₂.addZero C₂'.n
  let C₁_01 := C₁.append C₁'
  let C₂_01 := C₂.append C₂'
  let C₁_10 := C₁'.append C₁
  let C₂_10 := C₂'.append C₂
  let C₁_1z := C₁'.addZero C₁.n
  let C₂_1z := C₂'.addZero C₂.n
  obtain ⟨L_0z, hL_0z⟩ := hLinear m₁ m₂ hm A C₁_0z C₂_0z (stdAuxInnerProduct (C₁_0z.n + C₂_0z.n))
  obtain ⟨L_01, hL_01⟩ := hLinear m₁ m₂ hm A C₁_01 C₂_01 (stdAuxInnerProduct (C₁_01.n + C₂_01.n))
  obtain ⟨L_10, hL_10⟩ := hLinear m₁ m₂ hm A C₁_10 C₂_10 (stdAuxInnerProduct (C₁_10.n + C₂_10.n))
  obtain ⟨L_1z, hL_1z⟩ := hLinear m₁ m₂ hm A C₁_1z C₂_1z (stdAuxInnerProduct (C₁_1z.n + C₂_1z.n))
  obtain ⟨L_1, hL_1⟩ := hLinear m₁ m₂ hm A C₁' C₂' (stdAuxInnerProduct (C₁'.n + C₂'.n))
  obtain ⟨L_h0, hL_h0⟩ := affine_stab_homotopy hRightInv h m₁ m₂ hm hsm₁ hsm₂ A C₁ C₁' C₂ C₂'
  obtain ⟨L_h1, hL_h1⟩ := affine_stab_homotopy hRightInv h m₁ m₂ hm hsm₁ hsm₂ A C₁' C₁ C₂' C₂
  refine ⟨max L_0z (max L_01 (max L_10 (max L_1z (max L_1 (max L_h0 L_h1))))), ?_⟩
  intro L hL d₀ S₀ κ₀ Φ₀ d₁ S₁ κ₁ Φ₁ t₁ t₂ t₃
    hd₀ hL2₀ hM₀ hG₀ hF₀ hd₁ hL2₁ hM₁ hG₁ hF₁ x₁ x₂
  let t_self : FloerTransport d₀.glued d₀.glued := transportConcat t₃ (transportRev t₃)
  have h1 : L_0z ≤ L := (le_max_left _ _).trans hL
  have h2 : L_01 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have h3 : L_10 ≤ L :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have h4 : L_1z ≤ L :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hL
  have h5 : L_1 ≤ L :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have h6 : L_h0 ≤ L :=
    ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have h7 : L_h1 ≤ L :=
    ((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  obtain ⟨S_0z, κ_0z, hM_0z, hG_0z⟩ := hL_0z L d₀ hd₀ hL2₀ h1
  obtain ⟨S_01, κ_01, hM_01, hG_01⟩ := hL_01 L d₀ hd₀ hL2₀ h2
  obtain ⟨S_10, κ_10, hM_10, hG_10⟩ := hL_10 L d₀ hd₀ hL2₀ h3
  obtain ⟨S_1z, κ_1z, hM_1z, hG_1z⟩ := hL_1z L d₀ hd₀ hL2₀ h4
  obtain ⟨S_1', κ_1', hM_1', hG_1'⟩ := hL_1 L d₀ hd₀ hL2₀ h5
  obtain ⟨Φ_0z, hF_0z, _⟩ := Formula.proved d₀ S_0z κ_0z
  obtain ⟨Φ_01, hF_01, _⟩ := Formula.proved d₀ S_01 κ_01
  obtain ⟨Φ_10, hF_10, _⟩ := Formula.proved d₀ S_10 κ_10
  obtain ⟨Φ_1z, hF_1z, _⟩ := Formula.proved d₀ S_1z κ_1z
  obtain ⟨Φ_1', hF_1', _⟩ := Formula.proved d₀ S_1' κ_1'
  have e1 : Φ₀ = Φ_0z :=
    (ChoiceIndep.StabAlg.proved Formula.proved).1 d₀ C₁ C₂ C₁'.n C₂'.n S₀ S_0z κ₀ κ_0z Φ₀ Φ_0z
      hM₀ hG₀ hF₀ hM_0z hG_0z hF_0z
  have e2 : Φ_0z = Φ_01 :=
    hL_h0 L d₀ t_self hd₀ hL2₀ h6 S_0z S_01 κ_0z κ_01 Φ_0z Φ_01 hM_0z hG_0z hF_0z hM_01 hG_01 hF_01
  have e3 : Φ_01 = Φ_10 :=
    (ChoiceIndep.StabAlg.proved Formula.proved).2 d₀ C₁ C₁' C₂ C₂' S_01 S_10 κ_01 κ_10 Φ_01 Φ_10
      hM_01 hG_01 hF_01 hM_10 hG_10 hF_10
  have e4 : Φ_1z = Φ_10 :=
    hL_h1 L d₀ t_self hd₀ hL2₀ h7 S_1z S_10 κ_1z κ_10 Φ_1z Φ_10 hM_1z hG_1z hF_1z hM_10 hG_10 hF_10
  have e5 : Φ_1' = Φ_1z :=
    (ChoiceIndep.StabAlg.proved Formula.proved).1 d₀ C₁' C₂' C₁.n C₂.n S_1' S_1z κ_1' κ_1z Φ_1' Φ_1z
      hM_1' hG_1' hF_1' hM_1z hG_1z hF_1z
  have hΦ_eq : Φ₀ = Φ_1' := e1.trans (e2.trans (e3.trans (e4.symm.trans e5.symm)))
  have hdiag : Φ_1'.trans (t₃.orientation h) = Φ₁ :=
    ChoiceIndep.Diagram.proved Formula.proved h m₁ m₂ A L C₁' C₂' (stdAuxInnerProduct (C₁'.n + C₂'.n))
      d₀ d₁ S_1' S₁ κ_1' κ₁ Φ_1' Φ₁ hd₀ hM_1' hG_1' hF_1' hd₁ hM₁ hG₁ hF₁ t₃
  have ht₁ : t₁.orientation h = LinearEquiv.refl ℤ m₁.orientation :=
    self_transport_orientation_eq_refl h t₁
  have ht₂ : t₂.orientation h = LinearEquiv.refl ℤ m₂.orientation :=
    self_transport_orientation_eq_refl h t₂
  rw [ht₁, ht₂, LinearEquiv.refl_apply, LinearEquiv.refl_apply, ← hdiag, LinearEquiv.trans_apply,
    ← hΦ_eq]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Stab

end
