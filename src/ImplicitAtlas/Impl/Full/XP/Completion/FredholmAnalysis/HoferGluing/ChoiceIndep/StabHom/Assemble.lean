import ImplicitAtlas.Specs.Full.EL.FloerGluingChoiceIndepSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingSurjSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Path
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.L2Lower
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Defect

/-!
# Assembly of `FloerGluingStabHomIndep` from `FloerGluingPreglueDefect` and `FloerGluingRightInv`

Combines:
- `StabHom.Path.proved` (fixed-diagram homotopy orientation comparison under uniform `L²`
  non-degeneracy along `τ ∈ [0, 1]`),
- `StabHom.L2Lower.uniform_l2_lower` (uniform-in-`τ` `L²` lower bound on preglued kernel elements),
- `FloerGluingPreglueDefect` at the endpoints `τ = 0` and `τ = 1`, and
- `FloerGluingRightInv` on the base stabilization `(C₁, C₂)` (zero-padded into
  `(C₁ ⊕ τ C₁', C₂ ⊕ τ C₂')`),

using the exact `τ²`-cancellation identity for the affine kernel trivialization
`v(τ, x) = d.preglueKernel e (dat₁.L τ) (dat₂.L τ) (dat₁.ψ τ x.1, dat₂.ψ τ x.2)`.
-/

noncomputable section

open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Assemble

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Path
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.L2Lower

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 120000

section Helpers

private def projFirst (n n' : ℕ) : Aux (n + n') →ₗ[ℝ] Aux (n + n') where
  toFun a i := Fin.addCases (fun j => a (Fin.castAdd n' j)) (fun _ => 0) i
  map_add' a b := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, Pi.add_apply]
    · simp only [Fin.addCases_right, Pi.add_apply, add_zero]
  map_smul' c a := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, Pi.smul_apply, RingHom.id_apply]
    · simp only [Fin.addCases_right, Pi.smul_apply, smul_zero, RingHom.id_apply]

private lemma projFirst_castAdd (n n' : ℕ) (a : Aux (n + n')) (i : Fin n) :
    projFirst n n' a (Fin.castAdd n' i) = a (Fin.castAdd n' i) := by
  simp only [projFirst, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left]

private lemma projFirst_natAdd (n n' : ℕ) (a : Aux (n + n')) (j : Fin n') :
    projFirst n n' a (Fin.natAdd n j) = 0 := by
  simp only [projFirst, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right]

private lemma projFirst_idem (n n' : ℕ) (a : Aux (n + n')) :
    projFirst n n' (projFirst n n' a) = projFirst n n' a := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [projFirst_castAdd, projFirst_castAdd]
  · rw [projFirst_natAdd, projFirst_natAdd]

private def padAuxSingle (n n' : ℕ) : Aux n →ₗ[ℝ] Aux (n + n') where
  toFun a i := Fin.addCases a (0 : Aux n') i
  map_add' a b := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, Pi.add_apply]
    · simp only [Fin.addCases_right, Pi.add_apply, Pi.zero_apply, add_zero]
  map_smul' c a := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, Pi.smul_apply, RingHom.id_apply]
    · simp only [Fin.addCases_right, Pi.smul_apply, Pi.zero_apply, smul_zero, RingHom.id_apply]

private lemma stdAuxInnerProduct_apply {n : ℕ} (a b : Aux n) :
    (stdAuxInnerProduct n).inner a b = ∑ i : Fin n, a i * b i := rfl

private lemma sum_sq_addCases {n₁ n₂ : ℕ} (a₁ : Aux n₁) (a₂ : Aux n₂) :
    (∑ i : Fin (n₁ + n₂), Fin.addCases a₁ a₂ i * Fin.addCases a₁ a₂ i) =
      (∑ i : Fin n₁, a₁ i * a₁ i) + ∑ j : Fin n₂, a₂ j * a₂ j := by
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.addCases_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.addCases_right]

private lemma padAuxSingle_castAdd (n n' : ℕ) (a : Aux n) (i : Fin n) :
    padAuxSingle n n' a (Fin.castAdd n' i) = a i := by
  simp only [padAuxSingle, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left]

private lemma padAuxSingle_natAdd (n n' : ℕ) (a : Aux n) (j : Fin n') :
    padAuxSingle n n' a (Fin.natAdd n j) = 0 := by
  simp only [padAuxSingle, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right, Pi.zero_apply]

private lemma sum_sq_padAuxSingle {n n' : ℕ} (a : Aux n) :
    (∑ i : Fin (n + n'), padAuxSingle n n' a i * padAuxSingle n n' a i) =
      ∑ i : Fin n, a i * a i := by
  rw [Fin.sum_univ_add]
  have hL : (∑ i : Fin n, padAuxSingle n n' a (Fin.castAdd n' i) *
      padAuxSingle n n' a (Fin.castAdd n' i)) = ∑ i : Fin n, a i * a i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [padAuxSingle_castAdd]
  have hR : (∑ j : Fin n', padAuxSingle n n' a (Fin.natAdd n j) *
      padAuxSingle n n' a (Fin.natAdd n j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [padAuxSingle_natAdd, mul_zero]
  rw [hL, hR, add_zero]

private lemma gluedL2Inner_symm {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u v = gluedL2Inner d hL2 I v u := by
  unfold gluedL2Inner
  rw [I.symm, d.inner_symm]

private lemma gluedL2NormSq_nonneg {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u : Aux n × d.glued.W) :
    0 ≤ gluedL2NormSq d hL2 I u :=
  add_nonneg (I.nonneg u.1) (d.inner_nonneg _)

private lemma gluedL2Inner_add_left {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u₁ u₂ v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I (u₁ + u₂) v =
      gluedL2Inner d hL2 I u₁ v + gluedL2Inner d hL2 I u₂ v := by
  unfold gluedL2Inner
  have hsub : (⟨u₁.2 + u₂.2, hL2.symm ▸ Submodule.mem_top⟩ : d.L2Sub) =
      ⟨u₁.2, hL2.symm ▸ Submodule.mem_top⟩ + ⟨u₂.2, hL2.symm ▸ Submodule.mem_top⟩ := rfl
  simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, hsub]
  ring

private lemma gluedL2Inner_add_right {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v₁ v₂ : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u (v₁ + v₂) =
      gluedL2Inner d hL2 I u v₁ + gluedL2Inner d hL2 I u v₂ := by
  rw [gluedL2Inner_symm, gluedL2Inner_add_left, gluedL2Inner_symm, gluedL2Inner_symm d hL2 I v₂ u]

private lemma gluedL2Inner_smul_left {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (c : ℝ) (u v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I (c • u) v = c * gluedL2Inner d hL2 I u v := by
  unfold gluedL2Inner
  have hsub : (⟨c • u.2, hL2.symm ▸ Submodule.mem_top⟩ : d.L2Sub) =
      c • ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩ := rfl
  simp only [Prod.smul_fst, Prod.smul_snd, hsub, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma gluedL2Inner_smul_right {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (c : ℝ) (u v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u (c • v) = c * gluedL2Inner d hL2 I u v := by
  rw [gluedL2Inner_symm, gluedL2Inner_smul_left, gluedL2Inner_symm]

private lemma gluedL2Inner_sub_left {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u₁ u₂ v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I (u₁ - u₂) v =
      gluedL2Inner d hL2 I u₁ v - gluedL2Inner d hL2 I u₂ v := by
  have h : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, gluedL2Inner_add_left, gluedL2Inner_smul_left]
  ring

private lemma gluedL2Inner_sub_right {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v₁ v₂ : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u (v₁ - v₂) =
      gluedL2Inner d hL2 I u v₁ - gluedL2Inner d hL2 I u v₂ := by
  rw [gluedL2Inner_symm, gluedL2Inner_sub_left, gluedL2Inner_symm, gluedL2Inner_symm d hL2 I v₂ u]

private lemma gluedL2NormSq_smul {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (c : ℝ) (u : Aux n × d.glued.W) :
    gluedL2NormSq d hL2 I (c • u) = c ^ 2 * gluedL2NormSq d hL2 I u := by
  unfold gluedL2NormSq
  rw [gluedL2Inner_smul_left, gluedL2Inner_smul_right]
  ring

private lemma gluedL2NormSq_add_le {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v : Aux n × d.glued.W) :
    gluedL2NormSq d hL2 I (u + v) ≤
      2 * gluedL2NormSq d hL2 I u + 2 * gluedL2NormSq d hL2 I v := by
  have hsub : 0 ≤ gluedL2NormSq d hL2 I (u - v) := gluedL2NormSq_nonneg d hL2 I (u - v)
  unfold gluedL2NormSq at hsub ⊢
  rw [gluedL2Inner_sub_left, gluedL2Inner_sub_right, gluedL2Inner_sub_right,
    gluedL2Inner_symm d hL2 I v u] at hsub
  rw [gluedL2Inner_add_left, gluedL2Inner_add_right, gluedL2Inner_add_right,
    gluedL2Inner_symm d hL2 I v u]
  linarith

private lemma gluedL2Inner_sub_ne_zero_of_normSq_lt
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (v w : Aux n × d.glued.W)
    (hlt : gluedL2NormSq d hL2 I w < gluedL2NormSq d hL2 I v) :
    gluedL2Inner d hL2 I v (v - w) ≠ 0 := by
  intro h0
  rw [gluedL2Inner_sub_right] at h0
  have hvw : gluedL2Inner d hL2 I v w = gluedL2NormSq d hL2 I v := by
    unfold gluedL2NormSq; linarith
  have hnn : 0 ≤ gluedL2NormSq d hL2 I (v - w) := gluedL2NormSq_nonneg d hL2 I (v - w)
  unfold gluedL2NormSq at hnn hvw hlt
  rw [gluedL2Inner_sub_left, gluedL2Inner_sub_right, gluedL2Inner_sub_right,
    gluedL2Inner_symm d hL2 I w v] at hnn
  linarith

private lemma L3_eq_of_isGluedStab {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂)
    {C₁ C₁' : FloerCompactStabilization m₁} {C₂ C₂' : FloerCompactStabilization m₂}
    {L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y}
    {e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)}
    {L₃' : Aux (C₁'.n + C₂'.n) →ₗ[ℝ] d.glued.Y}
    {e' : (Aux C₁'.n × Aux C₂'.n) ≃ₗ[ℝ] Aux (C₁'.n + C₂'.n)}
    (hG : IsGluedStab d C₁ C₂ L₃ e) (hG' : IsGluedStab d C₁' C₂' L₃' e')
    (a₁ : Aux C₁.n) (a₂ : Aux C₂.n) (a₁' : Aux C₁'.n) (a₂' : Aux C₂'.n)
    (h₁ : C₁.L a₁ = C₁'.L a₁') (h₂ : C₂.L a₂ = C₂'.L a₂') :
    L₃ (e.toLinearMap (a₁, a₂)) = L₃' (e'.toLinearMap (a₁', a₂')) := by
  obtain ⟨η₁, hη₁⟩ := m₁.tgt.isRealization.exists_rep (C₁.L a₁)
  obtain ⟨η₂, hη₂⟩ := m₂.tgt.isRealization.exists_rep (C₂.L a₂)
  obtain ⟨η₃, hη₃, hae₃⟩ := hG.2.2 a₁ a₂ η₁ η₂ hη₁ hη₂
  obtain ⟨η₃', hη₃', hae₃'⟩ := hG'.2.2 a₁' a₂' η₁ η₂ (h₁ ▸ hη₁) (h₂ ▸ hη₂)
  have hae : AEEqOnPlane η₃ η₃' :=
    Filter.EventuallyEq.trans hae₃ (Filter.EventuallyEq.symm hae₃')
  have hcar : η₃' ∈ d.glued.tgt.choice.targetCarrier :=
    d.glued.tgt.isRealization.rep_mem _ _ hη₃'
  exact d.glued.tgt.rel_injective (d.glued.tgt.ae_rep _ _ _ hη₃ hae hcar) hη₃'

private lemma isGluedStab_of_matches {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {I : AuxInnerProduct (C₁.n + C₂.n)}
    (S : FloerStabilization d) (hM : S.Matches C₁ C₂ I) :
    ∃ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
      (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
      HEq S.L₃ L₃ ∧ HEq S.e e ∧ IsGluedStab d C₁ C₂ L₃ e := by
  rcases S with ⟨n₁, n₂, L₁, L₂, L₃, surj₁, surj₂, surj₃, away₁, away₂, away₃,
    e, e_apply, Λ, innerF, innerF_symm, innerF_nonneg, innerF_pos,
    kernel_le, proj, proj_mem, proj_ortho⟩
  rcases hM with ⟨rfl, rfl, hL₁, hL₂, hI⟩
  cases eq_of_heq hL₁
  cases eq_of_heq hL₂
  exact ⟨L₃, e, HEq.rfl, HEq.rfl, away₃, e_apply, Λ⟩

end Helpers

/-! ## Main assembly theorem -/

/-- Exponentially scaled right-inverse property for the stabilized glued operator, matching
`StabHom.Defect.preglue_defect_exp_small`. -/
def ScaledRightInv : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I : AuxInnerProduct (C₁.n + C₂.n)),
      ∃ C > (0 : ℝ), ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → ∀ (hL2 : d.L2Sub = ⊤), L₀ ≤ L →
        ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
          (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
          IsGluedStab d C₁ C₂ L₃ e →
          Function.Surjective (stabilizedValue d.glued.op L₃) ∧
          ∀ (y : d.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
            d.glued.tgt.rel y η →
            (∀ z : PlaneCoord, 2 < |z 1| → η z = 0) →
            ∃ w : Aux (C₁.n + C₂.n) × d.glued.W,
              stabilizedValue d.glued.op L₃ w = y ∧
              gluedL2NormSq d hL2 I w ≤
                C * (Real.exp (δ * L) * Defect.neckFormNorm d A η) ^ 2

theorem proved_of_scaledRightInv
    (hRightInv : ScaledRightInv) :
    FloerGluingStabHomIndep := by
  intro hUnique hPreglue hLinear T p q r k δ m₁ m₂ hmatch A C₁ C₁' C₂ C₂' M
  let N₁ := C₁.n + C₁'.n
  let N₂ := C₂.n + C₂'.n
  let I := stdAuxInnerProduct (N₁ + N₂)
  let I_small := stdAuxInnerProduct (C₁.n + C₂.n)
  let C₁₀ := C₁.addZero C₁'.n
  let C₂₀ := C₂.addZero C₂'.n
  let C₁₁ := C₁.append C₁'
  let C₂₁ := C₂.append C₂'
  -- Build affine stabilization data for m₁ and m₂
  let P₁ := projFirst C₁.n C₁'.n
  let P₂ := projFirst C₂.n C₂'.n
  have hP₁_L₀ : ∀ a, C₁₀.L (P₁ a) = C₁₀.L a := fun a => by
    change C₁.L (fun i => P₁ a (Fin.castAdd C₁'.n i)) = C₁.L (fun i => a (Fin.castAdd C₁'.n i))
    congr 1; funext i; exact projFirst_castAdd C₁.n C₁'.n a i
  have hP₁_L₁ : ∀ a, C₁₁.L (P₁ a) = C₁₀.L (P₁ a) := fun a => by
    change C₁.L (fun i => P₁ a (Fin.castAdd C₁'.n i)) +
        C₁'.L (fun j => P₁ a (Fin.natAdd C₁.n j)) =
      C₁.L (fun i => P₁ a (Fin.castAdd C₁'.n i))
    have h0 : (fun j : Fin C₁'.n => P₁ a (Fin.natAdd C₁.n j)) = 0 := by
      funext j; exact projFirst_natAdd C₁.n C₁'.n a j
    rw [h0, map_zero, add_zero]
  have hP₂_L₀ : ∀ a, C₂₀.L (P₂ a) = C₂₀.L a := fun a => by
    change C₂.L (fun i => P₂ a (Fin.castAdd C₂'.n i)) = C₂.L (fun i => a (Fin.castAdd C₂'.n i))
    congr 1; funext i; exact projFirst_castAdd C₂.n C₂'.n a i
  have hP₂_L₁ : ∀ a, C₂₁.L (P₂ a) = C₂₀.L (P₂ a) := fun a => by
    change C₂.L (fun i => P₂ a (Fin.castAdd C₂'.n i)) +
        C₂'.L (fun j => P₂ a (Fin.natAdd C₂.n j)) =
      C₂.L (fun i => P₂ a (Fin.castAdd C₂'.n i))
    have h0 : (fun j : Fin C₂'.n => P₂ a (Fin.natAdd C₂.n j)) = 0 := by
      funext j; exact projFirst_natAdd C₂.n C₂'.n a j
    rw [h0, map_zero, add_zero]
  let dat₁ := mkAffineStabData m₁.op m₁.fredholm C₁₀.L C₁₁.L C₁₀.surj
    P₁ (projFirst_idem C₁.n C₁'.n) hP₁_L₀ hP₁_L₁
  let dat₂ := mkAffineStabData m₂.op m₂.fredholm C₂₀.L C₂₁.L C₂₀.surj
    P₂ (projFirst_idem C₂.n C₂'.n) hP₂_L₀ hP₂_L₁
  -- Endpoint identification `datᵢ.L 1 = Cᵢ₁.L` and bounded linear map `ψ₁₁ : K₀ →ₗ[ℝ] K₁`
  have hL₁_1 : dat₁.L 1 = C₁₁.L := LinearMap.ext fun a => by
    change (1 - (1 : ℝ)) • C₁₀.L a + (1 : ℝ) • C₁₁.L a = C₁₁.L a
    rw [sub_self, zero_smul, zero_add, one_smul]
  have hL₂_1 : dat₂.L 1 = C₂₁.L := LinearMap.ext fun a => by
    change (1 - (1 : ℝ)) • C₂₀.L a + (1 : ℝ) • C₂₁.L a = C₂₁.L a
    rw [sub_self, zero_smul, zero_add, one_smul]
  let K₀ := stabilizedKernel m₁.op C₁₀.L × stabilizedKernel m₂.op C₂₀.L
  let K₁ := stabilizedKernel m₁.op C₁₁.L × stabilizedKernel m₂.op C₂₁.L
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op C₁₀.L) :=
    stabilized_finite m₁.op C₁₀.L m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op C₂₀.L) :=
    stabilized_finite m₂.op C₂₀.L m₂.fredholm
  haveI : FiniteDimensional ℝ K₀ := inferInstance
  let ψ₁₁ : K₀ →ₗ[ℝ] K₁ :=
    { toFun := fun x =>
        (⟨(dat₁.ψ 1 x.1).1, by
          let v := (dat₁.ψ 1 x.1).1
          have h : v ∈ LinearMap.ker (augmented m₁.op (dat₁.L 1)).toLinearMap := (dat₁.ψ 1 x.1).2
          rwa [hL₁_1] at h⟩,
         ⟨(dat₂.ψ 1 x.2).1, by
          let v := (dat₂.ψ 1 x.2).1
          have h : v ∈ LinearMap.ker (augmented m₂.op (dat₂.L 1)).toLinearMap := (dat₂.ψ 1 x.2).2
          rwa [hL₂_1] at h⟩)
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (dat₁.ψ 1 (x.1 + y.1)).1 = (dat₁.ψ 1 x.1).1 + (dat₁.ψ 1 y.1).1
          exact congrArg Subtype.val (map_add (dat₁.ψ 1) x.1 y.1)
        · change (dat₂.ψ 1 (x.2 + y.2)).1 = (dat₂.ψ 1 x.2).1 + (dat₂.ψ 1 y.2).1
          exact congrArg Subtype.val (map_add (dat₂.ψ 1) x.2 y.2)
      map_smul' := fun c x => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (dat₁.ψ 1 (c • x.1)).1 = c • (dat₁.ψ 1 x.1).1
          exact congrArg Subtype.val (map_smul (dat₁.ψ 1) c x.1)
        · change (dat₂.ψ 1 (c • x.2)).1 = c • (dat₂.ψ 1 x.2).1
          exact congrArg Subtype.val (map_smul (dat₂.ψ 1) c x.2) }
  let C_ψ_ex :=
    (show ∃ C : ℝ, 0 < C ∧ ∀ x : K₀, ‖ψ₁₁ x‖ ≤ C * ‖x‖ from by
      have aux : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
          [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
          (f : E →ₗ[ℝ] F), ∃ C : ℝ, 0 < C ∧ ∀ x : E, ‖f x‖ ≤ C * ‖x‖ := by
        intro E F _ _ _ _ _ f
        haveI : T2Space E := ⟨fun x y hxy => by
          have hd : 0 < dist x y := dist_pos.2 hxy
          refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
            Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
            Metric.mem_ball_self (by linarith), Set.disjoint_left.2 fun z hx hy => ?_⟩
          have h1 : dist z x < dist x y / 2 := Metric.mem_ball.1 hx
          have h2 : dist z y < dist x y / 2 := Metric.mem_ball.1 hy
          have h3 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
          rw [dist_comm x z] at h3
          linarith⟩
        let g : E →L[ℝ] F := ⟨f, f.continuous_of_finiteDimensional⟩
        refine ⟨‖g‖ + 1, by linarith [norm_nonneg g], fun x => ?_⟩
        exact (g.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x))
      exact aux K₀ K₁ ψ₁₁)
  obtain ⟨C_ψ, hC_ψ_pos, hψ₁₁_bound⟩ := C_ψ_ex
  -- Gather uniform thresholds
  obtain ⟨c_low, L_low, hc_low_pos, hLower⟩ :=
    uniform_l2_lower m₁ m₂ A C₁ C₁' C₂ C₂' I dat₁ dat₂
  obtain ⟨C_rinv, hC_rinv_pos, L_rinv, hRinv⟩ :=
    hRightInv m₁ m₂ hmatch A C₁ C₂ I_small
  -- Choose δ_err > 0 small enough that `2 * C_rinv * δ_err^2 * (1 + C_ψ^2) < c_low`
  let denom : ℝ := 4 * C_rinv * (1 + C_ψ ^ 2)
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    positivity
  let δ_err : ℝ := Real.sqrt (c_low / denom)
  have hδ_err_pos : 0 < δ_err := Real.sqrt_pos.mpr (div_pos hc_low_pos hdenom_pos)
  have hδ_err_sq : δ_err ^ 2 = c_low / denom := Real.sq_sqrt (div_pos hc_low_pos hdenom_pos).le
  obtain ⟨L_def₀, hDef₀⟩ := Defect.preglue_defect_exp_small m₁ m₂ hmatch A C₁₀ C₂₀ δ_err hδ_err_pos
  obtain ⟨L_def₁, hDef₁⟩ := Defect.preglue_defect_exp_small m₁ m₂ hmatch A C₁₁ C₂₁ δ_err hδ_err_pos
  obtain ⟨L_pre, hPre⟩ := hPreglue.1 m₁ m₂ hmatch A
  obtain ⟨L_lin₀, hLin₀⟩ := hLinear m₁ m₂ hmatch A C₁₀ C₂₀ I
  obtain ⟨L_lin₁, hLin₁⟩ := hLinear m₁ m₂ hmatch A C₁₁ C₂₁ I
  obtain ⟨L_lin_s, hLin_s⟩ := hLinear m₁ m₂ hmatch A C₁ C₂ I_small
  -- Pick a single neck length `L` above all thresholds
  let L : ℝ := max M (max L_pre (max L_lin₀ (max L_lin₁ (max L_lin_s
    (max L_low (max L_rinv (max L_def₀ L_def₁)))))))
  have hML : M ≤ L := le_max_left _ _
  have hPreL : L_pre ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLin₀L : L_lin₀ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hLin₁L : L_lin₁ ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hLin_sL : L_lin_s ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hLowL : L_low ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hRinvL : L_rinv ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))))
  have hDef₀L : L_def₀ ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))
  have hDef₁L : L_def₁ ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))
  -- Instantiate diagram `d` and stabilizations `S₀, S₁, S_small`
  obtain ⟨d, hd, hL2⟩ := hPre L hPreL
  obtain ⟨S₀, κ₀, hM₀, hG₀⟩ := hLin₀ L d hd hL2 hLin₀L
  obtain ⟨S₁, κ₁, hM₁, hG₁⟩ := hLin₁ L d hd hL2 hLin₁L
  obtain ⟨S_s, _, hM_s, _⟩ := hLin_s L d hd hL2 hLin_sL
  obtain ⟨Φ₀, hF₀, _⟩ := hUnique d S₀ κ₀
  obtain ⟨Φ₁, hF₁, _⟩ := hUnique d S₁ κ₁
  obtain ⟨L₃₀, e₀, hL₃₀_heq, _, hGS₀⟩ := isGluedStab_of_matches S₀ hM₀
  obtain ⟨L₃₁, e₁, hL₃₁_heq, _, hGS₁⟩ := isGluedStab_of_matches S₁ hM₁
  obtain ⟨L₃_s, e_s, _, _, hGS_s⟩ := isGluedStab_of_matches S_s hM_s
  -- Note `e₁ = e₀` since both act by `Fin.addCases`
  have he₁₀ : e₁ = e₀ := LinearEquiv.ext fun p => by
    ext i; exact (hGS₁.2.1 p.1 p.2 i).trans (hGS₀.2.1 p.1 p.2 i).symm
  have hGS₁' : IsGluedStab d C₁₁ C₂₁ L₃₁ e₀ := he₁₀ ▸ hGS₁
  -- Zero-padding map `padAux : Aux (C₁.n + C₂.n) →ₗ[ℝ] Aux (N₁ + N₂)`
  let padAux : Aux (C₁.n + C₂.n) →ₗ[ℝ] Aux (N₁ + N₂) :=
    e₀.toLinearMap ∘ₗ
      (LinearMap.prodMap (padAuxSingle C₁.n C₁'.n) (padAuxSingle C₂.n C₂'.n)) ∘ₗ
      e_s.symm.toLinearMap
  have hpad_L₃₀ : ∀ a : Aux (C₁.n + C₂.n), L₃₀ (padAux a) = L₃_s a := fun a => by
    let p := e_s.symm a
    have ha : a = e_s.toLinearMap (p.1, p.2) := (e_s.apply_symm_apply a).symm
    have h1 : C₁₀.L (padAuxSingle C₁.n C₁'.n p.1) = C₁.L p.1 := by
      change C₁.L (fun i => padAuxSingle C₁.n C₁'.n p.1 (Fin.castAdd C₁'.n i)) = C₁.L p.1
      congr 1; funext i; exact padAuxSingle_castAdd C₁.n C₁'.n p.1 i
    have h2 : C₂₀.L (padAuxSingle C₂.n C₂'.n p.2) = C₂.L p.2 := by
      change C₂.L (fun i => padAuxSingle C₂.n C₂'.n p.2 (Fin.castAdd C₂'.n i)) = C₂.L p.2
      congr 1; funext i; exact padAuxSingle_castAdd C₂.n C₂'.n p.2 i
    have heq := L3_eq_of_isGluedStab d hGS₀ hGS_s
      (padAuxSingle C₁.n C₁'.n p.1) (padAuxSingle C₂.n C₂'.n p.2) p.1 p.2 h1 h2
    rw [← ha] at heq
    exact heq
  have hpad_L₃₁ : ∀ a : Aux (C₁.n + C₂.n), L₃₁ (padAux a) = L₃_s a := fun a => by
    let p := e_s.symm a
    have ha : a = e_s.toLinearMap (p.1, p.2) := (e_s.apply_symm_apply a).symm
    have h1 : C₁₁.L (padAuxSingle C₁.n C₁'.n p.1) = C₁.L p.1 := by
      change C₁.L (fun i => padAuxSingle C₁.n C₁'.n p.1 (Fin.castAdd C₁'.n i)) +
          C₁'.L (fun j => padAuxSingle C₁.n C₁'.n p.1 (Fin.natAdd C₁.n j)) = C₁.L p.1
      have hl : (fun i => padAuxSingle C₁.n C₁'.n p.1 (Fin.castAdd C₁'.n i)) = p.1 := by
        funext i; exact padAuxSingle_castAdd C₁.n C₁'.n p.1 i
      have hr : (fun j => padAuxSingle C₁.n C₁'.n p.1 (Fin.natAdd C₁.n j)) = 0 := by
        funext j; exact padAuxSingle_natAdd C₁.n C₁'.n p.1 j
      rw [hl, hr, map_zero, add_zero]
    have h2 : C₂₁.L (padAuxSingle C₂.n C₂'.n p.2) = C₂.L p.2 := by
      change C₂.L (fun i => padAuxSingle C₂.n C₂'.n p.2 (Fin.castAdd C₂'.n i)) +
          C₂'.L (fun j => padAuxSingle C₂.n C₂'.n p.2 (Fin.natAdd C₂.n j)) = C₂.L p.2
      have hl : (fun i => padAuxSingle C₂.n C₂'.n p.2 (Fin.castAdd C₂'.n i)) = p.2 := by
        funext i; exact padAuxSingle_castAdd C₂.n C₂'.n p.2 i
      have hr : (fun j => padAuxSingle C₂.n C₂'.n p.2 (Fin.natAdd C₂.n j)) = 0 := by
        funext j; exact padAuxSingle_natAdd C₂.n C₂'.n p.2 j
      rw [hl, hr, map_zero, add_zero]
    have heq := L3_eq_of_isGluedStab d hGS₁' hGS_s
      (padAuxSingle C₁.n C₁'.n p.1) (padAuxSingle C₂.n C₂'.n p.2) p.1 p.2 h1 h2
    rw [← ha] at heq
    exact heq
  have hpad_L₃τ : ∀ (τ : ℝ) (a : Aux (C₁.n + C₂.n)),
      AffineStabData.affineMap L₃₀ L₃₁ τ (padAux a) = L₃_s a := fun τ a => by
    change (1 - τ) • L₃₀ (padAux a) + τ • L₃₁ (padAux a) = L₃_s a
    rw [hpad_L₃₀, hpad_L₃₁, ← add_smul, sub_add_cancel, one_smul]
  have hpad_normSq : ∀ w : Aux (C₁.n + C₂.n) × d.glued.W,
      gluedL2NormSq d hL2 I (padAux w.1, w.2) = gluedL2NormSq d hL2 I_small w := fun w => by
    unfold gluedL2NormSq gluedL2Inner
    congr 1
    let p := e_s.symm w.1
    have hw : w.1 = e_s.toLinearMap (p.1, p.2) := (e_s.apply_symm_apply w.1).symm
    change (∑ i : Fin (N₁ + N₂),
        e₀.toLinearMap (padAuxSingle C₁.n C₁'.n p.1, padAuxSingle C₂.n C₂'.n p.2) i *
        e₀.toLinearMap (padAuxSingle C₁.n C₁'.n p.1, padAuxSingle C₂.n C₂'.n p.2) i) =
      ∑ i : Fin (C₁.n + C₂.n), w.1 i * w.1 i
    have hL : (∑ i : Fin (N₁ + N₂),
        e₀.toLinearMap (padAuxSingle C₁.n C₁'.n p.1, padAuxSingle C₂.n C₂'.n p.2) i *
        e₀.toLinearMap (padAuxSingle C₁.n C₁'.n p.1, padAuxSingle C₂.n C₂'.n p.2) i) =
      (∑ i : Fin C₁.n, p.1 i * p.1 i) + ∑ j : Fin C₂.n, p.2 j * p.2 j := by
      simp_rw [hGS₀.2.1]
      rw [sum_sq_addCases, sum_sq_padAuxSingle, sum_sq_padAuxSingle]
    have hR : (∑ i : Fin (C₁.n + C₂.n), w.1 i * w.1 i) =
      (∑ i : Fin C₁.n, p.1 i * p.1 i) + ∑ j : Fin C₂.n, p.2 j * p.2 j := by
      rw [hw]
      simp_rw [hGS_s.2.1]
      exact sum_sq_addCases p.1 p.2
    rw [hL, hR]
  -- `L₃₁` agrees with `L₃₀` on `e₀ (dat₁.B a₁, dat₂.B a₂)`
  have hL₃_B : ∀ (a₁ : Aux N₁) (a₂ : Aux N₂),
      L₃₁ (e₀.toLinearMap (dat₁.B a₁, dat₂.B a₂)) = L₃₀ (e₀.toLinearMap (dat₁.B a₁, dat₂.B a₂)) :=
    fun a₁ a₂ =>
      L3_eq_of_isGluedStab d hGS₁' hGS₀ (dat₁.B a₁) (dat₂.B a₂) (dat₁.B a₁) (dat₂.B a₂)
        (dat₁.L₁_B a₁) (dat₂.L₁_B a₂)
  -- Right inverse at `(L, d, L₃_s, e_s)`
  have hRinv_d := (hRinv L d hd hL2 hRinvL L₃_s e_s hGS_s).2
  -- Assemble the `Φ₀ = Φ₁` proof via `Path.proved`
  refine ⟨L, d, S₀, S₁, κ₀, κ₁, Φ₀, Φ₁, hML, hd, hL2, hM₀, hG₀, hF₀, hM₁, hG₁, hF₁, ?_⟩
  refine Path.proved d hL2 C₁ C₁' C₂ C₂' S₀ S₁ κ₀ κ₁ Φ₀ Φ₁ L₃₀ L₃₁ e₀
    hM₀ hG₀ hF₀ hM₁ hG₁ hF₁ hL₃₀_heq hL₃₁_heq hGS₀.2.1 ?_
  intro τ hτ0 hτ1 x' hx'
  -- Pull `x'` back to `x ∈ K₀` via `(dat₁.ψ τ, dat₂.ψ τ)`
  let x : K₀ := ((dat₁.ψ τ).symm x'.1, (dat₂.ψ τ).symm x'.2)
  have hx_eq : (dat₁.ψ τ x.1, dat₂.ψ τ x.2) = x' :=
    Prod.ext ((dat₁.ψ τ).apply_symm_apply x'.1) ((dat₂.ψ τ).apply_symm_apply x'.2)
  have hx_ne : x ≠ 0 := by
    intro h0
    apply hx'
    rw [← hx_eq, h0]
    exact Prod.ext (map_zero _) (map_zero _)
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let v : Aux (N₁ + N₂) × d.glued.W :=
    d.preglueKernel e₀ (dat₁.L τ) (dat₂.L τ) (dat₁.ψ τ x.1, dat₂.ψ τ x.2)
  have hv_eq : d.preglueKernel e₀
      (AffineStabData.affineMap (n := N₁) C₁₀.L C₁₁.L τ)
      (AffineStabData.affineMap (n := N₂) C₂₀.L C₂₁.L τ) x' = v := by
    rw [← hx_eq]; rfl
  rw [hv_eq]
  -- Exact affine defect identity: `stabilizedValue d.glued.op (L₃ τ) v = (1 - τ) • r₀ + τ • r₁`
  let v₀ : Aux (N₁ + N₂) × d.glued.W := d.preglueKernel e₀ C₁₀.L C₂₀.L x
  let v₁ : Aux (N₁ + N₂) × d.glued.W := d.preglueKernel e₀ C₁₁.L C₂₁.L (ψ₁₁ x)
  let r₀ : d.glued.Y := stabilizedValue d.glued.op L₃₀ v₀
  let r₁ : d.glued.Y := stabilizedValue d.glued.op L₃₁ v₁
  have hdefect_affine : stabilizedValue d.glued.op (AffineStabData.affineMap L₃₀ L₃₁ τ) v =
      (1 - τ) • r₀ + τ • r₁ := by
    let a₀ := e₀.toLinearMap (x.1.1.1, x.2.1.1)
    let b := e₀.toLinearMap (dat₁.B x.1.1.1, dat₂.B x.2.1.1)
    let u₀ := d.preglue (x.1.1.2, x.2.1.2)
    let u₁ := d.preglue (dat₁.Wlift x.1.1.1, dat₂.Wlift x.2.1.1)
    have hv_decomp : v = (a₀ + τ • b, u₀ + τ • u₁) := by
      refine Prod.ext ?_ ?_
      · change e₀.toLinearMap (x.1.1.1 + τ • dat₁.B x.1.1.1, x.2.1.1 + τ • dat₂.B x.2.1.1) = _
        have hpair : (x.1.1.1 + τ • dat₁.B x.1.1.1, x.2.1.1 + τ • dat₂.B x.2.1.1) =
            (x.1.1.1, x.2.1.1) + τ • (dat₁.B x.1.1.1, dat₂.B x.2.1.1) := rfl
        rw [hpair, map_add, map_smul]
      · change d.preglue (x.1.1.2 + τ • dat₁.Wlift x.1.1.1, x.2.1.2 + τ • dat₂.Wlift x.2.1.1) = _
        have hpair : (x.1.1.2 + τ • dat₁.Wlift x.1.1.1, x.2.1.2 + τ • dat₂.Wlift x.2.1.1) =
            (x.1.1.2, x.2.1.2) + τ • (dat₁.Wlift x.1.1.1, dat₂.Wlift x.2.1.1) := rfl
        rw [hpair, map_add, map_smul]
    have hv₁_decomp : v₁ = (a₀ + b, u₀ + u₁) := by
      refine Prod.ext ?_ ?_
      · change e₀.toLinearMap
          (x.1.1.1 + (1 : ℝ) • dat₁.B x.1.1.1, x.2.1.1 + (1 : ℝ) • dat₂.B x.2.1.1) = _
        simp only [one_smul]
        have hpair : (x.1.1.1 + dat₁.B x.1.1.1, x.2.1.1 + dat₂.B x.2.1.1) =
            (x.1.1.1, x.2.1.1) + (dat₁.B x.1.1.1, dat₂.B x.2.1.1) := rfl
        rw [hpair, map_add]
      · change d.preglue
          (x.1.1.2 + (1 : ℝ) • dat₁.Wlift x.1.1.1, x.2.1.2 + (1 : ℝ) • dat₂.Wlift x.2.1.1) = _
        simp only [one_smul]
        have hpair : (x.1.1.2 + dat₁.Wlift x.1.1.1, x.2.1.2 + dat₂.Wlift x.2.1.1) =
            (x.1.1.2, x.2.1.2) + (dat₁.Wlift x.1.1.1, dat₂.Wlift x.2.1.1) := rfl
        rw [hpair, map_add]
    have hLb : L₃₁ b = L₃₀ b := hL₃_B x.1.1.1 x.2.1.1
    change AffineStabData.affineMap L₃₀ L₃₁ τ v.1 + d.glued.op v.2 =
      (1 - τ) • (L₃₀ v₀.1 + d.glued.op v₀.2) + τ • (L₃₁ v₁.1 + d.glued.op v₁.2)
    rw [hv_decomp, hv₁_decomp]
    change ((1 - τ) • L₃₀ (a₀ + τ • b) + τ • L₃₁ (a₀ + τ • b)) + d.glued.op (u₀ + τ • u₁) =
      (1 - τ) • (L₃₀ a₀ + d.glued.op u₀) + τ • (L₃₁ (a₀ + b) + d.glued.op (u₀ + u₁))
    simp only [map_add, map_smul, hLb]
    -- Expand and cancel the `τ² • L₃₀ b` term
    have hL_part : (1 - τ) • (L₃₀ a₀ + τ • L₃₀ b) + τ • (L₃₁ a₀ + τ • L₃₀ b) =
        (1 - τ) • L₃₀ a₀ + τ • (L₃₁ a₀ + L₃₀ b) := by
      rw [smul_add, smul_add, smul_add, smul_smul, smul_smul]
      have hcoef : ((1 - τ) * τ) • L₃₀ b + (τ * τ) • L₃₀ b = τ • L₃₀ b := by
        rw [← add_smul]
        congr 1; ring
      calc (1 - τ) • L₃₀ a₀ + ((1 - τ) * τ) • L₃₀ b + (τ • L₃₁ a₀ + (τ * τ) • L₃₀ b)
          = (1 - τ) • L₃₀ a₀ + τ • L₃₁ a₀ + (((1 - τ) * τ) • L₃₀ b + (τ * τ) • L₃₀ b) := by abel
        _ = (1 - τ) • L₃₀ a₀ + τ • L₃₁ a₀ + τ • L₃₀ b := by rw [hcoef]
        _ = (1 - τ) • L₃₀ a₀ + (τ • L₃₁ a₀ + τ • L₃₀ b) := by abel
    have hD_part : d.glued.op u₀ + τ • d.glued.op u₁ =
        (1 - τ) • d.glued.op u₀ + τ • (d.glued.op u₀ + d.glued.op u₁) := by
      rw [smul_add, sub_smul, one_smul]
      abel
    rw [hL_part, hD_part]
    simp only [smul_add]
    abel
  -- Get neck-supported defect representatives at τ = 0 and τ = 1
  obtain ⟨η₀, hη₀_rel, hη₀_supp, hη₀_norm⟩ := hDef₀ L d hd hDef₀L L₃₀ e₀ hGS₀ x
  obtain ⟨η₁, hη₁_rel, hη₁_supp, hη₁_norm⟩ := hDef₁ L d hd hDef₁L L₃₁ e₀ hGS₁' (ψ₁₁ x)
  -- Apply the base right inverse `hRinv_d` separately to `r₀` and `r₁`
  obtain ⟨w₀_s, hw₀_eq, hw₀_bd⟩ := hRinv_d r₀ η₀ hη₀_rel hη₀_supp
  obtain ⟨w₁_s, hw₁_eq, hw₁_bd⟩ := hRinv_d r₁ η₁ hη₁_rel hη₁_supp
  -- Zero-pad `w₀_s` and `w₁_s` and form `w = (1 - τ) • w₀ + τ • w₁`
  let w₀ : Aux (N₁ + N₂) × d.glued.W := (padAux w₀_s.1, w₀_s.2)
  let w₁ : Aux (N₁ + N₂) × d.glued.W := (padAux w₁_s.1, w₁_s.2)
  let w : Aux (N₁ + N₂) × d.glued.W := (1 - τ) • w₀ + τ • w₁
  have hw_solves : stabilizedValue d.glued.op (AffineStabData.affineMap L₃₀ L₃₁ τ) w =
      stabilizedValue d.glued.op (AffineStabData.affineMap L₃₀ L₃₁ τ) v := by
    have hw₀_val : stabilizedValue d.glued.op (AffineStabData.affineMap L₃₀ L₃₁ τ) w₀ = r₀ := by
      change AffineStabData.affineMap L₃₀ L₃₁ τ (padAux w₀_s.1) + d.glued.op w₀_s.2 = r₀
      rw [hpad_L₃τ]
      exact hw₀_eq
    have hw₁_val : stabilizedValue d.glued.op (AffineStabData.affineMap L₃₀ L₃₁ τ) w₁ = r₁ := by
      change AffineStabData.affineMap L₃₀ L₃₁ τ (padAux w₁_s.1) + d.glued.op w₁_s.2 = r₁
      rw [hpad_L₃τ]
      exact hw₁_eq
    rw [hdefect_affine]
    change stabilizedValue d.glued.op (AffineStabData.affineMap L₃₀ L₃₁ τ) ((1 - τ) • w₀ + τ • w₁) = _
    rw [map_add, map_smul, map_smul, hw₀_val, hw₁_val]
  -- Bound `gluedL2NormSq d hL2 I w < gluedL2NormSq d hL2 I v`
  have hw₀_sq : gluedL2NormSq d hL2 I w₀ ≤ C_rinv * (δ_err * ‖x‖) ^ 2 := by
    rw [hpad_normSq]
    have hnn : 0 ≤ Real.exp (δ * L) * Defect.neckFormNorm d A η₀ := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      unfold Defect.neckFormNorm chartSobolevNormVec chartSobolevNorm
      exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hsq : (Real.exp (δ * L) * Defect.neckFormNorm d A η₀) ^ 2 ≤ (δ_err * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ hnn hη₀_norm 2
    exact hw₀_bd.trans (mul_le_mul_of_nonneg_left hsq hC_rinv_pos.le)
  have hw₁_sq : gluedL2NormSq d hL2 I w₁ ≤ C_rinv * (δ_err * (C_ψ * ‖x‖)) ^ 2 := by
    rw [hpad_normSq]
    have hnn : 0 ≤ Real.exp (δ * L) * Defect.neckFormNorm d A η₁ := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      unfold Defect.neckFormNorm chartSobolevNormVec chartSobolevNorm
      exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hle : Real.exp (δ * L) * Defect.neckFormNorm d A η₁ ≤ δ_err * (C_ψ * ‖x‖) :=
      hη₁_norm.trans (mul_le_mul_of_nonneg_left (hψ₁₁_bound x) hδ_err_pos.le)
    have hsq : (Real.exp (δ * L) * Defect.neckFormNorm d A η₁) ^ 2 ≤ (δ_err * (C_ψ * ‖x‖)) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    exact hw₁_bd.trans (mul_le_mul_of_nonneg_left hsq hC_rinv_pos.le)
  have hw_sq : gluedL2NormSq d hL2 I w ≤ (c_low / 2) * ‖x‖ ^ 2 := by
    have h1 : gluedL2NormSq d hL2 I w ≤
        2 * gluedL2NormSq d hL2 I ((1 - τ) • w₀) + 2 * gluedL2NormSq d hL2 I (τ • w₁) :=
      gluedL2NormSq_add_le d hL2 I _ _
    rw [gluedL2NormSq_smul, gluedL2NormSq_smul] at h1
    have h1τ_sq : (1 - τ) ^ 2 ≤ 1 := by nlinarith
    have hτ_sq : τ ^ 2 ≤ 1 := by nlinarith
    have h2 : (1 - τ) ^ 2 * gluedL2NormSq d hL2 I w₀ ≤ gluedL2NormSq d hL2 I w₀ :=
      mul_le_of_le_one_left (gluedL2NormSq_nonneg d hL2 I w₀) h1τ_sq
    have h3 : τ ^ 2 * gluedL2NormSq d hL2 I w₁ ≤ gluedL2NormSq d hL2 I w₁ :=
      mul_le_of_le_one_left (gluedL2NormSq_nonneg d hL2 I w₁) hτ_sq
    have h4 : gluedL2NormSq d hL2 I w ≤
        2 * (C_rinv * (δ_err * ‖x‖) ^ 2) + 2 * (C_rinv * (δ_err * (C_ψ * ‖x‖)) ^ 2) := by
      linarith
    have h5 : 2 * (C_rinv * (δ_err * ‖x‖) ^ 2) + 2 * (C_rinv * (δ_err * (C_ψ * ‖x‖)) ^ 2) =
        (c_low / 2) * ‖x‖ ^ 2 := by
      have hfactor : 2 * (C_rinv * (δ_err * ‖x‖) ^ 2) + 2 * (C_rinv * (δ_err * (C_ψ * ‖x‖)) ^ 2) =
          (2 * C_rinv * (1 + C_ψ ^ 2)) * δ_err ^ 2 * ‖x‖ ^ 2 := by ring
      rw [hfactor, hδ_err_sq]
      dsimp only [denom]
      have hne : (4 * C_rinv * (1 + C_ψ ^ 2)) ≠ 0 := hdenom_pos.ne'
      field_simp [hne]
      ring
    exact h5 ▸ h4
  have hv_sq : c_low * ‖x‖ ^ 2 ≤ gluedL2NormSq d hL2 I v :=
    hLower L d hd hL2 hLowL e₀ hGS₀.2.1 τ hτ0 hτ1 x
  have hlt : gluedL2NormSq d hL2 I w < gluedL2NormSq d hL2 I v := by
    have hpos : 0 < c_low * ‖x‖ ^ 2 := mul_pos hc_low_pos (sq_pos_of_pos hx_norm_pos)
    linarith
  -- Conclude using `z = v - w ∈ stabilizedKernel d.glued.op (affineMap L₃₀ L₃₁ τ)`
  refine ⟨⟨v - w, ?_⟩, gluedL2Inner_sub_ne_zero_of_normSq_lt d hL2 I v w hlt⟩
  change stabilizedValue d.glued.op (AffineStabData.affineMap L₃₀ L₃₁ τ) (v - w) = 0
  rw [map_sub, hw_solves, sub_self]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Assemble

end
