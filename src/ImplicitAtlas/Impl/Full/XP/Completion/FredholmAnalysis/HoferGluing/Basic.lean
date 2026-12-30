import ImplicitAtlas.Specs.Full.EL.FloerGluingSplit
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.Basic

/-!
# Assembly of `XT3_FA2_HOFER_GLUE` ([FH93, Prop. 9 & Thm. 10]; Pardon (C.13.5), (C.13.21)–(C.13.24))

Reduces `FloerGluingExistence ∧ (∀ h : FamilyDet.PathLifting, FloerGluingSystem h)` to the six
flat direct child cards (`Formula`, `Preglue`, `Linear`, `ChoiceIndep`, `Naturality`,
`Associativity`) together with the already-completed `HoferLocal` and `floerTubeAnalysis` results.
-/

open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis

section Helpers

private noncomputable def stdAuxInnerProduct (n : ℕ) : AuxInnerProduct n where
  inner :=
    { toFun := fun a =>
        { toFun := fun b => ∑ i : Fin n, a i * b i
          map_add' := fun b₁ b₂ => by
            simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c b => by
            simp_rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm, Finset.mul_sum] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => by
        change ∑ i : Fin n, (a₁ i + a₂ i) * b i = (∑ i : Fin n, a₁ i * b i) + ∑ i : Fin n, a₂ i * b i
        simp_rw [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => LinearMap.ext fun b => by
        change ∑ i : Fin n, (c * a i) * b i = c * ∑ i : Fin n, a i * b i
        simp_rw [mul_assoc, Finset.mul_sum] }
  symm a b := show ∑ i : Fin n, a i * b i = ∑ i : Fin n, b i * a i from
    Finset.sum_congr rfl fun i _ => mul_comm (a i) (b i)
  nonneg a := show 0 ≤ ∑ i : Fin n, a i * a i from
    Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  pos a := by
    change (∑ i : Fin n, a i * a i = 0) ↔ a = 0
    constructor
    · intro h
      funext i
      have hi : a i * a i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (a j))).mp h i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    · intro h
      subst h
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]

private theorem apply_R0_of_matches {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (R₀ : (n₁ n₂ : ℕ) → (Aux n₁ →ₗ[ℝ] m₁.Y) → (Aux n₂ →ₗ[ℝ] m₂.Y) →
      (Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ) → ℝ)
    {n₁ n₂ n₁' n₂' : ℕ}
    {L₁ : Aux n₁ →ₗ[ℝ] m₁.Y} {L₁' : Aux n₁' →ₗ[ℝ] m₁.Y}
    {L₂ : Aux n₂ →ₗ[ℝ] m₂.Y} {L₂' : Aux n₂' →ₗ[ℝ] m₂.Y}
    {I : Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ}
    {I' : Aux (n₁' + n₂') →ₗ[ℝ] Aux (n₁' + n₂') →ₗ[ℝ] ℝ}
    (h₁ : n₁ = n₁') (h₂ : n₂ = n₂') (hL₁ : HEq L₁ L₁') (hL₂ : HEq L₂ L₂') (hI : HEq I I') :
    R₀ n₁ n₂ L₁ L₂ I = R₀ n₁' n₂' L₁' L₂' I' := by
  subst h₁
  subst h₂
  cases hL₁
  cases hL₂
  cases hI
  rfl

private noncomputable def canonicalTransport (h : PathLifting)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m m' : FloerModelledDatum T p q k δ)
    (hcls : floerRelativeClass m.stage.map = floerRelativeClass m'.stage.map) :
    m.orientation ≃ₗ[ℤ] m'.orientation :=
  (HoferLocal.proved.1 h T p q k δ m' m hcls).choose

private theorem exists_canonicalTransport (h : PathLifting)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m m' : FloerModelledDatum T p q k δ)
    (hcls : floerRelativeClass m.stage.map = floerRelativeClass m'.stage.map) :
    ∃ t : FloerTransport m m', t.orientation h = canonicalTransport h m m' hcls :=
  (HoferLocal.proved.1 h T p q k δ m' m hcls).choose_spec.1

private theorem transport_eq_canonical (h : PathLifting)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ}
    (hcls : floerRelativeClass m.stage.map = floerRelativeClass m'.stage.map)
    (t : FloerTransport m m') :
    t.orientation h = canonicalTransport h m m' hcls :=
  (HoferLocal.proved.1 h T p q k δ m' m hcls).choose_spec.2 (t.orientation h) ⟨t, rfl⟩

private theorem canonicalTransport_trans (h : PathLifting)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ m₂ m₃ : FloerModelledDatum T p q k δ)
    (h₁₂ : floerRelativeClass m₁.stage.map = floerRelativeClass m₂.stage.map)
    (h₂₃ : floerRelativeClass m₂.stage.map = floerRelativeClass m₃.stage.map) :
    (canonicalTransport h m₁ m₂ h₁₂).trans (canonicalTransport h m₂ m₃ h₂₃) =
      canonicalTransport h m₁ m₃ (h₁₂.trans h₂₃) := by
  obtain ⟨t₁, ht₁⟩ := exists_canonicalTransport h m₁ m₂ h₁₂
  obtain ⟨t₂, ht₂⟩ := exists_canonicalTransport h m₂ m₃ h₂₃
  obtain ⟨t₃, ht₃⟩ := HoferLocal.proved.2 h T p q k δ m₁ m₂ m₃ t₁ t₂
  rw [← ht₁, ← ht₂, ← ht₃]
  exact transport_eq_canonical h (h₁₂.trans h₂₃) t₃

private structure PairRef (h : PathLifting) {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ) : Type 1 where
  R₀ : FloerTube q → (n₁ n₂ : ℕ) → (Aux n₁ →ₗ[ℝ] m₁.Y) → (Aux n₂ →ₗ[ℝ] m₂.Y) →
    (Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ) → ℝ
  d₀ : FloerGluingDiagram m₁ m₂
  Φ₀ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₀.glued.orientation
  compat : ∀ (A : FloerTube q) (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (S : FloerStabilization d)
    (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃)
    (Φd : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation)
    (t : FloerTransport d₀.glued d.glued),
    d.IsPregluing A L → R₀ A S.n₁ S.n₂ S.L₁ S.L₂ S.innerF ≤ L → S.Glued κ →
    FloerGluingFormula d S κ Φd →
    Φ₀.trans (t.orientation h) = Φd

private noncomputable def mkPairRef (h : PathLifting)
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path) : PairRef h m₁ m₂ :=
  let hIndep : FloerGluingChoiceIndependent h :=
    ChoiceIndep.proved Formula.proved Preglue.proved Linear.proved h
  let A₀ : FloerTube q := Classical.choice (floerTubeAnalysis.1 T q)
  let C₁₀ : FloerCompactStabilization m₁ := Classical.choice (Preglue.proved.2 m₁)
  let C₂₀ : FloerCompactStabilization m₂ := Classical.choice (Preglue.proved.2 m₂)
  let I₀ : AuxInnerProduct (C₁₀.n + C₂₀.n) := stdAuxInnerProduct (C₁₀.n + C₂₀.n)
  let hR := hIndep m₁ m₂ hm
  let R₀ := Classical.choose hR
  let hP := Preglue.proved.1 m₁ m₂ hm A₀
  let hL := Linear.proved m₁ m₂ hm A₀ C₁₀ C₂₀ I₀
  let L₀ : ℝ := max (max (Classical.choose hP) (Classical.choose hL))
    (R₀ A₀ C₁₀.n C₂₀.n C₁₀.L C₂₀.L I₀.inner)
  let hd₀ := Classical.choose_spec hP L₀ (le_trans (le_max_left _ _) (le_max_left _ _))
  let d₀ : FloerGluingDiagram m₁ m₂ := Classical.choose hd₀
  let hd₀_pre : d₀.IsPregluing A₀ L₀ := (Classical.choose_spec hd₀).1
  let hd₀_top : d₀.L2Sub = ⊤ := (Classical.choose_spec hd₀).2
  let hS₀ := Classical.choose_spec hL L₀ d₀ hd₀_pre hd₀_top
    (le_trans (le_max_right _ _) (le_max_left _ _))
  let S₀ : FloerStabilization d₀ := Classical.choose hS₀
  let hκ₀ := Classical.choose_spec hS₀
  let κ₀ := Classical.choose hκ₀
  let hΦ₀ := Formula.proved d₀ S₀ κ₀
  let Φ₀ := Classical.choose hΦ₀
  { R₀ := R₀
    d₀ := d₀
    Φ₀ := Φ₀
    compat := fun A L d S κ Φd t hd_pre hL_ge hS_glued hΦd => by
      have hS₀_match : S₀.Matches C₁₀ C₂₀ I₀ := (Classical.choose_spec hκ₀).1
      have hS₀_glued : S₀.Glued κ₀ := (Classical.choose_spec hκ₀).2
      have hΦ₀_spec : FloerGluingFormula d₀ S₀ κ₀ Φ₀ := (Classical.choose_spec hΦ₀).1
      have hR₀_le : R₀ A₀ S₀.n₁ S₀.n₂ S₀.L₁ S₀.L₂ S₀.innerF ≤ L₀ := by
        rcases hS₀_match with ⟨h₁, h₂, hL₁, hL₂, hI⟩
        rw [apply_R0_of_matches (R₀ A₀) h₁ h₂ hL₁ hL₂ hI]
        exact le_max_right _ _
      exact Classical.choose_spec hR A₀ A L₀ L d₀ d S₀ S κ₀ κ Φ₀ Φd t
        hd₀_pre hR₀_le hS₀_glued hΦ₀_spec hd_pre hL_ge hS_glued hΦd }

private noncomputable def gluingPhiOf (h : PathLifting) {T : FloerTarget} {k : ℕ} {δ : ℝ}
    (ref : ∀ (p q r : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
      (m₂ : FloerModelledDatum T q r k δ),
      m₁.stage.path.matches m₂.stage.path → PairRef h m₁ m₂) :
    FloerGluingFamily T k δ :=
  fun p q r m₁ m₂ m₃ hm hc =>
    (ref p q r m₁ m₂ hm).Φ₀.trans
      (canonicalTransport h (ref p q r m₁ m₂ hm).d₀.glued m₃
        ((ref p q r m₁ m₂ hm).d₀.gluedClass.trans hc.symm))

private theorem gluingPhiOf_thirdNat (h : PathLifting) {T : FloerTarget} {k : ℕ} {δ : ℝ}
    (ref : ∀ (p q r : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
      (m₂ : FloerModelledDatum T q r k δ),
      m₁.stage.path.matches m₂.stage.path → PairRef h m₁ m₂) :
    ∀ (p q r : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
      (m₂ : FloerModelledDatum T q r k δ) (m₃ m₃' : FloerModelledDatum T p r k δ)
      (hm hc hc') (t₃ : FloerTransport m₃ m₃') (x₁ : m₁.orientation) (x₂ : m₂.orientation),
      gluingPhiOf h ref p q r m₁ m₂ m₃' hm hc' (x₁ ⊗ₜ[ℤ] x₂) =
        t₃.orientation h (gluingPhiOf h ref p q r m₁ m₂ m₃ hm hc (x₁ ⊗ₜ[ℤ] x₂)) := by
  intro p q r m₁ m₂ m₃ m₃' hm hc hc' t₃ x₁ x₂
  set rf := ref p q r m₁ m₂ hm
  have ht₃ : t₃.orientation h = canonicalTransport h m₃ m₃' (hc.trans hc'.symm) :=
    transport_eq_canonical h (hc.trans hc'.symm) t₃
  have hcomp := canonicalTransport_trans h rf.d₀.glued m₃ m₃'
    (rf.d₀.gluedClass.trans hc.symm) (hc.trans hc'.symm)
  dsimp only [gluingPhiOf, LinearEquiv.trans_apply]
  rw [ht₃]
  exact (congrArg (fun e => e (rf.Φ₀ (x₁ ⊗ₜ[ℤ] x₂))) hcomp).symm

private theorem gluingPhiOf_computed (h : PathLifting) {T : FloerTarget} {k : ℕ} {δ : ℝ}
    (ref : ∀ (p q r : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
      (m₂ : FloerModelledDatum T q r k δ),
      m₁.stage.path.matches m₂.stage.path → PairRef h m₁ m₂) :
    FloerGluingFamilyComputed (gluingPhiOf h ref) := by
  intro p q r m₁ m₂ hm A
  set rf := ref p q r m₁ m₂ hm
  refine ⟨rf.R₀ A, ?_⟩
  intro L d S κ hd_pre hL_ge hS_glued
  obtain ⟨Φd, hΦd, _⟩ := Formula.proved d S κ
  obtain ⟨t, ht⟩ := exists_canonicalTransport h rf.d₀.glued d.glued
    (rf.d₀.gluedClass.trans d.gluedClass.symm)
  have hEq : rf.Φ₀.trans (t.orientation h) = Φd :=
    rf.compat A L d S κ Φd t hd_pre hL_ge hS_glued hΦd
  have hΦ_eq : gluingPhiOf h ref p q r m₁ m₂ d.glued hm d.gluedClass = Φd := by
    dsimp only [gluingPhiOf]
    rw [← ht]
    exact hEq
  rw [hΦ_eq]
  exact hΦd

end Helpers

private theorem gluingExistence : FloerGluingExistence := by
  intro T p q r k δ m₁ m₂ hm
  obtain ⟨A⟩ := floerTubeAnalysis.1 T q
  obtain ⟨C₁⟩ := Preglue.proved.2 m₁
  obtain ⟨C₂⟩ := Preglue.proved.2 m₂
  let I : AuxInnerProduct (C₁.n + C₂.n) := stdAuxInnerProduct (C₁.n + C₂.n)
  obtain ⟨L_pre, hpre⟩ := Preglue.proved.1 m₁ m₂ hm A
  obtain ⟨L_lin, hlin⟩ := Linear.proved m₁ m₂ hm A C₁ C₂ I
  refine ⟨A, fun R₀ => ?_⟩
  let L : ℝ := max (max L_pre L_lin) (R₀ C₁.n C₂.n C₁.L C₂.L I.inner)
  obtain ⟨d, hd_pre, hd_top⟩ := hpre L (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨S, κ, hS_match, hS_glued⟩ :=
    hlin L d hd_pre hd_top (le_trans (le_max_right _ _) (le_max_left _ _))
  rcases hS_match with ⟨h₁, h₂, hL₁, hL₂, hI⟩
  have hR₀ : R₀ S.n₁ S.n₂ S.L₁ S.L₂ S.innerF ≤ L := by
    rw [apply_R0_of_matches R₀ h₁ h₂ hL₁ hL₂ hI]
    exact le_max_right _ _
  exact ⟨L, d, S, κ, hd_pre, hR₀, hS_glued, Formula.proved d S κ⟩

private theorem gluingSystem (h : PathLifting) : FloerGluingSystem h := by
  intro T k δ
  let ref : ∀ (p q r : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
      (m₂ : FloerModelledDatum T q r k δ),
      m₁.stage.path.matches m₂.stage.path → PairRef h m₁ m₂ :=
    fun _ _ _ m₁ m₂ hm => mkPairRef h m₁ m₂ hm
  have hThirdNat := gluingPhiOf_thirdNat h ref
  have hComputed := gluingPhiOf_computed h ref
  have hNat : FloerGluingFamilyNatural h (gluingPhiOf h ref) :=
    Naturality.proved Formula.proved Preglue.proved Linear.proved h T k δ
      (gluingPhiOf h ref) hThirdNat hComputed
  have hAssoc : FloerGluingFamilyAssoc (gluingPhiOf h ref) :=
    Associativity.proved Formula.proved Preglue.proved Linear.proved h T k δ
      (gluingPhiOf h ref) hNat hComputed
  exact ⟨gluingPhiOf h ref, hNat, hAssoc, hComputed⟩

/-- Reduction of `XT3_FA2_HOFER_GLUE` from the six flat direct child cards. -/
theorem proved :
    FloerGluingExistence ∧ (∀ h : PathLifting, FloerGluingSystem h) :=
  ⟨gluingExistence, gluingSystem⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing

end
