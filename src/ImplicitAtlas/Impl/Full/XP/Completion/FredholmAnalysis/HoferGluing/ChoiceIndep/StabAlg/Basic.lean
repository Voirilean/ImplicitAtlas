import ImplicitAtlas.Specs.Full.EL.FloerGluingChoiceIndepSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality.Basic

/-!
# C.13.5: Algebraic stabilization invariance of the kernel-gluing orientation formula

Proves `FloerGluingStabAlgIndep` (Pardon §C.13.2 (C.13.5) and §C.13.5 (C.13.21)–(C.13.22)):
at any fixed gluing diagram `d` with the standard Euclidean auxiliary inner product
`stdAuxInnerProduct`, the orientation isomorphism `Φ` characterized by `FloerGluingFormula`
is invariant under:
1. right zero-column extension `(C₁.addZero n₁', C₂.addZero n₂')`;
2. direct-sum block swap `(C₁.append C₁', C₂.append C₂') ↔ (C₁'.append C₁, C₂'.append C₂)`.
-/

noncomputable section

open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabAlg

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.DetFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality

set_option maxHeartbeats 800000

/-! ## Helper lemmas: orientations, target representatives, linear algebra, and frame determinants -/

section Helpers

/-- Two orientation isomorphisms on a gluing diagram agree if they agree on all pure tensors
evaluated at a single nonzero vector of `determinantModel d.glued.op`. -/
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

/-- Elements of a target model with a.e.-equal representatives are equal. -/
private theorem targetModel_eq_of_ae {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : FloerTargetModel x Y)
    {w w' : Y} {η η' : FloerForms x.raw}
    (h : m.rel w η) (h' : m.rel w' η') (hae : AEEqOnPlane η η') : w = w' := by
  have hcar : η' ∈ m.choice.targetCarrier := m.isRealization.rep_mem w' η' h'
  exact m.rel_injective (m.ae_rep w η η' h hae hcar) h'

/-- If two stabilizations on the same diagram agree on `L₁` and `L₂` at given auxiliary vectors,
then their glued maps `L₃` agree on the concatenated auxiliary vectors. -/
private theorem L3_eq_of_L1_L2_eq
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂} (S S' : FloerStabilization d)
    (a₁ : Aux S.n₁) (a₂ : Aux S.n₂) (a₁' : Aux S'.n₁) (a₂' : Aux S'.n₂)
    (h₁ : S.L₁ a₁ = S'.L₁ a₁') (h₂ : S.L₂ a₂ = S'.L₂ a₂') :
    S.L₃ (S.e.toLinearMap (a₁, a₂)) = S'.L₃ (S'.e.toLinearMap (a₁', a₂')) := by
  obtain ⟨η₁, hη₁⟩ := m₁.tgt.isRealization.exists_rep (S.L₁ a₁)
  obtain ⟨η₂, hη₂⟩ := m₂.tgt.isRealization.exists_rep (S.L₂ a₂)
  obtain ⟨η₃, hη₃, hae₃⟩ := S.Λ_glued a₁ a₂ η₁ η₂ hη₁ hη₂
  obtain ⟨η₃', hη₃', hae₃'⟩ := S'.Λ_glued a₁' a₂' η₁ η₂ (h₁ ▸ hη₁) (h₂ ▸ hη₂)
  exact targetModel_eq_of_ae d.glued.tgt hη₃ hη₃'
    (Filter.EventuallyEq.trans hae₃ (Filter.EventuallyEq.symm hae₃'))

/-- Product of two `ℝ`-linear equivalences. -/
private def prodEquiv {A B A' B' : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup A'] [Module ℝ A']
    [AddCommGroup B'] [Module ℝ B']
    (e₁ : A ≃ₗ[ℝ] A') (e₂ : B ≃ₗ[ℝ] B') : (A × B) ≃ₗ[ℝ] (A' × B') where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_add' p q := Prod.ext (map_add e₁ p.1 q.1) (map_add e₂ p.2 q.2)
  map_smul' c p := Prod.ext (map_smul e₁ c p.1) (map_smul e₂ c p.2)

/-- Canonical concatenation isomorphism `(Aux n × Aux m) ≃ₗ[ℝ] Aux (n + m)` via `Fin.addCases`. -/
private def auxEquivProd (n m : ℕ) : (Aux n × Aux m) ≃ₗ[ℝ] Aux (n + m) where
  toFun p := Fin.addCases p.1 p.2
  invFun a := (fun i => a (Fin.castAdd m i), fun j => a (Fin.natAdd n j))
  left_inv p := by
    ext i
    · change Fin.addCases p.1 p.2 (Fin.castAdd m i) = p.1 i
      exact Fin.addCases_left i
    · change Fin.addCases p.1 p.2 (Fin.natAdd n i) = p.2 i
      exact Fin.addCases_right i
  right_inv a := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change Fin.addCases (fun i => a (Fin.castAdd m i)) (fun j => a (Fin.natAdd n j))
        (Fin.castAdd m j) = a (Fin.castAdd m j)
      exact Fin.addCases_left j
    · change Fin.addCases (fun i => a (Fin.castAdd m i)) (fun j => a (Fin.natAdd n j))
        (Fin.natAdd n j) = a (Fin.natAdd n j)
      exact Fin.addCases_right j
  map_add' p q := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Prod.fst_add, Pi.add_apply, Fin.addCases_left]
    · simp only [Prod.snd_add, Pi.add_apply, Fin.addCases_right]
  map_smul' c p := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Prod.smul_fst, Pi.smul_apply, RingHom.id_apply, Fin.addCases_left]
    · simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, Fin.addCases_right]

private theorem stdAuxInnerProduct_addCases (n m : ℕ) (a₁ b₁ : Aux n) (a₂ b₂ : Aux m) :
    (stdAuxInnerProduct (n + m)).inner (Fin.addCases a₁ a₂) (Fin.addCases b₁ b₂) =
      (stdAuxInnerProduct n).inner a₁ b₁ + (stdAuxInnerProduct m).inner a₂ b₂ := by
  change (∑ i : Fin (n + m), Fin.addCases a₁ a₂ i * Fin.addCases b₁ b₂ i) =
    (∑ i : Fin n, a₁ i * b₁ i) + ∑ j : Fin m, a₂ j * b₂ j
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.addCases_left, Fin.addCases_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.addCases_right, Fin.addCases_right]

private theorem stdAuxInnerProduct_auxEquivProd (n m : ℕ) (a₁ b₁ : Aux n) (a₂ b₂ : Aux m) :
    (stdAuxInnerProduct (n + m)).inner (auxEquivProd n m (a₁, a₂)) (auxEquivProd n m (b₁, b₂)) =
      (stdAuxInnerProduct n).inner a₁ b₁ + (stdAuxInnerProduct m).inner a₂ b₂ :=
  stdAuxInnerProduct_addCases n m a₁ b₁ a₂ b₂

/-- `(-1 : ℝ) ^ k` is its own inverse. -/
private theorem neg_one_pow_inv (k : ℕ) : (((-1 : ℝ) ^ k)⁻¹) = (-1 : ℝ) ^ k := by
  have h : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  exact (eq_inv_of_mul_eq_one_left h).symm

/-- `(-1 : ℝ) ^ a = (-1 : ℝ) ^ b` when `a ≡ b [MOD 2]`. -/
private theorem neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

/-- `orientation.val` scales by `(-1)^k` under multiplication by `(-1)^k`. -/
private theorem orientation_val_neg_one_pow_smul {V : Type} [AddCommGroup V] [Module ℝ V]
    (x : integralOrientation V) (k : ℕ) (v : V) :
    (x.val (((-1 : ℝ) ^ k) • v) : ℝ) = (-1 : ℝ) ^ k * (x.val v : ℝ) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (-1 : ℝ) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [h1, one_smul, one_mul]
  · have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [h1, neg_one_smul, x.property.2 v]
    push_cast
    ring

/-- Abstract helper: `append a b e = push (append a b refl) e`. -/
private theorem append_eq_push {A B V : Type}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (a : Frame A) (b : Frame B) (e : (A × B) ≃ₗ[ℝ] V) :
    append a b e = push (append a b (LinearEquiv.refl ℝ _)) e := by
  have hp := push_append_compat (LinearEquiv.refl ℝ (A × B)) e
    (LinearEquiv.refl ℝ A) (LinearEquiv.refl ℝ B) e a b (fun _ => rfl)
  rw [push_refl_frame, push_refl_frame] at hp
  exact hp.symm

/-- Abstract determinant of swapping the last two blocks `(A × B) × C` vs `(A × C) × B`. -/
private theorem det_append_addZero_swap {A B C AB AC V : Type}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    [AddCommGroup AB] [Module ℝ AB] [FiniteDimensional ℝ AB]
    [AddCommGroup AC] [Module ℝ AC] [FiniteDimensional ℝ AC]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (a : Frame A) (b : Frame B) (c : Frame C)
    (eAB : (A × B) ≃ₗ[ℝ] AB) (eAC : (A × C) ≃ₗ[ℝ] AC)
    (e₁ : (AB × C) ≃ₗ[ℝ] V) (e₂ : (AC × B) ≃ₗ[ℝ] V)
    (hcompat : ∀ (x : A) (y : B) (z : C), e₁ (eAB (x, y), z) = e₂ (eAC (x, z), y)) :
    (append (append a b eAB) c e₁).det (append (append a c eAC) b e₂) =
      (-1 : ℝ) ^ (Module.finrank ℝ C * Module.finrank ℝ B) := by
  let φ : (A × (C × B)) ≃ₗ[ℝ] V :=
    (LinearEquiv.prodAssoc ℝ A C B).symm.trans ((prodEquiv eAC (LinearEquiv.refl ℝ B)).trans e₂)
  have h2 : append (append a c eAC) b e₂ = append a (append c b (LinearEquiv.refl ℝ _)) φ := by
    have hp := push_append_compat
      ((prodEquiv eAC (LinearEquiv.refl ℝ B)).trans e₂) e₂ eAC
      (LinearEquiv.refl ℝ B) (LinearEquiv.refl ℝ V)
      (append a c (LinearEquiv.refl ℝ _)) b (fun _ => rfl)
    rw [push_refl_frame, push_refl_frame, ← append_eq_push] at hp
    rw [hp.symm, append_assoc]
  have h1 : append (append a b eAB) c e₁ =
      append a (append b c (LinearEquiv.prodComm ℝ B C)) φ := by
    have hp1 := push_append_compat
      ((prodEquiv eAB (LinearEquiv.refl ℝ C)).trans e₁) e₁ eAB
      (LinearEquiv.refl ℝ C) (LinearEquiv.refl ℝ V)
      (append a b (LinearEquiv.refl ℝ _)) c (fun _ => rfl)
    rw [push_refl_frame, push_refl_frame, ← append_eq_push] at hp1
    rw [hp1.symm, append_assoc]
    have hp2 := push_append_compat
      ((LinearEquiv.prodAssoc ℝ A B C).symm.trans
        ((prodEquiv eAB (LinearEquiv.refl ℝ C)).trans e₁))
      φ (LinearEquiv.refl ℝ A) (LinearEquiv.prodComm ℝ B C) (LinearEquiv.refl ℝ V)
      a (append b c (LinearEquiv.refl ℝ _)) (fun p => by
        rcases p with ⟨x, ⟨y, z⟩⟩
        exact hcompat x y z)
    rw [push_refl_frame, push_refl_frame, ← append_eq_push] at hp2
    exact hp2
  rw [h1, h2,
    det_append_block ((LinearMap.fst ℝ A (C × B)) ∘ₗ φ.symm.toLinearMap) φ φ
      (fun p => by simp) (fun p => by simp) (fun _ => rfl),
    Basis.det_self, one_mul]
  exact det_append_swap c b (LinearEquiv.refl ℝ _)

/-- Abstract determinant of middle-swapping `(A × C) × (B × D)` vs `(A × B) × (C × D)`. -/
private theorem det_append_middleSwap_pair {A B C D AB AC BD V : Type}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    [AddCommGroup AB] [Module ℝ AB] [FiniteDimensional ℝ AB]
    [AddCommGroup AC] [Module ℝ AC] [FiniteDimensional ℝ AC]
    [AddCommGroup BD] [Module ℝ BD] [FiniteDimensional ℝ BD]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (a : Frame A) (b : Frame B) (c : Frame C) (d : Frame D)
    (eAB : (A × B) ≃ₗ[ℝ] AB) (eAC : (A × C) ≃ₗ[ℝ] AC) (eBD : (B × D) ≃ₗ[ℝ] BD)
    (e₁ : (AB × (C × D)) ≃ₗ[ℝ] V) (e₂ : (AC × BD) ≃ₗ[ℝ] V)
    (hcompat : ∀ (x : A) (y : B) (z : C) (w : D), e₂ (eAC (x, z), eBD (y, w)) = e₁ (eAB (x, y), (z, w))) :
    (append (append a c eAC) (append b d eBD) e₂).det
      (append (append a b eAB) (append c d (LinearEquiv.refl ℝ _)) e₁) =
      (-1 : ℝ) ^ (Module.finrank ℝ B * Module.finrank ℝ C) := by
  let ψ : ((A × B) × (C × D)) ≃ₗ[ℝ] V := (prodEquiv eAB (LinearEquiv.refl ℝ (C × D))).trans e₁
  have hA : append (append a b eAB) (append c d (LinearEquiv.refl ℝ _)) e₁ =
      append (append a b (LinearEquiv.refl ℝ _)) (append c d (LinearEquiv.refl ℝ _)) ψ := by
    have hp := push_append_compat ψ e₁ eAB (LinearEquiv.refl ℝ (C × D)) (LinearEquiv.refl ℝ V)
      (append a b (LinearEquiv.refl ℝ _)) (append c d (LinearEquiv.refl ℝ _)) (fun _ => rfl)
    rw [push_refl_frame, push_refl_frame, ← append_eq_push] at hp
    exact hp.symm
  have hB : append (append a c eAC) (append b d eBD) e₂ =
      append (append a c (LinearEquiv.refl ℝ _)) (append b d (LinearEquiv.refl ℝ _))
        ((middleSwap A B C D).trans ψ) := by
    have hp := push_append_compat ((middleSwap A B C D).trans ψ) e₂ eAC eBD (LinearEquiv.refl ℝ V)
      (append a c (LinearEquiv.refl ℝ _)) (append b d (LinearEquiv.refl ℝ _))
      (fun ⟨⟨x, z⟩, ⟨y, w⟩⟩ => (hcompat x y z w).symm)
    rw [push_refl_frame, ← append_eq_push, ← append_eq_push] at hp
    exact hp.symm
  rw [hA, hB]
  exact det_append_middle_swap a b c d ψ

/-- Abstract determinant of changing the left frame in `append _ b e`. -/
private theorem det_append_left {A B V : Type}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (a₁ a₂ : Frame A) (b : Frame B) (e : (A × B) ≃ₗ[ℝ] V) :
    (append a₁ b e).det (append a₂ b e) = a₁.det a₂ := by
  rw [det_append_block ((LinearMap.fst ℝ A B) ∘ₗ e.symm.toLinearMap) e e
    (fun p => by simp) (fun p => by simp) (fun _ => rfl), Basis.det_self, mul_one]

end Helpers

/-! ## Part 1: Right zero-column extension (`addZero`) -/

section AddZero

/-- Extract concrete auxiliary-space data from `Matches` for `addZero` without exposing
`FloerStabilization` record literals in the main proof. -/
private theorem matches_addZero_data
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂}
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (n₁' n₂' : ℕ) (S S' : FloerStabilization d)
    (hM : S.Matches C₁ C₂ (stdAuxInnerProduct (C₁.n + C₂.n)))
    (hM' : S'.Matches (C₁.addZero n₁') (C₂.addZero n₂')
      (stdAuxInnerProduct ((C₁.addZero n₁').n + (C₂.addZero n₂').n))) :
    ∃ (ι₁ : (Aux S.n₁ × Aux n₁') ≃ₗ[ℝ] Aux S'.n₁)
      (ι₂ : (Aux S.n₂ × Aux n₂') ≃ₗ[ℝ] Aux S'.n₂),
      S'.n₁ = S.n₁ + n₁' ∧ S'.n₂ = S.n₂ + n₂' ∧
      (∀ a b, S'.L₁ (ι₁ (a, b)) = S.L₁ a) ∧
      (∀ a b, S'.L₂ (ι₂ (a, b)) = S.L₂ a) ∧
      (∀ a₁ b₁ a₂ b₂, S.innerF (S.e (a₁, a₂)) (S.e (b₁, b₂)) =
        (stdAuxInnerProduct S.n₁).inner a₁ b₁ + (stdAuxInnerProduct S.n₂).inner a₂ b₂) ∧
      (∀ a₁ b₁ a₂ b₂, S'.innerF (S'.e (a₁, a₂)) (S'.e (b₁, b₂)) =
        (stdAuxInnerProduct S'.n₁).inner a₁ b₁ + (stdAuxInnerProduct S'.n₂).inner a₂ b₂) ∧
      (∀ a₁ a₁' b₁ b₁', (stdAuxInnerProduct S'.n₁).inner (ι₁ (a₁, b₁)) (ι₁ (a₁', b₁')) =
        (stdAuxInnerProduct S.n₁).inner a₁ a₁' + (stdAuxInnerProduct n₁').inner b₁ b₁') ∧
      (∀ a₂ a₂' b₂ b₂', (stdAuxInnerProduct S'.n₂).inner (ι₂ (a₂, b₂)) (ι₂ (a₂', b₂')) =
        (stdAuxInnerProduct S.n₂).inner a₂ a₂' + (stdAuxInnerProduct n₂').inner b₂ b₂') := by
  rcases S with ⟨n₁, n₂, L₁, L₂, L₃, surj₁, surj₂, surj₃, away₁, away₂, away₃,
    e, e_apply, Λ_glued, innerF, innerF_symm, innerF_nonneg, innerF_pos,
    kernel_le, proj, proj_mem, proj_ortho⟩
  rcases S' with ⟨m₁n, m₂n, L₁', L₂', L₃', surj₁', surj₂', surj₃', away₁', away₂', away₃',
    e', e'_apply, Λ_glued', innerF', innerF'_symm, innerF'_nonneg, innerF'_pos,
    kernel_le', proj', proj'_mem, proj'_ortho⟩
  rcases hM with ⟨hn₁, hn₂, hL₁, hL₂, hI⟩
  rcases hM' with ⟨hm₁n, hm₂n, hL₁', hL₂', hI'⟩
  dsimp only [FloerCompactStabilization.addZero] at hm₁n hm₂n
  subst hn₁; subst hn₂; subst hm₁n; subst hm₂n
  cases eq_of_heq hL₁; cases eq_of_heq hL₂; cases eq_of_heq hI
  cases eq_of_heq hL₁'; cases eq_of_heq hL₂'; cases eq_of_heq hI'
  refine ⟨auxEquivProd C₁.n n₁', auxEquivProd C₂.n n₂', rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    change C₁.L (fun i => Fin.addCases a b (Fin.castAdd n₁' i)) = C₁.L a
    congr 1; funext i; exact Fin.addCases_left i
  · intro a b
    change C₂.L (fun i => Fin.addCases a b (Fin.castAdd n₂' i)) = C₂.L a
    congr 1; funext i; exact Fin.addCases_left i
  · intro a₁ b₁ a₂ b₂
    have ha : e (a₁, a₂) = Fin.addCases a₁ a₂ := funext (e_apply a₁ a₂)
    have hb : e (b₁, b₂) = Fin.addCases b₁ b₂ := funext (e_apply b₁ b₂)
    change (stdAuxInnerProduct (C₁.n + C₂.n)).inner (e (a₁, a₂)) (e (b₁, b₂)) = _
    rw [ha, hb]; exact stdAuxInnerProduct_addCases C₁.n C₂.n a₁ b₁ a₂ b₂
  · intro a₁ b₁ a₂ b₂
    have ha : e' (a₁, a₂) = Fin.addCases a₁ a₂ := funext (e'_apply a₁ a₂)
    have hb : e' (b₁, b₂) = Fin.addCases b₁ b₂ := funext (e'_apply b₁ b₂)
    change (stdAuxInnerProduct ((C₁.n + n₁') + (C₂.n + n₂'))).inner (e' (a₁, a₂)) (e' (b₁, b₂)) = _
    rw [ha, hb]; exact stdAuxInnerProduct_addCases (C₁.n + n₁') (C₂.n + n₂') a₁ b₁ a₂ b₂
  · intro a₁ a₁' b₁ b₁'
    exact stdAuxInnerProduct_auxEquivProd C₁.n n₁' a₁ a₁' b₁ b₁'
  · intro a₂ a₂' b₂ b₂'
    exact stdAuxInnerProduct_auxEquivProd C₂.n n₂' a₂ a₂' b₂ b₂'

/-- Extending a stabilization `L : Aux n →ₗ[ℝ] Y` by a zero block `G` via `ι : (Aux n × G) ≃ₗ[ℝ] Aux n'`
multiplies `stabilizationScalar` on appended frames by `(-1)^((dim K + dim F) * dim G)`. -/
private theorem stabilizationScalar_addZero
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n n' : ℕ} {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (D : W →L[ℝ] Y) (h : fredholmCondition D)
    (L : Aux n →ₗ[ℝ] Y) (L' : Aux n' →ₗ[ℝ] Y)
    (hs : Function.Surjective (stabilizedValue D L))
    (hs' : Function.Surjective (stabilizedValue D L'))
    (ι : (Aux n × G) ≃ₗ[ℝ] Aux n')
    (hL' : ∀ a g, L' (ι (a, g)) = L a)
    (eK : (stabilizedKernel D L × G) ≃ₗ[ℝ] stabilizedKernel D L')
    (heK : ∀ p g, (eK (p, g) : Aux n' × W) = (ι ((p : Aux n × W).1, g), (p : Aux n × W).2))
    (k : Frame (stabilizedKernel D L)) (f : Frame (Aux n)) (g : Frame G)
    (x : determinantModel D) :
    letI := stabilized_finite D L h
    letI := stabilized_finite D L' h
    stabilizationScalar D h L' hs' (append k g eK) (append f g ι) x =
      (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D L) + Module.finrank ℝ (Aux n)) *
        Module.finrank ℝ G) *
      stabilizationScalar D h L hs k f x := by
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  letI := stabilized_finite D L h
  letI := stabilized_finite D L' h
  -- Identify `stabilizationImage D L × G ≃ₗ[ℝ] stabilizationImage D L'`
  let eB_fun : (stabilizationImage D L × G) →ₗ[ℝ] stabilizationImage D L' :=
    { toFun := fun p => ⟨ι (p.1.1, p.2), by
        obtain ⟨k₀, hk₀⟩ := p.1.2
        refine ⟨eK (k₀, p.2), ?_⟩
        change (eK (k₀, p.2) : Aux n' × W).1 = ι (p.1.1, p.2)
        rw [heK]
        exact congrArg (fun z => ι (z, p.2)) hk₀⟩
      map_add' := fun p q => Subtype.ext (by
        change ι (p.1.1 + q.1.1, p.2 + q.2) = ι (p.1.1, p.2) + ι (q.1.1, q.2)
        rw [← map_add]; rfl)
      map_smul' := fun c p => Subtype.ext (by
        change ι (c • p.1.1, c • p.2) = c • ι (p.1.1, p.2)
        rw [← map_smul]; rfl) }
  have heB_bij : Function.Bijective eB_fun := by
    constructor
    · rintro ⟨⟨a₁, ha₁⟩, g₁⟩ ⟨⟨a₂, ha₂⟩, g₂⟩ heq
      have h1 : ι (a₁, g₁) = ι (a₂, g₂) := congrArg Subtype.val heq
      have h2 := Prod.ext_iff.mp (ι.injective h1)
      exact Prod.ext (Subtype.ext h2.1) h2.2
    · rintro ⟨a', ⟨k', hk'⟩⟩
      obtain ⟨⟨k₀, g₀⟩, rfl⟩ := eK.surjective k'
      refine ⟨(⟨(k₀ : Aux n × W).1, ⟨k₀, rfl⟩⟩, g₀), Subtype.ext ?_⟩
      change ι ((k₀ : Aux n × W).1, g₀) = a'
      have h1 : (eK (k₀, g₀) : Aux n' × W).1 = a' := hk'
      rw [heK] at h1
      exact h1
  let eB : (stabilizationImage D L × G) ≃ₗ[ℝ] stabilizationImage D L' :=
    LinearEquiv.ofBijective eB_fun heB_bij
  -- Build compatible lifts `s'` and `t'` from `s` and `t`
  let s := projectionLift D L
  let t := boundaryLift D L hs
  let s' : Lift (projectImage D L') :=
    ⟨{ toFun := fun β' => eK (s.val (eB.symm β').1, (eB.symm β').2)
       map_add' := fun x y => by
         simp only [map_add, Prod.fst_add, Prod.snd_add]
         exact map_add eK (s.val (eB.symm x).1, (eB.symm x).2)
           (s.val (eB.symm y).1, (eB.symm y).2)
       map_smul' := fun c x => by
         simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
         exact map_smul eK c (s.val (eB.symm x).1, (eB.symm x).2) }, by
      apply LinearMap.ext
      intro β'
      obtain ⟨⟨β, γ⟩, rfl⟩ := eB.surjective β'
      apply Subtype.ext
      change (eK (s.val (eB.symm (eB (β, γ))).1, (eB.symm (eB (β, γ))).2) : Aux n' × W).1 = ι (β.1, γ)
      rw [eB.symm_apply_apply, heK]
      have hsβ : (s.val β : Aux n × W).1 = β.1 := congrArg Subtype.val (LinearMap.congr_fun s.property β)
      rw [hsβ]⟩
  let t' : Lift (stabilizationBoundary D L') :=
    ⟨{ toFun := fun c => ι (t.val c, (0 : G))
       map_add' := fun x y => by
         change ι (t.val (x + y), (0 : G)) = ι (t.val x, (0 : G)) + ι (t.val y, (0 : G))
         rw [← map_add]
         exact congrArg ι (Prod.ext (map_add t.val x y) (add_zero (0 : G)).symm)
       map_smul' := fun r x => by
         change ι (t.val (r • x), (0 : G)) = r • ι (t.val x, (0 : G))
         rw [← map_smul]
         exact congrArg ι (Prod.ext (map_smul t.val r x) (smul_zero r).symm) }, by
      apply LinearMap.ext
      intro c
      change (LinearMap.range D.toLinearMap).mkQ (L' (ι (t.val c, 0))) = c
      rw [hL']
      exact LinearMap.congr_fun t.property c⟩
  -- Choose adapted frames for `L` and `L'`
  let a : Frame (operatorKernel D) := Module.finBasis ℝ _
  let b : Frame (stabilizationImage D L) := Module.finBasis ℝ _
  let c : Frame (operatorCokernel D) := Module.finBasis ℝ _
  let k₀ : Frame (stabilizedKernel D L) := append b a (kernelSplit D L s)
  let f₀ : Frame (Aux n) := append b c (auxiliarySplit D L t)
  let k_adapt : Frame (stabilizedKernel D L') :=
    append (append b g eB) a (kernelSplit D L' s')
  let f_adapt : Frame (Aux n') :=
    append (append b g eB) c (auxiliarySplit D L' t')
  let k_our : Frame (stabilizedKernel D L') := append k₀ g eK
  let f_our : Frame (Aux n') := append f₀ g ι
  have hdetK : k_our.det k_adapt =
      (-1 : ℝ) ^ (Module.finrank ℝ G * Module.finrank ℝ (operatorKernel D)) := by
    refine det_append_addZero_swap b a g (kernelSplit D L s) eB eK (kernelSplit D L' s') ?_
    intro β α γ
    apply Subtype.ext
    change (eK (s.val β + stabilizationInclusion D L α, γ) : Aux n' × W) =
      (s'.val (eB (β, γ)) + stabilizationInclusion D L' α : Aux n' × W)
    rw [heK]
    change (ι ((s.val β : Aux n × W).1 + 0, γ), (s.val β : Aux n × W).2 + α.1) =
      (eK (s.val (eB.symm (eB (β, γ))).1, (eB.symm (eB (β, γ))).2) : Aux n' × W) + (0, α.1)
    rw [eB.symm_apply_apply, heK, add_zero]
    exact Prod.ext (add_zero _).symm rfl
  have hdetF : f_adapt.det f_our =
      (-1 : ℝ) ^ (Module.finrank ℝ G * Module.finrank ℝ (operatorCokernel D)) := by
    have hswap : f_our.det f_adapt =
        (-1 : ℝ) ^ (Module.finrank ℝ G * Module.finrank ℝ (operatorCokernel D)) := by
      refine det_append_addZero_swap b c g (auxiliarySplit D L t) eB ι (auxiliarySplit D L' t') ?_
      intro β δ γ
      change ι (t.val δ + β.1, γ) = ι (t.val δ, (0 : G)) + ι (β.1, γ)
      rw [← map_add]
      exact congrArg ι (Prod.ext rfl (zero_add γ).symm)
    have hinv := det_frame_swap f_our f_adapt
    rw [hswap] at hinv
    have hsq : (-1 : ℝ) ^ (Module.finrank ℝ G * Module.finrank ℝ (operatorCokernel D)) *
        (-1 : ℝ) ^ (Module.finrank ℝ G * Module.finrank ℝ (operatorCokernel D)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) (hinv.trans hsq.symm)
  -- Compare adapted scalars and change frames to `(k, f)`
  have hadapt_eq :
      stabilizationScalar D h L' hs' k_adapt f_adapt x =
        stabilizationScalar D h L hs k₀ f₀ x := by
    rw [stabilizationScalar, LinearEquiv.trans_apply, stabilizationScalar, LinearEquiv.trans_apply,
      chartChoices_spec D L' h hs' a (append b g eB) c s' t',
      chartChoices_spec D L h hs a b c s t,
      adaptedChart_coordinate, adaptedChart_coordinate]
  have hstep1 :
      stabilizationScalar D h L' hs' k_our f_our x =
        (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D L) + Module.finrank ℝ (Aux n)) *
          Module.finrank ℝ G) *
        stabilizationScalar D h L hs k₀ f₀ x := by
    rw [stabilizationScalar_frameChange D h L' hs' k_adapt k_our f_adapt f_our x,
      hdetK, hdetF, hadapt_eq, ← pow_add]
    congr 1
    apply neg_one_pow_eq_of_mod_two
    have hdimK : Module.finrank ℝ (stabilizedKernel D L) =
        Module.finrank ℝ (stabilizationImage D L) + Module.finrank ℝ (operatorKernel D) := by
      rw [← (kernelSplit D L s).finrank_eq, Module.finrank_prod]
    have hdimF : Module.finrank ℝ (Aux n) =
        Module.finrank ℝ (stabilizationImage D L) + Module.finrank ℝ (operatorCokernel D) := by
      rw [← (auxiliarySplit D L t).finrank_eq, Module.finrank_prod]
    rw [hdimK, hdimF]
    have hsum : (Module.finrank ℝ (stabilizationImage D L) + Module.finrank ℝ (operatorKernel D) +
        (Module.finrank ℝ (stabilizationImage D L) + Module.finrank ℝ (operatorCokernel D))) *
        Module.finrank ℝ G =
        Module.finrank ℝ G * Module.finrank ℝ (operatorKernel D) +
        Module.finrank ℝ G * Module.finrank ℝ (operatorCokernel D) +
        2 * (Module.finrank ℝ (stabilizationImage D L) * Module.finrank ℝ G) := by ring
    rw [hsum, Nat.add_mul_mod_self_left]
  -- Now change frames from `(k₀, f₀)` to `(k, f)`
  have hdetK' : (append k g eK).det k_our = k.det k₀ := det_append_left k k₀ g eK
  have hdetF' : f_our.det (append f g ι) = f₀.det f := det_append_left f₀ f g ι
  rw [stabilizationScalar_frameChange D h L' hs' k_our (append k g eK) f_our (append f g ι) x,
    hdetK', hdetF', hstep1,
    stabilizationScalar_frameChange D h L hs k₀ k f₀ f x]
  ring

private theorem stabilizationScalar_addZero_symm_one
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n n' : ℕ} {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (D : W →L[ℝ] Y) (h : fredholmCondition D)
    (L : Aux n →ₗ[ℝ] Y) (L' : Aux n' →ₗ[ℝ] Y)
    (hs : Function.Surjective (stabilizedValue D L))
    (hs' : Function.Surjective (stabilizedValue D L'))
    (ι : (Aux n × G) ≃ₗ[ℝ] Aux n')
    (hL' : ∀ a g, L' (ι (a, g)) = L a)
    (eK : (stabilizedKernel D L × G) ≃ₗ[ℝ] stabilizedKernel D L')
    (heK : ∀ p g, (eK (p, g) : Aux n' × W) = (ι ((p : Aux n × W).1, g), (p : Aux n × W).2))
    (k : Frame (stabilizedKernel D L)) (f : Frame (Aux n)) (g : Frame G) :
    letI := stabilized_finite D L h
    letI := stabilized_finite D L' h
    (stabilizationScalar D h L' hs' (append k g eK) (append f g ι)).symm 1 =
      ((-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D L) + Module.finrank ℝ (Aux n)) *
        Module.finrank ℝ G)) •
      (stabilizationScalar D h L hs k f).symm 1 := by
  letI := stabilized_finite D L h
  letI := stabilized_finite D L' h
  have h1 := linearEquiv_symm_one_of_apply_eq
    (stabilizationScalar D h L hs k f)
    (stabilizationScalar D h L' hs' (append k g eK) (append f g ι))
    ((-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D L) + Module.finrank ℝ (Aux n)) *
      Module.finrank ℝ G))
    (pow_ne_zero _ (by norm_num))
    (fun y => stabilizationScalar_addZero D h L L' hs hs' ι hL' eK heK k f g y)
  rw [neg_one_pow_inv] at h1
  exact h1

/-- Part 1 of `FloerGluingStabAlgIndep`: invariance under right zero-column extension. -/
private theorem stabAlg_addZero
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (n₁' n₂' : ℕ)
    (S S' : FloerStabilization d)
    (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃)
    (κ' : (stabilizedKernel m₁.op S'.L₁ × stabilizedKernel m₂.op S'.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S'.L₃)
    (Φ Φ' : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation)
    (hM : S.Matches C₁ C₂ (stdAuxInnerProduct (C₁.n + C₂.n)))
    (hG : S.Glued κ) (hF : FloerGluingFormula d S κ Φ)
    (hM' : S'.Matches (C₁.addZero n₁') (C₂.addZero n₂')
      (stdAuxInnerProduct ((C₁.addZero n₁').n + (C₂.addZero n₂').n)))
    (hG' : S'.Glued κ') (hF' : FloerGluingFormula d S' κ' Φ') :
    Φ = Φ' := by
  obtain ⟨ι₁, ι₂, hn₁', hn₂', hL₁_eq, hL₂_eq, hinner_S, hinner_S', hinner_ι₁, hinner_ι₂⟩ :=
    matches_addZero_data C₁ C₂ n₁' n₂' S S' hM hM'
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op S.L₁) :=
    stabilized_finite m₁.op S.L₁ m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op S.L₂) :=
    stabilized_finite m₂.op S.L₂ m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel d.glued.op S.L₃) :=
    stabilized_finite d.glued.op S.L₃ d.glued.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op S'.L₁) :=
    stabilized_finite m₁.op S'.L₁ m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op S'.L₂) :=
    stabilized_finite m₂.op S'.L₂ m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel d.glued.op S'.L₃) :=
    stabilized_finite d.glued.op S'.L₃ d.glued.fredholm
  -- Glued auxiliary equivalence `(Aux (S.n₁ + S.n₂) × (Aux n₁' × Aux n₂')) ≃ₗ[ℝ] Aux (S'.n₁ + S'.n₂)`
  let ι₃ : (Aux (S.n₁ + S.n₂) × (Aux n₁' × Aux n₂')) ≃ₗ[ℝ] Aux (S'.n₁ + S'.n₂) :=
    (prodEquiv S.e.symm (LinearEquiv.refl ℝ (Aux n₁' × Aux n₂'))).trans
      ((middleSwap (Aux S.n₁) (Aux S.n₂) (Aux n₁') (Aux n₂')).symm.trans
        ((prodEquiv ι₁ ι₂).trans S'.e))
  have hι₃_apply : ∀ a₁ a₂ b₁ b₂,
      ι₃ (S.e (a₁, a₂), (b₁, b₂)) = S'.e (ι₁ (a₁, b₁), ι₂ (a₂, b₂)) := by
    intro a₁ a₂ b₁ b₂
    change S'.e (ι₁ ((S.e.symm (S.e (a₁, a₂))).1, b₁), ι₂ ((S.e.symm (S.e (a₁, a₂))).2, b₂)) = _
    rw [S.e.symm_apply_apply]
  have hL₃_eq : ∀ a b, S'.L₃ (ι₃ (a, b)) = S.L₃ a := by
    intro a b
    obtain ⟨⟨a₁, a₂⟩, rfl⟩ := S.e.surjective a
    rcases b with ⟨b₁, b₂⟩
    rw [hι₃_apply]
    exact (L3_eq_of_L1_L2_eq S S' a₁ a₂ (ι₁ (a₁, b₁)) (ι₂ (a₂, b₂))
      (hL₁_eq a₁ b₁).symm (hL₂_eq a₂ b₂).symm).symm
  -- Orthogonality of `ι₃` for `S'.innerF`
  have hι₃_inner : ∀ (a a' : Aux (S.n₁ + S.n₂)) (b b' : Aux n₁' × Aux n₂'),
      S'.innerF (ι₃ (a, b)) (ι₃ (a', b')) =
        S.innerF a a' +
          (stdAuxInnerProduct n₁').inner b.1 b'.1 +
          (stdAuxInnerProduct n₂').inner b.2 b'.2 := by
    intro a a' b b'
    obtain ⟨⟨a₁, a₂⟩, rfl⟩ := S.e.surjective a
    obtain ⟨⟨a₁', a₂'⟩, rfl⟩ := S.e.surjective a'
    rcases b with ⟨b₁, b₂⟩; rcases b' with ⟨b₁', b₂'⟩
    rw [hι₃_apply, hι₃_apply, hinner_S', hinner_ι₁, hinner_ι₂, hinner_S]
    ring
  -- Kernel equivalences `eK₁`, `eK₂`, `eK₃`
  let eK₁ : (stabilizedKernel m₁.op S.L₁ × Aux n₁') ≃ₗ[ℝ] stabilizedKernel m₁.op S'.L₁ :=
    { toFun := fun p => ⟨(ι₁ ((p.1 : Aux S.n₁ × m₁.W).1, p.2), (p.1 : Aux S.n₁ × m₁.W).2), by
        change S'.L₁ (ι₁ ((p.1 : Aux S.n₁ × m₁.W).1, p.2)) + m₁.op (p.1 : Aux S.n₁ × m₁.W).2 = 0
        rw [hL₁_eq]; exact p.1.2⟩
      invFun := fun q => (⟨((ι₁.symm (q : Aux S'.n₁ × m₁.W).1).1,
          (q : Aux S'.n₁ × m₁.W).2), by
        change S.L₁ (ι₁.symm (q : Aux S'.n₁ × m₁.W).1).1 + m₁.op (q : Aux S'.n₁ × m₁.W).2 = 0
        rw [← hL₁_eq _ (ι₁.symm (q : Aux S'.n₁ × m₁.W).1).2, Prod.mk.eta, ι₁.apply_symm_apply]
        exact q.2⟩, (ι₁.symm (q : Aux S'.n₁ × m₁.W).1).2)
      left_inv := fun ⟨⟨⟨a, w⟩, h⟩, b⟩ => by simp [ι₁.symm_apply_apply]
      right_inv := fun ⟨⟨a', w⟩, h⟩ => by
        apply Subtype.ext
        change (ι₁ ((ι₁.symm a').1, (ι₁.symm a').2), w) = (a', w)
        rw [Prod.mk.eta, ι₁.apply_symm_apply]
      map_add' := fun p q => Subtype.ext (Prod.ext
        (map_add ι₁ ((p.1 : Aux S.n₁ × m₁.W).1, p.2) ((q.1 : Aux S.n₁ × m₁.W).1, q.2)) rfl)
      map_smul' := fun c p => Subtype.ext (Prod.ext
        (map_smul ι₁ c ((p.1 : Aux S.n₁ × m₁.W).1, p.2)) rfl) }
  let eK₂ : (stabilizedKernel m₂.op S.L₂ × Aux n₂') ≃ₗ[ℝ] stabilizedKernel m₂.op S'.L₂ :=
    { toFun := fun p => ⟨(ι₂ ((p.1 : Aux S.n₂ × m₂.W).1, p.2), (p.1 : Aux S.n₂ × m₂.W).2), by
        change S'.L₂ (ι₂ ((p.1 : Aux S.n₂ × m₂.W).1, p.2)) + m₂.op (p.1 : Aux S.n₂ × m₂.W).2 = 0
        rw [hL₂_eq]; exact p.1.2⟩
      invFun := fun q => (⟨((ι₂.symm (q : Aux S'.n₂ × m₂.W).1).1,
          (q : Aux S'.n₂ × m₂.W).2), by
        change S.L₂ (ι₂.symm (q : Aux S'.n₂ × m₂.W).1).1 + m₂.op (q : Aux S'.n₂ × m₂.W).2 = 0
        rw [← hL₂_eq _ (ι₂.symm (q : Aux S'.n₂ × m₂.W).1).2, Prod.mk.eta, ι₂.apply_symm_apply]
        exact q.2⟩, (ι₂.symm (q : Aux S'.n₂ × m₂.W).1).2)
      left_inv := fun ⟨⟨⟨a, w⟩, h⟩, b⟩ => by simp [ι₂.symm_apply_apply]
      right_inv := fun ⟨⟨a', w⟩, h⟩ => by
        apply Subtype.ext
        change (ι₂ ((ι₂.symm a').1, (ι₂.symm a').2), w) = (a', w)
        rw [Prod.mk.eta, ι₂.apply_symm_apply]
      map_add' := fun p q => Subtype.ext (Prod.ext
        (map_add ι₂ ((p.1 : Aux S.n₂ × m₂.W).1, p.2) ((q.1 : Aux S.n₂ × m₂.W).1, q.2)) rfl)
      map_smul' := fun c p => Subtype.ext (Prod.ext
        (map_smul ι₂ c ((p.1 : Aux S.n₂ × m₂.W).1, p.2)) rfl) }
  let eK₃ : (stabilizedKernel d.glued.op S.L₃ × (Aux n₁' × Aux n₂')) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S'.L₃ :=
    { toFun := fun p => ⟨(ι₃ ((p.1 : Aux (S.n₁ + S.n₂) × d.glued.W).1, p.2),
          (p.1 : Aux (S.n₁ + S.n₂) × d.glued.W).2), by
        change S'.L₃ (ι₃ ((p.1 : Aux (S.n₁ + S.n₂) × d.glued.W).1, p.2)) +
          d.glued.op (p.1 : Aux (S.n₁ + S.n₂) × d.glued.W).2 = 0
        rw [hL₃_eq]; exact p.1.2⟩
      invFun := fun q => (⟨((ι₃.symm (q : Aux (S'.n₁ + S'.n₂) × d.glued.W).1).1,
          (q : Aux (S'.n₁ + S'.n₂) × d.glued.W).2), by
        change S.L₃ (ι₃.symm (q : Aux (S'.n₁ + S'.n₂) × d.glued.W).1).1 +
          d.glued.op (q : Aux (S'.n₁ + S'.n₂) × d.glued.W).2 = 0
        rw [← hL₃_eq _ (ι₃.symm (q : Aux (S'.n₁ + S'.n₂) × d.glued.W).1).2,
          Prod.mk.eta, ι₃.apply_symm_apply]
        exact q.2⟩, (ι₃.symm (q : Aux (S'.n₁ + S'.n₂) × d.glued.W).1).2)
      left_inv := fun ⟨⟨⟨a, w⟩, h⟩, b⟩ => by simp [ι₃.symm_apply_apply]
      right_inv := fun ⟨⟨a', w⟩, h⟩ => by
        apply Subtype.ext
        change (ι₃ ((ι₃.symm a').1, (ι₃.symm a').2), w) = (a', w)
        rw [Prod.mk.eta, ι₃.apply_symm_apply]
      map_add' := fun p q => Subtype.ext (Prod.ext
        (map_add ι₃ ((p.1 : Aux (S.n₁ + S.n₂) × d.glued.W).1, p.2)
          ((q.1 : Aux (S.n₁ + S.n₂) × d.glued.W).1, q.2)) rfl)
      map_smul' := fun c p => Subtype.ext (Prod.ext
        (map_smul ι₃ c ((p.1 : Aux (S.n₁ + S.n₂) × d.glued.W).1, p.2)) rfl) }
  -- Prove `κ' (eK₁ (x₁, b₁), eK₂ (x₂, b₂)) = eK₃ (κ (x₁, x₂), (b₁, b₂))`
  have hκ_compat : ∀ (x₁ : stabilizedKernel m₁.op S.L₁) (b₁ : Aux n₁')
      (x₂ : stabilizedKernel m₂.op S.L₂) (b₂ : Aux n₂'),
      κ' (eK₁ (x₁, b₁), eK₂ (x₂, b₂)) = eK₃ (κ (x₁, x₂), (b₁, b₂)) := by
    intro x₁ b₁ x₂ b₂
    let z : stabilizedKernel d.glued.op S'.L₃ := eK₃ (κ (x₁, x₂), (b₁, b₂))
    let w : stabilizedKernel d.glued.op S'.L₃ := κ' (eK₁ (x₁, b₁), eK₂ (x₂, b₂))
    let diff : stabilizedKernel d.glued.op S'.L₃ := w - z
    have hortho : ∀ k' : stabilizedKernel d.glued.op S'.L₃,
        S'.innerF ((diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).1)
          ((k' : Aux (S'.n₁ + S'.n₂) × d.glued.W).1) +
        d.inner ⟨(diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).2, S'.kernel_le _ diff.property⟩
          ⟨(k' : Aux (S'.n₁ + S'.n₂) × d.glued.W).2, S'.kernel_le _ k'.property⟩ = 0 := by
      intro k'
      obtain ⟨⟨k₀, ⟨c₁, c₂⟩⟩, rfl⟩ := eK₃.surjective k'
      have h1 := S'.proj_ortho (eK₁ (x₁, b₁), eK₂ (x₂, b₂)) (eK₃ (k₀, (c₁, c₂)))
      have hw_eq : (w : Aux (S'.n₁ + S'.n₂) × d.glued.W) =
          S'.proj (FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
            (eK₁ (x₁, b₁), eK₂ (x₂, b₂))) := hG' (eK₁ (x₁, b₁), eK₂ (x₂, b₂))
      have h2 := S.proj_ortho (x₁, x₂) k₀
      have hκ_eq : (κ (x₁, x₂) : Aux (S.n₁ + S.n₂) × d.glued.W) =
          S.proj (FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ (x₁, x₂)) := hG (x₁, x₂)
      have hpre_a : (FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
            (eK₁ (x₁, b₁), eK₂ (x₂, b₂))).1 - (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).1 =
          ι₃ ((FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ (x₁, x₂)).1 -
            (κ (x₁, x₂) : Aux (S.n₁ + S.n₂) × d.glued.W).1, (0, 0)) := by
        change S'.e (ι₁ ((x₁ : Aux S.n₁ × m₁.W).1, b₁), ι₂ ((x₂ : Aux S.n₂ × m₂.W).1, b₂)) -
          ι₃ ((κ (x₁, x₂) : Aux (S.n₁ + S.n₂) × d.glued.W).1, (b₁, b₂)) = _
        rw [← hι₃_apply, ← map_sub]
        congr 1
        simp only [Prod.mk_sub_mk, sub_self]
        rfl
      have h2' : S'.innerF ((FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
            (eK₁ (x₁, b₁), eK₂ (x₂, b₂))).1 - (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).1)
            ((eK₃ (k₀, (c₁, c₂)) : Aux (S'.n₁ + S'.n₂) × d.glued.W).1) +
          d.inner ⟨(FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
              (eK₁ (x₁, b₁), eK₂ (x₂, b₂))).2 - (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).2,
            d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S'.kernel_le _ z.property)⟩
            ⟨(eK₃ (k₀, (c₁, c₂)) : Aux (S'.n₁ + S'.n₂) × d.glued.W).2,
              S'.kernel_le _ (eK₃ (k₀, (c₁, c₂))).property⟩ = 0 := by
        rw [hpre_a]
        change S'.innerF (ι₃ ((FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ (x₁, x₂)).1 -
            (κ (x₁, x₂) : Aux (S.n₁ + S.n₂) × d.glued.W).1, (0, 0)))
            (ι₃ ((k₀ : Aux (S.n₁ + S.n₂) × d.glued.W).1, (c₁, c₂))) + _ = 0
        rw [hι₃_inner]
        simp only [map_zero, LinearMap.zero_apply, add_zero]
        have hsub_w : (⟨(FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
              (eK₁ (x₁, b₁), eK₂ (x₂, b₂))).2 - (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).2,
            d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S'.kernel_le _ z.property)⟩ : d.L2Sub) =
            ⟨(FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ (x₁, x₂)).2 -
              (S.proj (FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ (x₁, x₂))).2,
            d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S.kernel_le _ (S.proj_mem _))⟩ := by
          apply Subtype.ext
          change d.preglue ((x₁ : Aux S.n₁ × m₁.W).2, (x₂ : Aux S.n₂ × m₂.W).2) -
              (κ (x₁, x₂) : Aux (S.n₁ + S.n₂) × d.glued.W).2 =
            d.preglue ((x₁ : Aux S.n₁ × m₁.W).2, (x₂ : Aux S.n₂ × m₂.W).2) -
              (S.proj (FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ (x₁, x₂))).2
          rw [hκ_eq]
        rw [hκ_eq, hsub_w]
        exact h2
      have hdiff_a : (diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).1 =
          ((FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
            (eK₁ (x₁, b₁), eK₂ (x₂, b₂))).1 - (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).1) -
          ((FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
            (eK₁ (x₁, b₁), eK₂ (x₂, b₂))).1 -
            (S'.proj (FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
              (eK₁ (x₁, b₁), eK₂ (x₂, b₂)))).1) := by
        rw [← hw_eq]
        change (w : Aux (S'.n₁ + S'.n₂) × d.glued.W).1 - (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).1 = _
        abel
      have hdiff_w : (⟨(diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).2, S'.kernel_le _ diff.property⟩ : d.L2Sub) =
          ⟨(FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
              (eK₁ (x₁, b₁), eK₂ (x₂, b₂))).2 - (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).2,
            d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S'.kernel_le _ z.property)⟩ -
          ⟨(FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
              (eK₁ (x₁, b₁), eK₂ (x₂, b₂))).2 -
              (S'.proj (FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
                (eK₁ (x₁, b₁), eK₂ (x₂, b₂)))).2,
            d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S'.kernel_le _ (S'.proj_mem _))⟩ := by
        apply Subtype.ext
        change (w : Aux (S'.n₁ + S'.n₂) × d.glued.W).2 - (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).2 =
          ((FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
            (eK₁ (x₁, b₁), eK₂ (x₂, b₂))).2 - (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).2) -
          ((FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
            (eK₁ (x₁, b₁), eK₂ (x₂, b₂))).2 -
            (S'.proj (FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂
              (eK₁ (x₁, b₁), eK₂ (x₂, b₂)))).2)
        rw [← hw_eq]
        abel
      rw [hdiff_a, hdiff_w, map_sub S'.innerF, LinearMap.sub_apply, map_sub d.inner, LinearMap.sub_apply]
      linarith
    have hself := hortho diff
    have hnn1 := S'.innerF_nonneg (diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).1
    have hnn2 := d.inner_nonneg ⟨(diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).2, S'.kernel_le _ diff.property⟩
    have hz1 : (diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).1 = 0 :=
      (S'.innerF_pos _).mp (by linarith)
    have hz2 : (⟨(diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).2, S'.kernel_le _ diff.property⟩ : d.L2Sub) = 0 :=
      (d.inner_pos _).mp (by linarith)
    exact sub_eq_zero.mp (Subtype.ext (Prod.ext hz1 (congrArg Subtype.val hz2)))
  -- Choose reference frames for `S`, append frames for `Aux n₁'`, `Aux n₂'`, and compare
  let k₁ : Frame (stabilizedKernel m₁.op S.L₁) := Module.finBasis ℝ _
  let f₁ : Frame (Aux S.n₁) := Module.finBasis ℝ _
  let k₂ : Frame (stabilizedKernel m₂.op S.L₂) := Module.finBasis ℝ _
  let f₂ : Frame (Aux S.n₂) := Module.finBasis ℝ _
  let g₁ : Frame (Aux n₁') := Module.finBasis ℝ _
  let g₂ : Frame (Aux n₂') := Module.finBasis ℝ _
  let g₁₂ : Frame (Aux n₁' × Aux n₂') := append g₁ g₂ (LinearEquiv.refl ℝ _)
  let k₁' : Frame (stabilizedKernel m₁.op S'.L₁) := append k₁ g₁ eK₁
  let f₁' : Frame (Aux S'.n₁) := append f₁ g₁ ι₁
  let k₂' : Frame (stabilizedKernel m₂.op S'.L₂) := append k₂ g₂ eK₂
  let f₂' : Frame (Aux S'.n₂) := append f₂ g₂ ι₂
  let I₁ : ℕ := Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) + S.n₁
  let I₂ : ℕ := Module.finrank ℝ (stabilizedKernel m₂.op S.L₂) + S.n₂
  have hdim_aux₁ : Module.finrank ℝ (Aux S.n₁) = S.n₁ := by simp [Aux]
  have hdim_aux₂ : Module.finrank ℝ (Aux S.n₂) = S.n₂ := by simp [Aux]
  have hdim_aux₁' : Module.finrank ℝ (Aux n₁') = n₁' := by simp [Aux]
  have hdim_aux₂' : Module.finrank ℝ (Aux n₂') = n₂' := by simp [Aux]
  have hdim_aux₃ : Module.finrank ℝ (Aux (S.n₁ + S.n₂)) = S.n₁ + S.n₂ := by simp [Aux]
  have hdim_g₁₂ : Module.finrank ℝ (Aux n₁' × Aux n₂') = n₁' + n₂' := by
    rw [Module.finrank_prod, hdim_aux₁', hdim_aux₂']
  have hdim_K₃ : Module.finrank ℝ (stabilizedKernel d.glued.op S.L₃) =
      Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) +
      Module.finrank ℝ (stabilizedKernel m₂.op S.L₂) := by
    rw [← κ.finrank_eq, Module.finrank_prod]
  have hdim_K₁' : Module.finrank ℝ (stabilizedKernel m₁.op S'.L₁) =
      Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) + n₁' := by
    rw [← eK₁.finrank_eq, Module.finrank_prod, hdim_aux₁']
  let v₁ := (stabilizationScalar m₁.op m₁.fredholm S.L₁ S.surj₁ k₁ f₁).symm 1
  let v₂ := (stabilizationScalar m₂.op m₂.fredholm S.L₂ S.surj₂ k₂ f₂).symm 1
  let v₃ := (stabilizationScalar d.glued.op d.glued.fredholm S.L₃ S.surj₃
    (joinedFrame κ k₁ k₂) (joinedFrame S.e f₁ f₂)).symm 1
  let v₁' := (stabilizationScalar m₁.op m₁.fredholm S'.L₁ S'.surj₁ k₁' f₁').symm 1
  let v₂' := (stabilizationScalar m₂.op m₂.fredholm S'.L₂ S'.surj₂ k₂' f₂').symm 1
  let v₃' := (stabilizationScalar d.glued.op d.glued.fredholm S'.L₃ S'.surj₃
    (joinedFrame κ' k₁' k₂') (joinedFrame S'.e f₁' f₂')).symm 1
  have hv₁' : v₁' = ((-1 : ℝ) ^ (I₁ * n₁')) • v₁ := by
    simpa only [hdim_aux₁, hdim_aux₁', I₁] using
      stabilizationScalar_addZero_symm_one m₁.op m₁.fredholm S.L₁ S'.L₁ S.surj₁ S'.surj₁
        ι₁ hL₁_eq eK₁ (fun _ _ => rfl) k₁ f₁ g₁
  have hv₂' : v₂' = ((-1 : ℝ) ^ (I₂ * n₂')) • v₂ := by
    simpa only [hdim_aux₂, hdim_aux₂', I₂] using
      stabilizationScalar_addZero_symm_one m₂.op m₂.fredholm S.L₂ S'.L₂ S.surj₂ S'.surj₂
        ι₂ hL₂_eq eK₂ (fun _ _ => rfl) k₂ f₂ g₂
  have hdet_K₃ : (joinedFrame κ' k₁' k₂').det (append (joinedFrame κ k₁ k₂) g₁₂ eK₃) =
      (-1 : ℝ) ^ (Module.finrank ℝ (stabilizedKernel m₂.op S.L₂) * n₁') := by
    have h := det_append_middleSwap_pair k₁ k₂ g₁ g₂ κ eK₁ eK₂ eK₃ κ'
      (fun x₁ x₂ b₁ b₂ => hκ_compat x₁ b₁ x₂ b₂)
    simpa only [hdim_aux₁'] using h
  have hdet_F₃ : (append (joinedFrame S.e f₁ f₂) g₁₂ ι₃).det (joinedFrame S'.e f₁' f₂') =
      (-1 : ℝ) ^ (S.n₂ * n₁') := by
    have hswap : (joinedFrame S'.e f₁' f₂').det (append (joinedFrame S.e f₁ f₂) g₁₂ ι₃) =
        (-1 : ℝ) ^ (S.n₂ * n₁') := by
      have h := det_append_middleSwap_pair f₁ f₂ g₁ g₂ S.e ι₁ ι₂ ι₃ S'.e
        (fun a₁ a₂ b₁ b₂ => (hι₃_apply a₁ a₂ b₁ b₂).symm)
      simpa only [hdim_aux₂, hdim_aux₁'] using h
    have hinv := det_frame_swap (joinedFrame S'.e f₁' f₂') (append (joinedFrame S.e f₁ f₂) g₁₂ ι₃)
    rw [hswap] at hinv
    have hsq : (-1 : ℝ) ^ (S.n₂ * n₁') * (-1 : ℝ) ^ (S.n₂ * n₁') = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) (hinv.trans hsq.symm)
  have hv₃' : v₃' = ((-1 : ℝ) ^ (I₁ * n₁' + I₁ * n₂' + I₂ * n₂')) • v₃ := by
    have hmid := stabilizationScalar_symm_one_frameChange d.glued.op d.glued.fredholm S'.L₃ S'.surj₃
      (append (joinedFrame κ k₁ k₂) g₁₂ eK₃) (joinedFrame κ' k₁' k₂')
      (append (joinedFrame S.e f₁ f₂) g₁₂ ι₃) (joinedFrame S'.e f₁' f₂')
    have hbase := stabilizationScalar_addZero_symm_one d.glued.op d.glued.fredholm S.L₃ S'.L₃
      S.surj₃ S'.surj₃ ι₃ hL₃_eq eK₃ (fun _ _ => rfl)
      (joinedFrame κ k₁ k₂) (joinedFrame S.e f₁ f₂) g₁₂
    change v₃' = _ at hmid
    rw [hmid, hdet_K₃, hdet_F₃, hbase, smul_smul, ← pow_add, neg_one_pow_inv, ← pow_add]
    congr 1
    apply neg_one_pow_eq_of_mod_two
    rw [hdim_K₃, hdim_aux₃, hdim_g₁₂]
    have hcalc : Module.finrank ℝ (stabilizedKernel m₂.op S.L₂) * n₁' + S.n₂ * n₁' +
        (Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) +
          Module.finrank ℝ (stabilizedKernel m₂.op S.L₂) + (S.n₁ + S.n₂)) * (n₁' + n₂') =
        (I₁ * n₁' + I₁ * n₂' + I₂ * n₂') + 2 * (I₂ * n₁') := by
      dsimp only [I₁, I₂]
      ring
    rw [hcalc, Nat.add_mul_mod_self_left]
  -- Conclude `Φ = Φ'` by evaluating on `v₃ ≠ 0`
  apply orientation_equiv_eq_of_eval_eq v₃ (symm_one_ne_zero _)
  intro x₁ x₂
  have h1 := hF k₁ f₁ k₂ f₂ x₁ x₂
  have h2 := hF' k₁' f₁' k₂' f₂' x₁ x₂
  change ((Φ (x₁ ⊗ₜ[ℤ] x₂)).val v₃ : ℝ) = (-1 : ℝ) ^ (I₁ * S.n₂) *
    ((x₁.val v₁ : ℝ) * (x₂.val v₂ : ℝ)) at h1
  change ((Φ' (x₁ ⊗ₜ[ℤ] x₂)).val v₃' : ℝ) =
    (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel m₁.op S'.L₁) + S'.n₁) * S'.n₂) *
    ((x₁.val v₁' : ℝ) * (x₂.val v₂' : ℝ)) at h2
  rw [hv₃', hv₁', hv₂',
    orientation_val_neg_one_pow_smul, orientation_val_neg_one_pow_smul,
    orientation_val_neg_one_pow_smul] at h2
  have hsign : (-1 : ℝ) ^ (I₁ * n₁' + I₁ * n₂' + I₂ * n₂') =
      (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel m₁.op S'.L₁) + S'.n₁) * S'.n₂) *
      (-1 : ℝ) ^ (I₁ * n₁') * (-1 : ℝ) ^ (I₂ * n₂') * (-1 : ℝ) ^ (I₁ * S.n₂) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    apply neg_one_pow_eq_of_mod_two
    rw [hdim_K₁', hn₁', hn₂']
    have hcalc : (Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) + n₁' + (S.n₁ + n₁')) *
          (S.n₂ + n₂') + I₁ * n₁' + I₂ * n₂' + I₁ * S.n₂ =
        (I₁ * n₁' + I₁ * n₂' + I₂ * n₂') + 2 * (I₁ * S.n₂ + n₁' * (S.n₂ + n₂')) := by
      dsimp only [I₁, I₂]
      ring
    rw [hcalc, Nat.add_mul_mod_self_left]
  have hsq : (-1 : ℝ) ^ (I₁ * S.n₂) * (-1 : ℝ) ^ (I₁ * S.n₂) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hne : (-1 : ℝ) ^ (I₁ * n₁' + I₁ * n₂' + I₂ * n₂') ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hne
  calc (-1 : ℝ) ^ (I₁ * n₁' + I₁ * n₂' + I₂ * n₂') * ((Φ (x₁ ⊗ₜ[ℤ] x₂)).val v₃ : ℝ)
      = (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel m₁.op S'.L₁) + S'.n₁) * S'.n₂) *
          ((-1 : ℝ) ^ (I₁ * n₁') * (x₁.val v₁ : ℝ) * ((-1 : ℝ) ^ (I₂ * n₂') * (x₂.val v₂ : ℝ))) *
          ((-1 : ℝ) ^ (I₁ * S.n₂) * (-1 : ℝ) ^ (I₁ * S.n₂)) := by
        rw [h1, hsign]; ring
    _ = (-1 : ℝ) ^ (I₁ * n₁' + I₁ * n₂' + I₂ * n₂') * ((Φ' (x₁ ⊗ₜ[ℤ] x₂)).val v₃ : ℝ) := by
        rw [hsq, mul_one, ← h2]

end AddZero

/-! ## Part 2: Direct-sum block swap (`append`) -/

section BlockSwap

/-- Naturality of `stabilizationScalar` under an auxiliary isomorphism `w : Aux n ≃ₗ[ℝ] Aux n'`
intertwining `L` and `L'`. -/
private theorem stabilizationScalar_equiv_symm_one
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n n' : ℕ}
    (D : W →L[ℝ] Y) (h : fredholmCondition D)
    (L : Aux n →ₗ[ℝ] Y) (L' : Aux n' →ₗ[ℝ] Y)
    (hs : Function.Surjective (stabilizedValue D L))
    (hs' : Function.Surjective (stabilizedValue D L'))
    (w : Aux n ≃ₗ[ℝ] Aux n') (hw : ∀ a, L' (w a) = L a)
    (v : stabilizedKernel D L ≃ₗ[ℝ] stabilizedKernel D L')
    (hv : ∀ p, (v p : Aux n' × W) = (w (p : Aux n × W).1, (p : Aux n × W).2))
    (k : Frame (stabilizedKernel D L)) (f : Frame (Aux n)) :
    letI := stabilized_finite D L h
    letI := stabilized_finite D L' h
    (stabilizationScalar D h L' hs' (push k v) (push f w)).symm 1 =
      (stabilizationScalar D h L hs k f).symm 1 := by
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  letI := stabilized_finite D L h
  letI := stabilized_finite D L' h
  have hnat := chartNaturality_spec D L h hs D L' h hs'
    (LinearEquiv.refl ℝ (operatorKernel D)) v w (LinearEquiv.refl ℝ (operatorCokernel D))
    (fun a => Subtype.ext (by
      change (v (stabilizationInclusion D L a) : Aux n' × W) = (0, a.1)
      rw [hv]
      change (w 0, a.1) = (0, a.1)
      rw [map_zero]))
    (fun p => by
      change w (p : Aux n × W).1 = (v p : Aux n' × W).1
      rw [hv])
    (fun a => by
      change (LinearMap.range D.toLinearMap).mkQ (L a) =
        (LinearMap.range D.toLinearMap).mkQ (L' (w a))
      rw [hw])
  have hsc : ∀ x : determinantModel D,
      stabilizationScalar D h L' hs' (push k v) (push f w) x =
        stabilizationScalar D h L hs k f x := by
    intro x
    let a : Frame (operatorKernel D) := Module.finBasis ℝ _
    let c : Frame (operatorCokernel D) := Module.finBasis ℝ _
    have htr_id : DetFrame.transport a c (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) x = x := by
      change (coord (push a (LinearEquiv.refl ℝ _)) (push c (LinearEquiv.refl ℝ _))).symm
        (coord a c x) = x
      rw [push_refl_frame, push_refl_frame, LinearEquiv.symm_apply_apply]
    have h1 := hnat a k f c x
    rw [htr_id] at h1
    change coord (push k v) (push f w) (stabilizationChart D L' h hs' x) =
      coord k f (stabilizationChart D L h hs x)
    rw [h1]
    simp only [DetFrame.transport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have h2 := linearEquiv_symm_one_of_apply_eq
    (stabilizationScalar D h L hs k f)
    (stabilizationScalar D h L' hs' (push k v) (push f w))
    1 one_ne_zero (fun y => by rw [one_mul]; exact hsc y)
  simpa using h2

/-- Block swap isomorphism `Aux (n + m) ≃ₗ[ℝ] Aux (m + n)`. -/
private def auxSwap (n m : ℕ) : Aux (n + m) ≃ₗ[ℝ] Aux (m + n) :=
  (auxEquivProd n m).symm.trans ((LinearEquiv.prodComm ℝ (Aux n) (Aux m)).trans (auxEquivProd m n))

private theorem auxSwap_inner (n m : ℕ) (a b : Aux (n + m)) :
    (stdAuxInnerProduct (m + n)).inner (auxSwap n m a) (auxSwap n m b) =
      (stdAuxInnerProduct (n + m)).inner a b := by
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (auxEquivProd n m).surjective a
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := (auxEquivProd n m).surjective b
  have ha : auxSwap n m (auxEquivProd n m (a₁, a₂)) = auxEquivProd m n (a₂, a₁) := by
    simp [auxSwap]
  have hb : auxSwap n m (auxEquivProd n m (b₁, b₂)) = auxEquivProd m n (b₂, b₁) := by
    simp [auxSwap]
  rw [ha, hb]
  change (stdAuxInnerProduct (m + n)).inner (Fin.addCases a₂ a₁) (Fin.addCases b₂ b₁) =
    (stdAuxInnerProduct (n + m)).inner (Fin.addCases a₁ a₂) (Fin.addCases b₁ b₂)
  rw [stdAuxInnerProduct_addCases, stdAuxInnerProduct_addCases, add_comm]

private theorem append_L_swap {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ}
    (C C' : FloerCompactStabilization m) (a : Aux (C.n + C'.n)) :
    (C'.append C).L (auxSwap C.n C'.n a) = (C.append C').L a := by
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (auxEquivProd C.n C'.n).surjective a
  have hs : auxSwap C.n C'.n (auxEquivProd C.n C'.n (a₁, a₂)) = auxEquivProd C'.n C.n (a₂, a₁) := by
    simp [auxSwap]
  rw [hs]
  change C'.L (fun i => Fin.addCases a₂ a₁ (Fin.castAdd C.n i)) +
      C.L (fun j => Fin.addCases a₂ a₁ (Fin.natAdd C'.n j)) =
    C.L (fun i => Fin.addCases a₁ a₂ (Fin.castAdd C'.n i)) +
      C'.L (fun j => Fin.addCases a₁ a₂ (Fin.natAdd C.n j))
  have h1 : (fun i => Fin.addCases a₂ a₁ (Fin.castAdd C.n i)) = a₂ := funext Fin.addCases_left
  have h2 : (fun j => Fin.addCases a₂ a₁ (Fin.natAdd C'.n j)) = a₁ := funext Fin.addCases_right
  have h3 : (fun i => Fin.addCases a₁ a₂ (Fin.castAdd C'.n i)) = a₁ := funext Fin.addCases_left
  have h4 : (fun j => Fin.addCases a₁ a₂ (Fin.natAdd C.n j)) = a₂ := funext Fin.addCases_right
  rw [h1, h2, h3, h4, add_comm]

/-- Extract concrete auxiliary-space data from `Matches` for `blockSwap` without exposing
`FloerStabilization` record literals in the main proof. -/
private theorem matches_blockSwap_data
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂}
    (C₁ C₁' : FloerCompactStabilization m₁) (C₂ C₂' : FloerCompactStabilization m₂)
    (S S' : FloerStabilization d)
    (hM : S.Matches (C₁.append C₁') (C₂.append C₂')
      (stdAuxInnerProduct ((C₁.append C₁').n + (C₂.append C₂').n)))
    (hM' : S'.Matches (C₁'.append C₁) (C₂'.append C₂)
      (stdAuxInnerProduct ((C₁'.append C₁).n + (C₂'.append C₂).n))) :
    ∃ (w₁ : Aux S.n₁ ≃ₗ[ℝ] Aux S'.n₁) (w₂ : Aux S.n₂ ≃ₗ[ℝ] Aux S'.n₂),
      S'.n₁ = S.n₁ ∧ S'.n₂ = S.n₂ ∧
      (∀ a, S'.L₁ (w₁ a) = S.L₁ a) ∧
      (∀ a, S'.L₂ (w₂ a) = S.L₂ a) ∧
      (∀ a₁ b₁ a₂ b₂, S'.innerF (S'.e (w₁ a₁, w₂ a₂)) (S'.e (w₁ b₁, w₂ b₂)) =
        S.innerF (S.e (a₁, a₂)) (S.e (b₁, b₂))) := by
  rcases S with ⟨n₁, n₂, L₁, L₂, L₃, surj₁, surj₂, surj₃, away₁, away₂, away₃,
    e, e_apply, Λ_glued, innerF, innerF_symm, innerF_nonneg, innerF_pos,
    kernel_le, proj, proj_mem, proj_ortho⟩
  rcases S' with ⟨m₁n, m₂n, L₁', L₂', L₃', surj₁', surj₂', surj₃', away₁', away₂', away₃',
    e', e'_apply, Λ_glued', innerF', innerF'_symm, innerF'_nonneg, innerF'_pos,
    kernel_le', proj', proj'_mem, proj'_ortho⟩
  rcases hM with ⟨hn₁, hn₂, hL₁, hL₂, hI⟩
  rcases hM' with ⟨hm₁n, hm₂n, hL₁', hL₂', hI'⟩
  dsimp only [FloerCompactStabilization.append] at hn₁ hn₂ hm₁n hm₂n
  subst hn₁; subst hn₂; subst hm₁n; subst hm₂n
  cases eq_of_heq hL₁; cases eq_of_heq hL₂; cases eq_of_heq hI
  cases eq_of_heq hL₁'; cases eq_of_heq hL₂'; cases eq_of_heq hI'
  refine ⟨auxSwap C₁.n C₁'.n, auxSwap C₂.n C₂'.n, Nat.add_comm _ _, Nat.add_comm _ _,
    append_L_swap C₁ C₁', append_L_swap C₂ C₂', ?_⟩
  intro a₁ b₁ a₂ b₂
  have ha : e (a₁, a₂) = Fin.addCases a₁ a₂ := funext (e_apply a₁ a₂)
  have hb : e (b₁, b₂) = Fin.addCases b₁ b₂ := funext (e_apply b₁ b₂)
  have ha' : e' (auxSwap C₁.n C₁'.n a₁, auxSwap C₂.n C₂'.n a₂) =
      Fin.addCases (auxSwap C₁.n C₁'.n a₁) (auxSwap C₂.n C₂'.n a₂) := funext (e'_apply _ _)
  have hb' : e' (auxSwap C₁.n C₁'.n b₁, auxSwap C₂.n C₂'.n b₂) =
      Fin.addCases (auxSwap C₁.n C₁'.n b₁) (auxSwap C₂.n C₂'.n b₂) := funext (e'_apply _ _)
  change (stdAuxInnerProduct ((C₁'.n + C₁.n) + (C₂'.n + C₂.n))).inner
      (e' (auxSwap C₁.n C₁'.n a₁, auxSwap C₂.n C₂'.n a₂))
      (e' (auxSwap C₁.n C₁'.n b₁, auxSwap C₂.n C₂'.n b₂)) =
    (stdAuxInnerProduct ((C₁.n + C₁'.n) + (C₂.n + C₂'.n))).inner (e (a₁, a₂)) (e (b₁, b₂))
  rw [ha', hb', ha, hb, stdAuxInnerProduct_addCases, stdAuxInnerProduct_addCases,
    auxSwap_inner, auxSwap_inner]

/-- Part 2 of `FloerGluingStabAlgIndep`: invariance under direct-sum block swap. -/
private theorem stabAlg_blockSwap
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂)
    (C₁ C₁' : FloerCompactStabilization m₁) (C₂ C₂' : FloerCompactStabilization m₂)
    (S S' : FloerStabilization d)
    (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃)
    (κ' : (stabilizedKernel m₁.op S'.L₁ × stabilizedKernel m₂.op S'.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S'.L₃)
    (Φ Φ' : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation)
    (hM : S.Matches (C₁.append C₁') (C₂.append C₂')
      (stdAuxInnerProduct ((C₁.append C₁').n + (C₂.append C₂').n)))
    (hG : S.Glued κ) (hF : FloerGluingFormula d S κ Φ)
    (hM' : S'.Matches (C₁'.append C₁) (C₂'.append C₂)
      (stdAuxInnerProduct ((C₁'.append C₁).n + (C₂'.append C₂).n)))
    (hG' : S'.Glued κ') (hF' : FloerGluingFormula d S' κ' Φ') :
    Φ = Φ' := by
  obtain ⟨w₁, w₂, hn₁_eq, hn₂_eq, hw₁_L, hw₂_L, hinner_eq⟩ :=
    matches_blockSwap_data C₁ C₁' C₂ C₂' S S' hM hM'
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op S.L₁) :=
    stabilized_finite m₁.op S.L₁ m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op S.L₂) :=
    stabilized_finite m₂.op S.L₂ m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel d.glued.op S.L₃) :=
    stabilized_finite d.glued.op S.L₃ d.glued.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op S'.L₁) :=
    stabilized_finite m₁.op S'.L₁ m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op S'.L₂) :=
    stabilized_finite m₂.op S'.L₂ m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel d.glued.op S'.L₃) :=
    stabilized_finite d.glued.op S'.L₃ d.glued.fredholm
  let w₃ : Aux (S.n₁ + S.n₂) ≃ₗ[ℝ] Aux (S'.n₁ + S'.n₂) :=
    S.e.symm.trans ((prodEquiv w₁ w₂).trans S'.e)
  have hw₃_e : ∀ a₁ a₂, w₃ (S.e (a₁, a₂)) = S'.e (w₁ a₁, w₂ a₂) := by
    intro a₁ a₂
    change S'.e (w₁ (S.e.symm (S.e (a₁, a₂))).1, w₂ (S.e.symm (S.e (a₁, a₂))).2) = _
    rw [S.e.symm_apply_apply]
  have hw₃_L : ∀ a, S'.L₃ (w₃ a) = S.L₃ a := by
    intro a
    obtain ⟨⟨a₁, a₂⟩, rfl⟩ := S.e.surjective a
    rw [hw₃_e]
    exact (L3_eq_of_L1_L2_eq S S' a₁ a₂ (w₁ a₁) (w₂ a₂) (hw₁_L a₁).symm (hw₂_L a₂).symm).symm
  have hw₃_inner : ∀ a b, S'.innerF (w₃ a) (w₃ b) = S.innerF a b := by
    intro a b
    obtain ⟨⟨a₁, a₂⟩, rfl⟩ := S.e.surjective a
    obtain ⟨⟨b₁, b₂⟩, rfl⟩ := S.e.surjective b
    rw [hw₃_e, hw₃_e]
    exact hinner_eq a₁ b₁ a₂ b₂
  -- Induced kernel equivalences `v₁`, `v₂`, `v₃`
  let v₁ : stabilizedKernel m₁.op S.L₁ ≃ₗ[ℝ] stabilizedKernel m₁.op S'.L₁ :=
    { toFun := fun p => ⟨(w₁ (p : Aux S.n₁ × m₁.W).1, (p : Aux S.n₁ × m₁.W).2), by
        change S'.L₁ (w₁ (p : Aux S.n₁ × m₁.W).1) + m₁.op (p : Aux S.n₁ × m₁.W).2 = 0
        rw [hw₁_L]; exact p.2⟩
      invFun := fun q => ⟨(w₁.symm (q : Aux S'.n₁ × m₁.W).1, (q : Aux S'.n₁ × m₁.W).2), by
        change S.L₁ (w₁.symm (q : Aux S'.n₁ × m₁.W).1) + m₁.op (q : Aux S'.n₁ × m₁.W).2 = 0
        rw [← hw₁_L, w₁.apply_symm_apply]; exact q.2⟩
      left_inv := fun ⟨⟨a, w⟩, h⟩ => Subtype.ext (Prod.ext (w₁.symm_apply_apply a) rfl)
      right_inv := fun ⟨⟨a, w⟩, h⟩ => Subtype.ext (Prod.ext (w₁.apply_symm_apply a) rfl)
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add w₁ _ _) rfl)
      map_smul' := fun _ _ => Subtype.ext (Prod.ext (map_smul w₁ _ _) rfl) }
  let v₂ : stabilizedKernel m₂.op S.L₂ ≃ₗ[ℝ] stabilizedKernel m₂.op S'.L₂ :=
    { toFun := fun p => ⟨(w₂ (p : Aux S.n₂ × m₂.W).1, (p : Aux S.n₂ × m₂.W).2), by
        change S'.L₂ (w₂ (p : Aux S.n₂ × m₂.W).1) + m₂.op (p : Aux S.n₂ × m₂.W).2 = 0
        rw [hw₂_L]; exact p.2⟩
      invFun := fun q => ⟨(w₂.symm (q : Aux S'.n₂ × m₂.W).1, (q : Aux S'.n₂ × m₂.W).2), by
        change S.L₂ (w₂.symm (q : Aux S'.n₂ × m₂.W).1) + m₂.op (q : Aux S'.n₂ × m₂.W).2 = 0
        rw [← hw₂_L, w₂.apply_symm_apply]; exact q.2⟩
      left_inv := fun ⟨⟨a, w⟩, h⟩ => Subtype.ext (Prod.ext (w₂.symm_apply_apply a) rfl)
      right_inv := fun ⟨⟨a, w⟩, h⟩ => Subtype.ext (Prod.ext (w₂.apply_symm_apply a) rfl)
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add w₂ _ _) rfl)
      map_smul' := fun _ _ => Subtype.ext (Prod.ext (map_smul w₂ _ _) rfl) }
  let v₃ : stabilizedKernel d.glued.op S.L₃ ≃ₗ[ℝ] stabilizedKernel d.glued.op S'.L₃ :=
    { toFun := fun p => ⟨(w₃ (p : Aux (S.n₁ + S.n₂) × d.glued.W).1,
          (p : Aux (S.n₁ + S.n₂) × d.glued.W).2), by
        change S'.L₃ (w₃ (p : Aux (S.n₁ + S.n₂) × d.glued.W).1) +
          d.glued.op (p : Aux (S.n₁ + S.n₂) × d.glued.W).2 = 0
        rw [hw₃_L]; exact p.2⟩
      invFun := fun q => ⟨(w₃.symm (q : Aux (S'.n₁ + S'.n₂) × d.glued.W).1,
          (q : Aux (S'.n₁ + S'.n₂) × d.glued.W).2), by
        change S.L₃ (w₃.symm (q : Aux (S'.n₁ + S'.n₂) × d.glued.W).1) +
          d.glued.op (q : Aux (S'.n₁ + S'.n₂) × d.glued.W).2 = 0
        rw [← hw₃_L, w₃.apply_symm_apply]; exact q.2⟩
      left_inv := fun ⟨⟨a, w⟩, h⟩ => Subtype.ext (Prod.ext (w₃.symm_apply_apply a) rfl)
      right_inv := fun ⟨⟨a, w⟩, h⟩ => Subtype.ext (Prod.ext (w₃.apply_symm_apply a) rfl)
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add w₃ _ _) rfl)
      map_smul' := fun _ _ => Subtype.ext (Prod.ext (map_smul w₃ _ _) rfl) }
  -- Prove `κ' (v₁ x₁, v₂ x₂) = v₃ (κ (x₁, x₂))`
  have hκ_compat : ∀ (x₁ : stabilizedKernel m₁.op S.L₁) (x₂ : stabilizedKernel m₂.op S.L₂),
      κ' (v₁ x₁, v₂ x₂) = v₃ (κ (x₁, x₂)) := by
    intro x₁ x₂
    let z : stabilizedKernel d.glued.op S'.L₃ := v₃ (κ (x₁, x₂))
    let w : stabilizedKernel d.glued.op S'.L₃ := κ' (v₁ x₁, v₂ x₂)
    let diff : stabilizedKernel d.glued.op S'.L₃ := w - z
    have hortho : ∀ k' : stabilizedKernel d.glued.op S'.L₃,
        S'.innerF ((diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).1)
          ((k' : Aux (S'.n₁ + S'.n₂) × d.glued.W).1) +
        d.inner ⟨(diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).2, S'.kernel_le _ diff.property⟩
          ⟨(k' : Aux (S'.n₁ + S'.n₂) × d.glued.W).2, S'.kernel_le _ k'.property⟩ = 0 := by
      intro k'
      obtain ⟨k₀, rfl⟩ := v₃.surjective k'
      have h1 := S'.proj_ortho (v₁ x₁, v₂ x₂) (v₃ k₀)
      have hw_eq : (w : Aux (S'.n₁ + S'.n₂) × d.glued.W) =
          S'.proj (FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂)) :=
        hG' (v₁ x₁, v₂ x₂)
      have h2 := S.proj_ortho (x₁, x₂) k₀
      have hκ_eq : (κ (x₁, x₂) : Aux (S.n₁ + S.n₂) × d.glued.W) =
          S.proj (FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ (x₁, x₂)) := hG (x₁, x₂)
      have hpre_a : (FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂)).1 -
            (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).1 =
          w₃ ((FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ (x₁, x₂)).1 -
            (κ (x₁, x₂) : Aux (S.n₁ + S.n₂) × d.glued.W).1) := by
        change S'.e (w₁ (x₁ : Aux S.n₁ × m₁.W).1, w₂ (x₂ : Aux S.n₂ × m₂.W).1) -
          w₃ (κ (x₁, x₂) : Aux (S.n₁ + S.n₂) × d.glued.W).1 = _
        rw [← hw₃_e, ← map_sub]
        rfl
      have h2' : S'.innerF ((FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂)).1 -
            (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).1)
            ((v₃ k₀ : Aux (S'.n₁ + S'.n₂) × d.glued.W).1) +
          d.inner ⟨(FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂)).2 -
              (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).2,
            d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S'.kernel_le _ z.property)⟩
            ⟨(v₃ k₀ : Aux (S'.n₁ + S'.n₂) × d.glued.W).2, S'.kernel_le _ (v₃ k₀).property⟩ = 0 := by
        rw [hpre_a]
        change S'.innerF (w₃ ((FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ (x₁, x₂)).1 -
            (κ (x₁, x₂) : Aux (S.n₁ + S.n₂) × d.glued.W).1))
            (w₃ (k₀ : Aux (S.n₁ + S.n₂) × d.glued.W).1) + _ = 0
        have hsub_w : (⟨(FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂)).2 -
              (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).2,
            d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S'.kernel_le _ z.property)⟩ : d.L2Sub) =
            ⟨(FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ (x₁, x₂)).2 -
              (S.proj (FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ (x₁, x₂))).2,
            d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S.kernel_le _ (S.proj_mem _))⟩ := by
          apply Subtype.ext
          change d.preglue ((x₁ : Aux S.n₁ × m₁.W).2, (x₂ : Aux S.n₂ × m₂.W).2) -
              (κ (x₁, x₂) : Aux (S.n₁ + S.n₂) × d.glued.W).2 =
            d.preglue ((x₁ : Aux S.n₁ × m₁.W).2, (x₂ : Aux S.n₂ × m₂.W).2) -
              (S.proj (FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ (x₁, x₂))).2
          rw [hκ_eq]
        rw [hw₃_inner, hκ_eq, hsub_w]
        exact h2
      have hdiff_a : (diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).1 =
          ((FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂)).1 -
            (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).1) -
          ((FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂)).1 -
            (S'.proj (FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂))).1) := by
        rw [← hw_eq]
        change (w : Aux (S'.n₁ + S'.n₂) × d.glued.W).1 - (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).1 = _
        abel
      have hdiff_w : (⟨(diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).2, S'.kernel_le _ diff.property⟩ : d.L2Sub) =
          ⟨(FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂)).2 -
              (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).2,
            d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S'.kernel_le _ z.property)⟩ -
          ⟨(FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂)).2 -
              (S'.proj (FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂))).2,
            d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S'.kernel_le _ (S'.proj_mem _))⟩ := by
        apply Subtype.ext
        change (w : Aux (S'.n₁ + S'.n₂) × d.glued.W).2 - (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).2 =
          ((FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂)).2 -
            (z : Aux (S'.n₁ + S'.n₂) × d.glued.W).2) -
          ((FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂)).2 -
            (S'.proj (FloerGluingDiagram.preglueKernel d S'.e S'.L₁ S'.L₂ (v₁ x₁, v₂ x₂))).2)
        rw [← hw_eq]
        abel
      rw [hdiff_a, hdiff_w, map_sub S'.innerF, LinearMap.sub_apply, map_sub d.inner, LinearMap.sub_apply]
      linarith
    have hself := hortho diff
    have hnn1 := S'.innerF_nonneg (diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).1
    have hnn2 := d.inner_nonneg ⟨(diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).2, S'.kernel_le _ diff.property⟩
    have hz1 : (diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).1 = 0 := (S'.innerF_pos _).mp (by linarith)
    have hz2 : (⟨(diff : Aux (S'.n₁ + S'.n₂) × d.glued.W).2, S'.kernel_le _ diff.property⟩ : d.L2Sub) = 0 :=
      (d.inner_pos _).mp (by linarith)
    exact sub_eq_zero.mp (Subtype.ext (Prod.ext hz1 (congrArg Subtype.val hz2)))
  -- Choose reference frames and push them along `(v₁, w₁)`, `(v₂, w₂)`, `(v₃, w₃)`
  let k₁ : Frame (stabilizedKernel m₁.op S.L₁) := Module.finBasis ℝ _
  let f₁ : Frame (Aux S.n₁) := Module.finBasis ℝ _
  let k₂ : Frame (stabilizedKernel m₂.op S.L₂) := Module.finBasis ℝ _
  let f₂ : Frame (Aux S.n₂) := Module.finBasis ℝ _
  let v₁_vec := (stabilizationScalar m₁.op m₁.fredholm S.L₁ S.surj₁ k₁ f₁).symm 1
  let v₂_vec := (stabilizationScalar m₂.op m₂.fredholm S.L₂ S.surj₂ k₂ f₂).symm 1
  let v₃_vec := (stabilizationScalar d.glued.op d.glued.fredholm S.L₃ S.surj₃
    (joinedFrame κ k₁ k₂) (joinedFrame S.e f₁ f₂)).symm 1
  have hv₁_eq : (stabilizationScalar m₁.op m₁.fredholm S'.L₁ S'.surj₁
      (push k₁ v₁) (push f₁ w₁)).symm 1 = v₁_vec :=
    stabilizationScalar_equiv_symm_one m₁.op m₁.fredholm S.L₁ S'.L₁ S.surj₁ S'.surj₁
      w₁ hw₁_L v₁ (fun _ => rfl) k₁ f₁
  have hv₂_eq : (stabilizationScalar m₂.op m₂.fredholm S'.L₂ S'.surj₂
      (push k₂ v₂) (push f₂ w₂)).symm 1 = v₂_vec :=
    stabilizationScalar_equiv_symm_one m₂.op m₂.fredholm S.L₂ S'.L₂ S.surj₂ S'.surj₂
      w₂ hw₂_L v₂ (fun _ => rfl) k₂ f₂
  have hpush_K₃ : joinedFrame κ' (push k₁ v₁) (push k₂ v₂) =
      push (joinedFrame κ k₁ k₂) v₃ :=
    (push_append_compat κ κ' v₁ v₂ v₃ k₁ k₂ (fun p => (hκ_compat p.1 p.2).symm)).symm
  have hpush_F₃ : joinedFrame S'.e (push f₁ w₁) (push f₂ w₂) =
      push (joinedFrame S.e f₁ f₂) w₃ :=
    (push_append_compat S.e S'.e w₁ w₂ w₃ f₁ f₂ (fun p => hw₃_e p.1 p.2)).symm
  have hv₃_eq : (stabilizationScalar d.glued.op d.glued.fredholm S'.L₃ S'.surj₃
      (joinedFrame κ' (push k₁ v₁) (push k₂ v₂))
      (joinedFrame S'.e (push f₁ w₁) (push f₂ w₂))).symm 1 = v₃_vec := by
    rw [hpush_K₃, hpush_F₃]
    exact stabilizationScalar_equiv_symm_one d.glued.op d.glued.fredholm S.L₃ S'.L₃ S.surj₃ S'.surj₃
      w₃ hw₃_L v₃ (fun _ => rfl) (joinedFrame κ k₁ k₂) (joinedFrame S.e f₁ f₂)
  have hdim_eq :
      (Module.finrank ℝ (stabilizedKernel m₁.op S'.L₁) + S'.n₁) * S'.n₂ =
      (Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) + S.n₁) * S.n₂ := by
    rw [← v₁.finrank_eq, hn₁_eq, hn₂_eq]
  apply orientation_equiv_eq_of_eval_eq v₃_vec (symm_one_ne_zero _)
  intro x₁ x₂
  have h1 := hF k₁ f₁ k₂ f₂ x₁ x₂
  have h2 := hF' (push k₁ v₁) (push f₁ w₁) (push k₂ v₂) (push f₂ w₂) x₁ x₂
  rw [hv₁_eq, hv₂_eq, hv₃_eq, hdim_eq] at h2
  exact h1.trans h2.symm

end BlockSwap

/-- C.13.5: algebraic stabilization invariance (zero-column extension and direct-sum block swap)
at any fixed diagram with the standard Euclidean auxiliary inner product. -/
theorem proved : FloerGluingStabAlgIndep := by
  intro _hU
  refine ⟨?_, ?_⟩
  · intro T p q r k δ m₁ m₂ d C₁ C₂ n₁' n₂' S S' κ κ' Φ Φ' hM hG hF hM' hG' hF'
    exact stabAlg_addZero d C₁ C₂ n₁' n₂' S S' κ κ' Φ Φ' hM hG hF hM' hG' hF'
  · intro T p q r k δ m₁ m₂ d C₁ C₁' C₂ C₂' S S' κ κ' Φ Φ' hM hG hF hM' hG' hF'
    exact stabAlg_blockSwap d C₁ C₁' C₂ C₂' S S' κ κ' Φ Φ' hM hG hF hM' hG' hF'

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabAlg

end
