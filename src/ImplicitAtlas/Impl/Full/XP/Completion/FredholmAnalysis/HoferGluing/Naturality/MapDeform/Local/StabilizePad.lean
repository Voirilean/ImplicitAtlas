import ImplicitAtlas.Specs.Full.EL.FloerGluingNaturalityMapSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic

/-!
# Zero-padding of glued stabilizations and pointwise stabilizability utilities

Provides:
1. Standard Euclidean `AuxInnerProduct` and zero-padding for `FloerCompactStabilization`,
   `AuxInnerProduct`, and `(FloerStabilization, κ)` preserving both `Matches` and `Glued`.
2. Monotonicity, reversal, concatenation, and compactness existence for
   `FloerPathPointwiseStabilizable`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Local

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction

section AuxPadding

/-- Standard Euclidean inner product on `Aux n = Fin n → ℝ`. -/
def stdAuxInner (n : ℕ) : AuxInnerProduct n where
  inner :=
    { toFun := fun a =>
        { toFun := fun b => ∑ i : Fin n, a i * b i
          map_add' := fun b₁ b₂ => by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c b => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun a₁ a₂ => by
        apply LinearMap.ext; intro b
        change (∑ i : Fin n, (a₁ i + a₂ i) * b i) =
          (∑ i : Fin n, a₁ i * b i) + ∑ i : Fin n, a₂ i * b i
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        apply LinearMap.ext; intro b
        change (∑ i : Fin n, (c * a i) * b i) = c * ∑ i : Fin n, a i * b i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  symm := fun a b => by
    change (∑ i : Fin n, a i * b i) = ∑ i : Fin n, b i * a i
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  nonneg := fun a => by
    change 0 ≤ ∑ i : Fin n, a i * a i
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  pos := fun a => by
    change (∑ i : Fin n, a i * a i = 0) ↔ a = 0
    constructor
    · intro h
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (a i)).1 h
      ext i
      exact mul_self_eq_zero.1 (h0 i (Finset.mem_univ i))
    · rintro rfl
      simp

/-- Restriction `Aux N →ₗ[ℝ] Aux n` along `n ≤ N`. -/
def auxRestrict {n N : ℕ} (h : n ≤ N) : Aux N →ₗ[ℝ] Aux n where
  toFun a i := a (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Zero-padding inclusion `Aux n →ₗ[ℝ] Aux N` along `n ≤ N`. -/
def auxEmbed {n N : ℕ} (h : n ≤ N) : Aux n →ₗ[ℝ] Aux N where
  toFun a j := if hj : j.1 < n then a ⟨j.1, hj⟩ else 0
  map_add' a b := by
    ext j
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    ext j
    dsimp only [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp

theorem auxRestrict_embed {n N : ℕ} (h : n ≤ N) (a : Aux n) :
    auxRestrict h (auxEmbed h a) = a := by
  ext i
  simp [auxRestrict, auxEmbed, i.2]

/-- Canonical direct-sum equivalence `(Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂)`. -/
def canonicalAddAux (n₁ n₂ : ℕ) : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂) where
  toFun p := Fin.addCases p.1 p.2
  invFun a := (fun i => a (Fin.castAdd n₂ i), fun j => a (Fin.natAdd n₁ j))
  left_inv p := by
    ext i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]
  right_inv a := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp [Fin.addCases_left]
    · intro j; simp [Fin.addCases_right]
  map_add' p q := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp [Fin.addCases_left]
    · intro j; simp [Fin.addCases_right]
  map_smul' c p := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp [Fin.addCases_left]
    · intro j; simp [Fin.addCases_right]

/-- Restrict `Aux (N₁ + N₂)` to the old `(n₁ + n₂)` slots. -/
def auxPairRestrict {n₁ n₂ N₁ N₂ : ℕ} (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂) :
    Aux (N₁ + N₂) →ₗ[ℝ] Aux (n₁ + n₂) where
  toFun a := Fin.addCases
    (fun i₁ => a (Fin.castAdd N₂ (Fin.castLE h₁ i₁)))
    (fun i₂ => a (Fin.natAdd N₁ (Fin.castLE h₂ i₂)))
  map_add' a b := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i₁; simp [Fin.addCases_left]
    · intro i₂; simp [Fin.addCases_right]
  map_smul' c a := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i₁; simp [Fin.addCases_left]
    · intro i₂; simp [Fin.addCases_right]

/-- Embed `Aux (n₁ + n₂)` into the old slots of `Aux (N₁ + N₂)`, padding with zeros. -/
def auxPairEmbed {n₁ n₂ N₁ N₂ : ℕ} (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂) :
    Aux (n₁ + n₂) →ₗ[ℝ] Aux (N₁ + N₂) where
  toFun x := Fin.addCases
    (auxEmbed h₁ (fun i₁ => x (Fin.castAdd n₂ i₁)))
    (auxEmbed h₂ (fun i₂ => x (Fin.natAdd n₁ i₂)))
  map_add' x y := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro j₁
      simp only [Fin.addCases_left, Pi.add_apply]
      change auxEmbed h₁ (fun i₁ => x (Fin.castAdd n₂ i₁) + y (Fin.castAdd n₂ i₁)) j₁ = _
      rw [show (fun i₁ => x (Fin.castAdd n₂ i₁) + y (Fin.castAdd n₂ i₁)) =
        (fun i₁ => x (Fin.castAdd n₂ i₁)) + (fun i₁ => y (Fin.castAdd n₂ i₁)) from rfl,
        map_add]
      rfl
    · intro j₂
      simp only [Fin.addCases_right, Pi.add_apply]
      change auxEmbed h₂ (fun i₂ => x (Fin.natAdd n₁ i₂) + y (Fin.natAdd n₁ i₂)) j₂ = _
      rw [show (fun i₂ => x (Fin.natAdd n₁ i₂) + y (Fin.natAdd n₁ i₂)) =
        (fun i₂ => x (Fin.natAdd n₁ i₂)) + (fun i₂ => y (Fin.natAdd n₁ i₂)) from rfl,
        map_add]
      rfl
  map_smul' c x := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro j₁
      simp only [Fin.addCases_left, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      change auxEmbed h₁ (c • fun i₁ => x (Fin.castAdd n₂ i₁)) j₁ = _
      rw [map_smul]
      rfl
    · intro j₂
      simp only [Fin.addCases_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      change auxEmbed h₂ (c • fun i₂ => x (Fin.natAdd n₁ i₂)) j₂ = _
      rw [map_smul]
      rfl

/-- Complementary projection onto the newly padded slots of `Aux (N₁ + N₂)`. -/
def auxPairPerp {n₁ n₂ N₁ N₂ : ℕ} (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂) :
    Aux (N₁ + N₂) →ₗ[ℝ] Aux (N₁ + N₂) :=
  LinearMap.id - (auxPairEmbed h₁ h₂).comp (auxPairRestrict h₁ h₂)

theorem auxPairRestrict_embed {n₁ n₂ N₁ N₂ : ℕ} (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂)
    (x : Aux (n₁ + n₂)) :
    auxPairRestrict h₁ h₂ (auxPairEmbed h₁ h₂ x) = x := by
  ext idx
  refine Fin.addCases ?_ ?_ idx
  · intro i₁
    simp [auxPairRestrict, auxPairEmbed, auxEmbed, Fin.addCases_left, i₁.2]
    exact congrArg x (Fin.ext rfl)
  · intro i₂
    simp [auxPairRestrict, auxPairEmbed, auxEmbed, Fin.addCases_right, i₂.2]
    exact congrArg x (Fin.ext rfl)

theorem auxPairRestrict_perp {n₁ n₂ N₁ N₂ : ℕ} (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂)
    (a : Aux (N₁ + N₂)) :
    auxPairRestrict h₁ h₂ (auxPairPerp h₁ h₂ a) = 0 := by
  simp only [auxPairPerp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    map_sub, auxPairRestrict_embed, sub_self]

theorem auxPairPerp_embed {n₁ n₂ N₁ N₂ : ℕ} (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂)
    (x : Aux (n₁ + n₂)) :
    auxPairPerp h₁ h₂ (auxPairEmbed h₁ h₂ x) = 0 := by
  simp only [auxPairPerp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    auxPairRestrict_embed, sub_self]

theorem auxPairPerp_idem {n₁ n₂ N₁ N₂ : ℕ} (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂)
    (a : Aux (N₁ + N₂)) :
    auxPairPerp h₁ h₂ (auxPairPerp h₁ h₂ a) = auxPairPerp h₁ h₂ a := by
  simp only [auxPairPerp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    map_sub, auxPairRestrict_embed, sub_self, map_zero, sub_zero]

theorem auxPair_decomp {n₁ n₂ N₁ N₂ : ℕ} (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂)
    (a : Aux (N₁ + N₂)) :
    auxPairEmbed h₁ h₂ (auxPairRestrict h₁ h₂ a) + auxPairPerp h₁ h₂ a = a := by
  simp [auxPairPerp]

theorem auxPairRestrict_addCases {n₁ n₂ N₁ N₂ : ℕ} (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂)
    (a₁ : Aux N₁) (a₂ : Aux N₂) :
    auxPairRestrict h₁ h₂ (Fin.addCases a₁ a₂) =
      Fin.addCases (auxRestrict h₁ a₁) (auxRestrict h₂ a₂) := by
  ext idx
  refine Fin.addCases ?_ ?_ idx
  · intro i₁; simp [auxPairRestrict, auxRestrict, Fin.addCases_left]
  · intro i₂; simp [auxPairRestrict, auxRestrict, Fin.addCases_right]

/-- Block-diagonal padded auxiliary inner product on `Aux (N₁ + N₂)`. -/
def padAuxInner {n₁ n₂ N₁ N₂ : ℕ} (I : AuxInnerProduct (n₁ + n₂))
    (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂) : AuxInnerProduct (N₁ + N₂) where
  inner :=
    { toFun := fun a =>
        { toFun := fun b =>
            I.inner (auxPairRestrict h₁ h₂ a) (auxPairRestrict h₁ h₂ b) +
              (stdAuxInner (N₁ + N₂)).inner (auxPairPerp h₁ h₂ a) (auxPairPerp h₁ h₂ b)
          map_add' := fun b₁ b₂ => by
            simp only [map_add]
            ring
          map_smul' := fun c b => by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun a₁ a₂ => by
        apply LinearMap.ext; intro b
        change I.inner (auxPairRestrict h₁ h₂ (a₁ + a₂)) (auxPairRestrict h₁ h₂ b) +
            (stdAuxInner (N₁ + N₂)).inner (auxPairPerp h₁ h₂ (a₁ + a₂)) (auxPairPerp h₁ h₂ b) =
          (I.inner (auxPairRestrict h₁ h₂ a₁) (auxPairRestrict h₁ h₂ b) +
            (stdAuxInner (N₁ + N₂)).inner (auxPairPerp h₁ h₂ a₁) (auxPairPerp h₁ h₂ b)) +
          (I.inner (auxPairRestrict h₁ h₂ a₂) (auxPairRestrict h₁ h₂ b) +
            (stdAuxInner (N₁ + N₂)).inner (auxPairPerp h₁ h₂ a₂) (auxPairPerp h₁ h₂ b))
        simp only [map_add, LinearMap.add_apply]
        ring
      map_smul' := fun c a => by
        apply LinearMap.ext; intro b
        change I.inner (auxPairRestrict h₁ h₂ (c • a)) (auxPairRestrict h₁ h₂ b) +
            (stdAuxInner (N₁ + N₂)).inner (auxPairPerp h₁ h₂ (c • a)) (auxPairPerp h₁ h₂ b) =
          c * (I.inner (auxPairRestrict h₁ h₂ a) (auxPairRestrict h₁ h₂ b) +
            (stdAuxInner (N₁ + N₂)).inner (auxPairPerp h₁ h₂ a) (auxPairPerp h₁ h₂ b))
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring }
  symm := fun a b => by
    change I.inner _ _ + (stdAuxInner _).inner _ _ = I.inner _ _ + (stdAuxInner _).inner _ _
    rw [I.symm, (stdAuxInner _).symm]
  nonneg := fun a => by
    change 0 ≤ I.inner _ _ + (stdAuxInner _).inner _ _
    exact add_nonneg (I.nonneg _) ((stdAuxInner _).nonneg _)
  pos := fun a => by
    change I.inner _ _ + (stdAuxInner _).inner _ _ = 0 ↔ a = 0
    constructor
    · intro h
      have hI0 : I.inner (auxPairRestrict h₁ h₂ a) (auxPairRestrict h₁ h₂ a) = 0 :=
        le_antisymm (by linarith [(stdAuxInner _).nonneg (auxPairPerp h₁ h₂ a)]) (I.nonneg _)
      have hP0 : (stdAuxInner (N₁ + N₂)).inner (auxPairPerp h₁ h₂ a) (auxPairPerp h₁ h₂ a) = 0 :=
        le_antisymm (by linarith [I.nonneg (auxPairRestrict h₁ h₂ a)]) ((stdAuxInner _).nonneg _)
      have hr : auxPairRestrict h₁ h₂ a = 0 := (I.pos _).1 hI0
      have hp : auxPairPerp h₁ h₂ a = 0 := ((stdAuxInner _).pos _).1 hP0
      rw [← auxPair_decomp h₁ h₂ a, hr, map_zero, hp, add_zero]
    · rintro rfl
      simp

theorem padAuxInner_of_perp_zero {n₁ n₂ N₁ N₂ : ℕ} (I : AuxInnerProduct (n₁ + n₂))
    (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂) {a b : Aux (N₁ + N₂)}
    (ha : auxPairPerp h₁ h₂ a = 0) :
    (padAuxInner I h₁ h₂).inner a b =
      I.inner (auxPairRestrict h₁ h₂ a) (auxPairRestrict h₁ h₂ b) := by
  change I.inner _ _ + (stdAuxInner _).inner (auxPairPerp h₁ h₂ a) _ = _
  rw [ha, map_zero, LinearMap.zero_apply, add_zero]

end AuxPadding

section StabPadding

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Pad a `FloerCompactStabilization` with zero columns from `C.n` to `N ≥ C.n`. -/
def padCompactStab {m : FloerModelledDatum T p q k δ}
    (C : FloerCompactStabilization m) {N : ℕ} (hN : C.n ≤ N) :
    FloerCompactStabilization m where
  n := N
  L := C.L.comp (auxRestrict hN)
  surj := fun y => by
    obtain ⟨⟨a, w⟩, h⟩ := C.surj y
    refine ⟨(auxEmbed hN a, w), ?_⟩
    change C.L (auxRestrict hN (auxEmbed hN a)) + m.op w = y
    rw [auxRestrict_embed]
    exact h
  away := fun a => C.away (auxRestrict hN a)

/-- Pad a glued stabilization `(S, κ)` matching `(C₁, C₂, I)` to dimensions `(N₁, N₂)` by adding
zero columns and the identity on the new auxiliary coordinates. -/
theorem padStabilization
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {I : AuxInnerProduct (C₁.n + C₂.n)}
    (S : FloerStabilization d)
    (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃)
    (hM : S.Matches C₁ C₂ I) (hG : S.Glued κ)
    {N₁ N₂ : ℕ} (h₁ : C₁.n ≤ N₁) (h₂ : C₂.n ≤ N₂) :
    ∃ (S' : FloerStabilization d)
      (κ' : (stabilizedKernel m₁.op S'.L₁ × stabilizedKernel m₂.op S'.L₂) ≃ₗ[ℝ]
        stabilizedKernel d.glued.op S'.L₃),
      S'.Matches (padCompactStab C₁ h₁) (padCompactStab C₂ h₂) (padAuxInner I h₁ h₂) ∧
      S'.Glued κ' := by
  rcases hM with ⟨hn₁, hn₂, hL₁_heq, hL₂_heq, hI_heq⟩
  cases C₁ with | mk n₁ L₁ surj₁ away₁ =>
  cases C₂ with | mk n₂ L₂ surj₂ away₂ =>
  cases I with | mk innerI symmI nonnegI posI =>
  dsimp only at hn₁ hn₂ hL₁_heq hL₂_heq hI_heq h₁ h₂
  cases S with
  | mk Sn₁ Sn₂ SL₁ SL₂ SL₃ Ssurj₁ Ssurj₂ Ssurj₃ Saway₁ Saway₂ Saway₃ Se Se_apply SΛ
      SinnerF Ssymm Snonneg Spos Sker_le Sproj Sproj_mem Sproj_ortho =>
  dsimp only at hn₁ hn₂ hL₁_heq hL₂_heq hI_heq hG κ
  subst hn₁
  subst hn₂
  have hL₁ : SL₁ = L₁ := eq_of_heq hL₁_heq
  have hL₂ : SL₂ = L₂ := eq_of_heq hL₂_heq
  have hI : SinnerF = innerI := eq_of_heq hI_heq
  subst hL₁
  subst hL₂
  subst hI
  let I₀ : AuxInnerProduct (Sn₁ + Sn₂) := ⟨SinnerF, Ssymm, Snonneg, Spos⟩
  let I' : AuxInnerProduct (N₁ + N₂) := padAuxInner I₀ h₁ h₂
  let e' : (Aux N₁ × Aux N₂) ≃ₗ[ℝ] Aux (N₁ + N₂) := canonicalAddAux N₁ N₂
  let L₁' : Aux N₁ →ₗ[ℝ] m₁.Y := SL₁.comp (auxRestrict h₁)
  let L₂' : Aux N₂ →ₗ[ℝ] m₂.Y := SL₂.comp (auxRestrict h₂)
  let L₃' : Aux (N₁ + N₂) →ₗ[ℝ] d.glued.Y := SL₃.comp (auxPairRestrict h₁ h₂)
  have he_eq : ∀ (a₁ : Aux Sn₁) (a₂ : Aux Sn₂), Se.toLinearMap (a₁, a₂) = Fin.addCases a₁ a₂ := by
    intro a₁ a₂; ext i; exact Se_apply a₁ a₂ i
  let hproj_def : Aux (N₁ + N₂) × d.glued.W →ₗ[ℝ] Aux (N₁ + N₂) × d.glued.W :=
    { toFun := fun p =>
        (auxPairEmbed h₁ h₂ (Sproj (auxPairRestrict h₁ h₂ p.1, p.2)).1 + auxPairPerp h₁ h₂ p.1,
         (Sproj (auxPairRestrict h₁ h₂ p.1, p.2)).2)
      map_add' := fun p q => by
        refine Prod.ext ?_ ?_
        · dsimp only [Prod.fst_add, Prod.snd_add]
          rw [map_add (auxPairRestrict h₁ h₂),
            show (auxPairRestrict h₁ h₂ p.1 + auxPairRestrict h₁ h₂ q.1, p.2 + q.2) =
              (auxPairRestrict h₁ h₂ p.1, p.2) + (auxPairRestrict h₁ h₂ q.1, q.2) from rfl,
            map_add Sproj, Prod.fst_add, map_add (auxPairEmbed h₁ h₂), map_add (auxPairPerp h₁ h₂)]
          abel
        · dsimp only [Prod.fst_add, Prod.snd_add]
          rw [map_add (auxPairRestrict h₁ h₂),
            show (auxPairRestrict h₁ h₂ p.1 + auxPairRestrict h₁ h₂ q.1, p.2 + q.2) =
              (auxPairRestrict h₁ h₂ p.1, p.2) + (auxPairRestrict h₁ h₂ q.1, q.2) from rfl,
            map_add Sproj, Prod.snd_add]
      map_smul' := fun c p => by
        refine Prod.ext ?_ ?_
        · dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
          rw [map_smul (auxPairRestrict h₁ h₂),
            show (c • auxPairRestrict h₁ h₂ p.1, c • p.2) =
              c • (auxPairRestrict h₁ h₂ p.1, p.2) from rfl,
            map_smul Sproj, Prod.smul_fst, map_smul (auxPairEmbed h₁ h₂), map_smul (auxPairPerp h₁ h₂),
            smul_add]
        · dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
          rw [map_smul (auxPairRestrict h₁ h₂),
            show (c • auxPairRestrict h₁ h₂ p.1, c • p.2) =
              c • (auxPairRestrict h₁ h₂ p.1, p.2) from rfl,
            map_smul Sproj, Prod.smul_snd] }
  let toOld₁ : stabilizedKernel m₁.op L₁' →ₗ[ℝ] stabilizedKernel m₁.op SL₁ :=
    { toFun := fun x => ⟨(auxRestrict h₁ x.1.1, x.1.2), x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let toOld₂ : stabilizedKernel m₂.op L₂' →ₗ[ℝ] stabilizedKernel m₂.op SL₂ :=
    { toFun := fun x => ⟨(auxRestrict h₂ x.1.1, x.1.2), x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let toOld₃ : stabilizedKernel d.glued.op L₃' →ₗ[ℝ] stabilizedKernel d.glued.op SL₃ :=
    { toFun := fun x => ⟨(auxPairRestrict h₁ h₂ x.1.1, x.1.2), x.2⟩
      map_add' := fun x y => Subtype.ext (Prod.ext (map_add (auxPairRestrict h₁ h₂) x.1.1 y.1.1) rfl)
      map_smul' := fun c x => Subtype.ext (Prod.ext (map_smul (auxPairRestrict h₁ h₂) c x.1.1) rfl) }
  have hpreglue_old : ∀ x : stabilizedKernel m₁.op L₁' × stabilizedKernel m₂.op L₂',
      (auxPairRestrict h₁ h₂ (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x).1,
       (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x).2) =
      FloerGluingDiagram.preglueKernel d Se SL₁ SL₂ (toOld₁ x.1, toOld₂ x.2) := by
    intro x
    refine Prod.ext ?_ rfl
    change auxPairRestrict h₁ h₂ (Fin.addCases x.1.1.1 x.2.1.1) =
      Se.toLinearMap (auxRestrict h₁ x.1.1.1, auxRestrict h₂ x.2.1.1)
    rw [auxPairRestrict_addCases, he_eq]
  have hsurj₁' : Function.Surjective (stabilizedValue m₁.op L₁') := fun y => by
    obtain ⟨⟨a, w⟩, h⟩ := Ssurj₁ y
    refine ⟨(auxEmbed h₁ a, w), ?_⟩
    change SL₁ (auxRestrict h₁ (auxEmbed h₁ a)) + m₁.op w = y
    rw [auxRestrict_embed]; exact h
  have hsurj₂' : Function.Surjective (stabilizedValue m₂.op L₂') := fun y => by
    obtain ⟨⟨a, w⟩, h⟩ := Ssurj₂ y
    refine ⟨(auxEmbed h₂ a, w), ?_⟩
    change SL₂ (auxRestrict h₂ (auxEmbed h₂ a)) + m₂.op w = y
    rw [auxRestrict_embed]; exact h
  have hsurj₃' : Function.Surjective (stabilizedValue d.glued.op L₃') := fun y => by
    obtain ⟨⟨a, w⟩, h⟩ := Ssurj₃ y
    refine ⟨(auxPairEmbed h₁ h₂ a, w), ?_⟩
    change SL₃ (auxPairRestrict h₁ h₂ (auxPairEmbed h₁ h₂ a)) + d.glued.op w = y
    rw [auxPairRestrict_embed]; exact h
  have hproj_mem' : ∀ x : stabilizedKernel m₁.op L₁' × stabilizedKernel m₂.op L₂',
      hproj_def (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x) ∈
        LinearMap.ker (augmented d.glued.op L₃').toLinearMap := by
    intro x
    have hmem := Sproj_mem (toOld₁ x.1, toOld₂ x.2)
    rw [← hpreglue_old x] at hmem
    change SL₃ (auxPairRestrict h₁ h₂
      (auxPairEmbed h₁ h₂ (Sproj (auxPairRestrict h₁ h₂ (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x).1,
        (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x).2)).1 +
        auxPairPerp h₁ h₂ (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x).1)) +
      d.glued.op (Sproj (auxPairRestrict h₁ h₂ (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x).1,
        (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x).2)).2 = 0
    rw [map_add, auxPairRestrict_embed, auxPairRestrict_perp, add_zero]
    exact hmem
  let S' : FloerStabilization d :=
    { n₁ := N₁
      n₂ := N₂
      L₁ := L₁'
      L₂ := L₂'
      L₃ := L₃'
      surj₁ := hsurj₁'
      surj₂ := hsurj₂'
      surj₃ := hsurj₃'
      away₁ := fun a => Saway₁ (auxRestrict h₁ a)
      away₂ := fun a => Saway₂ (auxRestrict h₂ a)
      away₃ := fun a => Saway₃ (auxPairRestrict h₁ h₂ a)
      e := e'
      e_apply := fun _ _ _ => rfl
      Λ_glued := fun a₁ a₂ η₁ η₂ hη₁ hη₂ => by
        obtain ⟨η₃, hrel, hae⟩ := SΛ (auxRestrict h₁ a₁) (auxRestrict h₂ a₂) η₁ η₂ hη₁ hη₂
        refine ⟨η₃, ?_, hae⟩
        change d.glued.tgt.rel (SL₃ (auxPairRestrict h₁ h₂ (Fin.addCases a₁ a₂))) η₃
        rw [auxPairRestrict_addCases, ← he_eq]
        exact hrel
      innerF := I'.inner
      innerF_symm := I'.symm
      innerF_nonneg := I'.nonneg
      innerF_pos := I'.pos
      kernel_le := fun k hk => Sker_le (auxPairRestrict h₁ h₂ k.1, k.2) hk
      proj := hproj_def
      proj_mem := hproj_mem'
      proj_ortho := fun x k => by
        let pk := FloerGluingDiagram.preglueKernel d e' L₁' L₂' x
        have hdiff_perp : auxPairPerp h₁ h₂ (pk.1 - (hproj_def pk).1) = 0 := by
          change auxPairPerp h₁ h₂
            (pk.1 - (auxPairEmbed h₁ h₂ (Sproj (auxPairRestrict h₁ h₂ pk.1, pk.2)).1 +
              auxPairPerp h₁ h₂ pk.1)) = 0
          rw [map_sub, map_add, auxPairPerp_embed, zero_add, auxPairPerp_idem, sub_self]
        have hdiff_restr : auxPairRestrict h₁ h₂ (pk.1 - (hproj_def pk).1) =
            (FloerGluingDiagram.preglueKernel d Se SL₁ SL₂ (toOld₁ x.1, toOld₂ x.2)).1 -
            (Sproj (FloerGluingDiagram.preglueKernel d Se SL₁ SL₂ (toOld₁ x.1, toOld₂ x.2))).1 := by
          rw [← hpreglue_old x]
          change auxPairRestrict h₁ h₂
            (pk.1 - (auxPairEmbed h₁ h₂ (Sproj (auxPairRestrict h₁ h₂ pk.1, pk.2)).1 +
              auxPairPerp h₁ h₂ pk.1)) = _
          rw [map_sub, map_add, auxPairRestrict_embed, auxPairRestrict_perp, add_zero]
        have hortho := Sproj_ortho (toOld₁ x.1, toOld₂ x.2) (toOld₃ k)
        rw [padAuxInner_of_perp_zero I₀ h₁ h₂ hdiff_perp, hdiff_restr]
        have h2 : (pk.2 - (hproj_def pk).2) =
            (FloerGluingDiagram.preglueKernel d Se SL₁ SL₂ (toOld₁ x.1, toOld₂ x.2)).2 -
            (Sproj (FloerGluingDiagram.preglueKernel d Se SL₁ SL₂ (toOld₁ x.1, toOld₂ x.2))).2 := by
          rw [← hpreglue_old x]; rfl
        rw [← hortho]
        congr 1
        exact congrArg (fun a => d.inner a ⟨k.1.2, Sker_le (toOld₃ k).1 (toOld₃ k).2⟩) (Subtype.ext h2) }
  let κ'Fun : (stabilizedKernel m₁.op L₁' × stabilizedKernel m₂.op L₂') →ₗ[ℝ]
      stabilizedKernel d.glued.op L₃' :=
    { toFun := fun x => ⟨hproj_def (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x), hproj_mem' x⟩
      map_add' := fun x y => by
        apply Subtype.ext
        have hpk : FloerGluingDiagram.preglueKernel d e' L₁' L₂' (x + y) =
            FloerGluingDiagram.preglueKernel d e' L₁' L₂' x +
            FloerGluingDiagram.preglueKernel d e' L₁' L₂' y := by
          refine Prod.ext ?_ ?_
          · exact map_add e'.toLinearMap (x.1.1.1, x.2.1.1) (y.1.1.1, y.2.1.1)
          · exact map_add d.preglue (x.1.1.2, x.2.1.2) (y.1.1.2, y.2.1.2)
        change hproj_def (FloerGluingDiagram.preglueKernel d e' L₁' L₂' (x + y)) =
          hproj_def (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x) +
          hproj_def (FloerGluingDiagram.preglueKernel d e' L₁' L₂' y)
        rw [hpk, map_add hproj_def]
      map_smul' := fun c x => by
        apply Subtype.ext
        have hpk : FloerGluingDiagram.preglueKernel d e' L₁' L₂' (c • x) =
            c • FloerGluingDiagram.preglueKernel d e' L₁' L₂' x := by
          refine Prod.ext ?_ ?_
          · exact map_smul e'.toLinearMap c (x.1.1.1, x.2.1.1)
          · exact map_smul d.preglue c (x.1.1.2, x.2.1.2)
        change hproj_def (FloerGluingDiagram.preglueKernel d e' L₁' L₂' (c • x)) =
          c • hproj_def (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x)
        rw [hpk, map_smul hproj_def] }
  let κ'Inv : stabilizedKernel d.glued.op L₃' →
      stabilizedKernel m₁.op L₁' × stabilizedKernel m₂.op L₂' := fun y =>
    let old := κ.symm (toOld₃ y)
    let perpPair := e'.symm (auxPairPerp h₁ h₂ y.1.1)
    let a₁ : Aux N₁ := auxEmbed h₁ old.1.1.1 + perpPair.1
    let a₂ : Aux N₂ := auxEmbed h₂ old.2.1.1 + perpPair.2
    (⟨(a₁, old.1.1.2), by
        have hp1 : auxRestrict h₁ perpPair.1 = 0 := by
          have h := auxPairRestrict_perp h₁ h₂ y.1.1
          have heq : auxPairPerp h₁ h₂ y.1.1 = Fin.addCases perpPair.1 perpPair.2 :=
            (e'.apply_symm_apply (auxPairPerp h₁ h₂ y.1.1)).symm
          rw [heq, auxPairRestrict_addCases] at h
          ext i₁
          have hi := congrFun h (Fin.castAdd Sn₂ i₁)
          simpa [Fin.addCases_left] using hi
        change SL₁ (auxRestrict h₁ (auxEmbed h₁ old.1.1.1 + perpPair.1)) + m₁.op old.1.1.2 = 0
        rw [map_add, auxRestrict_embed, hp1, add_zero]
        exact old.1.2⟩,
     ⟨(a₂, old.2.1.2), by
        have hp2 : auxRestrict h₂ perpPair.2 = 0 := by
          have h := auxPairRestrict_perp h₁ h₂ y.1.1
          have heq : auxPairPerp h₁ h₂ y.1.1 = Fin.addCases perpPair.1 perpPair.2 :=
            (e'.apply_symm_apply (auxPairPerp h₁ h₂ y.1.1)).symm
          rw [heq, auxPairRestrict_addCases] at h
          ext i₂
          have hi := congrFun h (Fin.natAdd Sn₁ i₂)
          simpa [Fin.addCases_right] using hi
        change SL₂ (auxRestrict h₂ (auxEmbed h₂ old.2.1.1 + perpPair.2)) + m₂.op old.2.1.2 = 0
        rw [map_add, auxRestrict_embed, hp2, add_zero]
        exact old.2.2⟩)
  have hκ'_left : Function.LeftInverse κ'Inv κ'Fun := by
    intro x
    have hto3 : toOld₃ (κ'Fun x) = κ (toOld₁ x.1, toOld₂ x.2) := by
      apply Subtype.ext
      have hκx := hG (toOld₁ x.1, toOld₂ x.2)
      rw [← hpreglue_old x] at hκx
      refine Prod.ext ?_ ?_
      · change auxPairRestrict h₁ h₂
          (auxPairEmbed h₁ h₂ (Sproj (auxPairRestrict h₁ h₂ (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x).1,
            (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x).2)).1 +
            auxPairPerp h₁ h₂ (FloerGluingDiagram.preglueKernel d e' L₁' L₂' x).1) = _
        rw [map_add, auxPairRestrict_embed, auxPairRestrict_perp, add_zero]
        exact congrArg Prod.fst hκx.symm
      · change (Sproj _).2 = _
        exact congrArg Prod.snd hκx.symm
    have hperp : auxPairPerp h₁ h₂ (κ'Fun x).1.1 = auxPairPerp h₁ h₂ (e' (x.1.1.1, x.2.1.1)) := by
      change auxPairPerp h₁ h₂ (auxPairEmbed h₁ h₂ _ + auxPairPerp h₁ h₂ _) = _
      rw [map_add, auxPairPerp_embed, zero_add, auxPairPerp_idem]
      rfl
    have hsym : κ.symm (toOld₃ (κ'Fun x)) = (toOld₁ x.1, toOld₂ x.2) := by
      rw [hto3, κ.symm_apply_apply]
    have heq_a : e' (auxEmbed h₁ (auxRestrict h₁ x.1.1.1) + (e'.symm (auxPairPerp h₁ h₂ (e' (x.1.1.1, x.2.1.1)))).1,
        auxEmbed h₂ (auxRestrict h₂ x.2.1.1) + (e'.symm (auxPairPerp h₁ h₂ (e' (x.1.1.1, x.2.1.1)))).2) =
        e' (x.1.1.1, x.2.1.1) := by
      rw [show (auxEmbed h₁ (auxRestrict h₁ x.1.1.1) + _, auxEmbed h₂ (auxRestrict h₂ x.2.1.1) + _) =
        (auxEmbed h₁ (auxRestrict h₁ x.1.1.1), auxEmbed h₂ (auxRestrict h₂ x.2.1.1)) +
        e'.symm (auxPairPerp h₁ h₂ (e' (x.1.1.1, x.2.1.1))) from rfl,
        map_add, e'.apply_symm_apply]
      have hEmb : e' (auxEmbed h₁ (auxRestrict h₁ x.1.1.1), auxEmbed h₂ (auxRestrict h₂ x.2.1.1)) =
          auxPairEmbed h₁ h₂ (auxPairRestrict h₁ h₂ (e' (x.1.1.1, x.2.1.1))) := by
        change Fin.addCases (auxEmbed h₁ (auxRestrict h₁ x.1.1.1)) (auxEmbed h₂ (auxRestrict h₂ x.2.1.1)) =
          auxPairEmbed h₁ h₂ (auxPairRestrict h₁ h₂ (Fin.addCases x.1.1.1 x.2.1.1))
        rw [auxPairRestrict_addCases]
        ext idx
        refine Fin.addCases ?_ ?_ idx
        · intro j₁; simp [auxPairEmbed, Fin.addCases_left]
        · intro j₂; simp [auxPairEmbed, Fin.addCases_right]
      rw [hEmb, auxPair_decomp]
    have hpair := e'.injective heq_a
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext (Prod.ext ?_ ?_))
    · dsimp only [κ'Inv]; rw [hsym, hperp]; exact congrArg Prod.fst hpair
    · dsimp only [κ'Inv]; rw [hsym]; rfl
    · dsimp only [κ'Inv]; rw [hsym, hperp]; exact congrArg Prod.snd hpair
    · dsimp only [κ'Inv]; rw [hsym]; rfl
  have hκ'_right : Function.RightInverse κ'Inv κ'Fun := by
    intro y
    apply Subtype.ext
    have hold1 : toOld₁ (κ'Inv y).1 = (κ.symm (toOld₃ y)).1 := by
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      have h := auxPairRestrict_perp h₁ h₂ y.1.1
      have heq : auxPairPerp h₁ h₂ y.1.1 =
          Fin.addCases (e'.symm (auxPairPerp h₁ h₂ y.1.1)).1 (e'.symm (auxPairPerp h₁ h₂ y.1.1)).2 :=
        (e'.apply_symm_apply (auxPairPerp h₁ h₂ y.1.1)).symm
      rw [heq, auxPairRestrict_addCases] at h
      have hp1 : auxRestrict h₁ (e'.symm (auxPairPerp h₁ h₂ y.1.1)).1 = 0 := by
        ext i₁; simpa [Fin.addCases_left] using congrFun h (Fin.castAdd Sn₂ i₁)
      change auxRestrict h₁ (auxEmbed h₁ (κ.symm (toOld₃ y)).1.1.1 +
        (e'.symm (auxPairPerp h₁ h₂ y.1.1)).1) = _
      rw [map_add, auxRestrict_embed, hp1, add_zero]
    have hold2 : toOld₂ (κ'Inv y).2 = (κ.symm (toOld₃ y)).2 := by
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      have h := auxPairRestrict_perp h₁ h₂ y.1.1
      have heq : auxPairPerp h₁ h₂ y.1.1 =
          Fin.addCases (e'.symm (auxPairPerp h₁ h₂ y.1.1)).1 (e'.symm (auxPairPerp h₁ h₂ y.1.1)).2 :=
        (e'.apply_symm_apply (auxPairPerp h₁ h₂ y.1.1)).symm
      rw [heq, auxPairRestrict_addCases] at h
      have hp2 : auxRestrict h₂ (e'.symm (auxPairPerp h₁ h₂ y.1.1)).2 = 0 := by
        ext i₂; simpa [Fin.addCases_right] using congrFun h (Fin.natAdd Sn₁ i₂)
      change auxRestrict h₂ (auxEmbed h₂ (κ.symm (toOld₃ y)).2.1.1 +
        (e'.symm (auxPairPerp h₁ h₂ y.1.1)).2) = _
      rw [map_add, auxRestrict_embed, hp2, add_zero]
    have hSproj : Sproj (auxPairRestrict h₁ h₂ (FloerGluingDiagram.preglueKernel d e' L₁' L₂' (κ'Inv y)).1,
        (FloerGluingDiagram.preglueKernel d e' L₁' L₂' (κ'Inv y)).2) = (toOld₃ y).1 := by
      rw [hpreglue_old (κ'Inv y), hold1, hold2]
      have hκy := hG (κ.symm (toOld₃ y))
      rw [κ.apply_symm_apply] at hκy
      exact hκy.symm
    have hperp_y : auxPairPerp h₁ h₂ (FloerGluingDiagram.preglueKernel d e' L₁' L₂' (κ'Inv y)).1 =
        auxPairPerp h₁ h₂ y.1.1 := by
      change auxPairPerp h₁ h₂ (e' (auxEmbed h₁ (κ.symm (toOld₃ y)).1.1.1 +
          (e'.symm (auxPairPerp h₁ h₂ y.1.1)).1,
        auxEmbed h₂ (κ.symm (toOld₃ y)).2.1.1 +
          (e'.symm (auxPairPerp h₁ h₂ y.1.1)).2)) = _
      rw [show (auxEmbed h₁ _ + _, auxEmbed h₂ _ + _) =
        (auxEmbed h₁ (κ.symm (toOld₃ y)).1.1.1, auxEmbed h₂ (κ.symm (toOld₃ y)).2.1.1) +
        e'.symm (auxPairPerp h₁ h₂ y.1.1) from rfl,
        map_add, e'.apply_symm_apply, map_add, auxPairPerp_idem]
      have hEmb : e' (auxEmbed h₁ (κ.symm (toOld₃ y)).1.1.1, auxEmbed h₂ (κ.symm (toOld₃ y)).2.1.1) =
          auxPairEmbed h₁ h₂ (Fin.addCases (κ.symm (toOld₃ y)).1.1.1 (κ.symm (toOld₃ y)).2.1.1) := by
        ext idx
        refine Fin.addCases ?_ ?_ idx
        · intro j₁; simp [e', canonicalAddAux, auxPairEmbed, Fin.addCases_left]
        · intro j₂; simp [e', canonicalAddAux, auxPairEmbed, Fin.addCases_right]
      rw [hEmb, auxPairPerp_embed, zero_add]
    refine Prod.ext ?_ ?_
    · change auxPairEmbed h₁ h₂ (Sproj _).1 + auxPairPerp h₁ h₂ _ = y.1.1
      rw [hSproj, hperp_y]
      exact auxPair_decomp h₁ h₂ y.1.1
    · change (Sproj _).2 = y.1.2
      rw [hSproj]
      rfl
  let κ' : (stabilizedKernel m₁.op S'.L₁ × stabilizedKernel m₂.op S'.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S'.L₃ :=
    LinearEquiv.ofBijective κ'Fun ⟨hκ'_left.injective, hκ'_right.surjective⟩
  refine ⟨S', κ', ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, fun _ => rfl⟩

end StabPadding

section PointwiseStabilizable

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Monotonicity of `FloerPathPointwiseStabilizable` in the auxiliary dimension `n`. -/
theorem pointwiseStabilizable_mono {m m' : FloerModelledDatum T p q k δ}
    {t : FloerTransport m m'} {n N : ℕ}
    (h : FloerPathPointwiseStabilizable t n) (hle : n ≤ N) :
    FloerPathPointwiseStabilizable t N := by
  intro τ
  obtain ⟨ℓ, hℓ⟩ := h τ
  refine ⟨ℓ.comp (auxRestrict hle), fun y => ?_⟩
  obtain ⟨⟨a, w⟩, hw⟩ := hℓ y
  refine ⟨(auxEmbed hle a, w), ?_⟩
  change ℓ (auxRestrict hle (auxEmbed hle a)) + (t.path τ).1 w = y
  rw [auxRestrict_embed]
  exact hw

/-- Conjugation preserves surjectivity of stabilized operators. -/
theorem surjective_stabilizedValue_conj {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : W₁ →L[ℝ] Y₁} (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) {n : ℕ} (ℓ : Aux n →ₗ[ℝ] Y₁)
    (hsurj : Function.Surjective (stabilizedValue D ℓ)) :
    Function.Surjective (stabilizedValue (conjugated D e f) (f.toLinearMap.comp ℓ)) := by
  intro y
  obtain ⟨⟨a, w⟩, hw⟩ := hsurj (f.symm y)
  refine ⟨(a, e w), ?_⟩
  change ℓ a + D w = f.symm y at hw
  change f (ℓ a) + f (D (e.symm (e w))) = y
  rw [e.symm_apply_apply, ← map_add, hw, f.apply_symm_apply]

/-- Reversal preserves `FloerPathPointwiseStabilizable`. -/
theorem pointwiseStabilizable_rev {m m' : FloerModelledDatum T p q k δ}
    {t : FloerTransport m m'} {N : ℕ}
    (h : FloerPathPointwiseStabilizable t N) :
    FloerPathPointwiseStabilizable (transportRev t) N := fun τ =>
  h (unitInterval.symm τ)

/-- Concatenation preserves `FloerPathPointwiseStabilizable`. -/
theorem pointwiseStabilizable_concat {m m' m'' : FloerModelledDatum T p q k δ}
    {t₁ : FloerTransport m m'} {t₂ : FloerTransport m' m''} {N : ℕ}
    (h₁ : FloerPathPointwiseStabilizable t₁ N)
    (h₂ : FloerPathPointwiseStabilizable t₂ N) :
    FloerPathPointwiseStabilizable (transportConcat t₁ t₂) N := by
  intro τ
  have hval : ((transportConcat t₁ t₂).path τ).1 =
      if (τ : ℝ) ≤ 1 / 2 then (t₁.path (clampLeft τ)).1
      else conjugated (t₂.path (clampRight τ)).1
        (t₂.entry.symm.trans t₁.entry') (t₂.exit.symm.trans t₁.exit') := by
    change (t₁.path.trans _ τ).1 = _
    rw [Path.trans_apply]
    split_ifs with hle
    · congr 2
      apply Subtype.ext
      change 2 * (τ : ℝ) = min (2 * (τ : ℝ)) 1
      exact (min_eq_left (by linarith)).symm
    · change conjugated (t₂.path ⟨2 * (τ : ℝ) - 1, _⟩).1 _ _ = _
      congr 1; congr 1; congr 1
      apply Subtype.ext
      change 2 * (τ : ℝ) - 1 = max (2 * (τ : ℝ) - 1) 0
      exact (max_eq_left (by linarith)).symm
  rw [hval]
  split_ifs with hle
  · exact h₁ (clampLeft τ)
  · obtain ⟨ℓ, hℓ⟩ := h₂ (clampRight τ)
    exact ⟨(t₂.exit.symm.trans t₁.exit').toLinearMap.comp ℓ,
      surjective_stabilizedValue_conj _ _ ℓ hℓ⟩

/-- Every `FloerTransport` is pointwise stabilizable at some uniform finite auxiliary dimension. -/
theorem exists_pointwiseStabilizable_of_transport {m m' : FloerModelledDatum T p q k δ}
    (t : FloerTransport m m') :
    ∃ N : ℕ, FloerPathPointwiseStabilizable t N := by
  have hD : Continuous (fun τ : unitInterval => (t.path τ).1) :=
    continuous_subtype_val.comp t.path.continuous
  have hf : ∀ τ : unitInterval, fredholmCondition (t.path τ).1 := fun τ => (t.path τ).2
  obtain ⟨N, L, _, hsurj⟩ := uniform_auxiliary (fun τ => (t.path τ).1) hD hf ⊤ dense_univ
  exact ⟨N, fun τ => ⟨L, hsurj τ⟩⟩

end PointwiseStabilizable

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Local
end
