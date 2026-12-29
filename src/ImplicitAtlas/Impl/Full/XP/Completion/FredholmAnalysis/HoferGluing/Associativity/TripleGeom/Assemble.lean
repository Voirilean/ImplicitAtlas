import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.Segment

/-!
# Endpoint stabilization identities and assembly of `TripleGluingFamily`

Converts a global `TripleSegmentData` joining `(0, gL.dL.glued)` to `(1, gR.dR.glued)` into a
`TripleGluingFamily`, proving `M_zero` and `M_one` from `Λ_glued` and the compact support
hypotheses `D.hSupp₁/₂/₃`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 60000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

open Filter Topology Set MeasureTheory
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (floerCut_one_of_two_le)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped unitInterval

section ToTripleGluingFamily

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Helper: `floerCut` multiplies a compactly supported form by `1` whenever the shift exceeds `R₀ + 2`. -/
private lemma floerCut_smul_shifted_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {R₀ L : ℝ} (hL : R₀ + 2 ≤ L) {f : PlaneCoord → E}
    (hf : ∀ y : PlaneCoord, R₀ ≤ |y 1| → f y = 0) (y : PlaneCoord) :
    floerCut (y 1) • f (y + !₂[0, -L]) = f (y - !₂[0, L]) := by
  have hsub : y + !₂[0, -L] = y - !₂[0, L] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
  rw [hsub]
  by_cases h1 : R₀ ≤ |(y - !₂[0, L]) 1|
  · rw [hf _ h1, smul_zero]
  · push_neg at h1
    have hc : (y - !₂[0, L]) 1 = y 1 - L := by simp
    rw [hc] at h1
    have hy2 : 2 ≤ y 1 := by linarith [(abs_lt.1 h1).1]
    rw [floerCut_one_of_two_le hy2, one_smul]

private lemma floerCut_neg_smul_shifted_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {R₀ L : ℝ} (hL : R₀ + 2 ≤ L) {f : PlaneCoord → E}
    (hf : ∀ y : PlaneCoord, R₀ ≤ |y 1| → f y = 0) (y : PlaneCoord) :
    floerCut (-(y 1)) • f (y - !₂[0, -L]) = f (y - !₂[0, -L]) := by
  by_cases h1 : R₀ ≤ |(y - !₂[0, -L]) 1|
  · rw [hf _ h1, smul_zero]
  · push_neg at h1
    have hc : (y - !₂[0, -L]) 1 = y 1 + L := by simp
    rw [hc] at h1
    have hy2 : 2 ≤ -(y 1) := by linarith [(abs_lt.1 h1).2]
    rw [floerCut_one_of_two_le hy2, one_smul]

private lemma cast_aux_L {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {n₁ n₂ : ℕ} (L₁ : Aux n₁ →ₗ[ℝ] Y) (L₂ : Aux n₂ →ₗ[ℝ] Y) (hn : n₁ = n₂) (hL : HEq L₁ L₂)
    (a : Aux n₁) : L₁ a = L₂ (auxCast hn a) := by
  subst hn; cases eq_of_heq hL
  have ha : auxCast rfl a = a := by ext i; rfl
  rw [ha]

private lemma finCongr_val {m n : ℕ} (h : m = n) (i : Fin m) :
    (finCongr h i : ℕ) = (i : ℕ) := rfl

private lemma fin_addCases_lt {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α)
    (j : Fin (m + n)) (hj : (j : ℕ) < m) :
    Fin.addCases f g j = f ⟨(j : ℕ), hj⟩ := by
  have heq : j = Fin.castAdd n ⟨(j : ℕ), hj⟩ := Fin.ext rfl
  conv_lhs => rw [heq]
  rw [Fin.addCases_left]

private lemma fin_addCases_ge {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α)
    (j : Fin (m + n)) (hj : ¬ (j : ℕ) < m) :
    Fin.addCases f g j = g ⟨(j : ℕ) - m, by omega⟩ := by
  have heq : j = Fin.natAdd m ⟨(j : ℕ) - m, by omega⟩ := Fin.ext (by dsimp; omega)
  conv_lhs => rw [heq]
  rw [Fin.addCases_right]

private lemma finCongr_rfl_apply {n : ℕ} (h : n = n) (j : Fin n) : finCongr h j = j :=
  Fin.ext rfl

private lemma left_aux_agree_core {n₁ n₂ n₃ c₁ c₂ c₃ m₁₂ : ℕ}
    (h1 : n₁ = c₁) (h2 : n₂ = c₂) (h3 : n₃ = c₃) (h12 : m₁₂ = n₁ + n₂)
    (htot : m₁₂ + n₃ = c₁ + (c₂ + c₃))
    (a₁ : Fin n₁ → ℝ) (a₂ : Fin n₂ → ℝ) (a₃ : Fin n₃ → ℝ)
    (i : Fin (c₁ + (c₂ + c₃))) :
    Fin.addCases (motive := fun _ => ℝ)
        (fun j : Fin m₁₂ => Fin.addCases (motive := fun _ => ℝ) a₁ a₂ (finCongr h12 j)) a₃
        (finCongr htot.symm i) =
      Fin.addCases (motive := fun _ => ℝ) (fun j => a₁ (finCongr h1.symm j))
        (fun k => Fin.addCases (motive := fun _ => ℝ)
          (fun j => a₂ (finCongr h2.symm j)) (fun j => a₃ (finCongr h3.symm j)) k) i := by
  subst h1; subst h2; subst h3; subst h12
  simp only [finCongr_rfl_apply]
  by_cases hi1 : (i : ℕ) < n₁
  · have hL1 : (finCongr htot.symm i : ℕ) < n₁ + n₂ := by rw [finCongr_val]; omega
    rw [fin_addCases_lt _ _ _ hL1]
    have hL1' : (⟨(finCongr htot.symm i : ℕ), hL1⟩ : Fin (n₁ + n₂)).1 < n₁ := hi1
    rw [fin_addCases_lt _ _ _ hL1', fin_addCases_lt _ _ _ hi1]
    exact congrArg a₁ (Fin.ext (by simp only [finCongr_val]))
  · by_cases hi2 : (i : ℕ) < n₁ + n₂
    · have hL1 : (finCongr htot.symm i : ℕ) < n₁ + n₂ := by rw [finCongr_val]; omega
      rw [fin_addCases_lt _ _ _ hL1]
      have hL2' : ¬ (⟨(finCongr htot.symm i : ℕ), hL1⟩ : Fin (n₁ + n₂)).1 < n₁ := hi1
      rw [fin_addCases_ge _ _ _ hL2', fin_addCases_ge _ _ _ hi1]
      have hR2 : (⟨(i : ℕ) - n₁, by omega⟩ : Fin (n₂ + n₃)).1 < n₂ := by dsimp; omega
      rw [fin_addCases_lt _ _ _ hR2]
      exact congrArg a₂ (Fin.ext (by simp only [finCongr_val]))
    · have hL3 : ¬ (finCongr htot.symm i : ℕ) < n₁ + n₂ := by rw [finCongr_val]; omega
      rw [fin_addCases_ge _ _ _ hL3, fin_addCases_ge _ _ _ hi1]
      have hR3 : ¬ (⟨(i : ℕ) - n₁, by omega⟩ : Fin (n₂ + n₃)).1 < n₂ := by dsimp; omega
      rw [fin_addCases_ge _ _ _ hR3]
      exact congrArg a₃ (Fin.ext (by simp only [finCongr_val]; omega))

private lemma right_aux_agree_core {n₁ n₂ n₃ c₁ c₂ c₃ m₂₃ : ℕ}
    (h1 : n₁ = c₁) (h2 : n₂ = c₂) (h3 : n₃ = c₃) (h23 : m₂₃ = n₂ + n₃)
    (htot : n₁ + m₂₃ = c₁ + (c₂ + c₃))
    (a₁ : Fin n₁ → ℝ) (a₂ : Fin n₂ → ℝ) (a₃ : Fin n₃ → ℝ)
    (i : Fin (c₁ + (c₂ + c₃))) :
    Fin.addCases (motive := fun _ => ℝ) a₁
        (fun j : Fin m₂₃ => Fin.addCases (motive := fun _ => ℝ) a₂ a₃ (finCongr h23 j))
        (finCongr htot.symm i) =
      Fin.addCases (motive := fun _ => ℝ) (fun j => a₁ (finCongr h1.symm j))
        (fun k => Fin.addCases (motive := fun _ => ℝ)
          (fun j => a₂ (finCongr h2.symm j)) (fun j => a₃ (finCongr h3.symm j)) k) i := by
  subst h1; subst h2; subst h3; subst h23
  simp only [finCongr_rfl_apply]

private lemma left_aux_agree {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ}
    (gL : LeftIteratedGluing D L₁ L₂)
    (a₁ : Aux gL.S₁₂.n₁) (a₂ : Aux gL.S₁₂.n₂) (a₃ : Aux gL.SL.n₂) :
    gL.auxToStd (gL.SL.e (auxCast gL.hmatchL.1.symm (gL.S₁₂.e (a₁, a₂)), a₃)) =
      tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n
        (auxCast gL.hmatch₁₂.1 a₁, (auxCast gL.hmatch₁₂.2.1 a₂, auxCast gL.hmatchL.2.1 a₃)) := by
  ext i
  dsimp only [LeftIteratedGluing.auxToStd, auxCast, LinearEquiv.funCongrLeft_apply,
    tripleAuxJoin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  change gL.SL.e.toLinearMap (auxCast gL.hmatchL.1.symm (gL.S₁₂.e (a₁, a₂)), a₃)
    (finCongr gL.dimEq.symm i) = _
  rw [gL.SL.e_apply]
  have h12 : auxCast gL.hmatchL.1.symm (gL.S₁₂.e (a₁, a₂)) =
      fun j : Fin gL.SL.n₁ => Fin.addCases a₁ a₂ (finCongr gL.hmatchL.1 j) := by
    funext j
    change gL.S₁₂.e.toLinearMap (a₁, a₂) (finCongr gL.hmatchL.1 j) = _
    rw [gL.S₁₂.e_apply]
  rw [h12]
  exact left_aux_agree_core gL.hmatch₁₂.1 gL.hmatch₁₂.2.1 gL.hmatchL.2.1 gL.hmatchL.1 gL.dimEq
    a₁ a₂ a₃ i

private lemma right_aux_agree {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁)
    (a₁ : Aux gR.SR.n₁) (a₂ : Aux gR.S₂₃.n₁) (a₃ : Aux gR.S₂₃.n₂) :
    gR.auxToStd (gR.SR.e (a₁, auxCast gR.hmatchR.2.1.symm (gR.S₂₃.e (a₂, a₃)))) =
      tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n
        (auxCast gR.hmatchR.1 a₁, (auxCast gR.hmatch₂₃.1 a₂, auxCast gR.hmatch₂₃.2.1 a₃)) := by
  ext i
  dsimp only [RightIteratedGluing.auxToStd, auxCast, LinearEquiv.funCongrLeft_apply,
    tripleAuxJoin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  change gR.SR.e.toLinearMap (a₁, auxCast gR.hmatchR.2.1.symm (gR.S₂₃.e (a₂, a₃)))
    (finCongr gR.dimEq.symm i) = _
  rw [gR.SR.e_apply]
  have h23 : auxCast gR.hmatchR.2.1.symm (gR.S₂₃.e (a₂, a₃)) =
      fun j : Fin gR.SR.n₂ => Fin.addCases a₂ a₃ (finCongr gR.hmatchR.2.1 j) := by
    funext j
    change gR.S₂₃.e.toLinearMap (a₂, a₃) (finCongr gR.hmatchR.2.1 j) = _
    rw [gR.S₂₃.e_apply]
  rw [h23]
  exact right_aux_agree_core gR.hmatchR.1 gR.hmatch₂₃.1 gR.hmatch₂₃.2.1 gR.hmatchR.2.1 gR.dimEq
    a₁ a₂ a₃ i

private theorem segment_M_zero {D : SmoothTripleData T p q r s k δ}
    {L₁ L₂ L'₂ L'₁ : ℝ}
    {hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁} {hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂}
    {hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂} {hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁}
    (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
    (S : TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ 0 1 gL.dL.glued gR.dR.glued)
    (a : Aux (gL.SL.n₁ + gL.SL.n₂)) :
    S.M 0 (gL.auxToStd a) = S.exit (gL.SL.L₃ a) := by
  obtain ⟨⟨a₁₂_raw, a₃⟩, rfl⟩ := gL.SL.e.surjective a
  let a₁₂ : Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) := auxCast gL.hmatchL.1 a₁₂_raw
  obtain ⟨⟨a₁, a₂⟩, ha₁₂⟩ := gL.S₁₂.e.surjective a₁₂
  have ha₁₂_raw : a₁₂_raw = auxCast gL.hmatchL.1.symm (gL.S₁₂.e (a₁, a₂)) := by
    have h1 := congrArg (auxCast gL.hmatchL.1.symm) ha₁₂
    dsimp only [a₁₂] at h1
    have h2 : auxCast gL.hmatchL.1.symm (auxCast gL.hmatchL.1 a₁₂_raw) = a₁₂_raw := by
      ext i; simp [auxCast]
    rw [h2] at h1; exact h1.symm
  rw [ha₁₂_raw, left_aux_agree gL a₁ a₂ a₃]
  let b₁ : Aux D.C₁.n := auxCast gL.hmatch₁₂.1 a₁
  let b₂ : Aux D.C₂.n := auxCast gL.hmatch₁₂.2.1 a₂
  let b₃ : Aux D.C₃.n := auxCast gL.hmatchL.2.1 a₃
  obtain ⟨η₁, hη₁_rel, hη₁_supp⟩ := D.hSupp₁ b₁
  obtain ⟨η₂, hη₂_rel, hη₂_supp⟩ := D.hSupp₂ b₂
  obtain ⟨η₃, hη₃_rel, hη₃_supp⟩ := D.hSupp₃ b₃
  have hL₁_eq : gL.S₁₂.L₁ a₁ = D.C₁.L b₁ := cast_aux_L gL.S₁₂.L₁ D.C₁.L gL.hmatch₁₂.1 gL.hmatch₁₂.2.2.1 a₁
  have hL₂_eq : gL.S₁₂.L₂ a₂ = D.C₂.L b₂ := cast_aux_L gL.S₁₂.L₂ D.C₂.L gL.hmatch₁₂.2.1 gL.hmatch₁₂.2.2.2.1 a₂
  have hL₃_eq : gL.SL.L₂ a₃ = D.C₃.L b₃ := cast_aux_L gL.SL.L₂ D.C₃.L gL.hmatchL.2.1 gL.hmatchL.2.2.2.1 a₃
  have hL₁₂_eq : gL.SL.L₁ (auxCast gL.hmatchL.1.symm (gL.S₁₂.e (a₁, a₂))) = gL.S₁₂.L₃ (gL.S₁₂.e (a₁, a₂)) := by
    have := cast_aux_L gL.SL.L₁ gL.S₁₂.L₃ gL.hmatchL.1 gL.hmatchL.2.2.1 (auxCast gL.hmatchL.1.symm (gL.S₁₂.e (a₁, a₂)))
    have hinv : auxCast gL.hmatchL.1 (auxCast gL.hmatchL.1.symm (gL.S₁₂.e (a₁, a₂))) = gL.S₁₂.e (a₁, a₂) := by
      ext i; simp [auxCast]
    rwa [hinv] at this
  obtain ⟨η₁₂, hη₁₂_rel, hae₁₂⟩ := gL.S₁₂.Λ_glued a₁ a₂ η₁ η₂ (hL₁_eq.symm ▸ hη₁_rel) (hL₂_eq.symm ▸ hη₂_rel)
  have hae₁₂_clean : AEEqOnPlane η₁₂ (fun y => η₁ (y - !₂[0, L₁]) + η₂ (y - !₂[0, -L₁])) := by
    filter_upwards [hae₁₂] with y hy
    rw [hy, gL.hpre₁₂.1, floerCut_smul_shifted_eq (by linarith) hη₁_supp,
      floerCut_neg_smul_shifted_eq (by linarith) hη₂_supp]
  let η₁₂_c : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => η₁ (y - !₂[0, L₁]) + η₂ (y - !₂[0, -L₁])
  have hη₁₂_c_rel : gL.d₁₂.glued.tgt.rel (gL.S₁₂.L₃ (gL.S₁₂.e (a₁, a₂))) η₁₂_c :=
    targetModel_rel_of_ae gL.d₁₂.glued.tgt hη₁₂_rel hae₁₂_clean
  have hη₁₂_c_supp : ∀ y : PlaneCoord, L₁ + (D.R₀ : ℝ) ≤ |y 1| → η₁₂_c y = 0 := fun y hy => by
    have h1 : (D.R₀ : ℝ) ≤ |(y - !₂[0, L₁]) 1| := by
      have hc : (y - !₂[0, L₁]) 1 = y 1 - L₁ := by simp
      rw [hc]; have := abs_sub_abs_le_abs_sub (y 1) L₁
      have hL₁0 : 0 ≤ L₁ := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
      rw [abs_of_nonneg hL₁0] at this; linarith
    have h2 : (D.R₀ : ℝ) ≤ |(y - !₂[0, -L₁]) 1| := by
      have hc : (y - !₂[0, -L₁]) 1 = y 1 + L₁ := by simp
      rw [hc]; have := abs_sub_abs_le_abs_sub (y 1) (-L₁)
      have hL₁0 : 0 ≤ L₁ := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
      rw [abs_neg, abs_of_nonneg hL₁0, sub_neg_eq_add] at this; linarith
    simp [η₁₂_c, hη₁_supp _ h1, hη₂_supp _ h2]
  obtain ⟨η_L, hηL_rel, haeL⟩ := gL.SL.Λ_glued (auxCast gL.hmatchL.1.symm (gL.S₁₂.e (a₁, a₂))) a₃
    η₁₂_c η₃ (hL₁₂_eq.symm ▸ hη₁₂_c_rel) (hL₃_eq.symm ▸ hη₃_rel)
  have haeL_clean : AEEqOnPlane η_L (fun y =>
      η₁ (y - !₂[0, L₂ + L₁]) + η₂ (y - !₂[0, L₂ - L₁]) + η₃ (y - !₂[0, -L₂])) := by
    filter_upwards [haeL] with y hy
    rw [hy, gL.hpreL.1, floerCut_smul_shifted_eq (by linarith) hη₁₂_c_supp,
      floerCut_neg_smul_shifted_eq (by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]) hη₃_supp]
    dsimp only [η₁₂_c]
    have hs1 : y - !₂[0, L₂] - !₂[0, L₁] = y - !₂[0, L₂ + L₁] := by
      ext j; fin_cases j
      · simp
      · simp; ring
    have hs2 : y - !₂[0, L₂] - !₂[0, -L₁] = y - !₂[0, L₂ - L₁] := by
      ext j; fin_cases j
      · simp
      · simp; ring
    rw [hs1, hs2]
  obtain ⟨η_M, hηM_rel, haeM⟩ := S.M_rep 0 b₁ b₂ b₃ η₁ η₂ η₃ hη₁_rel hη₂_rel hη₃_rel
  have h0_c : tripleCenter L₁ L₂ L'₂ L'₁ (S.α 0).1 = (L₂ + L₁, L₂ - L₁, -L₂) := by
    rw [S.α_zero]; exact tripleCenter_zero L₁ L₂ L'₂ L'₁
  rw [h0_c] at haeM
  letI := S.family.normedYs 0; letI := S.family.spaceYs 0
  have hfam_L := S.family.exit_rep (gL.SL.L₃ (gL.SL.e (auxCast gL.hmatchL.1.symm (gL.S₁₂.e (a₁, a₂)), a₃))) η_L hηL_rel
  have haeML : AEEqOnPlane η_M η_L := by
    filter_upwards [haeM, haeL_clean] with y h1 h2
    exact h1.trans h2.symm
  have hfam_M := targetModel_rel_of_ae (S.family.tgt 0) hηM_rel haeML
  have hΨ_eq := isClassRealization_rel_injective (S.family.tgt 0).isRealization _ _ η_L hfam_M hfam_L
  exact (S.family.Ψ 0).injective hΨ_eq

private theorem segment_M_one {D : SmoothTripleData T p q r s k δ}
    {L₁ L₂ L'₂ L'₁ : ℝ}
    {hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁} {hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂}
    {hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂} {hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁}
    (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
    (S : TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ 0 1 gL.dL.glued gR.dR.glued)
    (a : Aux (gR.SR.n₁ + gR.SR.n₂)) :
    S.M 1 (gR.auxToStd a) = S.exit' (gR.SR.L₃ a) := by
  obtain ⟨⟨a₁, a₂₃_raw⟩, rfl⟩ := gR.SR.e.surjective a
  let a₂₃ : Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) := auxCast gR.hmatchR.2.1 a₂₃_raw
  obtain ⟨⟨a₂, a₃⟩, ha₂₃⟩ := gR.S₂₃.e.surjective a₂₃
  have ha₂₃_raw : a₂₃_raw = auxCast gR.hmatchR.2.1.symm (gR.S₂₃.e (a₂, a₃)) := by
    have h1 := congrArg (auxCast gR.hmatchR.2.1.symm) ha₂₃
    dsimp only [a₂₃] at h1
    have h2 : auxCast gR.hmatchR.2.1.symm (auxCast gR.hmatchR.2.1 a₂₃_raw) = a₂₃_raw := by
      ext i; simp [auxCast]
    rw [h2] at h1; exact h1.symm
  rw [ha₂₃_raw, right_aux_agree gR a₁ a₂ a₃]
  let b₁ : Aux D.C₁.n := auxCast gR.hmatchR.1 a₁
  let b₂ : Aux D.C₂.n := auxCast gR.hmatch₂₃.1 a₂
  let b₃ : Aux D.C₃.n := auxCast gR.hmatch₂₃.2.1 a₃
  obtain ⟨η₁, hη₁_rel, hη₁_supp⟩ := D.hSupp₁ b₁
  obtain ⟨η₂, hη₂_rel, hη₂_supp⟩ := D.hSupp₂ b₂
  obtain ⟨η₃, hη₃_rel, hη₃_supp⟩ := D.hSupp₃ b₃
  have hR₁_eq : gR.SR.L₁ a₁ = D.C₁.L b₁ := cast_aux_L gR.SR.L₁ D.C₁.L gR.hmatchR.1 gR.hmatchR.2.2.1 a₁
  have hR₂_eq : gR.S₂₃.L₁ a₂ = D.C₂.L b₂ := cast_aux_L gR.S₂₃.L₁ D.C₂.L gR.hmatch₂₃.1 gR.hmatch₂₃.2.2.1 a₂
  have hR₃_eq : gR.S₂₃.L₂ a₃ = D.C₃.L b₃ := cast_aux_L gR.S₂₃.L₂ D.C₃.L gR.hmatch₂₃.2.1 gR.hmatch₂₃.2.2.2.1 a₃
  have hR₂₃_eq : gR.SR.L₂ (auxCast gR.hmatchR.2.1.symm (gR.S₂₃.e (a₂, a₃))) = gR.S₂₃.L₃ (gR.S₂₃.e (a₂, a₃)) := by
    have := cast_aux_L gR.SR.L₂ gR.S₂₃.L₃ gR.hmatchR.2.1 gR.hmatchR.2.2.2.1 (auxCast gR.hmatchR.2.1.symm (gR.S₂₃.e (a₂, a₃)))
    have hinv : auxCast gR.hmatchR.2.1 (auxCast gR.hmatchR.2.1.symm (gR.S₂₃.e (a₂, a₃))) = gR.S₂₃.e (a₂, a₃) := by
      ext i; simp [auxCast]
    rwa [hinv] at this
  obtain ⟨η₂₃, hη₂₃_rel, hae₂₃⟩ := gR.S₂₃.Λ_glued a₂ a₃ η₂ η₃ (hR₂_eq.symm ▸ hη₂_rel) (hR₃_eq.symm ▸ hη₃_rel)
  have hae₂₃_clean : AEEqOnPlane η₂₃ (fun y => η₂ (y - !₂[0, L'₂]) + η₃ (y - !₂[0, -L'₂])) := by
    filter_upwards [hae₂₃] with y hy
    rw [hy, gR.hpre₂₃.1, floerCut_smul_shifted_eq (by linarith) hη₂_supp,
      floerCut_neg_smul_shifted_eq (by linarith) hη₃_supp]
  let η₂₃_c : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => η₂ (y - !₂[0, L'₂]) + η₃ (y - !₂[0, -L'₂])
  have hη₂₃_c_rel : gR.d₂₃.glued.tgt.rel (gR.S₂₃.L₃ (gR.S₂₃.e (a₂, a₃))) η₂₃_c :=
    targetModel_rel_of_ae gR.d₂₃.glued.tgt hη₂₃_rel hae₂₃_clean
  have hη₂₃_c_supp : ∀ y : PlaneCoord, L'₂ + (D.R₀ : ℝ) ≤ |y 1| → η₂₃_c y = 0 := fun y hy => by
    have h2 : (D.R₀ : ℝ) ≤ |(y - !₂[0, L'₂]) 1| := by
      have hc : (y - !₂[0, L'₂]) 1 = y 1 - L'₂ := by simp
      rw [hc]; have := abs_sub_abs_le_abs_sub (y 1) L'₂
      have hL20 : 0 ≤ L'₂ := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
      rw [abs_of_nonneg hL20] at this; linarith
    have h3 : (D.R₀ : ℝ) ≤ |(y - !₂[0, -L'₂]) 1| := by
      have hc : (y - !₂[0, -L'₂]) 1 = y 1 + L'₂ := by simp
      rw [hc]; have := abs_sub_abs_le_abs_sub (y 1) (-L'₂)
      have hL20 : 0 ≤ L'₂ := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
      rw [abs_neg, abs_of_nonneg hL20, sub_neg_eq_add] at this; linarith
    simp [η₂₃_c, hη₂_supp _ h2, hη₃_supp _ h3]
  obtain ⟨η_R, hηR_rel, haeR⟩ := gR.SR.Λ_glued a₁ (auxCast gR.hmatchR.2.1.symm (gR.S₂₃.e (a₂, a₃)))
    η₁ η₂₃_c (hR₁_eq.symm ▸ hη₁_rel) (hR₂₃_eq.symm ▸ hη₂₃_c_rel)
  have haeR_clean : AEEqOnPlane η_R (fun y =>
      η₁ (y - !₂[0, L'₁]) + η₂ (y - !₂[0, -L'₁ + L'₂]) + η₃ (y - !₂[0, -L'₁ - L'₂])) := by
    filter_upwards [haeR] with y hy
    rw [hy, gR.hpreR.1, floerCut_smul_shifted_eq (by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]) hη₁_supp,
      floerCut_neg_smul_shifted_eq (by linarith) hη₂₃_c_supp]
    dsimp only [η₂₃_c]
    have hs2 : y - !₂[0, -L'₁] - !₂[0, L'₂] = y - !₂[0, -L'₁ + L'₂] := by
      ext j; fin_cases j
      · simp
      · simp; ring
    have hs3 : y - !₂[0, -L'₁] - !₂[0, -L'₂] = y - !₂[0, -L'₁ - L'₂] := by
      ext j; fin_cases j
      · simp
      · simp; ring
    rw [hs2, hs3, add_assoc]
  obtain ⟨η_M, hηM_rel, haeM⟩ := S.M_rep 1 b₁ b₂ b₃ η₁ η₂ η₃ hη₁_rel hη₂_rel hη₃_rel
  have h1_c : tripleCenter L₁ L₂ L'₂ L'₁ (S.α 1).1 = (L'₁, -L'₁ + L'₂, -L'₁ - L'₂) := by
    rw [S.α_one]; exact tripleCenter_one L₁ L₂ L'₂ L'₁
  rw [h1_c] at haeM
  letI := S.family.normedYs 1; letI := S.family.spaceYs 1
  have hfam_R := S.family.exit_rep' (gR.SR.L₃ (gR.SR.e (a₁, auxCast gR.hmatchR.2.1.symm (gR.S₂₃.e (a₂, a₃))))) η_R hηR_rel
  have haeMR : AEEqOnPlane η_M η_R := by
    filter_upwards [haeM, haeR_clean] with y h1 h2
    exact h1.trans h2.symm
  have hfam_M := targetModel_rel_of_ae (S.family.tgt 1) hηM_rel haeMR
  have hΨ_eq := isClassRealization_rel_injective (S.family.tgt 1).isRealization _ _ η_R hfam_M hfam_R
  exact (S.family.Ψ 1).injective hΨ_eq

/-- Convert a global `TripleSegmentData` from `(0, gL.dL.glued)` to `(1, gR.dR.glued)` into
a `TripleGluingFamily`. -/
def TripleSegmentData.toTripleGluingFamily {D : SmoothTripleData T p q r s k δ}
    {L₁ L₂ L'₂ L'₁ : ℝ}
    {hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁} {hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂}
    {hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂} {hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁}
    (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
    (S : TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ 0 1 gL.dL.glued gR.dR.glued) :
    TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR where
  c := fun τ => tripleCenter L₁ L₂ L'₂ L'₁ (S.α τ).1
  continuous_c :=
    ((contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁).continuous.prod_mk
      ((contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous.prod_mk
        (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁).continuous)).comp
      (continuous_subtype_val.comp S.continuous_α)
  c_zero := by dsimp only; rw [S.α_zero]; exact tripleCenter_zero L₁ L₂ L'₂ L'₁
  c_one := by dsimp only; rw [S.α_one]; exact tripleCenter_one L₁ L₂ L'₂ L'₁
  c_gaps := fun τ => tripleCenter_gaps L₁ L₂ L'₂ L'₁ (S.α τ).1
  W := S.W
  Y := S.Y
  entry := S.entry
  exit := S.exit
  entry' := S.entry'
  exit' := S.exit'
  conj := S.conj
  conj' := S.conj'
  path := S.path
  family := S.family
  weight_const := S.weight_const
  stage_triple := fun τ => by
    rw [S.stage_path τ, S.stage_map τ]
    exact tripleStage_isTripleGluedPair D (tripleCenter L₁ L₂ L'₂ L'₁ (S.α τ).1)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (S.α τ).1)
  M := S.M
  continuous_M := S.continuous_M
  M_rep := S.M_rep
  M_zero := segment_M_zero gL gR S
  M_one := segment_M_one gL gR S
  G := S.G
  continuous_G := S.continuous_G
  G_aux := S.G_aux
  G_rep := S.G_rep
  inner := S.inner
  continuous_inner := S.continuous_inner
  inner_symm := S.inner_symm
  inner_nonneg := S.inner_nonneg
  inner_pos := S.inner_pos
  inner_l2 := S.inner_l2

end ToTripleGluingFamily

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

end
