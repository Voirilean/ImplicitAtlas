import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepCtrlSplit

/-!
# Exterior support match of glued stabilizations (`XT3_FA2_HOFER_GLUE_INDEP_TUBE_CTRL_L3`)

Proves `ImplicitAtlas.Full.EL.FloerTubeStabMatch` (Pardon §C.13.5):
for any matching pair `(m₁, m₂)` of modelled Floer data, tubes `A₁ A₂ : FloerTube q`,
compactly supported stabilizations `(C₁, C₂)`, and auxiliary inner product `I`,
for all sufficiently large neck lengths `L ≥ L₀` and any tube deformation family
`F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L`, any two stabilizations `S₁, S₂` matching
`(C₁, C₂, I)` have identical pushed-forward glued stabilizations:
`HEq (F.transport.exit.toLinearMap.comp S₁.L₃) (F.transport.exit'.toLinearMap.comp S₂.L₃)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.L3

open MeasureTheory Filter
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

private theorem targetModel_eq_of_ae {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : FloerTargetModel x Y)
    {w w' : Y} {η η' : FloerForms x.raw}
    (h : m.rel w η) (h' : m.rel w' η') (hae : AEEqOnPlane η η') : w = w' := by
  have hcar : η' ∈ m.choice.targetCarrier := m.isRealization.rep_mem w' η' h'
  exact m.rel_injective (m.ae_rep w η η' h hae hcar) h'

private theorem linearMap_heq_of_apply {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {m n : ℕ} (hmn : m = n) (f : Aux m →ₗ[ℝ] Y) (g : Aux n →ₗ[ℝ] Y)
    (h : ∀ (a : Aux m) (b : Aux n), HEq a b → f a = g b) : HEq f g := by
  subst hmn
  exact heq_of_eq (LinearMap.ext fun a => h a a HEq.rfl)

private theorem heq_linearMap_apply {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {m n : ℕ} (hmn : m = n) {f : Aux m →ₗ[ℝ] Y} {g : Aux n →ₗ[ℝ] Y} (hfg : HEq f g)
    {a : Aux m} {b : Aux n} (hab : HEq a b) : f a = g b := by
  subst hmn
  cases eq_of_heq hfg
  cases eq_of_heq hab
  rfl

private theorem rel_finset_sum {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : FloerTargetModel x Y)
    (h0 : m.rel 0 0)
    {ι : Type*} (s : Finset ι) (v : ι → Y) (η : ι → FloerForms x.raw)
    (h : ∀ i ∈ s, m.rel (v i) (η i)) :
    m.rel (∑ i ∈ s, v i) (fun y => ∑ i ∈ s, η i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfun : (fun y => ∑ i ∈ insert a s, η i y) =
        fun y => η a y + ∑ i ∈ s, η i y := by
      funext y
      exact Finset.sum_insert ha
    rw [hfun]
    exact m.isRealization.rel_add _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private def auxBasis {n : ℕ} (i : Fin n) : Aux n := fun j => if j = i then 1 else 0

private theorem aux_eq_sum_single {n : ℕ} (c : Aux n) :
    c = ∑ i : Fin n, c i • auxBasis i := by
  ext j
  simp [auxBasis, Finset.sum_apply]

private theorem compactStab_uniform_rep {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (C : FloerCompactStabilization m) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ c : Aux C.n,
      ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
        m.tgt.rel (C.L c) η ∧ ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0 := by
  choose ηb hηb_rel Rb hRb using fun i : Fin C.n => C.away (auxBasis i)
  have hrel0 : m.tgt.rel 0 0 := by
    obtain ⟨η0, hη0, _⟩ := C.away 0
    simpa using m.tgt.isRealization.rel_smul (0 : ℝ) _ _ hη0
  let R : ℝ := ∑ i : Fin C.n, max (Rb i) 0
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => le_max_right _ _
  refine ⟨R, hR0, fun c => ?_⟩
  refine ⟨fun y => ∑ i : Fin C.n, c i • ηb i y, ?_, ?_⟩
  · have hc : C.L c = ∑ i : Fin C.n, c i • C.L (auxBasis i) := by
      conv_lhs => rw [aux_eq_sum_single c]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.map_smul]
    rw [hc]
    exact rel_finset_sum m.tgt hrel0 Finset.univ
      (fun i => c i • C.L (auxBasis i))
      (fun i y => c i • ηb i y)
      (fun i _ => m.tgt.isRealization.rel_smul (c i) _ _ (hηb_rel i))
  · intro y hy
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : Rb i ≤ R := (le_max_left (Rb i) 0).trans
      (Finset.single_le_sum (fun j _ => le_max_right (Rb j) 0) (Finset.mem_univ i))
    rw [hRb i y (hle.trans hy), smul_zero]

private theorem addCases_parts_heq {n₁ n₂ n₁' n₂' : ℕ}
    (h₁ : n₁ = n₁') (h₂ : n₂ = n₂')
    {e : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂)}
    {e' : (Aux n₁' × Aux n₂') ≃ₗ[ℝ] Aux (n₁' + n₂')}
    (he : ∀ a₁ a₂ i, e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (he' : ∀ a₁ a₂ i, e'.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    {a : Aux (n₁ + n₂)} {b : Aux (n₁' + n₂')} (hab : HEq a b) :
    HEq (e.symm a).1 (e'.symm b).1 ∧ HEq (e.symm a).2 (e'.symm b).2 := by
  subst h₁ h₂
  cases eq_of_heq hab
  have heq : e.symm a = e'.symm a := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext i
    have h1 := he (e'.symm a).1 (e'.symm a).2 i
    have h2 := he' (e'.symm a).1 (e'.symm a).2 i
    change a i = e.toLinearMap (e'.symm a) i
    rw [h1, ← h2]
    exact (congrFun (e'.apply_symm_apply a) i).symm
  rw [heq]
  exact ⟨HEq.rfl, HEq.rfl⟩

theorem proved : FloerTubeStabMatch := by
  intro T p q r k δ m₁ m₂ _hm A₁ A₂ C₁ C₂ I
  obtain ⟨R₁, hR₁0, hC₁⟩ := compactStab_uniform_rep C₁
  obtain ⟨R₂, hR₂0, hC₂⟩ := compactStab_uniform_rep C₂
  refine ⟨R₁ + R₂ + 2, fun L hL F S₁ S₂ hM₁ hM₂ => ?_⟩
  rcases hM₁ with ⟨hn₁, hn₂, hL₁, hL₂, _⟩
  rcases hM₂ with ⟨hn₁', hn₂', hL₁', hL₂', _⟩
  have hns : S₁.n₁ + S₁.n₂ = S₂.n₁ + S₂.n₂ := by omega
  refine linearMap_heq_of_apply hns _ _ fun a b hab => ?_
  change F.transport.exit (S₁.L₃ a) = F.transport.exit' (S₂.L₃ b)
  obtain ⟨hp₁, hp₂⟩ := addCases_parts_heq (hn₁.trans hn₁'.symm) (hn₂.trans hn₂'.symm)
    S₁.e_apply S₂.e_apply hab
  let a₁ : Aux S₁.n₁ := (S₁.e.symm a).1
  let a₂ : Aux S₁.n₂ := (S₁.e.symm a).2
  let b₁ : Aux S₂.n₁ := (S₂.e.symm b).1
  let b₂ : Aux S₂.n₂ := (S₂.e.symm b).2
  let c₁ : Aux C₁.n := fun i => a₁ (i.cast hn₁.symm)
  let c₂ : Aux C₂.n := fun i => a₂ (i.cast hn₂.symm)
  have hac₁ : HEq a₁ c₁ := by
    have : ∀ {m n : ℕ} (h : m = n) (u : Aux m), HEq u (fun i : Fin n => u (i.cast h.symm)) := by
      intro m n h u; subst h; rfl
    exact this hn₁ a₁
  have hac₂ : HEq a₂ c₂ := by
    have : ∀ {m n : ℕ} (h : m = n) (u : Aux m), HEq u (fun i : Fin n => u (i.cast h.symm)) := by
      intro m n h u; subst h; rfl
    exact this hn₂ a₂
  have hbc₁ : HEq b₁ c₁ := hp₁.symm.trans hac₁
  have hbc₂ : HEq b₂ c₂ := hp₂.symm.trans hac₂
  have hS₁L₁ : S₁.L₁ a₁ = C₁.L c₁ := heq_linearMap_apply hn₁ hL₁ hac₁
  have hS₁L₂ : S₁.L₂ a₂ = C₂.L c₂ := heq_linearMap_apply hn₂ hL₂ hac₂
  have hS₂L₁ : S₂.L₁ b₁ = C₁.L c₁ := heq_linearMap_apply hn₁' hL₁' hbc₁
  have hS₂L₂ : S₂.L₂ b₂ = C₂.L c₂ := heq_linearMap_apply hn₂' hL₂' hbc₂
  obtain ⟨η₁, hη₁_rel, hη₁_supp⟩ := hC₁ c₁
  obtain ⟨η₂, hη₂_rel, hη₂_supp⟩ := hC₂ c₂
  obtain ⟨η₃₁, hη₃₁_rel, hη₃₁_ae⟩ :=
    S₁.Λ_glued a₁ a₂ η₁ η₂ (hS₁L₁.symm ▸ hη₁_rel) (hS₁L₂.symm ▸ hη₂_rel)
  obtain ⟨η₃₂, hη₃₂_rel, hη₃₂_ae⟩ :=
    S₂.Λ_glued b₁ b₂ η₁ η₂ (hS₂L₁.symm ▸ hη₁_rel) (hS₂L₂.symm ▸ hη₂_rel)
  have ha_eq : S₁.e.toLinearMap (a₁, a₂) = a := S₁.e.apply_symm_apply a
  have hb_eq : S₂.e.toLinearMap (b₁, b₂) = b := S₂.e.apply_symm_apply b
  rw [ha_eq] at hη₃₁_rel
  rw [hb_eq] at hη₃₂_rel
  have hshift₁ : F.d₁.shift = !₂[0, -L] := F.preglue₁.1
  have hshift₂ : F.d₂.shift = !₂[0, -L] := F.preglue₂.1
  rw [hshift₁] at hη₃₁_ae
  rw [hshift₂] at hη₃₂_ae
  letI := F.dataFam.normedYs 0
  letI := F.dataFam.spaceYs 0
  letI := F.dataFam.normedYs 1
  letI := F.dataFam.spaceYs 1
  have h0 : (F.dataFam.tgt 0).rel (F.dataFam.Ψ 0 (F.transport.exit (S₁.L₃ a))) η₃₁ :=
    F.dataFam.exit_rep (S₁.L₃ a) η₃₁ hη₃₁_rel
  have h1 : (F.dataFam.tgt 1).rel (F.dataFam.Ψ 1 (F.transport.exit (S₁.L₃ a)))
      (fun y => (F.dataFam.tgtTransport 1 y : T.E →L[ℝ] T.E).comp (η₃₁ y)) :=
    F.dataFam.tgt_rep 1 (F.transport.exit (S₁.L₃ a)) η₃₁ h0
  have h1' : (F.dataFam.tgt 1).rel (F.dataFam.Ψ 1 (F.transport.exit' (S₂.L₃ b))) η₃₂ :=
    F.dataFam.exit_rep' (S₂.L₃ b) η₃₂ hη₃₂_rel
  have hae : AEEqOnPlane
      (fun y => (F.dataFam.tgtTransport 1 y : T.E →L[ℝ] T.E).comp (η₃₁ y)) η₃₂ := by
    filter_upwards [hη₃₁_ae, hη₃₂_ae] with y hy₁ hy₂
    rw [hy₁, hy₂]
    by_cases hy : 1 ≤ |y 1|
    · rw [F.tgtTransport_outside 1 y hy]
      rfl
    · push_neg at hy
      have h1_zero : η₁ (y + !₂[0, -L]) = 0 := by
        refine hη₁_supp (y + !₂[0, -L]) ?_
        have hcoord : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
        rw [hcoord]
        have habs : y 1 ≤ |y 1| := le_abs_self (y 1)
        have hneg : y 1 - L ≤ -R₁ := by linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      have h2_zero : η₂ (y - !₂[0, -L]) = 0 := by
        refine hη₂_supp (y - !₂[0, -L]) ?_
        have hcoord : (y - !₂[0, -L]) 1 = y 1 + L := by simp [sub_eq_add_neg]
        rw [hcoord]
        have habs : -y 1 ≤ |y 1| := neg_le_abs (y 1)
        have hpos : R₂ ≤ y 1 + L := by linarith
        rw [abs_of_nonneg (by linarith)]
        exact hpos
      simp only [h1_zero, h2_zero, smul_zero, add_zero, ContinuousLinearMap.comp_zero]
  have hΨ : F.dataFam.Ψ 1 (F.transport.exit (S₁.L₃ a)) =
      F.dataFam.Ψ 1 (F.transport.exit' (S₂.L₃ b)) :=
    targetModel_eq_of_ae (F.dataFam.tgt 1) h1 h1' hae
  exact (F.dataFam.Ψ 1).injective hΨ

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.L3

end
