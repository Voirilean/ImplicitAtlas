import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps

/-!
# Coherence and invertibility of Floer–Hofer local orientation transport

Assembles:
1. `transportRev` and `rev_orientation`: every `FloerTransport m m'` admits a
   reversed transport `transportRev t : FloerTransport m' m` whose induced orientation isomorphism
   is `(t.orientation h).symm`.
2. `transportConcat` and `concat_orientation`: any composable transports
   `t₁ : FloerTransport m m'` and `t₂ : FloerTransport m' m''` compose to a transport
   `transportConcat t₁ t₂ : FloerTransport m m''` whose induced orientation isomorphism is
   `(t₁.orientation h).trans (t₂.orientation h)`.
3. `proved`: the target theorem for `XT3_FA2_HOFER_LOCAL_COH`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

section Helpers

private theorem pathTransport_cast (h : PathLifting) {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a a' b b' : Locus W Y} (p : Path a b) (ha : a = a') (hb : b = b') :
    pathTransport h (p.cast ha.symm hb.symm) =
      (orientCast (congrArg Subtype.val ha)).symm.trans
        ((pathTransport h p).trans (orientCast (congrArg Subtype.val hb))) := by
  subst ha
  subst hb
  have hp : p.cast rfl rfl = p := by
    ext t
    rfl
  rw [hp]
  ext v
  simp [orientCast]

private theorem conj_orient_eq_of_equiv_eq {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : W₁ →L[ℝ] Y₁} (hD : fredholmCondition D)
    {e₁ e₂ : W₁ ≃L[ℝ] W} {f₁ f₂ : Y₁ ≃L[ℝ] Y} (he : e₁ = e₂) (hf : f₁ = f₂)
    (c₁ : Conjugation D e₁ f₁) (c₂ : Conjugation D e₂ f₂) :
    (c₁.orientation D e₁ f₁ hD).trans
      (orientCast (by rw [he, hf] : conjugated D e₁ f₁ = conjugated D e₂ f₂)) =
      c₂.orientation D e₂ f₂ hD := by
  subst he
  subst hf
  simpa [orientCast] using conjugation_orientation_eq c₁ c₂ hD

private theorem orientCast_trans {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D₁ D₂ D₃ : W →L[ℝ] Y} (h₁₂ : D₁ = D₂) (h₂₃ : D₂ = D₃) :
    (orientCast h₁₂).trans (orientCast h₂₃) = orientCast (h₁₂.trans h₂₃) := by
  subst h₁₂
  subst h₂₃
  rfl

private theorem path_trans_val {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b c : Locus W Y} (p₁ : Path a b) (p₂ : Path b c) (t : unitInterval) :
    (p₁.trans p₂ t).val =
      if (t : ℝ) ≤ 1 / 2 then (p₁ (clampLeft t)).val else (p₂ (clampRight t)).val := by
  rw [Path.trans_apply]
  split_ifs with h
  · congr 2
    apply Subtype.ext
    change 2 * (t : ℝ) = min (2 * (t : ℝ)) 1
    exact (min_eq_left (by linarith)).symm
  · congr 2
    apply Subtype.ext
    change 2 * (t : ℝ) - 1 = max (2 * (t : ℝ) - 1) 0
    exact (max_eq_left (by linarith)).symm

end Helpers

section TransportOps

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Reversing a `FloerTransport` from `m` to `m'` produces a `FloerTransport` from `m'` to `m`. -/
def transportRev {m m' : FloerModelledDatum T p q k δ}
    (t : FloerTransport m m') : FloerTransport m' m where
  W := t.W
  Y := t.Y
  instW := t.instW
  instSW := t.instSW
  instY := t.instY
  instSY := t.instSY
  completeW := t.completeW
  completeY := t.completeY
  entry := t.entry'
  exit := t.exit'
  entry' := t.entry
  exit' := t.exit
  conj := t.conj'
  conj' := t.conj
  path := t.path.symm
  geometric := t.geometric.map fun F => FloerDataFamily.rev F

/-- Reversing a `FloerTransport` inverts its induced orientation isomorphism. -/
theorem rev_orientation (h : PathLifting) {m m' : FloerModelledDatum T p q k δ}
    (t : FloerTransport m m') :
    (transportRev t).orientation h = (t.orientation h).symm := by
  unfold FloerTransport.orientation transportRev
  dsimp only
  rw [pathTransport_symm]
  ext v
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]

private theorem concat_mid_locus {m m' m'' : FloerModelledDatum T p q k δ}
    (t₁ : FloerTransport m m') (t₂ : FloerTransport m' m'') :
    conjLocus (t₂.entry.symm.trans t₁.entry') (t₂.exit.symm.trans t₁.exit')
        ⟨conjugated m'.op t₂.entry t₂.exit, t₂.conj.fredholm⟩ =
      ⟨conjugated m'.op t₁.entry' t₁.exit', t₁.conj'.fredholm⟩ := by
  apply Subtype.ext
  have heW : t₂.entry.trans (t₂.entry.symm.trans t₁.entry') = t₁.entry' := by
    ext w
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
  have heY : t₂.exit.trans (t₂.exit.symm.trans t₁.exit') = t₁.exit' := by
    ext y
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
  change conjugated (conjugated m'.op t₂.entry t₂.exit)
      (t₂.entry.symm.trans t₁.entry') (t₂.exit.symm.trans t₁.exit') =
    conjugated m'.op t₁.entry' t₁.exit'
  rw [conjugated_trans, heW, heY]

private theorem concat_end_locus {m m' m'' : FloerModelledDatum T p q k δ}
    (t₁ : FloerTransport m m') (t₂ : FloerTransport m' m'') :
    conjLocus (t₂.entry.symm.trans t₁.entry') (t₂.exit.symm.trans t₁.exit')
        ⟨conjugated m''.op t₂.entry' t₂.exit', t₂.conj'.fredholm⟩ =
      ⟨conjugated m''.op (t₂.entry'.trans (t₂.entry.symm.trans t₁.entry'))
          (t₂.exit'.trans (t₂.exit.symm.trans t₁.exit')),
        (conjOfEquiv m''.op (t₂.entry'.trans (t₂.entry.symm.trans t₁.entry'))
          (t₂.exit'.trans (t₂.exit.symm.trans t₁.exit')) m''.fredholm).fredholm⟩ := by
  apply Subtype.ext
  exact conjugated_trans m''.op t₂.entry' t₂.exit'
    (t₂.entry.symm.trans t₁.entry') (t₂.exit.symm.trans t₁.exit')

/-- Composing two `FloerTransport`s `t₁` (from `m` to `m'`) and `t₂` (from `m'` to `m''`). -/
def transportConcat {m m' m'' : FloerModelledDatum T p q k δ}
    (t₁ : FloerTransport m m') (t₂ : FloerTransport m' m'') :
    FloerTransport m m'' where
  W := t₁.W
  Y := t₁.Y
  instW := t₁.instW
  instSW := t₁.instSW
  instY := t₁.instY
  instSY := t₁.instSY
  completeW := t₁.completeW
  completeY := t₁.completeY
  entry := t₁.entry
  exit := t₁.exit
  entry' := t₂.entry'.trans (t₂.entry.symm.trans t₁.entry')
  exit' := t₂.exit'.trans (t₂.exit.symm.trans t₁.exit')
  conj := t₁.conj
  conj' := conjOfEquiv m''.op (t₂.entry'.trans (t₂.entry.symm.trans t₁.entry'))
    (t₂.exit'.trans (t₂.exit.symm.trans t₁.exit')) m''.fredholm
  path := t₁.path.trans
    ((conjPath (t₂.entry.symm.trans t₁.entry') (t₂.exit.symm.trans t₁.exit') t₂.path).cast
      (concat_mid_locus t₁ t₂).symm (concat_end_locus t₁ t₂).symm)
  geometric := by
    obtain ⟨F₁⟩ := t₁.geometric
    obtain ⟨F₂⟩ := t₂.geometric
    have hpath_eq : (fun s : unitInterval =>
        (t₁.path.trans ((conjPath (t₂.entry.symm.trans t₁.entry')
          (t₂.exit.symm.trans t₁.exit') t₂.path).cast
            (concat_mid_locus t₁ t₂).symm (concat_end_locus t₁ t₂).symm) s).val) =
        fun s : unitInterval =>
          if (s : ℝ) ≤ 1 / 2 then (t₁.path (clampLeft s)).val
          else conjugated (t₂.path (clampRight s)).val
            (t₂.entry.symm.trans t₁.entry') (t₂.exit.symm.trans t₁.exit') := by
      funext s
      exact path_trans_val t₁.path _ s
    rw [hpath_eq]
    exact ⟨FloerDataFamily.concat F₁ F₂⟩

set_option maxHeartbeats 800000 in
/-- Composing two `FloerTransport`s composes their induced orientation isomorphisms. -/
theorem concat_orientation (h : PathLifting) {m m' m'' : FloerModelledDatum T p q k δ}
    (t₁ : FloerTransport m m') (t₂ : FloerTransport m' m'') :
    (transportConcat t₁ t₂).orientation h = (t₁.orientation h).trans (t₂.orientation h) := by
  let eW : t₂.W ≃L[ℝ] t₁.W := t₂.entry.symm.trans t₁.entry'
  let eY : t₂.Y ≃L[ℝ] t₁.Y := t₂.exit.symm.trans t₁.exit'
  let entry'' : m''.W ≃L[ℝ] t₁.W := t₂.entry'.trans eW
  let exit'' : m''.Y ≃L[ℝ] t₁.Y := t₂.exit'.trans eY
  let conj'' : Conjugation m''.op entry'' exit'' := conjOfEquiv m''.op entry'' exit'' m''.fredholm
  have heW : t₂.entry.trans eW = t₁.entry' := by
    ext w
    simp only [eW, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
  have heY : t₂.exit.trans eY = t₁.exit' := by
    ext y
    simp only [eY, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
  -- Relate intermediate conjugations at `m'`
  have hmid :
      ((t₂.conj.orientation m'.op t₂.entry t₂.exit m'.fredholm).trans
          ((conjOfEquiv (conjugated m'.op t₂.entry t₂.exit) eW eY t₂.conj.fredholm).orientation
            (conjugated m'.op t₂.entry t₂.exit) eW eY t₂.conj.fredholm)).trans
          (orientCast (congrArg Subtype.val (concat_mid_locus t₁ t₂))) =
        t₁.conj'.orientation m'.op t₁.entry' t₁.exit' m'.fredholm := by
    let c₁₂ := conjOfEquiv m'.op (t₂.entry.trans eW) (t₂.exit.trans eY) m'.fredholm
    have h1 := conjugation_orientation_trans m'.fredholm t₂.entry t₂.exit eW eY t₂.conj
      (conjOfEquiv (conjugated m'.op t₂.entry t₂.exit) eW eY t₂.conj.fredholm) c₁₂
    have h2 := conj_orient_eq_of_equiv_eq m'.fredholm heW heY c₁₂ t₁.conj'
    rw [← h2, ← h1]
    calc _ = ((t₂.conj.orientation m'.op t₂.entry t₂.exit m'.fredholm).trans
                ((conjOfEquiv (conjugated m'.op t₂.entry t₂.exit) eW eY t₂.conj.fredholm).orientation
                  (conjugated m'.op t₂.entry t₂.exit) eW eY t₂.conj.fredholm)).trans
                ((orientCast (conjugated_trans m'.op t₂.entry t₂.exit eW eY)).trans
                  (orientCast (by rw [heW, heY] :
                    conjugated m'.op (t₂.entry.trans eW) (t₂.exit.trans eY) =
                      conjugated m'.op t₁.entry' t₁.exit'))) := by
              rw [orientCast_trans]
      _ = _ := LinearEquiv.ext fun _ => rfl
  -- Relate final conjugations at `m''`
  have hend :
      ((t₂.conj'.orientation m''.op t₂.entry' t₂.exit' m''.fredholm).trans
          ((conjOfEquiv (conjugated m''.op t₂.entry' t₂.exit') eW eY t₂.conj'.fredholm).orientation
            (conjugated m''.op t₂.entry' t₂.exit') eW eY t₂.conj'.fredholm)).trans
          (orientCast (congrArg Subtype.val (concat_end_locus t₁ t₂))) =
        conj''.orientation m''.op entry'' exit'' m''.fredholm :=
    conjugation_orientation_trans m''.fredholm t₂.entry' t₂.exit' eW eY t₂.conj'
      (conjOfEquiv (conjugated m''.op t₂.entry' t₂.exit') eW eY t₂.conj'.fredholm) conj''
  -- Expand `pathTransport h (transportConcat t₁ t₂).path`
  have hpt1 := pathTransport_trans h t₁.path
    ((conjPath eW eY t₂.path).cast
      (concat_mid_locus t₁ t₂).symm (concat_end_locus t₁ t₂).symm)
  have hpt2 := pathTransport_cast h (conjPath eW eY t₂.path)
    (concat_mid_locus t₁ t₂) (concat_end_locus t₁ t₂)
  have hpt3 := pathTransport_conjPath h eW eY t₂.path
  have hpt : pathTransport h (transportConcat t₁ t₂).path =
      (pathTransport h t₁.path).trans
        ((orientCast (congrArg Subtype.val (concat_mid_locus t₁ t₂))).symm.trans
          ((((conjOfEquiv (conjugated m'.op t₂.entry t₂.exit) eW eY t₂.conj.fredholm).orientation
              (conjugated m'.op t₂.entry t₂.exit) eW eY t₂.conj.fredholm).symm.trans
            ((pathTransport h t₂.path).trans
              ((conjOfEquiv (conjugated m''.op t₂.entry' t₂.exit') eW eY t₂.conj'.fredholm).orientation
                (conjugated m''.op t₂.entry' t₂.exit') eW eY t₂.conj'.fredholm))).trans
            (orientCast (congrArg Subtype.val (concat_end_locus t₁ t₂))))) := by
    refine hpt1.trans (congrArg ((pathTransport h t₁.path).trans ·) ?_)
    refine hpt2.trans (congrArg
      ((orientCast (congrArg Subtype.val (concat_mid_locus t₁ t₂))).symm.trans ·) ?_)
    exact congrArg (·.trans (orientCast (congrArg Subtype.val (concat_end_locus t₁ t₂)))) hpt3
  have hpt_apply : ∀ x,
      pathTransport h (transportConcat t₁ t₂).path x =
        (orientCast (congrArg Subtype.val (concat_end_locus t₁ t₂)))
          (((conjOfEquiv (conjugated m''.op t₂.entry' t₂.exit') eW eY t₂.conj'.fredholm).orientation
              (conjugated m''.op t₂.entry' t₂.exit') eW eY t₂.conj'.fredholm)
            ((pathTransport h t₂.path)
              (((conjOfEquiv (conjugated m'.op t₂.entry t₂.exit) eW eY t₂.conj.fredholm).orientation
                  (conjugated m'.op t₂.entry t₂.exit) eW eY t₂.conj.fredholm).symm
                ((orientCast (congrArg Subtype.val (concat_mid_locus t₁ t₂))).symm
                  ((pathTransport h t₁.path) x))))) := fun x => by
    simpa only [LinearEquiv.trans_apply] using LinearEquiv.congr_fun hpt x
  have hmid_symm : ∀ x,
      (t₁.conj'.orientation m'.op t₁.entry' t₁.exit' m'.fredholm).symm x =
        (t₂.conj.orientation m'.op t₂.entry t₂.exit m'.fredholm).symm
          (((conjOfEquiv (conjugated m'.op t₂.entry t₂.exit) eW eY t₂.conj.fredholm).orientation
              (conjugated m'.op t₂.entry t₂.exit) eW eY t₂.conj.fredholm).symm
            ((orientCast (congrArg Subtype.val (concat_mid_locus t₁ t₂))).symm x)) := fun x => by
    simpa only [LinearEquiv.symm_trans_apply] using
      LinearEquiv.congr_fun (congrArg LinearEquiv.symm hmid.symm) x
  have hend_symm : ∀ x,
      (conj''.orientation m''.op entry'' exit'' m''.fredholm).symm x =
        (t₂.conj'.orientation m''.op t₂.entry' t₂.exit' m''.fredholm).symm
          (((conjOfEquiv (conjugated m''.op t₂.entry' t₂.exit') eW eY t₂.conj'.fredholm).orientation
              (conjugated m''.op t₂.entry' t₂.exit') eW eY t₂.conj'.fredholm).symm
            ((orientCast (congrArg Subtype.val (concat_end_locus t₁ t₂))).symm x)) := fun x => by
    simpa only [LinearEquiv.symm_trans_apply] using
      LinearEquiv.congr_fun (congrArg LinearEquiv.symm hend.symm) x
  unfold FloerTransport.orientation
  apply LinearEquiv.ext
  intro v
  simp only [LinearEquiv.trans_apply]
  change (conj''.orientation m''.op entry'' exit'' m''.fredholm).symm
      (pathTransport h (transportConcat t₁ t₂).path
        (t₁.conj.orientation m.op t₁.entry t₁.exit m.fredholm v)) = _
  rw [hpt_apply, hend_symm, hmid_symm]
  simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

end TransportOps

/-- Target theorem for `XT3_FA2_HOFER_LOCAL_COH`: coherence and invertibility of
Floer–Hofer local orientation transport. -/
theorem proved :
    (∀ h : FamilyDet.PathLifting, FloerOrientationCoherent h) ∧
      (∀ (h : FamilyDet.PathLifting) (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
        (m m' : FloerModelledDatum T p q k δ) (t : FloerTransport m m'),
        ∃ t' : FloerTransport m' m, t'.orientation h = (t.orientation h).symm) :=
  ⟨fun h _ _ _ _ _ _ _ _ t₁ t₂ => ⟨transportConcat t₁ t₂, concat_orientation h t₁ t₂⟩,
   fun h _ _ _ _ _ _ _ t => ⟨transportRev t, rev_orientation h t⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
end
