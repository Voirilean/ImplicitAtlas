import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.PathHomotopy

/-!
# Balanced dyadic concatenation of constant-weight `FloerTransport`s

Assembles `pow2 n` constant-weight `FloerTransport`s realizing adjacent dyadic segments of a
continuous stage path `γ : unitInterval → FloerStage T p q k δ R` into a single `FloerTransport`
realizing `γ` with exact parameterization `s ↦ γ s` and orientation equal to `seqOrient0` of the
segment orientations.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence

private theorem transportConcat_path_val {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₂ m₃ : FloerModelledDatum T p q k δ}
    (t₁ : FloerTransport m₁ m₂) (t₂ : FloerTransport m₂ m₃) (s : unitInterval) :
    ((transportConcat t₁ t₂).path s).val =
      if (s : ℝ) ≤ 1 / 2 then (t₁.path (clampLeft s)).val
      else conjugated (t₂.path (clampRight s)).val
        (t₂.entry.symm.trans t₁.entry') (t₂.exit.symm.trans t₁.exit') := by
  change (t₁.path.trans _ s).val = _
  rw [Path.trans_apply]
  split_ifs with h
  · congr 2
    apply Subtype.ext
    change 2 * (s : ℝ) = min (2 * (s : ℝ)) 1
    exact (min_eq_left (by linarith)).symm
  · change conjugated (t₂.path ⟨2 * (s : ℝ) - 1, _⟩).val _ _ =
      conjugated (t₂.path (clampRight s)).val _ _
    congr 3
    apply Subtype.ext
    change 2 * (s : ℝ) - 1 = max (2 * (s : ℝ) - 1) 0
    exact (max_eq_left (by linarith)).symm

private theorem eq_rec_stage_view {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ₁ δ₂ : ℝ} {R : ℕ} (h : δ₁ = δ₂) (st : FloerStage T p q k δ₁ R) :
    (h ▸ st : FloerStage T p q k δ₂ R).view = st.view := by
  subst h; rfl

/-- Concatenating two constant-weight `FloerTransport`s realizing `γ₁` and `γ₂` yields a
constant-weight `FloerTransport` realizing the piecewise-half concatenation of `γ₁` and `γ₂`. -/
theorem transportConcat_realizes {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {m₁ m₂ m₃ : FloerModelledDatum T p q k δ}
    {t₁ : FloerTransport m₁ m₂} {t₂ : FloerTransport m₂ m₃}
    {γ₁ γ₂ γ : unitInterval → FloerStage T p q k δ R}
    (h₁ : FloerTransportRealizesStagePath t₁ γ₁)
    (h₂ : FloerTransportRealizesStagePath t₂ γ₂)
    (hγ : ∀ s : unitInterval,
      ((s : ℝ) ≤ 1 / 2 → (γ₁ (clampLeft s)).path = (γ s).path ∧ (γ₁ (clampLeft s)).map = (γ s).map) ∧
      (¬ (s : ℝ) ≤ 1 / 2 → (γ₂ (clampRight s)).path = (γ s).path ∧ (γ₂ (clampRight s)).map = (γ s).map)) :
    FloerTransportRealizesStagePath (transportConcat t₁ t₂) γ := by
  obtain ⟨F₁, hw₁, hs₁⟩ := h₁
  obtain ⟨F₂, hw₂, hs₂⟩ := h₂
  let Fc := FloerDataFamily.concat F₁ F₂
  let F : FloerDataFamily m₁ m₃ (transportConcat t₁ t₂).W (transportConcat t₁ t₂).Y
      (transportConcat t₁ t₂).entry (transportConcat t₁ t₂).exit
      (transportConcat t₁ t₂).entry' (transportConcat t₁ t₂).exit'
      (fun s => ((transportConcat t₁ t₂).path s).val) :=
    { Fc with
      path_eq := fun s => (transportConcat_path_val t₁ t₂ s).trans (Fc.path_eq s) }
  refine ⟨F, ?_, ?_⟩
  · intro s
    change (if (s : ℝ) ≤ 1 / 2 then F₁.weight (clampLeft s) else F₂.weight (clampRight s)) = δ
    split_ifs
    · exact hw₁ (clampLeft s)
    · exact hw₂ (clampRight s)
  · intro s
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · have hview : (F.stage s).view = (F₁.stage (clampLeft s)).view := by
        change (Fc.stage s).view = _
        dsimp only [Fc, FloerDataFamily.concat]
        simp only [hs, ↓reduceDIte]
        exact eq_rec_stage_view _ (FloerStage.enlarge (le_max_left F₁.R F₂.R) (F₁.stage (clampLeft s)))
      have hp : (F.stage s).path = (F₁.stage (clampLeft s)).path := congrArg Prod.fst hview
      have hm : (F.stage s).map = (F₁.stage (clampLeft s)).map := congrArg Prod.snd hview
      exact ⟨hp.trans ((hs₁ (clampLeft s)).1.trans ((hγ s).1 hs).1),
        hm.trans ((hs₁ (clampLeft s)).2.trans ((hγ s).1 hs).2)⟩
    · have hview : (F.stage s).view = (F₂.stage (clampRight s)).view := by
        change (Fc.stage s).view = _
        dsimp only [Fc, FloerDataFamily.concat]
        simp only [hs, ↓reduceDIte]
        exact eq_rec_stage_view _ (FloerStage.enlarge (le_max_right F₁.R F₂.R) (F₂.stage (clampRight s)))
      have hp : (F.stage s).path = (F₂.stage (clampRight s)).path := congrArg Prod.fst hview
      have hm : (F.stage s).map = (F₂.stage (clampRight s)).map := congrArg Prod.snd hview
      exact ⟨hp.trans ((hs₂ (clampRight s)).1.trans ((hγ s).2 hs).1),
        hm.trans ((hs₂ (clampRight s)).2.trans ((hγ s).2 hs).2)⟩

private def castTransportRight {T : FloerTarget} {p q : FloerEnd T} {k₀ : ℕ} {δ : ℝ}
    {mv : ℕ → FloerModelledDatum T p q k₀ δ} {a b c : ℕ} (hbc : b = c)
    (t : FloerTransport (mv a) (mv b)) : FloerTransport (mv a) (mv c) :=
  hbc ▸ t

private theorem castTransportRight_realizes {T : FloerTarget} {p q : FloerEnd T} {k₀ : ℕ}
    {δ : ℝ} {R : ℕ} {mv : ℕ → FloerModelledDatum T p q k₀ δ} {a b c : ℕ} (hbc : b = c)
    (t : FloerTransport (mv a) (mv b)) {γ : unitInterval → FloerStage T p q k₀ δ R}
    (ht : FloerTransportRealizesStagePath t γ) :
    FloerTransportRealizesStagePath (castTransportRight hbc t) γ := by
  subst hbc
  exact ht

private theorem castTransportRight_orientation {T : FloerTarget} {p q : FloerEnd T} {k₀ : ℕ}
    {δ : ℝ} (h : PathLifting) {mv : ℕ → FloerModelledDatum T p q k₀ δ} {a b c : ℕ} (hbc : b = c)
    (t : FloerTransport (mv a) (mv b)) :
    (castTransportRight hbc t).orientation h =
      (t.orientation h).trans (idxEquiv (fun j => (mv j).orientation) hbc) := by
  subst hbc
  ext x; rfl

private theorem segPt_dyadic_left {n a d : ℕ} (h : a + (d + d) ≤ pow2 n)
    {s : unitInterval} (hs : (s : ℝ) ≤ 1 / 2) :
    segPt (gridPt n a) (gridPt n (a + d)) (clampLeft s) =
      segPt (gridPt n a) (gridPt n (a + (d + d))) s := by
  apply Subtype.ext
  have ha : (gridPt n a : ℝ) = (a : ℝ) / (pow2 n : ℝ) := gridPt_val (by omega)
  have hm : (gridPt n (a + d) : ℝ) = ((a + d : ℕ) : ℝ) / (pow2 n : ℝ) := gridPt_val (by omega)
  have hb : (gridPt n (a + (d + d)) : ℝ) = ((a + (d + d) : ℕ) : ℝ) / (pow2 n : ℝ) := gridPt_val h
  have hcl : (clampLeft s : ℝ) = 2 * (s : ℝ) := min_eq_left (by linarith)
  change (1 - (clampLeft s : ℝ)) * (gridPt n a : ℝ) + (clampLeft s : ℝ) * (gridPt n (a + d) : ℝ) =
    (1 - (s : ℝ)) * (gridPt n a : ℝ) + (s : ℝ) * (gridPt n (a + (d + d)) : ℝ)
  rw [hcl, ha, hm, hb]
  push_cast
  ring

private theorem segPt_dyadic_right {n a d : ℕ} (h : a + (d + d) ≤ pow2 n)
    {s : unitInterval} (hs : ¬ (s : ℝ) ≤ 1 / 2) :
    segPt (gridPt n (a + d)) (gridPt n (a + (d + d))) (clampRight s) =
      segPt (gridPt n a) (gridPt n (a + (d + d))) s := by
  apply Subtype.ext
  have ha : (gridPt n a : ℝ) = (a : ℝ) / (pow2 n : ℝ) := gridPt_val (by omega)
  have hm : (gridPt n (a + d) : ℝ) = ((a + d : ℕ) : ℝ) / (pow2 n : ℝ) := gridPt_val (by omega)
  have hb : (gridPt n (a + (d + d)) : ℝ) = ((a + (d + d) : ℕ) : ℝ) / (pow2 n : ℝ) := gridPt_val h
  have hcr : (clampRight s : ℝ) = 2 * (s : ℝ) - 1 := max_eq_left (by linarith)
  change (1 - (clampRight s : ℝ)) * (gridPt n (a + d) : ℝ) +
      (clampRight s : ℝ) * (gridPt n (a + (d + d)) : ℝ) =
    (1 - (s : ℝ)) * (gridPt n a : ℝ) + (s : ℝ) * (gridPt n (a + (d + d)) : ℝ)
  rw [hcr, ha, hm, hb]
  push_cast
  ring

/-- Balanced binary concatenation of `pow2 r` consecutive dyadic edge transports on grid level `n`. -/
theorem dyadicConcat_aux {T : FloerTarget} {p q : FloerEnd T} {k₀ : ℕ} {δ : ℝ} {R : ℕ}
    (h : PathLifting) (n : ℕ) (γ : unitInterval → FloerStage T p q k₀ δ R)
    (mv : ℕ → FloerModelledDatum T p q k₀ δ)
    (edge : ∀ j, j < pow2 n → FloerTransport (mv j) (mv (j + 1)))
    (hedge : ∀ j (hj : j < pow2 n),
      FloerTransportRealizesStagePath (edge j hj)
        (fun τ => γ (segPt (gridPt n j) (gridPt n (j + 1)) τ))) :
    ∀ (r a : ℕ) (hbound : a + pow2 r ≤ pow2 n),
      ∃ t : FloerTransport (mv a) (mv (a + pow2 r)),
        FloerTransportRealizesStagePath t
          (fun τ => γ (segPt (gridPt n a) (gridPt n (a + pow2 r)) τ)) ∧
        t.orientation h = seqOrient (fun j => (mv j).orientation) a (pow2 r)
          (fun j _ hlt => (edge j (lt_of_lt_of_le hlt hbound)).orientation h) := by
  intro r
  induction r with
  | zero =>
    intro a hbound
    have ha : a < pow2 n := hbound
    refine ⟨edge a ha, hedge a ha, ?_⟩
    exact (seqOrient_one (fun j => (mv j).orientation) a
      (fun j _ hlt => (edge j (lt_of_lt_of_le hlt hbound)).orientation h)).symm
  | succ r ih =>
    intro a hbound
    have hL : a + pow2 r ≤ pow2 n := by
      change a + (pow2 r + pow2 r) ≤ pow2 n at hbound
      omega
    have hR : (a + pow2 r) + pow2 r ≤ pow2 n := by
      change a + (pow2 r + pow2 r) ≤ pow2 n at hbound
      omega
    obtain ⟨tL, htL_real, htL_ori⟩ := ih a hL
    obtain ⟨tR', htR'_real, htR'_ori⟩ := ih (a + pow2 r) hR
    have hidx : (a + pow2 r) + pow2 r = a + pow2 (r + 1) :=
      Nat.add_assoc a (pow2 r) (pow2 r)
    let O : ℕ → Type := fun j => (mv j).orientation
    let tR : FloerTransport (mv (a + pow2 r)) (mv (a + pow2 (r + 1))) :=
      castTransportRight hidx tR'
    have htR_real : FloerTransportRealizesStagePath tR
        (fun τ => γ (segPt (gridPt n (a + pow2 r)) (gridPt n (a + pow2 (r + 1))) τ)) := by
      have hreal_rw : FloerTransportRealizesStagePath tR'
          (fun τ => γ (segPt (gridPt n (a + pow2 r)) (gridPt n (a + pow2 (r + 1))) τ)) := by
        simpa only [hidx] using htR'_real
      exact castTransportRight_realizes hidx tR' hreal_rw
    have htR_ori : tR.orientation h = (tR'.orientation h).trans (idxEquiv O hidx) :=
      castTransportRight_orientation h hidx tR'
    refine ⟨transportConcat tL tR, ?_, ?_⟩
    · refine transportConcat_realizes htL_real htR_real fun s => ⟨?_, ?_⟩
      · intro hs
        dsimp only [pow2]
        rw [segPt_dyadic_left hbound hs]
        exact ⟨rfl, rfl⟩
      · intro hs
        dsimp only [pow2]
        rw [segPt_dyadic_right hbound hs]
        exact ⟨rfl, rfl⟩
    · rw [concat_orientation, htL_ori, htR_ori, htR'_ori]
      have hadd := seqOrient_add O a (pow2 r) (pow2 r)
        (fun j _ hlt => (edge j (lt_of_lt_of_le hlt hbound)).orientation h)
      calc
        (seqOrient O a (pow2 r) _).trans
            ((seqOrient O (a + pow2 r) (pow2 r) _).trans (idxEquiv O hidx))
            = ((seqOrient O a (pow2 r) _).trans
                (seqOrient O (a + pow2 r) (pow2 r) _)).trans (idxEquiv O hidx) := by ext x; rfl
        _ = ((seqOrient O a (pow2 r + pow2 r) _).trans
                (idxEquiv O (Nat.add_assoc a (pow2 r) (pow2 r)).symm)).trans (idxEquiv O hidx) := by
              rw [hadd]
        _ = (seqOrient O a (pow2 r + pow2 r) _).trans
              ((idxEquiv O (Nat.add_assoc a (pow2 r) (pow2 r)).symm).trans (idxEquiv O hidx)) := by
              ext x; rfl
        _ = seqOrient O a (pow2 (r + 1)) _ := by
              rw [idxEquiv_trans]
              ext x; rfl

/-- Full `[0, 1]` dyadic concatenation realizing `γ : unitInterval → FloerStage T p q k₀ δ R`. -/
theorem dyadicConcat {T : FloerTarget} {p q : FloerEnd T} {k₀ : ℕ} {δ : ℝ} {R : ℕ}
    (h : PathLifting) (n : ℕ) (γ : unitInterval → FloerStage T p q k₀ δ R)
    (mv : ℕ → FloerModelledDatum T p q k₀ δ)
    (edge : ∀ j, j < pow2 n → FloerTransport (mv j) (mv (j + 1)))
    (hedge : ∀ j (hj : j < pow2 n),
      FloerTransportRealizesStagePath (edge j hj)
        (fun τ => γ (segPt (gridPt n j) (gridPt n (j + 1)) τ))) :
    ∃ t : FloerTransport (mv 0) (mv (pow2 n)),
      FloerTransportRealizesStagePath t γ ∧
      t.orientation h = seqOrient0 (fun j => (mv j).orientation) (pow2 n)
        (fun j hlt => (edge j hlt).orientation h) := by
  obtain ⟨t', hreal', hori'⟩ := dyadicConcat_aux h n γ mv edge hedge n 0 (by simp)
  have hzero : 0 + pow2 n = pow2 n := Nat.zero_add (pow2 n)
  let O : ℕ → Type := fun j => (mv j).orientation
  let t : FloerTransport (mv 0) (mv (pow2 n)) := castTransportRight hzero t'
  have hseg : ∀ τ : unitInterval, segPt (gridPt n 0) (gridPt n (0 + pow2 n)) τ = τ := by
    intro τ
    rw [gridPt_zero, hzero, gridPt_last]
    apply Subtype.ext
    change (1 - (τ : ℝ)) * (0 : ℝ) + (τ : ℝ) * (1 : ℝ) = (τ : ℝ)
    ring
  have hreal'' : FloerTransportRealizesStagePath t' γ := by
    obtain ⟨F, hw, hs⟩ := hreal'
    refine ⟨F, hw, fun τ => ?_⟩
    simpa only [hseg τ] using hs τ
  have hreal : FloerTransportRealizesStagePath t γ :=
    castTransportRight_realizes hzero t' hreal''
  have hori : t.orientation h = seqOrient0 O (pow2 n) (fun j hlt => (edge j hlt).orientation h) := by
    have ht_eq : t.orientation h = (t'.orientation h).trans (idxEquiv O hzero) :=
      castTransportRight_orientation h hzero t'
    rw [ht_eq, hori', seqOrient_zero_eq O (pow2 n) (fun j hlt => (edge j hlt).orientation h)]
    calc
      ((seqOrient0 O (pow2 n) _).trans (idxEquiv O hzero.symm)).trans (idxEquiv O hzero)
          = (seqOrient0 O (pow2 n) _).trans ((idxEquiv O hzero.symm).trans (idxEquiv O hzero)) := by
            ext x; rfl
      _ = seqOrient0 O (pow2 n) _ := by
            rw [idxEquiv_trans]
            ext x; rfl
  exact ⟨t, hreal, hori⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
end
