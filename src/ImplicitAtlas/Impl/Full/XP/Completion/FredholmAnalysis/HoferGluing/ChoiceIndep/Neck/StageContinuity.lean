import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.EL.FloerCompactify
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.ShiftL2
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Gluing
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.General
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.Jets

/-!
# Continuity of pregluing Floer stages in the neck length `L`

For a fixed matching pair `(m₁, m₂)` and tube `A : FloerTube q`, any family `d : Icc Lmin Lmax →
FloerGluingDiagram m₁ m₂` of pregluing diagrams (`(d L).IsPregluing A L.1`) with
`max (m₁.R : ℝ) (m₂.R : ℝ) + 2 ≤ Lmin` defines a continuous curve
`L ↦ preglueStage d hd L : FloerStage T p r k δ (preglueRadius m₁ m₂ Lmax)`
for `FloerStage.standard T p r k δ (preglueRadius m₁ m₂ Lmax)`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
  (enorm_le_sum_cover comp_enorm_tendsto)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
  (compositionGeneralBound)
open scoped ENNReal ContDiff Manifold

section PreglueStage

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

/-- A uniform path-constancy radius valid for every pregluing diagram with neck length
`L ∈ [Lmin, Lmax]`. -/
def preglueRadius (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (Lmax : ℝ) : ℕ :=
  max m₁.R m₂.R + ⌈max Lmax 0⌉₊ + 2

private theorem glued_path_ends {A : FloerTube q} {L : ℝ}
    {d : FloerGluingDiagram m₁ m₂} (hd : d.IsPregluing A L) :
    d.glued.stage.path.minus = m₂.stage.path.minus ∧
      d.glued.stage.path.plus = m₁.stage.path.plus := by
  have hL_nn : 0 ≤ L := by linarith [hd.2.1, Nat.cast_nonneg (α := ℝ) m₁.R]
  let S : ℕ := max d.glued.R (max m₁.R m₂.R + ⌈L⌉₊ + 2)
  have hS_d : (d.glued.R : ℝ) ≤ S := Nat.cast_le.2 (le_max_left _ _)
  have hS_m : max (m₁.R : ℝ) (m₂.R : ℝ) + L + 2 ≤ S := by
    have h1 : (max m₁.R m₂.R + ⌈L⌉₊ + 2 : ℕ) ≤ S := le_max_right _ _
    have h2 : ((max m₁.R m₂.R + ⌈L⌉₊ + 2 : ℕ) : ℝ) ≤ S := Nat.cast_le.2 h1
    push_cast at h2
    linarith [Nat.le_ceil L]
  constructor
  · have h1 := (d.glued.stage.left (-(S : ℝ)) (neg_le_neg hS_d)).2
    have h2 := (hd.2.2.2.2.1 (-(S : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) S])).2
    have h3 := (m₂.stage.left (-(S : ℝ) + L) (by
      have hm2 : (m₂.R : ℝ) ≤ max (m₁.R : ℝ) (m₂.R : ℝ) := le_max_right _ _
      linarith)).2
    rw [← h1, h2, h3]
  · have h1 := (d.glued.stage.right (S : ℝ) hS_d).2
    have h2 := (hd.2.2.2.1 (S : ℝ) (Nat.cast_nonneg S)).2
    have h3 := (m₁.stage.right ((S : ℝ) - L) (by
      have hm1 : (m₁.R : ℝ) ≤ max (m₁.R : ℝ) (m₂.R : ℝ) := le_max_left _ _
      linarith)).2
    rw [← h1, h2, h3]

/-- Package `(d L).glued.stage` at the uniform radius `preglueRadius m₁ m₂ Lmax`. -/
def preglueStage {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L : Set.Icc Lmin Lmax) : FloerStage T p r k δ (preglueRadius m₁ m₂ Lmax) where
  path := (d L).glued.stage.path
  small := (d L).glued.stage.small
  map := (d L).glued.stage.map
  weighted := (d L).glued.stage.weighted
  left := fun s hs => by
    have hR : max (m₁.R : ℝ) (m₂.R : ℝ) + max Lmax 0 + 2 ≤ (preglueRadius m₁ m₂ Lmax : ℝ) := by
      unfold preglueRadius; push_cast; linarith [Nat.le_ceil (max Lmax 0)]
    have hs0 : s ≤ 0 := by
      have : 0 ≤ (preglueRadius m₁ m₂ Lmax : ℝ) := Nat.cast_nonneg _
      linarith
    have hpre := (hd L).2.2.2.2.1 s hs0
    have hm2_le : (m₂.R : ℝ) ≤ max (m₁.R : ℝ) (m₂.R : ℝ) := le_max_right _ _
    have hL_le : L.1 ≤ max Lmax 0 := L.2.2.trans (le_max_left _ _)
    have hm2 := m₂.stage.left (s + L.1) (by linarith)
    rw [hpre.1, hpre.2, hm2.1, hm2.2, (glued_path_ends (hd L)).1]
    exact ⟨rfl, rfl⟩
  right := fun s hs => by
    have hR : max (m₁.R : ℝ) (m₂.R : ℝ) + max Lmax 0 + 2 ≤ (preglueRadius m₁ m₂ Lmax : ℝ) := by
      unfold preglueRadius; push_cast; linarith [Nat.le_ceil (max Lmax 0)]
    have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg _) hs
    have hpre := (hd L).2.2.2.1 s hs0
    have hm1_le : (m₁.R : ℝ) ≤ max (m₁.R : ℝ) (m₂.R : ℝ) := le_max_left _ _
    have hL_le : L.1 ≤ max Lmax 0 := L.2.2.trans (le_max_left _ _)
    have hm1 := m₁.stage.right (s - L.1) (by linarith)
    rw [hpre.1, hpre.2, hm1.1, hm1.2, (glued_path_ends (hd L)).2]
    exact ⟨rfl, rfl⟩

/-! ### Part 1: Compact-open `C^∞` continuity for `FloerBasic.h` and `FloerBasic.j` -/

private theorem iteratedFDeriv_snd_eq' {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {I₀ : Set ℝ} (hI₀ : IsOpen I₀) {W : Set A} (hWo : IsOpen W)
    {F : ℝ × A → B} (hF : ContDiffOn ℝ ∞ F (I₀ ×ˢ W)) (j : ℕ) {t : ℝ} (ht : t ∈ I₀)
    {y : A} (hy : y ∈ W) :
    iteratedFDeriv ℝ j (fun x => F (t, x)) y =
      (iteratedFDeriv ℝ j F (t, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ A) := by
  induction j generalizing y with
  | zero => ext v; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    have h1 : ∀ᶠ x in 𝓝 y, iteratedFDeriv ℝ j (fun z => F (t, z)) x =
        (iteratedFDeriv ℝ j F (t, x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ A) := by
      filter_upwards [hWo.mem_nhds hy] with x hx
      exact ih hx
    have hF_at : ContDiffAt ℝ ∞ F (t, y) := hF.contDiffAt ((hI₀.prod hWo).mem_nhds ⟨ht, hy⟩)
    have hIF_at : DifferentiableAt ℝ (iteratedFDeriv ℝ j F) (t, y) :=
      ((hF_at.iteratedFDeriv_right (m := 1) (i := j)
        (by exact_mod_cast (le_top : (1 : ℕ∞) + j ≤ ⊤))).differentiableAt le_rfl)
    have hpair : HasFDerivAt (fun x : A => (t, x)) (ContinuousLinearMap.inr ℝ ℝ A) y :=
      (hasFDerivAt_const t y).prod (hasFDerivAt_id y)
    let hL : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × A) B →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin j => A) B :=
      ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin j => ContinuousLinearMap.inr ℝ ℝ A)
    have hfd : fderiv ℝ (fun x => iteratedFDeriv ℝ j (fun z => F (t, z)) x) y =
        hL.comp ((fderiv ℝ (iteratedFDeriv ℝ j F) (t, y)).comp
          (ContinuousLinearMap.inr ℝ ℝ A)) := by
      rw [Filter.EventuallyEq.fderiv_eq h1]
      exact (hL.hasFDerivAt.comp y (hIF_at.hasFDerivAt.comp y hpair)).fderiv
    ext m
    rw [iteratedFDeriv_succ_apply_left, hfd]
    simp [hL, iteratedFDeriv_succ_apply_left, ContinuousLinearMap.comp_apply]
    rfl

private theorem continuousOn_iteratedFDeriv_of_open' {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : A → B} {W : Set A} (hWo : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j F) W := fun x hx =>
  ((hF.contDiffAt (hWo.mem_nhds hx)).iteratedFDeriv_right (m := 0) (i := j)
    (by exact_mod_cast (le_top : (0 : ℕ∞) + j ≤ ⊤))).continuousAt.continuousWithinAt

private theorem isOpen_compact_iteratedFDeriv_lt_Icc {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {Lmin Lmax : ℝ} {I₀ : Set ℝ} (hI₀ : IsOpen I₀) (hIcc : Set.Icc Lmin Lmax ⊆ I₀)
    {W : Set A} (hWo : IsOpen W)
    {F : ℝ × A → B} (hF : ContDiffOn ℝ ∞ F (I₀ ×ˢ W))
    {j : ℕ} {g : A → ContinuousMultilinearMap ℝ (fun _ : Fin j => A) B}
    (hg : ContinuousOn g W)
    {K : Set A} (hKc : IsCompact K) (hKW : K ⊆ W) {ε : ℝ} :
    IsOpen {t : Set.Icc Lmin Lmax |
      ∀ y ∈ K, ‖iteratedFDeriv ℝ j (fun x => F (t.1, x)) y - g y‖ < ε} := by
  have hIF_cont : ContinuousOn (iteratedFDeriv ℝ j F) (I₀ ×ˢ W) :=
    continuousOn_iteratedFDeriv_of_open' (hI₀.prod hWo) hF j
  let hL : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × A) B →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j => A) B :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j => ContinuousLinearMap.inr ℝ ℝ A)
  have hG_cont : ContinuousOn (fun z : ℝ × A => ‖hL (iteratedFDeriv ℝ j F z) - g z.2‖)
      (I₀ ×ˢ W) :=
    continuous_norm.comp_continuousOn
      ((hL.continuous.comp_continuousOn hIF_cont).sub
        (hg.comp continuous_snd.continuousOn fun _ hz => hz.2))
  rw [isOpen_iff_mem_nhds]
  intro t₀ ht₀
  have ht₀I : t₀.1 ∈ I₀ := hIcc t₀.2
  have hev : ∀ᶠ t in 𝓝 t₀.1, ∀ y ∈ K, ‖hL (iteratedFDeriv ℝ j F (t, y)) - g y‖ < ε := by
    refine hKc.eventually_forall_of_forall_eventually fun y hy => ?_
    have hyW : y ∈ W := hKW hy
    have hcont_at : ContinuousAt (fun z : ℝ × A => ‖hL (iteratedFDeriv ℝ j F z) - g z.2‖)
        (t₀.1, y) :=
      hG_cont.continuousAt ((hI₀.prod hWo).mem_nhds ⟨ht₀I, hyW⟩)
    have hlt : ‖hL (iteratedFDeriv ℝ j F (t₀.1, y)) - g y‖ < ε := by
      have h1 := ht₀ y hy
      rwa [iteratedFDeriv_snd_eq' hI₀ hWo hF j ht₀I hyW] at h1
    exact hcont_at.eventually (Iio_mem_nhds hlt)
  have hev' : ∀ᶠ t : Set.Icc Lmin Lmax in 𝓝 t₀,
      ∀ y ∈ K, ‖hL (iteratedFDeriv ℝ j F (t.1, y)) - g y‖ < ε :=
    continuous_subtype_val.continuousAt.eventually hev
  filter_upwards [hev'] with t ht y hy
  rw [iteratedFDeriv_snd_eq' hI₀ hWo hF j (hIcc t.2) (hKW hy)]
  exact ht y hy

private theorem contDiffOn_hCoord' {p' q' : FloerEnd T} (P : FloerCylinderPath T p' q') (x : T.M) :
    ContDiffOn ℝ ∞ (P.hCoord x) (univ ×ˢ (extChartAt T.I x).target) :=
  FloerLinearization.Continuity.Operator.CoreEst.path_hCoord_smooth P x

private theorem contDiffOn_jCoord' {p' q' : FloerEnd T} (P : FloerCylinderPath T p' q')
    (x : T.M) (v : T.E) :
    ContDiffOn ℝ ∞ (P.jCoord x v) (univ ×ˢ (extChartAt T.I x).target) :=
  FloerLinearization.Continuity.Operator.CoreEst.path_jCoord_smooth P x v

private theorem isOpen_preimage_h {A : FloerTube q} {Lmin Lmax : ℝ}
    (hLmin : max (m₁.R : ℝ) (m₂.R : ℝ) + 2 ≤ Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (a : FloerCylinderPath T p r) (x : T.M) (j : ℕ)
    (K : Set ((ℝ × ℝ) × T.E)) (hKc : IsCompact K)
    (hKv : ∀ z ∈ K, z.2 ∈ (extChartAt T.I x).target) (ε : ℝ) :
    IsOpen {L : Set.Icc Lmin Lmax | ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j ((d L).glued.stage.path.hCoord x) y -
        iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε} := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  set I₀ : Set ℝ := Set.Ioi (max (m₁.R : ℝ) (m₂.R : ℝ) + 1)
  have hI₀ : IsOpen I₀ := isOpen_Ioi
  have hIcc : Set.Icc Lmin Lmax ⊆ I₀ := fun L hL => by
    change max (m₁.R : ℝ) (m₂.R : ℝ) + 1 < L; linarith [hL.1]
  set W : Set ((ℝ × ℝ) × T.E) := univ ×ˢ (extChartAt T.I x).target
  have hWo : IsOpen W := isOpen_univ.prod (isOpen_extChartAt_target x)
  have hKW : K ⊆ W := fun z hz => ⟨mem_univ _, hKv z hz⟩
  let F : ℝ × ((ℝ × ℝ) × T.E) → ℝ := fun z =>
    if 0 ≤ z.2.1.2 then m₁.stage.path.hCoord x ((z.2.1.1, z.2.1.2 - z.1), z.2.2)
    else m₂.stage.path.hCoord x ((z.2.1.1, z.2.1.2 + z.1), z.2.2)
  have hF_eq : ∀ (L : Set.Icc Lmin Lmax) (y : (ℝ × ℝ) × T.E),
      F (L.1, y) = (d L).glued.stage.path.hCoord x y := by
    intro L ⟨⟨t, s⟩, v⟩
    simp only [F, FloerCylinderPath.hCoord]
    split_ifs with hs
    · rw [((hd L).2.2.2.1 s hs).1]
    · rw [((hd L).2.2.2.2.1 s (le_of_not_ge hs)).1]
  have hF : ContDiffOn ℝ ∞ F (I₀ ×ˢ W) := by
    intro z₀ hz₀
    rcases z₀ with ⟨L₀, ⟨⟨t₀, s₀⟩, v₀⟩⟩
    have hL₀ : max (m₁.R : ℝ) (m₂.R : ℝ) + 1 < L₀ := hz₀.1
    have hv₀ : v₀ ∈ (extChartAt T.I x).target := hz₀.2.2
    have hm1_le : (m₁.R : ℝ) ≤ max (m₁.R : ℝ) (m₂.R : ℝ) := le_max_left _ _
    have hm2_le : (m₂.R : ℝ) ≤ max (m₁.R : ℝ) (m₂.R : ℝ) := le_max_right _ _
    by_cases hs_pos : 0 < s₀
    · have hev : F =ᶠ[𝓝 (L₀, ((t₀, s₀), v₀))]
          fun z => m₁.stage.path.hCoord x ((z.2.1.1, z.2.1.2 - z.1), z.2.2) := by
        have hopen : IsOpen {z : ℝ × ((ℝ × ℝ) × T.E) | 0 < z.2.1.2} :=
          isOpen_lt continuous_const (continuous_snd.comp (continuous_fst.comp continuous_snd))
        filter_upwards [hopen.mem_nhds hs_pos] with z hz
        simp only [F, if_pos (le_of_lt hz)]
      have harg : ContDiffAt ℝ ∞
          (fun z : ℝ × ((ℝ × ℝ) × T.E) => ((z.2.1.1, z.2.1.2 - z.1), z.2.2))
          (L₀, ((t₀, s₀), v₀)) :=
        (((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prod
          ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).sub contDiff_fst)).prod
          (contDiff_snd.comp contDiff_snd)).contDiffAt
      exact (((contDiffOn_hCoord' m₁.stage.path x).contDiffAt
        (hWo.mem_nhds ⟨mem_univ _, hv₀⟩)).comp _ harg |>.congr_of_eventuallyEq hev).contDiffWithinAt
    · by_cases hs_neg : s₀ < 0
      · have hev : F =ᶠ[𝓝 (L₀, ((t₀, s₀), v₀))]
            fun z => m₂.stage.path.hCoord x ((z.2.1.1, z.2.1.2 + z.1), z.2.2) := by
          have hopen : IsOpen {z : ℝ × ((ℝ × ℝ) × T.E) | z.2.1.2 < 0} :=
            isOpen_lt (continuous_snd.comp (continuous_fst.comp continuous_snd)) continuous_const
          filter_upwards [hopen.mem_nhds hs_neg] with z hz
          simp only [F, if_neg (not_le_of_gt hz)]
        have harg : ContDiffAt ℝ ∞
            (fun z : ℝ × ((ℝ × ℝ) × T.E) => ((z.2.1.1, z.2.1.2 + z.1), z.2.2))
            (L₀, ((t₀, s₀), v₀)) :=
          (((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prod
            ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).add contDiff_fst)).prod
            (contDiff_snd.comp contDiff_snd)).contDiffAt
        exact (((contDiffOn_hCoord' m₂.stage.path x).contDiffAt
          (hWo.mem_nhds ⟨mem_univ _, hv₀⟩)).comp _ harg |>.congr_of_eventuallyEq hev).contDiffWithinAt
      · have hs0 : s₀ = 0 := le_antisymm (not_lt.1 hs_pos) (not_lt.1 hs_neg)
        have hopen : IsOpen {z : ℝ × ((ℝ × ℝ) × T.E) |
            max (m₁.R : ℝ) (m₂.R : ℝ) + 1 < z.1 ∧ |z.2.1.2| < 1 / 2} :=
          (isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt (continuous_abs.comp (continuous_snd.comp (continuous_fst.comp continuous_snd)))
              continuous_const)
        have hmem : (L₀, ((t₀, s₀), v₀)) ∈
            {z : ℝ × ((ℝ × ℝ) × T.E) | max (m₁.R : ℝ) (m₂.R : ℝ) + 1 < z.1 ∧ |z.2.1.2| < 1 / 2} := by
          refine ⟨hL₀, ?_⟩; rw [hs0, abs_zero]; norm_num
        have hev : F =ᶠ[𝓝 (L₀, ((t₀, s₀), v₀))]
            fun z => m₁.stage.path.hCoord x ((z.2.1.1, z.2.1.2 - z.1), z.2.2) := by
          filter_upwards [hopen.mem_nhds hmem] with z hz
          simp only [F, FloerCylinderPath.hCoord]
          split_ifs with hs
          · rfl
          · have h1 := (m₁.stage.left (z.2.1.2 - z.1) (by linarith [hz.1, (abs_lt.1 hz.2).2])).1
            have h2 := (m₂.stage.right (z.2.1.2 + z.1) (by linarith [hz.1, (abs_lt.1 hz.2).1])).1
            rw [h1, h2]
        have harg : ContDiffAt ℝ ∞
            (fun z : ℝ × ((ℝ × ℝ) × T.E) => ((z.2.1.1, z.2.1.2 - z.1), z.2.2))
            (L₀, ((t₀, s₀), v₀)) :=
          (((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prod
            ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).sub contDiff_fst)).prod
            (contDiff_snd.comp contDiff_snd)).contDiffAt
        exact (((contDiffOn_hCoord' m₁.stage.path x).contDiffAt
          (hWo.mem_nhds ⟨mem_univ _, hv₀⟩)).comp _ harg |>.congr_of_eventuallyEq hev).contDiffWithinAt
  have hg : ContinuousOn (iteratedFDeriv ℝ j (a.hCoord x)) W :=
    continuousOn_iteratedFDeriv_of_open' hWo (contDiffOn_hCoord' a x) j
  have hopen := isOpen_compact_iteratedFDeriv_lt_Icc hI₀ hIcc hWo hF hg hKc hKW (ε := ε)
  convert hopen using 1
  ext L
  refine forall₂_congr fun y _ => ?_
  have hfun : (fun z => F (L.1, z)) = (d L).glued.stage.path.hCoord x := funext (hF_eq L)
  rw [hfun]

private theorem isOpen_preimage_j {A : FloerTube q} {Lmin Lmax : ℝ}
    (hm : m₁.stage.path.matches m₂.stage.path)
    (hLmin : max (m₁.R : ℝ) (m₂.R : ℝ) + 2 ≤ Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (a : FloerCylinderPath T p r) (x : T.M) (v : T.E) (j : ℕ)
    (K : Set (ℝ × T.E)) (hKc : IsCompact K)
    (hKv : ∀ z ∈ K, z.2 ∈ (extChartAt T.I x).target) (ε : ℝ) :
    IsOpen {L : Set.Icc Lmin Lmax | ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j ((d L).glued.stage.path.jCoord x v) y -
        iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε} := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  set I₀ : Set ℝ := Set.Ioi (max (m₁.R : ℝ) (m₂.R : ℝ) + 1)
  have hI₀ : IsOpen I₀ := isOpen_Ioi
  have hIcc : Set.Icc Lmin Lmax ⊆ I₀ := fun L hL => by
    change max (m₁.R : ℝ) (m₂.R : ℝ) + 1 < L; linarith [hL.1]
  set W : Set (ℝ × T.E) := univ ×ˢ (extChartAt T.I x).target
  have hWo : IsOpen W := isOpen_univ.prod (isOpen_extChartAt_target x)
  have hKW : K ⊆ W := fun z hz => ⟨mem_univ _, hKv z hz⟩
  let F : ℝ × (ℝ × T.E) → T.E := fun z =>
    if 0 ≤ z.2.1 then m₁.stage.path.jCoord x v (z.2.1 - z.1, z.2.2)
    else m₂.stage.path.jCoord x v (z.2.1 + z.1, z.2.2)
  have hF_eq : ∀ (L : Set.Icc Lmin Lmax) (y : ℝ × T.E),
      F (L.1, y) = (d L).glued.stage.path.jCoord x v y := by
    intro L ⟨s, w⟩
    simp only [F, FloerCylinderPath.jCoord]
    split_ifs with hs
    · rw [((hd L).2.2.2.1 s hs).2]
    · rw [((hd L).2.2.2.2.1 s (le_of_not_ge hs)).2]
  have hF : ContDiffOn ℝ ∞ F (I₀ ×ˢ W) := by
    intro z₀ hz₀
    rcases z₀ with ⟨L₀, ⟨s₀, w₀⟩⟩
    have hL₀ : max (m₁.R : ℝ) (m₂.R : ℝ) + 1 < L₀ := hz₀.1
    have hw₀ : w₀ ∈ (extChartAt T.I x).target := hz₀.2.2
    have hm1_le : (m₁.R : ℝ) ≤ max (m₁.R : ℝ) (m₂.R : ℝ) := le_max_left _ _
    have hm2_le : (m₂.R : ℝ) ≤ max (m₁.R : ℝ) (m₂.R : ℝ) := le_max_right _ _
    by_cases hs_pos : 0 < s₀
    · have hev : F =ᶠ[𝓝 (L₀, (s₀, w₀))]
          fun z => m₁.stage.path.jCoord x v (z.2.1 - z.1, z.2.2) := by
        have hopen : IsOpen {z : ℝ × (ℝ × T.E) | 0 < z.2.1} :=
          isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
        filter_upwards [hopen.mem_nhds hs_pos] with z hz
        simp only [F, if_pos (le_of_lt hz)]
      have harg : ContDiffAt ℝ ∞
          (fun z : ℝ × (ℝ × T.E) => (z.2.1 - z.1, z.2.2)) (L₀, (s₀, w₀)) :=
        (((contDiff_fst.comp contDiff_snd).sub contDiff_fst).prod
          (contDiff_snd.comp contDiff_snd)).contDiffAt
      exact (((contDiffOn_jCoord' m₁.stage.path x v).contDiffAt
        (hWo.mem_nhds ⟨mem_univ _, hw₀⟩)).comp _ harg |>.congr_of_eventuallyEq hev).contDiffWithinAt
    · by_cases hs_neg : s₀ < 0
      · have hev : F =ᶠ[𝓝 (L₀, (s₀, w₀))]
            fun z => m₂.stage.path.jCoord x v (z.2.1 + z.1, z.2.2) := by
          have hopen : IsOpen {z : ℝ × (ℝ × T.E) | z.2.1 < 0} :=
            isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
          filter_upwards [hopen.mem_nhds hs_neg] with z hz
          simp only [F, if_neg (not_le_of_gt hz)]
        have harg : ContDiffAt ℝ ∞
            (fun z : ℝ × (ℝ × T.E) => (z.2.1 + z.1, z.2.2)) (L₀, (s₀, w₀)) :=
          (((contDiff_fst.comp contDiff_snd).add contDiff_fst).prod
            (contDiff_snd.comp contDiff_snd)).contDiffAt
        exact (((contDiffOn_jCoord' m₂.stage.path x v).contDiffAt
          (hWo.mem_nhds ⟨mem_univ _, hw₀⟩)).comp _ harg |>.congr_of_eventuallyEq hev).contDiffWithinAt
      · have hs0 : s₀ = 0 := le_antisymm (not_lt.1 hs_pos) (not_lt.1 hs_neg)
        have hopen : IsOpen {z : ℝ × (ℝ × T.E) |
            max (m₁.R : ℝ) (m₂.R : ℝ) + 1 < z.1 ∧ |z.2.1| < 1 / 2} :=
          (isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_const)
        have hmem : (L₀, (s₀, w₀)) ∈
            {z : ℝ × (ℝ × T.E) | max (m₁.R : ℝ) (m₂.R : ℝ) + 1 < z.1 ∧ |z.2.1| < 1 / 2} := by
          refine ⟨hL₀, ?_⟩; rw [hs0, abs_zero]; norm_num
        have hev : F =ᶠ[𝓝 (L₀, (s₀, w₀))]
            fun z => m₁.stage.path.jCoord x v (z.2.1 - z.1, z.2.2) := by
          filter_upwards [hopen.mem_nhds hmem] with z hz
          simp only [F, FloerCylinderPath.jCoord]
          split_ifs with hs
          · rfl
          · have h1 := (m₁.stage.left (z.2.1 - z.1) (by linarith [hz.1, (abs_lt.1 hz.2).2])).2
            have h2 := (m₂.stage.right (z.2.1 + z.1) (by linarith [hz.1, (abs_lt.1 hz.2).1])).2
            rw [h1, h2, hm]
        have harg : ContDiffAt ℝ ∞
            (fun z : ℝ × (ℝ × T.E) => (z.2.1 - z.1, z.2.2)) (L₀, (s₀, w₀)) :=
          (((contDiff_fst.comp contDiff_snd).sub contDiff_fst).prod
            (contDiff_snd.comp contDiff_snd)).contDiffAt
        exact (((contDiffOn_jCoord' m₁.stage.path x v).contDiffAt
          (hWo.mem_nhds ⟨mem_univ _, hw₀⟩)).comp _ harg |>.congr_of_eventuallyEq hev).contDiffWithinAt
  have hg : ContinuousOn (iteratedFDeriv ℝ j (a.jCoord x v)) W :=
    continuousOn_iteratedFDeriv_of_open' hWo (contDiffOn_jCoord' a x v) j
  have hopen := isOpen_compact_iteratedFDeriv_lt_Icc hI₀ hIcc hWo hF hg hKc hKW (ε := ε)
  convert hopen using 1
  ext L
  refine forall₂_congr fun y _ => ?_
  have hfun : (fun z => F (L.1, z)) = (d L).glued.stage.path.jCoord x v := funext (hF_eq L)
  rw [hfun]

/-! ### Part 2: Weighted tail continuity for `FloerBasic.tail` -/

private theorem restrict_endPeriod_le_endStrip'' (N : ℝ) :
    volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
  rw [Measure.le_iff']
  intro s
  have hsub : s ∩ endPeriod N ⊆ (s ∩ endStrip N) ∪ {y : PlaneCoord | y 1 = N} := by
    rintro y ⟨hys, _, _, hle⟩
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · exact Or.inl ⟨hys, hlt'⟩
    · exact Or.inr heq'.symm
  have hnull : volume {y : PlaneCoord | y 1 = N} = 0 := by
    let S : Submodule ℝ PlaneCoord :=
      LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
    have hSne : S ≠ ⊤ := fun htop => by
      have hmem : planeDir 1 ∈ S := by rw [htop]; trivial
      have h1 : (planeDir 1 : PlaneCoord) 1 = 0 := hmem
      simp [planeDir] at h1
    have heq : {y : PlaneCoord | y 1 = N} =
        (fun y : PlaneCoord => y + -(N • planeDir 1)) ⁻¹' (S : Set PlaneCoord) := by
      ext y; change y 1 = N ↔ (y + -(N • planeDir 1)) 1 = 0
      have h1 : (y + -(N • planeDir 1) : PlaneCoord) 1 = y 1 - N := by
        simp [planeDir, sub_eq_add_neg]
      rw [h1, sub_eq_zero]
    rw [heq, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume S hSne
  have hSo : MeasurableSet (endStrip N) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet
  rw [Measure.restrict_apply' (measurableSet_endPeriod' N), Measure.restrict_apply' hSo]
  calc volume (s ∩ endPeriod N)
      ≤ volume ((s ∩ endStrip N) ∪ {y : PlaneCoord | y 1 = N}) := measure_mono hsub
    _ ≤ volume (s ∩ endStrip N) + volume {y : PlaneCoord | y 1 = N} := measure_union_le _ _
    _ = volume (s ∩ endStrip N) := by rw [hnull, add_zero]

private theorem floerTailBound_add_lt {n k : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : FloerTailBound k δ N f (ENNReal.ofReal (a ^ 2)))
    (hg : FloerTailBound k δ N g (ENNReal.ofReal (b ^ 2))) :
    FloerTailBound k δ N (fun y => f y + g y) (ENNReal.ofReal ((a + b) ^ 2)) := by
  obtain ⟨Gf, hGf, hltf⟩ := hf
  obtain ⟨Gg, hGg, hltg⟩ := hg
  have hO : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hword_add : ∀ (w : List PlaneCoord) {u₁ v₁ u₂ v₂ : PlaneCoord → ℝ},
      chartWeakDerivWord (endStrip N) w u₁ v₁ → chartWeakDerivWord (endStrip N) w u₂ v₂ →
      chartWeakDerivWord (endStrip N) w (fun y => u₁ y + u₂ y) (fun y => v₁ y + v₂ y) := by
    intro w
    induction w with
    | nil =>
      intro u₁ v₁ u₂ v₂ h1 h2
      filter_upwards [h1, h2] with y hy1 hy2; simp [hy1, hy2]
    | cons v w ih =>
      intro u₁ v₁ u₂ v₂ ⟨m₁, hw₁, hv₁⟩ ⟨m₂, hw₂, hv₂⟩
      have hneg : chartWeakDeriv (endStrip N) v (fun y => -m₂ y) (fun y => -v₂ y) := by
        refine ⟨hv₂.1.neg, hv₂.2.1.neg, fun φ hφ => ?_⟩
        have hL : (∫ y in endStrip N, (-m₂ y) * fderiv ℝ φ y v) =
            -(∫ y in endStrip N, m₂ y * fderiv ℝ φ y v) := by
          rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
        have hR : (∫ y in endStrip N, (-v₂ y) * φ y) = -(∫ y in endStrip N, v₂ y * φ y) := by
          rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
        rw [hL, hR, hv₂.2.2 φ hφ]
      have hsub := chartWeakDeriv_sub' hO v hv₁ hneg
      have hm_eq : (fun y => m₁ y - -m₂ y) = fun y => m₁ y + m₂ y := funext fun y => sub_neg_eq_add _ _
      have hv_eq : (fun y => v₁ y - -v₂ y) = fun y => v₁ y + v₂ y := funext fun y => sub_neg_eq_add _ _
      rw [hm_eq, hv_eq] at hsub
      exact ⟨fun y => m₁ y + m₂ y, ih hw₁ hw₂, hsub⟩
  refine ⟨fun i ab y => Gf i ab y + Gg i ab y, fun i ab hab => ?_, ?_⟩
  · refine ⟨hword_add _ (hGf i ab hab).1 (hGg i ab hab).1, fun y => ?_,
      (hGf i ab hab).2.2.add (hGg i ab hab).2.2⟩
    change Gf i ab (y + planeDir 0) + Gg i ab (y + planeDir 0) = Gf i ab y + Gg i ab y
    rw [(hGf i ab hab).2.1, (hGg i ab hab).2.1]
  · set c₁ : ℝ := 1 + b / a
    set c₂ : ℝ := 1 + a / b
    have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
    have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
    have hpw : ∀ i ab y,
        ENNReal.ofReal ((Gf i ab y + Gg i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
          ENNReal.ofReal c₁ * ENNReal.ofReal ((Gf i ab y) ^ 2 * Real.exp (2 * δ * y 1)) +
          ENNReal.ofReal c₂ * ENNReal.ofReal ((Gg i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      intro i ab y
      rw [← ENNReal.ofReal_mul hc₁.le, ← ENNReal.ofReal_mul hc₂.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcs : (Gf i ab y + Gg i ab y) ^ 2 ≤ c₁ * (Gf i ab y) ^ 2 + c₂ * (Gg i ab y) ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt (b / a) * Gf i ab y - Real.sqrt (a / b) * Gg i ab y) ^ 2 :=
          sq_nonneg _
        have hmul : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
          rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ ha.ne', div_self hb.ne',
            Real.sqrt_one]
        have ha' := Real.sq_sqrt (show 0 ≤ b / a by positivity)
        have hb' := Real.sq_sqrt (show 0 ≤ a / b by positivity)
        have h1 : (Real.sqrt (b / a) * Gf i ab y - Real.sqrt (a / b) * Gg i ab y) ^ 2 =
            (b / a) * (Gf i ab y) ^ 2 - 2 * Gf i ab y * Gg i ab y + (a / b) * (Gg i ab y) ^ 2 := by
          calc (Real.sqrt (b / a) * Gf i ab y - Real.sqrt (a / b) * Gg i ab y) ^ 2
              = (Real.sqrt (b / a)) ^ 2 * (Gf i ab y) ^ 2 -
                2 * (Real.sqrt (b / a) * Real.sqrt (a / b)) * Gf i ab y * Gg i ab y +
                (Real.sqrt (a / b)) ^ 2 * (Gg i ab y) ^ 2 := by ring
            _ = (b / a) * (Gf i ab y) ^ 2 - 2 * Gf i ab y * Gg i ab y +
                (a / b) * (Gg i ab y) ^ 2 := by rw [ha', hb', hmul]; ring
        dsimp [c₁, c₂]; linarith
      calc (Gf i ab y + Gg i ab y) ^ 2 * Real.exp (2 * δ * y 1)
          ≤ (c₁ * Gf i ab y ^ 2 + c₂ * Gg i ab y ^ 2) * Real.exp (2 * δ * y 1) :=
            mul_le_mul_of_nonneg_right hcs (Real.exp_pos _).le
        _ = c₁ * (Gf i ab y ^ 2 * Real.exp (2 * δ * y 1)) +
            c₂ * (Gg i ab y ^ 2 * Real.exp (2 * δ * y 1)) := by ring
    have hmeas_exp : AEMeasurable (fun y : PlaneCoord => Real.exp (2 * δ * y 1))
        (volume.restrict (endPeriod N)) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).measurable.aemeasurable
    have h1 : ∀ i ab, ab ∈ chartMultiIndices k →
        (∫⁻ y in endPeriod N,
          ENNReal.ofReal ((Gf i ab y + Gg i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ENNReal.ofReal c₁ *
          (∫⁻ y in endPeriod N, ENNReal.ofReal ((Gf i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
        ENNReal.ofReal c₂ *
          (∫⁻ y in endPeriod N, ENNReal.ofReal ((Gg i ab y) ^ 2 * Real.exp (2 * δ * y 1))) := by
      intro i ab hab
      have hmf : AEMeasurable (fun y => ENNReal.ofReal ((Gf i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
          (volume.restrict (endPeriod N)) :=
        (((hGf i ab hab).2.2.mono_measure (restrict_endPeriod_le_endStrip'' N)).aemeasurable.pow_const 2 |>.mul
          hmeas_exp).ennreal_ofReal
      refine (lintegral_mono (hpw i ab)).trans ?_
      rw [lintegral_add_left' (hmf.const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsum_le :
        (∑ i, ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N,
            ENNReal.ofReal ((Gf i ab y + Gg i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ENNReal.ofReal c₁ * (∑ i, ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((Gf i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
        ENNReal.ofReal c₂ * (∑ i, ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((Gg i ab y) ^ 2 * Real.exp (2 * δ * y 1))) := by
      calc (∑ i, ∑ ab ∈ chartMultiIndices k,
            ∫⁻ y in endPeriod N,
              ENNReal.ofReal ((Gf i ab y + Gg i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
          ≤ ∑ i, ∑ ab ∈ chartMultiIndices k,
            (ENNReal.ofReal c₁ *
              (∫⁻ y in endPeriod N, ENNReal.ofReal ((Gf i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
            ENNReal.ofReal c₂ *
              (∫⁻ y in endPeriod N, ENNReal.ofReal ((Gg i ab y) ^ 2 * Real.exp (2 * δ * y 1)))) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => h1 i ab hab
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact lt_of_le_of_lt hsum_le (by
      have hlt1 := (ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hc₁).ne' ENNReal.ofReal_ne_top).2 hltf
      have hlt2 := (ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hc₂).ne' ENNReal.ofReal_ne_top).2 hltg
      have hadd := ENNReal.add_lt_add hlt1 hlt2
      have hEq : ENNReal.ofReal c₁ * ENNReal.ofReal (a ^ 2) +
          ENNReal.ofReal c₂ * ENNReal.ofReal (b ^ 2) = ENNReal.ofReal ((a + b) ^ 2) := by
        rw [← ENNReal.ofReal_mul hc₁.le, ← ENNReal.ofReal_mul hc₂.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp [c₁, c₂]; field_simp [ha.ne', hb.ne']; ring
      rwa [hEq] at hadd)

private theorem floerTailBound_congr {n k : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    {B : ℝ≥0∞} (hfg : ∀ y ∈ endStrip N, f y = g y) (hf : FloerTailBound k δ N f B) :
    FloerTailBound k δ N g B := by
  obtain ⟨G, hG, hlt⟩ := hf
  have hO : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hae : ∀ i, (fun y => f y i) =ᵐ[volume.restrict (endStrip N)] (fun y => g y i) := fun i => by
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    exact congrFun (hfg y hy) i
  have hword_congr : ∀ (w : List PlaneCoord) {u₁ u₂ v : PlaneCoord → ℝ},
      u₁ =ᵐ[volume.restrict (endStrip N)] u₂ →
      chartWeakDerivWord (endStrip N) w u₁ v → chartWeakDerivWord (endStrip N) w u₂ v := by
    intro w
    induction w with
    | nil => intro u₁ u₂ v heq h; exact heq.symm.trans h
    | cons d w ih =>
      intro u₁ u₂ v heq ⟨m, hw, hd⟩
      exact ⟨m, ih heq hw, hd⟩
  exact ⟨G, fun i ab hab => ⟨hword_congr _ (hae i) (hG i ab hab).1, (hG i ab hab).2⟩, hlt⟩

private theorem measurePreserving_add_right_restrict (c : PlaneCoord) (U : Set PlaneCoord) :
    MeasurePreserving (· + c) (volume.restrict U) (volume.restrict ((· + c) '' U)) := by
  refine ⟨(measurableEmbedding_addRight c).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_add_const c) hs,
    Measure.restrict_apply (measurable_add_const c hs),
    Measure.restrict_apply hs, ← measure_preimage_add_right volume c (s ∩ (· + c) '' U)]
  congr 1; ext y; simp

private theorem floerTailBound_translate_neg {n k : ℕ} {δ N₀ N L : ℝ} (hN : N₀ + L ≤ N)
    {f : PlaneCoord → Fin n → ℝ} (hf : FloerTailBound k δ N₀ f ⊤) :
    FloerTailBound k δ N (fun y => f (y + !₂[0, -L])) ⊤ := by
  obtain ⟨G, hG, hlt⟩ := hf
  have hsub : (· + !₂[0, -L]) '' endStrip N ⊆ endStrip N₀ := by
    rintro _ ⟨y, hy, rfl⟩
    change N₀ < (y + !₂[0, -L]) 1
    have hc1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
    rw [hc1]; change N < y 1 at hy; linarith
  refine ⟨fun i ab y => G i ab (y + !₂[0, -L]), fun i ab hab => ?_, ?_⟩
  · have hmp := measurePreserving_add_right_restrict !₂[0, -L] (endStrip N)
    refine ⟨chartWeakDerivWord_translate' !₂[0, -L] (chartDirectionWord ab)
        (chartWeakDerivWord_restrict' hsub (chartDirectionWord ab) (hG i ab hab).1),
      fun y => ?_,
      ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving hmp⟩
    change G i ab (y + planeDir 0 + !₂[0, -L]) = G i ab (y + !₂[0, -L])
    rw [add_right_comm, (hG i ab hab).2.1]
  · refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun ab hab => ?_
    have hfin_i : (∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ := by
      have h1 : (∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
          ∑ ab' ∈ chartMultiIndices k,
            ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)) :=
        Finset.single_le_sum
          (f := fun ab' => ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
          (fun _ _ => zero_le _) hab
      have h2 : (∑ ab' ∈ chartMultiIndices k,
            ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
          ∑ i', ∑ ab' ∈ chartMultiIndices k,
            ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)) :=
        Finset.single_le_sum
          (f := fun i' => ∑ ab' ∈ chartMultiIndices k,
            ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
          (fun _ _ => zero_le _) (Finset.mem_univ i)
      exact lt_of_le_of_lt (h1.trans h2) hlt
    have hsubP : (· + !₂[0, -L]) '' endPeriod N ⊆ endPeriod N₀ := by
      rintro _ ⟨y, hy, rfl⟩
      have hc0 : (y + !₂[0, -L]) 0 = y 0 := by simp
      have hc1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
      refine ⟨?_, ?_, ?_⟩
      · change 0 ≤ (y + !₂[0, -L]) 0; rw [hc0]; exact hy.1
      · change (y + !₂[0, -L]) 0 < 1; rw [hc0]; exact hy.2.1
      · change N₀ ≤ (y + !₂[0, -L]) 1; rw [hc1]; linarith [hy.2.2]
    have hshift : (∫⁻ y in endPeriod N,
          ENNReal.ofReal ((G i ab (y + !₂[0, -L])) ^ 2 * Real.exp (2 * δ * y 1))) =
        ENNReal.ofReal (Real.exp (2 * δ * L)) *
          ∫⁻ z in (· + !₂[0, -L]) '' endPeriod N,
            ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) := by
      have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) !₂[0, -L]
      have hemb := measurableEmbedding_addRight (!₂[0, -L] : PlaneCoord)
      have hpre : (· + !₂[0, -L]) ⁻¹' ((· + !₂[0, -L]) '' endPeriod N) = endPeriod N := by
        ext y; simp
      rw [← hmp.setLIntegral_comp_preimage_emb hemb _ ((· + !₂[0, -L]) '' endPeriod N), hpre,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      have hc1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
      rw [hc1]
      have hexp : Real.exp (2 * δ * L) * Real.exp (2 * δ * (y 1 - L)) = Real.exp (2 * δ * y 1) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (G i ab (y + !₂[0, -L])) ^ 2 * Real.exp (2 * δ * y 1)
          = (G i ab (y + !₂[0, -L])) ^ 2 * (Real.exp (2 * δ * L) * Real.exp (2 * δ * (y 1 - L))) := by
            rw [hexp]
        _ = Real.exp (2 * δ * L) * ((G i ab (y + !₂[0, -L])) ^ 2 * Real.exp (2 * δ * (y 1 - L))) := by
            ring
    rw [hshift]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono_set hsubP).trans_lt hfin_i)

private theorem isOpen_preimage_tail {A : FloerTube q} {Lmin Lmax : ℝ}
    (hLmin : max (m₁.R : ℝ) (m₂.R : ℝ) + 2 ≤ Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (Bp : FloerTube p) (Np : ℝ) (_hNp : 0 ≤ Np) (hp_end : m₁.stage.map.onEnd true Bp k δ Np)
    (Br : FloerTube r) (Nr : ℝ) (_hNr : 0 ≤ Nr) (hr_end : m₂.stage.map.onEnd false Br k δ Nr)
    (a : FloerCylinderMap T p r) (b : Bool)
    (N : ℝ) (hN : max (max Np Nr) 0 + max Lmax 0 + 3 ≤ N)
    (ε : ℝ) (hε : 0 < ε) :
    let B : FloerTube (floerOrbitAt p r b) := match b with | true => Bp | false => Br
    IsOpen {L : Set.Icc Lmin Lmax | (d L).glued.stage.map.inTube b B N ∧
      FloerTailBound k δ N (fun y => (d L).glued.stage.map.logAt b B y - a.logAt b B y)
        (ENNReal.ofReal (ε ^ 2))} := by
  dsimp only
  rw [isOpen_iff_mem_nhds]
  intro L₀ hL₀
  obtain ⟨_, G₀, hG₀, hlt₀⟩ := hL₀
  set I₀ : ℝ≥0∞ := ∑ i, ∑ ab ∈ chartMultiIndices k,
    ∫⁻ y in endPeriod N, ENNReal.ofReal ((G₀ i ab y) ^ 2 * Real.exp (2 * δ * y 1))
  have hI₀_lt : I₀ < ENNReal.ofReal (ε ^ 2) := hlt₀
  have hI₀_ne : I₀ ≠ ⊤ := lt_top_iff_ne_top.1 (hI₀_lt.trans ENNReal.ofReal_lt_top)
  have hI₀_real_lt : I₀.toReal < ε ^ 2 := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hI₀_lt
    rwa [ENNReal.toReal_ofReal (sq_nonneg ε)] at h1
  set r₀ : ℝ := (Real.sqrt I₀.toReal + ε) / 2
  have hsqrt_lt : Real.sqrt I₀.toReal < ε := by
    rw [Real.sqrt_lt' hε]; exact hI₀_real_lt
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [Real.sqrt_nonneg I₀.toReal]
  have hr₀_lt : r₀ < ε := by dsimp [r₀]; linarith
  have hI₀_lt_r₀ : I₀ < ENNReal.ofReal (r₀ ^ 2) := by
    rw [← ENNReal.ofReal_toReal hI₀_ne]
    refine (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hr₀_pos)).2 ?_
    have h1 : Real.sqrt I₀.toReal < r₀ := by dsimp [r₀]; linarith
    have h2 := Real.sq_sqrt (ENNReal.toReal_nonneg (a := I₀))
    nlinarith [Real.sqrt_nonneg I₀.toReal]
  have hbase : FloerTailBound k δ N
      (fun y => (d L₀).glued.stage.map.logAt b _ y - a.logAt b _ y) (ENNReal.ofReal (r₀ ^ 2)) :=
    ⟨G₀, hG₀, hI₀_lt_r₀⟩
  set η_gap : ℝ := ε - r₀
  have hη_gap : 0 < η_gap := sub_pos.2 hr₀_lt
  have hLmax_ge : ∀ L : Set.Icc Lmin Lmax, L.1 ≤ max Lmax 0 := fun L => L.2.2.trans (le_max_left _ _)
  have hLmin_pos : 1 ≤ Lmin := by linarith [Nat.cast_nonneg (α := ℝ) m₁.R, le_max_left (m₁.R : ℝ) (m₂.R : ℝ)]
  cases b with
  | true =>
    have hshifted : FloerTailBound k δ (N - 2)
        (fun y => m₁.stage.map.logAt true Bp (y + !₂[0, -L₀.1])) ⊤ :=
      floerTailBound_translate_neg (by linarith [hLmax_ge L₀, le_max_left Np Nr, le_max_left (max Np Nr) 0])
        hp_end.2
    obtain ⟨η, hη, htrans⟩ := tendsto_weighted_tail_translate (N := N - 2) (N' := N) (by linarith)
      hshifted hη_gap
    have hev : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, |-(L.1 - L₀.1)| < min η 1 := by
      have hcont : Continuous (fun L : Set.Icc Lmin Lmax => |-(L.1 - L₀.1)|) :=
        continuous_abs.comp ((continuous_subtype_val.sub continuous_const).neg)
      have h0 : |-(L₀.1 - L₀.1)| < min η 1 := by simp [lt_min hη one_pos]
      exact hcont.continuousAt.eventually (Iio_mem_nhds h0)
    filter_upwards [hev] with L hL
    have hout_eq : ∀ (L' : Set.Icc Lmin Lmax) (y : PlaneCoord), N - 1 ≤ y 1 →
        (d L').glued.stage.map.outward true y = m₁.stage.map.outward true (y + !₂[0, -L'.1]) := by
      intro L' y hy
      have hy1 : 1 ≤ y 1 := by linarith [le_max_right (max Np Nr) 0, le_max_right Lmax 0]
      change (d L').glued.stage.map.u ((y 0 : FloerTime), y 1) =
        m₁.stage.map.u ((((y + !₂[0, -L'.1]) 0 : ℝ) : FloerTime), (y + !₂[0, -L'.1]) 1)
      have hc0 : (y + !₂[0, -L'.1]) 0 = y 0 := by simp
      have hc1 : (y + !₂[0, -L'.1]) 1 = y 1 - L'.1 := by simp [sub_eq_add_neg]
      rw [hc0, hc1]
      exact (hd L').2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy1
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [hout_eq L y (by linarith)]
      have hc0 : (y + !₂[0, -L.1]) 0 = y 0 := by simp
      have hc1 : (y + !₂[0, -L.1]) 1 = y 1 - L.1 := by simp [sub_eq_add_neg]
      rw [← hc0]
      exact hp_end.1 (y + !₂[0, -L.1]) (by
        rw [hc1]; linarith [hLmax_ge L, le_max_left Np Nr, le_max_left (max Np Nr) 0])
    · have hdiff := htrans (-(L.1 - L₀.1)) hL
      have hdiff' : FloerTailBound k δ N
          (fun y => (d L).glued.stage.map.logAt true Bp y -
            (d L₀).glued.stage.map.logAt true Bp y) (ENNReal.ofReal (η_gap ^ 2)) := by
        refine floerTailBound_congr (fun y hy => ?_) hdiff
        have hy' : N - 1 ≤ y 1 := by change N < y 1 at hy; linarith
        have hsum_v : y + !₂[0, -(L.1 - L₀.1)] + !₂[0, -L₀.1] = y + !₂[0, -L.1] := by
          ext j; fin_cases j <;> simp [sub_eq_add_neg]; ring
        have hc0 : (y + !₂[0, -L.1]) 0 = y 0 := by simp
        have hc0' : (y + !₂[0, -L₀.1]) 0 = y 0 := by simp
        simp only [FloerCylinderMap.logAt, hsum_v, hc0, hc0', hout_eq L y hy', hout_eq L₀ y hy']
      have hadd := floerTailBound_add_lt hη_gap hr₀_pos hdiff' hbase
      have hEq_f : (fun y =>
          ((d L).glued.stage.map.logAt true Bp y - (d L₀).glued.stage.map.logAt true Bp y) +
          ((d L₀).glued.stage.map.logAt true Bp y - a.logAt true Bp y)) =
          fun y => (d L).glued.stage.map.logAt true Bp y - a.logAt true Bp y := by
        funext y; abel
      have hEq_r : η_gap + r₀ = ε := sub_add_cancel ε r₀
      rw [hEq_f, hEq_r] at hadd
      exact hadd
  | false =>
    have hshifted : FloerTailBound k δ (N - 2)
        (fun y => m₂.stage.map.logAt false Br (y + !₂[0, -L₀.1])) ⊤ :=
      floerTailBound_translate_neg (by linarith [hLmax_ge L₀, le_max_right Np Nr, le_max_left (max Np Nr) 0])
        hr_end.2
    obtain ⟨η, hη, htrans⟩ := tendsto_weighted_tail_translate (N := N - 2) (N' := N) (by linarith)
      hshifted hη_gap
    have hev : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, |-(L.1 - L₀.1)| < min η 1 := by
      have hcont : Continuous (fun L : Set.Icc Lmin Lmax => |-(L.1 - L₀.1)|) :=
        continuous_abs.comp ((continuous_subtype_val.sub continuous_const).neg)
      have h0 : |-(L₀.1 - L₀.1)| < min η 1 := by simp [lt_min hη one_pos]
      exact hcont.continuousAt.eventually (Iio_mem_nhds h0)
    filter_upwards [hev] with L hL
    have hout_eq : ∀ (L' : Set.Icc Lmin Lmax) (y : PlaneCoord), N - 1 ≤ y 1 →
        (d L').glued.stage.map.outward false y = m₂.stage.map.outward false (y + !₂[0, -L'.1]) := by
      intro L' y hy
      have hy1 : -(y 1) ≤ -1 := by linarith [le_max_right (max Np Nr) 0, le_max_right Lmax 0]
      change (d L').glued.stage.map.u ((y 0 : FloerTime), -(y 1)) =
        m₂.stage.map.u ((((y + !₂[0, -L'.1]) 0 : ℝ) : FloerTime), -((y + !₂[0, -L'.1]) 1))
      have hc0 : (y + !₂[0, -L'.1]) 0 = y 0 := by simp
      have hc1 : -((y + !₂[0, -L'.1]) 1) = -(y 1) + L'.1 := by simp [sub_eq_add_neg]; ring
      rw [hc0, hc1]
      exact (hd L').2.2.2.2.2.2.1 (y 0 : FloerTime) (-(y 1)) hy1
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [hout_eq L y (by linarith)]
      have hc0 : (y + !₂[0, -L.1]) 0 = y 0 := by simp
      have hc1 : (y + !₂[0, -L.1]) 1 = y 1 - L.1 := by simp [sub_eq_add_neg]
      rw [← hc0]
      exact hr_end.1 (y + !₂[0, -L.1]) (by
        rw [hc1]; linarith [hLmax_ge L, le_max_right Np Nr, le_max_left (max Np Nr) 0])
    · have hdiff := htrans (-(L.1 - L₀.1)) hL
      have hdiff' : FloerTailBound k δ N
          (fun y => (d L).glued.stage.map.logAt false Br y -
            (d L₀).glued.stage.map.logAt false Br y) (ENNReal.ofReal (η_gap ^ 2)) := by
        refine floerTailBound_congr (fun y hy => ?_) hdiff
        have hy' : N - 1 ≤ y 1 := by change N < y 1 at hy; linarith
        have hsum_v : y + !₂[0, -(L.1 - L₀.1)] + !₂[0, -L₀.1] = y + !₂[0, -L.1] := by
          ext j; fin_cases j <;> simp [sub_eq_add_neg]; ring
        have hc0 : (y + !₂[0, -L.1]) 0 = y 0 := by simp
        have hc0' : (y + !₂[0, -L₀.1]) 0 = y 0 := by simp
        simp only [FloerCylinderMap.logAt, hsum_v, hc0, hc0', hout_eq L y hy', hout_eq L₀ y hy']
      have hadd := floerTailBound_add_lt hη_gap hr₀_pos hdiff' hbase
      have hEq_f : (fun y =>
          ((d L).glued.stage.map.logAt false Br y - (d L₀).glued.stage.map.logAt false Br y) +
          ((d L₀).glued.stage.map.logAt false Br y - a.logAt false Br y)) =
          fun y => (d L).glued.stage.map.logAt false Br y - a.logAt false Br y := by
        funext y; abel
      have hEq_r : η_gap + r₀ = ε := sub_add_cancel ε r₀
      rw [hEq_f, hEq_r] at hadd
      exact hadd

/-! ### Part 3: Local `W^{k,2}` continuity for `FloerBasic.core` -/

private theorem floerStep_eq_one {s : ℝ} (hs : 1 ≤ s) : floerStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem floerStep_eq_zero {s : ℝ} (hs : s ≤ -1) : floerStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem preglue_outward_eq_tube_formula {A : FloerTube q} {L : ℝ}
    {d : FloerGluingDiagram m₁ m₂} (hd : d.IsPregluing A L) {y : PlaneCoord}
    (h1 : m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime))
    (h2 : m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime)) :
    d.glued.stage.map.outward true y =
      A.exp (y 0 : FloerTime)
        (floerStep (y 1) • A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L)) +
          (1 - floerStep (y 1)) • A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))) := by
  change d.glued.stage.map.u ((y 0 : FloerTime), y 1) = _
  rcases le_or_lt (|y 1|) 1 with hmid | hout
  · exact (hd.2.2.2.2.2.2.2 (y 0 : FloerTime) (y 1) hmid).2.2
  · rcases lt_or_ge 0 (y 1) with hpos | hneg
    · have hs1 : 1 ≤ y 1 := by rw [abs_of_pos hpos] at hout; linarith
      rw [hd.2.2.2.2.2.1 _ _ hs1, floerStep_eq_one hs1, one_smul, sub_self, zero_smul, add_zero,
        (A.exp_log _ _ h1).2]
    · have hs1 : y 1 ≤ -1 := by rw [abs_of_nonpos hneg] at hout; linarith
      rw [hd.2.2.2.2.2.2.1 _ _ hs1, floerStep_eq_zero hs1, zero_smul, sub_zero, one_smul, zero_add,
        (A.exp_log _ _ h2).2]

/-- Uniform tube-ball condition ensuring the pregluing interpolation stays inside a convex ball
`ball 0 rA ⊆ A.dom t` for all `L ∈ [Lmin, Lmax]` and `|y 1| ≤ 2`. -/
def PreglueTubeCondition (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (A : FloerTube q) (L₀ : ℝ) : Prop :=
  ∃ rA : ℝ, 0 < rA ∧
    (∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ < rA → v ∈ A.dom t) ∧
    (∀ (L : ℝ) (y : PlaneCoord), L₀ ≤ L → |y 1| ≤ 2 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
      ‖A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ < rA / 2 ∧
      ‖A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ < rA / 2)

/-- Existence of a threshold `L_tube` where `PreglueTubeCondition m₁ m₂ A L_tube` holds. -/
theorem exists_preglueTubeCondition (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (A : FloerTube q) :
    ∃ L_tube : ℝ, PreglueTubeCondition m₁ m₂ A L_tube := by
  haveI := T.σ.manifold
  have hK0 : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin A.n → ℝ)} : Set (Fin A.n → ℝ))) :=
    isCompact_Icc.prod isCompact_singleton
  have hK0_sub : Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin A.n → ℝ)} : Set (Fin A.n → ℝ)) ⊆
      {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact A.zero (t : FloerTime)
  obtain ⟨rA, hrA_pos, hrA_sub⟩ := hK0.exists_thickening_subset_open A.openDom hK0_sub
  have hrA_dom : ∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ < rA → v ∈ A.dom t := by
    intro t v hv
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    let s' : ℝ := s - ↑⌊s⌋
    have hs'_eq : (s' : FloerTime) = (s : FloerTime) := by
      change QuotientAddGroup.mk (s - ↑⌊s⌋) = QuotientAddGroup.mk s
      rw [QuotientAddGroup.eq]
      change -(s - ↑⌊s⌋) + s ∈ AddSubgroup.zmultiples (1 : ℝ)
      refine ⟨⌊s⌋, ?_⟩
      show (⌊s⌋ : ℤ) • (1 : ℝ) = -(s - ↑⌊s⌋) + s
      rw [zsmul_eq_mul, mul_one]; ring
    have hs'_mem : s' ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨sub_nonneg.2 (Int.floor_le s), ?_⟩
      change s - (⌊s⌋ : ℝ) ≤ 1
      linarith [Int.lt_floor_add_one s]
    rw [← hs'_eq]
    have hthick : (s', v) ∈ Metric.thickening rA (Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin A.n → ℝ)} : Set (Fin A.n → ℝ))) := by
      refine Metric.mem_thickening_iff.2 ⟨(s', 0), ⟨hs'_mem, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
      exact hv
    exact hrA_sub hthick
  let W_real : Set (ℝ × T.M) :=
    {z : ℝ × T.M | z.2 ∈ A.image (z.1 : FloerTime) ∧ ‖A.log (z.1 : FloerTime) z.2‖ < rA / 2}
  have hW_real_open : IsOpen W_real := by
    have hlog_open : IsOpen ({z : ℝ × T.M | z.2 ∈ A.image (z.1 : FloerTime)} ∩
        (fun z : ℝ × T.M => ‖A.log (z.1 : FloerTime) z.2‖) ⁻¹' Set.Iio (rA / 2)) :=
      (continuous_norm.comp_continuousOn A.smoothLog.continuousOn).isOpen_inter_preimage
        A.openImage isOpen_Iio
    exact hlog_open
  let W : Set (T.M × FloerTime) := {z | z.1 ∈ A.image z.2 ∧ ‖A.log z.2 z.1‖ < rA / 2}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, t⟩ ⟨himg, hlog⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨U₁, U₂, hU₁, hU₂, hsU₁, hxU₂, hsub⟩ :=
      isOpen_prod_iff.1 hW_real_open s x ⟨himg, hlog⟩
    have hq_open : IsOpen ((QuotientAddGroup.mk : ℝ → FloerTime) '' U₁) := by
      have hpre : IsOpen ((QuotientAddGroup.mk : ℝ → FloerTime) ⁻¹' ((QuotientAddGroup.mk : ℝ → FloerTime) '' U₁)) := by
        have heq : (QuotientAddGroup.mk : ℝ → FloerTime) ⁻¹' ((QuotientAddGroup.mk : ℝ → FloerTime) '' U₁) =
            ⋃ m : ℤ, (fun r : ℝ => r - (m : ℝ)) ⁻¹' U₁ := by
          ext r
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
          constructor
          · rintro ⟨s', hs', heq⟩
            obtain ⟨m, hm⟩ := QuotientAddGroup.eq.1 heq
            refine ⟨m, ?_⟩
            have hm' : (m : ℝ) = -s' + r := by simpa [zsmul_eq_mul] using hm
            have : r - (m : ℝ) = s' := by linarith
            rwa [this]
          · rintro ⟨m, hm⟩
            refine ⟨r - (m : ℝ), hm, QuotientAddGroup.eq.2 ⟨m, ?_⟩⟩
            show (m : ℤ) • (1 : ℝ) = -(r - (m : ℝ)) + r
            rw [zsmul_eq_mul, mul_one]; ring
        rw [heq]
        exact isOpen_iUnion fun m => hU₁.preimage (continuous_id.sub continuous_const)
      exact isOpen_coinduced.2 hpre
    refine Filter.mem_of_superset ((hU₂.prod hq_open).mem_nhds ⟨hxU₂, ⟨s, hsU₁, rfl⟩⟩) ?_
    rintro ⟨x', t'⟩ ⟨hx', s', hs', rfl⟩
    exact hsub (show (s', x') ∈ U₁ ×ˢ U₂ from ⟨hs', hx'⟩)
  have hW_mem : ∀ t : FloerTime, (q.loop t, t) ∈ W := fun t => by
    refine ⟨?_, ?_⟩
    · have h0 := (A.log_exp t 0 (A.zero t)).1
      rwa [A.center] at h0
    · rw [A.log_center, norm_zero]
      exact half_pos hrA_pos
  have h1 := tendstoLoop_of_angle m₁.stage.map.negative W hW_open hW_mem
  have h2 := tendstoLoop_of_angle m₂.stage.map.positive W hW_open hW_mem
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atBot.1 h1
  obtain ⟨S₂, hS₂⟩ := Filter.eventually_atTop.1 h2
  refine ⟨max (-S₁) S₂ + 3, rA, hrA_pos, hrA_dom, fun L y hL hy => ?_⟩
  have hy_le := abs_le.1 hy
  have hm1 := hS₁ (y 1 - L) (by linarith [le_max_left (-S₁) S₂]) (y 0 : FloerTime)
  have hm2 := hS₂ (y 1 + L) (by linarith [le_max_right (-S₁) S₂]) (y 0 : FloerTime)
  exact ⟨hm1.1, hm2.1, hm1.2, hm2.2⟩

/-- Joint continuity of `(L, y) ↦ (d L).glued.stage.map.outward true y` under `PreglueTubeCondition`. -/
theorem continuous_preglue_outward {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) :
    Continuous (fun z : Set.Icc Lmin Lmax × PlaneCoord => (d z.1).glued.stage.map.outward true z.2) := by
  haveI := T.σ.manifold
  obtain ⟨rA, hrA_pos, hrA_dom, hrA_map⟩ := htube
  have hm1_cont : Continuous (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
      m₁.stage.map.u ((z.2 0 : FloerTime), z.2 1 - z.1.1)) :=
    m₁.stage.map.u.continuous.comp
      ((continuous_quot_mk.comp ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp
        continuous_snd)).prod_mk
        (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).sub
          (continuous_subtype_val.comp continuous_fst)))
  have hm2_cont : Continuous (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
      m₂.stage.map.u ((z.2 0 : FloerTime), z.2 1 + z.1.1)) :=
    m₂.stage.map.u.continuous.comp
      ((continuous_quot_mk.comp ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp
        continuous_snd)).prod_mk
        (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).add
          (continuous_subtype_val.comp continuous_fst)))
  rw [continuous_iff_continuousAt]
  rintro ⟨L₀, y₀⟩
  by_cases hgt : 1 < y₀ 1
  · have hopen : IsOpen {z : Set.Icc Lmin Lmax × PlaneCoord | 1 < z.2 1} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)
    refine hm1_cont.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hgt] with z hz
    exact ((hd z.1).2.2.2.2.2.1 _ _ (le_of_lt hz)).symm
  · by_cases hlt : y₀ 1 < -1
    · have hopen : IsOpen {z : Set.Icc Lmin Lmax × PlaneCoord | z.2 1 < -1} :=
        isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd) continuous_const
      refine hm2_cont.continuousAt.congr ?_
      filter_upwards [hopen.mem_nhds hlt] with z hz
      exact ((hd z.1).2.2.2.2.2.2.1 _ _ (le_of_lt hz)).symm
    · have hmid : |y₀ 1| ≤ 1 := abs_le.2 ⟨not_lt.1 hlt, not_lt.1 hgt⟩
      have htb0 := hrA_map L₀.1 y₀ L₀.2.1 (hmid.trans (by norm_num))
      let v : Set.Icc Lmin Lmax × PlaneCoord → Fin A.n → ℝ := fun z =>
        floerStep (z.2 1) • A.log (z.2 0 : FloerTime) (m₁.stage.map.u ((z.2 0 : FloerTime), z.2 1 - z.1.1)) +
        (1 - floerStep (z.2 1)) • A.log (z.2 0 : FloerTime) (m₂.stage.map.u ((z.2 0 : FloerTime), z.2 1 + z.1.1))
      have hv_cont : ContinuousAt v (L₀, y₀) := by
        have hstep : Continuous (fun z : Set.Icc Lmin Lmax × PlaneCoord => floerStep (z.2 1)) :=
          Real.smoothTransition.continuous.comp
            ((((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).add continuous_const).div_const 2)
        have hlog1 : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
            A.log (z.2 0 : FloerTime) (m₁.stage.map.u ((z.2 0 : FloerTime), z.2 1 - z.1.1))) (L₀, y₀) :=
          (A.smoothLog.continuousOn.continuousAt (A.openImage.mem_nhds htb0.1)).comp
            ((((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk
              hm1_cont).continuousAt)
        have hlog2 : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
            A.log (z.2 0 : FloerTime) (m₂.stage.map.u ((z.2 0 : FloerTime), z.2 1 + z.1.1))) (L₀, y₀) :=
          (A.smoothLog.continuousOn.continuousAt (A.openImage.mem_nhds htb0.2.1)).comp
            ((((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk
              hm2_cont).continuousAt)
        exact (hstep.continuousAt.smul hlog1).add ((continuous_const.sub hstep).continuousAt.smul hlog2)
      have hv0_norm : ‖v (L₀, y₀)‖ < rA := by
        have hs0 : 0 ≤ floerStep (y₀ 1) := Real.smoothTransition.nonneg _
        have hs1 : floerStep (y₀ 1) ≤ 1 := Real.smoothTransition.le_one _
        calc ‖v (L₀, y₀)‖
            ≤ ‖floerStep (y₀ 1) • A.log (y₀ 0 : FloerTime) (m₁.stage.map.u ((y₀ 0 : FloerTime), y₀ 1 - L₀.1))‖ +
              ‖(1 - floerStep (y₀ 1)) • A.log (y₀ 0 : FloerTime) (m₂.stage.map.u ((y₀ 0 : FloerTime), y₀ 1 + L₀.1))‖ :=
              norm_add_le _ _
          _ = floerStep (y₀ 1) * ‖A.log (y₀ 0 : FloerTime) (m₁.stage.map.u ((y₀ 0 : FloerTime), y₀ 1 - L₀.1))‖ +
              (1 - floerStep (y₀ 1)) * ‖A.log (y₀ 0 : FloerTime) (m₂.stage.map.u ((y₀ 0 : FloerTime), y₀ 1 + L₀.1))‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg (sub_nonneg.2 hs1)]
          _ ≤ 1 * ‖A.log (y₀ 0 : FloerTime) (m₁.stage.map.u ((y₀ 0 : FloerTime), y₀ 1 - L₀.1))‖ +
              1 * ‖A.log (y₀ 0 : FloerTime) (m₂.stage.map.u ((y₀ 0 : FloerTime), y₀ 1 + L₀.1))‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hs1 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
          _ < rA := by linarith [htb0.2.2.1, htb0.2.2.2]
      have hv0_dom : v (L₀, y₀) ∈ A.dom (y₀ 0 : FloerTime) := hrA_dom _ _ hv0_norm
      have hexp : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
          A.exp (z.2 0 : FloerTime) (v z)) (L₀, y₀) :=
        (A.smoothExp.continuousOn.continuousAt (A.openDom.mem_nhds hv0_dom)).comp
          ((((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).continuousAt).prod
            hv_cont)
      refine hexp.congr ?_
      have hopen_band : IsOpen {z : Set.Icc Lmin Lmax × PlaneCoord | |z.2 1| < 2} :=
        isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd))
          continuous_const
      filter_upwards [hopen_band.mem_nhds (lt_of_le_of_lt hmid one_lt_two)] with z hz
      have htbz := hrA_map z.1.1 z.2 z.1.2.1 (le_of_lt hz)
      exact (preglue_outward_eq_tube_formula (hd z.1) htbz.1 htbz.2.1).symm

/-- Local `W^{k,2}` regularity of `y ↦ A.log (y 0) (u.outward true y)` on a small ball inside
`A.image`. -/
private theorem isChartSobolev_log_ball {p' q' : FloerEnd T} {u : FloerCylinderMap T p' q'}
    (hu : u.localW k) (hk : 4 ≤ k) {A : FloerTube q} {y₀ : PlaneCoord}
    (himg : u.outward true y₀ ∈ A.image (y₀ 0 : FloerTime)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ y ∈ Metric.closedBall y₀ ρ, u.outward true y ∈ A.image (y 0 : FloerTime)) ∧
      (∀ i : Fin A.n, IsChartSobolev (Metric.ball y₀ ρ) k 2
        (fun y => A.log (y 0 : FloerTime) (u.outward true y) i)) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  set x₀ : T.M := u.outward true y₀
  let nE : ℕ := Module.finrank ℝ T.E
  let eE : T.E ≃L[ℝ] (Fin nE → ℝ) := (Module.finBasis ℝ T.E).equivFun.toContinuousLinearEquiv
  have hu_cont : Continuous (u.outward true) :=
    u.u.continuous.comp ((continuous_quot_mk.comp
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
  have hO : IsOpen {y : PlaneCoord |
      u.outward true y ∈ (extChartAt T.I x₀).source ∧ u.outward true y ∈ A.image (y 0 : FloerTime)} :=
    ((isOpen_extChartAt_source x₀).preimage hu_cont).inter
      (A.openImage.preimage ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk hu_cont))
  have hy₀_mem : y₀ ∈ {y : PlaneCoord |
      u.outward true y ∈ (extChartAt T.I x₀).source ∧ u.outward true y ∈ A.image (y 0 : FloerTime)} :=
    ⟨mem_extChartAt_source x₀, himg⟩
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.1 hO y₀ hy₀_mem
  set ρ : ℝ := r / 4
  have hρ : 0 < ρ := by positivity
  set U : Set PlaneCoord := Metric.ball y₀ (2 * ρ)
  set V : Set PlaneCoord := Metric.ball y₀ ρ
  have hclU_sub : closure U ⊆ Metric.ball y₀ r :=
    (Metric.closure_ball_subset_closedBall).trans (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith))
  have hU_patch : u.inPatch x₀ U := fun y hy => (hball_sub (hclU_sub hy)).1
  have hU_sob : ∀ i, IsChartSobolev U k 2 (fun y => u.coord x₀ eE y i) :=
    hu x₀ U isOpen_ball (isCompact_closedBall y₀ (2 * ρ) |>.of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall) hU_patch nE eE
  let W : Set (ℝ × (Fin nE → ℝ)) :=
    {z | eE.symm z.2 ∈ (extChartAt T.I x₀).target ∧
      (extChartAt T.I x₀).symm (eE.symm z.2) ∈ A.image (z.1 : FloerTime)}
  have hW_open : IsOpen W := by
    have h1 : IsOpen {z : ℝ × (Fin nE → ℝ) | eE.symm z.2 ∈ (extChartAt T.I x₀).target} :=
      (isOpen_extChartAt_target x₀).preimage (eE.symm.continuous.comp continuous_snd)
    have h2 : ContinuousOn (fun z : ℝ × (Fin nE → ℝ) =>
        (z.1, (extChartAt T.I x₀).symm (eE.symm z.2)))
        {z | eE.symm z.2 ∈ (extChartAt T.I x₀).target} :=
      continuous_fst.continuousOn.prod
        ((continuousOn_extChartAt_symm x₀).comp (eE.symm.continuous.comp continuous_snd).continuousOn
          fun _ hz => hz)
    exact h2.isOpen_inter_preimage h1 A.openImage
  let Φ : ℝ × (Fin nE → ℝ) → Fin A.n → ℝ := fun z =>
    A.log (z.1 : FloerTime) ((extChartAt T.I x₀).symm (eE.symm z.2))
  have hΦ : ContDiffOn ℝ ∞ Φ W := by
    intro z₀ hz₀
    have hψ : ContMDiffAt 𝓘(ℝ, Fin nE → ℝ) T.I ∞
        (fun w => (extChartAt T.I x₀).symm (eE.symm w)) z₀.2 :=
      ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz₀.1)).comp z₀.2 eE.symm.contDiff.contMDiff.contMDiffAt
    have harg : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin nE → ℝ)) (𝓘(ℝ, ℝ).prod T.I) ∞
        (fun z : ℝ × (Fin nE → ℝ) => (z.1, (extChartAt T.I x₀).symm (eE.symm z.2))) z₀ :=
      contMDiff_fst.contMDiffAt.prod_mk (hψ.comp z₀ contMDiff_snd.contMDiffAt)
    have hcm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin nE → ℝ)) 𝓘(ℝ, Fin A.n → ℝ) ∞ Φ z₀ :=
      (A.smoothLog.contMDiffAt (A.openImage.mem_nhds hz₀.2)).comp z₀ harg
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcm
    exact hcm.contDiffAt.contDiffWithinAt
  have hf_cont : ContinuousOn (u.coord x₀ eE) (closure U) :=
    eE.continuous.comp_continuousOn ((continuousOn_extChartAt x₀).comp hu_cont.continuousOn hU_patch)
  let K : Set (ℝ × (Fin nE → ℝ)) := (fun y : PlaneCoord => (y 0, u.coord x₀ eE y)) '' closure U
  have hU_cpt : IsCompact (closure U) :=
    (isCompact_closedBall y₀ (2 * ρ)).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  have hKc : IsCompact K :=
    hU_cpt.image_of_continuousOn
      ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod hf_cont)
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    have hmem := hball_sub (hclU_sub hy)
    refine ⟨?_, ?_⟩
    · change eE.symm (eE (extChartAt T.I x₀ (u.outward true y))) ∈ (extChartAt T.I x₀).target
      rw [eE.symm_apply_apply]
      exact (extChartAt T.I x₀).map_source hmem.1
    · change (extChartAt T.I x₀).symm (eE.symm (eE (extChartAt T.I x₀ (u.outward true y)))) ∈ _
      rw [eE.symm_apply_apply, (extChartAt T.I x₀).left_inv hmem.1]
      exact hmem.2
  set R : ℝ≥0∞ := ∑ i, chartSobolevENorm U k 2 (fun y => u.coord x₀ eE y i)
  have hR_ne : R ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ =>
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hU_sob i)
  have hVU : IsChartRelCompact V U :=
    ⟨(isCompact_closedBall y₀ ρ).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall,
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))⟩
  obtain ⟨_, _, hcomp⟩ := compositionGeneralBound nE A.n k hk U V isOpen_ball isOpen_ball hVU
    W K hW_open hKc hKW Φ hΦ R hR_ne
  have hcomp_res := (hcomp (u.coord x₀ eE) (hf_cont.mono subset_closure)
    (fun y hy => ⟨y, subset_closure hy, rfl⟩) le_rfl).1
  refine ⟨ρ, hρ, fun y hy => (hball_sub (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith) hy)).2,
    fun i => ?_⟩
  have heq : ∀ y ∈ V, Φ (y 0, u.coord x₀ eE y) i = A.log (y 0 : FloerTime) (u.outward true y) i := by
    intro y hy
    have hmem := (hball_sub (hclU_sub (subset_closure (hVU.2 (subset_closure hy))))).1
    dsimp only [Φ, FloerCylinderMap.coord]
    rw [eE.symm_apply_apply, (extChartAt T.I x₀).left_inv hmem]
  have hcongr : (fun y => Φ (y 0, u.coord x₀ eE y) i) =ᵐ[volume.restrict V]
      fun y => A.log (y 0 : FloerTime) (u.outward true y) i := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    exact heq y hy
  exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant V isOpen_ball k 2
    ⟨by norm_num, by norm_num⟩ _ _ hcongr (hcomp_res i)).1

private theorem abs_apply_le_norm (v : PlaneCoord) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  exact Real.le_sqrt_of_sq_le (by
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin 2 => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private theorem core_ball_tendsto_pos {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (x : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ))
    (L₀ : Set.Icc Lmin Lmax) {y₀ : PlaneCoord}
    (hgt : 1 < y₀ 1)
    (hy₀_src : (d L₀).glued.stage.map.outward true y₀ ∈ (extChartAt T.I x).source) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : Fin n,
      Tendsto (fun L : Set.Icc Lmin Lmax =>
        chartSobolevENorm (Metric.ball y₀ r) k 2
          (fun y => (d L).glued.stage.map.coord x e y i - (d L₀).glued.stage.map.coord x e y i))
        (𝓝 L₀) (𝓝 0) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hu1_cont : Continuous (m₁.stage.map.outward true) :=
    m₁.stage.map.u.continuous.comp ((continuous_quot_mk.comp
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
  have hy₀_eq : (d L₀).glued.stage.map.outward true y₀ =
      m₁.stage.map.outward true (y₀ + !₂[0, -L₀.1]) := by
    change (d L₀).glued.stage.map.u ((y₀ 0 : FloerTime), y₀ 1) =
      m₁.stage.map.u ((((y₀ + !₂[0, -L₀.1]) 0 : ℝ) : FloerTime), (y₀ + !₂[0, -L₀.1]) 1)
    have hc0 : (y₀ + !₂[0, -L₀.1]) 0 = y₀ 0 := by simp
    have hc1 : (y₀ + !₂[0, -L₀.1]) 1 = y₀ 1 - L₀.1 := by simp [sub_eq_add_neg]
    rw [hc0, hc1]; exact (hd L₀).2.2.2.2.2.1 _ _ (le_of_lt hgt)
  rw [hy₀_eq] at hy₀_src
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 ((isOpen_extChartAt_source x).preimage hu1_cont)
    (y₀ + !₂[0, -L₀.1]) hy₀_src
  set r : ℝ := min ((y₀ 1 - 1) / 2) (r₁ / 4)
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  set U₁ : Set PlaneCoord := Metric.ball (y₀ + !₂[0, -L₀.1]) (2 * r)
  have hU₁_patch : m₁.stage.map.inPatch x U₁ := fun z hz =>
    hball₁ ((Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by
        have : r ≤ r₁ / 4 := min_le_right _ _; linarith))) hz)
  have hU₁_sob : ∀ i, IsChartSobolev U₁ k 2 (fun z => m₁.stage.map.coord x e z i) :=
    m₁.stage.weighted.1 x U₁ isOpen_ball
      ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
      hU₁_patch n e
  set U₀ : Set PlaneCoord := Metric.ball y₀ (2 * r)
  have hU₀_sob : ∀ i, IsChartSobolev U₀ k 2 (fun y => m₁.stage.map.coord x e (y + !₂[0, -L₀.1]) i) := by
    intro i
    have himg : (· + !₂[0, -L₀.1]) '' U₀ = U₁ := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [U₀, U₁, Metric.mem_ball, dist_eq_norm] using hy
      · intro hz; refine ⟨z - !₂[0, -L₀.1], ?_, sub_add_cancel _ _⟩
        simpa [U₀, U₁, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc] using hz
    obtain ⟨G, hG⟩ := hU₁_sob i
    refine ⟨fun ab y => G ab (y + !₂[0, -L₀.1]), fun ab hab => ?_⟩
    have h1 := chartWeakDerivWord_translate' !₂[0, -L₀.1] (chartDirectionWord ab) (himg.symm ▸ (hG ab hab).1)
    have hmp : MeasurePreserving (· + !₂[0, -L₀.1])
        (volume.restrict U₀) (volume.restrict U₁) :=
      himg ▸ measurePreserving_add_right_restrict !₂[0, -L₀.1] U₀
    exact ⟨h1, (hG ab hab).2.comp_measurePreserving hmp⟩
  refine ⟨r, hr, fun i => ?_⟩
  have htr := tendsto_chartSobolevENorm_translate (U := U₀) (V := Metric.ball y₀ r)
    isOpen_ball isOpen_ball
    ((isCompact_closedBall y₀ r).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
    (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith)))
    (hU₀_sob i)
  have hcont_c : Continuous (fun L : Set.Icc Lmin Lmax => (!₂[0, -(L.1 - L₀.1)] : PlaneCoord)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact continuous_const
    · exact (continuous_subtype_val.sub continuous_const).neg
  have hcomp := htr.comp (show Tendsto (fun L : Set.Icc Lmin Lmax => (!₂[0, -(L.1 - L₀.1)] : PlaneCoord))
      (𝓝 L₀) (𝓝 0) by
    have h0 : (!₂[(0 : ℝ), -(L₀.1 - L₀.1)] : PlaneCoord) = 0 := by ext j; fin_cases j <;> simp
    rw [← h0]; exact hcont_c.continuousAt)
  refine hcomp.congr' (Eventually.of_forall fun L => ?_)
  refine Topo.enorm_congr ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
  have hy1 : 1 ≤ y 1 := by
    have hd1 : |y 1 - y₀ 1| < r := by
      have h1 : ‖y - y₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact lt_of_le_of_lt (abs_apply_le_norm (y - y₀) 1) h1
    have : r ≤ (y₀ 1 - 1) / 2 := min_le_left _ _
    linarith [(abs_lt.1 hd1).1]
  have hEq_L : (d L).glued.stage.map.outward true y =
      m₁.stage.map.outward true (y + !₂[0, -(L.1 - L₀.1)] + !₂[0, -L₀.1]) := by
    have hsum : y + !₂[0, -(L.1 - L₀.1)] + !₂[0, -L₀.1] = y + !₂[0, -L.1] := by
      ext j; fin_cases j <;> simp [sub_eq_add_neg]; ring
    rw [hsum]
    change (d L).glued.stage.map.u ((y 0 : FloerTime), y 1) =
      m₁.stage.map.u ((((y + !₂[0, -L.1]) 0 : ℝ) : FloerTime), (y + !₂[0, -L.1]) 1)
    have hc0 : (y + !₂[0, -L.1]) 0 = y 0 := by simp
    have hc1 : (y + !₂[0, -L.1]) 1 = y 1 - L.1 := by simp [sub_eq_add_neg]
    rw [hc0, hc1]; exact (hd L).2.2.2.2.2.1 _ _ hy1
  have hEq_L₀ : (d L₀).glued.stage.map.outward true y =
      m₁.stage.map.outward true (y + !₂[0, -L₀.1]) := by
    change (d L₀).glued.stage.map.u ((y 0 : FloerTime), y 1) =
      m₁.stage.map.u ((((y + !₂[0, -L₀.1]) 0 : ℝ) : FloerTime), (y + !₂[0, -L₀.1]) 1)
    have hc0 : (y + !₂[0, -L₀.1]) 0 = y 0 := by simp
    have hc1 : (y + !₂[0, -L₀.1]) 1 = y 1 - L₀.1 := by simp [sub_eq_add_neg]
    rw [hc0, hc1]; exact (hd L₀).2.2.2.2.2.1 _ _ hy1
  simp only [FloerCylinderMap.coord, hEq_L, hEq_L₀]

private theorem core_ball_tendsto_neg {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (x : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ))
    (L₀ : Set.Icc Lmin Lmax) {y₀ : PlaneCoord}
    (hlt : y₀ 1 < -1)
    (hy₀_src : (d L₀).glued.stage.map.outward true y₀ ∈ (extChartAt T.I x).source) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : Fin n,
      Tendsto (fun L : Set.Icc Lmin Lmax =>
        chartSobolevENorm (Metric.ball y₀ r) k 2
          (fun y => (d L).glued.stage.map.coord x e y i - (d L₀).glued.stage.map.coord x e y i))
        (𝓝 L₀) (𝓝 0) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hu2_cont : Continuous (m₂.stage.map.outward true) :=
    m₂.stage.map.u.continuous.comp ((continuous_quot_mk.comp
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
  have hy₀_eq : (d L₀).glued.stage.map.outward true y₀ =
      m₂.stage.map.outward true (y₀ + !₂[0, L₀.1]) := by
    change (d L₀).glued.stage.map.u ((y₀ 0 : FloerTime), y₀ 1) =
      m₂.stage.map.u ((((y₀ + !₂[0, L₀.1]) 0 : ℝ) : FloerTime), (y₀ + !₂[0, L₀.1]) 1)
    have hc0 : (y₀ + !₂[0, L₀.1]) 0 = y₀ 0 := by simp
    have hc1 : (y₀ + !₂[0, L₀.1]) 1 = y₀ 1 + L₀.1 := by simp
    rw [hc0, hc1]; exact (hd L₀).2.2.2.2.2.2.1 _ _ (le_of_lt hlt)
  rw [hy₀_eq] at hy₀_src
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 ((isOpen_extChartAt_source x).preimage hu2_cont)
    (y₀ + !₂[0, L₀.1]) hy₀_src
  set r : ℝ := min ((-1 - y₀ 1) / 2) (r₂ / 4)
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  set U₂ : Set PlaneCoord := Metric.ball (y₀ + !₂[0, L₀.1]) (2 * r)
  have hU₂_patch : m₂.stage.map.inPatch x U₂ := fun z hz =>
    hball₂ ((Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by
        have : r ≤ r₂ / 4 := min_le_right _ _; linarith))) hz)
  have hU₂_sob : ∀ i, IsChartSobolev U₂ k 2 (fun z => m₂.stage.map.coord x e z i) :=
    m₂.stage.weighted.1 x U₂ isOpen_ball
      ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
      hU₂_patch n e
  set U₀ : Set PlaneCoord := Metric.ball y₀ (2 * r)
  have hU₀_sob : ∀ i, IsChartSobolev U₀ k 2 (fun y => m₂.stage.map.coord x e (y + !₂[0, L₀.1]) i) := by
    intro i
    have himg : (· + !₂[0, L₀.1]) '' U₀ = U₂ := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [U₀, U₂, Metric.mem_ball, dist_eq_norm] using hy
      · intro hz; refine ⟨z - !₂[0, L₀.1], ?_, sub_add_cancel _ _⟩
        simpa [U₀, U₂, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc] using hz
    obtain ⟨G, hG⟩ := hU₂_sob i
    refine ⟨fun ab y => G ab (y + !₂[0, L₀.1]), fun ab hab => ?_⟩
    have h1 := chartWeakDerivWord_translate' !₂[0, L₀.1] (chartDirectionWord ab) (himg.symm ▸ (hG ab hab).1)
    have hmp : MeasurePreserving (· + !₂[0, L₀.1])
        (volume.restrict U₀) (volume.restrict U₂) :=
      himg ▸ measurePreserving_add_right_restrict !₂[0, L₀.1] U₀
    exact ⟨h1, (hG ab hab).2.comp_measurePreserving hmp⟩
  refine ⟨r, hr, fun i => ?_⟩
  have htr := tendsto_chartSobolevENorm_translate (U := U₀) (V := Metric.ball y₀ r)
    isOpen_ball isOpen_ball
    ((isCompact_closedBall y₀ r).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
    (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith)))
    (hU₀_sob i)
  have hcont_c : Continuous (fun L : Set.Icc Lmin Lmax => (!₂[0, L.1 - L₀.1] : PlaneCoord)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact continuous_const
    · exact continuous_subtype_val.sub continuous_const
  have hcomp := htr.comp (show Tendsto (fun L : Set.Icc Lmin Lmax => (!₂[0, L.1 - L₀.1] : PlaneCoord))
      (𝓝 L₀) (𝓝 0) by
    have h0 : (!₂[(0 : ℝ), L₀.1 - L₀.1] : PlaneCoord) = 0 := by ext j; fin_cases j <;> simp
    rw [← h0]; exact hcont_c.continuousAt)
  refine hcomp.congr' (Eventually.of_forall fun L => ?_)
  refine Topo.enorm_congr ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
  have hy1 : y 1 ≤ -1 := by
    have hd1 : |y 1 - y₀ 1| < r := by
      have h1 : ‖y - y₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact lt_of_le_of_lt (abs_apply_le_norm (y - y₀) 1) h1
    have : r ≤ (-1 - y₀ 1) / 2 := min_le_left _ _
    linarith [(abs_lt.1 hd1).2]
  have hEq_L : (d L).glued.stage.map.outward true y =
      m₂.stage.map.outward true (y + !₂[0, L.1 - L₀.1] + !₂[0, L₀.1]) := by
    have hsum : y + !₂[0, L.1 - L₀.1] + !₂[0, L₀.1] = y + !₂[0, L.1] := by
      ext j; fin_cases j <;> simp [sub_eq_add_neg]; ring
    rw [hsum]
    change (d L).glued.stage.map.u ((y 0 : FloerTime), y 1) =
      m₂.stage.map.u ((((y + !₂[0, L.1]) 0 : ℝ) : FloerTime), (y + !₂[0, L.1]) 1)
    have hc0 : (y + !₂[0, L.1]) 0 = y 0 := by simp
    have hc1 : (y + !₂[0, L.1]) 1 = y 1 + L.1 := by simp
    rw [hc0, hc1]; exact (hd L).2.2.2.2.2.2.1 _ _ hy1
  have hEq_L₀ : (d L₀).glued.stage.map.outward true y =
      m₂.stage.map.outward true (y + !₂[0, L₀.1]) := by
    change (d L₀).glued.stage.map.u ((y 0 : FloerTime), y 1) =
      m₂.stage.map.u ((((y + !₂[0, L₀.1]) 0 : ℝ) : FloerTime), (y + !₂[0, L₀.1]) 1)
    have hc0 : (y + !₂[0, L₀.1]) 0 = y 0 := by simp
    have hc1 : (y + !₂[0, L₀.1]) 1 = y 1 + L₀.1 := by simp
    rw [hc0, hc1]; exact (hd L₀).2.2.2.2.2.2.1 _ _ hy1
  simp only [FloerCylinderMap.coord, hEq_L, hEq_L₀]

private def midSplitVec (m : ℕ) (w : Fin (1 + m + m) → ℝ) : ℝ × (Fin m → ℝ) × (Fin m → ℝ) :=
  (w (Fin.castAdd m (Fin.castAdd m 0)),
    fun j => w (Fin.castAdd m (Fin.natAdd 1 j)),
    fun j => w (Fin.natAdd (1 + m) j))

private def midJoinVec (m : ℕ) (s : ℝ) (v₁ v₂ : Fin m → ℝ) : Fin (1 + m + m) → ℝ :=
  Fin.addCases (Fin.addCases (fun _ => s) v₁) v₂

private theorem midSplit_join (m : ℕ) (s : ℝ) (v₁ v₂ : Fin m → ℝ) :
    midSplitVec m (midJoinVec m s v₁ v₂) = (s, v₁, v₂) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [midSplitVec, midJoinVec]
  · ext j; simp [midSplitVec, midJoinVec]
  · ext j; simp [midSplitVec, midJoinVec]

private theorem continuous_midJoinVec (m : ℕ) :
    Continuous (fun p : ℝ × (Fin m → ℝ) × (Fin m → ℝ) => midJoinVec m p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun j => ?_
  refine Fin.addCases ?_ ?_ j
  · intro j1
    refine Fin.addCases ?_ ?_ j1
    · intro _; simp only [midJoinVec, Fin.addCases_left]; exact continuous_fst
    · intro k1; simp only [midJoinVec, Fin.addCases_left, Fin.addCases_right]
      exact (continuous_apply k1).comp (continuous_fst.comp continuous_snd)
  · intro k2; simp only [midJoinVec, Fin.addCases_right]
    exact (continuous_apply k2).comp (continuous_snd.comp continuous_snd)

private def midComb (m : ℕ) (w : Fin (1 + m + m) → ℝ) : Fin m → ℝ :=
  let p := midSplitVec m w
  floerStep p.1 • p.2.1 + (1 - floerStep p.1) • p.2.2

private theorem contDiff_midComb (m : ℕ) : ContDiff ℝ ∞ (midComb m) := by
  have hp1 : ContDiff ℝ ∞ (fun w : Fin (1 + m + m) → ℝ => (midSplitVec m w).1) :=
    contDiff_apply ℝ ℝ _
  have hp2 : ContDiff ℝ ∞ (fun w : Fin (1 + m + m) → ℝ => (midSplitVec m w).2.1) :=
    contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ _
  have hp3 : ContDiff ℝ ∞ (fun w : Fin (1 + m + m) → ℝ => (midSplitVec m w).2.2) :=
    contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ _
  have hst : ContDiff ℝ ∞ (fun w => floerStep (midSplitVec m w).1) :=
    Real.smoothTransition.contDiff.comp ((hp1.add contDiff_const).div_const 2)
  exact (hst.smul hp2).add ((contDiff_const.sub hst).smul hp3)

private def midW (A : FloerTube q) (x : T.M) : Set (ℝ × (Fin (1 + A.n + A.n) → ℝ)) :=
  {z | midComb A.n z.2 ∈ A.dom (z.1 : FloerTime) ∧
    A.exp (z.1 : FloerTime) (midComb A.n z.2) ∈ (extChartAt T.I x).source}

private def midPhi (A : FloerTube q) (x : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ))
    (z : ℝ × (Fin (1 + A.n + A.n) → ℝ)) : Fin n → ℝ :=
  e (extChartAt T.I x (A.exp (z.1 : FloerTime) (midComb A.n z.2)))

private theorem midPhi_smooth (A : FloerTube q) (x : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ)) :
    IsOpen (midW A x) ∧ ContDiffOn ℝ ∞ (midPhi A x e) (midW A x) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hcomb_sm := contDiff_midComb A.n
  have hW_open : IsOpen (midW A x) := by
    have h1 : IsOpen {z : ℝ × (Fin (1 + A.n + A.n) → ℝ) | midComb A.n z.2 ∈ A.dom (z.1 : FloerTime)} :=
      A.openDom.preimage (continuous_fst.prod_mk (hcomb_sm.continuous.comp continuous_snd))
    have h2 : ContinuousOn (fun z : ℝ × (Fin (1 + A.n + A.n) → ℝ) =>
        A.exp (z.1 : FloerTime) (midComb A.n z.2))
        {z | midComb A.n z.2 ∈ A.dom (z.1 : FloerTime)} :=
      A.smoothExp.continuousOn.comp
        (continuous_fst.prod_mk (hcomb_sm.continuous.comp continuous_snd)).continuousOn fun _ hz => hz
    exact h2.isOpen_inter_preimage h1 (isOpen_extChartAt_source x)
  refine ⟨hW_open, fun z₀ hz₀ => ?_⟩
  have harg : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (1 + A.n + A.n) → ℝ))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) ∞
      (fun z : ℝ × (Fin (1 + A.n + A.n) → ℝ) => (z.1, midComb A.n z.2)) z₀ :=
    contMDiff_fst.contMDiffAt.prod_mk (hcomb_sm.contMDiff.contMDiffAt.comp z₀ contMDiff_snd.contMDiffAt)
  have hexp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (1 + A.n + A.n) → ℝ)) T.I ∞
      (fun z : ℝ × (Fin (1 + A.n + A.n) → ℝ) => A.exp (z.1 : FloerTime) (midComb A.n z.2)) z₀ :=
    (A.smoothExp.contMDiffAt (A.openDom.mem_nhds hz₀.1)).comp z₀ harg
  have hch : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (1 + A.n + A.n) → ℝ)) 𝓘(ℝ, T.E) ∞
      (fun z => extChartAt T.I x (A.exp (z.1 : FloerTime) (midComb A.n z.2))) z₀ :=
    (contMDiffAt_extChartAt' (extChartAt_source T.I x ▸ hz₀.2)).comp z₀ hexp
  have hcm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (1 + A.n + A.n) → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
      (midPhi A x e) z₀ :=
    e.contDiff.contMDiff.contMDiffAt.comp _ hch
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcm
  exact hcm.contDiffAt.contDiffWithinAt

private theorem midShiftLog_sob {p' q' : FloerEnd T} (u : FloerCylinderMap T p' q')
    (A : FloerTube q) (y₀ : PlaneCoord) (s₀ ρ r : ℝ) (hr_le : 3 * r ≤ ρ)
    (hlog : ∀ j : Fin A.n, IsChartSobolev (Metric.ball (y₀ + !₂[0, s₀]) ρ) k 2
      (fun y => A.log (y 0 : FloerTime) (u.outward true y) j)) (j : Fin A.n) :
    IsChartSobolev (Metric.ball y₀ (3 * r)) k 2
      (fun y => A.log (y 0 : FloerTime) (u.u ((y 0 : FloerTime), y 1 + s₀)) j) := by
  have hsub : (· + !₂[0, s₀]) '' Metric.ball y₀ (3 * r) ⊆ Metric.ball (y₀ + !₂[0, s₀]) ρ := by
    rintro _ ⟨y, hy, rfl⟩
    simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hy hr_le
  obtain ⟨G, hG⟩ := hlog j
  have htr_sob : IsChartSobolev (Metric.ball y₀ (3 * r)) k 2
      (fun y => A.log ((y + !₂[0, s₀]) 0 : FloerTime) (u.outward true (y + !₂[0, s₀])) j) := by
    refine ⟨fun ab y => G ab (y + !₂[0, s₀]), fun ab hab => ?_⟩
    have h1 := chartWeakDerivWord_translate' !₂[0, s₀] (chartDirectionWord ab)
      (chartWeakDerivWord_restrict' hsub (chartDirectionWord ab) (hG ab hab).1)
    have hmp := measurePreserving_add_right_restrict !₂[0, s₀] (Metric.ball y₀ (3 * r))
    exact ⟨h1, ((hG ab hab).2.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving hmp⟩
  convert htr_sob using 1
  funext y
  have hc0 : (y + !₂[0, s₀]) 0 = y 0 := by simp
  have hc1 : (y + !₂[0, s₀]) 1 = y 1 + s₀ := by simp
  change _ = A.log ((y + !₂[0, s₀]) 0 : FloerTime)
    (u.u ((((y + !₂[0, s₀]) 0 : ℝ) : FloerTime), (y + !₂[0, s₀]) 1)) j
  rw [hc0, hc1]

private def midInput {A : FloerTube q} (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (L : ℝ) (y : PlaneCoord) :
    Fin (1 + A.n + A.n) → ℝ :=
  midJoinVec A.n (y 1)
    (A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L)))
    (A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L)))

private theorem core_ball_tendsto_mid {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (x : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ))
    (L₀ : Set.Icc Lmin Lmax) {y₀ : PlaneCoord}
    (hmid : |y₀ 1| ≤ 1)
    (hy₀_src : (d L₀).glued.stage.map.outward true y₀ ∈ (extChartAt T.I x).source) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : Fin n,
      Tendsto (fun L : Set.Icc Lmin Lmax =>
        chartSobolevENorm (Metric.ball y₀ r) k 2
          (fun y => (d L).glued.stage.map.coord x e y i - (d L₀).glued.stage.map.coord x e y i))
        (𝓝 L₀) (𝓝 0) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hk4 : 4 ≤ k := le_trans (by norm_num) m₁.stage.small.1
  obtain ⟨rA, hrA_pos, hrA_dom, hrA_map⟩ := htube
  have htb0 := hrA_map L₀.1 y₀ L₀.2.1 (hmid.trans (by norm_num))
  have hmem1 : m₁.stage.map.outward true (y₀ + !₂[0, -L₀.1]) ∈ A.image ((y₀ + !₂[0, -L₀.1]) 0 : FloerTime) := by
    have hc0 : (y₀ + !₂[0, -L₀.1]) 0 = y₀ 0 := by simp
    have hc1 : (y₀ + !₂[0, -L₀.1]) 1 = y₀ 1 - L₀.1 := by simp [sub_eq_add_neg]
    change m₁.stage.map.u ((((y₀ + !₂[0, -L₀.1]) 0 : ℝ) : FloerTime), (y₀ + !₂[0, -L₀.1]) 1) ∈ _
    rw [hc0, hc1]; exact htb0.1
  have hmem2 : m₂.stage.map.outward true (y₀ + !₂[0, L₀.1]) ∈ A.image ((y₀ + !₂[0, L₀.1]) 0 : FloerTime) := by
    have hc0 : (y₀ + !₂[0, L₀.1]) 0 = y₀ 0 := by simp
    have hc1 : (y₀ + !₂[0, L₀.1]) 1 = y₀ 1 + L₀.1 := by simp
    change m₂.stage.map.u ((((y₀ + !₂[0, L₀.1]) 0 : ℝ) : FloerTime), (y₀ + !₂[0, L₀.1]) 1) ∈ _
    rw [hc0, hc1]; exact htb0.2.1
  obtain ⟨ρ₁, hρ₁, _, hlog1_sob⟩ := isChartSobolev_log_ball m₁.stage.weighted.1 hk4 hmem1
  obtain ⟨ρ₂, hρ₂, _, hlog2_sob⟩ := isChartSobolev_log_ball m₂.stage.weighted.1 hk4 hmem2
  obtain ⟨hW_open, hΦ⟩ := midPhi_smooth A x e
  have hf_L_W : (y₀ 0, midInput (A := A) m₁ m₂ L₀.1 y₀) ∈ midW A x := by
    have hcomb_eq : midComb A.n (midInput (A := A) m₁ m₂ L₀.1 y₀) =
        floerStep (y₀ 1) • A.log (y₀ 0 : FloerTime) (m₁.stage.map.u ((y₀ 0 : FloerTime), y₀ 1 - L₀.1)) +
        (1 - floerStep (y₀ 1)) • A.log (y₀ 0 : FloerTime) (m₂.stage.map.u ((y₀ 0 : FloerTime), y₀ 1 + L₀.1)) := by
      simp only [midComb, midInput, midSplit_join]
    have hnorm : ‖midComb A.n (midInput (A := A) m₁ m₂ L₀.1 y₀)‖ < rA := by
      rw [hcomb_eq]
      have hs0 : 0 ≤ floerStep (y₀ 1) := Real.smoothTransition.nonneg _
      have hs1 : floerStep (y₀ 1) ≤ 1 := Real.smoothTransition.le_one _
      calc _ ≤ floerStep (y₀ 1) * ‖A.log (y₀ 0 : FloerTime) (m₁.stage.map.u ((y₀ 0 : FloerTime), y₀ 1 - L₀.1))‖ +
            (1 - floerStep (y₀ 1)) * ‖A.log (y₀ 0 : FloerTime) (m₂.stage.map.u ((y₀ 0 : FloerTime), y₀ 1 + L₀.1))‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg (sub_nonneg.2 hs1)]
        _ < rA := by nlinarith [htb0.2.2.1, htb0.2.2.2,
            norm_nonneg (A.log (y₀ 0 : FloerTime) (m₁.stage.map.u ((y₀ 0 : FloerTime), y₀ 1 - L₀.1))),
            norm_nonneg (A.log (y₀ 0 : FloerTime) (m₂.stage.map.u ((y₀ 0 : FloerTime), y₀ 1 + L₀.1)))]
    refine ⟨hrA_dom _ _ hnorm, ?_⟩
    rw [hcomb_eq, ← preglue_outward_eq_tube_formula (hd L₀) htb0.1 htb0.2.1]
    exact hy₀_src
  obtain ⟨δW, hδW, hballW⟩ := Metric.isOpen_iff.1 hW_open (y₀ 0, midInput (A := A) m₁ m₂ L₀.1 y₀) hf_L_W
  let K : Set (ℝ × (Fin (1 + A.n + A.n) → ℝ)) := Metric.closedBall (y₀ 0, midInput (A := A) m₁ m₂ L₀.1 y₀) (δW / 2)
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKW : K ⊆ midW A x := (Metric.closedBall_subset_ball (half_lt_self hδW)).trans hballW
  have hf_joint : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
      (z.2 0, midInput (A := A) m₁ m₂ z.1.1 z.2)) (L₀, y₀) := by
    have hm1c : Continuous (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
        m₁.stage.map.u ((z.2 0 : FloerTime), z.2 1 - z.1.1)) :=
      m₁.stage.map.u.continuous.comp
        ((continuous_quot_mk.comp ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)).prod_mk
          (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).sub
            (continuous_subtype_val.comp continuous_fst)))
    have hm2c : Continuous (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
        m₂.stage.map.u ((z.2 0 : FloerTime), z.2 1 + z.1.1)) :=
      m₂.stage.map.u.continuous.comp
        ((continuous_quot_mk.comp ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)).prod_mk
          (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).add
            (continuous_subtype_val.comp continuous_fst)))
    have hl1 : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
        A.log (z.2 0 : FloerTime) (m₁.stage.map.u ((z.2 0 : FloerTime), z.2 1 - z.1.1))) (L₀, y₀) :=
      (A.smoothLog.continuousOn.continuousAt (A.openImage.mem_nhds htb0.1)).comp
        ((((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk hm1c).continuousAt)
    have hl2 : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
        A.log (z.2 0 : FloerTime) (m₂.stage.map.u ((z.2 0 : FloerTime), z.2 1 + z.1.1))) (L₀, y₀) :=
      (A.smoothLog.continuousOn.continuousAt (A.openImage.mem_nhds htb0.2.1)).comp
        ((((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk hm2c).continuousAt)
    have harg_c : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
        (z.2 1,
          A.log (z.2 0 : FloerTime) (m₁.stage.map.u ((z.2 0 : FloerTime), z.2 1 - z.1.1)),
          A.log (z.2 0 : FloerTime) (m₂.stage.map.u ((z.2 0 : FloerTime), z.2 1 + z.1.1)))) (L₀, y₀) :=
      (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).continuousAt).prod
        (hl1.prod hl2)
    exact (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).continuousAt).prod
      ((continuous_midJoinVec A.n).continuousAt.comp harg_c)
  have hev_K := hf_joint.eventually (Metric.ball_mem_nhds _ (half_pos hδW))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_K
  obtain ⟨pL, hpL, pY, hpY, hLY_K⟩ := hev_K
  obtain ⟨rY, hrY, hrY_sub⟩ := Metric.mem_nhds_iff.1 hpY
  set r : ℝ := min (min (rY / 4) (1 / 4)) (min (ρ₁ / 4) (ρ₂ / 4))
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  set U : Set PlaneCoord := Metric.ball y₀ (2 * r)
  set B : Set PlaneCoord := Metric.ball y₀ r
  have hU_sub_rY : U ⊆ Metric.ball y₀ rY := Metric.ball_subset_ball (by
    have : r ≤ rY / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith)
  have hU_band : ∀ y ∈ U, |y 1| ≤ 2 := fun y hy => by
    have h1 : ‖y - y₀‖ < 2 * r := by simpa [U, Metric.mem_ball, dist_eq_norm] using hy
    have h2 : |y 1 - y₀ 1| < 2 * r := lt_of_le_of_lt (abs_apply_le_norm (y - y₀) 1) h1
    have h3 : r ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
    rw [abs_le] at hmid ⊢
    exact ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩
  have hU_cl_cpt : IsCompact (closure U) :=
    (isCompact_closedBall y₀ (2 * r)).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  have hBU : IsChartRelCompact B U :=
    ⟨(isCompact_closedBall y₀ r).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall,
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))⟩
  have hU3_sob1 : ∀ j : Fin A.n, IsChartSobolev (Metric.ball y₀ (3 * r)) k 2
      (fun y => A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L₀.1)) j) := fun j => by
    simpa only [sub_eq_add_neg] using midShiftLog_sob m₁.stage.map A y₀ (-L₀.1) ρ₁ r
      (by have : r ≤ ρ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith) hlog1_sob j
  have hU3_sob2 : ∀ j : Fin A.n, IsChartSobolev (Metric.ball y₀ (3 * r)) k 2
      (fun y => A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L₀.1)) j) := fun j =>
    midShiftLog_sob m₂.stage.map A y₀ L₀.1 ρ₂ r
      (by have : r ≤ ρ₂ / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith) hlog2_sob j
  have hf₀_sob : ∀ j : Fin (1 + A.n + A.n), IsChartSobolev U k 2
      (fun y => midInput (A := A) m₁ m₂ L₀.1 y j) := by
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro j1
      refine Fin.addCases ?_ ?_ j1
      · intro _
        simp only [midInput, midJoinVec, Fin.addCases_left]
        exact Rows.Evaluations.isChartSobolev_of_smoothOn isOpen_ball isOpen_univ hU_cl_cpt
          subset_closure (subset_univ _)
          (fun _ => (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contDiffOn) k
      · intro j1'
        simp only [midInput, midJoinVec, Fin.addCases_left, Fin.addCases_right]
        exact ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
          (ι := Unit) (Metric.ball y₀ (3 * r)) U isOpen_ball
          (Metric.ball_subset_ball (by linarith)) k 2 (f := fun y _ => _) (fun _ => hU3_sob1 j1') ()
    · intro j2
      simp only [midInput, midJoinVec, Fin.addCases_right]
      exact ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
        (ι := Unit) (Metric.ball y₀ (3 * r)) U isOpen_ball
        (Metric.ball_subset_ball (by linarith)) k 2 (f := fun y _ => _) (fun _ => hU3_sob2 j2) ()
  have hf_tend_coord : ∀ j : Fin (1 + A.n + A.n),
      Tendsto (fun L : Set.Icc Lmin Lmax =>
        chartSobolevENorm U k 2
          (fun y => midInput (A := A) m₁ m₂ L.1 y j - midInput (A := A) m₁ m₂ L₀.1 y j))
        (𝓝 L₀) (𝓝 0) := by
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro j1
      refine Fin.addCases ?_ ?_ j1
      · intro _
        refine tendsto_const_nhds.congr fun L => ?_
        symm
        refine (Topo.enorm_congr (Eventually.of_forall fun y => ?_)).trans (Topo.enorm_zero U)
        simp only [midInput, midJoinVec, Fin.addCases_left, sub_self]
      · intro j1'
        have htr := tendsto_chartSobolevENorm_translate
          (U := Metric.ball y₀ (3 * r)) (V := U) isOpen_ball isOpen_ball hU_cl_cpt
          (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith)))
          (hU3_sob1 j1')
        have hcont_c : Continuous (fun L : Set.Icc Lmin Lmax => (!₂[0, -(L.1 - L₀.1)] : PlaneCoord)) := by
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
          fin_cases j
          · exact continuous_const
          · exact (continuous_subtype_val.sub continuous_const).neg
        have hcomp := htr.comp (show Tendsto (fun L : Set.Icc Lmin Lmax => (!₂[0, -(L.1 - L₀.1)] : PlaneCoord))
            (𝓝 L₀) (𝓝 0) by
          have h0 : (!₂[(0 : ℝ), -(L₀.1 - L₀.1)] : PlaneCoord) = 0 := by ext m; fin_cases m <;> simp
          rw [← h0]; exact hcont_c.continuousAt)
        refine hcomp.congr' (Eventually.of_forall fun L => ?_)
        refine Topo.enorm_congr (Eventually.of_forall fun y => ?_)
        simp only [midInput, midJoinVec, Fin.addCases_left, Fin.addCases_right]
        have hc0 : (y + !₂[0, -(L.1 - L₀.1)]) 0 = y 0 := by simp
        have hc1 : (y + !₂[0, -(L.1 - L₀.1)]) 1 - L₀.1 = y 1 - L.1 := by simp; ring
        rw [hc0, hc1]
    · intro j2
      have htr := tendsto_chartSobolevENorm_translate
        (U := Metric.ball y₀ (3 * r)) (V := U) isOpen_ball isOpen_ball hU_cl_cpt
        (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith)))
        (hU3_sob2 j2)
      have hcont_c : Continuous (fun L : Set.Icc Lmin Lmax => (!₂[0, L.1 - L₀.1] : PlaneCoord)) := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
        fin_cases j
        · exact continuous_const
        · exact continuous_subtype_val.sub continuous_const
      have hcomp := htr.comp (show Tendsto (fun L : Set.Icc Lmin Lmax => (!₂[0, L.1 - L₀.1] : PlaneCoord))
          (𝓝 L₀) (𝓝 0) by
        have h0 : (!₂[(0 : ℝ), L₀.1 - L₀.1] : PlaneCoord) = 0 := by ext m; fin_cases m <;> simp
        rw [← h0]; exact hcont_c.continuousAt)
      refine hcomp.congr' (Eventually.of_forall fun L => ?_)
      refine Topo.enorm_congr (Eventually.of_forall fun y => ?_)
      simp only [midInput, midJoinVec, Fin.addCases_right]
      have hc0 : (y + !₂[0, L.1 - L₀.1]) 0 = y 0 := by simp
      have hc1 : (y + !₂[0, L.1 - L₀.1]) 1 + L₀.1 = y 1 + L.1 := by simp; ring
      rw [hc0, hc1]
  have hf_sum_tend : Tendsto (fun L : Set.Icc Lmin Lmax =>
      ∑ j : Fin (1 + A.n + A.n), chartSobolevENorm U k 2
        (fun y => midInput (A := A) m₁ m₂ L.1 y j - midInput (A := A) m₁ m₂ L₀.1 y j))
      (𝓝 L₀) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ fun j _ => hf_tend_coord j
  have hf_cont_on : ∀ L : Set.Icc Lmin Lmax, ContinuousOn (midInput (A := A) m₁ m₂ L.1) U := fun L => by
    intro y hy
    have htb := hrA_map L.1 y L.2.1 (hU_band y hy)
    have hm1c : Continuous (fun z : PlaneCoord => m₁.stage.map.u ((z 0 : FloerTime), z 1 - L.1)) :=
      m₁.stage.map.u.continuous.comp
        ((continuous_quot_mk.comp (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
          ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.sub continuous_const))
    have hm2c : Continuous (fun z : PlaneCoord => m₂.stage.map.u ((z 0 : FloerTime), z 1 + L.1)) :=
      m₂.stage.map.u.continuous.comp
        ((continuous_quot_mk.comp (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
          ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const))
    have hl1 : ContinuousAt (fun z : PlaneCoord =>
        A.log (z 0 : FloerTime) (m₁.stage.map.u ((z 0 : FloerTime), z 1 - L.1))) y :=
      (A.smoothLog.continuousOn.continuousAt (A.openImage.mem_nhds htb.1)).comp
        (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk hm1c).continuousAt)
    have hl2 : ContinuousAt (fun z : PlaneCoord =>
        A.log (z 0 : FloerTime) (m₂.stage.map.u ((z 0 : FloerTime), z 1 + L.1))) y :=
      (A.smoothLog.continuousOn.continuousAt (A.openImage.mem_nhds htb.2.1)).comp
        (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk hm2c).continuousAt)
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuous_midJoinVec A.n).continuousAt.comp
      ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousAt.prod (hl1.prod hl2))
  have hL₀_mem_pL : pL L₀ := hpL.self_of_nhds
  have hΦ_eq : ∀ (L : Set.Icc Lmin Lmax) (y : PlaneCoord), y ∈ B →
      ∀ i : Fin n, midPhi A x e (y 0, midInput (A := A) m₁ m₂ L.1 y) i = (d L).glued.stage.map.coord x e y i := by
    intro L y hy i
    have htb := hrA_map L.1 y L.2.1 (hU_band y (hBU.2 (subset_closure hy)))
    have hcomb_eq : midComb A.n (midInput (A := A) m₁ m₂ L.1 y) =
        floerStep (y 1) • A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L.1)) +
        (1 - floerStep (y 1)) • A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L.1)) := by
      simp only [midComb, midInput, midSplit_join]
    simp only [midPhi, hcomb_eq, ← preglue_outward_eq_tube_formula (hd L) htb.1 htb.2.1,
      FloerCylinderMap.coord]
  refine ⟨r, hr, fun i => ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨εr, hεr_pos, hεr_le⟩ : ∃ εr : ℝ, 0 < εr ∧ ENNReal.ofReal εr ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  obtain ⟨η, hη, hcomp⟩ := comp_enorm_tendsto hk4 isOpen_ball hU_cl_cpt isOpen_ball hBU
    hW_open hKc hKW (midPhi A x e) hΦ (midInput (A := A) m₁ m₂ L₀.1) (hf_cont_on L₀)
    (fun y hy => Metric.ball_subset_closedBall (hLY_K hL₀_mem_pL (hrY_sub (hU_sub_rY hy))))
    hf₀_sob hεr_pos
  have hev_norm := (ENNReal.tendsto_nhds_zero.1 hf_sum_tend) (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.2 hη)
  filter_upwards [hpL, hev_norm] with L hLp hLnorm
  have hres := (hcomp (midInput (A := A) m₁ m₂ L.1) (hf_cont_on L)
    (fun y hy => Metric.ball_subset_closedBall (hLY_K hLp (hrY_sub (hU_sub_rY hy))))
    hLnorm).2
  have hcongr : chartSobolevENorm B k 2
      (fun y => (d L).glued.stage.map.coord x e y i - (d L₀).glued.stage.map.coord x e y i) =
      chartSobolevENorm B k 2
        (fun y => midPhi A x e (y 0, midInput (A := A) m₁ m₂ L.1 y) i -
          midPhi A x e (y 0, midInput (A := A) m₁ m₂ L₀.1 y) i) := by
    refine Topo.enorm_congr ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    rw [hΦ_eq L y hy i, hΦ_eq L₀ y hy i]
  rw [hcongr]
  have hsingle := Finset.single_le_sum
    (f := fun j => chartSobolevENorm B k 2
      (fun y => midPhi A x e (y 0, midInput (A := A) m₁ m₂ L.1 y) j -
        midPhi A x e (y 0, midInput (A := A) m₁ m₂ L₀.1 y) j))
    (fun _ _ => zero_le _) (Finset.mem_univ i)
  exact (hsingle.trans hres.le).trans hεr_le

/-- Local `W^{k,2}` convergence around any point `y₀ ∈ closure V` for pregluing maps. -/
private theorem core_ball_tendsto {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (x : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ))
    (L₀ : Set.Icc Lmin Lmax) {y₀ : PlaneCoord}
    (hy₀_src : (d L₀).glued.stage.map.outward true y₀ ∈ (extChartAt T.I x).source) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : Fin n,
      Tendsto (fun L : Set.Icc Lmin Lmax =>
        chartSobolevENorm (Metric.ball y₀ r) k 2
          (fun y => (d L).glued.stage.map.coord x e y i - (d L₀).glued.stage.map.coord x e y i))
        (𝓝 L₀) (𝓝 0) := by
  by_cases hgt : 1 < y₀ 1
  · exact core_ball_tendsto_pos d hd x e L₀ hgt hy₀_src
  · by_cases hlt : y₀ 1 < -1
    · exact core_ball_tendsto_neg d hd x e L₀ hlt hy₀_src
    · exact core_ball_tendsto_mid htube d hd x e L₀ (abs_le.2 ⟨not_lt.1 hlt, not_lt.1 hgt⟩) hy₀_src

private theorem isChartSobolev_sub_2 {V : Set PlaneCoord} (hV : IsOpen V) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev V k 2 f) (hg : IsChartSobolev V k 2 g) :
    IsChartSobolev V k 2 (fun z => f z - g z) := by
  obtain ⟨Gf, hGf⟩ := hf
  obtain ⟨Gg, hGg⟩ := hg
  exact ⟨fun ab z => Gf ab z - Gg ab z, fun ab hab =>
    ⟨Topo.word_sub hV _ _ _ _ _ (hGf ab hab).1 (hGg ab hab).1, (hGf ab hab).2.sub (hGg ab hab).2⟩⟩

private theorem enorm_add_le_2 {V : Set PlaneCoord} (hV : IsOpen V) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev V k 2 f) (hg : IsChartSobolev V k 2 g) :
    chartSobolevENorm V k 2 (fun z => f z + g z) ≤
      chartSobolevENorm V k 2 f + chartSobolevENorm V k 2 g := by
  have hf_ne : chartSobolevENorm V k 2 f ≠ ⊤ :=
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hV hf
  have hg_ne : chartSobolevENorm V k 2 g ≠ ⊤ :=
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hV hg
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      chartSobolevENorm V k 2 (fun z => f z + g z) ≤
        chartSobolevENorm V k 2 f + chartSobolevENorm V k 2 g + ENNReal.ofReal (2 * ε) := by
    intro ε hε
    set a : ℝ := (chartSobolevENorm V k 2 f).toReal + ε
    set b : ℝ := (chartSobolevENorm V k 2 g).toReal + ε
    have ha : 0 < a := by dsimp [a]; linarith [ENNReal.toReal_nonneg (a := chartSobolevENorm V k 2 f)]
    have hb : 0 < b := by dsimp [b]; linarith [ENNReal.toReal_nonneg (a := chartSobolevENorm V k 2 g)]
    have hpow_f_lt : chartSobolevNormPow V k 2 f < ENNReal.ofReal (a ^ 2) := by
      have h1 : chartSobolevENorm V k 2 f < ENNReal.ofReal a := by
        rw [← ENNReal.ofReal_toReal hf_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff ha).2 (by dsimp [a]; linarith)
      have h2 := ENNReal.rpow_lt_rpow h1 (show (0 : ℝ) < 2 by norm_num)
      have h3 : (chartSobolevENorm V k 2 f) ^ (2 : ℝ) = chartSobolevNormPow V k 2 f := by
        unfold chartSobolevENorm
        rw [← ENNReal.rpow_mul]; norm_num
      rw [h3, ENNReal.ofReal_rpow_of_pos ha] at h2
      simpa only [Real.rpow_two] using h2
    have hpow_g_lt : chartSobolevNormPow V k 2 g < ENNReal.ofReal (b ^ 2) := by
      have h1 : chartSobolevENorm V k 2 g < ENNReal.ofReal b := by
        rw [← ENNReal.ofReal_toReal hg_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hb).2 (by dsimp [b]; linarith)
      have h2 := ENNReal.rpow_lt_rpow h1 (show (0 : ℝ) < 2 by norm_num)
      have h3 : (chartSobolevENorm V k 2 g) ^ (2 : ℝ) = chartSobolevNormPow V k 2 g := by
        unfold chartSobolevENorm
        rw [← ENNReal.rpow_mul]; norm_num
      rw [h3, ENNReal.ofReal_rpow_of_pos hb] at h2
      simpa only [Real.rpow_two] using h2
    obtain ⟨Gf, hGf, hJf⟩ : ∃ Gf, ∃ _ : HasChartWeakJet V k 2 f Gf, chartJetNormPow V k 2 Gf < ENNReal.ofReal (a ^ 2) := by
      simpa only [chartSobolevNormPow, iInf_lt_iff] using hpow_f_lt
    obtain ⟨Gg, hGg, hJg⟩ : ∃ Gg, ∃ _ : HasChartWeakJet V k 2 g Gg, chartJetNormPow V k 2 Gg < ENNReal.ofReal (b ^ 2) := by
      simpa only [chartSobolevNormPow, iInf_lt_iff] using hpow_g_lt
    have hjet : HasChartWeakJet V k 2 (fun z => f z + g z) (fun ab z => Gf ab z + Gg ab z) :=
      fun ab hab => ⟨Topo.word_add hV _ _ _ _ _ (hGf ab hab).1 (hGg ab hab).1,
        (hGf ab hab).2.add (hGg ab hab).2⟩
    set c₁ : ℝ := 1 + b / a
    set c₂ : ℝ := 1 + a / b
    have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
    have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
    have hpw : ∀ ab y, ENNReal.ofReal ((Gf ab y + Gg ab y) ^ 2) ≤
        ENNReal.ofReal c₁ * ENNReal.ofReal ((Gf ab y) ^ 2) +
        ENNReal.ofReal c₂ * ENNReal.ofReal ((Gg ab y) ^ 2) := fun ab y => by
      rw [← ENNReal.ofReal_mul hc₁.le, ← ENNReal.ofReal_mul hc₂.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : 0 ≤ (Real.sqrt (b / a) * Gf ab y - Real.sqrt (a / b) * Gg ab y) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ ha.ne', div_self hb.ne', Real.sqrt_one]
      have ha' := Real.sq_sqrt (show 0 ≤ b / a by positivity)
      have hb' := Real.sq_sqrt (show 0 ≤ a / b by positivity)
      have h1 : (Real.sqrt (b / a) * Gf ab y - Real.sqrt (a / b) * Gg ab y) ^ 2 =
          (b / a) * (Gf ab y) ^ 2 - 2 * Gf ab y * Gg ab y + (a / b) * (Gg ab y) ^ 2 := by
        calc (Real.sqrt (b / a) * Gf ab y - Real.sqrt (a / b) * Gg ab y) ^ 2
            = (Real.sqrt (b / a)) ^ 2 * (Gf ab y) ^ 2 -
              2 * (Real.sqrt (b / a) * Real.sqrt (a / b)) * Gf ab y * Gg ab y +
              (Real.sqrt (a / b)) ^ 2 * (Gg ab y) ^ 2 := by ring
          _ = (b / a) * (Gf ab y) ^ 2 - 2 * Gf ab y * Gg ab y + (a / b) * (Gg ab y) ^ 2 := by
              rw [ha', hb', hmul]; ring
      dsimp [c₁, c₂]; linarith
    have hpow_le : chartJetNormPow V k 2 (fun ab z => Gf ab z + Gg ab z) ≤ ENNReal.ofReal ((a + b) ^ 2) := by
      rw [Tube.jetPow_eq]
      have hsum : (∑ ab ∈ chartMultiIndices k, ∫⁻ y in V, ENNReal.ofReal ((Gf ab y + Gg ab y) ^ 2)) ≤
          ENNReal.ofReal c₁ * chartJetNormPow V k 2 Gf + ENNReal.ofReal c₂ * chartJetNormPow V k 2 Gg := by
        rw [Tube.jetPow_eq, Tube.jetPow_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ab hab => ?_
        have hmf : AEMeasurable (fun y => ENNReal.ofReal ((Gf ab y) ^ 2)) (volume.restrict V) :=
          ((hGf ab hab).2.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
        refine (lintegral_mono (hpw ab)).trans ?_
        rw [lintegral_add_left' (hmf.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine hsum.trans ((add_le_add (mul_le_mul_left' hJf.le _) (mul_le_mul_left' hJg.le _)).trans_eq ?_)
      rw [← ENNReal.ofReal_mul hc₁.le, ← ENNReal.ofReal_mul hc₂.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp [c₁, c₂]; field_simp [ha.ne', hb.ne']; ring
    have hnn : 0 ≤ a + b := by positivity
    refine (Tube.enorm_le_jet hjet).trans ((ENNReal.rpow_le_rpow hpow_le (by norm_num)).trans_eq ?_)
    have hsq_half : (ENNReal.ofReal ((a + b) ^ 2)) ^ (1 / (2 : ℝ)) = ENNReal.ofReal (a + b) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_two (a + b),
        ← Real.rpow_mul hnn]
      norm_num
    rw [hsq_half]
    have hab_eq : a + b = (chartSobolevENorm V k 2 f).toReal + (chartSobolevENorm V k 2 g).toReal + 2 * ε := by
      dsimp [a, b]; ring
    have hnn_sum : 0 ≤ (chartSobolevENorm V k 2 f).toReal + (chartSobolevENorm V k 2 g).toReal :=
      add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [hab_eq, ENNReal.ofReal_add hnn_sum (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hf_ne, ENNReal.ofReal_toReal hg_ne]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδr : 0 < (δ : ℝ) / 2 := half_pos (NNReal.coe_pos.2 hδ)
  refine (hle_eps ((δ : ℝ) / 2) hδr).trans ?_
  have h2 : 2 * ((δ : ℝ) / 2) = (δ : ℝ) := by ring
  rw [h2, ENNReal.ofReal_coe_nnreal]

private theorem isOpen_preimage_core {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (a : FloerCylinderMap T p r) (ha : a.weighted k δ) (x : T.M)
    (V : Set PlaneCoord) (hV : IsOpen V) (hVc : IsCompact (closure V)) (haV : a.inPatch x V)
    (n : ℕ) (e : T.E ≃L[ℝ] (Fin n → ℝ)) (ε : ℝ) (_hε : 0 < ε) :
    IsOpen {L : Set.Icc Lmin Lmax | (d L).glued.stage.map.inPatch x V ∧
      ∀ i, chartSobolevENorm V k 2
        (fun y => (d L).glued.stage.map.coord x e y i - a.coord x e y i) < ENNReal.ofReal ε} := by
  rw [isOpen_iff_mem_nhds]
  intro L₀ hL₀
  obtain ⟨hpatch₀, hnorm₀⟩ := hL₀
  -- Step 1: `inPatch x V` holds for `L` near `L₀` by joint continuity + compactness of `closure V`.
  have hcont_out := continuous_preglue_outward htube d hd
  have hev_patch : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, (d L).glued.stage.map.inPatch x V := by
    refine hVc.eventually_forall_of_forall_eventually fun y hy => ?_
    exact (hcont_out.continuousAt (x := (L₀, y))).eventually
      ((isOpen_extChartAt_source x).mem_nhds (hpatch₀ hy))
  -- Step 2: Finite cover of `closure V` by balls with local `W^{k,2}` convergence.
  have hballs : ∀ y ∈ closure V, ∃ r : ℝ, 0 < r ∧ ∀ i : Fin n,
      Tendsto (fun L : Set.Icc Lmin Lmax =>
        chartSobolevENorm (Metric.ball y r) k 2
          (fun z => (d L).glued.stage.map.coord x e z i - (d L₀).glued.stage.map.coord x e z i))
        (𝓝 L₀) (𝓝 0) := fun y hy =>
    core_ball_tendsto htube d hd x e L₀ (hpatch₀ hy)
  choose rad hrad_pos hrad_tend using hballs
  have hcov_all : closure V ⊆ ⋃ (y : closure V), Metric.ball y.1 (rad y.1 y.2) := fun y hy =>
    Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hrad_pos y hy)⟩
  obtain ⟨s, hs_cov⟩ := hVc.elim_finite_subcover (fun y : closure V => Metric.ball y.1 (rad y.1 y.2))
    (fun _ => isOpen_ball) hcov_all
  have hV_cov : V ⊆ ⋃ j : s, Metric.ball j.1.1 (rad j.1.1 j.1.2) := by
    intro y hy
    obtain ⟨u, hu_mem, hy_ball⟩ := Set.mem_iUnion₂.1 (hs_cov (subset_closure hy))
    exact Set.mem_iUnion.2 ⟨⟨u, hu_mem⟩, hy_ball⟩
  have hdiff_tend : ∀ i : Fin n,
      Tendsto (fun L : Set.Icc Lmin Lmax =>
        chartSobolevENorm V k 2
          (fun z => (d L).glued.stage.map.coord x e z i - (d L₀).glued.stage.map.coord x e z i))
        (𝓝 L₀) (𝓝 0) := by
    intro i
    have hsum_tend : Tendsto (fun L : Set.Icc Lmin Lmax =>
        ((chartMultiIndices k).card : ℝ≥0∞) *
          ∑ j : s, chartSobolevENorm (Metric.ball j.1.1 (rad j.1.1 j.1.2)) k 2
            (fun z => (d L).glued.stage.map.coord x e z i - (d L₀).glued.stage.map.coord x e z i))
        (𝓝 L₀) (𝓝 0) := by
      have h1 : Tendsto (fun L : Set.Icc Lmin Lmax =>
          ∑ j : s, chartSobolevENorm (Metric.ball j.1.1 (rad j.1.1 j.1.2)) k 2
            (fun z => (d L).glued.stage.map.coord x e z i - (d L₀).glued.stage.map.coord x e z i))
          (𝓝 L₀) (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finset_sum (Finset.univ : Finset s) fun (j : s) _ => hrad_tend j.1.1 j.1.2 i
      simpa only [mul_zero] using
        ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top) h1
          (Or.inr (ENNReal.natCast_ne_top _))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [hev_patch] with L hLp
    have hsobL := (d L).glued.stage.weighted.1 x V hV hVc hLp n e i
    have hsob0 := (d L₀).glued.stage.weighted.1 x V hV hVc hpatch₀ n e i
    have hsob_diff : IsChartSobolev V k 2
        (fun z => (d L).glued.stage.map.coord x e z i - (d L₀).glued.stage.map.coord x e z i) :=
      isChartSobolev_sub_2 hV hsobL hsob0
    exact enorm_le_sum_cover hV (fun _ => isOpen_ball) hV_cov hsob_diff
  have hev_all : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀,
      ∀ i : Fin n, chartSobolevENorm V k 2
        (fun z => (d L).glued.stage.map.coord x e z i - a.coord x e z i) < ENNReal.ofReal ε := by
    rw [Filter.eventually_all]
    intro i
    have hlt_i : chartSobolevENorm V k 2
        (fun z => (d L₀).glued.stage.map.coord x e z i - a.coord x e z i) < ENNReal.ofReal ε :=
      hnorm₀ i
    have hgap_pos : 0 < ENNReal.ofReal ε - chartSobolevENorm V k 2
        (fun z => (d L₀).glued.stage.map.coord x e z i - a.coord x e z i) :=
      tsub_pos_of_lt hlt_i
    have hev_i := (hdiff_tend i).eventually (isOpen_Iio.mem_nhds hgap_pos)
    filter_upwards [hev_patch, hev_i] with L hLp hLi
    have hsobL := (d L).glued.stage.weighted.1 x V hV hVc hLp n e i
    have hsob0 := (d L₀).glued.stage.weighted.1 x V hV hVc hpatch₀ n e i
    have hsoba := ha.1 x V hV hVc haV n e i
    have hdiff1 := isChartSobolev_sub_2 hV hsobL hsob0
    have hdiff2 := isChartSobolev_sub_2 hV hsob0 hsoba
    have htri := enorm_add_le_2 hV hdiff1 hdiff2
    have heq_f : (fun z => ((d L).glued.stage.map.coord x e z i - (d L₀).glued.stage.map.coord x e z i) +
        ((d L₀).glued.stage.map.coord x e z i - a.coord x e z i)) =
        fun z => (d L).glued.stage.map.coord x e z i - a.coord x e z i := by
      funext z; ring
    rw [heq_f] at htri
    exact lt_of_le_of_lt htri (lt_tsub_iff_right.1 hLi)
  filter_upwards [hev_patch, hev_all] with L hLp hLa
  exact ⟨hLp, hLa⟩

/-! ### Part 4: Main stage continuity theorem -/

/-- The pregluing stage curve `L ↦ preglueStage d hd L` is continuous into
`(FloerStage T p r k δ (preglueRadius m₁ m₂ Lmax), FloerStage.standard T p r k δ _)`. -/
theorem continuous_preglueStage {A : FloerTube q} {Lmin Lmax : ℝ}
    (hm : m₁.stage.path.matches m₂.stage.path)
    (hLmin : max (m₁.R : ℝ) (m₂.R : ℝ) + 2 ≤ Lmin)
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) :
    @Continuous (Set.Icc Lmin Lmax) (FloerStage T p r k δ (preglueRadius m₁ m₂ Lmax))
      inferInstance (FloerStage.standard T p r k δ (preglueRadius m₁ m₂ Lmax))
      (preglueStage d hd) := by
  obtain ⟨Bp, Np, hNp, hp_end⟩ := m₁.stage.weighted.2 true
  obtain ⟨Br, Nr, hNr, hr_end⟩ := m₂.stage.weighted.2 false
  let B_ends : ∀ b : Bool, FloerTube (floerOrbitAt p r b) := fun b =>
    match b with
    | true => Bp
    | false => Br
  set cut : ℝ := max (max Np Nr) 0 + max Lmax 0 + 3
  have hcut_nn : 0 ≤ cut := by
    dsimp [cut]
    linarith [le_max_right (max Np Nr) 0, le_max_right Lmax 0]
  have htop_eq := (floerTopologyAnalysis T p r k δ).2 (preglueRadius m₁ m₂ Lmax) B_ends cut hcut_nn
  rw [← htop_eq, FloerStage.topology, continuous_induced_rng, continuous_generateFrom_iff]
  rintro _ hb
  cases hb with
  | h a x j K hKc hKv ε _ =>
    exact isOpen_preimage_h hLmin d hd a x j K hKc hKv ε
  | j a x v j K hKc hKv ε _ =>
    exact isOpen_preimage_j hm hLmin d hd a x v j K hKc hKv ε
  | core a ha x V hV hVc haV n e ε hε =>
    exact isOpen_preimage_core htube d hd a ha x V hV hVc haV n e ε hε
  | tail a _ b B hB N hN _ ε hε =>
    cases b with
    | true =>
      have hBeq : B = Bp := Set.mem_singleton_iff.1 hB
      rw [hBeq]
      exact isOpen_preimage_tail hLmin d hd Bp Np hNp hp_end Br Nr hNr hr_end a true N hN ε hε
    | false =>
      have hBeq : B = Br := Set.mem_singleton_iff.1 hB
      rw [hBeq]
      exact isOpen_preimage_tail hLmin d hd Bp Np hNp hp_end Br Nr hNr hr_end a false N hN ε hε

end PreglueStage

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

end

