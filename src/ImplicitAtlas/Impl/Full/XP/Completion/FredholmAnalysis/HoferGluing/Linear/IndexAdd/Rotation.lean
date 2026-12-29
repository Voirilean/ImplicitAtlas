import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.RotationBase
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic

/-!
# `SO(2)` rotation Banach equivalences for linear excision ([FH93, Prop. 9])

Given `nd : NeckGluingData T p q r k δ`, constructs `RotationSystem nd` with complete weighted
Banach models `(W₁, Y₁, D₁)`, `(W₂, Y₂, D₂)`, `(W₃, Y₃, D₃)`, `(Wq, Yq, Dq)` sharing the cutoff
`nd.R` and endpoint tubes `(Ap, Aq, Ar)`, and `SO(2)` rotation isomorphisms
`Φ : W₁ × W₂ ≃L[ℝ] W₃ × Wq` and `Ψ : Y₁ × Y₂ ≃L[ℝ] Y₃ × Yq`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff ENNReal

/-- Complete weighted models for `nd` together with the `SO(2)` rotation Banach equivalences
`Φ : W₁ × W₂ ≃L[ℝ] W₃ × Wq` and `Ψ : Y₁ × Y₂ ≃L[ℝ] Y₃ × Yq`. -/
structure RotationSystem {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) : Type 1 where
  W₁ : Type
  Y₁ : Type
  W₂ : Type
  Y₂ : Type
  W₃ : Type
  Y₃ : Type
  Wq : Type
  Yq : Type
  nW₁ : NormedAddCommGroup W₁
  sW₁ : NormedSpace ℝ W₁
  cW₁ : CompleteSpace W₁
  nY₁ : NormedAddCommGroup Y₁
  sY₁ : NormedSpace ℝ Y₁
  cY₁ : CompleteSpace Y₁
  nW₂ : NormedAddCommGroup W₂
  sW₂ : NormedSpace ℝ W₂
  cW₂ : CompleteSpace W₂
  nY₂ : NormedAddCommGroup Y₂
  sY₂ : NormedSpace ℝ Y₂
  cY₂ : CompleteSpace Y₂
  nW₃ : NormedAddCommGroup W₃
  sW₃ : NormedSpace ℝ W₃
  cW₃ : CompleteSpace W₃
  nY₃ : NormedAddCommGroup Y₃
  sY₃ : NormedSpace ℝ Y₃
  cY₃ : CompleteSpace Y₃
  nWq : NormedAddCommGroup Wq
  sWq : NormedSpace ℝ Wq
  cWq : CompleteSpace Wq
  nYq : NormedAddCommGroup Yq
  sYq : NormedSpace ℝ Yq
  cYq : CompleteSpace Yq
  ms₁ : FloerSourceModel nd.s₁.includeData.1 W₁
  mt₁ : FloerTargetModel nd.s₁.includeData.1 Y₁
  ms₂ : FloerSourceModel nd.s₂.includeData.1 W₂
  mt₂ : FloerTargetModel nd.s₂.includeData.1 Y₂
  ms₃ : FloerSourceModel nd.s₃.includeData.1 W₃
  mt₃ : FloerTargetModel nd.s₃.includeData.1 Y₃
  msq : FloerSourceModel nd.sq.includeData.1 Wq
  mtq : FloerTargetModel nd.sq.includeData.1 Yq
  D₁ : W₁ →L[ℝ] Y₁
  D₂ : W₂ →L[ℝ] Y₂
  D₃ : W₃ →L[ℝ] Y₃
  Dq : Wq →L[ℝ] Yq
  hD₁ : IsFloerLinearizationOn ms₁ mt₁ D₁
  hD₂ : IsFloerLinearizationOn ms₂ mt₂ D₂
  hD₃ : IsFloerLinearizationOn ms₃ mt₃ D₃
  hDq : IsFloerLinearizationOn msq mtq Dq
  fred₁ : fredholmCondition D₁
  fred₂ : fredholmCondition D₂
  fred₃ : fredholmCondition D₃
  fredq : fredholmCondition Dq
  cut₁ : ms₁.choice.cut = (nd.R : ℝ)
  cut₂ : ms₂.choice.cut = (nd.R : ℝ)
  cut₃ : ms₃.choice.cut = (nd.R : ℝ)
  cutq : msq.choice.cut = (nd.R : ℝ)
  tcut₁ : mt₁.choice.cut = (nd.R : ℝ)
  tcut₂ : mt₂.choice.cut = (nd.R : ℝ)
  tcut₃ : mt₃.choice.cut = (nd.R : ℝ)
  tcutq : mtq.choice.cut = (nd.R : ℝ)
  Φ : (W₁ × W₂) ≃L[ℝ] (W₃ × Wq)
  Ψ : (Y₁ × Y₂) ≃L[ℝ] (Y₃ × Yq)
  Φ_rep : ∀ w₁ w₂ ξ₁ ξ₂, ms₁.rel w₁ ξ₁ → ms₂.rel w₂ ξ₂ →
    ms₃.rel (Φ (w₁, w₂)).1 (rotFwd₁ ξ₁ ξ₂) ∧ msq.rel (Φ (w₁, w₂)).2 (rotFwd₂ ξ₁ ξ₂)
  Φ_symm_rep : ∀ w₃ wq ξ₃ ξq, ms₃.rel w₃ ξ₃ → msq.rel wq ξq →
    ms₁.rel (Φ.symm (w₃, wq)).1 (rotInv₁ ξ₃ ξq) ∧ ms₂.rel (Φ.symm (w₃, wq)).2 (rotInv₂ ξ₃ ξq)
  Ψ_rep : ∀ y₁ y₂ η₁ η₂, mt₁.rel y₁ η₁ → mt₂.rel y₂ η₂ →
    mt₃.rel (Ψ (y₁, y₂)).1 (rotFwd₁ η₁ η₂) ∧ mtq.rel (Ψ (y₁, y₂)).2 (rotFwd₂ η₁ η₂)
  Ψ_symm_rep : ∀ y₃ yq η₃ ηq, mt₃.rel y₃ η₃ → mtq.rel yq ηq →
    mt₁.rel (Ψ.symm (y₃, yq)).1 (rotInv₁ η₃ ηq) ∧ mt₂.rel (Ψ.symm (y₃, yq)).2 (rotInv₂ η₃ ηq)

attribute [instance] RotationSystem.nW₁ RotationSystem.sW₁ RotationSystem.cW₁
  RotationSystem.nY₁ RotationSystem.sY₁ RotationSystem.cY₁
  RotationSystem.nW₂ RotationSystem.sW₂ RotationSystem.cW₂
  RotationSystem.nY₂ RotationSystem.sY₂ RotationSystem.cY₂
  RotationSystem.nW₃ RotationSystem.sW₃ RotationSystem.cW₃
  RotationSystem.nY₃ RotationSystem.sY₃ RotationSystem.cY₃
  RotationSystem.nWq RotationSystem.sWq RotationSystem.cWq
  RotationSystem.nYq RotationSystem.sYq RotationSystem.cYq

/-! ### Carrier-preservation helpers (independent of Banach models) -/

private theorem inTube_of_const_ends {T : FloerTarget} {a b' : FloerEnd T} {N : ℝ}
    (hN0 : 0 < N) (u : FloerCylinderMap T a b')
    (Au : ∀ b : Bool, FloerTube (floerOrbitAt a b' b))
    (hconst : ∀ y : PlaneCoord, N ≤ |y 1| →
      u.outward true y = if 0 ≤ y 1 then a.loop (y 0 : FloerTime) else b'.loop (y 0 : FloerTime)) :
    ∀ b : Bool, u.inTube b (Au b) N := by
  intro b y hy
  have hy_pos : 0 < y 1 := lt_of_lt_of_le hN0 hy
  have hloop : u.outward b y = (floerOrbitAt a b' b).loop (y 0 : FloerTime) := by
    cases b with
    | true =>
      have hc := hconst y (by rw [abs_of_pos hy_pos]; exact hy)
      rwa [if_pos hy_pos.le] at hc
    | false =>
      have hc := hconst (FloerEndMap.Tube.pt (y 0) (-(y 1)))
        (by simp only [FloerEndMap.Tube.pt_one, abs_neg, abs_of_pos hy_pos]; exact hy)
      simp only [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one,
        ↓reduceIte, Bool.false_eq_true, if_neg (by linarith : ¬(0 ≤ -(y 1)))] at hc ⊢
      exact hc
  rw [hloop]
  simpa [(Au b).center] using ((Au b).log_exp (y 0 : FloerTime) 0 ((Au b).zero _)).1

private theorem outward_false_eq_of_le_two {T : FloerTarget} {a₁ b₁ a₂ b₂ : FloerEnd T} {N : ℝ}
    (hN4 : 4 ≤ N) (u₁ : FloerCylinderMap T a₁ b₁) (u₂ : FloerCylinderMap T a₂ b₂)
    (h : ∀ y : PlaneCoord, y 1 ≤ 2 → u₁.outward true y = u₂.outward true y) :
    ∀ y ∈ endStrip N, u₁.outward false y = u₂.outward false y := by
  intro y hy
  have h1 : N < y 1 := hy
  have hneg : (FloerEndMap.Tube.pt (y 0) (-(y 1))) 1 ≤ 2 := by
    simp only [FloerEndMap.Tube.pt_one]; linarith
  have hc := h (FloerEndMap.Tube.pt (y 0) (-(y 1))) hneg
  simpa [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one] using hc

private theorem periodic_blend {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : ℝ → ℝ) {f₁ f₂ : PlaneCoord → E}
    (h1 : IsPeriodicAE f₁) (h2 : IsPeriodicAE f₂) :
    IsPeriodicAE (fun y => a (y 1) • f₁ y + b (y 1) • f₂ y) := by
  filter_upwards [h1, h2] with y hy1 hy2
  have h1e : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
  simp only [h1e, hy1, hy2]

private theorem anti_blend {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p_d q_d p_p q_p p_n q_n : FloerEnd T}
    {P_d : FloerCylinderPath T p_d q_d} {hP_d : P_d.admissible k δ} {u_d : FloerCylinderMap T p_d q_d}
    {P_p : FloerCylinderPath T p_p q_p} {hP_p : P_p.admissible k δ} {u_p : FloerCylinderMap T p_p q_p}
    {P_n : FloerCylinderPath T p_n q_n} {hP_n : P_n.admissible k δ} {u_n : FloerCylinderMap T p_n q_n}
    (a b : ℝ → ℝ)
    (ha0 : ∀ s ≤ -1, a s = 0) (hb0 : ∀ s, 1 ≤ s → b s = 0)
    (hJp : ∀ s, -2 ≤ s → P_d.J s = P_p.J s)
    (hup : ∀ y : PlaneCoord, -2 ≤ y 1 → u_d.outward true y = u_p.outward true y)
    (hJn : ∀ s, s ≤ 2 → P_d.J s = P_n.J s)
    (hun : ∀ y : PlaneCoord, y 1 ≤ 2 → u_d.outward true y = u_n.outward true y)
    {η_p η_n : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hap : AntiLinearForm ⟨T, p_p, q_p, P_p, u_p, k, δ, hP_p⟩ η_p)
    (han : AntiLinearForm ⟨T, p_n, q_n, P_n, u_n, k, δ, hP_n⟩ η_n) :
    AntiLinearForm ⟨T, p_d, q_d, P_d, u_d, k, δ, hP_d⟩
      (fun y => a (y 1) • η_p y + b (y 1) • η_n y) := by
  filter_upwards [hap, han] with y hyp hyn v
  change a (y 1) • η_p y (planeRot v) + b (y 1) • η_n y (planeRot v) =
    -((P_d.J (y 1)).endo (u_d.outward true y) (a (y 1) • η_p y v + b (y 1) • η_n y v))
  rw [map_add, _root_.map_smul, _root_.map_smul, neg_add, ← smul_neg, ← smul_neg]
  congr 1
  · by_cases hy : y 1 ≤ -1
    · simp [ha0 (y 1) hy]
    · have hge : -2 ≤ y 1 := by linarith
      rw [hJp (y 1) hge, hup y hge, hyp v]; rfl
  · by_cases hy : 1 ≤ y 1
    · simp [hb0 (y 1) hy]
    · have hle : y 1 ≤ 2 := by linarith
      rw [hJn (y 1) hle, hun y hle, hyn v]; rfl

private theorem isFloerTail_neg_tubeExpr {X : FloerCylinderInput} {m : ℕ}
    {b : Bool} {B : FloerTube (floerOrbitAt X.p X.q b)} {N : ℝ}
    {g : PlaneCoord → X.target.E}
    (ht : IsFloerTail m X.δ N (X.tubeExpr b B g)) :
    IsFloerTail m X.δ N (X.tubeExpr b B (fun y => (-1 : ℝ) • g y)) := by
  have hs := isFloerTail_const_smul (-1 : ℝ) ht
  have heq : (fun y => (-1 : ℝ) • X.tubeExpr b B g y) =
      X.tubeExpr b B (fun y => (-1 : ℝ) • g y) := by
    funext y; simp [FloerCylinderInput.tubeExpr]
  rwa [heq] at hs

private theorem tail_transfer {T : FloerTarget}
    {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ N : ℝ} {m : ℕ}
    (P₁ : FloerCylinderPath T p₁ q₁) (hP₁ : P₁.admissible k δ) (u₁ : FloerCylinderMap T p₁ q₁)
    (P₂ : FloerCylinderPath T p₂ q₂) (hP₂ : P₂.admissible k δ) (u₂ : FloerCylinderMap T p₂ q₂)
    (b : Bool) (B : FloerTube (floerOrbitAt p₁ q₁ b))
    (hEnd : floerOrbitAt p₁ q₁ b = floerOrbitAt p₂ q₂ b)
    (g₁ g₂ : PlaneCoord → T.E)
    (hmap : ∀ y ∈ endStrip N, u₁.outward b y = u₂.outward b y)
    (hg : ∀ y ∈ endStrip N, g₁ (reflectAt b y) = g₂ (reflectAt b y))
    (ht : IsFloerTail m δ N ((⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩ : FloerCylinderInput).tubeExpr b B g₁)) :
    IsFloerTail m δ N ((⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩ : FloerCylinderInput).tubeExpr b (hEnd ▸ B) g₂) :=
  isFloerTail_congr_end b B hEnd g₁ g₂ hmap hg ht

section CarrierPreservation

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
variable (nd : NeckGluingData T p q r k δ)
variable (Ap : FloerTube p) (Aq : FloerTube q) (Ar : FloerTube r)

private def rotTube₁ : ∀ b : Bool, FloerTube (floerOrbitAt p q b)
  | true => Ap
  | false => Aq

private def rotTube₂ : ∀ b : Bool, FloerTube (floerOrbitAt q r b)
  | true => Aq
  | false => Ar

private def rotTube₃ : ∀ b : Bool, FloerTube (floerOrbitAt p r b)
  | true => Ap
  | false => Ar

private def rotTubeQ : ∀ b : Bool, FloerTube (floerOrbitAt q q b)
  | true => Aq
  | false => Aq

private def rotChoice₁ : FloerNormChoice ⟨T, p, q, nd.s₁.path, nd.s₁.map, k, δ, nd.s₁.small⟩ :=
  mkNormChoice _ nd.R (Nat.cast_nonneg _) (rotTube₁ Ap Aq)
    (inTube_of_const_ends (by have := nd.hR; positivity) nd.s₁.map (rotTube₁ Ap Aq) nd.s₁_ends)

private def rotChoice₂ : FloerNormChoice ⟨T, q, r, nd.s₂.path, nd.s₂.map, k, δ, nd.s₂.small⟩ :=
  mkNormChoice _ nd.R (Nat.cast_nonneg _) (rotTube₂ Aq Ar)
    (inTube_of_const_ends (by have := nd.hR; positivity) nd.s₂.map (rotTube₂ Aq Ar) nd.s₂_ends)

private def rotChoice₃ : FloerNormChoice ⟨T, p, r, nd.s₃.path, nd.s₃.map, k, δ, nd.s₃.small⟩ :=
  mkNormChoice _ nd.R (Nat.cast_nonneg _) (rotTube₃ Ap Ar)
    (inTube_of_const_ends (by have := nd.hR; positivity) nd.s₃.map (rotTube₃ Ap Ar) nd.s₃_ends)

private def rotChoiceQ : FloerNormChoice ⟨T, q, q, nd.sq.path, nd.sq.map, k, δ, nd.sq.small⟩ :=
  mkNormChoice _ nd.R (Nat.cast_nonneg _) (rotTubeQ Aq)
    (inTube_of_const_ends (by have := nd.hR; positivity) nd.sq.map (rotTubeQ Aq) fun y _ => by simp [nd.sq_map])

private theorem rotChoice₁_cut : (rotChoice₁ nd Ap Aq).cut = (nd.R : ℝ) := rfl
private theorem rotChoice₂_cut : (rotChoice₂ nd Aq Ar).cut = (nd.R : ℝ) := rfl
private theorem rotChoice₃_cut : (rotChoice₃ nd Ap Ar).cut = (nd.R : ℝ) := rfl
private theorem rotChoiceQ_cut : (rotChoiceQ nd Aq).cut = (nd.R : ℝ) := rfl
private theorem rotChoice₁_tube (b : Bool) : (rotChoice₁ nd Ap Aq).tube b = rotTube₁ Ap Aq b := rfl
private theorem rotChoice₂_tube (b : Bool) : (rotChoice₂ nd Aq Ar).tube b = rotTube₂ Aq Ar b := rfl
private theorem rotChoice₃_tube (b : Bool) : (rotChoice₃ nd Ap Ar).tube b = rotTube₃ Ap Ar b := rfl
private theorem rotChoiceQ_tube (b : Bool) : (rotChoiceQ nd Aq).tube b = rotTubeQ Aq b := rfl

private theorem rot_mem_src_fwd₁ {ξ₁ ξ₂ : PlaneCoord → T.E}
    (h1 : ξ₁ ∈ (rotChoice₁ nd Ap Aq).sourceCarrier)
    (h2 : ξ₂ ∈ (rotChoice₂ nd Aq Ar).sourceCarrier) :
    rotFwd₁ ξ₁ ξ₂ ∈ (rotChoice₃ nd Ap Ar).sourceCarrier := by
  have hR4 : (4 : ℝ) ≤ (nd.R : ℝ) := by exact_mod_cast nd.hR
  refine ⟨periodic_blend rotC rotS h1.1 h2.1, ?_, ?_⟩
  · exact isLocalSobolev_blend contDiff_rotC contDiff_rotS
      (fun s hs => rotC_of_le_neg_one hs) (fun s hs => rotS_of_one_le hs)
      nd.s₃_pos_map nd.s₃_neg_map h1.2.1 h2.2.1
  · intro b; rw [rotChoice₃_cut, rotChoice₃_tube]; cases b with
    | true =>
      have ht := h1.2.2 true; rw [rotChoice₁_cut, rotChoice₁_tube] at ht
      exact tail_transfer nd.s₁.path nd.s₁.small nd.s₁.map nd.s₃.path nd.s₃.small nd.s₃.map
        true Ap rfl ξ₁ (rotFwd₁ ξ₁ ξ₂)
        (fun y hy => (nd.s₃_pos_map y (by linarith [show (nd.R : ℝ) < y 1 from hy])).symm)
        (fun y hy => by
          have hy1 : 1 ≤ y 1 := by linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [reflectAt, ↓reduceIte, rotFwd₁, rotC_of_one_le hy1, rotS_of_one_le hy1,
            one_smul, zero_smul, add_zero]) ht
    | false =>
      have ht := h2.2.2 false; rw [rotChoice₂_cut, rotChoice₂_tube] at ht
      exact tail_transfer nd.s₂.path nd.s₂.small nd.s₂.map nd.s₃.path nd.s₃.small nd.s₃.map
        false Ar rfl ξ₂ (rotFwd₁ ξ₁ ξ₂)
        (outward_false_eq_of_le_two hR4 nd.s₂.map nd.s₃.map fun y hy => (nd.s₃_neg_map y hy).symm)
        (fun y hy => by
          have hy1 : reflectAt false y 1 ≤ -1 := by
            rw [Seminorm.reflectAt_apply_one]; linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [rotFwd₁, rotC_of_le_neg_one hy1, rotS_of_le_neg_one hy1,
            zero_smul, one_smul, zero_add]) ht

private theorem rot_mem_src_fwd₂ {ξ₁ ξ₂ : PlaneCoord → T.E}
    (h1 : ξ₁ ∈ (rotChoice₁ nd Ap Aq).sourceCarrier)
    (h2 : ξ₂ ∈ (rotChoice₂ nd Aq Ar).sourceCarrier) :
    rotFwd₂ ξ₁ ξ₂ ∈ (rotChoiceQ nd Aq).sourceCarrier := by
  have hR4 : (4 : ℝ) ≤ (nd.R : ℝ) := by exact_mod_cast nd.hR
  refine ⟨periodic_blend (fun s => -rotS s) rotC h1.1 h2.1, ?_, ?_⟩
  · have hswap : rotFwd₂ ξ₁ ξ₂ = fun y => rotC (y 1) • ξ₂ y + (-(rotS (y 1))) • ξ₁ y := by
      funext y; simp only [rotFwd₂, add_comm]
    rw [hswap]
    exact isLocalSobolev_blend contDiff_rotC contDiff_rotS.neg
      (fun s hs => rotC_of_le_neg_one hs) (fun s hs => by simp only [rotS_of_one_le hs, neg_zero])
      (fun y hy => by rw [nd.sq_map, nd.s₂_neck_map y hy])
      (fun y hy => by rw [nd.sq_map, nd.s₁_neck_map y hy]) h2.2.1 h1.2.1
  · intro b; rw [rotChoiceQ_cut, rotChoiceQ_tube]; cases b with
    | true =>
      have ht := h2.2.2 true; rw [rotChoice₂_cut, rotChoice₂_tube] at ht
      exact tail_transfer nd.s₂.path nd.s₂.small nd.s₂.map nd.sq.path nd.sq.small nd.sq.map
        true Aq rfl ξ₂ (rotFwd₂ ξ₁ ξ₂)
        (fun y hy => by
          have hy1 : -2 ≤ y 1 := by linarith [show (nd.R : ℝ) < y 1 from hy]
          rw [nd.s₂_neck_map y hy1, nd.sq_map])
        (fun y hy => by
          have hy1 : 1 ≤ y 1 := by linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [reflectAt, ↓reduceIte, rotFwd₂, rotC_of_one_le hy1, rotS_of_one_le hy1,
            neg_zero, zero_smul, one_smul, zero_add]) ht
    | false =>
      have ht := h1.2.2 false; rw [rotChoice₁_cut, rotChoice₁_tube] at ht
      exact tail_transfer nd.s₁.path nd.s₁.small nd.s₁.map nd.sq.path nd.sq.small nd.sq.map
        false Aq rfl (fun y => (-1 : ℝ) • ξ₁ y) (rotFwd₂ ξ₁ ξ₂)
        (outward_false_eq_of_le_two hR4 nd.s₁.map nd.sq.map fun y hy => by rw [nd.s₁_neck_map y hy, nd.sq_map])
        (fun y hy => by
          have hy1 : reflectAt false y 1 ≤ -1 := by
            rw [Seminorm.reflectAt_apply_one]; linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [rotFwd₂, rotC_of_le_neg_one hy1, rotS_of_le_neg_one hy1,
            zero_smul, add_zero]) (isFloerTail_neg_tubeExpr ht)

private theorem rot_mem_src_inv₁ {ξ₃ ξq : PlaneCoord → T.E}
    (h3 : ξ₃ ∈ (rotChoice₃ nd Ap Ar).sourceCarrier)
    (hq : ξq ∈ (rotChoiceQ nd Aq).sourceCarrier) :
    rotInv₁ ξ₃ ξq ∈ (rotChoice₁ nd Ap Aq).sourceCarrier := by
  have hR4 : (4 : ℝ) ≤ (nd.R : ℝ) := by exact_mod_cast nd.hR
  refine ⟨periodic_blend rotC (fun s => -rotS s) h3.1 hq.1, ?_, ?_⟩
  · exact isLocalSobolev_blend contDiff_rotC contDiff_rotS.neg
      (fun s hs => rotC_of_le_neg_one hs) (fun s hs => by simp only [rotS_of_one_le hs, neg_zero])
      (fun y hy => (nd.s₃_pos_map y hy).symm)
      (fun y hy => by rw [nd.s₁_neck_map y hy, nd.sq_map]) h3.2.1 hq.2.1
  · intro b; rw [rotChoice₁_cut, rotChoice₁_tube]; cases b with
    | true =>
      have ht := h3.2.2 true; rw [rotChoice₃_cut, rotChoice₃_tube] at ht
      exact tail_transfer nd.s₃.path nd.s₃.small nd.s₃.map nd.s₁.path nd.s₁.small nd.s₁.map
        true Ap rfl ξ₃ (rotInv₁ ξ₃ ξq)
        (fun y hy => nd.s₃_pos_map y (by linarith [show (nd.R : ℝ) < y 1 from hy]))
        (fun y hy => by
          have hy1 : 1 ≤ y 1 := by linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [reflectAt, ↓reduceIte, rotInv₁, rotC_of_one_le hy1, rotS_of_one_le hy1,
            neg_zero, one_smul, zero_smul, add_zero]) ht
    | false =>
      have ht := hq.2.2 false; rw [rotChoiceQ_cut, rotChoiceQ_tube] at ht
      exact tail_transfer nd.sq.path nd.sq.small nd.sq.map nd.s₁.path nd.s₁.small nd.s₁.map
        false Aq rfl (fun y => (-1 : ℝ) • ξq y) (rotInv₁ ξ₃ ξq)
        (outward_false_eq_of_le_two hR4 nd.sq.map nd.s₁.map fun y hy => by rw [nd.sq_map, nd.s₁_neck_map y hy])
        (fun y hy => by
          have hy1 : reflectAt false y 1 ≤ -1 := by
            rw [Seminorm.reflectAt_apply_one]; linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [rotInv₁, rotC_of_le_neg_one hy1, rotS_of_le_neg_one hy1,
            zero_smul, zero_add]) (isFloerTail_neg_tubeExpr ht)

private theorem rot_mem_src_inv₂ {ξ₃ ξq : PlaneCoord → T.E}
    (h3 : ξ₃ ∈ (rotChoice₃ nd Ap Ar).sourceCarrier)
    (hq : ξq ∈ (rotChoiceQ nd Aq).sourceCarrier) :
    rotInv₂ ξ₃ ξq ∈ (rotChoice₂ nd Aq Ar).sourceCarrier := by
  have hR4 : (4 : ℝ) ≤ (nd.R : ℝ) := by exact_mod_cast nd.hR
  refine ⟨periodic_blend rotS rotC h3.1 hq.1, ?_, ?_⟩
  · have hswap : rotInv₂ ξ₃ ξq = fun y => rotC (y 1) • ξq y + rotS (y 1) • ξ₃ y := by
      funext y; simp only [rotInv₂, add_comm]
    rw [hswap]
    exact isLocalSobolev_blend contDiff_rotC contDiff_rotS
      (fun s hs => rotC_of_le_neg_one hs) (fun s hs => rotS_of_one_le hs)
      (fun y hy => by rw [nd.s₂_neck_map y hy, nd.sq_map])
      (fun y hy => (nd.s₃_neg_map y hy).symm) hq.2.1 h3.2.1
  · intro b; rw [rotChoice₂_cut, rotChoice₂_tube]; cases b with
    | true =>
      have ht := hq.2.2 true; rw [rotChoiceQ_cut, rotChoiceQ_tube] at ht
      exact tail_transfer nd.sq.path nd.sq.small nd.sq.map nd.s₂.path nd.s₂.small nd.s₂.map
        true Aq rfl ξq (rotInv₂ ξ₃ ξq)
        (fun y hy => by
          have hy1 : -2 ≤ y 1 := by linarith [show (nd.R : ℝ) < y 1 from hy]
          rw [nd.sq_map, nd.s₂_neck_map y hy1])
        (fun y hy => by
          have hy1 : 1 ≤ y 1 := by linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [reflectAt, ↓reduceIte, rotInv₂, rotC_of_one_le hy1, rotS_of_one_le hy1,
            zero_smul, one_smul, zero_add]) ht
    | false =>
      have ht := h3.2.2 false; rw [rotChoice₃_cut, rotChoice₃_tube] at ht
      exact tail_transfer nd.s₃.path nd.s₃.small nd.s₃.map nd.s₂.path nd.s₂.small nd.s₂.map
        false Ar rfl ξ₃ (rotInv₂ ξ₃ ξq)
        (outward_false_eq_of_le_two hR4 nd.s₃.map nd.s₂.map fun y hy => nd.s₃_neg_map y hy)
        (fun y hy => by
          have hy1 : reflectAt false y 1 ≤ -1 := by
            rw [Seminorm.reflectAt_apply_one]; linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [rotInv₂, rotC_of_le_neg_one hy1, rotS_of_le_neg_one hy1,
            one_smul, zero_smul, add_zero]) ht

private theorem rot_mem_tgt_fwd₁ {η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (h1 : η₁ ∈ (rotChoice₁ nd Ap Aq).targetCarrier)
    (h2 : η₂ ∈ (rotChoice₂ nd Aq Ar).targetCarrier) :
    rotFwd₁ η₁ η₂ ∈ (rotChoice₃ nd Ap Ar).targetCarrier := by
  have hR4 : (4 : ℝ) ≤ (nd.R : ℝ) := by exact_mod_cast nd.hR
  refine ⟨periodic_blend rotC rotS h1.1 h2.1, ?_, fun dir => ⟨?_, ?_⟩⟩
  · exact anti_blend rotC rotS (fun s hs => rotC_of_le_neg_one hs) (fun s hs => rotS_of_one_le hs)
      nd.s₃_pos_J nd.s₃_pos_map nd.s₃_neg_J nd.s₃_neg_map h1.2.1 h2.2.1
  · exact isLocalSobolev_blend contDiff_rotC contDiff_rotS
      (fun s hs => rotC_of_le_neg_one hs) (fun s hs => rotS_of_one_le hs)
      nd.s₃_pos_map nd.s₃_neg_map (h1.2.2 dir).1 (h2.2.2 dir).1
  · intro b; rw [rotChoice₃_cut, rotChoice₃_tube]; cases b with
    | true =>
      have ht := (h1.2.2 dir).2 true; rw [rotChoice₁_cut, rotChoice₁_tube] at ht
      exact tail_transfer nd.s₁.path nd.s₁.small nd.s₁.map nd.s₃.path nd.s₃.small nd.s₃.map
        true Ap rfl (fun y => η₁ y (planeDir dir)) (fun y => rotFwd₁ η₁ η₂ y (planeDir dir))
        (fun y hy => (nd.s₃_pos_map y (by linarith [show (nd.R : ℝ) < y 1 from hy])).symm)
        (fun y hy => by
          have hy1 : 1 ≤ y 1 := by linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [reflectAt, ↓reduceIte, rotFwd₁, rotC_of_one_le hy1, rotS_of_one_le hy1,
            one_smul, zero_smul, add_zero]) ht
    | false =>
      have ht := (h2.2.2 dir).2 false; rw [rotChoice₂_cut, rotChoice₂_tube] at ht
      exact tail_transfer nd.s₂.path nd.s₂.small nd.s₂.map nd.s₃.path nd.s₃.small nd.s₃.map
        false Ar rfl (fun y => η₂ y (planeDir dir)) (fun y => rotFwd₁ η₁ η₂ y (planeDir dir))
        (outward_false_eq_of_le_two hR4 nd.s₂.map nd.s₃.map fun y hy => (nd.s₃_neg_map y hy).symm)
        (fun y hy => by
          have hy1 : reflectAt false y 1 ≤ -1 := by
            rw [Seminorm.reflectAt_apply_one]; linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [rotFwd₁, rotC_of_le_neg_one hy1, rotS_of_le_neg_one hy1,
            zero_smul, one_smul, zero_add]) ht

private theorem rot_mem_tgt_fwd₂ {η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (h1 : η₁ ∈ (rotChoice₁ nd Ap Aq).targetCarrier)
    (h2 : η₂ ∈ (rotChoice₂ nd Aq Ar).targetCarrier) :
    rotFwd₂ η₁ η₂ ∈ (rotChoiceQ nd Aq).targetCarrier := by
  have hR4 : (4 : ℝ) ≤ (nd.R : ℝ) := by exact_mod_cast nd.hR
  refine ⟨periodic_blend (fun s => -rotS s) rotC h1.1 h2.1, ?_, fun dir => ⟨?_, ?_⟩⟩
  · have hswap : rotFwd₂ η₁ η₂ = fun y => rotC (y 1) • η₂ y + (-(rotS (y 1))) • η₁ y := by
      funext y; simp only [rotFwd₂, add_comm]
    rw [hswap]
    exact anti_blend rotC (fun s => -rotS s) (fun s hs => rotC_of_le_neg_one hs)
      (fun s hs => by simp only [rotS_of_one_le hs, neg_zero])
      (fun s hs => by rw [nd.sq_J, nd.s₂_neck_J s hs])
      (fun y hy => by rw [nd.sq_map, nd.s₂_neck_map y hy])
      (fun s hs => by rw [nd.sq_J, nd.s₁_neck_J s hs])
      (fun y hy => by rw [nd.sq_map, nd.s₁_neck_map y hy]) h2.2.1 h1.2.1
  · have hswap : (fun y => rotFwd₂ η₁ η₂ y (planeDir dir)) =
        fun y => rotC (y 1) • η₂ y (planeDir dir) + (-(rotS (y 1))) • η₁ y (planeDir dir) := by
      funext y; simp only [rotFwd₂, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, add_comm]
    rw [hswap]
    exact isLocalSobolev_blend contDiff_rotC contDiff_rotS.neg
      (fun s hs => rotC_of_le_neg_one hs) (fun s hs => by simp only [rotS_of_one_le hs, neg_zero])
      (fun y hy => by rw [nd.sq_map, nd.s₂_neck_map y hy])
      (fun y hy => by rw [nd.sq_map, nd.s₁_neck_map y hy]) (h2.2.2 dir).1 (h1.2.2 dir).1
  · intro b; rw [rotChoiceQ_cut, rotChoiceQ_tube]; cases b with
    | true =>
      have ht := (h2.2.2 dir).2 true; rw [rotChoice₂_cut, rotChoice₂_tube] at ht
      exact tail_transfer nd.s₂.path nd.s₂.small nd.s₂.map nd.sq.path nd.sq.small nd.sq.map
        true Aq rfl (fun y => η₂ y (planeDir dir)) (fun y => rotFwd₂ η₁ η₂ y (planeDir dir))
        (fun y hy => by
          have hy1 : -2 ≤ y 1 := by linarith [show (nd.R : ℝ) < y 1 from hy]
          rw [nd.s₂_neck_map y hy1, nd.sq_map])
        (fun y hy => by
          have hy1 : 1 ≤ y 1 := by linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [reflectAt, ↓reduceIte, rotFwd₂, rotC_of_one_le hy1, rotS_of_one_le hy1,
            neg_zero, zero_smul, one_smul, zero_add]) ht
    | false =>
      have ht := (h1.2.2 dir).2 false; rw [rotChoice₁_cut, rotChoice₁_tube] at ht
      exact tail_transfer nd.s₁.path nd.s₁.small nd.s₁.map nd.sq.path nd.sq.small nd.sq.map
        false Aq rfl (fun y => (-1 : ℝ) • η₁ y (planeDir dir)) (fun y => rotFwd₂ η₁ η₂ y (planeDir dir))
        (outward_false_eq_of_le_two hR4 nd.s₁.map nd.sq.map fun y hy => by rw [nd.s₁_neck_map y hy, nd.sq_map])
        (fun y hy => by
          have hy1 : reflectAt false y 1 ≤ -1 := by
            rw [Seminorm.reflectAt_apply_one]; linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [rotFwd₂, rotC_of_le_neg_one hy1, rotS_of_le_neg_one hy1,
            zero_smul, add_zero, ContinuousLinearMap.smul_apply]) (isFloerTail_neg_tubeExpr ht)

private theorem rot_mem_tgt_inv₁ {η₃ ηq : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (h3 : η₃ ∈ (rotChoice₃ nd Ap Ar).targetCarrier)
    (hq : ηq ∈ (rotChoiceQ nd Aq).targetCarrier) :
    rotInv₁ η₃ ηq ∈ (rotChoice₁ nd Ap Aq).targetCarrier := by
  have hR4 : (4 : ℝ) ≤ (nd.R : ℝ) := by exact_mod_cast nd.hR
  refine ⟨periodic_blend rotC (fun s => -rotS s) h3.1 hq.1, ?_, fun dir => ⟨?_, ?_⟩⟩
  · exact anti_blend rotC (fun s => -rotS s) (fun s hs => rotC_of_le_neg_one hs)
      (fun s hs => by simp only [rotS_of_one_le hs, neg_zero])
      (fun s hs => (nd.s₃_pos_J s hs).symm) (fun y hy => (nd.s₃_pos_map y hy).symm)
      (fun s hs => by rw [nd.s₁_neck_J s hs, nd.sq_J])
      (fun y hy => by rw [nd.s₁_neck_map y hy, nd.sq_map]) h3.2.1 hq.2.1
  · exact isLocalSobolev_blend contDiff_rotC contDiff_rotS.neg
      (fun s hs => rotC_of_le_neg_one hs) (fun s hs => by simp only [rotS_of_one_le hs, neg_zero])
      (fun y hy => (nd.s₃_pos_map y hy).symm)
      (fun y hy => by rw [nd.s₁_neck_map y hy, nd.sq_map]) (h3.2.2 dir).1 (hq.2.2 dir).1
  · intro b; rw [rotChoice₁_cut, rotChoice₁_tube]; cases b with
    | true =>
      have ht := (h3.2.2 dir).2 true; rw [rotChoice₃_cut, rotChoice₃_tube] at ht
      exact tail_transfer nd.s₃.path nd.s₃.small nd.s₃.map nd.s₁.path nd.s₁.small nd.s₁.map
        true Ap rfl (fun y => η₃ y (planeDir dir)) (fun y => rotInv₁ η₃ ηq y (planeDir dir))
        (fun y hy => nd.s₃_pos_map y (by linarith [show (nd.R : ℝ) < y 1 from hy]))
        (fun y hy => by
          have hy1 : 1 ≤ y 1 := by linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [reflectAt, ↓reduceIte, rotInv₁, rotC_of_one_le hy1, rotS_of_one_le hy1,
            neg_zero, one_smul, zero_smul, add_zero]) ht
    | false =>
      have ht := (hq.2.2 dir).2 false; rw [rotChoiceQ_cut, rotChoiceQ_tube] at ht
      exact tail_transfer nd.sq.path nd.sq.small nd.sq.map nd.s₁.path nd.s₁.small nd.s₁.map
        false Aq rfl (fun y => (-1 : ℝ) • ηq y (planeDir dir)) (fun y => rotInv₁ η₃ ηq y (planeDir dir))
        (outward_false_eq_of_le_two hR4 nd.sq.map nd.s₁.map fun y hy => by rw [nd.sq_map, nd.s₁_neck_map y hy])
        (fun y hy => by
          have hy1 : reflectAt false y 1 ≤ -1 := by
            rw [Seminorm.reflectAt_apply_one]; linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [rotInv₁, rotC_of_le_neg_one hy1, rotS_of_le_neg_one hy1,
            zero_smul, zero_add, ContinuousLinearMap.smul_apply]) (isFloerTail_neg_tubeExpr ht)

private theorem rot_mem_tgt_inv₂ {η₃ ηq : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (h3 : η₃ ∈ (rotChoice₃ nd Ap Ar).targetCarrier)
    (hq : ηq ∈ (rotChoiceQ nd Aq).targetCarrier) :
    rotInv₂ η₃ ηq ∈ (rotChoice₂ nd Aq Ar).targetCarrier := by
  have hR4 : (4 : ℝ) ≤ (nd.R : ℝ) := by exact_mod_cast nd.hR
  refine ⟨periodic_blend rotS rotC h3.1 hq.1, ?_, fun dir => ⟨?_, ?_⟩⟩
  · have hswap : rotInv₂ η₃ ηq = fun y => rotC (y 1) • ηq y + rotS (y 1) • η₃ y := by
      funext y; simp only [rotInv₂, add_comm]
    rw [hswap]
    exact anti_blend rotC rotS (fun s hs => rotC_of_le_neg_one hs) (fun s hs => rotS_of_one_le hs)
      (fun s hs => by rw [nd.s₂_neck_J s hs, nd.sq_J])
      (fun y hy => by rw [nd.s₂_neck_map y hy, nd.sq_map])
      (fun s hs => (nd.s₃_neg_J s hs).symm) (fun y hy => (nd.s₃_neg_map y hy).symm) hq.2.1 h3.2.1
  · have hswap : (fun y => rotInv₂ η₃ ηq y (planeDir dir)) =
        fun y => rotC (y 1) • ηq y (planeDir dir) + rotS (y 1) • η₃ y (planeDir dir) := by
      funext y; simp only [rotInv₂, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, add_comm]
    rw [hswap]
    exact isLocalSobolev_blend contDiff_rotC contDiff_rotS
      (fun s hs => rotC_of_le_neg_one hs) (fun s hs => rotS_of_one_le hs)
      (fun y hy => by rw [nd.s₂_neck_map y hy, nd.sq_map])
      (fun y hy => (nd.s₃_neg_map y hy).symm) (hq.2.2 dir).1 (h3.2.2 dir).1
  · intro b; rw [rotChoice₂_cut, rotChoice₂_tube]; cases b with
    | true =>
      have ht := (hq.2.2 dir).2 true; rw [rotChoiceQ_cut, rotChoiceQ_tube] at ht
      exact tail_transfer nd.sq.path nd.sq.small nd.sq.map nd.s₂.path nd.s₂.small nd.s₂.map
        true Aq rfl (fun y => ηq y (planeDir dir)) (fun y => rotInv₂ η₃ ηq y (planeDir dir))
        (fun y hy => by
          have hy1 : -2 ≤ y 1 := by linarith [show (nd.R : ℝ) < y 1 from hy]
          rw [nd.sq_map, nd.s₂_neck_map y hy1])
        (fun y hy => by
          have hy1 : 1 ≤ y 1 := by linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [reflectAt, ↓reduceIte, rotInv₂, rotC_of_one_le hy1, rotS_of_one_le hy1,
            zero_smul, one_smul, zero_add]) ht
    | false =>
      have ht := (h3.2.2 dir).2 false; rw [rotChoice₃_cut, rotChoice₃_tube] at ht
      exact tail_transfer nd.s₃.path nd.s₃.small nd.s₃.map nd.s₂.path nd.s₂.small nd.s₂.map
        false Ar rfl (fun y => η₃ y (planeDir dir)) (fun y => rotInv₂ η₃ ηq y (planeDir dir))
        (outward_false_eq_of_le_two hR4 nd.s₃.map nd.s₂.map fun y hy => nd.s₃_neg_map y hy)
        (fun y hy => by
          have hy1 : reflectAt false y 1 ≤ -1 := by
            rw [Seminorm.reflectAt_apply_one]; linarith [show (nd.R : ℝ) < y 1 from hy]
          simp only [rotInv₂, rotC_of_le_neg_one hy1, rotS_of_le_neg_one hy1,
            one_smul, zero_smul, add_zero]) ht

end CarrierPreservation

/-- Existence of a `RotationSystem` for any `NeckGluingData`. -/
theorem RotationSystem.exists {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) : Nonempty (RotationSystem nd) := by
  classical
  let Ap : FloerTube p := Classical.choice (FloerEndMap.floerTubeAnalysis.1 T p)
  let Aq : FloerTube q := Classical.choice (FloerEndMap.floerTubeAnalysis.1 T q)
  let Ar : FloerTube r := Classical.choice (FloerEndMap.floerTubeAnalysis.1 T r)
  let c₁ := rotChoice₁ nd Ap Aq
  let c₂ := rotChoice₂ nd Aq Ar
  let c₃ := rotChoice₃ nd Ap Ar
  let cq := rotChoiceQ nd Aq
  obtain ⟨W₁, _, _, _, ms₁, hms₁c⟩ := FloerModels.proved.1 nd.s₁.includeData.1 c₁
  obtain ⟨Y₁, _, _, _, mt₁, hmt₁c⟩ := FloerModels.proved.2.1 nd.s₁.includeData.1 c₁
  obtain ⟨W₂, _, _, _, ms₂, hms₂c⟩ := FloerModels.proved.1 nd.s₂.includeData.1 c₂
  obtain ⟨Y₂, _, _, _, mt₂, hmt₂c⟩ := FloerModels.proved.2.1 nd.s₂.includeData.1 c₂
  obtain ⟨W₃, _, _, _, ms₃, hms₃c⟩ := FloerModels.proved.1 nd.s₃.includeData.1 c₃
  obtain ⟨Y₃, _, _, _, mt₃, hmt₃c⟩ := FloerModels.proved.2.1 nd.s₃.includeData.1 c₃
  obtain ⟨Wq, _, _, _, msq, hmsqc⟩ := FloerModels.proved.1 nd.sq.includeData.1 cq
  obtain ⟨Yq, _, _, _, mtq, hmtqc⟩ := FloerModels.proved.2.1 nd.sq.includeData.1 cq
  obtain ⟨_, _, D₁, hD₁, hfred₁⟩ := FloerDerivative.onModels nd.s₁.includeData.1 W₁ Y₁ ms₁ mt₁
  obtain ⟨_, _, D₂, hD₂, hfred₂⟩ := FloerDerivative.onModels nd.s₂.includeData.1 W₂ Y₂ ms₂ mt₂
  obtain ⟨_, _, D₃, hD₃, hfred₃⟩ := FloerDerivative.onModels nd.s₃.includeData.1 W₃ Y₃ ms₃ mt₃
  obtain ⟨_, _, Dq, hDq, hfredq⟩ := FloerDerivative.onModels nd.sq.includeData.1 Wq Yq msq mtq
  obtain ⟨Φ, hΦ_rep, hΦ_symm_rep⟩ := exists_sourceRotEquiv ms₁ ms₂ ms₃ msq
    (fun h1 h2 => by
      rw [hms₁c] at h1; rw [hms₂c] at h2; rw [hms₃c, hmsqc]
      exact ⟨rot_mem_src_fwd₁ nd Ap Aq Ar h1 h2, rot_mem_src_fwd₂ nd Ap Aq Ar h1 h2⟩)
    (fun h3 hq => by
      rw [hms₃c] at h3; rw [hmsqc] at hq; rw [hms₁c, hms₂c]
      exact ⟨rot_mem_src_inv₁ nd Ap Aq Ar h3 hq, rot_mem_src_inv₂ nd Ap Aq Ar h3 hq⟩)
  obtain ⟨Ψ, hΨ_rep, hΨ_symm_rep⟩ := exists_targetRotEquiv mt₁ mt₂ mt₃ mtq
    (fun h1 h2 => by
      rw [hmt₁c] at h1; rw [hmt₂c] at h2; rw [hmt₃c, hmtqc]
      exact ⟨rot_mem_tgt_fwd₁ nd Ap Aq Ar h1 h2, rot_mem_tgt_fwd₂ nd Ap Aq Ar h1 h2⟩)
    (fun h3 hq => by
      rw [hmt₃c] at h3; rw [hmtqc] at hq; rw [hmt₁c, hmt₂c]
      exact ⟨rot_mem_tgt_inv₁ nd Ap Aq Ar h3 hq, rot_mem_tgt_inv₂ nd Ap Aq Ar h3 hq⟩)
  exact ⟨{
    W₁ := W₁, Y₁ := Y₁, W₂ := W₂, Y₂ := Y₂, W₃ := W₃, Y₃ := Y₃, Wq := Wq, Yq := Yq
    nW₁ := inferInstance, sW₁ := inferInstance, cW₁ := inferInstance
    nY₁ := inferInstance, sY₁ := inferInstance, cY₁ := inferInstance
    nW₂ := inferInstance, sW₂ := inferInstance, cW₂ := inferInstance
    nY₂ := inferInstance, sY₂ := inferInstance, cY₂ := inferInstance
    nW₃ := inferInstance, sW₃ := inferInstance, cW₃ := inferInstance
    nY₃ := inferInstance, sY₃ := inferInstance, cY₃ := inferInstance
    nWq := inferInstance, sWq := inferInstance, cWq := inferInstance
    nYq := inferInstance, sYq := inferInstance, cYq := inferInstance
    ms₁ := ms₁, mt₁ := mt₁, ms₂ := ms₂, mt₂ := mt₂, ms₃ := ms₃, mt₃ := mt₃, msq := msq, mtq := mtq
    D₁ := D₁, D₂ := D₂, D₃ := D₃, Dq := Dq
    hD₁ := hD₁, hD₂ := hD₂, hD₃ := hD₃, hDq := hDq
    fred₁ := hfred₁, fred₂ := hfred₂, fred₃ := hfred₃, fredq := hfredq
    cut₁ := by rw [hms₁c]; rfl
    cut₂ := by rw [hms₂c]; rfl
    cut₃ := by rw [hms₃c]; rfl
    cutq := by rw [hmsqc]; rfl
    tcut₁ := by rw [hmt₁c]; rfl
    tcut₂ := by rw [hmt₂c]; rfl
    tcut₃ := by rw [hmt₃c]; rfl
    tcutq := by rw [hmtqc]; rfl
    Φ := Φ, Ψ := Ψ
    Φ_rep := hΦ_rep, Φ_symm_rep := hΦ_symm_rep
    Ψ_rep := hΨ_rep, Ψ_symm_rep := hΨ_symm_rep
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
end
