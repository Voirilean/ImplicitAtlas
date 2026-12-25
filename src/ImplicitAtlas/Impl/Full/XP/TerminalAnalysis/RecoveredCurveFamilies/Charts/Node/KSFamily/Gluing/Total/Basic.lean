import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Glue.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The plumbing total space

A proper holomorphic family `q : M → P` of curves with pairwise disjoint product coordinates
`j (e, b)` around the two branches of the nodes `e : E` is smoothed: the complement of the small
discs, times the smoothing parameters, is glued to the necks `x y = s_e`
(Deligne–Mumford 1969 §1; Gupta, arXiv:1311.4933 §2; Arbarello–Cornalba–Griffiths, Ch. XI).
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

/-! ## Models and neck coordinates -/

/-- The model of the total space. -/
abbrev plumbTotalModel (m : ℕ) (E : Type) := (Fin (m + 1) → ℂ) × (E → ℂ)

/-- Coordinates `(x, y, t, s')` on the neck of the node `e`. -/
abbrev plumbTotalNeckModel (m : ℕ) {E : Type} (e : E) :=
  ℂ × ℂ × (Fin m → ℂ) × ({e' : E // e' ≠ e} → ℂ)

/-- The smoothing parameters read off the neck coordinates. -/
def plumbTotalS {m : ℕ} {E : Type} [DecidableEq E] {e : E} (d : plumbTotalNeckModel m e) :
    E → ℂ :=
  fun e' => if h : e' = e then d.1 * d.2.1 else d.2.2.2 ⟨e', h⟩

/-- The neck coordinate of the branch `b`. -/
def plumbTotalZ {m : ℕ} {E : Type} {e : E} (b : Bool) (d : plumbTotalNeckModel m e) : ℂ :=
  if b then d.1 else d.2.1

/-- The neck point glued to the point of branch `b` with coordinate `z`. -/
def plumbTotalFwd {m : ℕ} {E : Type} (e : E) (b : Bool) (τ : Fin m → ℂ) (z : ℂ) (s : E → ℂ) :
    plumbTotalNeckModel m e :=
  (if b then z else s e / z, if b then s e / z else z, τ, fun e' => s e'.1)

/-- The neck of the node `e`. -/
def plumbTotalNeck (m : ℕ) {E : Type} (P : Set (Fin m → ℂ)) (ρ : ℝ) (e : E) :
    Set (plumbTotalNeckModel m e) :=
  {d | ‖d.1‖ < ρ ∧ ‖d.2.1‖ < ρ ∧ ‖d.1 * d.2.1‖ < ρ ^ 2 / 4 ∧
    d.2.2.1 ∈ P ∧ ∀ e', ‖d.2.2.2 e'‖ < ρ ^ 2 / 4}

theorem plumbTotalZ_fwd {m : ℕ} {E : Type} (e : E) (b : Bool) (τ : Fin m → ℂ) (z : ℂ)
    (s : E → ℂ) : plumbTotalZ b (plumbTotalFwd e b τ z s) = z := by
  cases b <;> rfl

theorem plumbTotalS_fwd {m : ℕ} {E : Type} [DecidableEq E] (e : E) (b : Bool) (τ : Fin m → ℂ)
    (z : ℂ) (s : E → ℂ) (hz : z ≠ 0) : plumbTotalS (plumbTotalFwd e b τ z s) = s := by
  funext e'
  unfold plumbTotalS
  split_ifs with h
  · rw [h]
    cases b
    · exact div_mul_cancel₀ (s e) hz
    · exact mul_div_cancel₀ (s e) hz
  · rfl

theorem plumbTotalFwd_S {m : ℕ} {E : Type} [DecidableEq E] {e : E} (b : Bool)
    (d : plumbTotalNeckModel m e) (hz : plumbTotalZ b d ≠ 0) :
    plumbTotalFwd e b d.2.2.1 (plumbTotalZ b d) (plumbTotalS d) = d := by
  have he : plumbTotalS d e = d.1 * d.2.1 := dif_pos rfl
  have h' : (fun e' : {e' : E // e' ≠ e} => plumbTotalS d e'.1) = d.2.2.2 := by
    funext e'
    exact dif_neg e'.2
  obtain ⟨x, y, τ, s'⟩ := d
  cases b
  · change y ≠ 0 at hz
    change (plumbTotalS (x, y, τ, s') e / y, y, τ,
      fun e' : {e' : E // e' ≠ e} => plumbTotalS (x, y, τ, s') e'.1) = (x, y, τ, s')
    rw [he, h']
    change (x * y / y, y, τ, s') = (x, y, τ, s')
    rw [mul_div_cancel_right₀ _ hz]
  · change x ≠ 0 at hz
    change (x, plumbTotalS (x, y, τ, s') e / x, τ,
      fun e' : {e' : E // e' ≠ e} => plumbTotalS (x, y, τ, s') e'.1) = (x, y, τ, s')
    rw [he, h']
    change (x, x * y / x, τ, s') = (x, y, τ, s')
    rw [mul_div_cancel_left₀ _ hz]

theorem plumbTotalS_eq_extend {m : ℕ} {E : Type} [DecidableEq E] {e : E}
    (d : plumbTotalNeckModel m e) :
    plumbTotalS d = Function.extend Subtype.val d.2.2.2 (fun _ => d.1 * d.2.1) := by
  funext e'
  unfold plumbTotalS
  split_ifs with h
  · rw [Function.extend_apply']
    rintro ⟨⟨x, hx⟩, hxe⟩
    exact hx (hxe.trans h)
  · exact (Subtype.val_injective.extend_apply d.2.2.2 _ ⟨e', h⟩).symm

theorem plumbTotalS_contDiff {m : ℕ} {E : Type} [Fintype E] [DecidableEq E] {e : E} :
    ContDiff ℂ ω (fun d : plumbTotalNeckModel m e => plumbTotalS d) := by
  refine contDiff_pi.2 fun e' => ?_
  unfold plumbTotalS
  split_ifs with h
  · exact contDiff_fst.mul (contDiff_fst.comp contDiff_snd)
  · exact (contDiff_apply ℂ ℂ (⟨e', h⟩ : {x : E // x ≠ e})).comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))

theorem plumbTotalNeck_isOpen {m : ℕ} {E : Type} [Finite E] {P : Set (Fin m → ℂ)} {ρ : ℝ}
    {e : E} (hP : IsOpen P) : IsOpen (plumbTotalNeck m P ρ e) := by
  have h2 : Continuous fun d : plumbTotalNeckModel m e => d.2.1 :=
    continuous_fst.comp continuous_snd
  have h3 : Continuous fun d : plumbTotalNeckModel m e => d.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have h4 : Continuous fun d : plumbTotalNeckModel m e => d.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  refine (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt h2.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.mul h2).norm continuous_const).inter
        ((hP.preimage h3).inter ?_)))
  have h : {d : plumbTotalNeckModel m e | ∀ e', ‖d.2.2.2 e'‖ < ρ ^ 2 / 4} =
      ⋂ e', {d : plumbTotalNeckModel m e | ‖d.2.2.2 e'‖ < ρ ^ 2 / 4} := by
    ext d
    simp
  change IsOpen {d : plumbTotalNeckModel m e | ∀ e', ‖d.2.2.2 e'‖ < ρ ^ 2 / 4}
  rw [h]
  exact isOpen_iInter_of_finite fun e' =>
    isOpen_lt ((continuous_apply e').comp h4).norm continuous_const

theorem plumbTotal_finrank (m : ℕ) {E : Type} [Fintype E] [DecidableEq E] (e : E) :
    Module.finrank ℂ (plumbTotalNeckModel m e) = Module.finrank ℂ (plumbTotalModel m E) := by
  have h : Fintype.card {e' : E // e' ≠ e} = Fintype.card E - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have h0 : 0 < Fintype.card E := Fintype.card_pos_iff.2 ⟨e⟩
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, h]
  omega

/-! ## Manifold helpers -/

/-- A map into an open submanifold is analytic once its composite with the inclusion is. -/
theorem plumbTotal_contMDiffOn_of_val {E1 H1 M1 E2 H2 N : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℂ E1] [TopologicalSpace H1] [TopologicalSpace M1]
    [ChartedSpace H1 M1] [NormedAddCommGroup E2] [NormedSpace ℂ E2] [TopologicalSpace H2]
    [TopologicalSpace N] [ChartedSpace H2 N]
    (I : ModelWithCorners ℂ E1 H1) (I' : ModelWithCorners ℂ E2 H2) [IsManifold I' ω N]
    (U : Opens N) {f : M1 → U} {s : Set M1}
    (h : ContMDiffOn I I' ω (fun x => (f x : N)) s) : ContMDiffOn I I' ω f s := by
  intro x hx
  have h1 := contMDiffWithinAt_iff_target.1 (h x hx)
  refine contMDiffWithinAt_iff_target.2 ⟨?_, ?_⟩
  · exact (Topology.IsInducing.subtypeVal.continuousWithinAt_iff).2 h1.1
  · exact h1.2

/-- Passing from the product model to the self model on the source. -/
theorem plumbTotal_srcProd {m : ℕ} {E : Type} [Fintype E] {X : Type} [TopologicalSpace X]
    [ChartedSpace (plumbTotalModel m E) X] {E2 H2 N : Type*} [NormedAddCommGroup E2]
    [NormedSpace ℂ E2] [TopologicalSpace H2] [TopologicalSpace N] [ChartedSpace H2 N]
    (I' : ModelWithCorners ℂ E2 H2) {f : X → N} {s : Set X}
    (h : ContMDiffOn (show ModelWithCorners ℂ (plumbTotalModel m E) (plumbTotalModel m E) from
      𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) I' ω f s) :
    ContMDiffOn 𝓘(ℂ, plumbTotalModel m E) I' ω f s := by
  have e : 𝓘(ℂ, plumbTotalModel m E) =
      (show ModelWithCorners ℂ (plumbTotalModel m E) (plumbTotalModel m E) from
        𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) := modelWithCornersSelf_prod
  rw [e]
  exact h

/-- Passing from the product model to the self model on the target. -/
theorem plumbTotal_tgtProd {m : ℕ} {E : Type} [Fintype E] {X : Type} [TopologicalSpace X]
    [ChartedSpace (plumbTotalModel m E) X] {E2 H2 N : Type*} [NormedAddCommGroup E2]
    [NormedSpace ℂ E2] [TopologicalSpace H2] [TopologicalSpace N] [ChartedSpace H2 N]
    (I' : ModelWithCorners ℂ E2 H2) {f : N → X} {s : Set N}
    (h : ContMDiffOn I' (show ModelWithCorners ℂ (plumbTotalModel m E) (plumbTotalModel m E) from
      𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) ω f s) :
    ContMDiffOn I' 𝓘(ℂ, plumbTotalModel m E) ω f s := by
  have e : 𝓘(ℂ, plumbTotalModel m E) =
      (show ModelWithCorners ℂ (plumbTotalModel m E) (plumbTotalModel m E) from
        𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) := modelWithCornersSelf_prod
  rw [e]
  exact h

/-! ## The total space -/

set_option maxHeartbeats 4000000 in
/-- The plumbing of a nodal family: a complex manifold with a proper holomorphic map onto the
base times the smoothing parameters. -/
theorem plumbingTotalSpace (m : ℕ) (E : Type) [Fintype E] [DecidableEq E]
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin (m + 1) → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω M] [Nonempty M]
    (P : Set (Fin m → ℂ)) (q : M → (Fin m → ℂ)) (ρ : ℝ)
    (j : E × Bool → PartialHomeomorph ((Fin m → ℂ) × ℂ) M)
    (hP : IsOpen P) (hPne : P.Nonempty) (hρ : 0 < ρ)
    (hq : ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin m → ℂ) ω q) (hqP : ∀ x, q x ∈ P)
    (hprop : ∀ K, IsCompact K → K ⊆ P → IsCompact (q ⁻¹' K))
    (hj : ∀ k, ContMDiffOn 𝓘(ℂ, (Fin m → ℂ) × ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω (j k) (j k).source)
    (hj' : ∀ k, ContMDiffOn 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, (Fin m → ℂ) × ℂ) ω (j k).symm
      (j k).target)
    (hsrc : ∀ k, P ×ˢ Metric.closedBall 0 ρ ⊆ (j k).source)
    (hqj : ∀ k, ∀ c ∈ (j k).source, q (j k c) = c.1)
    (hdisj : Pairwise (fun k k' => Disjoint (j k '' (P ×ˢ Metric.closedBall 0 ρ))
      (j k' '' (P ×ˢ Metric.closedBall 0 ρ)))) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T)
      (_ : ChartedSpace ((Fin (m + 1) → ℂ) × (E → ℂ)) T)
      (_ : IsManifold 𝓘(ℂ, (Fin (m + 1) → ℂ) × (E → ℂ)) ω T)
      (proj : T → (Fin m → ℂ) × (E → ℂ))
      (a : PartialHomeomorph (M × (E → ℂ)) T)
      (b : (e : E) → PartialHomeomorph (ℂ × ℂ × (Fin m → ℂ) × ({e' : E // e' ≠ e} → ℂ)) T),
      a.source = {c | (∀ e, ‖c.2 e‖ < ρ ^ 2 / 4) ∧
        ∀ k, c.1 ∉ j k '' (P ×ˢ Metric.closedBall 0 (ρ / 2))} ∧
      (∀ e, (b e).source = {d | ‖d.1‖ < ρ ∧ ‖d.2.1‖ < ρ ∧ ‖d.1 * d.2.1‖ < ρ ^ 2 / 4 ∧
        d.2.2.1 ∈ P ∧ ∀ e', ‖d.2.2.2 e'‖ < ρ ^ 2 / 4}) ∧
      ContMDiff 𝓘(ℂ, (Fin (m + 1) → ℂ) × (E → ℂ)) 𝓘(ℂ, (Fin m → ℂ) × (E → ℂ)) ω proj ∧
      (∀ x, (proj x).1 ∈ P ∧ ∀ e, ‖(proj x).2 e‖ < ρ ^ 2 / 4) ∧
      (∀ K, IsCompact K → (∀ c ∈ K, c.1 ∈ P ∧ ∀ e, ‖c.2 e‖ < ρ ^ 2 / 4) →
        IsCompact (proj ⁻¹' K)) ∧
      ContMDiffOn (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ))
        𝓘(ℂ, (Fin (m + 1) → ℂ) × (E → ℂ)) ω a a.source ∧
      ContMDiffOn 𝓘(ℂ, (Fin (m + 1) → ℂ) × (E → ℂ))
        (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) ω a.symm a.target ∧
      (∀ e, ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ) × ({e' : E // e' ≠ e} → ℂ))
          𝓘(ℂ, (Fin (m + 1) → ℂ) × (E → ℂ)) ω (b e) (b e).source ∧
        ContMDiffOn 𝓘(ℂ, (Fin (m + 1) → ℂ) × (E → ℂ))
          𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ) × ({e' : E // e' ≠ e} → ℂ)) ω (b e).symm (b e).target) ∧
      (∀ c ∈ a.source, proj (a c) = (q c.1, c.2)) ∧
      (∀ e, ∀ d ∈ (b e).source, proj (b e d) =
        (d.2.2.1, Function.extend Subtype.val d.2.2.2 (fun _ => d.1 * d.2.1))) ∧
      a.target ∪ (⋃ e, (b e).target) = univ ∧
      Pairwise (fun e e' => Disjoint (b e).target (b e').target) ∧
      (∀ c ∈ a.source, ∀ e, ∀ d ∈ (b e).source, a c = b e d ↔
        ∃ (t : Fin m → ℂ) (z : ℂ), ρ / 2 < ‖z‖ ∧ ‖z‖ < ρ ∧ t ∈ P ∧
          (c.1 = j (e, true) (t, z) ∧ d = (z, c.2 e / z, t, fun e' => c.2 e'.1) ∨
            c.1 = j (e, false) (t, z) ∧ d = (c.2 e / z, z, t, fun e' => c.2 e'.1))) := by
  classical
  obtain ⟨t0, ht0⟩ := hPne
  -- the product coordinates
  let A : Set ℂ := {z | ρ / 2 < ‖z‖ ∧ ‖z‖ < ρ}
  have hAopen : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hmem : ∀ k τ z, τ ∈ P → ‖z‖ ≤ ρ → ((τ, z) : (Fin m → ℂ) × ℂ) ∈ (j k).source :=
    fun k τ z hτ hz => hsrc k ⟨hτ, mem_closedBall_zero_iff.2 hz⟩
  have huniq : ∀ k k' τ τ' (z z' : ℂ), τ ∈ P → ‖z‖ ≤ ρ → τ' ∈ P → ‖z'‖ ≤ ρ →
      j k (τ, z) = j k' (τ', z') → k = k' ∧ τ = τ' ∧ z = z' := by
    intro k k' τ τ' z z' hτ hz hτ' hz' h
    have hk : k = k' := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne)
        ⟨(τ, z), ⟨hτ, mem_closedBall_zero_iff.2 hz⟩, rfl⟩
        ⟨(τ', z'), ⟨hτ', mem_closedBall_zero_iff.2 hz'⟩, h.symm⟩
    subst hk
    have e := (j k).injOn (hmem k τ z hτ hz) (hmem k τ' z' hτ' hz') h
    exact ⟨rfl, congrArg Prod.fst e, congrArg Prod.snd e⟩
  have hDclosed : ∀ k (r : ℝ), r ≤ ρ → IsClosed (j k '' (P ×ˢ Metric.closedBall (0 : ℂ) r)) := by
    intro k r hr
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hP (q x) (hqP x)
    have hKP : Metric.closedBall (q x) (δ / 2) ⊆ P := fun y hy => hball (by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith))
    have hC : IsCompact (j k '' (Metric.closedBall (q x) (δ / 2) ×ˢ
        Metric.closedBall (0 : ℂ) r)) :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
        ((j k).continuousOn.mono fun c hc =>
          hsrc k ⟨hKP hc.1, Metric.closedBall_subset_closedBall hr hc.2⟩)
    have hO : IsOpen (q ⁻¹' Metric.ball (q x) (δ / 2)) :=
      Metric.isOpen_ball.preimage hq.continuous
    have hx' : x ∈ closure (q ⁻¹' Metric.ball (q x) (δ / 2) ∩
        j k '' (P ×ˢ Metric.closedBall (0 : ℂ) r)) :=
      hO.inter_closure ⟨Metric.mem_ball_self (half_pos hδ), hx⟩
    have hsub : q ⁻¹' Metric.ball (q x) (δ / 2) ∩ j k '' (P ×ˢ Metric.closedBall (0 : ℂ) r) ⊆
        j k '' (Metric.closedBall (q x) (δ / 2) ×ˢ Metric.closedBall (0 : ℂ) r) := by
      rintro _ ⟨hy, c, hc, rfl⟩
      have hcs : c ∈ (j k).source :=
        hsrc k ⟨hc.1, Metric.closedBall_subset_closedBall hr hc.2⟩
      rw [mem_preimage, hqj k c hcs] at hy
      exact ⟨c, ⟨Metric.ball_subset_closedBall hy, hc.2⟩, rfl⟩
    obtain ⟨c, hc, hcx⟩ := closure_minimal hsub hC.isClosed hx'
    exact ⟨c, ⟨hKP hc.1, hc.2⟩, hcx⟩
  have hOopen : ∀ k (U : Set ℂ), IsOpen U → (∀ z ∈ U, ‖z‖ ≤ ρ) → IsOpen (j k '' (P ×ˢ U)) :=
    fun k U hU hUρ => (j k).isOpen_image_of_subset_source (hP.prod hU)
      fun c hc => hmem k c.1 c.2 hc.1 (hUρ _ hc.2)
  -- the two kinds of pieces
  let Wo : Opens (M × (E → ℂ)) :=
    ⟨{c | (∀ e, ‖c.2 e‖ < ρ ^ 2 / 4) ∧
        ∀ k, c.1 ∉ j k '' (P ×ˢ Metric.closedBall (0 : ℂ) (ρ / 2))}, by
      refine IsOpen.and ?_ ?_
      · rw [setOf_forall]
        exact isOpen_iInter_of_finite fun e =>
          isOpen_lt ((continuous_apply e).comp continuous_snd).norm continuous_const
      · rw [setOf_forall]
        exact isOpen_iInter_of_finite fun k =>
          ((hDclosed k _ (by linarith)).preimage continuous_fst).isOpen_compl⟩
  let Λ : ∀ e : E, plumbTotalNeckModel m e ≃L[ℂ] plumbTotalModel m E := fun e =>
    ContinuousLinearEquiv.ofFinrankEq (plumbTotal_finrank m e)
  let Vo : E → Opens (plumbTotalModel m E) := fun e =>
    ⟨(Λ e).symm ⁻¹' plumbTotalNeck m P ρ e,
      (plumbTotalNeck_isOpen hP).preimage (Λ e).symm.continuous⟩
  have hsmall : ∀ (c z : ℂ), ‖c‖ < ρ ^ 2 / 4 → ρ / 2 < ‖z‖ → ‖c / z‖ < ρ / 2 := by
    intro c z hc hz
    rw [norm_div, div_lt_iff₀ (lt_trans (half_pos hρ) hz)]
    nlinarith
  have hfwdN : ∀ (e : E) (b : Bool) τ z (s : E → ℂ), τ ∈ P → z ∈ A →
      (∀ e', ‖s e'‖ < ρ ^ 2 / 4) → plumbTotalFwd e b τ z s ∈ plumbTotalNeck m P ρ e := by
    intro e b τ z s hτ hz hs
    have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (half_pos hρ) hz.1)
    have hc : ‖s e / z‖ < ρ := lt_trans (hsmall _ _ (hs e) hz.1) (by linarith)
    have hprod : ‖z * (s e / z)‖ < ρ ^ 2 / 4 := by
      rw [mul_div_cancel₀ _ hz0]
      exact hs e
    cases b
    · refine ⟨hc, hz.2, ?_, hτ, fun e' => hs _⟩
      change ‖s e / z * z‖ < ρ ^ 2 / 4
      rw [mul_comm]
      exact hprod
    · exact ⟨hz.2, hc, hprod, hτ, fun e' => hs _⟩
  have hv0 : ∀ e : E, Λ e (0, 0, t0, 0) ∈ Vo e := by
    intro e
    change (Λ e).symm (Λ e (0, 0, t0, 0)) ∈ plumbTotalNeck m P ρ e
    rw [(Λ e).symm_apply_apply]
    refine ⟨?_, ?_, ?_, ht0, fun e' => ?_⟩
    · change ‖(0 : ℂ)‖ < ρ
      rw [norm_zero]
      exact hρ
    · change ‖(0 : ℂ)‖ < ρ
      rw [norm_zero]
      exact hρ
    · change ‖(0 : ℂ) * 0‖ < ρ ^ 2 / 4
      rw [mul_zero, norm_zero]
      positivity
    · change ‖(0 : ℂ)‖ < ρ ^ 2 / 4
      rw [norm_zero]
      positivity
  have hw0 : Nonempty Wo := by
    by_cases hE : Nonempty E
    · obtain ⟨e0⟩ := hE
      have hn : ‖((3 * ρ / 4 : ℝ) : ℂ)‖ = 3 * ρ / 4 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine ⟨⟨(j (e0, true) (t0, ((3 * ρ / 4 : ℝ) : ℂ)), 0), fun e => ?_, fun k hk => ?_⟩⟩
      · change ‖(0 : ℂ)‖ < ρ ^ 2 / 4
        rw [norm_zero]
        positivity
      · obtain ⟨⟨τ, z⟩, ⟨hτ, hz⟩, h⟩ := hk
        rw [mem_closedBall_zero_iff] at hz
        obtain ⟨-, -, h3⟩ := huniq _ _ _ _ _ _ hτ (by linarith) ht0 (by rw [hn]; linarith) h
        rw [h3, hn] at hz
        linarith
    · obtain ⟨x⟩ := ‹Nonempty M›
      exact ⟨⟨(x, 0), fun e => (hE ⟨e⟩).elim, fun k => (hE ⟨k.1⟩).elim⟩⟩
  obtain ⟨w0⟩ := hw0
  -- the gluing maps
  let bOf : E → Wo → Bool := fun e w => decide (w.1.1 ∈ j (e, true) '' (P ×ˢ A))
  let fwd : ∀ e : E, Wo → plumbTotalNeckModel m e := fun e w =>
    plumbTotalFwd e (bOf e w) ((j (e, bOf e w)).symm w.1.1).1
      ((j (e, bOf e w)).symm w.1.1).2 w.1.2
  have hfwd : ∀ (e : E) (w : Wo) (b : Bool) τ z, τ ∈ P → z ∈ A → w.1.1 = j (e, b) (τ, z) →
      fwd e w = plumbTotalFwd e b τ z w.1.2 := by
    intro e w b τ z hτ hz h
    have hb : bOf e w = b := by
      cases b
      · refine decide_eq_false ?_
        rintro ⟨⟨τ', z'⟩, ⟨hτ', hz'⟩, h'⟩
        have h1 := (huniq _ _ _ _ _ _ hτ' hz'.2.le hτ hz.2.le (h'.trans h)).1
        simp at h1
      · exact decide_eq_true ⟨(τ, z), ⟨hτ, hz⟩, h.symm⟩
    have hc : (j (e, b)).symm w.1.1 = (τ, z) := by
      rw [h]
      exact (j (e, b)).left_inv (hmem _ _ _ hτ hz.2.le)
    change plumbTotalFwd e (bOf e w) ((j (e, bOf e w)).symm w.1.1).1
      ((j (e, bOf e w)).symm w.1.1).2 w.1.2 = _
    rw [hb, hc]
  let Sb : E → Bool → Set Wo := fun e b => {w | w.1.1 ∈ j (e, b) '' (P ×ˢ A)}
  let S : E → Set Wo := fun e => Sb e true ∪ Sb e false
  have hSb_open : ∀ e b, IsOpen (Sb e b) := fun e b =>
    (hOopen _ A hAopen fun z hz => hz.2.le).preimage
      (continuous_fst.comp continuous_subtype_val)
  have hS : ∀ (e : E) (w : Wo), w ∈ S e ↔
      ∃ b τ z, τ ∈ P ∧ z ∈ A ∧ w.1.1 = j (e, b) (τ, z) := by
    intro e w
    constructor
    · rintro (⟨⟨τ, z⟩, ⟨hτ, hz⟩, h⟩ | ⟨⟨τ, z⟩, ⟨hτ, hz⟩, h⟩)
      · exact ⟨true, τ, z, hτ, hz, h.symm⟩
      · exact ⟨false, τ, z, hτ, hz, h.symm⟩
    · rintro ⟨b, τ, z, hτ, hz, h⟩
      cases b
      · exact Or.inr ⟨(τ, z), ⟨hτ, hz⟩, h.symm⟩
      · exact Or.inl ⟨(τ, z), ⟨hτ, hz⟩, h.symm⟩
  let toF : ∀ e : E, Wo → Vo e := fun e w =>
    if h : Λ e (fwd e w) ∈ Vo e then ⟨Λ e (fwd e w), h⟩ else ⟨_, hv0 e⟩
  have htoF : ∀ (e : E) (w : Wo) (b : Bool) τ z, τ ∈ P → z ∈ A → w.1.1 = j (e, b) (τ, z) →
      (toF e w : plumbTotalModel m E) = Λ e (plumbTotalFwd e b τ z w.1.2) := by
    intro e w b τ z hτ hz h
    have h1 := hfwd e w b τ z hτ hz h
    have h2 : Λ e (fwd e w) ∈ Vo e := by
      change (Λ e).symm (Λ e (fwd e w)) ∈ plumbTotalNeck m P ρ e
      rw [(Λ e).symm_apply_apply, h1]
      exact hfwdN e b τ z _ hτ hz w.2.1
    have h3 : toF e w = ⟨Λ e (fwd e w), h2⟩ := dif_pos h2
    rw [h3]
    exact congrArg (Λ e) h1
  let bb : ∀ e : E, Vo e → Bool := fun e v => decide (ρ / 2 < ‖((Λ e).symm v.1).1‖)
  let bwd : ∀ e : E, Vo e → M × (E → ℂ) := fun e v =>
    (j (e, bb e v) (((Λ e).symm v.1).2.2.1, plumbTotalZ (bb e v) ((Λ e).symm v.1)),
      plumbTotalS ((Λ e).symm v.1))
  have hneckv : ∀ (e : E) (v : Vo e), (Λ e).symm v.1 ∈ plumbTotalNeck m P ρ e := fun e v => v.2
  have hZlt : ∀ (e : E) (v : Vo e) b, ‖plumbTotalZ b ((Λ e).symm v.1)‖ < ρ := by
    intro e v b
    cases b
    · exact (hneckv e v).2.1
    · exact (hneckv e v).1
  have hbb : ∀ (e : E) (v : Vo e) b, ρ / 2 < ‖plumbTotalZ b ((Λ e).symm v.1)‖ → bb e v = b := by
    intro e v b h
    cases b
    · refine decide_eq_false fun h' => ?_
      have h1 := (hneckv e v).2.2.1
      rw [norm_mul] at h1
      change ρ / 2 < ‖((Λ e).symm v.1).2.1‖ at h
      nlinarith
    · exact decide_eq_true h
  have hbwd : ∀ (e : E) (v : Vo e) b, ρ / 2 < ‖plumbTotalZ b ((Λ e).symm v.1)‖ →
      bwd e v = (j (e, b) (((Λ e).symm v.1).2.2.1, plumbTotalZ b ((Λ e).symm v.1)),
        plumbTotalS ((Λ e).symm v.1)) := by
    intro e v b h
    change (j (e, bb e v) (((Λ e).symm v.1).2.2.1, plumbTotalZ (bb e v) ((Λ e).symm v.1)),
      plumbTotalS ((Λ e).symm v.1)) = _
    rw [hbb e v b h]
  have hSsmall : ∀ (e : E) (v : Vo e) e', ‖plumbTotalS ((Λ e).symm v.1) e'‖ < ρ ^ 2 / 4 := by
    intro e v e'
    unfold plumbTotalS
    split_ifs with h
    · exact (hneckv e v).2.2.1
    · exact (hneckv e v).2.2.2.2 _
  have hbwdW : ∀ (e : E) (v : Vo e) b, ρ / 2 < ‖plumbTotalZ b ((Λ e).symm v.1)‖ →
      bwd e v ∈ Wo := by
    intro e v b h
    rw [hbwd e v b h]
    refine ⟨hSsmall e v, fun k hk => ?_⟩
    obtain ⟨⟨τ, z⟩, ⟨hτ, hz⟩, h'⟩ := hk
    rw [mem_closedBall_zero_iff] at hz
    obtain ⟨-, -, h3⟩ :=
      huniq _ _ _ _ _ _ hτ (by linarith) (hneckv e v).2.2.2.1 (hZlt e v b).le h'
    rw [h3] at hz
    linarith
  let invF : ∀ e : E, Vo e → Wo := fun e v =>
    if h : bwd e v ∈ Wo then ⟨bwd e v, h⟩ else w0
  have hinvF : ∀ (e : E) (v : Vo e) b, ρ / 2 < ‖plumbTotalZ b ((Λ e).symm v.1)‖ →
      (invF e v).1 = (j (e, b) (((Λ e).symm v.1).2.2.1, plumbTotalZ b ((Λ e).symm v.1)),
        plumbTotalS ((Λ e).symm v.1)) := by
    intro e v b h
    have h1 : invF e v = ⟨bwd e v, hbwdW e v b h⟩ := dif_pos (hbwdW e v b h)
    rw [h1]
    exact hbwd e v b h
  let Tg : ∀ e : E, Set (Vo e) := fun e =>
    {v | ρ / 2 < ‖((Λ e).symm v.1).1‖ ∨ ρ / 2 < ‖((Λ e).symm v.1).2.1‖}
  have hTg : ∀ (e : E) (v : Vo e), v ∈ Tg e ↔
      ∃ b, ρ / 2 < ‖plumbTotalZ b ((Λ e).symm v.1)‖ := by
    intro e v
    constructor
    · rintro (h | h)
      exacts [⟨true, h⟩, ⟨false, h⟩]
    · rintro ⟨b, h⟩
      cases b
      exacts [Or.inr h, Or.inl h]
  have hms : ∀ (e : E), ∀ w ∈ S e, toF e w ∈ Tg e := by
    intro e w hw
    obtain ⟨b, τ, z, hτ, hz, h⟩ := (hS e w).1 hw
    refine (hTg e _).2 ⟨b, ?_⟩
    rw [htoF e w b τ z hτ hz h, (Λ e).symm_apply_apply, plumbTotalZ_fwd]
    exact hz.1
  have hmt : ∀ (e : E), ∀ v ∈ Tg e, invF e v ∈ S e := by
    intro e v hv
    obtain ⟨b, h⟩ := (hTg e v).1 hv
    refine (hS e _).2 ⟨b, ((Λ e).symm v.1).2.2.1, plumbTotalZ b ((Λ e).symm v.1),
      (hneckv e v).2.2.2.1, ⟨h, hZlt e v b⟩, ?_⟩
    rw [hinvF e v b h]
  have hli : ∀ (e : E), ∀ w ∈ S e, invF e (toF e w) = w := by
    intro e w hw
    obtain ⟨b, τ, z, hτ, hz, h⟩ := (hS e w).1 hw
    have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (half_pos hρ) hz.1)
    have hd : (Λ e).symm (toF e w).1 = plumbTotalFwd e b τ z w.1.2 := by
      rw [htoF e w b τ z hτ hz h, (Λ e).symm_apply_apply]
    refine Subtype.ext ?_
    rw [hinvF e (toF e w) b (by rw [hd, plumbTotalZ_fwd]; exact hz.1), hd, plumbTotalZ_fwd,
      plumbTotalS_fwd _ _ _ _ _ hz0]
    exact Prod.ext h.symm rfl
  have hri : ∀ (e : E), ∀ v ∈ Tg e, toF e (invF e v) = v := by
    intro e v hv
    obtain ⟨b, h⟩ := (hTg e v).1 hv
    have hz0 : plumbTotalZ b ((Λ e).symm v.1) ≠ 0 :=
      norm_pos_iff.1 (lt_trans (half_pos hρ) h)
    refine Subtype.ext ?_
    rw [htoF e (invF e v) b ((Λ e).symm v.1).2.2.1 (plumbTotalZ b ((Λ e).symm v.1))
      (hneckv e v).2.2.2.1 ⟨h, hZlt e v b⟩ (by rw [hinvF e v b h])]
    rw [hinvF e v b h]
    change Λ e (plumbTotalFwd e b ((Λ e).symm v.1).2.2.1 (plumbTotalZ b ((Λ e).symm v.1))
      (plumbTotalS ((Λ e).symm v.1))) = v.1
    rw [plumbTotalFwd_S b _ hz0, (Λ e).apply_symm_apply]
  have hTgb_open : ∀ (e : E) b,
      IsOpen {v : Vo e | ρ / 2 < ‖plumbTotalZ b ((Λ e).symm v.1)‖} := by
    intro e b
    have hc : Continuous fun v : Vo e => (Λ e).symm v.1 :=
      (Λ e).symm.continuous.comp continuous_subtype_val
    cases b
    · exact isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp hc)).norm
    · exact isOpen_lt continuous_const (continuous_fst.comp hc).norm
  -- analyticity of the gluing maps
  letI hWcs : ChartedSpace (plumbTotalModel m E) Wo :=
    (inferInstance : ChartedSpace (ModelProd (Fin (m + 1) → ℂ) (E → ℂ)) Wo)
  haveI hWm : IsManifold 𝓘(ℂ, plumbTotalModel m E) ω Wo := by
    have e : 𝓘(ℂ, plumbTotalModel m E) =
        (show ModelWithCorners ℂ (plumbTotalModel m E) (plumbTotalModel m E) from
          𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) := modelWithCornersSelf_prod
    rw [e]
    exact (inferInstance : IsManifold (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) ω Wo)
  have hval1 : ContMDiff (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      (fun w : Wo => w.1.1) := contMDiff_fst.comp contMDiff_subtype_val
  have hval2 : ContMDiff (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) 𝓘(ℂ, E → ℂ) ω
      (fun w : Wo => w.1.2) := contMDiff_snd.comp contMDiff_subtype_val
  have hφ : ∀ e : E, ContMDiffOn 𝓘(ℂ, plumbTotalModel m E) 𝓘(ℂ, plumbTotalModel m E) ω
      (toF e) (S e) := by
    intro e
    refine plumbTotal_contMDiffOn_of_val _ _ (Vo e) (plumbTotal_srcProd _ ?_)
    have hb : ∀ b, ∀ w ∈ Sb e b,
        ContMDiffAt (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) 𝓘(ℂ, plumbTotalModel m E) ω
          (fun w : Wo => (toF e w : plumbTotalModel m E)) w := by
      intro b w hwS
      have hwS' := hwS
      obtain ⟨⟨τ, z⟩, ⟨hτ, hz⟩, h⟩ := hwS'
      have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (half_pos hρ) hz.1)
      have htz : (j (e, b)).symm w.1.1 = (τ, z) := by
        rw [← h]
        exact (j (e, b)).left_inv (hmem _ _ _ hτ hz.2.le)
      have hwt : w.1.1 ∈ (j (e, b)).target := by
        rw [← h]
        exact (j (e, b)).map_source (hmem _ _ _ hτ hz.2.le)
      have h2 : ContMDiffAt (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) 𝓘(ℂ, (Fin m → ℂ) × ℂ) ω
          (fun w : Wo => (j (e, b)).symm w.1.1) w :=
        ((hj' (e, b)).contMDiffAt ((j (e, b)).open_target.mem_nhds hwt)).comp w hval1.contMDiffAt
      have hG : ContDiffAt ℂ ω (fun p : ((Fin m → ℂ) × ℂ) × (E → ℂ) =>
          Λ e (plumbTotalFwd e b p.1.1 p.1.2 p.2)) ((j (e, b)).symm w.1.1, w.1.2) := by
        rw [htz]
        refine (Λ e).contDiff.contDiffAt.comp _ ?_
        have h1 : ContDiffAt ℂ ω (fun p : ((Fin m → ℂ) × ℂ) × (E → ℂ) => p.1.2)
            ((τ, z), w.1.2) := (contDiff_snd.comp contDiff_fst).contDiffAt
        have h3 : ContDiffAt ℂ ω (fun p : ((Fin m → ℂ) × ℂ) × (E → ℂ) => p.2 e / p.1.2)
            ((τ, z), w.1.2) :=
          (((contDiff_apply ℂ ℂ e).comp contDiff_snd).contDiffAt).div h1 hz0
        have h4 : ContDiffAt ℂ ω (fun p : ((Fin m → ℂ) × ℂ) × (E → ℂ) => p.1.1)
            ((τ, z), w.1.2) := (contDiff_fst.comp contDiff_fst).contDiffAt
        have h5 : ContDiffAt ℂ ω (fun p : ((Fin m → ℂ) × ℂ) × (E → ℂ) =>
            fun e' : {e' : E // e' ≠ e} => p.2 e'.1) ((τ, z), w.1.2) :=
          (contDiff_pi.2 fun e' : {e' : E // e' ≠ e} =>
            (contDiff_apply ℂ ℂ (e' : E)).comp contDiff_snd).contDiffAt
        cases b
        · exact h3.prod (h1.prod (h4.prod h5))
        · exact h1.prod (h3.prod (h4.prod h5))
      have hH : ContMDiffAt (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ))
          𝓘(ℂ, ((Fin m → ℂ) × ℂ) × (E → ℂ)) ω
          (fun w : Wo => ((j (e, b)).symm w.1.1, w.1.2)) w :=
        h2.prod_mk_space hval2.contMDiffAt
      refine (hG.contMDiffAt.comp w hH).congr_of_eventuallyEq ?_
      filter_upwards [(hSb_open e b).mem_nhds hwS] with w' hw'
      obtain ⟨⟨τ', z'⟩, ⟨hτ', hz'⟩, h'⟩ := hw'
      have htz' : (j (e, b)).symm w'.1.1 = (τ', z') := by
        rw [← h']
        exact (j (e, b)).left_inv (hmem _ _ _ hτ' hz'.2.le)
      change (toF e w' : plumbTotalModel m E) = Λ e (plumbTotalFwd e b
        ((j (e, b)).symm w'.1.1).1 ((j (e, b)).symm w'.1.1).2 w'.1.2)
      rw [htz']
      exact htoF e w' b τ' z' hτ' hz' h'.symm
    intro w hw
    rcases hw with hw | hw
    · exact (hb true w hw).contMDiffWithinAt
    · exact (hb false w hw).contMDiffWithinAt
  have hφ' : ∀ e : E, ContMDiffOn 𝓘(ℂ, plumbTotalModel m E) 𝓘(ℂ, plumbTotalModel m E) ω
      (invF e) (Tg e) := by
    intro e
    refine plumbTotal_tgtProd _ ?_
    refine plumbTotal_contMDiffOn_of_val _
      (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) Wo ?_
    have hb : ∀ b, ∀ v : Vo e, ρ / 2 < ‖plumbTotalZ b ((Λ e).symm v.1)‖ →
        ContMDiffAt 𝓘(ℂ, plumbTotalModel m E)
          (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) ω (fun v : Vo e => (invF e v).1) v := by
      intro b v hv
      have hL : ContDiff ℂ ω (Λ e).symm := (Λ e).symm.contDiff
      have hlin : ContDiff ℂ ω (fun x : plumbTotalModel m E =>
          (((Λ e).symm x).2.2.1, plumbTotalZ b ((Λ e).symm x))) := by
        have h1 : ContDiff ℂ ω (fun x : plumbTotalModel m E => ((Λ e).symm x).2.2.1) :=
          contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp hL))
        cases b
        · exact h1.prod (contDiff_fst.comp (contDiff_snd.comp hL))
        · exact h1.prod (contDiff_fst.comp hL)
      have h1 : ContMDiffAt 𝓘(ℂ, plumbTotalModel m E) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
          (fun v : Vo e => j (e, b)
            (((Λ e).symm v.1).2.2.1, plumbTotalZ b ((Λ e).symm v.1))) v :=
        ((hj (e, b)).contMDiffAt ((j (e, b)).open_source.mem_nhds
          (hmem _ _ _ (hneckv e v).2.2.2.1 (hZlt e v b).le))).comp v
          (hlin.contMDiff.comp contMDiff_subtype_val).contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℂ, plumbTotalModel m E) 𝓘(ℂ, E → ℂ) ω
          (fun v : Vo e => plumbTotalS ((Λ e).symm v.1)) v :=
        ((plumbTotalS_contDiff.comp hL).contMDiff.comp contMDiff_subtype_val).contMDiffAt
      refine (h1.prod_mk h2).congr_of_eventuallyEq ?_
      filter_upwards [(hTgb_open e b).mem_nhds hv] with v' hv'
      exact hinvF e v' b hv'
    intro v hv
    obtain ⟨b, h⟩ := (hTg e v).1 hv
    exact (hb b v h).contMDiffWithinAt
  let φ : ∀ e : E, PartialHomeomorph Wo (Vo e) := fun e =>
    { toFun := toF e
      invFun := invF e
      source := S e
      target := Tg e
      map_source' := fun w hw => hms e w hw
      map_target' := fun v hv => hmt e v hv
      left_inv' := fun w hw => hli e w hw
      right_inv' := fun v hv => hri e v hv
      open_source := (hSb_open e true).union (hSb_open e false)
      open_target := (hTgb_open e true).union (hTgb_open e false)
      continuousOn_toFun := (hφ e).continuousOn
      continuousOn_invFun := (hφ' e).continuousOn }
  have hφd : Pairwise (fun e e' => Disjoint (φ e).source (φ e').source) := by
    intro e e' hne
    refine Set.disjoint_left.2 fun w h h' => hne ?_
    obtain ⟨b, τ, z, hτ, hz, h1⟩ := (hS e w).1 h
    obtain ⟨b', τ', z', hτ', hz', h2⟩ := (hS e' w).1 h'
    exact congrArg Prod.fst
      (huniq _ _ _ _ _ _ hτ hz.2.le hτ' hz'.2.le (h1.symm.trans h2)).1
  have hφc : ∀ e : E, IsClosed {p : Wo × Vo e | p.1 ∈ (φ e).source ∧ φ e p.1 = p.2} := by
    intro e
    have heq : {p : Wo × Vo e | p.1 ∈ (φ e).source ∧ φ e p.1 = p.2} =
        {p : Wo × Vo e | p.1.1.2 = plumbTotalS ((Λ e).symm p.2.1)} ∩
          ⋃ b : Bool, {p : Wo × Vo e | p.1.1.1 = j (e, b)
            (((Λ e).symm p.2.1).2.2.1, plumbTotalZ b ((Λ e).symm p.2.1))} := by
      ext ⟨w, v⟩
      constructor
      · rintro ⟨hw, hv⟩
        change w ∈ S e at hw
        change toF e w = v at hv
        have ht : v ∈ Tg e := hv ▸ hms e w hw
        obtain ⟨b, h⟩ := (hTg e v).1 ht
        have hw' : invF e v = w := by rw [← hv, hli e w hw]
        have h1 := hinvF e v b h
        rw [hw'] at h1
        exact ⟨congrArg Prod.snd h1, mem_iUnion.2 ⟨b, congrArg Prod.fst h1⟩⟩
      · rintro ⟨hs, hc⟩
        obtain ⟨b, hc⟩ := mem_iUnion.1 hc
        change w.1.2 = plumbTotalS ((Λ e).symm v.1) at hs
        change w.1.1 = j (e, b)
          (((Λ e).symm v.1).2.2.1, plumbTotalZ b ((Λ e).symm v.1)) at hc
        have h : ρ / 2 < ‖plumbTotalZ b ((Λ e).symm v.1)‖ := by
          by_contra hle
          exact w.2.2 (e, b) ⟨_, ⟨(hneckv e v).2.2.2.1,
            mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩, hc.symm⟩
        have hw' : invF e v = w := by
          refine Subtype.ext ?_
          rw [hinvF e v b h]
          exact Prod.ext hc.symm hs.symm
        have ht : v ∈ Tg e := (hTg e v).2 ⟨b, h⟩
        refine ⟨?_, ?_⟩
        · change w ∈ S e
          rw [← hw']
          exact hmt e v ht
        · change toF e w = v
          rw [← hw']
          exact hri e v ht
    rw [heq]
    have hc : Continuous fun p : Wo × Vo e => (Λ e).symm p.2.1 :=
      (Λ e).symm.continuous.comp (continuous_subtype_val.comp continuous_snd)
    refine IsClosed.inter
      (isClosed_eq (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
        (plumbTotalS_contDiff.continuous.comp hc))
      (isClosed_iUnion_of_finite fun b =>
        isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)) ?_)
    have hpair : Continuous fun p : Wo × Vo e =>
        (((Λ e).symm p.2.1).2.2.1, plumbTotalZ b ((Λ e).symm p.2.1)) := by
      refine (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hc))).prod_mk ?_
      cases b
      · exact continuous_fst.comp (continuous_snd.comp hc)
      · exact continuous_fst.comp hc
    exact (j (e, b)).continuousOn.comp_continuous hpair fun p =>
      hmem _ _ _ (hneckv e p.2).2.2.2.1 (hZlt e p.2 b).le
  haveI : Nonempty Wo := ⟨w0⟩
  haveI : ∀ e : E, Nonempty (Vo e) := fun e => ⟨⟨_, hv0 e⟩⟩
  obtain ⟨T, iT, iT2, iC, iM, a0, b0, ha0s, hb0s, ha0, ha0', hb0, hrel, hbdis, hcover⟩ :=
    plumbingGlue (plumbTotalModel m E) Wo E (fun e => Vo e) φ hφ hφ' hφd hφc
  have ha0inj : Function.Injective a0 := fun w w' h =>
    a0.injOn (ha0s ▸ mem_univ w) (ha0s ▸ mem_univ w') h
  have hb0inj : ∀ e : E, Function.Injective (b0 e) := fun e v v' h =>
    (b0 e).injOn (hb0s e ▸ mem_univ v) (hb0s e ▸ mem_univ v') h
  have hb0e : ∀ (e e' : E) (v : Vo e) (v' : Vo e'), b0 e v = b0 e' v' → e = e' := by
    intro e e' v v' h
    by_contra hne
    exact Set.disjoint_left.1 (hbdis hne) ((b0 e).map_source (hb0s e ▸ mem_univ v))
      (h ▸ (b0 e').map_source (hb0s e' ▸ mem_univ v'))
  -- the projection
  let pW : Wo → (Fin m → ℂ) × (E → ℂ) := fun w => (q w.1.1, w.1.2)
  let pV : ∀ e : E, Vo e → (Fin m → ℂ) × (E → ℂ) := fun e v =>
    (((Λ e).symm v.1).2.2.1, plumbTotalS ((Λ e).symm v.1))
  have hcomp : ∀ (e : E) (w : Wo), w ∈ S e → pV e (toF e w) = pW w := by
    intro e w hw
    obtain ⟨b, τ, z, hτ, hz, h⟩ := (hS e w).1 hw
    have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (half_pos hρ) hz.1)
    have hd : (Λ e).symm (toF e w).1 = plumbTotalFwd e b τ z w.1.2 := by
      rw [htoF e w b τ z hτ hz h, (Λ e).symm_apply_apply]
    refine Prod.ext ?_ ?_
    · change ((Λ e).symm (toF e w).1).2.2.1 = q w.1.1
      rw [hd, h, hqj _ _ (hmem _ _ _ hτ hz.2.le)]
      rfl
    · change plumbTotalS ((Λ e).symm (toF e w).1) = w.1.2
      rw [hd, plumbTotalS_fwd _ _ _ _ _ hz0]
  let proj : T → (Fin m → ℂ) × (E → ℂ) := fun t =>
    if h : ∃ w, a0 w = t then pW h.choose
    else if h' : ∃ (e : E) (v : Vo e), b0 e v = t then pV h'.choose h'.choose_spec.choose
    else 0
  have hpa : ∀ w, proj (a0 w) = pW w := by
    intro w
    have h : ∃ w', a0 w' = a0 w := ⟨w, rfl⟩
    have h1 : proj (a0 w) = pW h.choose := dif_pos h
    rw [h1, ha0inj h.choose_spec]
  have hpb : ∀ (e : E) (v : Vo e), proj (b0 e v) = pV e v := by
    intro e v
    by_cases h : ∃ w, a0 w = b0 e v
    · obtain ⟨w, hw⟩ := h
      obtain ⟨hwS, hwv⟩ := (hrel w e v).1 hw
      rw [← hw, hpa, ← hcomp e w hwS]
      exact congrArg (pV e) hwv
    · have h' : ∃ (e' : E) (v' : Vo e'), b0 e' v' = b0 e v := ⟨e, v, rfl⟩
      have h1 : proj (b0 e v) = pV h'.choose h'.choose_spec.choose := by
        change dite _ _ _ = _
        rw [dif_neg h, dif_pos h']
      have key : ∀ (e' : E) (v' : Vo e'), b0 e' v' = b0 e v → pV e' v' = pV e v := by
        intro e' v' h2
        obtain rfl := hb0e _ _ _ _ h2
        rw [hb0inj _ h2]
      rw [h1]
      exact key _ _ h'.choose_spec.choose_spec
  have hcov : ∀ t : T, (∃ w, a0 w = t) ∨ ∃ (e : E) (v : Vo e), b0 e v = t := by
    intro t
    have ht : t ∈ a0.target ∪ ⋃ e, (b0 e).target := hcover ▸ mem_univ t
    rcases ht with ht | ht
    · exact Or.inl ⟨_, a0.right_inv ht⟩
    · obtain ⟨e, ht⟩ := mem_iUnion.1 ht
      exact Or.inr ⟨e, _, (b0 e).right_inv ht⟩
  have hpW : ContMDiff 𝓘(ℂ, plumbTotalModel m E) 𝓘(ℂ, (Fin m → ℂ) × (E → ℂ)) ω pW := by
    have h : ContMDiff (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ))
        𝓘(ℂ, (Fin m → ℂ) × (E → ℂ)) ω pW := (hq.comp hval1).prod_mk_space hval2
    exact contMDiffOn_univ.1 (plumbTotal_srcProd _ (contMDiffOn_univ.2 h))
  have hpV : ∀ e : E, ContMDiff 𝓘(ℂ, plumbTotalModel m E)
      𝓘(ℂ, (Fin m → ℂ) × (E → ℂ)) ω (pV e) := by
    intro e
    have hL : ContDiff ℂ ω (Λ e).symm := (Λ e).symm.contDiff
    have h : ContDiff ℂ ω (fun x : plumbTotalModel m E =>
        (((Λ e).symm x).2.2.1, plumbTotalS ((Λ e).symm x))) :=
      (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp hL))).prod
        (plumbTotalS_contDiff.comp hL)
    exact h.contMDiff.comp contMDiff_subtype_val
  have hproj : ContMDiff 𝓘(ℂ, plumbTotalModel m E) 𝓘(ℂ, (Fin m → ℂ) × (E → ℂ)) ω proj := by
    intro t
    have ht : t ∈ a0.target ∪ ⋃ e, (b0 e).target := hcover ▸ mem_univ t
    rcases ht with ht | ht
    · have h := ((contMDiffOn_univ.2 hpW).comp ha0' subset_preimage_univ).contMDiffAt
        (a0.open_target.mem_nhds ht)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [a0.open_target.mem_nhds ht] with t' ht'
      change proj t' = pW (a0.symm t')
      rw [← hpa, a0.right_inv ht']
    · obtain ⟨e, ht⟩ := mem_iUnion.1 ht
      have h := ((contMDiffOn_univ.2 (hpV e)).comp (hb0 e).2 subset_preimage_univ).contMDiffAt
        ((b0 e).open_target.mem_nhds ht)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [(b0 e).open_target.mem_nhds ht] with t' ht'
      change proj t' = pV e ((b0 e).symm t')
      rw [← hpb, (b0 e).right_inv ht']
  have hval : ∀ t, (proj t).1 ∈ P ∧ ∀ e, ‖(proj t).2 e‖ < ρ ^ 2 / 4 := by
    intro t
    rcases hcov t with ⟨w, rfl⟩ | ⟨e, v, rfl⟩
    · rw [hpa]
      exact ⟨hqP _, w.2.1⟩
    · rw [hpb]
      exact ⟨(hneckv e v).2.2.2.1, hSsmall e v⟩
  have hproper : ∀ K : Set ((Fin m → ℂ) × (E → ℂ)), IsCompact K →
      (∀ c ∈ K, c.1 ∈ P ∧ ∀ e, ‖c.2 e‖ < ρ ^ 2 / 4) → IsCompact (proj ⁻¹' K) := by
    intro K hK hKs
    let O : Set M := ⋃ k, j k '' (P ×ˢ Metric.ball (0 : ℂ) (3 * ρ / 4))
    have hOo : IsOpen O := isOpen_iUnion fun k => hOopen k _ Metric.isOpen_ball fun z hz => by
      rw [mem_ball_zero_iff] at hz
      linarith
    let C1 : Set Wo := {w | pW w ∈ K ∧ w.1.1 ∉ O}
    let C2 : ∀ e : E, Set (Vo e) := fun e => {v | pV e v ∈ K ∧
      ‖((Λ e).symm v.1).1‖ ≤ 3 * ρ / 4 ∧ ‖((Λ e).symm v.1).2.1‖ ≤ 3 * ρ / 4}
    have hC1 : IsCompact C1 := by
      rw [Subtype.isCompact_iff]
      have himg : (Subtype.val '' C1 : Set (M × (E → ℂ))) =
          ((q ⁻¹' (Prod.fst '' K)) ×ˢ (Prod.snd '' K)) ∩
            {c : M × (E → ℂ) | (q c.1, c.2) ∈ K ∧ c.1 ∉ O} := by
        ext c
        constructor
        · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨⟨_, h1, rfl⟩, ⟨_, h1, rfl⟩⟩, h1, h2⟩
        · rintro ⟨-, h1, h2⟩
          have hc : c ∈ Wo := by
            refine ⟨(hKs _ h1).2, fun k hk => h2 (mem_iUnion.2 ⟨k, ?_⟩)⟩
            exact image_subset _ (Set.prod_mono subset_rfl
              (Metric.closedBall_subset_ball (by linarith))) hk
          exact ⟨⟨c, hc⟩, ⟨h1, h2⟩, rfl⟩
      rw [himg]
      refine ((hprop _ (hK.image continuous_fst) ?_).prod
        (hK.image continuous_snd)).inter_right ?_
      · rintro _ ⟨c, hc, rfl⟩
        exact (hKs c hc).1
      · exact (hK.isClosed.preimage
          ((hq.continuous.comp continuous_fst).prod_mk continuous_snd)).inter
          (hOo.preimage continuous_fst).isClosed_compl
    have hC2 : ∀ e : E, IsCompact (C2 e) := by
      intro e
      rw [Subtype.isCompact_iff]
      let D : Set (plumbTotalNeckModel m e) :=
        (Metric.closedBall (0 : ℂ) (3 * ρ / 4) ×ˢ (Metric.closedBall (0 : ℂ) (3 * ρ / 4) ×ˢ
          ((Prod.fst '' K) ×ˢ Set.pi univ (fun _ => Metric.closedBall (0 : ℂ) (ρ ^ 2 / 4))))) ∩
          {d | (d.2.2.1, plumbTotalS d) ∈ K}
      have hD : IsCompact D := by
        refine ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
          ((hK.image continuous_fst).prod
            (isCompact_univ_pi fun _ => isCompact_closedBall _ _)))).inter_right ?_
        exact hK.isClosed.preimage
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prod_mk
            plumbTotalS_contDiff.continuous)
      have himg : (Subtype.val '' C2 e : Set (plumbTotalModel m E)) = Λ e '' D := by
        ext x
        constructor
        · rintro ⟨v, ⟨h1, h2, h3⟩, rfl⟩
          refine ⟨(Λ e).symm v.1, ⟨⟨mem_closedBall_zero_iff.2 h2,
            mem_closedBall_zero_iff.2 h3, ⟨_, h1, rfl⟩, fun e' _ =>
              mem_closedBall_zero_iff.2 ((hneckv e v).2.2.2.2 e').le⟩, h1⟩,
            (Λ e).apply_symm_apply _⟩
        · rintro ⟨d, ⟨⟨h2, h3, -, -⟩, h1⟩, rfl⟩
          rw [mem_closedBall_zero_iff] at h2 h3
          have hd : d ∈ plumbTotalNeck m P ρ e := by
            have hK' := hKs _ h1
            refine ⟨by linarith, by linarith, ?_, hK'.1, fun e' => ?_⟩
            · have h4 := hK'.2 e
              have h5 : plumbTotalS d e = d.1 * d.2.1 := dif_pos rfl
              change ‖plumbTotalS d e‖ < ρ ^ 2 / 4 at h4
              rwa [h5] at h4
            · have h4 := hK'.2 e'.1
              have h5 : plumbTotalS d e'.1 = d.2.2.2 e' := dif_neg e'.2
              change ‖plumbTotalS d e'.1‖ < ρ ^ 2 / 4 at h4
              rwa [h5] at h4
          have hx : Λ e d ∈ Vo e := by
            change (Λ e).symm (Λ e d) ∈ plumbTotalNeck m P ρ e
            rw [(Λ e).symm_apply_apply]
            exact hd
          refine ⟨⟨Λ e d, hx⟩, ?_, rfl⟩
          change (((Λ e).symm (Λ e d)).2.2.1, plumbTotalS ((Λ e).symm (Λ e d))) ∈ K ∧
            ‖((Λ e).symm (Λ e d)).1‖ ≤ 3 * ρ / 4 ∧ ‖((Λ e).symm (Λ e d)).2.1‖ ≤ 3 * ρ / 4
          rw [(Λ e).symm_apply_apply]
          exact ⟨h1, h2, h3⟩
      rw [himg]
      exact hD.image (Λ e).continuous
    have hpre : proj ⁻¹' K = a0 '' C1 ∪ ⋃ e, b0 e '' C2 e := by
      ext t
      constructor
      · intro ht
        have hneck : ∀ (e : E) (v : Vo e), pV e v ∈ K →
            b0 e v ∈ a0 '' C1 ∪ ⋃ e, b0 e '' C2 e := by
          intro e v hv
          by_cases h : ‖((Λ e).symm v.1).1‖ ≤ 3 * ρ / 4 ∧ ‖((Λ e).symm v.1).2.1‖ ≤ 3 * ρ / 4
          · exact Or.inr (mem_iUnion.2 ⟨e, v, ⟨hv, h⟩, rfl⟩)
          · obtain ⟨b', hb'⟩ : ∃ b', 3 * ρ / 4 < ‖plumbTotalZ b' ((Λ e).symm v.1)‖ := by
              rw [not_and_or, not_le, not_le] at h
              rcases h with h | h
              exacts [⟨true, h⟩, ⟨false, h⟩]
            have hh : ρ / 2 < ‖plumbTotalZ b' ((Λ e).symm v.1)‖ := by linarith
            have ht : v ∈ Tg e := (hTg e v).2 ⟨b', hh⟩
            have hrel' : a0 (invF e v) = b0 e v := (hrel _ _ _).2 ⟨hmt e v ht, hri e v ht⟩
            refine Or.inl ⟨invF e v, ⟨?_, ?_⟩, hrel'⟩
            · rw [← hcomp e _ (hmt e v ht), hri e v ht]
              exact hv
            · rw [hinvF e v b' hh]
              intro hO'
              obtain ⟨k, ⟨τ, z⟩, ⟨hτ, hz⟩, h'⟩ := mem_iUnion.1 hO'
              rw [mem_ball_zero_iff] at hz
              obtain ⟨-, -, h3⟩ := huniq _ _ _ _ _ _ hτ (by linarith)
                (hneckv e v).2.2.2.1 (hZlt e v b').le h'
              rw [h3] at hz
              linarith
        rcases hcov t with ⟨w, rfl⟩ | ⟨e, v, rfl⟩
        · have hwK : pW w ∈ K := by
            rw [← hpa]
            exact ht
          by_cases h : w.1.1 ∈ O
          · obtain ⟨⟨e, b'⟩, ⟨τ, z⟩, ⟨hτ, hz⟩, h'⟩ := mem_iUnion.1 h
            rw [mem_ball_zero_iff] at hz
            have hz2 : ρ / 2 < ‖z‖ := by
              by_contra hle
              exact w.2.2 (e, b') ⟨(τ, z), ⟨hτ, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩, h'⟩
            have hwS : w ∈ S e :=
              (hS e w).2 ⟨b', τ, z, hτ, ⟨hz2, by linarith⟩, h'.symm⟩
            have hrel' : a0 w = b0 e (toF e w) := (hrel _ _ _).2 ⟨hwS, rfl⟩
            rw [hrel']
            exact hneck e _ (by rw [hcomp e w hwS]; exact hwK)
          · exact Or.inl ⟨w, ⟨hwK, h⟩, rfl⟩
        · exact hneck e v (by rw [← hpb]; exact ht)
      · rintro (⟨w, hw, rfl⟩ | ht)
        · rw [mem_preimage, hpa]
          exact hw.1
        · obtain ⟨e, v, hv, rfl⟩ := mem_iUnion.1 ht
          rw [mem_preimage, hpb]
          exact hv.1
    rw [hpre]
    exact (hC1.image_of_continuousOn
      (ha0.continuousOn.mono (by rw [ha0s]; exact subset_univ _))).union
      (isCompact_iUnion fun e => (hC2 e).image_of_continuousOn
        ((hb0 e).1.continuousOn.mono (by rw [hb0s]; exact subset_univ _)))
  -- the coordinates of the target statement
  let iW : PartialHomeomorph Wo (M × (E → ℂ)) :=
    plumbGlueEmb Subtype.val continuous_subtype_val Subtype.val_injective
      Wo.2.isOpenMap_subtype_val
  let iV : ∀ e : E, PartialHomeomorph (Vo e) (plumbTotalModel m E) := fun e =>
    plumbGlueEmb Subtype.val continuous_subtype_val Subtype.val_injective
      (Vo e).2.isOpenMap_subtype_val
  let a : PartialHomeomorph (M × (E → ℂ)) T := iW.symm.trans a0
  let b : ∀ e : E, PartialHomeomorph (plumbTotalNeckModel m e) T := fun e =>
    (Λ e).toHomeomorph.toPartialHomeomorph.trans ((iV e).symm.trans (b0 e))
  have hiW : ∀ w : Wo, iW.symm w.1 = w := fun w => iW.left_inv (mem_univ w)
  have hiV : ∀ (e : E) (v : Vo e), (iV e).symm v.1 = v := fun e v => (iV e).left_inv (mem_univ v)
  have hΛV : ∀ (e : E) d, d ∈ plumbTotalNeck m P ρ e → Λ e d ∈ Vo e := by
    intro e d hd
    change (Λ e).symm (Λ e d) ∈ plumbTotalNeck m P ρ e
    rw [(Λ e).symm_apply_apply]
    exact hd
  have haa : ∀ c (hc : c ∈ Wo), a c = a0 ⟨c, hc⟩ := by
    intro c hc
    change a0 (iW.symm c) = _
    rw [hiW ⟨c, hc⟩]
  have hba : ∀ (e : E) d (hd : d ∈ plumbTotalNeck m P ρ e),
      b e d = b0 e ⟨Λ e d, hΛV e d hd⟩ := by
    intro e d hd
    change b0 e ((iV e).symm (Λ e d)) = _
    rw [hiV e ⟨Λ e d, hΛV e d hd⟩]
  have has : a.source = (Wo : Set (M × (E → ℂ))) := by
    change (iW.symm.trans a0).source = _
    rw [PartialHomeomorph.trans_source, ha0s, preimage_univ, inter_univ]
    exact Subtype.range_val
  have hbs : ∀ e : E, (b e).source = plumbTotalNeck m P ρ e := by
    intro e
    have h1 : ((iV e).symm.trans (b0 e)).source = (Vo e : Set (plumbTotalModel m E)) := by
      rw [PartialHomeomorph.trans_source, hb0s, preimage_univ, inter_univ]
      exact Subtype.range_val
    change ((Λ e).toHomeomorph.toPartialHomeomorph.trans ((iV e).symm.trans (b0 e))).source = _
    rw [PartialHomeomorph.trans_source, h1]
    ext d
    change (True ∧ (Λ e).symm (Λ e d) ∈ plumbTotalNeck m P ρ e) ↔ _
    rw [(Λ e).symm_apply_apply, true_and]
  have hat : a.target = a0.target := by
    change (iW.symm.trans a0).target = _
    rw [PartialHomeomorph.trans_target]
    change a0.target ∩ a0.symm ⁻¹' univ = _
    rw [preimage_univ, inter_univ]
  have hbt : ∀ e : E, (b e).target = (b0 e).target := by
    intro e
    change ((Λ e).toHomeomorph.toPartialHomeomorph.trans ((iV e).symm.trans (b0 e))).target = _
    rw [PartialHomeomorph.trans_target, PartialHomeomorph.trans_target]
    change ((b0 e).target ∩ (b0 e).symm ⁻¹' univ) ∩
      ((iV e).symm.trans (b0 e)).symm ⁻¹' univ = _
    rw [preimage_univ, preimage_univ, inter_univ, inter_univ]
  have haS : ContMDiffOn (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ))
      𝓘(ℂ, plumbTotalModel m E) ω a a.source := by
    rw [has]
    have h1 : ContMDiffOn (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ))
        𝓘(ℂ, plumbTotalModel m E) ω iW.symm (Wo : Set (M × (E → ℂ))) := by
      refine plumbTotal_tgtProd _ ?_
      refine plumbTotal_contMDiffOn_of_val _
        (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) Wo ?_
      refine contMDiffOn_id.congr fun c hc => ?_
      change (iW.symm c).1 = c
      rw [hiW ⟨c, hc⟩]
    have h2 : ContMDiffOn 𝓘(ℂ, plumbTotalModel m E) 𝓘(ℂ, plumbTotalModel m E) ω a0 univ :=
      ha0s ▸ ha0
    exact h2.comp h1 fun _ _ => mem_univ _
  have haS' : ContMDiffOn 𝓘(ℂ, plumbTotalModel m E)
      (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) ω a.symm a.target := by
    rw [hat]
    have h0 : ContMDiff (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ))
        (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) ω (Subtype.val : Wo → M × (E → ℂ)) :=
      contMDiff_subtype_val
    have h1 : ContMDiff 𝓘(ℂ, plumbTotalModel m E)
        (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) ω (Subtype.val : Wo → M × (E → ℂ)) :=
      contMDiffOn_univ.1 (plumbTotal_srcProd _ (contMDiffOn_univ.2 h0))
    have h2 := (contMDiffOn_univ.2 h1).comp ha0' subset_preimage_univ
    exact h2
  have hbS : ∀ e : E, ContMDiffOn 𝓘(ℂ, plumbTotalNeckModel m e)
        𝓘(ℂ, plumbTotalModel m E) ω (b e) (b e).source ∧
      ContMDiffOn 𝓘(ℂ, plumbTotalModel m E) 𝓘(ℂ, plumbTotalNeckModel m e) ω
        (b e).symm (b e).target := by
    intro e
    constructor
    · rw [hbs]
      have h1 : ContMDiffOn 𝓘(ℂ, plumbTotalNeckModel m e) 𝓘(ℂ, plumbTotalModel m E) ω
          (fun d => (iV e).symm (Λ e d)) (plumbTotalNeck m P ρ e) := by
        refine plumbTotal_contMDiffOn_of_val _ _ (Vo e) ?_
        have hL : ContDiff ℂ ω (Λ e) := (Λ e).contDiff
        refine hL.contMDiff.contMDiffOn.congr fun d hd => ?_
        change ((iV e).symm (Λ e d)).1 = Λ e d
        rw [hiV e ⟨Λ e d, hΛV e d hd⟩]
      have h2 : ContMDiffOn 𝓘(ℂ, plumbTotalModel m E) 𝓘(ℂ, plumbTotalModel m E) ω
          (b0 e) univ := hb0s e ▸ (hb0 e).1
      exact h2.comp h1 fun _ _ => mem_univ _
    · rw [hbt]
      have hL : ContDiff ℂ ω (Λ e).symm := (Λ e).symm.contDiff
      have h1 : ContMDiff 𝓘(ℂ, plumbTotalModel m E) 𝓘(ℂ, plumbTotalNeckModel m e) ω
          (fun v : Vo e => (Λ e).symm v.1) := hL.contMDiff.comp contMDiff_subtype_val
      have h2 := (contMDiffOn_univ.2 h1).comp (hb0 e).2 subset_preimage_univ
      exact h2
  refine ⟨T, iT, iT2, iC, iM, proj, a, b, has, hbs, hproj, hval, hproper, haS, haS', hbS,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hc' : c ∈ Wo := (Set.ext_iff.1 has c).1 hc
    rw [haa c hc', hpa]
  · intro e d hd
    have hd' : d ∈ plumbTotalNeck m P ρ e := (Set.ext_iff.1 (hbs e) d).1 hd
    rw [hba e d hd', hpb]
    change (((Λ e).symm (Λ e d)).2.2.1, plumbTotalS ((Λ e).symm (Λ e d))) = _
    rw [(Λ e).symm_apply_apply, plumbTotalS_eq_extend]
  · rw [hat]
    simp only [hbt]
    exact hcover
  · intro e e' h
    change Disjoint (b e).target (b e').target
    rw [hbt, hbt]
    exact hbdis h
  · intro c hc e d hd
    have hc' : c ∈ Wo := (Set.ext_iff.1 has c).1 hc
    have hd' : d ∈ plumbTotalNeck m P ρ e := (Set.ext_iff.1 (hbs e) d).1 hd
    rw [haa c hc', hba e d hd', hrel]
    constructor
    · rintro ⟨hw, hv⟩
      change (⟨c, hc'⟩ : Wo) ∈ S e at hw
      obtain ⟨b', τ, z, hτ, hz, h⟩ := (hS e _).1 hw
      have h1 := congrArg (fun v : Vo e => (Λ e).symm v.1) hv
      change (Λ e).symm (toF e ⟨c, hc'⟩).1 = (Λ e).symm (Λ e d) at h1
      rw [htoF e _ b' τ z hτ hz h, (Λ e).symm_apply_apply, (Λ e).symm_apply_apply] at h1
      refine ⟨τ, z, hz.1, hz.2, hτ, ?_⟩
      cases b'
      · exact Or.inr ⟨h, h1.symm⟩
      · exact Or.inl ⟨h, h1.symm⟩
    · rintro ⟨τ, z, hz1, hz2, hτ, h⟩
      obtain ⟨b', h, hd2⟩ : ∃ b', c.1 = j (e, b') (τ, z) ∧ d = plumbTotalFwd e b' τ z c.2 := by
        rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
        exacts [⟨true, h, h'⟩, ⟨false, h, h'⟩]
      refine ⟨(hS e _).2 ⟨b', τ, z, hτ, ⟨hz1, hz2⟩, h⟩, Subtype.ext ?_⟩
      change (toF e ⟨c, hc'⟩ : plumbTotalModel m E) = Λ e d
      rw [hd2]
      exact htoF e ⟨c, hc'⟩ b' τ z hτ ⟨hz1, hz2⟩ h

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
