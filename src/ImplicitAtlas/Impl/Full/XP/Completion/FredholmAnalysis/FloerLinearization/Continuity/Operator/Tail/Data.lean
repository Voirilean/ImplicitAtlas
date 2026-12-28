import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Reps
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic

/-! The data `F` of one window: membership in the coefficient domain depends only on the base
logarithms and the time, and Sobolev bounds of `F` follow from those of the three logarithms. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (domZ jθ cPhi cJ0 cA pts ptC fblk tsC fblk_packF tsC_packF jetDim)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (sob_smooth)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
  (sob_mono enorm_mono)
open scoped Manifold ContDiff Topology ENNReal

/-! ### The coefficient domain depends only on the points, the time and the jets -/

theorem domZ_congr (F₁ : FloerCylinderInput) (R : FloerRealTransport F₁.target)
    (P₀ : FloerCylinderPath F₁.target F₁.p F₁.q) (a : F₁.target.M) {n : ℕ}
    (e : F₁.target.E ≃L[ℝ] (Fin n → ℝ)) (x y : CoreEst.Arg F₁ (n := n))
    (h0 : fblk 0 x.1 = fblk 0 y.1) (h1 : fblk 1 x.1 = fblk 1 y.1) (ht : tsC 1 x.1 = tsC 1 y.1)
    (h2 : x.2 = y.2) : x ∈ domZ F₁ R P₀ a e ↔ y ∈ domZ F₁ R P₀ a e := by
  have hp : pts F₁ e x = pts F₁ e y := by
    show (ptC F₁ e 0 x.1, ptC F₁ e 1 x.1) = (ptC F₁ e 0 y.1, ptC F₁ e 1 y.1)
    unfold CoreEst.ptC
    simp only [ContinuousLinearMap.comp_apply, h0, h1]
  have hj : jθ F₁ x = jθ F₁ y := by
    unfold CoreEst.jθ
    rw [h2]
  have hc : cPhi F₁ R P₀ a e x = cPhi F₁ R P₀ a e y := by
    unfold CoreEst.cPhi CoreEst.cA CoreEst.cJ0
    rw [hp, hj, ht]
  unfold CoreEst.domZ
  simp only [mem_setOf_eq, hp, hj, hc]

section Congr

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  (R : FloerRealTransport T) (P₀ P₁ : FloerCylinderPath T p q) (u₁ : FloerCylinderMap T p q)
  (h₁ : P₁.admissible k δ) (a b : T.M) {d : ℕ} (e : T.E ≃L[ℝ] (Fin d → ℝ)) {o : FloerEnd T}
  (A : FloerTube o) (ΩM : Set (ℝ × (Fin A.n → ℝ)))

theorem WT_congr (F F' : Fin (bDim A.n) → ℝ) (hT : ∀ j, bT j F = bT j F')
    (h0 : bV 0 F = bV 0 F') (h1 : bV 1 F = bV 1 F') (h2 : bV 2 F = bV 2 F') :
    F ∈ WT R P₀ P₁ u₁ h₁ a b e A ΩM ↔ F' ∈ WT R P₀ P₁ u₁ h₁ a b e A ΩM := by
  let X : FloerCylinderInput := CoreEst.inpt P₁ u₁ h₁
  have p0 : pv X A 0 F = pv X A 0 F' := by
    show (bT 0 F, bV 0 F) = (bT 0 F', bV 0 F')
    rw [hT 0, h0]
  have p1 : pv X A 1 F = pv X A 1 F' := by
    show (bT 0 F, bV 1 F) = (bT 0 F', bV 1 F')
    rw [hT 0, h1]
  have p2 : pv X A 2 F = pv X A 2 F' := by
    show (bT 0 F, bV 2 F) = (bT 0 F', bV 2 F')
    rw [hT 0, h2]
  have c0 : Tail.cpt0 X b A F = Tail.cpt0 X b A F' := by unfold Tail.cpt0; rw [p0]
  have c1 : Tail.cpt1 X a A F = Tail.cpt1 X a A F' := by unfold Tail.cpt1; rw [p1]
  have c2 : Tail.cpt X a A F = Tail.cpt X a A F' := by unfold Tail.cpt; rw [p2]
  have hW : F ∈ W0 X R a b A ΩM ↔ F' ∈ W0 X R a b A ΩM := by
    unfold Tail.W0
    simp only [mem_setOf_eq, p0, p1, p2, c0, c1, c2]
  have hL : LamT A F = LamT A F' := by
    show ((bT 0 F, bT 1 F), bV 2 F) = ((bT 0 F', bT 1 F'), bV 2 F')
    rw [hT 0, hT 1, h2]
  have hdom : ∀ θ : Fin (jetDim X) → ℝ,
      ((Tail.parg X a e A F, θ) ∈ domZ X R X.path a e ↔
        (Tail.parg X a e A F', θ) ∈ domZ X R X.path a e) := by
    intro θ
    refine domZ_congr X R X.path a e _ _ ?_ ?_ ?_ rfl
    · show fblk 0 (Tail.parg X a e A F) = fblk 0 (Tail.parg X a e A F')
      unfold Tail.parg
      rw [fblk_packF, fblk_packF]
      show e (Tail.cpt1 X a A F) = e (Tail.cpt1 X a A F')
      rw [c1]
    · show fblk 1 (Tail.parg X a e A F) = fblk 1 (Tail.parg X a e A F')
      unfold Tail.parg
      rw [fblk_packF, fblk_packF]
      show e (Tail.cpt X a A F) = e (Tail.cpt X a A F')
      rw [c2]
    · show tsC 1 (Tail.parg X a e A F) = tsC 1 (Tail.parg X a e A F')
      unfold Tail.parg
      rw [tsC_packF, tsC_packF]
      show bT 1 F = bT 1 F'
      exact hT 1
  have htc : ∀ θ : Fin (jetDim X) → ℝ,
      Tail.Tc X R P₀ a b e A F θ = Tail.Tc X R P₀ a b e A F' θ := by
    intro θ
    have hj : jθ X (Tail.parg X a e A F, θ) = jθ X (Tail.parg X a e A F', θ) := rfl
    unfold Tail.Tc
    rw [c0, c2, hT 1, hj]
  unfold Tail.WT Tail.ZPhi
  simp only [mem_setOf_eq]
  rw [hL]
  exact and_congr hW (and_congr hW (and_congr (hdom _) (by rw [htc])))

end Congr

/-! ### The data and its Sobolev bounds -/

section DataB

variable {n : ℕ}

def blkB (v0 v1 w : PlaneCoord → Fin n → ℝ) (y : PlaneCoord) : Fin 9 → Fin n → ℝ :=
  ![v0 y, v1 y, w y, fderiv ℝ v0 y (planeDir 0), fderiv ℝ v0 y (planeDir 1),
    fderiv ℝ v1 y (planeDir 0), fderiv ℝ v1 y (planeDir 1), fderiv ℝ w y (planeDir 0),
    fderiv ℝ w y (planeDir 1)]

def dataB (σ : PlaneCoord → ℝ) (v0 v1 w : PlaneCoord → Fin n → ℝ) (y : PlaneCoord) :
    Fin (bDim n) → ℝ :=
  packB ![y 0, σ y] (blkB v0 v1 w y)

theorem bT_dataB (σ : PlaneCoord → ℝ) (v0 v1 w : PlaneCoord → Fin n → ℝ) (y : PlaneCoord)
    (j : Fin 2) : bT j (dataB σ v0 v1 w y) = ![y 0, σ y] j :=
  bT_packB _ _ _

theorem bV_dataB (σ : PlaneCoord → ℝ) (v0 v1 w : PlaneCoord → Fin n → ℝ) (y : PlaneCoord)
    (j : Fin 9) : bV j (dataB σ v0 v1 w y) = blkB v0 v1 w y j :=
  bV_packB _ _ _

theorem sum_packB {m : ℕ} (O : Set PlaneCoord) (ts : PlaneCoord → Fin 2 → ℝ)
    (blk : PlaneCoord → Fin 9 → Fin n → ℝ) :
    (∑ i, chartSobolevENorm O m 2 (fun y => packB (ts y) (blk y) i)) =
      (∑ j, chartSobolevENorm O m 2 (fun y => ts y j)) +
        ∑ j, ∑ q, chartSobolevENorm O m 2 (fun y => blk y j q) := by
  rw [← Equiv.sum_comp (bIx n), Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_)
  · have e1 : (fun y => packB (ts y) (blk y) (bIx n (Sum.inl j))) = fun y => ts y j :=
      funext fun y => by
        unfold Tail.packB
        rw [Equiv.symm_apply_apply]
        rfl
    rw [e1]
  · have e1 : (fun y => packB (ts y) (blk y) (bIx n (Sum.inr (j, q)))) = fun y => blk y j q :=
      funext fun y => by
        unfold Tail.packB
        rw [Equiv.symm_apply_apply]
        rfl
    rw [e1]

theorem sob_packB {m : ℕ} (O : Set PlaneCoord) (ts : PlaneCoord → Fin 2 → ℝ)
    (blk : PlaneCoord → Fin 9 → Fin n → ℝ)
    (ht : ∀ j, IsChartSobolev O m 2 (fun y => ts y j))
    (hb : ∀ j q, IsChartSobolev O m 2 (fun y => blk y j q)) (i : Fin (bDim n)) :
    IsChartSobolev O m 2 (fun y => packB (ts y) (blk y) i) := by
  obtain ⟨s, rfl⟩ := (bIx n).surjective i
  rcases s with j | ⟨j, q⟩
  · have e1 : (fun y => packB (ts y) (blk y) (bIx n (Sum.inl j))) = fun y => ts y j :=
      funext fun y => by
        unfold Tail.packB
        rw [Equiv.symm_apply_apply]
        rfl
    rw [e1]
    exact ht j
  · have e1 : (fun y => packB (ts y) (blk y) (bIx n (Sum.inr (j, q)))) = fun y => blk y j q :=
      funext fun y => by
        unfold Tail.packB
        rw [Equiv.symm_apply_apply]
        rfl
    rw [e1]
    exact hb j q

theorem contOn_packB {X : Type*} [TopologicalSpace X] {s : Set X} {ts : X → Fin 2 → ℝ}
    {blk : X → Fin 9 → Fin n → ℝ} (ht : ContinuousOn ts s) (hb : ContinuousOn blk s) :
    ContinuousOn (fun x => packB (ts x) (blk x)) s := by
  refine continuousOn_pi.2 fun i => ?_
  obtain ⟨t, rfl⟩ := (bIx n).surjective i
  rcases t with j | ⟨j, q⟩
  · have e1 : (fun x => packB (ts x) (blk x) (bIx n (Sum.inl j))) = fun x => ts x j :=
      funext fun x => by
        unfold Tail.packB
        rw [Equiv.symm_apply_apply]
        rfl
    rw [e1]
    exact continuousOn_pi.1 ht j
  · have e1 : (fun x => packB (ts x) (blk x) (bIx n (Sum.inr (j, q)))) = fun x => blk x j q :=
      funext fun x => by
        unfold Tail.packB
        rw [Equiv.symm_apply_apply]
        rfl
    rw [e1]
    exact continuousOn_pi.1 (continuousOn_pi.1 hb j) q

theorem contOn_cons {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ} {s : Set X}
    {f : X → Y} {g : X → Fin m → Y} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => Matrix.vecCons (f x) (g x)) s := by
  refine continuousOn_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hf
  · simpa using continuousOn_pi.1 hg j

/-- Classical derivatives of one logarithm. -/
theorem vblk {m k : ℕ} (hm : 3 ≤ m) (hmk : m + 1 = k) {O : Set PlaneCoord} (hO : IsOpen O)
    {v : PlaneCoord → Fin n → ℝ} (cv : ContinuousOn v O)
    (sv : ∀ i, IsChartSobolev O k 2 (fun y => v y i)) :
    (∀ i, IsChartSobolev O m 2 (fun y => v y i) ∧
      chartSobolevENorm O m 2 (fun y => v y i) ≤ chartSobolevENorm O k 2 (fun y => v y i)) ∧
    (∀ (d : Fin 2) i, IsChartSobolev O m 2 (fun y => fderiv ℝ v y (planeDir d) i) ∧
      chartSobolevENorm O m 2 (fun y => fderiv ℝ v y (planeDir d) i) ≤
        chartSobolevENorm O k 2 (fun y => v y i)) ∧
    ∀ d : Fin 2, ContinuousOn (fun y => fderiv ℝ v y (planeDir d)) O := by
  have hk : m ≤ k := by omega
  refine ⟨fun i => ⟨sob_mono hk (sv i), enorm_mono hk _⟩, fun d i => ?_, fun d => ?_⟩
  · subst hmk
    exact sob_fderiv hm hO cv sv d i
  · have h2 : ContDiffOn ℝ 2 v O := sob_contDiffOn (by omega) hO cv sv
    exact (h2.continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply continuousOn_const

theorem dataB_sob {m k : ℕ} (hm : 3 ≤ m) (hmk : m + 1 = k) {O : Set PlaneCoord} (hO : IsOpen O)
    (hOb : Bornology.IsBounded O) {σ : PlaneCoord → ℝ} (hσ : ContDiff ℝ ∞ σ)
    {v0 v1 w : PlaneCoord → Fin n → ℝ} (c0 : ContinuousOn v0 O) (c1 : ContinuousOn v1 O)
    (cw : ContinuousOn w O) (s0 : ∀ i, IsChartSobolev O k 2 (fun y => v0 y i))
    (s1 : ∀ i, IsChartSobolev O k 2 (fun y => v1 y i))
    (sw : ∀ i, IsChartSobolev O k 2 (fun y => w y i)) :
    (∀ i, IsChartSobolev O m 2 (fun y => dataB σ v0 v1 w y i)) ∧
    ContinuousOn (dataB σ v0 v1 w) O ∧
    ∀ B : ℝ≥0∞, (∑ i, chartSobolevENorm O k 2 (fun y => v0 y i)) ≤ B →
      (∑ i, chartSobolevENorm O k 2 (fun y => v1 y i)) ≤ B →
      (∑ i, chartSobolevENorm O k 2 (fun y => w y i)) ≤ B →
      (∑ i, chartSobolevENorm O m 2 (fun y => dataB σ v0 v1 w y i)) ≤
        (∑ j : Fin 2, chartSobolevENorm O m 2 (fun y => ![y 0, σ y] j)) + 9 * B := by
  obtain ⟨a0, d0, e0⟩ := vblk hm hmk hO c0 s0
  obtain ⟨a1, d1, e1⟩ := vblk hm hmk hO c1 s1
  obtain ⟨aw, dw, ew⟩ := vblk hm hmk hO cw sw
  have hts : ∀ j : Fin 2, IsChartSobolev O m 2 (fun y => ![y 0, σ y] j) := by
    intro j
    fin_cases j
    · exact sob_smooth hO hOb (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact sob_smooth hO hOb hσ
  have hblk : ∀ (j : Fin 9) (q : Fin n), IsChartSobolev O m 2 (fun y => blkB v0 v1 w y j q) := by
    intro j q
    fin_cases j
    exacts [(a0 q).1, (a1 q).1, (aw q).1, (d0 0 q).1, (d0 1 q).1, (d1 0 q).1, (d1 1 q).1,
      (dw 0 q).1, (dw 1 q).1]
  refine ⟨sob_packB O _ _ hts hblk, ?_, fun B h0 h1 hw => ?_⟩
  · refine contOn_packB ?_ ?_
    · exact contOn_cons (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn
        (contOn_cons hσ.continuous.continuousOn continuousOn_const)
    · exact contOn_cons c0 (contOn_cons c1 (contOn_cons cw (contOn_cons (e0 0) (contOn_cons (e0 1)
        (contOn_cons (e1 0) (contOn_cons (e1 1) (contOn_cons (ew 0) (contOn_cons (ew 1)
          continuousOn_const))))))))
  · unfold dataB
    rw [sum_packB O (fun y => ![y 0, σ y]) (blkB v0 v1 w)]
    refine add_le_add le_rfl ?_
    have A0 := (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => (a0 q).2).trans h0
    have A1 := (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => (a1 q).2).trans h1
    have Aw := (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => (aw q).2).trans hw
    have D0 := fun d => (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => (d0 d q).2).trans h0
    have D1 := fun d => (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => (d1 d q).2).trans h1
    have Dw := fun d => (Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => (dw d q).2).trans hw
    have hj : ∀ j : Fin 9, (∑ q, chartSobolevENorm O m 2 (fun y => blkB v0 v1 w y j q)) ≤ B := by
      intro j
      fin_cases j
      exacts [A0, A1, Aw, D0 0, D0 1, D1 0, D1 1, Dw 0, Dw 1]
    refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

end DataB

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
