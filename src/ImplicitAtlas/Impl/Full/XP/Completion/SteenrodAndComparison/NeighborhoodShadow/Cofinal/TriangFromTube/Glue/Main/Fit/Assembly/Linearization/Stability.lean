import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Linearization.Tools

/-! # Stability of a good map under small perturbations in one chart -/

open scoped Classical Manifold ContDiff Topology BigOperators
open ImplicitAtlas.Specs.Full.XP.TrfFitting

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Linearization

variable {B : Type} [TopologicalSpace B] {n : ℕ} [ChartedSpace (VFC.Rn n) B]
variable {V : Type} [Fintype V] {F : Finset (Finset V)} {g : (V → ℝ) → B}

lemma good_continuousOn_face (h : Good B n F g) {A : Finset V} (hA : A ∈ F) :
    ContinuousOn g (face A) := by
  obtain ⟨Φ, hΦ⟩ := h.smooth A hA
  intro x hx
  exact ((hΦ x hx).1.continuousAt.continuousWithinAt).congr (fun y hy => (hΦ y hy).2.symm)
    (hΦ x hx).2.symm

lemma good_continuousOn (h : Good B n F g) : ContinuousOn g (real F) := by
  have this : ContinuousOn g (⋃ A : F, face (A : Finset V)) :=
    (locallyFinite_of_finite _).continuousOn_iUnion (fun A : F => face_isClosed (A : Finset V))
      (fun A : F => good_continuousOn_face h A.2)
  refine this.mono fun x hx => ?_
  obtain ⟨A, hA, hxA⟩ := mem_real.1 hx
  exact Set.mem_iUnion.2 ⟨⟨A, hA⟩, hxA⟩

/-- The perturbation of `g` by `Δ` in the chart `e`. -/
def pert (g : (V → ℝ) → B) (e : PartialHomeomorph B (VFC.Rn n)) (Δ : (V → ℝ) → VFC.Rn n)
    (x : V → ℝ) : B :=
  if g x ∈ e.source then e.symm (e (g x) + Δ x) else g x

set_option maxHeartbeats 2000000 in
theorem stability [T2Space B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (h : Good B n F g)
    (C : Set B) (hC : IsCompact C) (hCg : C ⊆ interior (g '' real F))
    (e : PartialHomeomorph B (VFC.Rn n)) (he : e ∈ atlas (VFC.Rn n) B)
    (K : Set (VFC.Rn n)) (hK : IsCompact K) (r : ℝ) (hr : 0 < r)
    (hKr : Metric.cthickening (5 * r) K ⊆ e.target) :
    ∃ η > (0 : ℝ), η ≤ r ∧ ∀ Δ : (V → ℝ) → VFC.Rn n,
      (∀ x ∈ real F, ‖Δ x‖ ≤ η) →
      (∀ y ∈ real F, ∀ z ∈ real F, (Fintype.card V : ℝ) * dist y z < 2 →
        ‖Δ y - Δ z‖ ≤ η * dist y z) →
      (∀ x ∈ real F, Δ x ≠ 0 → g x ∈ e.source ∧ e (g x) ∈ Metric.cthickening (3 * r) K) →
      Set.InjOn (pert g e Δ) (real F) ∧
      (∀ x ∈ real F, ∀ e' ∈ atlas (VFC.Rn n) B, pert g e Δ x ∈ e'.source →
        ∃ c > (0 : ℝ), ∃ s > (0 : ℝ), ∀ y ∈ real F, ∀ z ∈ real F, dist y x < s → dist z x < s →
          pert g e Δ y ∈ e'.source ∧ pert g e Δ z ∈ e'.source ∧
            c * dist y z ≤ dist (e' (pert g e Δ y)) (e' (pert g e Δ z))) ∧
      C ⊆ interior (pert g e Δ '' real F) := by
  set X := real F with hX
  have hXc : IsCompact X := real_isCompact F
  have hgc : ContinuousOn g X := good_continuousOn h
  have hsub : ∀ a b : ℝ, a ≤ b → Metric.cthickening a K ⊆ Metric.cthickening b K :=
    fun a b hab => Metric.cthickening_mono hab K
  have ht : ∀ a : ℝ, a ≤ 5 * r → Metric.cthickening a K ⊆ e.target :=
    fun a ha => (hsub a _ ha).trans hKr
  have hcomp : ∀ a : ℝ, a ≤ 5 * r → IsCompact (e.symm '' Metric.cthickening a K) := by
    intro a ha
    have hk : IsCompact (Metric.cthickening a K) := hK.cthickening
    exact hk.image_of_continuousOn (e.continuousOn_symm.mono (ht a ha))
  have hmemimg : ∀ (a : ℝ), a ≤ 5 * r → ∀ b : B,
      (b ∈ e.symm '' Metric.cthickening a K ↔ b ∈ e.source ∧ e b ∈ Metric.cthickening a K) := by
    intro a ha b
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e.map_target (ht a ha hv), by rwa [e.right_inv (ht a ha hv)]⟩
    · rintro ⟨hb, hv⟩
      exact ⟨e b, hv, e.left_inv hb⟩
  have hPc : ∀ a : ℝ, a ≤ 5 * r → IsCompact (X ∩ g ⁻¹' (e.symm '' Metric.cthickening a K)) := by
    intro a ha
    exact hXc.of_isClosed_subset
      (hgc.preimage_isClosed_of_isClosed hXc.isClosed (hcomp a ha).isClosed)
      Set.inter_subset_left
  set P := X ∩ g ⁻¹' (e.symm '' Metric.cthickening (5 * r) K) with hP
  have hPco : IsCompact P := hPc _ le_rfl
  have hPsrc : ∀ x ∈ P, g x ∈ e.source ∧ e (g x) ∈ Metric.cthickening (5 * r) K :=
    fun x hx => (hmemimg _ le_rfl _).1 hx.2
  -- uniform lower bound in the chart `e`
  have hlow : ∃ c > (0 : ℝ), ∃ s > (0 : ℝ), ∀ x ∈ P, ∀ y ∈ X, ∀ z ∈ X, dist y x < s →
      dist z x < s → g y ∈ e.source ∧ g z ∈ e.source ∧ c * dist y z ≤ dist (e (g y)) (e (g z)) := by
    have key : ∀ S : Set (V → ℝ), S ⊆ P → IsCompact P →
        ∃ c > (0 : ℝ), ∃ s > (0 : ℝ), ∀ x ∈ P, ∀ y ∈ X, ∀ z ∈ X, dist y x < s →
          dist z x < s → g y ∈ e.source ∧ g z ∈ e.source ∧
            c * dist y z ≤ dist (e (g y)) (e (g z)) := by
      intro _ _ _
      have h1 : ∀ x : P, ∃ c > (0 : ℝ), ∃ s > (0 : ℝ), ∀ y ∈ X, ∀ z ∈ X, dist y x < s →
          dist z x < s → g y ∈ e.source ∧ g z ∈ e.source ∧
            c * dist y z ≤ dist (e (g y)) (e (g z)) :=
        fun x => h.lower x x.2.1 e he (hPsrc x x.2).1
      choose c hc s hs H using h1
      obtain ⟨T, hT⟩ := hPco.elim_finite_subcover (fun x : P => Metric.ball (x : V → ℝ) (s x / 2))
        (fun _ => Metric.isOpen_ball)
        (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hs _))⟩)
      have hmin : ∀ f : P → ℝ, (∀ x, 0 < f x) → ∃ m > (0 : ℝ), ∀ x ∈ T, m ≤ f x := by
        intro f hf
        rcases T.eq_empty_or_nonempty with hT0 | hT0
        · exact ⟨1, one_pos, by simp [hT0]⟩
        · exact ⟨T.inf' hT0 f, (Finset.lt_inf'_iff _).2 fun x _ => hf x,
            fun x hx => Finset.inf'_le _ hx⟩
      obtain ⟨c0, hc0, hc0'⟩ := hmin c hc
      obtain ⟨s0, hs0, hs0'⟩ := hmin (fun x => s x / 2) fun x => half_pos (hs x)
      refine ⟨c0, hc0, s0, hs0, fun x hx y hy z hz hyx hzx => ?_⟩
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hT hx)
      rw [Metric.mem_ball] at hxi
      have hs1 := hs0' i hi
      have h2 : dist y (i : V → ℝ) < s i := by
        have := dist_triangle y x (i : V → ℝ)
        linarith
      have h3 : dist z (i : V → ℝ) < s i := by
        have := dist_triangle z x (i : V → ℝ)
        linarith
      obtain ⟨a1, a2, a3⟩ := H i y hy z hz h2 h3
      exact ⟨a1, a2, le_trans (mul_le_mul_of_nonneg_right (hc0' i hi) dist_nonneg) a3⟩
    exact key P le_rfl hPco
  obtain ⟨c0, hc0, s0, hs0, hlow⟩ := hlow
  -- uniform continuity of the inverse
  have hinv : ∃ σ > (0 : ℝ), ∀ x ∈ P, ∀ x' ∈ P, dist (e (g x)) (e (g x')) < σ →
      dist x x' < s0 := by
    set Q := (P ×ˢ P) ∩ {p : (V → ℝ) × (V → ℝ) | s0 ≤ dist p.1 p.2} with hQ
    have hQc : IsCompact Q :=
      (hPco.prod hPco).inter_right (isClosed_le continuous_const continuous_dist)
    have hec : ContinuousOn (fun x => e (g x)) P :=
      e.continuousOn.comp (hgc.mono Set.inter_subset_left) fun x hx => (hPsrc x hx).1
    have hfc : ContinuousOn (fun p : (V → ℝ) × (V → ℝ) => dist (e (g p.1)) (e (g p.2))) Q := by
      refine continuous_dist.comp_continuousOn (ContinuousOn.prod ?_ ?_)
      · exact hec.comp continuous_fst.continuousOn fun p hp => hp.1.1
      · exact hec.comp continuous_snd.continuousOn fun p hp => hp.1.2
    rcases Q.eq_empty_or_nonempty with hQ0 | hQ0
    · refine ⟨1, one_pos, fun x hx x' hx' _ => ?_⟩
      by_contra hcon
      have : (x, x') ∈ Q := ⟨⟨hx, hx'⟩, not_lt.1 hcon⟩
      rw [hQ0] at this
      exact this
    · obtain ⟨p, hp, hpmin⟩ := hQc.exists_isMinOn hQ0 hfc
      have hpos : 0 < dist (e (g p.1)) (e (g p.2)) := by
        rw [dist_pos]
        intro heq
        have h1 : g p.1 = g p.2 :=
          e.injOn (hPsrc _ hp.1.1).1 (hPsrc _ hp.1.2).1 heq
        have h2 := h.injOn hp.1.1.1 hp.1.2.1 h1
        have h3 : s0 ≤ dist p.1 p.2 := hp.2
        rw [h2, dist_self] at h3
        linarith
      refine ⟨_, hpos, fun x hx x' hx' hlt => ?_⟩
      by_contra hcon
      have : (x, x') ∈ Q := ⟨⟨hx, hx'⟩, not_lt.1 hcon⟩
      exact absurd (hpmin this) (not_le.2 hlt)
  obtain ⟨σ, hσ, hinv⟩ := hinv
  -- separation of far points
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set s1 := min s0 (1 / (N + 1)) with hs1
  have hs1pos : 0 < s1 := lt_min hs0 (one_div_pos.2 (by linarith))
  have hNs1 : ∀ d : ℝ, 0 ≤ d → d < s1 → N * d < 2 := by
    intro d hd hds
    have h1 : d < 1 / (N + 1) := hds.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    nlinarith
  have hsep : ∃ η1 > (0 : ℝ), ∀ y ∈ X, ∀ z ∈ X, ∀ v w : VFC.Rn n, ‖v‖ ≤ η1 → ‖w‖ ≤ η1 →
      ‖v‖ ≤ r → ‖w‖ ≤ r →
      (v ≠ 0 → g y ∈ e.source ∧ e (g y) ∈ Metric.cthickening (3 * r) K) →
      (w ≠ 0 → g z ∈ e.source ∧ e (g z) ∈ Metric.cthickening (3 * r) K) →
      s1 ≤ dist y z →
      (if g y ∈ e.source then e.symm (e (g y) + v) else g y) ≠
        (if g z ∈ e.source then e.symm (e (g z) + w) else g z) := by
    set Θ : (V → ℝ) × VFC.Rn n → B :=
      fun p => if g p.1 ∈ e.source then e.symm (e (g p.1) + p.2) else g p.1 with hΘ
    set P3 := X ∩ g ⁻¹' (e.symm '' Metric.cthickening (3 * r) K) with hP3
    have hP3c : IsCompact P3 := hPc _ (by linarith)
    have hP3src : ∀ x ∈ P3, g x ∈ e.source ∧ e (g x) ∈ Metric.cthickening (3 * r) K :=
      fun x hx => (hmemimg _ (by linarith) _).1 hx.2
    set T : Set ((V → ℝ) × VFC.Rn n) :=
      (X ×ˢ {0}) ∪ (P3 ×ˢ Metric.closedBall 0 r) with hT
    have hTc : IsCompact T :=
      (hXc.prod isCompact_singleton).union (hP3c.prod (isCompact_closedBall _ _))
    have hsum : ∀ p ∈ P3 ×ˢ Metric.closedBall (0 : VFC.Rn n) r,
        e (g p.1) + p.2 ∈ e.target := by
      intro p hp
      refine ht (4 * r) (by linarith) ?_
      have h1 := (hP3src _ hp.1).2
      have h2 : ‖p.2‖ ≤ r := mem_closedBall_zero_iff.1 hp.2
      have h3 : e (g p.1) + p.2 ∈ Metric.cthickening r (Metric.cthickening (3 * r) K) :=
        Metric.mem_cthickening_of_dist_le _ _ _ _ h1 (by simpa [dist_eq_norm] using h2)
      have h4 := Metric.cthickening_cthickening_subset (hr.le)
        (by positivity : (0 : ℝ) ≤ 3 * r) K h3
      have e4 : r + 3 * r = 4 * r := by ring
      rwa [e4] at h4
    have hΘ0 : ∀ x : V → ℝ, Θ (x, 0) = g x := by
      intro x
      simp only [hΘ, add_zero]
      split_ifs with hx
      · exact e.left_inv hx
      · rfl
    have hΘc : ContinuousOn Θ T := by
      have hunion : ∀ A A' : Set ((V → ℝ) × VFC.Rn n), IsClosed A → IsClosed A' →
          ContinuousOn Θ A → ContinuousOn Θ A' → ContinuousOn Θ (A ∪ A') := by
        intro A A' hA hA' h1 h2 x _
        refine ContinuousWithinAt.union ?_ ?_
        · by_cases hx : x ∈ A
          · exact h1 x hx
          · exact continuousWithinAt_of_not_mem_closure (by rwa [hA.closure_eq])
        · by_cases hx : x ∈ A'
          · exact h2 x hx
          · exact continuousWithinAt_of_not_mem_closure (by rwa [hA'.closure_eq])
      refine hunion _ _ (hXc.isClosed.prod isClosed_singleton)
        (hP3c.isClosed.prod Metric.isClosed_ball) ?_ ?_
      · have h1 : ContinuousOn (fun p : (V → ℝ) × VFC.Rn n => g p.1) (X ×ˢ {0}) :=
          hgc.comp continuous_fst.continuousOn fun p hp => hp.1
        refine h1.congr fun p hp => ?_
        have h2 : p = (p.1, 0) := Prod.ext rfl hp.2
        conv_lhs => rw [h2]
        exact hΘ0 _
      · have h1 : ContinuousOn (fun p : (V → ℝ) × VFC.Rn n => e (g p.1) + p.2)
            (P3 ×ˢ Metric.closedBall 0 r) := by
          refine ContinuousOn.add ?_ continuous_snd.continuousOn
          refine e.continuousOn.comp (hgc.comp continuous_fst.continuousOn fun p hp => hp.1.1) ?_
          exact fun p hp => (hP3src _ hp.1).1
        have h2 := e.continuousOn_symm.comp h1 hsum
        refine h2.congr fun p hp => ?_
        simp only [hΘ, Function.comp, if_pos (hP3src _ hp.1).1]
    set Q : Set (((V → ℝ) × VFC.Rn n) × ((V → ℝ) × VFC.Rn n)) :=
      ((T ×ˢ T) ∩ (fun q => (Θ q.1, Θ q.2)) ⁻¹' Set.diagonal B) ∩
        {q | s1 ≤ dist q.1.1 q.2.1} with hQ
    have hQc : IsCompact Q := by
      have h1 : ContinuousOn (fun q : ((V → ℝ) × VFC.Rn n) × ((V → ℝ) × VFC.Rn n) =>
          (Θ q.1, Θ q.2)) (T ×ˢ T) :=
        ContinuousOn.prod (hΘc.comp continuous_fst.continuousOn fun q hq => hq.1)
          (hΘc.comp continuous_snd.continuousOn fun q hq => hq.2)
      have h2 := h1.preimage_isClosed_of_isClosed (hTc.isClosed.prod hTc.isClosed)
        (isClosed_diagonal (X := B))
      refine ((hTc.prod hTc).of_isClosed_subset h2 Set.inter_subset_left).inter_right ?_
      exact isClosed_le continuous_const
        (continuous_dist.comp ((continuous_fst.comp continuous_fst).prod_mk
          (continuous_fst.comp continuous_snd)))
    have hmemT : ∀ x ∈ X, ∀ v : VFC.Rn n, ‖v‖ ≤ r →
        (v ≠ 0 → g x ∈ e.source ∧ e (g x) ∈ Metric.cthickening (3 * r) K) → (x, v) ∈ T := by
      intro x hx v hv hsupp
      rcases eq_or_ne v 0 with h0 | h0
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨⟨hx, (hmemimg _ (by linarith) _).2 (hsupp h0)⟩,
          mem_closedBall_zero_iff.2 hv⟩
    have hne : ∀ q ∈ Q, 0 < max ‖q.1.2‖ ‖q.2.2‖ := by
      intro q hq
      by_contra hcon
      rw [not_lt, max_le_iff] at hcon
      have h1 : q.1.2 = 0 := norm_le_zero_iff.1 hcon.1
      have h2 : q.2.2 = 0 := norm_le_zero_iff.1 hcon.2
      have h3 : Θ q.1 = Θ q.2 := hq.1.2
      have e1 : q.1 = (q.1.1, 0) := Prod.ext rfl h1
      have e2 : q.2 = (q.2.1, 0) := Prod.ext rfl h2
      rw [e1, e2, hΘ0, hΘ0] at h3
      have m1 : q.1.1 ∈ X := by
        rcases hq.1.1.1 with hm | hm
        · exact hm.1
        · exact hm.1.1
      have m2 : q.2.1 ∈ X := by
        rcases hq.1.1.2 with hm | hm
        · exact hm.1
        · exact hm.1.1
      have h4 := h.injOn m1 m2 h3
      have h5 : s1 ≤ dist q.1.1 q.2.1 := hq.2
      rw [h4, dist_self] at h5
      linarith
    have hη : ∃ η1 > (0 : ℝ), ∀ q ∈ Q, η1 < max ‖q.1.2‖ ‖q.2.2‖ := by
      rcases Q.eq_empty_or_nonempty with hQ0 | hQ0
      · exact ⟨1, one_pos, by simp [hQ0]⟩
      · have hfc : ContinuousOn (fun q : ((V → ℝ) × VFC.Rn n) × ((V → ℝ) × VFC.Rn n) =>
            max ‖q.1.2‖ ‖q.2.2‖) Q :=
          ((continuous_snd.comp continuous_fst).norm.max
            (continuous_snd.comp continuous_snd).norm).continuousOn
        obtain ⟨p, hp, hpmin⟩ := hQc.exists_isMinOn hQ0 hfc
        refine ⟨max ‖p.1.2‖ ‖p.2.2‖ / 2, half_pos (hne p hp), fun q hq => ?_⟩
        have h1 : max ‖p.1.2‖ ‖p.2.2‖ ≤ max ‖q.1.2‖ ‖q.2.2‖ := hpmin hq
        have h2 := hne p hp
        linarith
    obtain ⟨η1, hη1, hη⟩ := hη
    refine ⟨η1, hη1, fun y hy z hz v w hv hw hvr hwr hsv hsw hd heq => ?_⟩
    have hq : ((y, v), (z, w)) ∈ Q :=
      ⟨⟨⟨hmemT y hy v hvr hsv, hmemT z hz w hwr hsw⟩, heq⟩, hd⟩
    exact absurd (hη _ hq) (not_lt.2 (max_le hv hw))
  obtain ⟨η1, hη1, hsep⟩ := hsep
  -- the radius for the covering argument
  have hrad : ∃ ρ > (0 : ℝ), ρ ≤ r ∧ 2 * ρ < σ ∧ (N + 1) * (2 * ρ) < 2 * c0 ∧
      ∀ b ∈ C, b ∈ e.symm '' Metric.cthickening (3 * r) K →
        Metric.closedBall (e b) ρ ⊆ e.target ∩ e.symm ⁻¹' interior (g '' X) := by
    set O := e.target ∩ e.symm ⁻¹' interior (g '' X) with hO
    have hOo : IsOpen O := e.isOpen_inter_preimage_symm isOpen_interior
    set C3 := C ∩ e.symm '' Metric.cthickening (3 * r) K with hC3
    have hC3c : IsCompact C3 := hC.inter_right (hcomp _ (by linarith)).isClosed
    have hC3src : ∀ b ∈ C3, b ∈ e.source := fun b hb =>
      ((hmemimg _ (by linarith) _).1 hb.2).1
    have hE : IsCompact (e '' C3) := hC3c.image_of_continuousOn (e.continuousOn.mono hC3src)
    have hEO : e '' C3 ⊆ O := by
      rintro _ ⟨b, hb, rfl⟩
      refine ⟨e.map_source (hC3src b hb), ?_⟩
      change e.symm (e b) ∈ interior (g '' X)
      rw [e.left_inv (hC3src b hb)]
      exact hCg hb.1
    obtain ⟨δ, hδ, hδO⟩ := hE.exists_cthickening_subset_open hOo hEO
    set ρ := min (min δ r) (min (σ / 3) (c0 / (2 * (N + 1)))) with hρ
    have hρpos : 0 < ρ :=
      lt_min (lt_min hδ hr) (lt_min (by linarith) (div_pos hc0 (by linarith)))
    have a1 : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have a2 : ρ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
    have a3 : ρ ≤ σ / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have a4 : ρ ≤ c0 / (2 * (N + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ρ, hρpos, a2, by linarith, ?_, fun b hb hb3 => ?_⟩
    · rw [le_div_iff₀ (by linarith)] at a4
      linarith
    · refine (Metric.closedBall_subset_closedBall a1).trans (Set.Subset.trans ?_ hδO)
      exact Metric.closedBall_subset_cthickening
        (Set.mem_image_of_mem e (show b ∈ C3 from ⟨hb, hb3⟩)) δ
  obtain ⟨ρ, hρ, hρr, hρσ, hρN, hρO⟩ := hrad
  set η := min (min r (c0 / 2)) (min η1 (ρ / 2)) with hη
  have hηpos : 0 < η := lt_min (lt_min hr (half_pos hc0)) (lt_min hη1 (half_pos hρ))
  have hηr : η ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hηc : η ≤ c0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη1' : η ≤ η1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηρ : η ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hηpos, hηr, fun Δ hΔ hΔL hΔs => ?_⟩
  have htar : ∀ x ∈ X, g x ∈ e.source → e (g x) + Δ x ∈ e.target := by
    intro x hx hxs
    rcases eq_or_ne (Δ x) 0 with h0 | h0
    · rw [h0, add_zero]; exact e.map_source hxs
    · refine ht (4 * r) (by linarith) ?_
      have h1 := (hΔs x hx h0).2
      have h3 : e (g x) + Δ x ∈ Metric.cthickening r (Metric.cthickening (3 * r) K) :=
        Metric.mem_cthickening_of_dist_le _ _ _ _ h1
          (by simpa [dist_eq_norm] using (hΔ x hx).trans hηr)
      have h4 := Metric.cthickening_cthickening_subset (hr.le)
        (by positivity : (0 : ℝ) ≤ 3 * r) K h3
      have e4 : r + 3 * r = 4 * r := by ring
      rwa [e4] at h4
  have hpin : ∀ x ∈ X, g x ∈ e.source → pert g e Δ x ∈ e.source ∧
      e (pert g e Δ x) = e (g x) + Δ x := by
    intro x hx hxs
    have h1 := htar x hx hxs
    rw [pert, if_pos hxs]
    exact ⟨e.map_target h1, e.right_inv h1⟩
  have hpfar : ∀ x ∈ X, g x ∉ e.symm '' Metric.cthickening (3 * r) K → pert g e Δ x = g x := by
    intro x hx hxf
    have h0 : Δ x = 0 := by
      by_contra h0
      exact hxf ((hmemimg _ (by linarith) _).2 (hΔs x hx h0))
    rw [pert]
    split_ifs with hxs
    · rw [h0, add_zero, e.left_inv hxs]
    · rfl
  have hfar : ∀ x ∈ X, g x ∉ e.symm '' Metric.cthickening (3 * r) K →
      ∀ᶠ y in 𝓝[X] x, g y ∉ e.symm '' Metric.cthickening (3 * r) K := by
    intro x hx hxf
    exact (hgc x hx).eventually_mem
      ((hcomp _ (by linarith)).isClosed.isOpen_compl.mem_nhds hxf)
  have h35 : e.symm '' Metric.cthickening (3 * r) K ⊆ e.symm '' Metric.cthickening (5 * r) K :=
    Set.image_subset _ (hsub _ _ (by linarith))
  have hpc : ContinuousOn (pert g e Δ) X := by
    intro x hx
    by_cases hx3 : g x ∈ e.symm '' Metric.cthickening (3 * r) K
    · have hxs : g x ∈ e.source := ((hmemimg _ (by linarith) _).1 hx3).1
      have hev : ∀ᶠ y in 𝓝[X] x, g y ∈ e.source :=
        (hgc x hx).eventually_mem (e.open_source.mem_nhds hxs)
      have hΔc : ContinuousWithinAt Δ X x := by
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        refine ⟨min s1 (ε / (η + 1)), lt_min hs1pos (div_pos hε (by linarith)),
          fun y hy hyx => ?_⟩
        have h1 := hΔL y hy x hx (hNs1 _ dist_nonneg (hyx.trans_le (min_le_left _ _)))
        rw [dist_eq_norm]
        have h2 : dist y x < ε / (η + 1) := hyx.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ (by linarith)] at h2
        have h3 : (0 : ℝ) ≤ dist y x := dist_nonneg
        nlinarith
      have h1 : ContinuousWithinAt (fun y => e (g y) + Δ y) X x :=
        ((e.continuousAt hxs).comp_continuousWithinAt (hgc x hx)).add hΔc
      have h2 : ContinuousWithinAt (fun y => e.symm (e (g y) + Δ y)) X x :=
        (e.continuousAt_symm (htar x hx hxs)).comp_continuousWithinAt
          (f := fun y => e (g y) + Δ y) h1
      refine h2.congr_of_eventuallyEq ?_ (by rw [pert, if_pos hxs])
      filter_upwards [hev] with y hy
      rw [pert, if_pos hy]
    · refine (hgc x hx).congr_of_eventuallyEq ?_ (hpfar x hx hx3)
      filter_upwards [hfar x hx hx3, self_mem_nhdsWithin] with y hy hyX
      exact hpfar y hyX hy
  refine ⟨?_, ?_, ?_⟩
  · -- injectivity
    intro y hy z hz heq
    by_contra hyz
    have hsuppy : Δ y ≠ 0 → g y ∈ e.source ∧ e (g y) ∈ Metric.cthickening (3 * r) K :=
      hΔs y hy
    have hsuppz : Δ z ≠ 0 → g z ∈ e.source ∧ e (g z) ∈ Metric.cthickening (3 * r) K :=
      hΔs z hz
    rcases le_or_lt s1 (dist y z) with hd | hd
    · exact hsep y hy z hz (Δ y) (Δ z) ((hΔ y hy).trans hη1') ((hΔ z hz).trans hη1')
        ((hΔ y hy).trans hηr) ((hΔ z hz).trans hηr) hsuppy hsuppz hd heq
    · have near : ∀ a ∈ X, ∀ b ∈ X, dist a b < s1 →
          g a ∈ e.symm '' Metric.cthickening (3 * r) K → pert g e Δ a = pert g e Δ b → a = b := by
        intro a ha b hb hab ha3 heq'
        have haP : a ∈ P := ⟨ha, h35 ha3⟩
        obtain ⟨has, hbs, hlb⟩ := hlow a haP a ha b hb (by rw [dist_self]; exact hs0)
          (by rw [dist_comm]; exact hab.trans_le (min_le_left _ _))
        have h1 := (hpin a ha has).2
        have h2 := (hpin b hb hbs).2
        rw [heq', h2] at h1
        have h3 : e (g a) - e (g b) = Δ b - Δ a := by
          rw [sub_eq_sub_iff_add_eq_add, ← h1, add_comm]
        have h4 := hΔL b hb a ha (by rw [dist_comm]; exact hNs1 _ dist_nonneg hab)
        rw [dist_comm b a] at h4
        rw [dist_eq_norm (e (g a)), h3] at hlb
        have h5 : c0 * dist a b ≤ η * dist a b := hlb.trans h4
        have h6 : dist a b ≤ 0 := by
          by_contra h6
          have := mul_lt_mul_of_pos_right (show η < c0 by linarith) (not_le.1 h6)
          linarith
        exact dist_le_zero.1 h6
      by_cases hy3 : g y ∈ e.symm '' Metric.cthickening (3 * r) K
      · exact hyz (near y hy z hz hd hy3 heq)
      by_cases hz3 : g z ∈ e.symm '' Metric.cthickening (3 * r) K
      · exact hyz (near z hz y hy (by rwa [dist_comm]) hz3 heq.symm).symm
      rw [hpfar y hy hy3, hpfar z hz hz3] at heq
      exact hyz (h.injOn hy hz heq)
  · -- lower bound
    intro x hx e' he' hxe'
    by_cases hx3 : g x ∈ e.symm '' Metric.cthickening (3 * r) K
    · have hxs : g x ∈ e.source := ((hmemimg _ (by linarith) _).1 hx3).1
      set b := pert g e Δ x with hb
      have hbs : b ∈ e.source := (hpin x hx hxs).1
      have hτ : ContDiffAt ℝ 1 (fun v => e (e'.symm v)) (e' b) := by
        have h1 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ e'.symm (e' b) :=
          (contMDiffOn_symm_of_mem_maximalAtlas
            (IsManifold.subset_maximalAtlas he')).contMDiffAt
            (e'.open_target.mem_nhds (e'.map_source hxe'))
        have h2 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ e (e'.symm (e' b)) := by
          rw [e'.left_inv hxe']
          exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
            (e.open_source.mem_nhds hbs)
        exact ((h2.comp (e' b) h1).contDiffAt).of_le (mod_cast le_top)
      obtain ⟨M, t, ht', hLip⟩ := hτ.exists_lipschitzOnWith
      have hcont : ContinuousWithinAt (pert g e Δ) X x := hpc x hx
      have hev : ∀ᶠ y in 𝓝[X] x, pert g e Δ y ∈ e'.source ∧ pert g e Δ y ∈ e.source ∧
          e' (pert g e Δ y) ∈ t := by
        have h1 : ∀ᶠ c in 𝓝 b, c ∈ e'.source ∧ c ∈ e.source ∧ e' c ∈ t :=
          Filter.Eventually.and (e'.open_source.mem_nhds hxe')
            (Filter.Eventually.and (e.open_source.mem_nhds hbs)
              ((e'.continuousAt hxe').preimage_mem_nhds ht'))
        exact hcont.eventually h1
      obtain ⟨s2, hs2, hs2'⟩ := Metric.mem_nhdsWithin_iff.1 hev
      refine ⟨(c0 - η) / (M + 1), div_pos (by linarith) (by positivity),
        min (min s0 s2) (s1 / 2), lt_min (lt_min hs0 hs2) (half_pos hs1pos),
        fun y hy z hz hyx hzx => ?_⟩
      have m1 : min (min s0 s2) (s1 / 2) ≤ s0 := (min_le_left _ _).trans (min_le_left _ _)
      have m2 : min (min s0 s2) (s1 / 2) ≤ s2 := (min_le_left _ _).trans (min_le_right _ _)
      have m3 : min (min s0 s2) (s1 / 2) ≤ s1 / 2 := min_le_right _ _
      obtain ⟨hy1, hy2, hy3⟩ := hs2' ⟨Metric.mem_ball.2 (hyx.trans_le m2), hy⟩
      obtain ⟨hz1, hz2, hz3⟩ := hs2' ⟨Metric.mem_ball.2 (hzx.trans_le m2), hz⟩
      refine ⟨hy1, hz1, ?_⟩
      obtain ⟨hys, hzs, hlb⟩ := hlow x ⟨hx, h35 hx3⟩ y hy z hz (hyx.trans_le m1)
        (hzx.trans_le m1)
      have hyz : dist y z < s1 := by
        have := dist_triangle_right y z x
        linarith [hyx.trans_le m3, hzx.trans_le m3]
      have h4 := hΔL y hy z hz (hNs1 _ dist_nonneg hyz)
      have h5 : (c0 - η) * dist y z ≤ dist (e (pert g e Δ y)) (e (pert g e Δ z)) := by
        rw [(hpin y hy hys).2, (hpin z hz hzs).2, dist_eq_norm (e (g y) + Δ y)]
        rw [dist_eq_norm (e (g y))] at hlb
        have h6 : e (g y) - e (g z) = (e (g y) + Δ y - (e (g z) + Δ z)) - (Δ y - Δ z) := by abel
        have h7 := norm_sub_le (e (g y) + Δ y - (e (g z) + Δ z)) (Δ y - Δ z)
        rw [← h6] at h7
        linarith
      have h8 := hLip.dist_le_mul _ hy3 _ hz3
      simp only [e'.left_inv hy1, e'.left_inv hz1] at h8
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h9 : (0 : ℝ) ≤ dist (e' (pert g e Δ y)) (e' (pert g e Δ z)) := dist_nonneg
      linarith [h5.trans h8]
    · have hb : pert g e Δ x = g x := hpfar x hx hx3
      rw [hb] at hxe'
      obtain ⟨c, hc, s, hs, H⟩ := h.lower x hx e' he' hxe'
      obtain ⟨s2, hs2, hs2'⟩ := Metric.mem_nhdsWithin_iff.1 (hfar x hx hx3)
      refine ⟨c, hc, min s s2, lt_min hs hs2, fun y hy z hz hyx hzx => ?_⟩
      have hy3 := hs2' ⟨Metric.mem_ball.2 (hyx.trans_le (min_le_right _ _)), hy⟩
      have hz3 := hs2' ⟨Metric.mem_ball.2 (hzx.trans_le (min_le_right _ _)), hz⟩
      rw [hpfar y hy hy3, hpfar z hz hz3]
      exact H y hy z hz (hyx.trans_le (min_le_left _ _)) (hzx.trans_le (min_le_left _ _))
  · -- covering
    intro b hb
    by_cases hb3 : b ∈ e.symm '' Metric.cthickening (3 * r) K
    swap
    · rw [mem_interior_iff_mem_nhds]
      have h1 : interior (g '' X) ∩ (e.symm '' Metric.cthickening (3 * r) K)ᶜ ∈ 𝓝 b :=
        (isOpen_interior.inter (hcomp _ (by linarith)).isClosed.isOpen_compl).mem_nhds
          ⟨hCg hb, hb3⟩
      refine Filter.mem_of_superset h1 ?_
      rintro w ⟨hw, hw3⟩
      obtain ⟨x, hx, rfl⟩ := interior_subset hw
      exact ⟨x, hx, hpfar x hx hw3⟩
    obtain ⟨hbs, hbK⟩ := (hmemimg _ (by linarith) _).1 hb3
    have hball := hρO b hb hb3
    have hρK : Metric.closedBall (e b) ρ ⊆ Metric.cthickening (5 * r) K := by
      intro v hv
      have h3 : v ∈ Metric.cthickening r (Metric.cthickening (3 * r) K) :=
        Metric.mem_cthickening_of_dist_le _ _ _ _ hbK ((Metric.mem_closedBall.1 hv).trans hρr)
      have h4 := Metric.cthickening_cthickening_subset (hr.le)
        (by positivity : (0 : ℝ) ≤ 3 * r) K h3
      have e4 : r + 3 * r = 4 * r := by ring
      rw [e4] at h4
      exact hsub _ _ (by linarith) h4
    have hsurj : ∀ v ∈ Metric.closedBall (e b) ρ, ∃ x ∈ X, g x = e.symm v := by
      intro v hv
      have h1 : e.symm v ∈ g '' X :=
        interior_subset (show e.symm v ∈ interior (g '' X) from (hball hv).2)
      exact h1
    set Y := X ∩ g ⁻¹' (e.symm '' Metric.closedBall (e b) ρ) with hY
    have hsymmc : IsCompact (e.symm '' Metric.closedBall (e b) ρ) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (e.continuousOn_symm.mono fun v hv => (hball hv).1)
    have hYc : IsCompact Y :=
      hXc.of_isClosed_subset
        (hgc.preimage_isClosed_of_isClosed hXc.isClosed hsymmc.isClosed) Set.inter_subset_left
    have hYmem : ∀ x ∈ Y, g x ∈ e.source ∧ e (g x) ∈ Metric.closedBall (e b) ρ := by
      intro x hx
      obtain ⟨v, hv, hvx⟩ := hx.2
      rw [← hvx]
      exact ⟨e.map_target (hball hv).1, by rwa [e.right_inv (hball hv).1]⟩
    have hYP : ∀ x ∈ Y, x ∈ P := fun x hx =>
      ⟨hx.1, (hmemimg _ le_rfl _).2 ⟨(hYmem x hx).1, hρK (hYmem x hx).2⟩⟩
    have hYlip : ∀ x ∈ Y, ∀ x' ∈ Y, c0 * dist x x' ≤ dist (e (g x)) (e (g x')) ∧
        N * dist x x' < 2 := by
      intro x hx x' hx'
      have h1 : dist (e (g x)) (e (g x')) ≤ 2 * ρ := by
        have := dist_triangle_right (e (g x)) (e (g x')) (e b)
        have a := Metric.mem_closedBall.1 (hYmem x hx).2
        have a' := Metric.mem_closedBall.1 (hYmem x' hx').2
        linarith
      have h2 := hinv x (hYP x hx) x' (hYP x' hx') (h1.trans_lt hρσ)
      obtain ⟨_, _, h3⟩ := hlow x (hYP x hx) x hx.1 x' hx'.1 (by rw [dist_self]; exact hs0)
        (by rw [dist_comm]; exact h2)
      refine ⟨h3, ?_⟩
      have h4 : c0 * dist x x' ≤ 2 * ρ := h3.trans h1
      have h5 : (0 : ℝ) ≤ dist x x' := dist_nonneg
      by_contra h6
      rw [not_lt] at h6
      have h7 : c0 * 2 ≤ c0 * (N * dist x x') := mul_le_mul_of_nonneg_left h6 hc0.le
      have h8 : N * (c0 * dist x x') ≤ N * (2 * ρ) := mul_le_mul_of_nonneg_left h4 hN0
      nlinarith
    have hfix : ∀ w ∈ Metric.ball (e b) (ρ / 2), ∃ x ∈ X, pert g e Δ x = e.symm w := by
      intro w hw
      rw [Metric.mem_ball] at hw
      have hsol : ∀ x : Y, ∃ y : Y, g y = e.symm (w - Δ x) := by
        intro x
        have h1 : w - Δ x ∈ Metric.closedBall (e b) ρ := by
          rw [Metric.mem_closedBall]
          have h2 := dist_triangle (w - Δ x) w (e b)
          have h3 : dist (w - Δ x) w = ‖Δ x‖ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          have h4 := (hΔ x x.2.1).trans hηρ
          linarith
        obtain ⟨y, hy, hgy⟩ := hsurj _ h1
        exact ⟨⟨y, hy, ⟨_, h1, hgy.symm⟩⟩, hgy⟩
      choose T hT using hsol
      have hTe : ∀ x : Y, e (g (T x)) = w - Δ x := by
        intro x
        have h1 : w - Δ x ∈ e.target := by
          have h2 : w - Δ x ∈ Metric.closedBall (e b) ρ := by
            rw [Metric.mem_closedBall]
            have h2 := dist_triangle (w - Δ x) w (e b)
            have h3 : dist (w - Δ x) w = ‖Δ x‖ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            have h4 := (hΔ x x.2.1).trans hηρ
            linarith
          exact (hball h2).1
        rw [hT x, e.right_inv h1]
      have hcontr : ContractingWith (1 / 2) T := by
        refine ⟨by
          rw [← NNReal.coe_lt_coe]
          norm_num, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
        have h1 := (hYlip _ (T x).2 _ (T x').2).1
        rw [hTe x, hTe x'] at h1
        have h2 : dist (w - Δ x) (w - Δ x') = ‖Δ x' - Δ x‖ := by
          rw [dist_eq_norm]
          congr 1
          abel
        have h3 := hΔL x' x'.2.1 x x.2.1 (by rw [dist_comm]; exact (hYlip _ x.2 _ x'.2).2)
        rw [dist_comm (x' : V → ℝ)] at h3
        rw [h2] at h1
        have h4 : (0 : ℝ) ≤ dist (x : V → ℝ) x' := dist_nonneg
        have h5 : η * dist (x : V → ℝ) x' ≤ c0 / 2 * dist (x : V → ℝ) x' :=
          mul_le_mul_of_nonneg_right hηc h4
        have h6 : c0 * dist (T x : V → ℝ) (T x') ≤ c0 * (1 / 2 * dist (x : V → ℝ) x') := by
          have := h1.trans (h3.trans h5)
          linarith
        have h7 := le_of_mul_le_mul_left h6 hc0
        simpa [Subtype.dist_eq] using h7
      have hcs : CompleteSpace Y := hYc.isComplete.completeSpace_coe
      have hne : Nonempty Y := by
        have h1 : e b ∈ Metric.closedBall (e b) ρ := Metric.mem_closedBall_self hρ.le
        obtain ⟨y, hy, hgy⟩ := hsurj _ h1
        exact ⟨⟨y, hy, ⟨_, h1, hgy.symm⟩⟩⟩
      set x := ContractingWith.fixedPoint T hcontr with hx
      have hfx : T x = x := hcontr.fixedPoint_isFixedPt
      have h1 := hTe x
      rw [hfx] at h1
      refine ⟨x, x.2.1, ?_⟩
      have hxs := (hYmem _ x.2).1
      rw [pert, if_pos hxs, h1, sub_add_cancel]
    rw [mem_interior_iff_mem_nhds]
    have hbt : e b ∈ e.target := e.map_source hbs
    have h1 : e.source ∩ e ⁻¹' Metric.ball (e b) (ρ / 2) ∈ 𝓝 b :=
      (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨hbs, Metric.mem_ball_self (half_pos hρ)⟩
    refine Filter.mem_of_superset h1 ?_
    rintro u ⟨hus, hu⟩
    obtain ⟨x, hx, hxu⟩ := hfix (e u) hu
    exact ⟨x, hx, by rw [hxu, e.left_inv hus]⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Linearization

end
