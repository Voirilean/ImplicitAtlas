import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Transport
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Glue

/-!
# Compactness from local representations

A sequence of functions on a relatively compact open set which is, near every point of the closure,
a smooth frame change of a smooth pullback of a bounded sequence of `W^{k,2}` functions, has a
subsequence which is Cauchy in `W^{k-1,2}` (Rellich on finitely many local pieces).  Countably many
such conditions are obtained simultaneously by a diagonal argument.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue

open ImplicitAtlas.Full.EL MeasureTheory Set Filter Metric Matrix
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (HasSmoothChartInverse)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded (exists_common_subseq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
  (localPieces_uniform)
open scoped ENNReal Topology ContDiff Manifold

variable {ι : Type} [Fintype ι]

/-- Near `z`, the functions `g n` on `T` are a smooth frame change of a smooth pullback of a
bounded sequence of `W^{k,2}` functions. -/
def LocalSource (k : ℕ) (T : Set PlaneCoord) (g : ℕ → PlaneCoord → ι → ℝ) (z : PlaneCoord) :
    Prop :=
  ∃ (U : Set PlaneCoord) (u : ℕ → PlaneCoord → ι → ℝ) (C : ℝ) (Ω : Set PlaneCoord)
    (Φ : PlaneCoord → PlaneCoord) (M : PlaneCoord → Matrix ι ι ℝ),
    IsOpen U ∧ (∀ n, IsChartSobolevVec U k 2 (u n)) ∧ (∀ n, chartSobolevNormVec U k 2 (u n) ≤ C) ∧
    IsOpen Ω ∧ z ∈ Ω ∧ (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧
    MapsTo Φ Ω U ∧ (∀ r : ℕ, ContDiffOn ℝ r (fun y i j => M y i j) Ω) ∧
    ∀ n, ∀ᵐ y ∂volume.restrict (Ω ∩ T), g n y = M y *ᵥ u n (Φ y)

theorem exists_cutoff {U K : Set PlaneCoord} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ c : PlaneCoord → ℝ, IsChartTestFunction U c ∧ ∀ x ∈ K, c x = 1 := by
  obtain ⟨L, hLc, hKL, hLU⟩ := exists_compact_between hK hU hKU
  have hdisj : Disjoint (interior L)ᶜ K := by
    rw [disjoint_compl_left_iff_subset]
    exact hKL
  obtain ⟨χm, hχ0, hχ1, -⟩ := exists_smooth_zero_one_of_isClosed 𝓘(ℝ, PlaneCoord)
    isOpen_interior.isClosed_compl hK.isClosed hdisj
  refine ⟨fun x => χm x, ?_, fun x hx => hχ1 hx⟩
  have hs : ∀ r : ℕ, ContDiff ℝ r (fun x => χm x) := fun r =>
    (contMDiff_iff_contDiff.1 χm.contMDiff).of_le (by exact_mod_cast le_top)
  have hsupp : tsupport (fun x => χm x) ⊆ L := by
    refine closure_minimal (fun x hx => ?_) hLc.isClosed
    by_contra h
    exact hx (hχ0 (fun h' => h (interior_subset h')))
  exact ⟨hs, hLc.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hLU⟩

/-- A common subsequence for countably many conditions which are stable under passing to
eventual subsequences. -/
theorem exists_diagonal (Q : ℕ → (ℕ → ℕ) → Prop)
    (step : ∀ m (ns : ℕ → ℕ), StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧ Q m (ns ∘ ms))
    (mono : ∀ m (ns d θ : ℕ → ℕ) (N : ℕ), Q m ns →
      (∀ n, N ≤ n → n ≤ θ n ∧ d n = ns (θ n)) → Q m d) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ m, Q m d := by
  choose F hF hQ using fun (m : ℕ) (ns : {ns : ℕ → ℕ // StrictMono ns}) => step m ns.1 ns.2
  let σ : ℕ → {ns : ℕ → ℕ // StrictMono ns} := fun n =>
    Nat.rec (motive := fun _ => {ns : ℕ → ℕ // StrictMono ns})
      ⟨F 0 ⟨id, strictMono_id⟩, hF 0 _⟩
      (fun m s => ⟨s.1 ∘ F (m + 1) s, s.2.comp (hF (m + 1) s)⟩) n
  have hσ0 : (σ 0).1 = F 0 ⟨id, strictMono_id⟩ := rfl
  have hσs : ∀ m, (σ (m + 1)).1 = (σ m).1 ∘ F (m + 1) (σ m) := fun m => rfl
  have hQσ : ∀ m, Q m (σ m).1 := by
    intro m
    cases m with
    | zero => exact hQ 0 ⟨id, strictMono_id⟩
    | succ m => exact hQ (m + 1) (σ m)
  have hτ : ∀ m n, m ≤ n → ∃ τ : ℕ → ℕ, StrictMono τ ∧ (σ n).1 = (σ m).1 ∘ τ := by
    intro m n h
    induction h with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step n _ ih =>
      obtain ⟨τ, hτ, e⟩ := ih
      refine ⟨τ ∘ F (n + 1) (σ n), hτ.comp (hF (n + 1) (σ n)), ?_⟩
      rw [Nat.succ_eq_add_one, hσs, e]
      rfl
  refine ⟨fun n => (σ n).1 n, strictMono_nat_of_lt_succ fun n => ?_, fun m => ?_⟩
  · show (σ n).1 n < (σ (n + 1)).1 (n + 1)
    rw [hσs]
    exact (σ n).2 (lt_of_lt_of_le (Nat.lt_succ_self n) ((hF (n + 1) (σ n)).id_le _))
  · choose τ hτ e using hτ m
    classical
    refine mono m (σ m).1 _ (fun n => if h : m ≤ n then τ n h n else n) m (hQσ m) fun n hn => ?_
    simp only [dif_pos hn]
    exact ⟨(hτ n hn).id_le n, congrFun (e n hn) n⟩

theorem exists_cauchy_subseq {τ : Type} [Finite τ] {k : ℕ} (hk : 1 ≤ k)
    (T : τ → Set PlaneCoord) (hT : ∀ t, IsOpen (T t)) (hTc : ∀ t, IsCompact (closure (T t)))
    (g : τ → ℕ → PlaneCoord → ι → ℝ)
    (hloc : ∀ t, ∀ z ∈ closure (T t), LocalSource k (T t) (g t) z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
      chartSobolevNormVec (T t) (k - 1) 2 (g t (φ i) - g t (φ j)) < ε := by
  classical
  have data : ∀ t, ∀ z : closure (T t), ∃ (U : Set PlaneCoord) (u : ℕ → PlaneCoord → ι → ℝ)
      (C : ℝ) (Ω : Set PlaneCoord) (Φ : PlaneCoord → PlaneCoord)
      (M : PlaneCoord → Matrix ι ι ℝ) (ρ : ℝ),
      IsOpen U ∧ (∀ n, IsChartSobolevVec U k 2 (u n)) ∧ (∀ n, chartSobolevNormVec U k 2 (u n) ≤ C) ∧
      IsOpen Ω ∧ (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧
      MapsTo Φ Ω U ∧ (∀ r : ℕ, ContDiffOn ℝ r (fun y i j => M y i j) Ω) ∧
      (∀ n, ∀ᵐ y ∂volume.restrict (Ω ∩ T t), g t n y = M y *ᵥ u n (Φ y)) ∧
      0 < ρ ∧ closedBall (z : PlaneCoord) ρ ⊆ Ω := by
    intro t z
    obtain ⟨U, u, C, Ω, Φ, M, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hloc t z z.2
    obtain ⟨ρ, hρ, hb⟩ := nhds_basis_closedBall.mem_iff.1 (h4.mem_nhds h5)
    exact ⟨U, u, C, Ω, Φ, M, ρ, h1, h2, h3, h4, h6, h7, h8, h9, h10, hρ, hb⟩
  choose U u C Ω Φ M ρ hU hu hC hΩ hΦ hinv hm hM heq hρ hball using data
  have hfin : ∀ t, ∃ F : Finset (closure (T t)),
      closure (T t) ⊆ ⋃ z ∈ F, ball (z : PlaneCoord) (ρ t z / 2) := by
    intro t
    obtain ⟨F, hF⟩ := (hTc t).elim_finite_subcover
      (fun z : closure (T t) => ball (z : PlaneCoord) (ρ t z / 2)) (fun _ => isOpen_ball)
      (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (half_pos (hρ t _))⟩)
    exact ⟨F, hF⟩
  choose F hF using hfin
  have hcut : ∀ j : Σ t, F t, ∃ c : PlaneCoord → ℝ, IsChartTestFunction (U j.1 j.2.1) c ∧
      ∀ x ∈ Φ j.1 j.2.1 '' closedBall (j.2.1 : PlaneCoord) (ρ j.1 j.2.1), c x = 1 := by
    intro j
    refine exists_cutoff (hU _ _) ((isCompact_closedBall _ _).image_of_continuousOn
      ((hΦ _ _ 0).continuousOn.mono (hball _ _))) ?_
    rintro x ⟨y, hy, rfl⟩
    exact hm _ _ (hball _ _ hy)
  choose c hc hc1 using hcut
  set P : (Σ t, F t) × ι → (ℕ → ℕ) → Prop := fun p ns =>
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ a b : ℕ, N ≤ a → N ≤ b →
      IsChartSobolev (U p.1.1 p.1.2.1) (k - 1) 2
        (fun x => c p.1 x * (u p.1.1 p.1.2.1 (ns a) x p.2 - u p.1.1 p.1.2.1 (ns b) x p.2)) ∧
      chartSobolevNorm (U p.1.1 p.1.2.1) (k - 1) 2
        (fun x => c p.1 x * (u p.1.1 p.1.2.1 (ns a) x p.2 - u p.1.1 p.1.2.1 (ns b) x p.2)) < δ
    with hP
  obtain ⟨φ, hφ, hall⟩ := exists_common_subseq (J := (Σ t, F t) × ι) P
    (fun p ns _ => by
      have hs : ∀ n, IsChartSobolev (U p.1.1 p.1.2.1) k 2
          (fun x => u p.1.1 p.1.2.1 (ns n) x p.2) := fun n => hu _ _ _ _
      choose G hG using hs
      have hw : ∀ n, ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.IsWordJet
          (U p.1.1 p.1.2.1) k (fun x => u p.1.1 p.1.2.1 (ns n) x p.2) (G n) :=
        fun n ab hab => (hG n ab hab).1
      obtain ⟨v, hv, h⟩ := rellich (hU p.1.1 p.1.2.1) hk (hc p.1) _ G hw
        (fun n ab hab => (hG n ab hab).2) (C p.1.1 p.1.2.1) (fun n ab hab => by
          refine ((le_cnorm (hU _ _) ⟨G n, hG n⟩ (hw n) hab).2).trans ?_
          refine le_trans ?_ (hC p.1.1 p.1.2.1 (ns n))
          exact Finset.single_le_sum (f := fun i => chartSobolevNorm (U p.1.1 p.1.2.1) k 2
            fun x => u p.1.1 p.1.2.1 (ns n) x i) (fun _ _ => ENNReal.toReal_nonneg)
            (Finset.mem_univ p.2))
      exact ⟨v, hv, h⟩)
    (fun p ns ms hms h δ hδ => by
      obtain ⟨N, hN⟩ := h δ hδ
      exact ⟨N, fun a b ha hb => hN _ _ (ha.trans (hms.id_le a)) (hb.trans (hms.id_le b))⟩)
  refine ⟨φ, hφ, fun t ε hε => ?_⟩
  have hBv : ∀ z : F t, IsOpen (ball (z.1.1 : PlaneCoord) (ρ t z.1 / 2) ∩ T t) ∧
      IsChartRelCompact (ball (z.1.1 : PlaneCoord) (ρ t z.1 / 2) ∩ T t) (Ω t z.1) := by
    intro z
    have hsub : closure (ball (z.1.1 : PlaneCoord) (ρ t z.1 / 2) ∩ T t) ⊆
        closedBall (z.1.1 : PlaneCoord) (ρ t z.1 / 2) :=
      (closure_mono inter_subset_left).trans closure_ball_subset_closedBall
    refine ⟨isOpen_ball.inter (hT t), (isCompact_closedBall _ _).of_isClosed_subset
      isClosed_closure hsub, hsub.trans ((closedBall_subset_closedBall
        (half_le_self (hρ t _).le)).trans (hball t _))⟩
  have hcov : T t ⊆ ⋃ z : F t, ball (z.1.1 : PlaneCoord) (ρ t z.1 / 2) ∩ T t := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.1 (hF t (subset_closure hx))
    exact mem_iUnion.2 ⟨⟨z, hz⟩, hzx, hx⟩
  obtain ⟨K, hK, hbound⟩ := localPieces_uniform (κ := F t) (ι := ι) (k - 1) 2
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.exponent_two (T t) (hT t)
    (fun z => Ω t z.1) (fun z => hΩ t z.1) (fun z => Φ t z.1) (fun z => hΦ t z.1)
    (fun z => hinv t z.1) (fun z => U t z.1) (fun z => hU t z.1) (fun z => hm t z.1)
    (fun z => ball (z.1.1 : PlaneCoord) (ρ t z.1 / 2) ∩ T t) hBv (fun z => M t z.1)
    (fun z => hM t z.1) hcov
  set n : ℝ := (Fintype.card (F t) : ℝ) * (Fintype.card ι : ℝ) with hn
  have n0 : 0 ≤ n := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set δ : ℝ := ε / (K * n + 1) with hδdef
  have hKn : 0 ≤ K * n := mul_nonneg hK.le n0
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hev : ∀ p : F t × ι, ∀ᶠ N : ℕ in atTop, ∀ a b : ℕ, N ≤ a → N ≤ b →
      IsChartSobolev (U t p.1.1) (k - 1) 2
        (fun x => c ⟨t, p.1⟩ x * (u t p.1.1 (φ a) x p.2 - u t p.1.1 (φ b) x p.2)) ∧
      chartSobolevNorm (U t p.1.1) (k - 1) 2
        (fun x => c ⟨t, p.1⟩ x * (u t p.1.1 (φ a) x p.2 - u t p.1.1 (φ b) x p.2)) < δ := by
    intro p
    obtain ⟨N, hN⟩ := hall (⟨t, p.1⟩, p.2) δ hδ
    exact eventually_atTop.2 ⟨N, fun N' hN' a b ha hb => hN a b (hN'.trans ha) (hN'.trans hb)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 hev)
  refine ⟨N, fun a b ha hb => ?_⟩
  have hf : ∀ z : F t, IsChartSobolevVec (U t z.1) (k - 1) 2
      (fun x i => c ⟨t, z⟩ x * (u t z.1 (φ a) x i - u t z.1 (φ b) x i)) := fun z i =>
    (hN N le_rfl (z, i) a b ha hb).1
  have hb' := hbound (fun z x i => c ⟨t, z⟩ x * (u t z.1 (φ a) x i - u t z.1 (φ b) x i)) hf
    (g t (φ a) - g t (φ b)) (fun z i => by
      have hsubΩ : ball (z.1.1 : PlaneCoord) (ρ t z.1 / 2) ∩ T t ⊆ Ω t z.1 ∩ T t :=
        inter_subset_inter_left _ (ball_subset_closedBall.trans
          ((closedBall_subset_closedBall (half_le_self (hρ t _).le)).trans (hball t _)))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubΩ (heq t z.1 (φ a)),
        ae_restrict_of_ae_restrict_of_subset hsubΩ (heq t z.1 (φ b)),
        ae_restrict_mem (hBv z).1.measurableSet] with y h1 h2 hy
      have hcy : c ⟨t, z⟩ (Φ t z.1 y) = 1 :=
        hc1 ⟨t, z⟩ _ ⟨y, (closedBall_subset_closedBall (half_le_self (hρ t _).le))
          (ball_subset_closedBall hy.1), rfl⟩
      have e : (fun i => c ⟨t, z⟩ (Φ t z.1 y) *
          (u t z.1 (φ a) (Φ t z.1 y) i - u t z.1 (φ b) (Φ t z.1 y) i)) =
          u t z.1 (φ a) (Φ t z.1 y) - u t z.1 (φ b) (Φ t z.1 y) := by
        funext i
        rw [hcy, one_mul]
        rfl
      rw [e, mulVec_sub, ← h1, ← h2]
      rfl)
  refine lt_of_le_of_lt hb' ?_
  have hsum : ∑ z : F t, chartSobolevNormVec (U t z.1) (k - 1) 2
      (fun x i => c ⟨t, z⟩ x * (u t z.1 (φ a) x i - u t z.1 (φ b) x i)) ≤ n * δ := by
    have h1 : ∀ z : F t, chartSobolevNormVec (U t z.1) (k - 1) 2
        (fun x i => c ⟨t, z⟩ x * (u t z.1 (φ a) x i - u t z.1 (φ b) x i)) ≤
        (Fintype.card ι : ℝ) * δ := by
      intro z
      refine (Finset.sum_le_sum fun i _ => (hN N le_rfl (z, i) a b ha hb).2.le).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (Finset.sum_le_sum fun z _ => h1 z).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
    ring
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum hK.le) ?_
  rw [← mul_assoc, hδdef, mul_div_assoc', div_lt_iff₀ (by linarith : (0:ℝ) < K * n + 1)]
  nlinarith

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue
