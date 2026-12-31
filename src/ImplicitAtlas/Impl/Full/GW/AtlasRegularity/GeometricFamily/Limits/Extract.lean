import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Hilbert
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Crossing

/-! Compactness of bounded solutions at the level of source fields: a subsequence
of base points converges, and the transported fields converge weakly on the limit fibre. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

open MeasureTheory Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

local instance vfinExtract (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

/-- Weak convergence becomes norm convergence after a map to a finite dimensional space. -/
theorem tendsto_clm_of_weak {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ζ : ℕ → X} {η : X} (h : ∀ l : X →L[ℝ] ℝ, Tendsto (fun n => l (ζ n)) atTop (𝓝 (l η)))
    (L : X →L[ℝ] V) : Tendsto (fun n => L (ζ n)) atTop (𝓝 (L η)) := by
  set b := Module.finBasis ℝ V with hb
  set lm : Fin (Module.finrank ℝ V) → X →L[ℝ] ℝ :=
    fun i => (LinearMap.toContinuousLinearMap (b.coord i)).comp L with hlm
  have e : ∀ x : X, L x = ∑ i, lm i x • b i := by
    intro x
    exact (b.sum_repr (L x)).symm
  have h' := tendsto_finset_sum (Finset.univ : Finset (Fin (Module.finrank ℝ V)))
    (f := fun i n => lm i (ζ n) • b i) (a := fun i => lm i η • b i) (x := atTop)
    fun i _ => (h (lm i)).smul_const (b i)
  rw [e η]
  exact h'.congr fun n => (e (ζ n)).symm

/-- Every nonzero complex number is a collar coordinate. -/
theorem exists_disc_eq {z : ℂ} (hz : z ≠ 0) :
    ∃ y : PlaneCoord, disc y = z ∧ y 1 = -Real.log ‖z‖ := by
  refine ⟨!₂[-Complex.arg z / (2 * Real.pi), -Real.log ‖z‖], ?_, by simp⟩
  have h0 : (!₂[-Complex.arg z / (2 * Real.pi), -Real.log ‖z‖] : PlaneCoord) 0
      = -Complex.arg z / (2 * Real.pi) := by simp
  have h1 : (!₂[-Complex.arg z / (2 * Real.pi), -Real.log ‖z‖] : PlaneCoord) 1
      = -Real.log ‖z‖ := by simp
  rw [disc_eq_exp, h0, h1]
  conv_rhs => rw [← Complex.exp_log hz]
  congr 1
  rw [Complex.log, ← Complex.norm_eq_abs]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

variable {I : Context} {g : G I} {w : W g}

/-- A smooth point of a fibre lies on a unit disk or on a collar. -/
theorem smooth_cases (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (q : g.D.C p)
    (hq : q.val ∈ g.D.reg) :
    (∃ i, ∃ z ∈ disk 1, g.c.pos p i z = q) ∨
      ∃ j b, ∃ y : PlaneCoord, valid (p.1 j) (y 1) ∧ g.c.endPt p j b y = q := by
  by_cases h : q ∈ g.c.core p
  · left
    obtain ⟨i, z, hz, e⟩ := core_subset_disks hg hp h
    exact ⟨i, z, hz, e⟩
  right
  have hm : q ∈ g.c.middle p 1 := not_not.1 h
  obtain ⟨j, u, hu, huq⟩ := hm
  refine ⟨j, ?_⟩
  have hprod : u.1 * u.2 = p.1 j := hu.1
  have h1 : ‖u.1‖ < 1 := hu.2.1
  have h2 : ‖u.2‖ < 1 := hu.2.2
  have fin : ∀ b (y : PlaneCoord), valid (p.1 j) (y 1) → box (p.1 j) b y = u →
      ∃ b, ∃ y : PlaneCoord, valid (p.1 j) (y 1) ∧ g.c.endPt p j b y = q := by
    intro b y hv hb
    exact ⟨b, y, hv, by rw [endPt_eq hg hp j b (valid_mem_wide hv), hb, huq]⟩
  by_cases hu1 : u.1 = 0
  · have ha : p.1 j = 0 := by rw [← hprod, hu1, zero_mul]
    have hu2 : u.2 ≠ 0 := by
      intro hu2
      have hu0 : u = 0 := Prod.ext hu1 hu2
      exact ((hg.2.2.1.2 p hp).1 q).2 ⟨j, ha, by rw [← huq, hu0]⟩ hq
    obtain ⟨y, hy, hy1⟩ := exists_disc_eq hu2
    refine fin false y ⟨?_, Or.inl ha⟩ ?_
    · rw [hy1]
      exact neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) h2.le)
    · exact Prod.ext (by simp [box, ha, hu1]) (by simp [box, hy])
  · obtain ⟨y, hy, hy1⟩ := exists_disc_eq hu1
    refine fin true y ⟨?_, ?_⟩ ?_
    · rw [hy1]
      exact neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) h1.le)
    · by_cases ha : p.1 j = 0
      · exact Or.inl ha
      right
      have h6 : 6 * length (p.1 j) = -Real.log ‖p.1 j‖ := by unfold length; ring
      rw [hy1, h6, neg_le_neg_iff]
      refine Real.log_le_log (norm_pos_iff.2 ha) ?_
      rw [← hprod, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) h2.le
    · refine Prod.ext (by simp [box, hy]) ?_
      simp only [box, if_true, hy]
      rw [← hprod, mul_div_cancel_left₀ _ hu1]

/-- The piece carried by the `j`-th node of the fibre over `p`. -/
def pieceOf (p : g.D.P) (j : Fin g.D.N) : PieceKind :=
  if p.1 j = 0 then .bubbleEnd else .bubbleNeck (length (p.1 j))

theorem distance_nonneg {p : g.D.P} {j : Fin g.D.N} {y : PlaneCoord}
    (hy : valid (p.1 j) (y 1)) : 0 ≤ (pieceOf p j).region.distance y := by
  unfold pieceOf
  by_cases ha : p.1 j = 0
  · rw [if_pos ha]
    change 0 ≤ y 1 - 0
    linarith [hy.1]
  · rw [if_neg ha]
    change 0 ≤ min (y 1 - 0) (6 * length (p.1 j) - y 1)
    rcases hy.2 with h | h
    · exact absurd h ha
    exact le_min (by linarith [hy.1]) (by linarith)

/-- The order zero part of the uniform embedding. -/
theorem embedded_zero (hg : g.Good) (hw : w.Good) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X,
      ‖w.coeff p ξ‖ ≤ C * ‖ξ‖ ∧
      (∀ i z, z ∈ disk 1 → ‖g.coreField p (w.fld p ξ) i z‖ ≤ C * ‖ξ‖) ∧
      ∀ j, ∃ c, (pieceOf p j).IsConstant (g.neckField p (w.fld p ξ) j true) c ∧
        ‖c‖ ≤ C * ‖ξ‖ ∧
        ∀ b (y : PlaneCoord), valid (p.1 j) (y 1) →
          ‖g.neckField p (w.fld p ξ) j b y - c‖ ≤
            C * Real.exp (-g.D.δ * (pieceOf p j).region.distance y) * ‖ξ‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, hk, -⟩ := hg.1
  obtain ⟨C, r, hC, hr, h⟩ := hw.2.2.2.2.1
  refine ⟨C, r, hC, hr, h.mono fun p hp ξ => ?_⟩
  obtain ⟨-, hco, hcore, hneck⟩ := hp ξ
  refine ⟨hco, fun i z hz => ?_, fun j => ?_⟩
  · have h0 := hcore i z hz 0 (by omega)
    rwa [norm_iteratedFDeriv_zero] at h0
  obtain ⟨c, hc, hcn, hdec⟩ := hneck j
  refine ⟨c, hc, hcn, fun b y hy => ?_⟩
  have h0 := hdec b y hy 0 (by omega)
  rwa [norm_iteratedFDeriv_zero] at h0

/-- Point values at smooth points are bounded linear functionals of the coefficients. -/
theorem point_bound (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {C : ℝ} (hC : 0 ≤ C)
    (hemb : ∀ ξ : (w.f p).X,
      ‖w.coeff p ξ‖ ≤ C * ‖ξ‖ ∧
      (∀ i z, z ∈ disk 1 → ‖g.coreField p (w.fld p ξ) i z‖ ≤ C * ‖ξ‖) ∧
      ∀ j, ∃ c, (pieceOf p j).IsConstant (g.neckField p (w.fld p ξ) j true) c ∧
        ‖c‖ ≤ C * ‖ξ‖ ∧
        ∀ b (y : PlaneCoord), valid (p.1 j) (y 1) →
          ‖g.neckField p (w.fld p ξ) j b y - c‖ ≤
            C * Real.exp (-g.D.δ * (pieceOf p j).region.distance y) * ‖ξ‖)
    (q : g.D.C p) (hq : q.val ∈ g.D.reg) :
    ∃ K, ∀ ξ : (w.f p).X, ‖w.fld p ξ q‖ ≤ K * ‖ξ‖ := by
  have hδ := delta_pos hg
  rcases smooth_cases hg hp q hq with ⟨i, z, hz, rfl⟩ | ⟨j, b, y, hy, rfl⟩
  · set L : I.R →L[ℝ] I.V :=
      LinearMap.toContinuousLinearMap (g.frame i z).symm.toLinearMap with hL
    refine ⟨‖L‖ * C, fun ξ => ?_⟩
    have e : w.fld p ξ (g.c.pos p i z) = L (g.coreField p (w.fld p ξ) i z) :=
      ((g.frame i z).symm_apply_apply _).symm
    rw [e, mul_assoc]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((hemb ξ).2.1 i z hz) (norm_nonneg _))
  · set L : I.R →L[ℝ] I.V := LinearMap.toContinuousLinearMap
      ((g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).symm.toLinearMap.comp
        (g.nodeFrame j).symm.toLinearMap) with hL
    refine ⟨‖L‖ * (2 * C), fun ξ => ?_⟩
    have e : w.fld p ξ (g.c.endPt p j b y) = L (g.neckField p (w.fld p ξ) j b y) := by
      change _ = (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).symm
        ((g.nodeFrame j).symm (g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
          (w.fld p ξ (g.c.endPt p j b y)))))
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    have hb : ‖g.neckField p (w.fld p ξ) j b y‖ ≤ 2 * C * ‖ξ‖ := by
      obtain ⟨c, -, hcn, hdec⟩ := (hemb ξ).2.2 j
      have h1 := hdec b y hy
      have h2 : Real.exp (-g.D.δ * (pieceOf p j).region.distance y) ≤ 1 := by
        refine Real.exp_le_one_iff.2 ?_
        rw [neg_mul]
        exact neg_nonpos.2 (mul_nonneg hδ.le (distance_nonneg hy))
      have h3 : ‖g.neckField p (w.fld p ξ) j b y - c‖ ≤ C * ‖ξ‖ :=
        h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC h2) (norm_nonneg _))
      calc ‖g.neckField p (w.fld p ξ) j b y‖
          = ‖(g.neckField p (w.fld p ξ) j b y - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖g.neckField p (w.fld p ξ) j b y - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ C * ‖ξ‖ + C * ‖ξ‖ := add_le_add h3 hcn
        _ = 2 * C * ‖ξ‖ := by ring
    rw [e, mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

/-- What the transport to the limit fibre `q` keeps of a field on the fibre `p`. -/
structure Moved (w : W g) (p : g.D.P) (ξ : (w.f p).X) (q : g.D.P) (ζ : (w.f q).X) : Prop where
  node : ∀ j, p.1 j = 0 → q.1 j = 0
  len : ∀ j, p.1 j ≠ 0 → q.1 j ≠ 0 → |length (p.1 j) - length (q.1 j)| ≤ 1 / 3
  coeff : w.coeff q ζ = w.coeff p ξ
  core : ∀ i z, z ∈ disk 2 → g.coreField q (w.fld q ζ) i z = g.coreField p (w.fld p ξ) i z
  collar : ∀ j b y, y ∈ wide (q.1 j) → y 1 < 1 →
    g.neckField q (w.fld q ζ) j b y = g.neckField p (w.fld p ξ) j b y
  tip : ∀ i, w.fld q ζ (g.tip q i) = w.fld p ξ (g.tip p i)
  nodal : ∀ j, p.1 j = 0 → ∀ b y, y ∈ wide (q.1 j) →
    g.neckField q (w.fld q ζ) j b y = g.neckField p (w.fld p ξ) j b y
  pinch : ∀ j, p.1 j ≠ 0 → q.1 j = 0 → ∀ b y, y ∈ wide (q.1 j) →
    y 1 ≤ 3 * length (p.1 j) - 1 →
    g.neckField q (w.fld q ζ) j b y = g.neckField p (w.fld p ξ) j b y
  both : ∀ j, p.1 j ≠ 0 → q.1 j ≠ 0 → ∀ y, y ∈ wide (q.1 j) →
    g.neckField q (w.fld q ζ) j true y =
      prof g.cut.b (3 * length (q.1 j) + 2) y • g.neckField p (w.fld p ξ) j true y +
      (1 - prof g.cut.b (3 * length (q.1 j) + 2) y) • g.neckField p (w.fld p ξ) j true
        (y + !₂[twist (p.1 j) - twist (q.1 j), 6 * (length (p.1 j) - length (q.1 j))])

set_option maxHeartbeats 1000000 in
/-- Bounded source coefficients over small base points have, along a subsequence, a limit
base point and transported fields which converge weakly on the limit fibre. -/
theorem extract (hg : g.Good) (hw : w.Good) :
    ∃ C r₀ : ℝ, 1 ≤ C ∧ 0 < r₀ ∧ ∀ ρ : ℝ, 0 < ρ → C * ρ ≤ r₀ →
      ∀ (p : ℕ → g.D.P) (ξ : ∀ n, (w.f (p n)).X), (∀ n, ‖p n‖ ≤ ρ) → (∀ n, ‖ξ n‖ ≤ ρ) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : g.D.P, ‖q‖ ≤ ρ ∧ Tendsto (p ∘ φ) atTop (𝓝 q) ∧
          ∃ η : (w.f q).X, ‖η‖ ≤ C * ρ ∧
            Tendsto (fun n => w.coeff (p (φ n)) (ξ (φ n))) atTop (𝓝 (w.coeff q η)) ∧
            ∃ ζ : ℕ → (w.f q).X, (∀ n, ‖ζ n‖ ≤ C * ρ) ∧
              (∀ l : (w.f q).X →L[ℝ] ℝ, Tendsto (fun n => l (ζ n)) atTop (𝓝 (l η))) ∧
              ∀ n, Moved w (p (φ n)) (ξ (φ n)) q (ζ n) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hΩ, h0Ω, -⟩ := hg.1
  obtain ⟨Ce, rE, hCe, hrE, hemb⟩ := embedded_zero hg hw
  obtain ⟨M, hM, hM'⟩ := cut_bounds g.cut g.D.k
  have hδ := delta_pos hg
  set K1 : ℝ := 2 + 20 * leibC g.D.k M * Real.exp (4 * g.D.δ) with hK1
  set K2 : ℝ := 2 * (Fintype.card (Fin (Module.finrank ℝ I.V)) : ℝ) *
    (1 + Real.exp (4 * g.D.δ) / g.D.δ) * Ce ^ 2 with hK2
  set C₁ : ℝ := K1 + g.D.N * K2 with hC₁
  have hK10 : 0 ≤ K1 := by
    have := leibC_nonneg g.D.k M
    positivity
  have hC₁0 : 0 ≤ C₁ := by
    have : 0 ≤ K2 := by positivity
    positivity
  set C : ℝ := max 1 (Real.sqrt C₁) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hE : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω ∧ (∀ ξ : (w.f p).X,
      ‖w.coeff p ξ‖ ≤ Ce * ‖ξ‖ ∧
      (∀ i z, z ∈ disk 1 → ‖g.coreField p (w.fld p ξ) i z‖ ≤ Ce * ‖ξ‖) ∧
      ∀ j, ∃ c, (pieceOf p j).IsConstant (g.neckField p (w.fld p ξ) j true) c ∧
        ‖c‖ ≤ Ce * ‖ξ‖ ∧
        ∀ b (y : PlaneCoord), valid (p.1 j) (y 1) →
          ‖g.neckField p (w.fld p ξ) j b y - c‖ ≤
            Ce * Real.exp (-g.D.δ * (pieceOf p j).region.distance y) * ‖ξ‖) ∧
      w.SpacesAt p := by
    filter_upwards [hΩ.mem_nhds h0Ω, hemb, hw.2.2.2.2.2] with p h1 h2 h3
    exact ⟨h1, h2, h3.1⟩
  obtain ⟨δ0, hδ0, hE⟩ := Metric.eventually_nhds_iff.1 hE
  refine ⟨C, min (δ0 / 2) rE, hC1, lt_min (half_pos hδ0) hrE, ?_⟩
  intro ρ hρ hCρ p ξ hp hξ
  have hρr : ρ ≤ min (δ0 / 2) rE := (le_mul_of_one_le_left hρ.le hC1).trans hCρ
  have hgood := fun (x : g.D.P) (hx : ‖x‖ ≤ ρ) => hE (y := x) (by
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hx.trans (hρr.trans (min_le_left _ _))) (half_lt_self hδ0))
  obtain ⟨q, hq, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : g.D.P) ρ).tendsto_subseq (x := p)
    (fun n => mem_closedBall_zero_iff.2 (hp n))
  have hqρ : ‖q‖ ≤ ρ := mem_closedBall_zero_iff.1 hq
  obtain ⟨hqΩ, hqe, hqs⟩ := hgood q hqρ
  have hnd : ∀ j, ∀ᶠ n in atTop, ((p (ψ n)).1 j = 0 → q.1 j = 0) ∧
      ((p (ψ n)).1 j ≠ 0 → q.1 j ≠ 0 →
        |length ((p (ψ n)).1 j) - length (q.1 j)| ≤ 1 / 3) := by
    intro j
    have hj : Tendsto (fun n => (p (ψ n)).1 j) atTop (𝓝 (q.1 j)) :=
      (((continuous_apply j).comp continuous_fst).tendsto q).comp hlim
    by_cases h : q.1 j = 0
    · exact Eventually.of_forall fun n => ⟨fun _ => h, fun _ h' => absurd h h'⟩
    have hc : ContinuousAt length (q.1 j) := by
      unfold length
      exact ((continuous_norm.continuousAt.log (norm_ne_zero_iff.2 h)).neg.div_const _)
    have hlen : Tendsto (fun n => length ((p (ψ n)).1 j)) atTop (𝓝 (length (q.1 j))) :=
      hc.tendsto.comp hj
    filter_upwards [hj.eventually_ne h,
      hlen.eventually (closedBall_mem_nhds _ (show (0 : ℝ) < 1 / 3 by norm_num))] with n h1 h2
    refine ⟨fun h0 => absurd h0 h1, fun _ _ => ?_⟩
    rw [← Real.dist_eq]
    exact h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 hnd)
  have hmove : ∀ (x : g.D.P), ‖x‖ ≤ ρ → ∀ χ : (w.f x).X, ‖χ‖ ≤ ρ →
      (∀ j, x.1 j = 0 → q.1 j = 0) →
      (∀ j, x.1 j ≠ 0 → q.1 j ≠ 0 → |length (x.1 j) - length (q.1 j)| ≤ 1 / 3) →
      ∃ ζ : (w.f q).X, ‖ζ‖ ≤ C * ρ ∧ Moved w x χ q ζ := by
    intro x hx χ hχ hnode hlen
    obtain ⟨hxΩ, hxe, hxs⟩ := hgood x hx
    have hA : ∀ j, x.1 j ≠ 0 → q.1 j ≠ 0 → ∀ c,
        PieceKind.IsConstant (.bubbleNeck (length (x.1 j))) (g.neckField x (w.fld x χ) j true) c →
        ∀ y : PlaneCoord, valid (x.1 j) (y 1) →
          ‖g.neckField x (w.fld x χ) j true y - c‖ ≤
            (Ce * ρ) * Real.exp (-g.D.δ * min (y 1) (6 * length (x.1 j) - y 1)) := by
      intro j hj _ c hc y hy
      obtain ⟨c0, hc0, -, hdec⟩ := (hxe χ).2.2 j
      have hk : pieceOf x j = .bubbleNeck (length (x.1 j)) := if_neg hj
      rw [hk] at hc0
      have e : c = c0 := isConstant_unique (S := length (x.1 j)) (Or.inr rfl) hc hc0
      subst e
      have h1 := hdec true y hy
      have hd : (pieceOf x j).region.distance y = min (y 1) (6 * length (x.1 j) - y 1) := by
        rw [hk]
        change min (y 1 - 0) (6 * length (x.1 j) - y 1) = _
        rw [sub_zero]
      rw [hd] at h1
      refine h1.trans ?_
      calc Ce * Real.exp (-g.D.δ * min (y 1) (6 * length (x.1 j) - y 1)) * ‖χ‖
          ≤ Ce * Real.exp (-g.D.δ * min (y 1) (6 * length (x.1 j) - y 1)) * ρ :=
            mul_le_mul_of_nonneg_left hχ (mul_nonneg hCe.le (Real.exp_pos _).le)
        _ = Ce * ρ * Real.exp (-g.D.δ * min (y 1) (6 * length (x.1 j) - y 1)) := by ring
    obtain ⟨v', r', hS, hr', hcore, hcollar, htip, hnodal, hpinch, hboth⟩ :=
      transport_sourceSq hg hM hM' hxΩ hqΩ hnode hlen (hxs.2.2.1 χ) hA
    obtain ⟨ζ, hfl, hco⟩ := (hqs.1 v' (w.coeff x χ)).2 ⟨r', hS⟩
    have hζ : ‖ζ‖ ^ 2 = r' := by
      have h1 := hqs.2.2.1 ζ
      rw [hfl, hco] at h1
      exact sourceSq_unique h1 hS
    have hr'' : r' ≤ C₁ * ρ ^ 2 := by
      refine hr'.trans ?_
      have h2 : ‖χ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hχ 2
      have h3 := mul_le_mul_of_nonneg_left h2 hK10
      have e : C₁ * ρ ^ 2 = K1 * ρ ^ 2 + (g.D.N : ℝ) *
          (2 * (Fintype.card (Fin (Module.finrank ℝ I.V)) : ℝ) *
            (1 + Real.exp (4 * g.D.δ) / g.D.δ) * (Ce * ρ) ^ 2) := by
        rw [hC₁, hK2]; ring
      rw [e]
      exact add_le_add h3 le_rfl
    have hζn : ‖ζ‖ ≤ C * ρ := by
      have h3 : ‖ζ‖ ^ 2 ≤ (C * ρ) ^ 2 := by
        rw [hζ, mul_pow]
        refine hr''.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        calc C₁ = Real.sqrt C₁ ^ 2 := (Real.sq_sqrt hC₁0).symm
          _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (zero_le_one.trans hC1) hρ.le) h3
    refine ⟨ζ, hζn, ⟨hnode, hlen, hco, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hfl]; exact hcore
    · rw [hfl]; exact hcollar
    · rw [hfl]; exact htip
    · rw [hfl]; exact hnodal
    · rw [hfl]; exact hpinch
    · rw [hfl]; exact hboth
  have htr : ∀ n, ∃ ζ : (w.f q).X, ‖ζ‖ ≤ C * ρ ∧
      Moved w (p (ψ (n + N))) (ξ (ψ (n + N))) q ζ := fun n =>
    hmove _ (hp _) _ (hξ _) (fun j => ((hN (n + N) (Nat.le_add_left _ _)) j).1)
      (fun j => ((hN (n + N) (Nat.le_add_left _ _)) j).2)
  choose ζ hζ hmv using htr
  have hpar : ∀ a b : (w.f q).X, w.coeff q a = 0 → w.coeff q b = 0 →
      ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    intro a b ha hb
    have h1 := hqs.2.2.1 a
    rw [ha] at h1
    have h2 := hqs.2.2.1 b
    rw [hb] at h2
    obtain ⟨s, t, hs, ht, e⟩ := sourceSq_parallelogram h1 h2
    have h3 := hqs.2.2.1 (a + b)
    rw [map_add, map_add, ha, hb, add_zero] at h3
    have h4 := hqs.2.2.1 (a - b)
    rw [map_sub, map_sub, ha, hb, sub_zero] at h4
    rw [sourceSq_unique h3 hs, sourceSq_unique h4 ht, e]
  haveI := hw.1 q
  obtain ⟨φ, hφ, η, hη, hweak⟩ := exists_weak_dual_limit (w.coeff q) hpar ζ (C * ρ) hζ
  have hshift : StrictMono fun n => φ n + N := fun a b h => Nat.add_lt_add_right (hφ h) N
  refine ⟨fun n => ψ (φ n + N), hψ.comp hshift, q, hqρ, hlim.comp hshift.tendsto_atTop, η, hη,
    ?_, fun n => ζ (φ n), fun n => hζ _, hweak, fun n => hmv _⟩
  exact (tendsto_clm_of_weak hweak (w.coeff q)).congr fun n => (hmv (φ n)).coeff

/-- Weak convergence on a fibre gives convergence of all smooth point values. -/
theorem tendsto_fld (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hpt : ∀ q : g.D.C p, q.val ∈ g.D.reg → ∃ K, ∀ ξ : (w.f p).X, ‖w.fld p ξ q‖ ≤ K * ‖ξ‖)
    {ζ : ℕ → (w.f p).X} {η : (w.f p).X}
    (h : ∀ l : (w.f p).X →L[ℝ] ℝ, Tendsto (fun n => l (ζ n)) atTop (𝓝 (l η)))
    (q : g.D.C p) (hq : q.val ∈ g.D.reg) :
    Tendsto (fun n => w.fld p (ζ n) q) atTop (𝓝 (w.fld p η q)) := by
  obtain ⟨K, hK⟩ := hpt q hq
  set L : (w.f p).X →L[ℝ] I.V :=
    LinearMap.mkContinuous ((LinearMap.proj q).comp (w.fld p)) K hK with hL
  exact tendsto_clm_of_weak h L

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
