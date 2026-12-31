import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Smooth

/-!
Pointwise convergence of transported solutions on every kind of point:
compact disks, necks, pinching necks and nodes (Pardon arXiv:1309.2370v6,
B.10.4, B.11).
-/

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

variable {I : Context} {g : G I} {w : W g}

local instance vfinConv (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

/-! ### Angles and collar lengths -/

theorem abs_sub_round_le_arg (t : ℝ) :
    |t - round t| ≤ |Complex.arg (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))| := by
  set u : ℝ := t - round t with hu
  have hu1 : |u| ≤ 1/2 := abs_sub_round t
  have e : Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
    have : (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
        = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I
          + (round t : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hu]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e]
  have hπ := Real.pi_pos
  have h2π := Real.two_le_pi
  obtain ⟨hl, hr⟩ := abs_le.1 hu1
  rcases eq_or_lt_of_le hl with h | h
  · have h' : ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by
      rw [← h]; push_cast; ring
    rw [h', Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one, Complex.arg_neg_one,
      abs_of_pos hπ]
    exact hu1.trans (by linarith)
  · rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    · exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    · constructor
      · nlinarith [mul_pos hπ (show (0:ℝ) < u + 1/2 by linarith)]
      · nlinarith [mul_le_mul_of_nonneg_left hr hπ.le]

theorem tendsto_sub_round {t : ℕ → ℝ}
    (h : Tendsto (fun n => Complex.exp (((2 * Real.pi * t n : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 1)) :
    Tendsto (fun n => t n - round (t n)) atTop (𝓝 0) := by
  have h1 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h
  rw [Complex.arg_one] at h1
  refine squeeze_zero_norm (a := fun n =>
    |Complex.arg (Complex.exp (((2 * Real.pi * t n : ℝ) : ℂ) * Complex.I))|)
    (fun n => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact abs_sub_round_le_arg (t n)
  · have h2 := h1.abs
    rw [abs_zero] at h2
    exact h2

theorem exp_twist {a : ℂ} (ha : a ≠ 0) :
    Complex.exp (((2 * Real.pi * twist a : ℝ) : ℂ) * Complex.I) = (‖a‖ : ℂ) / a := by
  have h2 : 2 * Real.pi * twist a = -Complex.arg a := by
    unfold twist
    exact mul_div_cancel₀ _ (by positivity)
  have e : (((2 * Real.pi * twist a : ℝ) : ℂ) * Complex.I)
      = -((Complex.arg a : ℂ) * Complex.I) := by
    rw [h2]; push_cast; ring
  rw [e, Complex.exp_neg, eq_div_iff ha, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _),
    Complex.norm_eq_abs, mul_comm]
  exact (Complex.abs_mul_exp_arg_mul_I a).symm

theorem tendsto_twist {a : ℕ → ℂ} {a0 : ℂ} (h0 : a0 ≠ 0) (h : Tendsto a atTop (𝓝 a0)) :
    Tendsto (fun n => twist (a n) - twist a0 - round (twist (a n) - twist a0))
      atTop (𝓝 0) := by
  refine tendsto_sub_round ?_
  have hne : ∀ᶠ n in atTop, a n ≠ 0 := h.eventually_ne h0
  have hq : (‖a0‖ : ℂ) / a0 ≠ 0 := div_ne_zero (by simpa using h0) h0
  have h1 : Tendsto (fun n => (‖a n‖ : ℂ) / a n / ((‖a0‖ : ℂ) / a0)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n => (‖a n‖ : ℂ) / a n) atTop (𝓝 ((‖a0‖ : ℂ) / a0)) :=
      ((Complex.continuous_ofReal.tendsto _).comp h.norm).div h h0
    have := h2.div_const ((‖a0‖ : ℂ) / a0)
    rwa [div_self hq] at this
  refine h1.congr' (hne.mono fun n hn => ?_)
  rw [← exp_twist hn, ← exp_twist h0, ← Complex.exp_sub]
  congr 1
  push_cast; ring

theorem continuousAt_length {a : ℂ} (ha : a ≠ 0) : ContinuousAt length a :=
  ((continuous_norm.continuousAt.log (norm_ne_zero_iff.2 ha)).neg).div_const _

theorem eventually_le_length {a : ℕ → ℂ} (h : Tendsto a atTop (𝓝 0)) (M : ℝ) :
    ∀ᶠ n in atTop, a n ≠ 0 → M ≤ length (a n) := by
  have h' : ∀ᶠ n in atTop, ‖a n‖ < Real.exp (-(6 * M)) :=
    (tendsto_zero_iff_norm_tendsto_zero.1 h).eventually_lt_const (Real.exp_pos _)
  refine h'.mono fun n hn h0 => ?_
  have := Real.log_lt_log (norm_pos_iff.2 h0) hn
  rw [Real.log_exp] at this
  unfold length; linarith

/-! ### Sequences of solutions with uniform bounds -/

/-- The uniform bounds of one base point. -/
def Est (g : G I) (w : W g) (C : ℝ) (p : g.D.P) : Prop := ∀ ξ : (w.f p).X,
  ‖w.coeff p ξ‖ ≤ C * ‖ξ‖ ∧
  (∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
    ‖iteratedFDeriv ℝ l (g.coreField p (w.fld p ξ) i) z‖ ≤ C * ‖ξ‖) ∧
  ∀ j, ∃ c, (pieceOf p j).IsConstant (g.neckField p (w.fld p ξ) j true) c ∧
    ‖c‖ ≤ C * ‖ξ‖ ∧ ∀ b (y : PlaneCoord), valid (p.1 j) (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (fun z => g.neckField p (w.fld p ξ) j b z - c) y‖ ≤
        C * Real.exp (-g.D.δ * (pieceOf p j).region.distance y) * ‖ξ‖

theorem Est.zero (hg : g.Good) {C : ℝ} {p : g.D.P} (h : Est g w C p) :
    ∀ ξ : (w.f p).X,
    ‖w.coeff p ξ‖ ≤ C * ‖ξ‖ ∧
    (∀ i z, z ∈ disk 1 → ‖g.coreField p (w.fld p ξ) i z‖ ≤ C * ‖ξ‖) ∧
    ∀ j, ∃ c, (pieceOf p j).IsConstant (g.neckField p (w.fld p ξ) j true) c ∧
      ‖c‖ ≤ C * ‖ξ‖ ∧
      ∀ b (y : PlaneCoord), valid (p.1 j) (y 1) →
        ‖g.neckField p (w.fld p ξ) j b y - c‖ ≤
          C * Real.exp (-g.D.δ * (pieceOf p j).region.distance y) * ‖ξ‖ := by
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  intro ξ
  obtain ⟨h1, h2, h3⟩ := h ξ
  refine ⟨h1, fun i z hz => ?_, fun j => ?_⟩
  · have := h2 i z hz 0 (by omega)
    rwa [norm_iteratedFDeriv_zero] at this
  · obtain ⟨c, hc, hcn, hdec⟩ := h3 j
    refine ⟨c, hc, hcn, fun b y hy => ?_⟩
    have := hdec b y hy 0 (by omega)
    rwa [norm_iteratedFDeriv_zero] at this

structure BaseOK (g : G I) (w : W g) (C : ℝ) (p : g.D.P) : Prop where
  mem : p ∈ g.D.Ω
  spaces : w.SpacesAt p
  est : Est g w C p

theorem BaseOK.node_const {C : ℝ} {p : g.D.P} (h : BaseOK g w C p) (ξ : (w.f p).X)
    {j : Fin g.D.N} (ha : p.1 j = 0) :
    PieceKind.bubbleEnd.IsConstant (g.neckField p (w.fld p ξ) j true)
      (g.nodeFrame j (w.fld p ξ (g.c.pair p j 0))) := by
  obtain ⟨-, a, b, -, hb, -⟩ := h.spaces.2.2.1 ξ
  have := hb j
  unfold CylSq at this
  dsimp only at this
  rw [if_pos ha] at this
  obtain ⟨x, y, hx, -⟩ := this
  simpa using hx.2.2.1

theorem BaseOK.node_data {C : ℝ} {p : g.D.P} (h : BaseOK g w C p) (ξ : (w.f p).X)
    {j : Fin g.D.N} (ha : p.1 j = 0) :
    ‖g.nodeFrame j (w.fld p ξ (g.c.pair p j 0))‖ ≤ C * ‖ξ‖ ∧
      ∀ b (y : PlaneCoord), valid (p.1 j) (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
        ‖iteratedFDeriv ℝ l (fun z => g.neckField p (w.fld p ξ) j b z
          - g.nodeFrame j (w.fld p ξ (g.c.pair p j 0))) y‖ ≤
          C * Real.exp (-g.D.δ * (y 1 - 0)) * ‖ξ‖ := by
  obtain ⟨c, hc, hcn, hdec⟩ := (h.est ξ).2.2 j
  have hpiece : pieceOf p j = .bubbleEnd := if_pos ha
  have hn : (pieceOf p j).IsConstant (g.neckField p (w.fld p ξ) j true)
      (g.nodeFrame j (w.fld p ξ (g.c.pair p j 0))) := by
    rw [hpiece]; exact h.node_const ξ ha
  have e := isConstant_unique (S := length (p.1 j)) (Or.inl hpiece) hc hn
  subst e
  refine ⟨hcn, fun b y hy l hl => ?_⟩
  have := hdec b y hy l hl
  rw [hpiece] at this
  exact this

theorem BaseOK.point_bound_all (hg : g.Good) {C : ℝ} (hC : 0 ≤ C) {p : g.D.P}
    (h : BaseOK g w C p) (c : g.D.C p) :
    ∃ K, ∀ ξ : (w.f p).X, ‖w.fld p ξ c‖ ≤ K * ‖ξ‖ := by
  by_cases hc : c.val ∈ g.D.reg
  · exact point_bound hg h.mem hC (h.est.zero hg) c hc
  · obtain ⟨j, ha, rfl⟩ := ((hg.2.2.1.2 p h.mem).1 c).1 hc
    let L : I.R →L[ℝ] I.V := LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap
    refine ⟨‖L‖ * C, fun ξ => ?_⟩
    have e : w.fld p ξ (g.c.pair p j 0) = L (g.nodeFrame j (w.fld p ξ (g.c.pair p j 0))) := by
      change _ = (g.nodeFrame j).symm (g.nodeFrame j (w.fld p ξ (g.c.pair p j 0)))
      rw [LinearEquiv.symm_apply_apply]
    rw [e, mul_assoc]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h.node_data ξ ha).1 (norm_nonneg _))

/-- A solution of the equation, in the form used for limits. -/
structure Sol (w : W g) (p : g.D.P) (ξ : (w.f p).X) : Prop where
  src : ∀ c, (⟨g.u p c, w.fld p ξ c⟩ : I.TX) ∈ g.tube.source
  read : (w.read p ξ).val.val = w.tuple p ξ

/-- Bounded solutions over converging base points, with weakly converging transports. -/
structure Data (w : W g) (C R : ℝ) where
  q : g.D.P
  p : ℕ → g.D.P
  ξ : ∀ n, (w.f (p n)).X
  η : (w.f q).X
  ζ : ℕ → (w.f q).X
  C0 : 0 ≤ C
  baseq : BaseOK g w C q
  base : ∀ n, BaseOK g w C (p n)
  lim : Tendsto p atTop (𝓝 q)
  ξR : ∀ n, ‖ξ n‖ ≤ R
  ζR : ∀ n, ‖ζ n‖ ≤ R
  weak : ∀ l : (w.f q).X →L[ℝ] ℝ, Tendsto (fun n => l (ζ n)) atTop (𝓝 (l η))
  moved : ∀ n, Moved w (p n) (ξ n) q (ζ n)
  sol : ∀ n, Sol w (p n) (ξ n)
  solq : ∀ c : g.D.C q, (⟨g.u q c, w.fld q η c⟩ : I.TX) ∈ g.tube.source

/-- Passing to a subsequence. -/
def Data.sub {C R : ℝ} (d : Data w C R) (φ : ℕ → ℕ) (hφ : StrictMono φ) : Data w C R where
  q := d.q
  p n := d.p (φ n)
  ξ n := d.ξ (φ n)
  η := d.η
  ζ n := d.ζ (φ n)
  C0 := d.C0
  baseq := d.baseq
  base n := d.base (φ n)
  lim := d.lim.comp hφ.tendsto_atTop
  ξR n := d.ξR (φ n)
  ζR n := d.ζR (φ n)
  weak l := (d.weak l).comp hφ.tendsto_atTop
  moved n := d.moved (φ n)
  sol n := d.sol (φ n)
  solq := d.solq

theorem Data.tendsto_fld_all (hg : g.Good) {C R : ℝ} (d : Data w C R) (c : g.D.C d.q) :
    Tendsto (fun n => w.fld d.q (d.ζ n) c) atTop (𝓝 (w.fld d.q d.η c)) := by
  obtain ⟨K, hK⟩ := d.baseq.point_bound_all hg d.C0 c
  exact tendsto_clm_of_weak d.weak
    (LinearMap.mkContinuous ((LinearMap.proj c).comp (w.fld d.q)) K hK)

theorem Data.tendsto_neck_zeta (hg : g.Good) {C R : ℝ} (d : Data w C R) (j : Fin g.D.N)
    (b : Bool) (y : PlaneCoord) :
    Tendsto (fun n => g.neckField d.q (w.fld d.q (d.ζ n)) j b y) atTop
      (𝓝 (g.neckField d.q (w.fld d.q d.η) j b y)) := by
  let L : I.V →L[ℝ] I.R := LinearMap.toContinuousLinearMap
    ((g.nodeFrame j).toLinearMap.comp
      (g.tube.pt (g.u d.q (g.c.endPt d.q j b y)) (g.node j)).toLinearMap)
  exact (L.continuous.tendsto _).comp (d.tendsto_fld_all hg (g.c.endPt d.q j b y))

theorem Data.tendsto_core_zeta (hg : g.Good) {C R : ℝ} (d : Data w C R) (i : Fin g.c.m)
    (z : PlaneCoord) :
    Tendsto (fun n => g.coreField d.q (w.fld d.q (d.ζ n)) i z) atTop
      (𝓝 (g.coreField d.q (w.fld d.q d.η) i z)) := by
  let L : I.V →L[ℝ] I.R := LinearMap.toContinuousLinearMap (g.frame i z).toLinearMap
  exact (L.continuous.tendsto _).comp (d.tendsto_fld_all hg (g.c.pos d.q i z))

/-- The bounds on second derivatives of the fields of one term. -/
theorem Data.bounded (hg : g.Good) {C R : ℝ} (d : Data w C R) (n : ℕ) :
    (∀ i, Bounded2 (g.coreField (d.p n) (w.fld (d.p n) (d.ξ n)) i) (disk 1) (C * R)) ∧
      ∀ j b, Bounded2 (g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b)
        {y | valid ((d.p n).1 j) (y 1)} (C * R) := by
  have h := bounded_fields hg (d.base n).mem d.C0 (d.sol n).src (d.sol n).read
    ((d.base n).est (d.ξ n)).2.1 ((d.base n).est (d.ξ n)).2.2
  have hM : C * ‖d.ξ n‖ ≤ C * R := mul_le_mul_of_nonneg_left (d.ξR n) d.C0
  exact ⟨fun i => (h.1 i).mono subset_rfl hM, fun j b => (h.2 j b).mono subset_rfl hM⟩

theorem Data.four_lt_length (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N}
    (ha : p.1 j ≠ 0) : 4 < length (p.1 j) :=
  ((hg.2.2.1.2 p hp).2.2 j).1 ha

theorem Data.tendsto_coord {C R : ℝ} (d : Data w C R) (j : Fin g.D.N) :
    Tendsto (fun n => (d.p n).1 j) atTop (𝓝 (d.q.1 j)) :=
  (((continuous_apply j).comp continuous_fst).tendsto d.q).comp d.lim

/-- Neck fields of the solutions converge at every point of the near half. -/
theorem Data.neck_tendsto (hg : g.Good) {C R : ℝ} (d : Data w C R) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (h0 : 0 ≤ y 1) (h1 : d.q.1 j ≠ 0 → y 1 ≤ 3 * length (d.q.1 j) + 1/2) :
    Tendsto (fun n => g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b y) atTop
      (𝓝 (g.neckField d.q (w.fld d.q d.η) j b y)) := by
  suffices h : Tendsto (fun n => g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b y
      - g.neckField d.q (w.fld d.q (d.ζ n)) j b y) atTop (𝓝 0) by
    have := h.add (d.tendsto_neck_zeta hg j b y)
    simpa using this
  have hlen : d.q.1 j ≠ 0 → 4 < length (d.q.1 j) :=
    fun ha => Data.four_lt_length hg d.baseq.mem ha
  have hvalid : valid (d.q.1 j) (y 1) := by
    refine ⟨h0, ?_⟩
    by_cases ha : d.q.1 j = 0
    · exact Or.inl ha
    · exact Or.inr (by linarith [h1 ha, hlen ha])
  have hyw : y ∈ wide (d.q.1 j) := valid_mem_wide hvalid
  have hpj := d.tendsto_coord j
  by_cases hlt : y 1 < 1
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [(d.moved n).collar j b y hyw hlt, sub_self]
  rw [not_lt] at hlt
  by_cases ha : d.q.1 j = 0
  · have hpj0 : Tendsto (fun n => (d.p n).1 j) atTop (𝓝 0) := by rwa [ha] at hpj
    have hev := eventually_le_length hpj0 ((y 1 + 1) / 3)
    refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
    dsimp only
    by_cases hp : (d.p n).1 j = 0
    · rw [(d.moved n).nodal j hp b y hyw, sub_self]
    · have := hn hp
      rw [(d.moved n).pinch j hp ha b y hyw (by linarith), sub_self]
  have hne : ∀ᶠ n in atTop, (d.p n).1 j ≠ 0 := hpj.eventually_ne ha
  have hL : Tendsto (fun n => length ((d.p n).1 j)) atTop (𝓝 (length (d.q.1 j))) :=
    (continuousAt_length ha).tendsto.comp hpj
  have hlq := hlen ha
  have hy1 := h1 ha
  cases b
  swap
  · have hprof : prof g.cut.b (3 * length (d.q.1 j) + 2) y = 1 :=
      g.cut.left _ (by linarith)
    refine tendsto_const_nhds.congr' (hne.mono fun n hn => ?_)
    dsimp only
    rw [(d.moved n).both j hn ha y hyw, hprof]
    simp
  -- the far side is read through the seam
  have hy' : seam (d.q.1 j) y ∈ wide (d.q.1 j) := seam_mem_wide ha hyw
  set y' : PlaneCoord := !₂[twist (d.q.1 j) - y 0, 6 * length (d.q.1 j) - y 1] with hy'def
  have hseam : seam (d.q.1 j) y = y' := rfl
  rw [hseam] at hy'
  set tw : ℕ → ℝ := fun n => twist ((d.p n).1 j) - twist (d.q.1 j) with htw
  set z' : ℕ → PlaneCoord := fun n =>
    !₂[twist ((d.p n).1 j) - y 0 - round (tw n), 6 * length ((d.p n).1 j) - y 1] with hz'def
  have hz' : Tendsto z' atTop (𝓝 y') := by
    have h2 : Tendsto (fun n => y' + (tw n - round (tw n)) • planeDir 0
        + (6 * (length ((d.p n).1 j) - length (d.q.1 j))) • planeDir 1) atTop
        (𝓝 (y' + (0:ℝ) • planeDir 0 + (6 * (length (d.q.1 j) - length (d.q.1 j))) • planeDir 1)) :=
      (tendsto_const_nhds.add ((tendsto_twist ha hpj).smul_const _)).add
        (((hL.sub_const _).const_mul 6).smul_const _)
    have e : y' + (0:ℝ) • planeDir 0 + (6 * (length (d.q.1 j) - length (d.q.1 j))) • planeDir 1
        = y' := by simp
    rw [e] at h2
    refine h2.congr fun n => ?_
    refine plane_ext ?_ ?_
    · simp [hz'def, hy'def, planeDir, htw]; ring
    · simp [hz'def, hy'def, planeDir, htw]; ring
  have hsmall : ∀ᶠ n in atTop, (d.p n).1 j ≠ 0 ∧ y 1 ≤ 6 * length ((d.p n).1 j) ∧
      6 * (length (d.q.1 j) - length ((d.p n).1 j)) ≤ y 1 := by
    have h2 := (Metric.tendsto_nhds.1 hL) (1/12) (by norm_num)
    filter_upwards [hne, h2] with n hn hn2
    rw [Real.dist_eq, abs_lt] at hn2
    refine ⟨hn, by linarith [hn2.1], by linarith [hn2.1]⟩
  have hvalz : ∀ᶠ n in atTop, valid ((d.p n).1 j) (z' n 1) ∧ valid ((d.p n).1 j) (y' 1) := by
    filter_upwards [hsmall] with n hn
    have e1 : z' n 1 = 6 * length ((d.p n).1 j) - y 1 := by simp [hz'def]
    have e2 : y' 1 = 6 * length (d.q.1 j) - y 1 := by simp [hy'def]
    rw [e1, e2]
    exact ⟨⟨by linarith [hn.2.1], Or.inr (by linarith)⟩,
      ⟨by linarith, Or.inr (by linarith [hn.2.2])⟩⟩
  have hdiff : Tendsto (fun n => g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true (z' n)
      - g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true y') atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => C * R * ‖z' n - y'‖) ?_ ?_
    · filter_upwards [hvalz] with n hn
      exact ((d.bounded hg n).2 j true).lipschitz (convex_valid _) hn.1 hn.2
    · have := (tendsto_iff_norm_sub_tendsto_zero.1 hz').const_mul (C * R)
      simpa using this
  refine squeeze_zero_norm' (a := fun n =>
    ‖g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true (z' n)
      - g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true y'‖) ?_
    (by simpa using hdiff.norm)
  filter_upwards [hsmall, hvalz] with n hn hv
  have hyp : y ∈ wide ((d.p n).1 j) := valid_mem_wide ⟨h0, Or.inr hn.2.1⟩
  have hfz : g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true (seam ((d.p n).1 j) y)
      = g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true (z' n) := by
    refine shift_int (a := (d.p n).1 j)
      (fun x hx => neckField_periodic hg (d.base n).mem _ j true hx)
      (valid_mem_wide hv.1) ?_ (round (tw n)) ?_
    · simp [hz'def, seam, plane]
    · simp [hz'def, seam, plane]
  have hsum : y' + !₂[twist ((d.p n).1 j) - twist (d.q.1 j),
      6 * (length ((d.p n).1 j) - length (d.q.1 j))] = seam ((d.p n).1 j) y := by
    refine plane_ext ?_ ?_
    · simp [hy'def, seam, plane] <;> ring
    · simp [hy'def, seam, plane] <;> ring
  have hq : g.neckField d.q (w.fld d.q (d.ζ n)) j false y
      = g.neckField d.q (w.fld d.q (d.ζ n)) j true y' := by
    rw [← hseam]
    exact neckField_seam hg d.baseq.mem _ j ha hyw
  have hp : g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j false y
      = g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true (z' n) := by
    rw [neckField_seam hg (d.base n).mem _ j hn.1 hyp, hfz]
  have hpy' : g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true
      (y' + !₂[twist ((d.p n).1 j) - twist (d.q.1 j),
        6 * (length ((d.p n).1 j) - length (d.q.1 j))])
      = g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true (z' n) := by
    rw [hsum, hfz]
  rw [hp, hq, (d.moved n).both j hn.1 ha y' hy', hpy']
  set χ : ℝ := prof g.cut.b (3 * length (d.q.1 j) + 2) y' with hχ
  have hχ01 : χ ∈ Set.Icc (0:ℝ) 1 := g.cut.range _
  set A := g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true (z' n)
  set B := g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true y'
  have e : A - (χ • B + (1 - χ) • A) = χ • (A - B) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [e, norm_smul, Real.norm_of_nonneg hχ01.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hχ01.2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
