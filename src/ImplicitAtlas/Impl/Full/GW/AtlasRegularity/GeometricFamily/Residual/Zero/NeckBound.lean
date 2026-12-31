import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck

/-!
Estimate of the neck part of the residual of the preglued map (Pardon, Lemma B.6.1).
With `ε = exp (-S)` and `z = y - (0,S)` the Cauchy-Riemann expression of the flattened branch
is a smooth function of `(ε,z)` vanishing at `ε = 0`; so all its derivatives are `O(ε)` on the
two cut-off windows, and it vanishes away from them.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckBound

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Analytic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z := paramTopology (FinFam I.data (I.B \ I.A))

variable {I : Context} {g : G I} {w : W g}

/-- The branch flattened at length `S`, in the shifted coordinate `z = y - (0,S)`, with
`ε = exp (-S)` as a free parameter. -/
def vb (g : G I) (j : Fin g.D.N) (b : Bool) (q : ℝ × PlaneCoord) : I.V :=
  g.blend.χ (-(q.2 1)) • branch g j b ((q.1 : ℂ) * disc q.2)

def dom (g : G I) (j : Fin g.D.N) (b : Bool) : Set (ℝ × PlaneCoord) :=
  {q | ‖(q.1 : ℂ) * disc q.2‖ < 1 ∧ vb g j b q ∈ expDom g (g.node j)}

def Qb (g : G I) (j : Fin g.D.N) (b : Bool) (a : Fin 2) (i : Fin (Module.finrank ℝ I.V))
    (q : ℝ × PlaneCoord) : ℝ :=
  nform g j (cst a) i (vb g j b q, fderiv ℝ (vb g j b) q (0, planeDir a),
    fderiv ℝ (vb g j b) q (0, planeDir (1 - a)))

theorem inner_open : IsOpen {q : ℝ × PlaneCoord | ‖(q.1 : ℂ) * disc q.2‖ < 1} := by
  have h : Continuous (fun q : ℝ × PlaneCoord => (q.1 : ℂ) * disc q.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul (disc_smooth.continuous.comp continuous_snd)
  exact isOpen_lt h.norm continuous_const

theorem vb_smooth_at (hg : g.Good) (j : Fin g.D.N) (b : Bool) {q : ℝ × PlaneCoord}
    (hq : ‖(q.1 : ℂ) * disc q.2‖ < 1) : ContDiffAt ℝ ∞ (vb g j b) q := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × PlaneCoord => g.blend.χ (-(q.2 1))) :=
    g.blend.smooth.comp
      ((EuclideanSpace.proj (1:Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp contDiff_snd).neg
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × PlaneCoord => (q.1 : ℂ) * disc q.2) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (disc_smooth.comp contDiff_snd)
  have h3 : ContDiffAt ℝ ∞ (fun x : ℝ × PlaneCoord => branch g j b ((x.1 : ℂ) * disc x.2)) q :=
    ContDiffAt.comp (g := branch g j b) (f := fun x : ℝ × PlaneCoord => (x.1 : ℂ) * disc x.2) q
      (branch_smooth hg j b hq) h2.contDiffAt
  exact h1.contDiffAt.smul h3

theorem dom_open (hg : g.Good) (j : Fin g.D.N) (b : Bool) : IsOpen (dom g j b) := by
  have hc : ContinuousOn (vb g j b) {q | ‖(q.1 : ℂ) * disc q.2‖ < 1} :=
    fun q hq => (vb_smooth_at hg j b hq).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage inner_open (expDom_open hg (g.node j))

theorem Qb_smooth (hg : g.Good) (j : Fin g.D.N) (b : Bool) (a : Fin 2)
    (i : Fin (Module.finrank ℝ I.V)) : ContDiffOn ℝ ∞ (Qb g j b a i) (dom g j b) := by
  have hv : ContDiffOn ℝ ∞ (vb g j b) (dom g j b) := fun q hq =>
    (vb_smooth_at hg j b hq.1).contDiffWithinAt
  have hd : ∀ c : ℝ × PlaneCoord,
      ContDiffOn ℝ ∞ (fun q => fderiv ℝ (vb g j b) q c) (dom g j b) := by
    intro c
    refine ((hv.fderivWithin (dom_open hg j b).uniqueDiffOn (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := c))).congr fun q hq => ?_
    rw [fderivWithin_of_isOpen (dom_open hg j b) hq]
  exact (nform_smooth hg j (cst a) i).comp (hv.prod ((hd _).prod (hd _)))
    (fun q hq => ⟨hq.2, mem_univ _⟩)

theorem fderiv_slice (hg : g.Good) (j : Fin g.D.N) (b : Bool) {ε : ℝ} {z : PlaneCoord}
    (h : ‖(ε : ℂ) * disc z‖ < 1) (e : PlaneCoord) :
    fderiv ℝ (fun z => vb g j b (ε, z)) z e = fderiv ℝ (vb g j b) (ε, z) (0, e) := by
  have hd : DifferentiableAt ℝ (vb g j b) (ε, z) :=
    (vb_smooth_at hg j b (q := (ε, z)) h).differentiableAt (by exact_mod_cast le_top)
  have hinr : HasFDerivAt (fun z : PlaneCoord => (ε, z))
      ((0 : PlaneCoord →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ PlaneCoord)) z :=
    (hasFDerivAt_const ε z).prod (hasFDerivAt_id z)
  have hc : HasFDerivAt (fun z => vb g j b (ε, z))
      ((fderiv ℝ (vb g j b) (ε, z)).comp
        ((0 : PlaneCoord →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ PlaneCoord))) z :=
    HasFDerivAt.comp (g := vb g j b) (f := fun z : PlaneCoord => (ε, z)) z hd.hasFDerivAt hinr
  rw [hc.fderiv]
  rfl

theorem Rop_slice (hg : g.Good) (j : Fin g.D.N) (b : Bool) (a : Fin 2)
    (i : Fin (Module.finrank ℝ I.V)) {ε : ℝ} {z : PlaneCoord} (h : ‖(ε : ℂ) * disc z‖ < 1) :
    Rop g j (cst a) i a (fun z => vb g j b (ε, z)) z = Qb g j b a i (ε, z) := by
  unfold Rop Qb
  rw [fderiv_slice hg j b h, fderiv_slice hg j b h]

theorem Rop_shift (j : Fin g.D.N) (c : ℝ) (i : Fin (Module.finrank ℝ I.V)) (a : Fin 2)
    (V : PlaneCoord → I.V) (d y : PlaneCoord) :
    Rop g j c i a (fun x => V (x - d)) y = Rop g j c i a V (y - d) := by
  have h : fderiv ℝ (fun x => V (x - d)) y = fderiv ℝ V (y - d) := by
    simp only [sub_eq_add_neg]
    exact fderiv_comp_add_right (-d)
  unfold Rop
  rw [h]

theorem disc_shift (S : ℝ) (y : PlaneCoord) :
    ((Real.exp (-S) : ℝ) : ℂ) * disc (y - plane S 0) = disc y := by
  have h1 : (y - plane S 0) 1 = y 1 - S := by simp
  have h0 : (y - plane S 0) 0 = y 0 := by simp
  rw [disc_eq_exp, disc_eq_exp, h1, h0, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem Wb_eq_vb (g : G I) (j : Fin g.D.N) (S : ℝ) (b : Bool) :
    Wb g j S b = fun y => vb g j b (Real.exp (-S), y - plane S 0) := by
  funext y
  have h1 : (y - plane S 0) 1 = y 1 - S := by simp
  unfold Wb vb
  dsimp only
  rw [disc_shift, h1, neg_sub]

theorem Rop_window (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    (b : Bool) (a : Fin 2) (i : Fin (Module.finrank ℝ I.V)) {y : PlaneCoord} (h0 : 0 < y 1)
    (h5 : y 1 < 5 * length (p.1 j)) :
    Rop g j (cst a) i a (Wb g j (length (p.1 j)) b) y =
        Qb g j b a i (Real.exp (-length (p.1 j)), y - plane (length (p.1 j)) 0) ∧
      (Real.exp (-length (p.1 j)), y - plane (length (p.1 j)) 0) ∈ dom g j b := by
  have hlt : ‖((Real.exp (-length (p.1 j)) : ℝ) : ℂ) * disc (y - plane (length (p.1 j)) 0)‖
      < 1 := by
    rw [disc_shift, norm_disc]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨?_, hlt, ?_⟩
  · rw [Wb_eq_vb]
    exact (Rop_shift j (cst a) i a (fun z => vb g j b (Real.exp (-length (p.1 j)), z))
      (plane (length (p.1 j)) 0) y).trans (Rop_slice hg j b a i hlt)
  · have h := (window hg hp ha b h0 h5).2
    rw [Wb_eq_vb] at h
    exact h

/-! ### Smallness in `ε` -/

theorem vb_zero (hg : g.Good) (j : Fin g.D.N) (b : Bool) (z : PlaneCoord) :
    vb g j b (0, z) = 0 := by
  unfold vb
  dsimp only
  rw [Complex.ofReal_zero, zero_mul, branch_zero hg, smul_zero]

theorem vb_period (g : G I) (j : Fin g.D.N) (b : Bool) (ε : ℝ) (z : PlaneCoord) (n : ℤ) :
    vb g j b (ε, z - (n:ℝ) • planeDir 0) = vb g j b (ε, z) := by
  have h1 : (z - (n:ℝ) • planeDir 0) 1 = z 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have h2 : disc (z - (n:ℝ) • planeDir 0) = disc z := by
    rw [sub_eq_add_neg, ← neg_smul, ← Int.cast_neg, disc_add_int]
  unfold vb
  dsimp only
  rw [h1, h2]

theorem Qb_period (g : G I) (j : Fin g.D.N) (b : Bool) (a : Fin 2)
    (i : Fin (Module.finrank ℝ I.V)) (ε : ℝ) (n : ℤ) (x : PlaneCoord) :
    Qb g j b a i (ε, x - (n:ℝ) • planeDir 0) = Qb g j b a i (ε, x) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ × PlaneCoord, c = (0, -((n:ℝ) • planeDir 0)) := ⟨_, rfl⟩
  have hv : (fun q => vb g j b (q + c)) = vb g j b := by
    funext q
    have e : q + c = (q.1, q.2 - (n:ℝ) • planeDir 0) := by
      rw [hc]
      exact Prod.ext (add_zero _) (sub_eq_add_neg _ _).symm
    rw [e, vb_period]
  have hd : fderiv ℝ (vb g j b) ((ε, x) + c) = fderiv ℝ (vb g j b) (ε, x) := by
    rw [← fderiv_comp_add_right c, hv]
  have hx : ((ε, x - (n:ℝ) • planeDir 0) : ℝ × PlaneCoord) = (ε, x) + c := by
    rw [hc]
    exact Prod.ext (add_zero _).symm (sub_eq_add_neg _ _)
  have hval : vb g j b ((ε, x) + c) = vb g j b (ε, x) := congrFun hv (ε, x)
  unfold Qb
  rw [hx, hd, hval]

theorem Qb_small (hg : g.Good) (j : Fin g.D.N) (b : Bool) (a : Fin 2)
    (i : Fin (Module.finrank ℝ I.V)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝 (0:ℝ), ∀ z : PlaneCoord, z 1 ∈ Icc (-1:ℝ) 0 →
      ∀ w : List (Fin 2), w.length ≤ k →
        |dirDerivWord w (fun x => Qb g j b a i (ε, x)) z| ≤ C * ‖ε‖ := by
  have hlt : ∀ z : PlaneCoord, ‖((0:ℝ):ℂ) * disc z‖ < 1 := by
    intro z
    simp
  have h0 : ∀ z : PlaneCoord, ((0:ℝ), z) ∈ dom g j b := by
    intro z
    refine ⟨hlt z, ?_⟩
    rw [vb_zero hg]
    exact zero_dom hg _
  have hz : ∀ z : PlaneCoord, Qb g j b a i (0, z) = 0 := by
    intro z
    rw [← Rop_slice hg j b a i (hlt z)]
    have e : (fun z => vb g j b (0, z)) = fun _ => (0 : I.V) := funext fun z => vb_zero hg j b z
    rw [e]
    unfold Rop
    rw [fderiv_const_apply]
    exact nform_zero g j (cst a) i 0
  obtain ⟨C, hC, h⟩ := smallness (P := ℝ) (dom_open hg j b) (Qb_smooth hg j b a i)
    (K := Metric.closedBall (0:PlaneCoord) 2) (isCompact_closedBall _ _) isOpen_univ
    (subset_univ _) (fun z _ => h0 z) (fun z _ => hz z) k
  refine ⟨C, hC, h.mono fun ε hε z hz1 w hw => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊z 0⌋ := ⟨_, rfl⟩
  have hmem : z - (n:ℝ) • planeDir 0 ∈ Metric.closedBall (0:PlaneCoord) 2 := by
    rw [mem_closedBall_zero_iff]
    have h0' : (z - (n:ℝ) • planeDir 0) 0 = Int.fract (z 0) := by
      have e : (z - (n:ℝ) • planeDir 0) 0 = z 0 - (n:ℝ) := by
        simp [planeDir, EuclideanSpace.single_apply]
      rw [e, hn]
      rfl
    have h1' : (z - (n:ℝ) • planeDir 0) 1 = z 1 := by
      simp [planeDir, EuclideanSpace.single_apply]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0', h1', Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)]
    have f0 := Int.fract_nonneg (z 0)
    have f1 := Int.fract_lt_one (z 0)
    obtain ⟨a1, a2⟩ := hz1
    nlinarith
  have hper : ∀ x, Qb g j b a i (ε, x - (n:ℝ) • planeDir 0) = Qb g j b a i (ε, x) :=
    fun x => Qb_period g j b a i ε n x
  have e : dirDerivWord w (fun x => Qb g j b a i (ε, x)) (z - (n:ℝ) • planeDir 0) =
      dirDerivWord w (fun x => Qb g j b a i (ε, x)) z := by
    have h := congrFun (dirDerivWord_comp_sub ((n:ℝ) • planeDir 0)
      (fun x => Qb g j b a i (ε, x)) w) z
    rw [← h]
    exact congrArg (fun F => dirDerivWord w F z) (funext hper)
  have := hε _ hmem w hw
  rwa [e] at this

/-! ### Reflection of jets -/

theorem dir_neg (h : PlaneCoord → ℝ) :
    ∀ w : List (Fin 2), dirDerivWord w (fun x => -h x) = fun x => -dirDerivWord w h x
  | [] => rfl
  | e :: w => by
    funext x
    change fderiv ℝ (dirDerivWord w fun x => -h x) x (planeDir e) =
      -(fderiv ℝ (dirDerivWord w h) x (planeDir e))
    rw [dir_neg h w, fderiv_neg, ContinuousLinearMap.neg_apply]

theorem fderiv_reflect (F : PlaneCoord → ℝ) (d x e : PlaneCoord) :
    fderiv ℝ (fun x => F (d - x)) x e = -(fderiv ℝ F (d - x) e) := by
  have h1 : (fun x => F (d - x)) = (fun u => F (u + d)) ∘
      (LinearIsometryEquiv.neg ℝ (E := PlaneCoord)).toContinuousLinearEquiv := by
    funext u
    show F (d - u) = F (-u + d)
    rw [neg_add_eq_sub]
  have h2 : fderiv ℝ (fun u => F (u + d)) (-x) = fderiv ℝ F (d - x) := by
    rw [fderiv_comp_add_right d, neg_add_eq_sub]
  rw [h1, ContinuousLinearEquiv.comp_right_fderiv]
  show fderiv ℝ (fun u => F (u + d)) (-x) (-e) = _
  rw [h2, map_neg]

theorem dir_reflect (h : PlaneCoord → ℝ) (d : PlaneCoord) :
    ∀ w : List (Fin 2),
      (dirDerivWord w (fun x => h (d - x)) = fun x => dirDerivWord w h (d - x)) ∨
      (dirDerivWord w (fun x => h (d - x)) = fun x => -dirDerivWord w h (d - x))
  | [] => Or.inl rfl
  | e :: w => by
    rcases dir_reflect h d w with hw | hw
    · right
      funext x
      change fderiv ℝ (dirDerivWord w fun x => h (d - x)) x (planeDir e) =
        -(fderiv ℝ (dirDerivWord w h) (d - x) (planeDir e))
      rw [hw, fderiv_reflect]
    · left
      funext x
      change fderiv ℝ (dirDerivWord w fun x => h (d - x)) x (planeDir e) =
        fderiv ℝ (dirDerivWord w h) (d - x) (planeDir e)
      rw [hw, fderiv_neg, ContinuousLinearMap.neg_apply, fderiv_reflect, neg_neg]

theorem seam_shift (a : ℂ) (y : PlaneCoord) :
    seam a y - plane (length a) 0 = plane (5 * length a) (twist a) - y := by
  ext i
  fin_cases i <;> simp [seam, plane] <;> ring

theorem volume_box (c : ℝ) :
    volume {y : PlaneCoord | y 0 ∈ Ico (0:ℝ) 1 ∧ y 1 ∈ Icc c (c+1)} = 1 := by
  let e : PlaneCoord ≃ᵐ (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.finTwoArrow)
  have hemp : MeasurePreserving e volume (volume.prod volume) := by
    have h1 := EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
    have h2 := MeasureTheory.volume_preserving_finTwoArrow ℝ
    exact h2.comp h1
  have hpre : e ⁻¹' (Ico (0:ℝ) 1 ×ˢ Icc c (c+1)) =
      {y : PlaneCoord | y 0 ∈ Ico (0:ℝ) 1 ∧ y 1 ∈ Icc c (c+1)} := by
    ext y
    exact Iff.rfl
  rw [← hpre, hemp.measure_preimage (measurableSet_Ico.prod measurableSet_Icc).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
  simp

/-! ### The two bubble ends -/

theorem bubble_zero (hg : g.Good) (hw : w.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hr : w.ResidueAt p 0 ((w.f p).F 0)) {j : Fin g.D.N} (ha : p.1 j = 0) (b : Bool) {k : ℕ}
    {x : ℝ} (h : HasPieceNormSq PieceKind.bubbleEnd.region 0 k g.D.δ 0
      (g.neckForm p (w.form p ((w.f p).F 0)) j b) x) : x ≤ 0 := by
  obtain ⟨G, hG, hW⟩ := h
  rw [show frameNormSq (0 : Fin 2 × Fin (Module.finrank ℝ I.V) → ℝ) = 0 by
    simp [frameNormSq]] at hW
  have hz : ∀ y : PlaneCoord, 0 < y 1 → ∀ l : Fin 2 × Fin (Module.finrank ℝ I.V),
      g.neckForm p (w.form p ((w.f p).F 0)) j b y l = 0 := by
    rintro y hy ⟨a, i⟩
    have hflat : ∀ y' : PlaneCoord, 0 < y' 1 →
        g.u p (g.c.endPt p j b y') = g.tube.exp (g.node j) (branch g j b (disc y')) ∧
        branch g j b (disc y') ∈ expDom g (g.node j) := by
      intro y' hy'
      have hvalid : valid (p.1 j) (y' 1) := ⟨hy'.le, Or.inl ha⟩
      have h := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y' hvalid
      have hf : g.flat p j b (y' 1, y' 0) = branch g j b (disc y') := by
        rw [flat_eq_old_left (g := g) (p := p) (j := j) (Or.inl ha),
          old_eq_branch hg j b (by linarith : -1/4 < y' 1)]
      rw [← hf]
      exact ⟨h.1, h.2.1⟩
    have hU : {y' : PlaneCoord | 0 < y' 1} ∈ 𝓝 y :=
      (isOpen_lt continuous_const coord1_cont).mem_nhds hy
    have hV : (fun y' => g.u p (g.c.endPt p j b y')) =ᶠ[𝓝 y]
        fun y' => g.tube.exp (g.node j) (branch g j b (disc y')) :=
      Filter.eventually_of_mem hU (fun y' hy' => (hflat y' hy').1)
    have hVd : DifferentiableAt ℝ (fun y' => branch g j b (disc y')) y :=
      (branch_disc_smooth hg j b hy).differentiableAt (by exact_mod_cast le_top)
    have h := neck_eq (w := w) hg hp hr j b hy (Or.inl ha) hV hVd (hflat y hy).2 a i
    rw [h]
    exact branch_flat hg hw j b hy a i
  have hU := PieceKind.bubbleEnd.region.isOpen_strip
  have h := weighted_le (U := PieceKind.bubbleEnd.region.strip)
    (S := PieceKind.bubbleEnd.region.period) (T := ∅) (M := 0) (E := 0) hU
    (fun h => ae_restrict_period_of_ae_restrict_strip h)
    (fun l => (contDiffOn_const (c := (0:ℝ))).congr fun y hy => hz y hy l) hG hW
    MeasurableSet.empty
    (fun y hy u _ l => by
      have e : classicalJet (g.neckForm p (w.form p ((w.f p).F 0)) j b) u y l = 0 :=
        dirDerivWord_zero_of_eqOn hU (fun x hx => hz x hx l) u y hy
      simp [e])
    (fun y hy => absurd hy.1 (not_mem_empty y)) (by simp)
  simpa using h

/-! ### The long neck -/

theorem neck_long (hg : g.Good) (hw : w.Good) (j : Fin g.D.N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), p.1 j ≠ 0 → w.ResidueAt p 0 ((w.f p).F 0) →
      p ∈ g.D.Ω → ∀ r : ℝ,
        HasPieceNormSq (PieceKind.bubbleNeck (length (p.1 j))).region 0 (g.D.k-1) g.D.δ 0
          (g.neckForm p (w.form p ((w.f p).F 0)) j true) r →
        r ≤ C * Real.exp (-(1 - g.D.δ) * length (p.1 j)) ^ 2 := by
  choose C hC0 hC using fun (b : Bool) (a : Fin 2) (i : Fin (Module.finrank ℝ I.V)) =>
    Qb_small (g := g) hg j b a i (g.D.k-1)
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, M0 = ∑ b, ∑ a, ∑ i, C b a i := ⟨_, rfl⟩
  have hCle : ∀ b a i, C b a i ≤ M0 := by
    intro b a i
    rw [hM0]
    refine le_trans ?_ (Finset.single_le_sum (f := fun b => ∑ a, ∑ i, C b a i)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC0 _ _ _)
      (Finset.mem_univ b))
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ i, C b a i)
      (fun _ _ => Finset.sum_nonneg fun _ _ => hC0 _ _ _) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun i => C b a i) (fun _ _ => hC0 _ _ _) (Finset.mem_univ i)
  have hM00 : 0 ≤ M0 := by
    rw [hM0]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hC0 _ _ _
  have hJ := jetConst_nonneg (Fin 2 × Fin (Module.finrank ℝ I.V)) (g.D.k-1)
  refine ⟨jetConst (Fin 2 × Fin (Module.finrank ℝ I.V)) (g.D.k-1) * M0 ^ 2 * 2,
    mul_nonneg (mul_nonneg hJ (sq_nonneg _)) zero_le_two, ?_⟩
  have ht : Tendsto (fun p : g.D.P => ‖p.1 j‖ ^ (1/6 : ℝ)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun p : g.D.P => ‖p.1 j‖ ^ (1/6 : ℝ)) :=
      (((continuous_apply j).comp continuous_fst).norm).rpow_const
        (fun _ => Or.inr (by norm_num))
    have h0 := hc.tendsto 0
    have e : ‖(0 : g.D.P).1 j‖ ^ (1/6 : ℝ) = 0 := by
      rw [show (0 : g.D.P).1 j = 0 from rfl, norm_zero, Real.zero_rpow (by norm_num)]
    rwa [e] at h0
  have hall : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ b a i, ∀ z : PlaneCoord, z 1 ∈ Icc (-1:ℝ) 0 →
      ∀ w : List (Fin 2), w.length ≤ g.D.k-1 →
        |dirDerivWord w (fun x => Qb g j b a i (ε, x)) z| ≤ C b a i * ‖ε‖ :=
    eventually_all.mpr fun b => eventually_all.mpr fun a => eventually_all.mpr fun i => hC b a i
  filter_upwards [ht.eventually hall] with p hp ha hr hpΩ r h
  have hS4 : 4 < length (p.1 j) := ((hg.2.2.1.2 p hpΩ).2.2 j).1 ha
  have hεp : ‖p.1 j‖ ^ (1/6:ℝ) = Real.exp (-length (p.1 j)) := by
    rw [Real.rpow_def_of_pos (norm_pos_iff.mpr ha)]
    unfold length
    congr 1
    ring
  try dsimp only at hp
  rw [hεp] at hp
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = length (p.1 j) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.exp (-S) := ⟨_, rfl⟩
  rw [← hS] at hp hS4 h ⊢
  rw [← hε] at hp
  have hεpos : 0 < ε := hε ▸ Real.exp_pos _
  obtain ⟨G, hG, hW⟩ := h
  rw [show frameNormSq (0 : Fin 2 × Fin (Module.finrank ℝ I.V) → ℝ) = 0 by
    simp [frameNormSq]] at hW
  obtain ⟨f, hf⟩ : ∃ f : PlaneCoord → Fin 2 × Fin (Module.finrank ℝ I.V) → ℝ,
      f = g.neckForm p (w.form p ((w.f p).F 0)) j true := ⟨_, rfl⟩
  rw [← hf] at hG hW
  have hL : ∀ y : PlaneCoord, 0 < y 1 → y 1 < 5 * S → ∀ l,
      f y l = Rop g j (cst l.1) l.2 l.1 (Wb g j S true) y := by
    intro y h0 h5 l
    rw [hf, hS]
    exact f_left hg hpΩ hr ha l.1 l.2 h0 (hS ▸ h5)
  have hR : ∀ y : PlaneCoord, S < y 1 → y 1 < 6 * S → ∀ l,
      f y l = -Rop g j (cst l.1) l.2 l.1 (Wb g j S false) (seam (p.1 j) y) := by
    intro y h1 h6 l
    rw [hf, hS]
    exact f_right hg hpΩ hr ha l.1 l.2 (hS ▸ h1) (hS ▸ h6)
  have hqL : ∀ (l : Fin 2 × Fin (Module.finrank ℝ I.V)) (y : PlaneCoord), 0 < y 1 →
      y 1 < 5 * S → f y l = Qb g j true l.1 l.2 (ε, y - plane S 0) ∧
        (ε, y - plane S 0) ∈ dom g j true := by
    intro l y h0 h5
    have h := Rop_window hg hpΩ ha true l.1 l.2 h0 (hS ▸ h5)
    rw [← hS, ← hε] at h
    exact ⟨(hL y h0 h5 l).trans h.1, h.2⟩
  obtain ⟨d, hd⟩ : ∃ d : PlaneCoord, d = plane (5 * S) (twist (p.1 j)) := ⟨_, rfl⟩
  have hseam1 : ∀ y : PlaneCoord, seam (p.1 j) y 1 = 6 * S - y 1 := by
    intro y
    rw [seam_apply_one, hS]
  have hqR : ∀ (l : Fin 2 × Fin (Module.finrank ℝ I.V)) (y : PlaneCoord), S < y 1 →
      y 1 < 6 * S → f y l = -Qb g j false l.1 l.2 (ε, d - y) ∧
        (ε, d - y) ∈ dom g j false := by
    intro l y h1 h6
    have h := Rop_window hg hpΩ ha false l.1 l.2 (y := seam (p.1 j) y)
      (by rw [hseam1]; linarith) (by rw [hseam1, ← hS]; linarith)
    have e : seam (p.1 j) y - plane S 0 = d - y := by
      rw [hd, hS]
      exact seam_shift _ _
    rw [← hS, ← hε, e] at h
    exact ⟨(hR y h1 h6 l).trans (congrArg Neg.neg h.1), h.2⟩
  have hfs : ∀ l, ContDiffOn ℝ ∞ (fun y => f y l)
      (PieceKind.bubbleNeck S).region.strip := by
    intro l y hy
    have hy1 : 0 < y 1 := hy.1
    have hy2 : y 1 < 6 * S := hy.2
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_le (y 1) (5 * S) with h5 | h5
    · have hm := (hqL l y hy1 h5).2
      have hsm : ContDiffAt ℝ ∞ (fun y => Qb g j true l.1 l.2 (ε, y - plane S 0)) y :=
        ContDiffAt.comp (g := Qb g j true l.1 l.2) (f := fun y : PlaneCoord => (ε, y - plane S 0)) y
          ((Qb_smooth hg j true l.1 l.2).contDiffAt ((dom_open hg j true).mem_nhds hm))
          (contDiff_const.prod (contDiff_id.sub contDiff_const)).contDiffAt
      refine hsm.congr_of_eventuallyEq ?_
      have hV : IsOpen ({y : PlaneCoord | 0 < y 1} ∩ {y | y 1 < 5 * S}) :=
        (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
      filter_upwards [hV.mem_nhds ⟨hy1, h5⟩] with z hz
      exact (hqL l z hz.1 hz.2).1
    · have h1 : S < y 1 := by linarith
      have hm := (hqR l y h1 hy2).2
      have hsm : ContDiffAt ℝ ∞ (fun y => -Qb g j false l.1 l.2 (ε, d - y)) y :=
        (ContDiffAt.comp (g := Qb g j false l.1 l.2) (f := fun y : PlaneCoord => (ε, d - y)) y
          ((Qb_smooth hg j false l.1 l.2).contDiffAt ((dom_open hg j false).mem_nhds hm))
          (contDiff_const.prod (contDiff_const.sub contDiff_id)).contDiffAt).neg
      refine hsm.congr_of_eventuallyEq ?_
      have hV : IsOpen ({y : PlaneCoord | S < y 1} ∩ {y | y 1 < 6 * S}) :=
        (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
      filter_upwards [hV.mem_nhds ⟨h1, hy2⟩] with z hz
      exact (hqR l z hz.1 hz.2).1
  obtain ⟨T, hT⟩ : ∃ T : Set PlaneCoord,
      T = {y | y 1 ∈ Icc (S - 1) S} ∪ {y | y 1 ∈ Icc (5 * S) (5 * S + 1)} := ⟨_, rfl⟩
  have hTm : MeasurableSet T := by
    rw [hT]
    exact (measurableSet_Icc.preimage coord1_cont.measurable).union
      (measurableSet_Icc.preimage coord1_cont.measurable)
  have hb : ∀ y ∈ (PieceKind.bubbleNeck S).region.strip, ∀ w : List (Fin 2),
      w.length ≤ g.D.k-1 → ∀ l, |classicalJet f w y l| ≤ T.indicator (fun _ => M0 * ε) y := by
    intro y hy w hwk l
    have hy1 : 0 < y 1 := hy.1
    have hy2 : y 1 < 6 * S := hy.2
    unfold classicalJet
    by_cases hyT : y ∈ T
    · rw [indicator_of_mem hyT]
      have hbound : ∀ b a i (z : PlaneCoord), z 1 ∈ Icc (-1:ℝ) 0 →
          |dirDerivWord w (fun x => Qb g j b a i (ε, x)) z| ≤ M0 * ε := by
        intro b a i z hz
        refine (hp b a i z hz w hwk).trans ?_
        rw [Real.norm_eq_abs, abs_of_pos hεpos]
        exact mul_le_mul_of_nonneg_right (hCle b a i) hεpos.le
      rw [hT] at hyT
      rcases hyT with hyT | hyT
      · have h5 : y 1 < 5 * S := lt_of_le_of_lt hyT.2 (by linarith)
        have hV : IsOpen ({y : PlaneCoord | 0 < y 1} ∩ {y | y 1 < 5 * S}) :=
          (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
        have e1 := dirDerivWord_eqOn hV (f := fun x => f x l)
          (g := fun x => Qb g j true l.1 l.2 (ε, x - plane S 0))
          (fun z hz => (hqL l z hz.1 hz.2).1) w ⟨hy1, h5⟩
        have e2 := congrFun (dirDerivWord_comp_sub (plane S 0)
          (fun x => Qb g j true l.1 l.2 (ε, x)) w) y
        rw [e1, e2]
        refine hbound true l.1 l.2 _ ?_
        have e3 : (y - plane S 0) 1 = y 1 - S := by simp
        rw [e3]
        exact ⟨by linarith [hyT.1], by linarith [hyT.2]⟩
      · have h1 : S < y 1 := lt_of_lt_of_le (by linarith) hyT.1
        have hV : IsOpen ({y : PlaneCoord | S < y 1} ∩ {y | y 1 < 6 * S}) :=
          (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
        have e1 := dirDerivWord_eqOn hV (f := fun x => f x l)
          (g := fun x => -Qb g j false l.1 l.2 (ε, d - x))
          (fun z hz => (hqR l z hz.1 hz.2).1) w ⟨h1, hy2⟩
        have e2 := congrFun (dir_neg (fun x => Qb g j false l.1 l.2 (ε, d - x)) w) y
        rw [e1, e2, abs_neg]
        have hz : (d - y) 1 ∈ Icc (-1:ℝ) 0 := by
          have e3 : (d - y) 1 = 5 * S - y 1 := by
            rw [hd]
            simp
          rw [e3]
          exact ⟨by linarith [hyT.2], by linarith [hyT.1]⟩
        rcases dir_reflect (fun x => Qb g j false l.1 l.2 (ε, x)) d w with h | h
        · have e4 := congrFun h y
          rw [e4]
          exact hbound false l.1 l.2 _ hz
        · have e4 := congrFun h y
          rw [e4, abs_neg]
          exact hbound false l.1 l.2 _ hz
    · rw [indicator_of_not_mem hyT]
      have h0 : dirDerivWord w (fun x => f x l) y = 0 := by
        have hy3 : y 1 < S - 1 ∨ (S < y 1 ∧ y 1 < 5 * S) ∨ 5 * S + 1 < y 1 := by
          rcases lt_or_le (y 1) (S - 1) with h1 | h1
          · exact Or.inl h1
          rcases lt_or_le S (y 1) with h2 | h2
          swap
          · exact absurd (by rw [hT]; exact Or.inl ⟨h1, h2⟩) hyT
          rcases lt_or_le (y 1) (5 * S) with h3 | h3
          · exact Or.inr (Or.inl ⟨h2, h3⟩)
          rcases lt_or_le (5 * S + 1) (y 1) with h4 | h4
          · exact Or.inr (Or.inr h4)
          · exact absurd (by rw [hT]; exact Or.inr ⟨h3, h4⟩) hyT
        rcases hy3 with h | ⟨h1, h2⟩ | h
        · have hV : IsOpen ({y : PlaneCoord | 0 < y 1} ∩ {y | y 1 < S - 1}) :=
            (isOpen_lt continuous_const coord1_cont).inter
              (isOpen_lt coord1_cont continuous_const)
          refine dirDerivWord_zero_of_eqOn hV (fun z hz => ?_) w y ⟨hy1, h⟩
          have hz1 : 0 < z 1 := hz.1
          have hz2 : z 1 < S - 1 := hz.2
          rw [hL z hz1 (by linarith) l]
          exact R_left hg hw j S true l.1 l.2 hz1 hz2
        · have hV : IsOpen ({y : PlaneCoord | S < y 1} ∩ {y | y 1 < 5 * S}) :=
            (isOpen_lt continuous_const coord1_cont).inter
              (isOpen_lt coord1_cont continuous_const)
          refine dirDerivWord_zero_of_eqOn hV (fun z hz => ?_) w y ⟨h1, h2⟩
          have hz1 : S < z 1 := hz.1
          have hz2 : z 1 < 5 * S := hz.2
          rw [hL z (by linarith) hz2 l]
          exact R_mid j S true _ _ _ hz1
        · have hV : IsOpen ({y : PlaneCoord | 5 * S + 1 < y 1} ∩ {y | y 1 < 6 * S}) :=
            (isOpen_lt continuous_const coord1_cont).inter
              (isOpen_lt coord1_cont continuous_const)
          refine dirDerivWord_zero_of_eqOn hV (fun z hz => ?_) w y ⟨h, hy2⟩
          have hz1 : 5 * S + 1 < z 1 := hz.1
          have hz2 : z 1 < 6 * S := hz.2
          have h0 : 0 < seam (p.1 j) z 1 := by rw [hseam1]; linarith
          have h1 : seam (p.1 j) z 1 < S - 1 := by rw [hseam1]; linarith
          rw [hR z (by linarith) hz2 l, R_left hg hw j S false l.1 l.2 h0 h1, neg_zero]
      rw [h0, abs_zero]
  have hbox : volume (T ∩ (PieceKind.bubbleNeck S).region.period) ≤ 2 := by
    have hsub : T ∩ (PieceKind.bubbleNeck S).region.period ⊆
        {y : PlaneCoord | y 0 ∈ Ico (0:ℝ) 1 ∧ y 1 ∈ Icc (S - 1) (S - 1 + 1)} ∪
          {y : PlaneCoord | y 0 ∈ Ico (0:ℝ) 1 ∧ y 1 ∈ Icc (5 * S) (5 * S + 1)} := by
      rintro y ⟨hyT, h0, h1, _⟩
      rw [hT] at hyT
      rcases hyT with hyT | hyT
      · exact Or.inl ⟨⟨h0, h1⟩, hyT.1, by rw [sub_add_cancel]; exact hyT.2⟩
      · exact Or.inr ⟨⟨h0, h1⟩, hyT⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [volume_box, volume_box, one_add_one_eq_two]
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hvr : (volume (T ∩ (PieceKind.bubbleNeck S).region.period)).toReal ≤ 2 := by
    have := ENNReal.toReal_mono h2top hbox
    simpa using this
  have hδ : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have h := weighted_le (U := (PieceKind.bubbleNeck S).region.strip)
    (S := (PieceKind.bubbleNeck S).region.period) (T := T) (M := M0 * ε)
    (E := Real.exp (2 * g.D.δ * S)) (PieceKind.bubbleNeck S).region.isOpen_strip
    (fun h => ae_restrict_period_of_ae_restrict_strip h) hfs hG hW hTm hb
    (fun y hy => by
      apply Real.exp_le_exp.mpr
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      show min (y 1 - 0) (6 * S - y 1) ≤ S
      have hyT := hy.1
      rw [hT] at hyT
      rcases hyT with h | h
      · exact min_le_of_left_le (by linarith [h.2])
      · exact min_le_of_right_le (by linarith [h.1]))
    (ne_top_of_le_ne_top h2top hbox)
  refine h.trans ?_
  have e : Real.exp (-(1 - g.D.δ) * S) ^ 2 = ε ^ 2 * Real.exp (2 * g.D.δ * S) := by
    rw [hε, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  have hnn : 0 ≤ jetConst (Fin 2 × Fin (Module.finrank ℝ I.V)) (g.D.k-1) * (M0 * ε) ^ 2 *
      Real.exp (2 * g.D.δ * S) :=
    mul_nonneg (mul_nonneg hJ (sq_nonneg _)) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hvr hnn).trans (le_of_eq ?_)
  ring

theorem neck_bound (hg : g.Good) (hw : w.Good) (j : Fin g.D.N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ c : ℝ,
      CylSq false (g.D.k-1) g.D.δ (p.1 j) (g.neckForm p (w.form p ((w.f p).F 0)) j) 0 c →
      c ≤ C * (if p.1 j = 0 then 0 else
        Real.exp (-(1 - g.D.δ) * length (p.1 j))) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := neck_long (w := w) hg hw j
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, omega_nhds hg, line_domains hw] with p hp hpΩ hline c h
  have hr : w.ResidueAt p 0 ((w.f p).F 0) := by
    have h := ((hline 0).self_of_nhds).2
    rwa [zero_smul] at h
  unfold CylSq at h
  dsimp only at h
  by_cases ha : p.1 j = 0
  · rw [if_pos ha] at h
    obtain ⟨x, y, hx, hy, hxy⟩ := h
    have h1 := bubble_zero hg hw hpΩ hr ha true hx.2.2.2
    have h2 := bubble_zero hg hw hpΩ hr ha false hy.2.2.2
    have e : C * (0:ℝ) ^ 2 = 0 := by ring
    rw [if_pos ha, e, hxy]
    linarith
  · rw [if_neg ha] at h ⊢
    obtain ⟨c', hc⟩ := h
    have hc0 : c' = 0 := by simpa using hc.2.2.1
    have hn := hc.2.2.2
    rw [hc0] at hn
    exact hp ha hr hpΩ c hn

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckBound
