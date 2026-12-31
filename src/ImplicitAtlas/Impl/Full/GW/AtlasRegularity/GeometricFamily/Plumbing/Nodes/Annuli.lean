import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes.Parameters

/-! Pardon B.2.1–3. Rescaled annular charts, normalized ends and their derivatives. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes

open ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node
open Universality.Existence.BufferedCousin
open ImplicitAtlas.Full.DM.Impl.Deformation
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000


section Seam

/-- The project orders cylinder coordinates as (t,s) with t of period one. -/
def logDisc (y : PlaneCoord) : ℂ :=
  ⟨-y 1, -(2 * Real.pi * y 0)⟩

theorem disc_exp (y : PlaneCoord) : disc y = Complex.exp (logDisc y) := by
  apply Complex.ext
  · rw [Complex.exp_re]
    change Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) =
      Real.exp (-y 1) * Real.cos (-(2 * Real.pi * y 0))
    rw [Real.cos_neg]
  · rw [Complex.exp_im]
    change -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) =
      Real.exp (-y 1) * Real.sin (-(2 * Real.pi * y 0))
    rw [Real.sin_neg, mul_neg]

theorem disc_ne (y : PlaneCoord) : disc y ≠ 0 := by
  rw [disc_exp]
  exact Complex.exp_ne_zero _

theorem disc_norm (y : PlaneCoord) : ‖disc y‖ = Real.exp (-y 1) := by
  rw [disc_exp, Complex.norm_eq_abs, Complex.abs_exp]
  rfl

theorem seam_mem {a : ℂ} (ha : a ≠ 0) {y : PlaneCoord} (hy : y ∈ wide a) :
    seam a y ∈ wide a := by
  change -1/4 < 6 * length a - y 1 ∧
    (a = 0 ∨ 6 * length a - y 1 < 6 * length a + 1/4)
  exact ⟨by linarith [hy.2.resolve_left ha], Or.inr (by linarith [hy.1])⟩

theorem disc_mul_seam {a : ℂ} (ha : a ≠ 0) (y : PlaneCoord) :
    disc y * disc (seam a y) = a := by
  rw [disc_exp, disc_exp, ← Complex.exp_add]
  suffices logDisc y + logDisc (seam a y) = Complex.log a by
    rw [this, Complex.exp_log ha]
  apply Complex.ext
  · rw [Complex.add_re, Complex.log_re]
    change - y 1 + -(6 * (-Real.log ‖a‖ / 6) - y 1) = Real.log ‖a‖
    ring
  · rw [Complex.add_im, Complex.log_im]
    change -(2 * Real.pi * y 0) + -(2 * Real.pi * (-Complex.arg a / (2 * Real.pi) - y 0)) =
      Complex.arg a
    have h := Real.pi_ne_zero
    field_simp

theorem box_swap {a : ℂ} (ha : a ≠ 0) (b : Bool) (y : PlaneCoord) :
    box a (!b) (seam a y) = box a b y := by
  have h := disc_mul_seam ha y
  have h₁ : a / disc y = disc (seam a y) :=
    (div_eq_iff (disc_ne y)).mpr (by rw [mul_comm, h])
  have h₂ : a / disc (seam a y) = disc y := (div_eq_iff (disc_ne _)).mpr h.symm
  cases b <;> simp only [box, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    if_false, if_true, h₁, h₂]

theorem disc_lt_two {a : ℂ} {y : PlaneCoord} (hy : y ∈ wide a) :
    ‖disc y‖ < 2 := by
  rw [disc_norm]
  have h : Real.exp (- y 1) < Real.exp (1/2) := Real.exp_lt_exp.mpr (by linarith [hy.1])
  refine h.trans ?_
  have hsq : Real.exp (1/2) * Real.exp (1/2) < 4 := by
    rw [← Real.exp_add, show (1:ℝ)/2 + 1/2 = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  nlinarith

theorem box_mem {a : ℂ} (b : Bool) {y : PlaneCoord} (hy : y ∈ wide a) :
    box a b y ∈ ann a 2 := by
  have h₁ := disc_lt_two hy
  have h₂ : ‖a / disc y‖ < 2 := by
    by_cases ha : a = 0
    · simp [ha]
    rw [(div_eq_iff (disc_ne y)).mpr (show a = disc (seam a y) * disc y by
      rw [mul_comm, disc_mul_seam ha])]
    exact disc_lt_two (seam_mem ha hy)
  cases b
  · exact ⟨div_mul_cancel₀ _ (disc_ne y), h₂, h₁⟩
  · exact ⟨mul_div_cancel₀ _ (disc_ne y), h₁, h₂⟩

end Seam

section Pair

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

def xy (r : ℝ) (j : Fin D.δ) (x : F.T) : ℂ × ℂ :=
  (D.X j x / r,D.Y j x / r)

def raw (r : ℝ) (y : F.B) (j : Fin D.δ) (z : ℂ × ℂ) : F.T :=
  D.Z j y (r*z.1) (r*z.2)

open Classical in
def pair (r : ℝ) (y : F.B) (j : Fin D.δ) (z : ℂ × ℂ) : F.F.fibre y :=
  if h : F.F.proj (raw D r y j z) = y then ⟨raw D r y j z,h⟩
  else (F.geom.norm y).ν (Classical.choice (F.geom.norm y).surface.nonempty)

def branch (a : ℂ) (s : Bool) (w : ℂ) := if s then (w, a / w) else (a / w, w)

def lift (r : ℝ) (y : F.B) (j : Fin D.δ) (a : ℂ) (s : Bool) (w : ℂ) :
    (F.geom.norm y).surface.carrier :=
  Function.surjInv (F.geom.norm y).onto (pair D r y j (branch a s w))

theorem lift_spec (r : ℝ) (y : F.B) (j : Fin D.δ) (a : ℂ) (s : Bool) (w : ℂ) :
    (F.geom.norm y).ν (lift D r y j a s w) = pair D r y j (branch a s w) :=
  Function.surjInv_eq _ _

variable {r : ℝ} {y : F.B} {j : Fin D.δ} {a : ℂ}

def Fits (r : ℝ) (y : F.B) (j : Fin D.δ) (a : ℂ) :=
  0 < r ∧ 2*r < D.δrPlus ∧ y ∈ D.Vn ∧ D.τ j y = (r ^ 2 : ℝ) • a

theorem bounds (hr : 0 < r) {z : ℂ} (h : ‖z‖ < 2) : ‖(r:ℂ) * z‖ < 2*r := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_comm]
  exact mul_lt_mul_of_pos_right h hr

theorem scaled_mul {x z a : ℂ} (h : x*z = a) (r : ℝ) :
    (r*x)*(r*z) = (r^2 : ℝ) • a := by
  rw [Complex.real_smul,Complex.ofReal_pow,← h]
  ring

theorem raw_spec (h : Fits D r y j a) {z : ℂ × ℂ} (hz : z ∈ ann a 2) :
    raw D r y j z ∈ D.Oplus j ∧ F.F.proj (raw D r y j z) = y ∧
    D.X j (raw D r y j z) = r*z.1 ∧ D.Y j (raw D r y j z) = r*z.2 :=
  D.hinverse j y h.2.2.1 _ _ ((bounds h.1 hz.2.1).trans h.2.1)
    ((bounds h.1 hz.2.2).trans h.2.1) ((scaled_mul hz.1 r).trans h.2.2.2.symm)

theorem pair_eq (h : Fits D r y j a) {z : ℂ × ℂ} (hz : z ∈ ann a 2) :
    (pair D r y j z).val = raw D r y j z := by
  unfold pair
  rw [dif_pos (raw_spec D h hz).2.1]

theorem pair_mem (h : Fits D r y j a) {z : ℂ × ℂ} (hz : z ∈ ann a 2) :
    (pair D r y j z).val ∈ D.Oplus j := by
  rw [pair_eq D h hz]
  exact (raw_spec D h hz).1

theorem xy_pair (h : Fits D r y j a) {z : ℂ × ℂ} (hz : z ∈ ann a 2) :
    xy D r j (pair D r y j z).val = z := by
  have hr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.1.ne'
  obtain ⟨_,_,hx,hy⟩ := raw_spec D h hz
  unfold xy
  rw [pair_eq D h hz,hx,hy,mul_div_cancel_left₀ _ hr,mul_div_cancel_left₀ _ hr]

theorem open_pair (h : Fits D r y j a) :
    IsOpen (pair D r y j '' ann a 2) := by
  have hr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.1.ne'
  let E : Set F.T := {q | q ∈ D.Oplus j ∧ ‖(xy D r j q).1‖ < 2 ∧ ‖(xy D r j q).2‖ < 2}
  have he : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨ht,hx,hy⟩
    have ht' := (D.hOplus j).mem_nhds ht
    have hx' := (((D.hX j).continuousOn.continuousAt ht').div_const (r:ℂ)).norm
    have hy' := (((D.hY j).continuousOn.continuousAt ht').div_const (r:ℂ)).norm
    exact inter_mem ht' (inter_mem (hx'.preimage_mem_nhds (Iio_mem_nhds hx))
      (hy'.preimage_mem_nhds (Iio_mem_nhds hy)))
  suffices pair D r y j '' ann a 2 = Subtype.val ⁻¹' E by
    rw [this]; exact he.preimage continuous_subtype_val
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨pair_mem D h hz,by rw [xy_pair D h hz]; exact hz.2⟩
  · rintro ⟨ht,hxy⟩
    have hp := D.hprod j _ ht
    rw [show F.F.proj q.val = y from q.property,h.2.2.2,Complex.real_smul,Complex.ofReal_pow] at hp
    have hm : xy D r j q.val ∈ ann a 2 := by
      refine ⟨?_, hxy⟩
      change D.X j q.val / r * (D.Y j q.val / r) = a
      rw [div_mul_div_comm,hp,← sq,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr)]
    refine ⟨_,hm,Subtype.ext ?_⟩
    rw [pair_eq D h hm]
    obtain ⟨ht',hπ,hx,hy⟩ := raw_spec D h hm
    exact D.hinj _ _ ht' _ ht (hπ.trans q.property.symm)
      (hx.trans (mul_div_cancel₀ _ hr)) (hy.trans (mul_div_cancel₀ _ hr))

theorem singular_iff (h : Fits D r y j a) {z : ℂ × ℂ} (hz : z ∈ ann a 2) :
    (pair D r y j z).val ∉ F.F.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) ↔
      z = 0 := by
  have hr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.1.ne'
  obtain ⟨ht,_,hx,hy⟩ := raw_spec D h hz
  rw [pair_eq D h hz,D.hns j _ ht,hx,hy]
  simp only [mul_eq_zero,hr,false_or,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]

end Pair

section Smooth

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

theorem xy_smooth (r : ℝ) (j : Fin D.δ) :
    ContMDiffOn 𝓘(ℝ,TotalModel g n) 𝓘(ℝ,ℂ × ℂ) ∞ (xy D r j) (D.Oplus j) := by
  have h := ((D.hX j).div_const (r:ℂ)).prod_mk_space ((D.hY j).div_const (r:ℂ))
  intro q hq
  have ht := h.contMDiffAt ((D.hOplus j).mem_nhds hq)
  apply ContMDiffAt.contMDiffWithinAt
  exact contMDiffAt_iff.mpr ⟨ht.continuousAt,((contMDiffAt_iff.mp ht).2.restrict_scalars ℝ).of_le le_top⟩

/-- The reconstruction supplied by the complex atlas is smooth on
the nodal hypersurface, with the relative smoothness required there. -/
theorem raw_smooth {d : ℕ} (r : ℝ) (j : Fin D.δ)
    (f : GWChartParameters D.δ d → F.B) (U : Set (GWChartParameters D.δ d))
    (hf : ContMDiffOn 𝓘(ℝ,GWChartParameters D.δ d) 𝓘(ℝ,BaseModel g n) ∞ f U)
    (h : ∀ p ∈ U, Fits D r (f p) j (p.1 j)) :
    ContMDiffOn 𝓘(ℝ,GWChartParameters D.δ d × (ℂ × ℂ)) 𝓘(ℝ,TotalModel g n) ∞
      (fun t : GWChartParameters D.δ d × (ℂ × ℂ) => (pair D r (f t.1) j t.2).val)
      {t | t.1 ∈ U ∧ t.2 ∈ ann (t.1.1 j) 2} := by
  let Z := fun t : (F.B × ℂ) × ℂ => D.Z j t.1.1 t.1.2 t.2
  let T := {t : (F.B × ℂ) × ℂ | t.1.1 ∈ D.Vn ∧ ‖t.1.2‖ < D.δrPlus ∧
    ‖t.2‖ < D.δrPlus ∧ t.1.2*t.2 = D.τ j t.1.1}
  have hz : ContMDiffOn ((𝓘(ℝ,BaseModel g n).prod 𝓘(ℝ,ℂ)).prod 𝓘(ℝ,ℂ))
      𝓘(ℝ,TotalModel g n) ∞ Z T := by
    intro q hq
    have ht := D.hZ j q hq
    rw [contMDiffWithinAt_iff] at ht ⊢
    exact ⟨ht.1,(ht.2.restrict_scalars ℝ).of_le le_top⟩
  let E := GWChartParameters D.δ d × (ℂ × ℂ)
  let S : Set E := {t | t.1 ∈ U ∧ t.2 ∈ ann (t.1.1 j) 2}
  have hf' : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,BaseModel g n) ∞ (fun t => f t.1) S :=
    hf.comp (contDiff_fst.contMDiff.contMDiffOn) (fun _ ht => ht.1)
  have hx : ContDiff ℝ ∞ (fun t : E => (r:ℂ)*t.2.1) :=
    contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  have hy : ContDiff ℝ ∞ (fun t : E => (r:ℂ)*t.2.2) :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  apply (hz.comp ((hf'.prod_mk hx.contMDiff.contMDiffOn).prod_mk hy.contMDiff.contMDiffOn) _).congr
  · intro t ht
    exact pair_eq D (h _ ht.1) ht.2
  · intro t ht
    have H := h _ ht.1
    exact ⟨H.2.2.1,(bounds H.1 ht.2.2.1).trans H.2.1,
      (bounds H.1 ht.2.2.2).trans H.2.1,(scaled_mul ht.2.1 r).trans H.2.2.2.symm⟩

def shell (a : ℂ) := {w : ℂ | w ≠ 0 ∧ ‖w‖ < 2 ∧ ‖a / w‖ < 2}

theorem shell_open (a : ℂ) : IsOpen (shell a) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨hw,h1,h2⟩
  exact inter_mem (isOpen_ne.mem_nhds hw)
    (inter_mem (continuousAt_id.norm.preimage_mem_nhds (Iio_mem_nhds h1))
      ((continuousAt_const.div continuousAt_id hw).norm.preimage_mem_nhds (Iio_mem_nhds h2)))

theorem branch_mem {a w : ℂ} (s : Bool) (hw : w ∈ shell a) : branch a s w ∈ ann a 2 := by
  cases s
  · exact ⟨div_mul_cancel₀ _ hw.1,hw.2.2,hw.2.1⟩
  · exact ⟨mul_div_cancel₀ _ hw.1,hw.2.1,hw.2.2⟩

theorem branch_ne {a w : ℂ} (s : Bool) (hw : w ∈ shell a) : branch a s w ≠ 0 := by
  intro h
  cases s
  · exact hw.1 (congrArg Prod.snd h)
  · exact hw.1 (congrArg Prod.fst h)

theorem shell_disc {a : ℂ} {u : PlaneCoord} (hu : u ∈ wide a) : disc u ∈ shell a :=
  ⟨disc_ne u,(box_mem true hu).2⟩

variable {r : ℝ} {y : F.B} {j : Fin D.δ} {a : ℂ}

theorem branch_hol (h : Fits D r y j a) (s : Bool) :
    ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g n) ω
      (fun w => raw D r y j (branch a s w)) (shell a) := by
  have hx : ContDiffOn ℂ ω (fun w => (r:ℂ)*(branch a s w).1) (shell a) := by
    cases s
    · exact contDiffOn_const.mul (contDiffOn_const.div contDiffOn_id fun _ hw => hw.1)
    · exact contDiffOn_const.mul contDiffOn_id
  have hy : ContDiffOn ℂ ω (fun w => (r:ℂ)*(branch a s w).2) (shell a) := by
    cases s
    · exact contDiffOn_const.mul contDiffOn_id
    · exact contDiffOn_const.mul (contDiffOn_const.div contDiffOn_id fun _ hw => hw.1)
  have hc : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,BaseModel g n) ω (fun _ => y) (shell a) := contMDiffOn_const
  refine (D.hZ j).comp ((hc.prod_mk hx.contMDiffOn).prod_mk hy.contMDiffOn) ?_
  intro w hw
  have hz := branch_mem s hw
  exact ⟨h.2.2.1,(bounds h.1 hz.2.1).trans h.2.1,(bounds h.1 hz.2.2).trans h.2.1,
    (scaled_mul hz.1 r).trans h.2.2.2.symm⟩

theorem branch_reg (h : Fits D r y j a) (s : Bool) {w : ℂ} (hw : w ∈ shell a) :
    (pair D r y j (branch a s w)).val ∈ F.F.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) := by
  by_contra hn
  exact branch_ne s hw ((singular_iff D h (branch_mem s hw)).mp hn)

theorem lift_hol (h : Fits D r y j a) (s : Bool) :
    ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (lift D r y j a s) (shell a) := by
  refine IsomProper.Normal.Limit.lift_holomorphic g n F y _ _ _ (shell_open a)
    (branch_hol D h s) ?_ ?_
  · intro w hw
    rw [← pair_eq D h (branch_mem s hw)]
    exact branch_reg D h s hw
  · intro w hw
    rw [lift_spec]
    exact pair_eq D h (branch_mem s hw)

end Smooth

section Disc

def logL : PlaneCoord →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := logDisc
    map_add' := by
      intro y z; apply Complex.ext <;> simp [logDisc] <;> ring
    map_smul' := by
      intro r y; apply Complex.ext <;> simp [logDisc]; ring }

theorem log_bijective : Function.Bijective logL := by
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  constructor
  · intro y z h
    change logDisc y = logDisc z at h
    ext i; fin_cases i
    · exact mul_left_cancel₀ hπ (neg_injective (congrArg Complex.im h))
    · exact neg_injective (congrArg Complex.re h)
  · intro z
    refine ⟨plane (-z.re) (-z.im/(2*Real.pi)),?_⟩
    apply Complex.ext
    · change - -z.re = z.re; ring
    · change -(2*Real.pi*(-z.im/(2*Real.pi))) = z.im
      rw [mul_div_cancel₀ _ hπ,neg_neg]

theorem disc_smooth : ContDiff ℝ ∞ disc := by
  rw [show disc = Complex.exp ∘ logL from funext disc_exp]
  exact Complex.contDiff_exp.comp logL.contDiff

theorem d_disc (y v : PlaneCoord) : fderiv ℝ disc y v = logDisc v * disc y := by
  have hd := ((Complex.hasDerivAt_exp (logL y)).hasFDerivAt.restrictScalars ℝ).comp y
    logL.hasFDerivAt
  rw [show disc = Complex.exp ∘ logL from funext disc_exp, hd.fderiv]
  change (logDisc v) • Complex.exp (logL y) = _
  rfl

theorem disc_bijective (y : PlaneCoord) : Function.Bijective (fderiv ℝ disc y) := by
  constructor
  · intro v w h
    rw [d_disc,d_disc] at h
    exact log_bijective.1 (mul_right_cancel₀ (disc_ne y) h)
  · intro z
    obtain ⟨v,hv⟩ := log_bijective.2 (z / disc y)
    exact ⟨v,by rw [d_disc,show logDisc v = _ from hv,div_mul_cancel₀ _ (disc_ne y)]⟩

theorem disc_CR (y : PlaneCoord) :
    fderiv ℝ disc y (planeDir 0) = (2 * Real.pi) • (Complex.I * fderiv ℝ disc y (planeDir 1)) := by
  have h0 : logDisc (planeDir 0) = -((2*Real.pi : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [logDisc,planeDir,EuclideanSpace.single_apply]
  have h1 : logDisc (planeDir 1) = -1 := by
    apply Complex.ext <;> simp [logDisc,planeDir,EuclideanSpace.single_apply]
  rw [d_disc,d_disc,h0,h1,Complex.real_smul]
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- A holomorphic branch with a holomorphic left inverse gives both
real derivative conclusions, including the period-one factor. -/
theorem branch_deriv (σ : ℂ → M) (read : M → ℂ) (y : PlaneCoord)
    (hs : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω σ (disc y))
    (hr : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω read (σ (disc y)))
    (hi : read ∘ σ =ᶠ[𝓝 (disc y)] id) :
    ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (σ ∘ disc) y ∧
    let d : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (σ ∘ disc) y
    Function.Bijective d ∧ (d (planeDir 0) : ℂ) = (2 * Real.pi) • (Complex.I * (d (planeDir 1) : ℂ)) := by
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) σ (disc y)
  have hds := hs.mdifferentiableAt le_top
  have H := hi.mfderiv_eq (I := 𝓘(ℂ,ℂ)) (I' := 𝓘(ℂ,ℂ))
  rw [mfderiv_comp _ (hr.mdifferentiableAt le_top) hds,mfderiv_id] at H
  have inj : Function.Injective L := by
    intro v w h
    let R : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) read (σ (disc y))
    have H' : R.comp L = ContinuousLinearMap.id ℂ ℂ := H
    have h' : R.comp L v = R.comp L w := congrArg R h
    rwa [H'] at h'
  have bij : Function.Bijective L := ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp inj⟩
  have hr' : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ σ (disc y) :=
    contMDiffAt_iff.mpr ⟨hs.continuousAt,((contMDiffAt_iff.mp hs).2.restrict_scalars ℝ).of_le le_top⟩
  have hd := (disc_smooth.contDiffAt (x := y)).contMDiffAt
  refine ⟨hr'.comp y hd,?_⟩
  dsimp only
  rw [mfderiv_comp _ (hr'.mdifferentiableAt (by exact_mod_cast le_top))
    (hd.mdifferentiableAt (by exact_mod_cast le_top)), mfderiv_eq_fderiv,
    (hasMFDerivAt_restrict hds).mfderiv]
  refine ⟨bij.comp (disc_bijective y),?_⟩
  change L (fderiv ℝ disc y (planeDir 0)) =
    (2 * Real.pi) • (Complex.I * L (fderiv ℝ disc y (planeDir 1)))
  rw [disc_CR, Complex.real_smul, Complex.real_smul]
  simp only [← smul_eq_mul, map_smul]

end Disc

section Ends

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {r : ℝ} {y : F.B} {j : Fin D.δ} {a : ℂ}

def sideCoord (r : ℝ) (j : Fin D.δ) (s : Bool) (q : F.T) :=
  if s then (xy D r j q).1 else (xy D r j q).2

theorem side_hol (r : ℝ) (j : Fin D.δ) (s : Bool) :
    ContMDiffOn 𝓘(ℂ,TotalModel g n) 𝓘(ℂ,ℂ) ω (sideCoord D r j s) (D.Oplus j) := by
  cases s
  · exact (D.hY j).div_const (r:ℂ)
  · exact (D.hX j).div_const (r:ℂ)

theorem ends (h : Fits D r y j a) (s : Bool) (v : PlaneCoord) (hv : v ∈ wide a) :
    let σ := lift D r y j a s ∘ disc
    ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ σ v ∧
    (F.geom.norm y).ν (σ v) = pair D r y j (box a s v) ∧
    ((F.geom.norm y).ν (σ v)).val ∈ F.F.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) ∧
    let d := mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) σ v
    Function.Bijective d ∧ d (planeDir 0) = (2*Real.pi) • (F.geom.norm y).surface.j _ (d (planeDir 1)) ∧
    (a ≠ 0 → σ v = lift D r y j a (!s) (disc (seam a v))) := by
  let N := F.geom.norm y
  let ν := fun z => (N.ν z).val
  let σ := lift D r y j a s
  have hd := (shell_open a).mem_nhds (shell_disc hv)
  have hp : ν (σ (disc v)) ∈ D.Oplus j := by
    unfold ν σ N
    rw [lift_spec]
    exact pair_mem D h (branch_mem s (shell_disc hv))
  have hhol := (side_hol D r j s).contMDiffAt ((D.hOplus j).mem_nhds hp)
  have hr : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (sideCoord D r j s ∘ ν) (σ (disc v)) :=
    hhol.comp _ (F.holNorm y _)
  have hi : (sideCoord D r j s ∘ ν) ∘ σ =ᶠ[𝓝 (disc v)] id := by
    filter_upwards [hd] with w hw
    change sideCoord D r j s ((F.geom.norm y).ν (lift D r y j a s w)).val = w
    rw [lift_spec]
    unfold sideCoord
    rw [xy_pair D h (branch_mem s hw)]
    cases s <;> rfl
  obtain ⟨hc,hb,hcr⟩ := branch_deriv σ _ v ((lift_hol D h s).contMDiffAt hd) hr hi
  have he : N.ν (σ (disc v)) = pair D r y j (box a s v) := lift_spec D r y j a s _
  have hreg : (N.ν (σ (disc v))).val ∈
      F.F.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) := by
    rw [he]; exact branch_reg D h s (shell_disc hv)
  refine ⟨hc,he,hreg,hb,hcr,?_⟩
  intro ha
  apply N.unique_lift _ _ hreg
  change N.ν (σ (disc v)) = (F.geom.norm y).ν (lift D r y j a (!s) (disc (seam a v)))
  rw [he,lift_spec]
  exact congrArg (pair D r y j) (box_swap ha s v).symm

theorem strata (f : Fin D.δ → ℂ) (h : ∀ j, Fits D r y j (f j))
    (he : ∃ e : {j : Fin D.δ // f j = 0} ≃ ↥(F.obj y).val.curve.nodes,
      ∀ j, (F.realise y (e j).val).val = D.Z j.val y 0 0)
    (q : F.F.fibre y) :
    q.val ∉ F.F.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) ↔
      ∃ j, f j = 0 ∧ q = pair D r y j 0 := by
  obtain ⟨e,he⟩ := he
  have h0 (j) (hj : f j = 0) : (0:ℂ × ℂ) ∈ ann (f j) 2 := by
    rw [hj]; simp [ann]
  constructor
  · intro hq
    obtain ⟨x,rfl⟩ := (F.realise y).surjective q
    obtain ⟨j,hj⟩ := e.surjective ⟨x,(singular F y x).mp hq⟩
    refine ⟨j.val,j.property,Subtype.ext ?_⟩
    rw [pair_eq D (h _) (h0 _ j.property)]
    have hz := he j
    rw [hj] at hz
    simpa only [raw,Prod.fst_zero,Prod.snd_zero,mul_zero] using hz
  · rintro ⟨j,hj,rfl⟩
    exact (singular_iff D (h _) (h0 j hj)).mpr rfl

end Ends

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes
