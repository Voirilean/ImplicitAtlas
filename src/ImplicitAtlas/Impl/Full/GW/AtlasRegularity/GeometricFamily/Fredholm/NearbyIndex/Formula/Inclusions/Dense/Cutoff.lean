import ImplicitAtlas.Specs.Full.GW.AtlasFredholmInclusionsParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Geometry

/-! The cut-off along the unsmoothed nodes. In cylindrical coordinates on an end
of a node with vanishing plumbing parameter it is `step (s - R)`; it equals one on
the compact disks and on the smoothed necks, and it vanishes near the node. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense

/-- A smooth step, equal to `1` on `(-∞,-1]` and to `0` on `[0,∞)`. -/
def step (x : ℝ) : ℝ := Real.smoothTransition (-x)

lemma step_contDiff : ContDiff ℝ ∞ step := by
  unfold step
  exact Real.smoothTransition.contDiff.comp contDiff_neg

lemma step_one {x : ℝ} (hx : x ≤ -1) : step x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma step_zero {x : ℝ} (hx : 0 ≤ x) : step x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma step_mem (x : ℝ) : step x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma step_deriv_contDiff (n : ℕ) : ContDiff ℝ ∞ (deriv^[n] step) :=
  step_contDiff.iterate_deriv n

lemma step_deriv_const (n : ℕ) :
    ∃ a b : ℝ, (∀ x < -1, deriv^[n] step x = a) ∧ (∀ x > 0, deriv^[n] step x = b) := by
  induction n with
  | zero => exact ⟨1, 0, fun x hx => step_one hx.le, fun x hx => step_zero hx.le⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    refine ⟨0, 0, fun x hx => ?_, fun x hx => ?_⟩
    · have he : deriv^[n] step =ᶠ[𝓝 x] fun _ => a := by
        filter_upwards [Iio_mem_nhds hx] with y hy using ha y hy
      rw [Function.iterate_succ_apply', he.deriv_eq, deriv_const]
    · have he : deriv^[n] step =ᶠ[𝓝 x] fun _ => b := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using hb y hy
      rw [Function.iterate_succ_apply', he.deriv_eq, deriv_const]

lemma step_deriv_zero_left (n : ℕ) {x : ℝ} (hx : x < -1) :
    deriv^[n + 1] step x = 0 := by
  obtain ⟨a, b, ha, _⟩ := step_deriv_const n
  have he : deriv^[n] step =ᶠ[𝓝 x] fun _ => a := by
    filter_upwards [Iio_mem_nhds hx] with y hy using ha y hy
  rw [Function.iterate_succ_apply', he.deriv_eq, deriv_const]

lemma step_deriv_bound (n : ℕ) : ∃ M : ℝ, ∀ x, |deriv^[n] step x| ≤ M := by
  obtain ⟨a, b, ha, hb⟩ := step_deriv_const n
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    (step_deriv_contDiff n).continuous.continuousOn
  refine ⟨max M (max |a| |b|), fun x => ?_⟩
  by_cases h1 : x < -1
  · rw [ha x h1]; exact le_max_of_le_right (le_max_left _ _)
  by_cases h2 : 0 < x
  · rw [hb x h2]; exact le_max_of_le_right (le_max_right _ _)
  have h := hM x ⟨le_of_not_lt h1, le_of_not_lt h2⟩
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- A single bound for the derivatives of `step` up to order `k`. -/
lemma step_bound (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n ≤ k, ∀ x, |deriv^[n] step x| ≤ M := by
  choose M hM using step_deriv_bound
  refine ⟨∑ n ∈ Finset.range (k + 1), |M n|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun n hn x => ?_⟩
  exact (hM n x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun m => |M m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))))

/-! ### The cut-off on the fibre -/

variable {I : Context} {g : G I} {p : g.D.P}

/-- The larger of the two plumbing radii at node `j`. -/
def radius (j : Fin g.D.N) (q : g.D.C p) : ℝ :=
  max ‖(g.c.xy j q.val).1‖ ‖(g.c.xy j q.val).2‖

def cutVal (R r : ℝ) : ℝ := if r = 0 then 0 else step (-Real.log r - R)

lemma cutVal_mem (R r : ℝ) : cutVal R r ∈ Icc (0 : ℝ) 1 := by
  unfold cutVal
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact step_mem _

open Classical in
/-- Cut off near the nodes whose plumbing parameter vanishes. -/
def cut (R : ℝ) (q : g.D.C p) : ℝ :=
  if h : ∃ j, p.1 j = 0 ∧ q ∈ g.c.pair p j '' ann 0 2 then cutVal R (radius h.choose q)
  else 1

lemma cut_mem (R : ℝ) (q : g.D.C p) : cut R q ∈ Icc (0 : ℝ) 1 := by
  unfold cut
  split_ifs
  · exact cutVal_mem _ _
  · exact ⟨zero_le_one, le_rfl⟩

lemma cut_pair (hg : g.Good) (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (hj : p.1 j = 0) {w : ℂ × ℂ}
    (hw : w ∈ ann 0 2) (R : ℝ) :
    cut R (g.c.pair p j w) = cutVal R (max ‖w.1‖ ‖w.2‖) := by
  have hex : ∃ l, p.1 l = 0 ∧ g.c.pair p j w ∈ g.c.pair p l '' ann 0 2 :=
    ⟨j, hj, w, hw, rfl⟩
  rw [cut, dif_pos hex]
  have hl := hex.choose_spec
  have heq : hex.choose = j := by
    by_contra hne
    have hdis := (hg.2.2.1.2 p hp).2.1 hex.choose j hne
    have h1 : g.c.pair p j w ∈ g.c.pair p hex.choose '' ann (p.1 hex.choose) 2 := by
      rw [hl.1]; exact hl.2
    have h2 : g.c.pair p j w ∈ g.c.pair p j '' ann (p.1 j) 2 := by
      rw [hj]; exact ⟨w, hw, rfl⟩
    exact Set.disjoint_left.mp hdis h1 h2
  rw [heq]
  unfold radius
  have hxy := ((hg.2.2.1.2 p hp).2.2 j).2.2.1 w (by rw [hj]; exact hw)
  rw [hxy]

lemma cut_neck (hg : g.Good) (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (hj : p.1 j ≠ 0)
    {q : g.D.C p} (hq : q ∈ g.c.pair p j '' ann (p.1 j) 2) (R : ℝ) : cut R q = 1 := by
  rw [cut, dif_neg]
  rintro ⟨l, hl, hql⟩
  have hne : l ≠ j := fun h => hj (h ▸ hl)
  have h1 : q ∈ g.c.pair p l '' ann (p.1 l) 2 := by rw [hl]; exact hql
  exact Set.disjoint_left.mp ((hg.2.2.1.2 p hp).2.1 l j hne) h1 hq

lemma cut_disk (hg : g.Good) (hp : p ∈ g.D.Ω) {i : Fin g.c.m} {z : PlaneCoord}
    (hz : z ∈ disk 2) {R : ℝ} (hR : 2 ≤ R) : cut R (g.c.pos p i z) = 1 := by
  by_cases hex : ∃ l, p.1 l = 0 ∧ g.c.pos p i z ∈ g.c.pair p l '' ann 0 2
  · obtain ⟨l, hl, w, hw, hwq⟩ := hex
    rw [← hwq, cut_pair hg hp hl hw]
    have hdis := (hg.2.1.2 p hp).2.2.1
    have hnot : w ∉ ann (0 : ℂ) (Real.exp (-1)) := by
      intro hw'
      have h1 : g.c.pos p i z ∈ g.c.disks p 2 := ⟨i, z, hz, rfl⟩
      have h2 : g.c.pos p i z ∈ g.c.middle p (Real.exp (-1)) :=
        ⟨l, w, by rw [hl]; exact hw', hwq⟩
      exact Set.disjoint_left.mp hdis h1 h2
    have hmax : Real.exp (-1) ≤ max ‖w.1‖ ‖w.2‖ := by
      by_contra h
      push_neg at h
      exact hnot ⟨hw.1, (le_max_left _ _).trans_lt h, (le_max_right _ _).trans_lt h⟩
    have hpos : 0 < max ‖w.1‖ ‖w.2‖ := (Real.exp_pos _).trans_le hmax
    rw [cutVal, if_neg hpos.ne']
    apply step_one
    have := Real.log_le_log (Real.exp_pos _) hmax
    rw [Real.log_exp] at this
    linarith
  · rw [cut, dif_neg hex]

lemma exp_quarter_lt_two : Real.exp (1 / 4) < 2 := by
  have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
  have hm : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
    rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos (1 / 4)).le
  rw [hm] at this
  linarith

lemma box_mem_ann (a : ℂ) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide a) :
    box a b y ∈ ann a 2 := by
  have hdn : ‖disc y‖ = Real.exp (-y 1) := Fibres.Insert.norm_disc y
  have hd0 : disc y ≠ 0 := by
    rw [← norm_pos_iff, hdn]; exact Real.exp_pos _
  have h1 : ‖disc y‖ < 2 := by
    rw [hdn]
    exact (Real.exp_lt_exp.mpr (by linarith [hy.1])).trans exp_quarter_lt_two
  have h2 : ‖a / disc y‖ < 2 := by
    by_cases ha : a = 0
    · simp [ha]
    have hy2 : y 1 < 6 * length a + 1 / 4 := hy.2.resolve_left ha
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hlen : 6 * length a = -Real.log ‖a‖ := by unfold length; ring
    have heq : ‖a / disc y‖ = Real.exp (Real.log ‖a‖ + y 1) := by
      rw [norm_div, hdn, Real.exp_add, Real.exp_log hna, Real.exp_neg, div_inv_eq_mul]
    rw [heq]
    exact (Real.exp_lt_exp.mpr (by linarith)).trans exp_quarter_lt_two
  have hm : disc y * (a / disc y) = a := mul_div_cancel₀ a hd0
  cases b
  · exact ⟨(mul_comm _ _).trans hm, h2, h1⟩
  · exact ⟨hm, h1, h2⟩

lemma endPt_eq (hg : g.Good) (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (hy : y ∈ wide (p.1 j)) : g.c.endPt p j b y = g.c.pair p j (box (p.1 j) b y) :=
  ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hy).1

lemma cut_smoothed (hg : g.Good) (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (hj : p.1 j ≠ 0) (b : Bool)
    {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) (R : ℝ) : cut R (g.c.endPt p j b y) = 1 := by
  rw [endPt_eq hg hp j b hy]
  exact cut_neck hg hp hj ⟨_, box_mem_ann _ b hy, rfl⟩ R

lemma cut_end (hg : g.Good) (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (hj : p.1 j = 0) (b : Bool)
    {y : PlaneCoord} (hy : y ∈ wide 0) (R : ℝ) :
    cut R (g.c.endPt p j b y) = step (y 1 - R) := by
  have hwide : y ∈ wide (p.1 j) := by rw [hj]; exact hy
  rw [endPt_eq hg hp j b hwide, hj]
  rw [cut_pair hg hp hj (box_mem_ann 0 b hy)]
  have hnorm : max ‖(box 0 b y).1‖ ‖(box 0 b y).2‖ = Real.exp (-y 1) := by
    have hdn : ‖disc y‖ = Real.exp (-y 1) := Fibres.Insert.norm_disc y
    cases b
    · simp [box, hdn, (Real.exp_pos _).le]
    · simp [box, hdn, (Real.exp_pos _).le]
  rw [hnorm, cutVal, if_neg (Real.exp_pos _).ne', Real.log_exp, neg_neg]

lemma cut_zero_near (hg : g.Good) (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (hj : p.1 j = 0) (R : ℝ) :
    ∃ U : Set (g.D.C p), IsOpen U ∧ g.c.pair p j 0 ∈ U ∧ ∀ q ∈ U, cut R q = 0 := by
  set E : Set (g.D.C p) := g.c.pair p j '' ann (p.1 j) 2 with hEdef
  have hE : IsOpen E := ((hg.2.2.1.2 p hp).2.2 j).2.1
  have hcont : ContinuousOn (fun q : g.D.C p => radius j q) E := by
    have hmaps : MapsTo (fun q : g.D.C p => q.val) E
        {q | ∃ p' ∈ g.D.Ω, ∃ z ∈ ann (p'.1 j) 2, (g.c.pair p' j z).val = q} := by
      rintro q ⟨z, hz, rfl⟩
      exact ⟨p, hp, z, hz, rfl⟩
    have h := (hg.2.2.1.1 j).1.continuousOn.comp continuous_subtype_val.continuousOn hmaps
    exact continuous_max.comp_continuousOn (h.fst.norm.prod h.snd.norm)
  refine ⟨E ∩ (fun q => radius j q) ⁻¹' Iio (Real.exp (-R)),
    hcont.isOpen_inter_preimage hE isOpen_Iio, ?_, ?_⟩
  · have h0 : (0 : ℂ × ℂ) ∈ ann (p.1 j) 2 := by
      rw [hj]; exact ⟨by simp, by simp, by simp⟩
    refine ⟨⟨0, h0, rfl⟩, ?_⟩
    have hxy := ((hg.2.2.1.2 p hp).2.2 j).2.2.1 0 h0
    simp only [mem_preimage, mem_Iio, radius, hxy]
    simp [Real.exp_pos]
  · rintro q ⟨⟨w, hw, rfl⟩, hr⟩
    have hw0 : w ∈ ann 0 2 := hj ▸ hw
    rw [cut_pair hg hp hj hw0]
    have hxy := ((hg.2.2.1.2 p hp).2.2 j).2.2.1 w hw
    simp only [mem_preimage, mem_Iio, radius, hxy] at hr
    unfold cutVal
    split_ifs with h
    · rfl
    apply step_zero
    have hpos : 0 < max ‖w.1‖ ‖w.2‖ :=
      lt_of_le_of_ne ((norm_nonneg _).trans (le_max_left _ _)) (Ne.symm h)
    have := Real.log_lt_log hpos hr
    rw [Real.log_exp] at this
    linarith

/-! ### Multiplying a form by a function on the fibre -/

def mulForm (φ : g.D.C p → ℝ) (h : g.Form p) : g.Form p :=
  fun z v => φ ((g.D.norm p).ν z) • h z v

/-- The pointwise conditions in `TargetSq`. -/
def PointCond (h : g.Form p) : Prop :=
  ∀ z, let q := (g.D.norm p).ν z
    (∃ l : ℂ →ₗ[ℝ] I.V, h z = ⇑l) ∧ (q.val ∉ g.D.reg → h z = 0) ∧
    ∀ v : ℂ, h z (Complex.I * v) = -I.J.ac.endo (g.u p q) (h z v)

lemma pointCond_mulForm (φ : g.D.C p → ℝ) {h : g.Form p} (hh : PointCond h) :
    PointCond (mulForm φ h) := by
  intro z
  obtain ⟨⟨l, hl⟩, hz, hI⟩ := hh z
  refine ⟨⟨φ ((g.D.norm p).ν z) • l, ?_⟩, fun hq => ?_, fun v => ?_⟩
  · funext v
    simp [mulForm, hl]
  · funext v
    simp [mulForm, hz hq]
  · simp only [mulForm]
    rw [hI v, _root_.map_smul, smul_neg]

lemma sub_mulForm (φ : g.D.C p → ℝ) (h : g.Form p) :
    h - mulForm φ h = mulForm (fun q => 1 - φ q) h := by
  funext z v
  simp [mulForm, sub_smul]

lemma coreForm_mulForm (φ : g.D.C p → ℝ) (h : g.Form p) (i : Fin g.c.m) (z : PlaneCoord) :
    g.coreForm p (mulForm φ h) i z = φ (g.c.pos p i z) • g.coreForm p h i z := by
  funext l
  simp [G.coreForm, mulForm, _root_.map_smul]

lemma neckForm_mulForm (φ : g.D.C p → ℝ) (h : g.Form p) (j : Fin g.D.N) (b : Bool)
    (y : PlaneCoord) :
    g.neckForm p (mulForm φ h) j b y = φ (g.c.endPt p j b y) • g.neckForm p h j b y := by
  funext l
  simp [G.neckForm, G.anchored, mulForm, _root_.map_smul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense
end
