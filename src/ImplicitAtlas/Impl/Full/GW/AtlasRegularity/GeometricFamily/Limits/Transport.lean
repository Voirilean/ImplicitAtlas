import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Crossing

/-!
Transport of source fields between two nearby nodal fibres. The core is
identified by the fixed disks, a node keeps a prescribed constant, and the
collars carry prescribed neck data (Pardon arXiv:1309.2370v6, B.7).
-/

noncomputable section

open Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

/-! ### The collar coordinates -/

theorem disc_eq_exp (y : PlaneCoord) :
    disc y = Complex.exp (-(y 1 : ℂ) - 2 * Real.pi * (y 0 : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp [disc, endToDisc, Complex.exp_re]
  · simp [disc, endToDisc, Complex.exp_im]

theorem norm_disc (y : PlaneCoord) : ‖disc y‖ = Real.exp (-(y 1)) := by
  rw [disc_eq_exp, Complex.norm_eq_abs, Complex.abs_exp]
  congr 1
  simp

theorem disc_ne_zero (y : PlaneCoord) : disc y ≠ 0 := by
  rw [disc_eq_exp]
  exact Complex.exp_ne_zero _

theorem disc_eq_disc {y z : PlaneCoord} (h : disc y = disc z) :
    y 1 = z 1 ∧ ∃ n : ℤ, z 0 = y 0 + n := by
  have h1 : y 1 = z 1 := by
    have h' := congrArg norm h
    rw [norm_disc, norm_disc] at h'
    have := Real.exp_injective h'
    linarith
  refine ⟨h1, ?_⟩
  rw [disc_eq_exp, disc_eq_exp, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  apply mul_left_cancel₀ hπ
  linarith

theorem norm_eq_exp_length {a : ℂ} (ha : a ≠ 0) : ‖a‖ = Real.exp (-(6 * length a)) := by
  have h1 : -(6 * length a) = Real.log ‖a‖ := by unfold length; ring
  rw [h1, Real.exp_log (norm_pos_iff.2 ha)]

theorem eq_exp_length_twist {a : ℂ} (ha : a ≠ 0) :
    a = Complex.exp (-((6 * length a : ℝ) : ℂ) -
      2 * Real.pi * (twist a : ℂ) * Complex.I) := by
  have h1 : Real.log ‖a‖ = -(6 * length a) := by unfold length; ring
  have h2 : Complex.arg a = -(2 * Real.pi * twist a) := by
    unfold twist
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  conv_lhs => rw [← Complex.exp_log ha]
  congr 1
  rw [Complex.log, ← Complex.norm_eq_abs, h1, h2]
  push_cast
  ring

theorem disc_seam {a : ℂ} (ha : a ≠ 0) (y : PlaneCoord) : disc (seam a y) = a / disc y := by
  have h0 : (seam a y) 0 = twist a - y 0 := by simp [seam, plane]
  have h1 : (seam a y) 1 = 6 * length a - y 1 := by simp [seam, plane]
  rw [eq_div_iff (disc_ne_zero y), disc_eq_exp, disc_eq_exp y, h0, h1, ← Complex.exp_add]
  refine Eq.trans ?_ (eq_exp_length_twist ha).symm
  congr 1
  push_cast
  ring

theorem seam_one (a : ℂ) (y : PlaneCoord) : (seam a y) 1 = 6 * length a - y 1 := by
  simp [seam, plane]

theorem isOpen_wide (a : ℂ) : IsOpen (wide a) := by
  have hc : Continuous fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  show IsOpen ({y : PlaneCoord | -1/4 < y 1} ∩ {y | a = 0 ∨ y 1 < 6 * length a + 1/4})
  refine (isOpen_lt continuous_const hc).inter ?_
  by_cases h : a = 0
  · simp [h]
  · simp only [h, false_or]
    exact isOpen_lt hc continuous_const

theorem seam_mem_wide {a : ℂ} (ha : a ≠ 0) {y : PlaneCoord} (hy : y ∈ wide a) :
    seam a y ∈ wide a := by
  obtain ⟨hl, h | h⟩ := hy
  · exact absurd h ha
  · exact ⟨by rw [seam_one]; linarith, Or.inr (by rw [seam_one]; linarith)⟩

theorem exp_quarter_lt_two : Real.exp (1/4) < 2 := by
  have h := Real.add_one_le_exp (-(1/4) : ℝ)
  rw [Real.exp_neg] at h
  have hp := Real.exp_pos (1/4 : ℝ)
  have h1 : Real.exp (1/4) * (Real.exp (1/4))⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  nlinarith

theorem norm_div_disc {a : ℂ} (ha : a ≠ 0) (y : PlaneCoord) :
    ‖a / disc y‖ = Real.exp (y 1 - 6 * length a) := by
  rw [norm_div, norm_disc, norm_eq_exp_length ha, ← Real.exp_sub]
  congr 1
  ring

theorem wide_norms {a : ℂ} {y : PlaneCoord} (hy : y ∈ wide a) :
    ‖disc y‖ < 2 ∧ ‖a / disc y‖ < 2 := by
  refine ⟨?_, ?_⟩
  · rw [norm_disc]
    refine lt_trans (Real.exp_lt_exp.2 ?_) exp_quarter_lt_two
    linarith [hy.1]
  · by_cases ha : a = 0
    · simp [ha]
    · rw [norm_div_disc ha]
      refine lt_trans (Real.exp_lt_exp.2 ?_) exp_quarter_lt_two
      rcases hy.2 with h | h
      · exact absurd h ha
      · linarith

theorem box_mem {a : ℂ} (b : Bool) {y : PlaneCoord} {r : ℝ}
    (h1 : ‖disc y‖ < r) (h2 : ‖a / disc y‖ < r) : box a b y ∈ ann a r := by
  have hd := disc_ne_zero y
  cases b
  · exact ⟨div_mul_cancel₀ a hd, h2, h1⟩
  · exact ⟨mul_div_cancel₀ a hd, h1, h2⟩

theorem zero_mem_ann {a : ℂ} (ha : a = 0) {r : ℝ} (hr : 0 < r) : (0 : ℂ × ℂ) ∈ ann a r :=
  ⟨by simp [ha], by simpa using hr, by simpa using hr⟩

theorem shift_int {E : Type*} {f : PlaneCoord → E} {a : ℂ}
    (hper : ∀ y ∈ wide a, f (y + planeDir 0) = f y)
    {y z : PlaneCoord} (hy : y ∈ wide a) (h1 : y 1 = z 1) (n : ℤ) (h0 : z 0 = y 0 + n) :
    f z = f y := by
  have hmem : ∀ t : ℝ, y + t • planeDir 0 ∈ wide a := fun t => by
    have e : (y + t • planeDir 0) 1 = y 1 := by simp [planeDir]
    simpa only [wide, Set.mem_setOf_eq, e] using hy
  have hp : Function.Periodic (fun t : ℝ => f (y + t • planeDir 0)) 1 := fun t => by
    have e : y + (t + 1) • planeDir 0 = (y + t • planeDir 0) + planeDir 0 := by
      rw [add_smul, one_smul, add_assoc]
    simp only [e]
    exact hper _ (hmem t)
  have hz : z = y + (n : ℝ) • planeDir 0 := by
    ext i
    fin_cases i
    · simp [planeDir, h0]
    · simp [planeDir, h1]
  have := hp.int_mul_eq n
  simpa [hz] using this

/-! ### Facts about the node atlas -/

variable {I : Context} {g : G I}

theorem endPt_eq (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.c.endPt p j b y = g.c.pair p j (box (p.1 j) b y) :=
  ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hy).1

theorem endPt_seam (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) (ha : p.1 j ≠ 0) :
    g.c.endPt p j b y = g.c.endPt p j (!b) (seam (p.1 j) y) := by
  have h := ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hy).2.2.2.2 ha
  exact congrArg (g.D.norm p).ν h

theorem continuousOn_endPt (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N)
    (b : Bool) : ContinuousOn (g.c.endPt p j b) (wide (p.1 j)) :=
  (g.D.norm p).continuous.comp_continuousOn
    (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1.continuousOn

theorem xy_pair (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) {z : ℂ × ℂ}
    (hz : z ∈ ann (p.1 j) 2) : g.c.xy j (g.c.pair p j z).val = z :=
  ((hg.2.2.1.2 p hp).2.2 j).2.2.1 z hz

theorem pair_disjoint (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j l : Fin g.D.N}
    {z z' : ℂ × ℂ} (hz : z ∈ ann (p.1 j) 2) (hz' : z' ∈ ann (p.1 l) 2)
    (h : g.c.pair p j z = g.c.pair p l z') : j = l := by
  by_contra hne
  exact Set.disjoint_left.1 ((hg.2.2.1.2 p hp).2.1 j l hne) ⟨z, hz, rfl⟩ ⟨z', hz', h.symm⟩

theorem isOpen_disks (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    IsOpen (g.c.disks p 2) := by
  have hinv : LeftInvOn g.D.inv g.D.base g.D.Ω := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hg.1
    exact h
  have e : g.c.disks p 2 =
      Subtype.val ⁻¹' ⋃ i, g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2) := by
    ext q
    constructor
    · rintro ⟨i, z, hz, rfl⟩
      exact mem_iUnion.2 ⟨i, (p, z), ⟨hp, hz⟩, rfl⟩
    · intro hq
      obtain ⟨i, ⟨p', z⟩, ⟨hp', hz⟩, h⟩ := mem_iUnion.1 hq
      have h1 : g.D.S.P.F.proj (g.c.pos p' i z).val = g.D.base p' := (g.c.pos p' i z).property
      have h2 : g.D.S.P.F.proj q.val = g.D.base p := q.property
      have h3 : g.D.base p' = g.D.base p := by
        rw [← h1, ← h2]
        exact congrArg _ h
      have hp'' : p' ∈ g.D.Ω := hp'
      have h4 : p' = p := by rw [← hinv hp'', h3, hinv hp]
      subst h4
      exact ⟨i, z, hz, Subtype.ext h⟩
  rw [e]
  exact (isOpen_iUnion fun i => (hg.2.1.1 i).1).preimage continuous_subtype_val

/-- The middle of a collar stays away from the fixed disks. -/
theorem endPt_off (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) (h1 : 1 ≤ y 1)
    (h2 : p.1 j ≠ 0 → y 1 ≤ 6 * length (p.1 j) - 1) :
    g.c.endPt p j b y ∉ g.c.disks p 2 := by
  have inner : ∀ w ∈ wide (p.1 j), 1 < w 1 →
      (p.1 j ≠ 0 → w 1 < 6 * length (p.1 j) - 1) → g.c.endPt p j b w ∉ g.c.disks p 2 := by
    intro w hw h1 h2 hd
    have hbox : box (p.1 j) b w ∈ ann (p.1 j) (Real.exp (-1)) := by
      refine box_mem b ?_ ?_
      · rw [norm_disc]
        exact Real.exp_lt_exp.2 (by linarith)
      · by_cases ha : p.1 j = 0
        · simp [ha, Real.exp_pos]
        · rw [norm_div_disc ha]
          exact Real.exp_lt_exp.2 (by linarith [h2 ha])
    exact Set.disjoint_left.1 (hg.2.1.2 p hp).2.2.1 hd
      ⟨j, box (p.1 j) b w, hbox, (endPt_eq hg hp j b hw).symm⟩
  intro hd
  have hopen : IsOpen (wide (p.1 j) ∩ g.c.endPt p j b ⁻¹' g.c.disks p 2) :=
    (continuousOn_endPt hg hp j b).isOpen_inter_preimage (isOpen_wide _) (isOpen_disks hg hp)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen y ⟨hy, hd⟩
  have ht0 : 0 < min (ε/2) 1 := lt_min (by linarith) one_pos
  have ht1 : min (ε/2) 1 ≤ 1 := min_le_right _ _
  have htε : min (ε/2) 1 < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have mov : ∀ s : ℝ, |s| = min (ε/2) 1 → y + s • planeDir 1 ∈ ball y ε := fun s hs => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs]
    have hn : ‖planeDir 1‖ = 1 := by simp [planeDir]
    rw [hn, mul_one]
    exact htε
  have c1 : ∀ s : ℝ, (y + s • planeDir 1) 1 = y 1 + s := fun s => by simp [planeDir]
  have h4 : p.1 j ≠ 0 → 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1
  by_cases hlow : y 1 ≤ 2
  · have hm := hball (mov _ (abs_of_pos ht0))
    exact inner _ hm.1 (by rw [c1]; linarith) (fun ha => by rw [c1]; linarith [h4 ha]) hm.2
  · have hm := hball (mov (-(min (ε/2) 1)) (by rw [abs_neg, abs_of_pos ht0]))
    exact inner _ hm.1 (by rw [c1]; linarith) (fun ha => by rw [c1]; linarith [h2 ha]) hm.2

/-! ### The transported field -/

/-- Two collar points with the same image carry the same neck datum. -/
theorem neck_unique (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {h : Fin g.D.N → Bool → PlaneCoord → I.R}
    (hper : ∀ j b, ∀ y ∈ wide (p.1 j), h j b (y + planeDir 0) = h j b y)
    (hseam : ∀ j, p.1 j ≠ 0 → ∀ b, ∀ y ∈ wide (p.1 j), h j b y = h j (!b) (seam (p.1 j) y))
    {j j' : Fin g.D.N} {b b' : Bool} {y y' : PlaneCoord}
    (hy : y ∈ wide (p.1 j)) (hy' : y' ∈ wide (p.1 j'))
    (he : g.c.endPt p j b y = g.c.endPt p j' b' y') : j = j' ∧ h j b y = h j' b' y' := by
  have hm := box_mem b (wide_norms hy).1 (wide_norms hy).2
  have hm' := box_mem b' (wide_norms hy').1 (wide_norms hy').2
  rw [endPt_eq hg hp j b hy, endPt_eq hg hp j' b' hy'] at he
  have hj : j = j' := pair_disjoint hg hp hm hm' he
  subst hj
  refine ⟨rfl, ?_⟩
  have hbox : box (p.1 j) b y = box (p.1 j) b' y' := by
    have := congrArg (fun q => g.c.xy j q.val) he
    simpa only [xy_pair hg hp j hm, xy_pair hg hp j hm'] using this
  have key : ∀ b z w, z ∈ wide (p.1 j) → disc z = disc w → h j b z = h j b w := by
    intro b z w hz e
    obtain ⟨h1, n, h0⟩ := disc_eq_disc e
    exact (shift_int (hper j b) hz h1 n h0).symm
  by_cases hbb : b = b'
  · subst hbb
    refine key b y y' hy ?_
    cases b
    · exact congrArg Prod.snd hbox
    · exact congrArg Prod.fst hbox
  · have hb' : b' = !b := by
      cases b <;> cases b' <;> simp_all
    subst hb'
    have e : p.1 j / disc y = disc y' := by
      cases b
      · exact congrArg Prod.fst hbox
      · exact congrArg Prod.snd hbox
    have ha : p.1 j ≠ 0 := fun ha => by
      rw [ha, zero_div] at e
      exact disc_ne_zero y' e.symm
    rw [hseam j ha b y hy]
    exact key (!b) _ _ (seam_mem_wide ha hy) (by rw [disc_seam ha, e])

/-- The source value which the neck datum prescribes at a collar point. -/
def neckValue (g : G I) (p : g.D.P) (h : Fin g.D.N → Bool → PlaneCoord → I.R)
    (t : Fin g.D.N × Bool × PlaneCoord) : I.V :=
  (g.tube.pt (g.u p (g.c.endPt p t.1 t.2.1 t.2.2)) (g.node t.1)).symm
    ((g.nodeFrame t.1).symm (h t.1 t.2.1 t.2.2))

open Classical in
/-- Transport of a field: the disks keep their values, a node takes the
constant `cN`, and the collars take the neck data `h`. -/
def moved (g : G I) (p p' : g.D.P) (v : g.Field p) (cN : Fin g.D.N → I.R)
    (h : Fin g.D.N → Bool → PlaneCoord → I.R) : g.Field p' := fun q =>
  if h1 : ∃ t : Fin g.c.m × PlaneCoord, t.2 ∈ disk 2 ∧ q = g.c.pos p' t.1 t.2 then
    v (g.c.pos p h1.choose.1 h1.choose.2)
  else if h2 : ∃ j, p'.1 j = 0 ∧ q = g.c.pair p' j 0 then
    (g.nodeFrame h2.choose).symm (cN h2.choose)
  else if h3 : ∃ t : Fin g.D.N × Bool × PlaneCoord,
      t.2.2 ∈ wide (p'.1 t.1) ∧ q = g.c.endPt p' t.1 t.2.1 t.2.2 then
    neckValue g p' h h3.choose
  else 0

variable {p p' : g.D.P} {v : g.Field p} {cN : Fin g.D.N → I.R}
  {h : Fin g.D.N → Bool → PlaneCoord → I.R}

theorem moved_pos (hg : g.Good) (hp : p ∈ g.D.Ω) (hp' : p' ∈ g.D.Ω) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) :
    moved g p p' v cN h (g.c.pos p' i z) = v (g.c.pos p i z) := by
  have h1 : ∃ t : Fin g.c.m × PlaneCoord, t.2 ∈ disk 2 ∧ g.c.pos p' i z = g.c.pos p' t.1 t.2 :=
    ⟨(i, z), hz, rfl⟩
  rw [moved, dif_pos h1]
  obtain ⟨hw, he⟩ := h1.choose_spec
  have A := (hg.2.1.2 p' hp').2.2.2.2.1 i z hz h1.choose.1 h1.choose.2 hw
  have B := (hg.2.1.2 p hp).2.2.2.2.1 i z hz h1.choose.1 h1.choose.2 hw
  rw [← B.2 (A.1 he)]

theorem coreField_moved (hg : g.Good) (hp : p ∈ g.D.Ω) (hp' : p' ∈ g.D.Ω) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) :
    g.coreField p' (moved g p p' v cN h) i z = g.coreField p v i z := by
  unfold G.coreField
  rw [moved_pos hg hp hp' i hz]

theorem moved_node (hg : g.Good) (hp' : p' ∈ g.D.Ω) (j : Fin g.D.N) (ha : p'.1 j = 0) :
    g.nodeFrame j (moved g p p' v cN h (g.c.pair p' j 0)) = cN j := by
  have h1 : ¬∃ t : Fin g.c.m × PlaneCoord, t.2 ∈ disk 2 ∧ g.c.pair p' j 0 = g.c.pos p' t.1 t.2 := by
    rintro ⟨⟨i, z⟩, hz, e⟩
    exact Set.disjoint_left.1 (hg.2.1.2 p' hp').2.2.1
      (show g.c.pair p' j 0 ∈ g.c.disks p' 2 from ⟨i, z, hz, e.symm⟩)
      ⟨j, 0, zero_mem_ann ha (Real.exp_pos _), rfl⟩
  have h2 : ∃ l, p'.1 l = 0 ∧ g.c.pair p' j 0 = g.c.pair p' l 0 := ⟨j, ha, rfl⟩
  rw [moved, dif_neg h1, dif_pos h2]
  have hl : j = h2.choose :=
    pair_disjoint hg hp' (zero_mem_ann ha two_pos) (zero_mem_ann h2.choose_spec.1 two_pos)
      h2.choose_spec.2
  rw [← hl]
  exact LinearEquiv.apply_symm_apply _ _

theorem moved_tip (hg : g.Good) (hp : p ∈ g.D.Ω) (hp' : p' ∈ g.D.Ω)
    (i : Fin g.D.S.stab.ℓ) :
    moved g p p' v cN h (g.tip p' i) = v (g.tip p i) ∧
      g.u p' (g.tip p' i) = g.u p (g.tip p i) := by
  have hc : g.tip p' i ∈ g.c.core p' :=
    (hg.2.1.2 p' hp').2.2.2.2.2.2.2 (Fin.natAdd I.n i)
  obtain ⟨l, z, hz, e⟩ := core_subset_disks hg hp' hc
  have hz2 := disk_one_subset_two hz
  have A := (hg.2.1.2 p' hp').2.2.2.2.2.2.1 l z hz2 (Fin.natAdd I.n i)
  have B := (hg.2.1.2 p hp).2.2.2.2.2.2.1 l z hz2 (Fin.natAdd I.n i)
  have e' : g.c.pos p l z = g.tip p i :=
    Subtype.ext (B.2 (A.1 (congrArg Subtype.val e)))
  refine ⟨?_, ?_⟩
  · rw [← e, moved_pos hg hp hp' l hz2, e']
  · rw [← e, ← e', (hg.2.2.2.2.1.2.2 p' hp').2.1 l z hz2, (hg.2.2.2.2.1.2.2 p hp).2.1 l z hz2]

section Collar

variable (hper : ∀ j b, ∀ y ∈ wide (p'.1 j), h j b (y + planeDir 0) = h j b y)
  (hseam : ∀ j, p'.1 j ≠ 0 → ∀ b, ∀ y ∈ wide (p'.1 j), h j b y = h j (!b) (seam (p'.1 j) y))

include hper hseam

theorem anchored_moved_off (hg : g.Good) (hp' : p' ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy : y ∈ wide (p'.1 j))
    (hoff : ¬∃ t : Fin g.c.m × PlaneCoord,
      t.2 ∈ disk 2 ∧ g.c.endPt p' j b y = g.c.pos p' t.1 t.2) :
    g.anchored p' j b y (moved g p p' v cN h (g.c.endPt p' j b y)) = h j b y := by
  have hm := box_mem b (wide_norms hy).1 (wide_norms hy).2
  have h2 : ¬∃ l, p'.1 l = 0 ∧ g.c.endPt p' j b y = g.c.pair p' l 0 := by
    rintro ⟨l, hl, e⟩
    rw [endPt_eq hg hp' j b hy] at e
    have h0 := zero_mem_ann hl (r := 2) two_pos
    have hjl := pair_disjoint hg hp' hm h0 e
    subst hjl
    have := congrArg (fun q => g.c.xy j q.val) e
    simp only [xy_pair hg hp' j hm, xy_pair hg hp' j h0] at this
    cases b
    · exact disc_ne_zero y (congrArg Prod.snd this)
    · exact disc_ne_zero y (congrArg Prod.fst this)
  have h3 : ∃ t : Fin g.D.N × Bool × PlaneCoord, t.2.2 ∈ wide (p'.1 t.1) ∧
      g.c.endPt p' j b y = g.c.endPt p' t.1 t.2.1 t.2.2 := ⟨(j, b, y), hy, rfl⟩
  rw [moved, dif_neg hoff, dif_neg h2, dif_pos h3]
  obtain ⟨hy₂, he⟩ := h3.choose_spec
  obtain ⟨hj, hh⟩ := neck_unique hg hp' hper hseam hy hy₂ he
  rw [hh]
  revert hj he
  generalize h3.choose = t
  obtain ⟨j₂, b₂, y₂⟩ := t
  intro he hj
  dsimp only at he hj ⊢
  subst hj
  unfold G.anchored neckValue
  dsimp only
  rw [← he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem neckField_moved (hg : g.Good) (hp : p ∈ g.D.Ω) (hp' : p' ∈ g.D.Ω)
    (hnear : ∀ j b, ∀ y ∈ wide (p'.1 j), y 1 < 1 → h j b y = g.neckField p v j b y)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p'.1 j)) :
    g.neckField p' (moved g p p' v cN h) j b y = h j b y := by
  have near : ∀ j b, ∀ y ∈ wide (p'.1 j), y 1 < 1 →
      g.neckField p' (moved g p p' v cN h) j b y = h j b y := by
    intro j b y hy h1
    have hI : y 1 ∈ Ioo (-(1:ℝ)/4) 1 := ⟨hy.1, h1⟩
    by_cases hon : ∃ t : Fin g.c.m × PlaneCoord,
        t.2 ∈ disk 2 ∧ g.c.endPt p' j b y = g.c.pos p' t.1 t.2
    · obtain ⟨⟨i, z⟩, hz, e⟩ := hon
      have A := (hg.2.1.2 p' hp').2.2.2.2.2.1 i z hz j b y hI
      have B := (hg.2.1.2 p hp).2.2.2.2.2.1 i z hz j b y hI
      have e' : g.c.pos p i z = g.c.endPt p j b y := B.2 (A.1 e.symm)
      have hu : g.u p' (g.c.pos p' i z) = g.u p (g.c.pos p i z) := by
        rw [(hg.2.2.2.2.1.2.2 p' hp').2.1 i z hz, (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz]
      rw [hnear j b y hy h1]
      show g.anchored p' j b y (moved g p p' v cN h (g.c.endPt p' j b y)) =
        g.anchored p j b y (v (g.c.endPt p j b y))
      unfold G.anchored
      rw [e, moved_pos hg hp hp' i hz, hu, e']
    · exact anchored_moved_off hper hseam hg hp' j b hy hon
  by_cases h1 : y 1 < 1
  · exact near j b y hy h1
  push_neg at h1
  by_cases h2 : p'.1 j ≠ 0 → y 1 ≤ 6 * length (p'.1 j) - 1
  · exact anchored_moved_off hper hseam hg hp' j b hy
      (fun ⟨⟨i, z⟩, hz, e⟩ => endPt_off hg hp' j b hy h1 h2 ⟨i, z, hz, e.symm⟩)
  · push_neg at h2
    obtain ⟨ha, h2⟩ := h2
    have hs := seam_mem_wide ha hy
    have hs1 : (seam (p'.1 j) y) 1 < 1 := by
      rw [seam_one]
      linarith
    have e := endPt_seam hg hp' j b hy ha
    rw [hseam j ha b y hy, ← near j (!b) _ hs hs1]
    unfold G.neckField G.anchored
    rw [e]

end Collar

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
