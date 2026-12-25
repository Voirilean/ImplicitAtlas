import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.NodeCharts.Raw.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.NodeCharts.Enumeration.Basic

/-!
# Matching plumbing charts of two families at a node

Given two holomorphic nodal families `F`, `Q`, an isomorphism `e` of the central fibres over
`b` and `c`, and a node `x` of the fibre over `b`, we construct node charts on both total spaces
with the same radius whose central fibres correspond exactly under `e`, coordinates included.

The two plumbing coordinates of `Q` are corrected by one-variable biholomorphisms obtained from
the two branches of the node in the normalization.  No two-variable inverse function theorem is
needed: the correction is triangular and its inverse is explicit.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

variable {g n : ℕ}

/-- Node charts of the two families with the same radius whose central fibres correspond exactly
under the isomorphism `e`, with equal plumbing coordinates. -/
structure MatchedNodeChart (F : CurveFamilyData g n) (b : F.B) (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val) (x : (F.obj b).val.curve.C) where
  left : LocalNodeChart F b (F.realise b x).val
  right : LocalNodeChart Q c (Q.realise c (e.hom x)).val
  radius_eq : left.radius = right.radius
  mem_iff : ∀ w, (F.realise b w).val ∈ left.O ↔ (Q.realise c (e.hom w)).val ∈ right.O
  coord : ∀ w, (F.realise b w).val ∈ left.O →
    left.X (F.realise b w).val = right.X (Q.realise c (e.hom w)).val ∧
    left.Y (F.realise b w).val = right.Y (Q.realise c (e.hom w)).val

/-! ### Elementary operations on node charts -/

/-- Exchange the two plumbing coordinates. -/
def LocalNodeChart.swapXY {F : CurveFamilyData g n} {b : F.B} {p : F.T}
    (D : LocalNodeChart F b p) : LocalNodeChart F b p where
  O := D.O
  V := D.V
  radius := D.radius
  X := D.Y
  Y := D.X
  τ := D.τ
  Z a x y := D.Z a y x
  radius_pos := D.radius_pos
  openO := D.openO
  openV := D.openV
  memO := D.memO
  memV := D.memV
  holX := D.holY
  holY := D.holX
  holτ := D.holτ
  zeroX := D.zeroY
  zeroY := D.zeroX
  zeroτ := D.zeroτ
  over := D.over
  radii z hz := ⟨(D.radii z hz).2, (D.radii z hz).1⟩
  mult z hz := by rw [mul_comm]; exact D.mult z hz
  inj z hz z' hz' h h1 h2 := D.inj z hz z' hz' h h2 h1
  node z hz := (D.node z hz).trans and_comm
  inverse a ha x y hx hy hxy := by
    have h := D.inverse a ha y x hy hx (by rw [mul_comm]; exact hxy)
    exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
  holZ := by
    have hm : ContMDiff ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
        ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ω
        (fun p : (F.B × ℂ) × ℂ => ((p.1.1, p.2), p.1.2)) :=
      ((contMDiff_fst.comp contMDiff_fst).prod_mk contMDiff_snd).prod_mk
        (contMDiff_snd.comp contMDiff_fst)
    refine D.holZ.comp hm.contMDiffOn ?_
    rintro p ⟨hv, hx, hy, hxy⟩
    exact ⟨hv, hy, hx, by rw [mul_comm]; exact hxy⟩

/-- Shrink the radius of a node chart. -/
def LocalNodeChart.shrink {F : CurveFamilyData g n} {b : F.B} {p : F.T}
    (D : LocalNodeChart F b p) (r : ℝ) (hr : 0 < r) (hle : r ≤ D.radius) :
    LocalNodeChart F b p where
  O := D.O ∩ (fun z => (D.X z, D.Y z)) ⁻¹' (ball 0 r ×ˢ ball 0 r)
  V := D.V
  radius := r
  X := D.X
  Y := D.Y
  τ := D.τ
  Z := D.Z
  radius_pos := hr
  openO := (D.holX.continuousOn.prod D.holY.continuousOn).isOpen_inter_preimage D.openO
    (isOpen_ball.prod isOpen_ball)
  openV := D.openV
  memO := ⟨D.memO, by
    rw [mem_preimage, D.zeroX, D.zeroY]
    exact ⟨mem_ball_self hr, mem_ball_self hr⟩⟩
  memV := D.memV
  holX := D.holX.mono inter_subset_left
  holY := D.holY.mono inter_subset_left
  holτ := D.holτ
  zeroX := D.zeroX
  zeroY := D.zeroY
  zeroτ := D.zeroτ
  over z hz := D.over z hz.1
  radii z hz := ⟨mem_ball_zero_iff.1 hz.2.1, mem_ball_zero_iff.1 hz.2.2⟩
  mult z hz := D.mult z hz.1
  inj z hz z' hz' := D.inj z hz.1 z' hz'.1
  node z hz := D.node z hz.1
  inverse a ha x y hx hy hxy := by
    have h := D.inverse a ha x y (lt_of_lt_of_le hx hle) (lt_of_lt_of_le hy hle) hxy
    refine ⟨⟨h.1, ?_⟩, h.2⟩
    rw [mem_preimage, h.2.2.1, h.2.2.2]
    exact ⟨mem_ball_zero_iff.2 hx, mem_ball_zero_iff.2 hy⟩
  holZ := D.holZ.mono fun p hp =>
    ⟨hp.1, lt_of_lt_of_le hp.2.1 hle, lt_of_lt_of_le hp.2.2.1 hle, hp.2.2.2⟩

/-- A holomorphic change of the plumbing coordinates preserving the product up to a constant. -/
structure NodeCorrection (R : ℝ) where
  Φ : ℂ × ℂ → ℂ × ℂ
  Ψ : ℂ × ℂ → ℂ × ℂ
  G : Set (ℂ × ℂ)
  H : Set (ℂ × ℂ)
  C : ℂ
  C_ne : C ≠ 0
  openG : IsOpen G
  openH : IsOpen H
  memG : (0 : ℂ × ℂ) ∈ G
  memH : (0 : ℂ × ℂ) ∈ H
  smoothΦ : ContDiffOn ℂ ω Φ G
  smoothΨ : ContDiffOn ℂ ω Ψ H
  zeroΦ : Φ 0 = 0
  onG : ∀ p ∈ G, ‖p.1‖ < R ∧ ‖p.2‖ < R ∧ Ψ (Φ p) = p ∧ (Φ p).1 * (Φ p).2 = C * (p.1 * p.2)
  onH : ∀ q ∈ H, Ψ q ∈ G ∧ Φ (Ψ q) = q

/-- Apply a coordinate correction to a node chart. -/
def LocalNodeChart.correct {F : CurveFamilyData g n} {b : F.B} {p : F.T}
    (D : LocalNodeChart F b p) (K : NodeCorrection D.radius) (r : ℝ) (hr : 0 < r)
    (hH : ∀ x y : ℂ, ‖x‖ < r → ‖y‖ < r → (x, y) ∈ K.H) : LocalNodeChart F b p where
  O := D.O ∩ (fun z => (D.X z, D.Y z)) ⁻¹' (K.G ∩ K.Φ ⁻¹' (ball 0 r ×ˢ ball 0 r))
  V := D.V
  radius := r
  X z := (K.Φ (D.X z, D.Y z)).1
  Y z := (K.Φ (D.X z, D.Y z)).2
  τ a := K.C * D.τ a
  Z a x y := D.Z a (K.Ψ (x, y)).1 (K.Ψ (x, y)).2
  radius_pos := hr
  openO := (D.holX.continuousOn.prod D.holY.continuousOn).isOpen_inter_preimage D.openO
    (K.smoothΦ.continuousOn.isOpen_inter_preimage K.openG (isOpen_ball.prod isOpen_ball))
  openV := D.openV
  memO := ⟨D.memO, by
    have h0 : (D.X p, D.Y p) = (0 : ℂ × ℂ) := by rw [D.zeroX, D.zeroY]; rfl
    rw [mem_preimage, h0]
    refine ⟨K.memG, ?_⟩
    rw [mem_preimage, K.zeroΦ]
    exact ⟨mem_ball_self hr, mem_ball_self hr⟩⟩
  memV := D.memV
  holX := by
    have hpair : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ) ω
        (fun z => (D.X z, D.Y z)) D.O := D.holX.prod_mk_space D.holY
    exact (contMDiffOn_iff_contDiffOn.2 (contDiff_fst.comp_contDiffOn K.smoothΦ)).comp
      (hpair.mono inter_subset_left) fun z hz => hz.2.1
  holY := by
    have hpair : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ) ω
        (fun z => (D.X z, D.Y z)) D.O := D.holX.prod_mk_space D.holY
    exact (contMDiffOn_iff_contDiffOn.2 (contDiff_snd.comp_contDiffOn K.smoothΦ)).comp
      (hpair.mono inter_subset_left) fun z hz => hz.2.1
  holτ := by
    have h : ContDiff ℂ ω (fun w : ℂ => K.C * w) := contDiff_const.mul contDiff_id
    exact (contMDiff_iff_contDiff.2 h).comp_contMDiffOn D.holτ
  zeroX := by
    have h0 : (D.X p, D.Y p) = (0 : ℂ × ℂ) := by rw [D.zeroX, D.zeroY]; rfl
    show (K.Φ (D.X p, D.Y p)).1 = 0
    rw [h0, K.zeroΦ]; rfl
  zeroY := by
    have h0 : (D.X p, D.Y p) = (0 : ℂ × ℂ) := by rw [D.zeroX, D.zeroY]; rfl
    show (K.Φ (D.X p, D.Y p)).2 = 0
    rw [h0, K.zeroΦ]; rfl
  zeroτ := by show K.C * D.τ b = 0; rw [D.zeroτ, mul_zero]
  over z hz := D.over z hz.1
  radii z hz := ⟨mem_ball_zero_iff.1 hz.2.2.1, mem_ball_zero_iff.1 hz.2.2.2⟩
  mult z hz := by
    show (K.Φ (D.X z, D.Y z)).1 * (K.Φ (D.X z, D.Y z)).2 = K.C * D.τ (F.F.proj z)
    rw [(K.onG _ hz.2.1).2.2.2, D.mult z hz.1]
  inj z hz z' hz' hpr h1 h2 := by
    have hΦ : K.Φ (D.X z, D.Y z) = K.Φ (D.X z', D.Y z') := Prod.ext h1 h2
    have hp : (D.X z, D.Y z) = (D.X z', D.Y z') := by
      have h := congrArg K.Ψ hΦ
      rwa [(K.onG _ hz.2.1).2.2.1, (K.onG _ hz'.2.1).2.2.1] at h
    exact D.inj z hz.1 z' hz'.1 hpr (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  node z hz := by
    refine (D.node z hz.1).trans ⟨fun h => ?_, fun h => ?_⟩
    · have h0 : (D.X z, D.Y z) = (0 : ℂ × ℂ) := by rw [h.1, h.2]; rfl
      show (K.Φ (D.X z, D.Y z)).1 = 0 ∧ (K.Φ (D.X z, D.Y z)).2 = 0
      rw [h0, K.zeroΦ]
      exact ⟨rfl, rfl⟩
    · have h0 : K.Φ (D.X z, D.Y z) = K.Φ 0 := by
        rw [K.zeroΦ]
        exact Prod.ext h.1 h.2
      have hp : (D.X z, D.Y z) = (0 : ℂ × ℂ) := by
        have h' := congrArg K.Ψ h0
        rwa [(K.onG _ hz.2.1).2.2.1, (K.onG _ K.memG).2.2.1] at h'
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  inverse a ha x y hx hy hxy := by
    have hq := hH x y hx hy
    obtain ⟨hG, hΦ⟩ := K.onH _ hq
    have hon := K.onG _ hG
    have hprod : (K.Ψ (x, y)).1 * (K.Ψ (x, y)).2 = D.τ a := by
      have h := hon.2.2.2
      rw [hΦ] at h
      have h' : K.C * ((K.Ψ (x, y)).1 * (K.Ψ (x, y)).2) = K.C * D.τ a := h.symm.trans hxy
      exact mul_left_cancel₀ K.C_ne h'
    have hinv := D.inverse a ha _ _ hon.1 hon.2.1 hprod
    have hpair : (D.X (D.Z a (K.Ψ (x, y)).1 (K.Ψ (x, y)).2),
        D.Y (D.Z a (K.Ψ (x, y)).1 (K.Ψ (x, y)).2)) = K.Ψ (x, y) :=
      Prod.ext hinv.2.2.1 hinv.2.2.2
    refine ⟨⟨hinv.1, ?_⟩, hinv.2.1, ?_, ?_⟩
    · rw [mem_preimage, hpair]
      refine ⟨hG, ?_⟩
      rw [mem_preimage, hΦ]
      exact ⟨mem_ball_zero_iff.2 hx, mem_ball_zero_iff.2 hy⟩
    · show (K.Φ (D.X _, D.Y _)).1 = x
      rw [hpair, hΦ]
    · show (K.Φ (D.X _, D.Y _)).2 = y
      rw [hpair, hΦ]
  holZ := by
    set S : Set ((F.B × ℂ) × ℂ) :=
      {p | p.1.1 ∈ D.V ∧ ‖p.1.2‖ < r ∧ ‖p.2‖ < r ∧ p.1.2 * p.2 = K.C * D.τ p.1.1} with hS
    have hxy : ContMDiff ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ × ℂ) ω
        (fun p : (F.B × ℂ) × ℂ => (p.1.2, p.2)) :=
      (contMDiff_snd.comp contMDiff_fst).prod_mk_space contMDiff_snd
    have hmem : S ⊆ (fun p : (F.B × ℂ) × ℂ => (p.1.2, p.2)) ⁻¹' K.H := fun p hp =>
      hH _ _ hp.2.1 hp.2.2.1
    have h1 : ContMDiffOn ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
        (fun p : (F.B × ℂ) × ℂ => (K.Ψ (p.1.2, p.2)).1) S :=
      (contMDiffOn_iff_contDiffOn.2 (contDiff_fst.comp_contDiffOn K.smoothΨ)).comp
        hxy.contMDiffOn hmem
    have h2 : ContMDiffOn ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
        (fun p : (F.B × ℂ) × ℂ => (K.Ψ (p.1.2, p.2)).2) S :=
      (contMDiffOn_iff_contDiffOn.2 (contDiff_snd.comp_contDiffOn K.smoothΨ)).comp
        hxy.contMDiffOn hmem
    have ha : ContMDiff ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
        𝓘(ℂ, BaseModel g n) ω (fun p : (F.B × ℂ) × ℂ => p.1.1) :=
      contMDiff_fst.comp contMDiff_fst
    have hm := (ha.contMDiffOn.prod_mk h1).prod_mk h2
    refine D.holZ.comp hm ?_
    intro p hp
    have hq := hH p.1.2 p.2 hp.2.1 hp.2.2.1
    obtain ⟨hG, hΦ⟩ := K.onH _ hq
    have hon := K.onG _ hG
    refine ⟨hp.1, hon.1, hon.2.1, ?_⟩
    have h := hon.2.2.2
    rw [hΦ] at h
    exact mul_left_cancel₀ K.C_ne (h.symm.trans hp.2.2.2)

/-! ### One-variable germs and the triangular correction -/

/-- A germ of biholomorphism of `(ℂ, 0)`. -/
structure PlanarGerm where
  φ : PartialHomeomorph ℂ ℂ
  mem : (0 : ℂ) ∈ φ.source
  zero : φ 0 = 0
  hol : DifferentiableOn ℂ φ φ.source
  holsymm : DifferentiableOn ℂ φ.symm φ.target

theorem PlanarGerm.deriv_ne (γ : PlanarGerm) : deriv γ.φ 0 ≠ 0 := by
  have h1 : HasDerivAt γ.φ (deriv γ.φ 0) 0 :=
    (γ.hol.differentiableAt (γ.φ.open_source.mem_nhds γ.mem)).hasDerivAt
  have h0t : (0 : ℂ) ∈ γ.φ.target := by
    have := γ.φ.map_source γ.mem
    rwa [γ.zero] at this
  have h2 : HasDerivAt γ.φ.symm (deriv γ.φ.symm 0) (γ.φ 0) := by
    rw [γ.zero]
    exact (γ.holsymm.differentiableAt (γ.φ.open_target.mem_nhds h0t)).hasDerivAt
  have h3 := h2.comp (0 : ℂ) h1
  have h4 : HasDerivAt (γ.φ.symm ∘ γ.φ) 1 (0 : ℂ) := by
    refine (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [γ.φ.open_source.mem_nhds γ.mem] with t ht
    exact γ.φ.left_inv ht
  have h5 := h3.unique h4
  intro h
  rw [h, mul_zero] at h5
  exact zero_ne_one h5

private lemma match_contDiffOn {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) : ContDiffOn ℂ ω f s :=
  (hf.analyticOnNhd hs).contDiffOn hs.uniqueDiffOn

/-- The triangular correction built from two planar germs. -/
private lemma match_correction (φ ψ : PlanarGerm) (R : ℝ) (hR : 0 < R) :
    ∃ K : NodeCorrection R,
      (∀ x ∈ φ.φ.source, ‖x‖ < R → (x, (0 : ℂ)) ∈ K.G ∧ K.Φ (x, 0) = (φ.φ x, 0)) ∧
      (∀ y ∈ ψ.φ.source, ‖y‖ < R → ((0 : ℂ), y) ∈ K.G ∧ K.Φ (0, y) = (0, ψ.φ y)) := by
  set a : ℂ → ℂ := dslope φ.φ 0 with hadef
  set b : ℂ → ℂ := dslope ψ.φ 0 with hbdef
  have ha0 : a 0 ≠ 0 := by rw [hadef, dslope_same]; exact φ.deriv_ne
  have hb0 : b 0 ≠ 0 := by rw [hbdef, dslope_same]; exact ψ.deriv_ne
  have hamul : ∀ x, φ.φ x = x * a x := by
    intro x
    have h := sub_smul_dslope φ.φ 0 x
    rw [φ.zero, sub_zero, sub_zero, smul_eq_mul] at h
    exact h.symm
  have hbmul : ∀ y, ψ.φ y = y * b y := by
    intro y
    have h := sub_smul_dslope ψ.φ 0 y
    rw [ψ.zero, sub_zero, sub_zero, smul_eq_mul] at h
    exact h.symm
  have hane : ∀ x ∈ φ.φ.source, a x ≠ 0 := by
    intro x hx h
    by_cases hx0 : x = 0
    · exact ha0 (hx0 ▸ h)
    have h1 : φ.φ x = φ.φ 0 := by rw [hamul x, h, mul_zero, φ.zero]
    exact hx0 (φ.φ.injOn hx φ.mem h1)
  have hbne : ∀ y ∈ ψ.φ.source, b y ≠ 0 := by
    intro y hy h
    by_cases hy0 : y = 0
    · exact hb0 (hy0 ▸ h)
    have h1 : ψ.φ y = ψ.φ 0 := by rw [hbmul y, h, mul_zero, ψ.zero]
    exact hy0 (ψ.φ.injOn hy ψ.mem h1)
  have had : DifferentiableOn ℂ a φ.φ.source :=
    (Complex.differentiableOn_dslope (φ.φ.open_source.mem_nhds φ.mem)).2 φ.hol
  have hbd : DifferentiableOn ℂ b ψ.φ.source :=
    (Complex.differentiableOn_dslope (ψ.φ.open_source.mem_nhds ψ.mem)).2 ψ.hol
  have hac := match_contDiffOn φ.φ.open_source had
  have hbc := match_contDiffOn ψ.φ.open_source hbd
  have hφc := match_contDiffOn φ.φ.open_source φ.hol
  have hψc := match_contDiffOn ψ.φ.open_source ψ.hol
  have hφsc := match_contDiffOn φ.φ.open_target φ.holsymm
  have hψsc := match_contDiffOn ψ.φ.open_target ψ.holsymm
  set y1 : ℂ × ℂ → ℂ := fun p => p.2 * (a 0 / a p.1) with hy1
  set Φ : ℂ × ℂ → ℂ × ℂ := fun p => (φ.φ p.1 * (b 0 / b (y1 p)), ψ.φ (y1 p)) with hΦ
  set x1 : ℂ × ℂ → ℂ := fun q => q.1 * (b (ψ.φ.symm q.2) / b 0) with hx1
  set Ψ : ℂ × ℂ → ℂ × ℂ := fun q =>
    (φ.φ.symm (x1 q), ψ.φ.symm q.2 * (a (φ.φ.symm (x1 q)) / a 0)) with hΨ
  set G0 : Set (ℂ × ℂ) := (φ.φ.source ∩ ball 0 R) ×ˢ ball 0 R with hG0
  set G : Set (ℂ × ℂ) := G0 ∩ y1 ⁻¹' ψ.φ.source with hG
  set H0 : Set (ℂ × ℂ) := univ ×ˢ ψ.φ.target with hH0
  set H1 : Set (ℂ × ℂ) := H0 ∩ x1 ⁻¹' φ.φ.target with hH1
  set H : Set (ℂ × ℂ) := H1 ∩ Ψ ⁻¹' G with hH
  have hG0o : IsOpen G0 := (φ.φ.open_source.inter isOpen_ball).prod isOpen_ball
  have hfstG : MapsTo Prod.fst G0 φ.φ.source := fun p hp => hp.1.1
  have hy1c : ContDiffOn ℂ ω y1 G0 :=
    contDiff_snd.contDiffOn.mul (contDiffOn_const.div
      (hac.comp contDiff_fst.contDiffOn hfstG) fun p hp => hane _ (hfstG hp))
  have hGo : IsOpen G := hy1c.continuousOn.isOpen_inter_preimage hG0o ψ.φ.open_source
  have hH0o : IsOpen H0 := isOpen_univ.prod ψ.φ.open_target
  have hsnd : MapsTo Prod.snd H0 ψ.φ.target := fun q hq => hq.2
  have hψs : ContDiffOn ℂ ω (fun q : ℂ × ℂ => ψ.φ.symm q.2) H0 :=
    hψsc.comp contDiff_snd.contDiffOn hsnd
  have hψsm : MapsTo (fun q : ℂ × ℂ => ψ.φ.symm q.2) H0 ψ.φ.source :=
    fun q hq => ψ.φ.map_target hq.2
  have hx1c : ContDiffOn ℂ ω x1 H0 :=
    contDiff_fst.contDiffOn.mul ((hbc.comp hψs hψsm).div contDiffOn_const fun _ _ => hb0)
  have hH1o : IsOpen H1 := hx1c.continuousOn.isOpen_inter_preimage hH0o φ.φ.open_target
  have hH1sub : H1 ⊆ H0 := inter_subset_left
  have hφs : ContDiffOn ℂ ω (fun q => φ.φ.symm (x1 q)) H1 :=
    hφsc.comp (hx1c.mono hH1sub) fun q hq => hq.2
  have hφsm : MapsTo (fun q => φ.φ.symm (x1 q)) H1 φ.φ.source :=
    fun q hq => φ.φ.map_target hq.2
  have hΨc : ContDiffOn ℂ ω Ψ H1 :=
    hφs.prod ((hψs.mono hH1sub).mul ((hac.comp hφs hφsm).div contDiffOn_const fun _ _ => ha0))
  have hHo : IsOpen H := hΨc.continuousOn.isOpen_inter_preimage hH1o hGo
  have hΦc : ContDiffOn ℂ ω Φ G := by
    have hf : ContDiffOn ℂ ω (fun p : ℂ × ℂ => φ.φ p.1) G0 :=
      hφc.comp contDiff_fst.contDiffOn hfstG
    have hy : ContDiffOn ℂ ω y1 G := hy1c.mono inter_subset_left
    have hym : MapsTo y1 G ψ.φ.source := fun p hp => hp.2
    exact ((hf.mono inter_subset_left).mul
      (contDiffOn_const.div (hbc.comp hy hym) fun p hp => hbne _ (hym hp))).prod
      (hψc.comp hy hym)
  have hmemx : ∀ x ∈ φ.φ.source, ‖x‖ < R → (x, (0 : ℂ)) ∈ G := by
    intro x hx hxR
    refine ⟨⟨⟨hx, mem_ball_zero_iff.2 hxR⟩, mem_ball_self hR⟩, ?_⟩
    have h : y1 (x, 0) = 0 := by simp [hy1]
    rw [mem_preimage, h]
    exact ψ.mem
  have h0y : ∀ y : ℂ, y1 (0, y) = y := by
    intro y
    show y * (a 0 / a 0) = y
    rw [div_self ha0, mul_one]
  have hmemy : ∀ y ∈ ψ.φ.source, ‖y‖ < R → ((0 : ℂ), y) ∈ G := by
    intro y hy hyR
    refine ⟨⟨⟨φ.mem, mem_ball_self hR⟩, mem_ball_zero_iff.2 hyR⟩, ?_⟩
    rw [mem_preimage, h0y]
    exact hy
  have hΦx : ∀ x : ℂ, Φ (x, 0) = (φ.φ x, 0) := by
    intro x
    have h : y1 (x, 0) = 0 := by simp [hy1]
    show (φ.φ x * (b 0 / b (y1 (x, 0))), ψ.φ (y1 (x, 0))) = (φ.φ x, 0)
    rw [h, div_self hb0, mul_one, ψ.zero]
  have hΦy : ∀ y : ℂ, Φ (0, y) = (0, ψ.φ y) := by
    intro y
    show (φ.φ 0 * (b 0 / b (y1 (0, y))), ψ.φ (y1 (0, y))) = (0, ψ.φ y)
    rw [h0y, φ.zero, zero_mul]
  have hΦ0 : Φ 0 = 0 := by
    have h := hΦx 0
    rw [φ.zero] at h
    exact h
  have hψ0 : ψ.φ.symm 0 = 0 := by
    have h := ψ.φ.left_inv ψ.mem
    rwa [ψ.zero] at h
  have hφ0 : φ.φ.symm 0 = 0 := by
    have h := φ.φ.left_inv φ.mem
    rwa [φ.zero] at h
  have hψt : (0 : ℂ) ∈ ψ.φ.target := by
    have h := ψ.φ.map_source ψ.mem
    rwa [ψ.zero] at h
  have hφt : (0 : ℂ) ∈ φ.φ.target := by
    have h := φ.φ.map_source φ.mem
    rwa [φ.zero] at h
  have hx10 : x1 0 = 0 := by
    show (0 : ℂ) * _ = 0
    rw [zero_mul]
  have hΨ0 : Ψ 0 = 0 := by
    have h1 : φ.φ.symm (x1 0) = 0 := by rw [hx10, hφ0]
    have h2 : ψ.φ.symm (0 : ℂ × ℂ).2 = 0 := hψ0
    show (φ.φ.symm (x1 0), ψ.φ.symm (0 : ℂ × ℂ).2 * (a (φ.φ.symm (x1 0)) / a 0)) = 0
    rw [h1, h2, zero_mul]
    rfl
  have hmem0 : (0 : ℂ × ℂ) ∈ G := hmemx 0 φ.mem (by simpa using hR)
  have hmemH : (0 : ℂ × ℂ) ∈ H := by
    refine ⟨⟨⟨mem_univ _, hψt⟩, ?_⟩, ?_⟩
    · rw [mem_preimage, hx10]; exact hφt
    · rw [mem_preimage, hΨ0]; exact hmem0
  have honG : ∀ p ∈ G, ‖p.1‖ < R ∧ ‖p.2‖ < R ∧ Ψ (Φ p) = p ∧
      (Φ p).1 * (Φ p).2 = a 0 * b 0 * (p.1 * p.2) := by
    intro p hp
    have hp1 : p.1 ∈ φ.φ.source := hp.1.1.1
    have hy : y1 p ∈ ψ.φ.source := hp.2
    have hA := hane _ hp1
    have hB := hbne _ hy
    have hsy : ψ.φ.symm (Φ p).2 = y1 p := ψ.φ.left_inv hy
    have hx : x1 (Φ p) = φ.φ p.1 := by
      show (Φ p).1 * (b (ψ.φ.symm (Φ p).2) / b 0) = φ.φ p.1
      rw [hsy]
      show φ.φ p.1 * (b 0 / b (y1 p)) * (b (y1 p) / b 0) = φ.φ p.1
      field_simp
    have hsx : φ.φ.symm (x1 (Φ p)) = p.1 := by rw [hx]; exact φ.φ.left_inv hp1
    refine ⟨mem_ball_zero_iff.1 hp.1.1.2, mem_ball_zero_iff.1 hp.1.2, ?_, ?_⟩
    · show (φ.φ.symm (x1 (Φ p)), ψ.φ.symm (Φ p).2 * (a (φ.φ.symm (x1 (Φ p))) / a 0)) = p
      rw [hsx, hsy]
      refine Prod.ext rfl ?_
      show p.2 * (a 0 / a p.1) * (a p.1 / a 0) = p.2
      field_simp
    · show φ.φ p.1 * (b 0 / b (y1 p)) * ψ.φ (y1 p) = a 0 * b 0 * (p.1 * p.2)
      rw [hbmul (y1 p), hamul p.1]
      have h : y1 p = p.2 * (a 0 / a p.1) := rfl
      have e1 : p.1 * a p.1 * (b 0 / b (y1 p)) * (y1 p * b (y1 p)) = p.1 * a p.1 * b 0 * y1 p := by
        field_simp
        ring
      rw [e1, h]
      field_simp
      ring
  have honH : ∀ q ∈ H, Ψ q ∈ G ∧ Φ (Ψ q) = q := by
    intro q hq
    refine ⟨hq.2, ?_⟩
    have hq1 : q ∈ H1 := hq.1
    have hsy : ψ.φ.symm q.2 ∈ ψ.φ.source := ψ.φ.map_target hq1.1.2
    have hsx : φ.φ.symm (x1 q) ∈ φ.φ.source := φ.φ.map_target hq1.2
    have hA := hane _ hsx
    have hB := hbne _ hsy
    have hy : y1 (Ψ q) = ψ.φ.symm q.2 := by
      show ψ.φ.symm q.2 * (a (φ.φ.symm (x1 q)) / a 0) * (a 0 / a (φ.φ.symm (x1 q))) = ψ.φ.symm q.2
      field_simp
    show (φ.φ (Ψ q).1 * (b 0 / b (y1 (Ψ q))), ψ.φ (y1 (Ψ q))) = q
    rw [hy]
    refine Prod.ext ?_ (ψ.φ.right_inv hq1.1.2)
    show φ.φ (φ.φ.symm (x1 q)) * (b 0 / b (ψ.φ.symm q.2)) = q.1
    rw [φ.φ.right_inv hq1.2]
    show q.1 * (b (ψ.φ.symm q.2) / b 0) * (b 0 / b (ψ.φ.symm q.2)) = q.1
    field_simp
  exact ⟨⟨Φ, Ψ, G, H, a 0 * b 0, mul_ne_zero ha0 hb0, hGo, hHo, hmem0, hmemH, hΦc,
    hΨc.mono inter_subset_left, hΦ0, honG, honH⟩,
    fun x hx hxR => ⟨hmemx x hx hxR, hΦx x⟩, fun y hy hyR => ⟨hmemy y hy hyR, hΦy y⟩⟩

/-! ### Branches of the node in the normalization -/

/-- A holomorphically immersed injective branch of the central fibre through `p`. -/
structure NodeBranch (F : CurveFamilyData g n) (b : F.B) (p : F.T) (t0 : ℂ) (ε : ℝ)
    (R : ℂ → F.T) : Prop where
  pos : 0 < ε
  center : R t0 = p
  fibre : ∀ t ∈ ball t0 ε, F.F.proj (R t) = b
  hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω R (ball t0 ε)
  imm : ∀ t ∈ ball t0 ε, Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) R t)
  inj : InjOn R (ball t0 ε)

private lemma match_diff {F : CurveFamilyData g n} {b : F.B} {p : F.T} {t0 : ℂ} {ε : ℝ}
    {R : ℂ → F.T} (B : NodeBranch F b p t0 ε R) {O : Set F.T} (hR : MapsTo R (ball t0 ε) O)
    {X : F.T → ℂ} (hX : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω X O) :
    DifferentiableOn ℂ (fun t => X (R t)) (ball t0 ε) := by
  have h : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun t => X (R t)) (ball t0 ε) := hX.comp B.hol hR
  exact h.contDiffOn.differentiableOn le_top

private lemma match_dichotomy {F : CurveFamilyData g n} {b : F.B} {p : F.T}
    (D : LocalNodeChart F b p) {t0 : ℂ} {ε : ℝ} {R : ℂ → F.T} (B : NodeBranch F b p t0 ε R)
    (hR : MapsTo R (ball t0 ε) D.O) :
    (∀ t ∈ ball t0 ε, D.Y (R t) = 0) ∨ (∀ t ∈ ball t0 ε, D.X (R t) = 0) := by
  have hh := (match_diff B hR D.holX).analyticOnNhd isOpen_ball
  have hk := (match_diff B hR D.holY).analyticOnNhd isOpen_ball
  by_cases h : ∀ t ∈ ball t0 ε, D.X (R t) = 0
  · exact Or.inr h
  left
  push_neg at h
  obtain ⟨t1, ht1, hne⟩ := h
  have hev : (fun t => D.Y (R t)) =ᶠ[𝓝 t1] 0 := by
    have hc : ∀ᶠ t in 𝓝 t1, D.X (R t) ≠ 0 := (hh t1 ht1).continuousAt.eventually_ne hne
    filter_upwards [hc, isOpen_ball.mem_nhds ht1] with t htne ht
    have hm := D.mult (R t) (hR ht)
    rw [B.fibre t ht, D.zeroτ] at hm
    exact (mul_eq_zero.1 hm).resolve_left htne
  intro t ht
  exact hk.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball t0 ε).isPreconnected
    ht1 hev ht

/-- On a branch along which the second coordinate vanishes, the first coordinate is a local
biholomorphism. -/
private lemma match_germ {F : CurveFamilyData g n} {b : F.B} {p : F.T}
    (D : LocalNodeChart F b p) {t0 : ℂ} {ε : ℝ} {R : ℂ → F.T} (B : NodeBranch F b p t0 ε R)
    (hR : MapsTo R (ball t0 ε) D.O) (hk : ∀ t ∈ ball t0 ε, D.Y (R t) = 0) :
    ∃ e : PartialHomeomorph ℂ ℂ, t0 ∈ e.source ∧ e.source ⊆ ball t0 ε ∧
      (⇑e = fun t => D.X (R t)) ∧ DifferentiableOn ℂ e e.source ∧
      DifferentiableOn ℂ e.symm e.target := by
  set h : ℂ → ℂ := fun t => D.X (R t) with hdef
  have hd : DifferentiableOn ℂ h (ball t0 ε) := match_diff B hR D.holX
  have ha := hd.analyticOnNhd isOpen_ball
  have ht0 : t0 ∈ ball t0 ε := mem_ball_self B.pos
  have hRZ : ∀ t ∈ ball t0 ε, R t = D.Z b (h t) 0 := by
    intro t ht
    have hinv := D.inverse b D.memV (h t) 0 (D.radii _ (hR ht)).1
      (by simpa using D.radius_pos) (by rw [mul_zero, D.zeroτ])
    refine D.inj _ (hR ht) _ hinv.1 ?_ hinv.2.2.1.symm ?_
    · rw [B.fibre t ht, hinv.2.1]
    · rw [hinv.2.2.2, hk t ht]
  have hderiv : deriv h t0 ≠ 0 := by
    intro h0
    have hζ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun x => D.Z b x 0)
        (ball 0 D.radius) := by
      have hm : ContMDiff 𝓘(ℂ, ℂ) ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ω
          (fun x : ℂ => (((b, x) : F.B × ℂ), (0 : ℂ))) :=
        (contMDiff_const.prod_mk contMDiff_id).prod_mk contMDiff_const
      refine D.holZ.comp hm.contMDiffOn ?_
      intro x hx
      exact ⟨D.memV, mem_ball_zero_iff.1 hx, by simpa using D.radius_pos,
        by rw [mul_zero, D.zeroτ]⟩
    have hht0 : h t0 ∈ ball (0 : ℂ) D.radius := mem_ball_zero_iff.2 (D.radii _ (hR ht0)).1
    have hζd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (fun x => D.Z b x 0) (h t0) :=
      (hζ.contMDiffAt (isOpen_ball.mem_nhds hht0)).mdifferentiableAt le_top
    have hhd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h t0 :=
      (hd.differentiableAt (isOpen_ball.mem_nhds ht0)).mdifferentiableAt
    have heq : R =ᶠ[𝓝 t0] (fun x => D.Z b x 0) ∘ h := by
      filter_upwards [isOpen_ball.mem_nhds ht0] with t ht using hRZ t ht
    have hcomp : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) R t0 =
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (fun x => D.Z b x 0) (h t0)).comp
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h t0) := by
      rw [heq.mfderiv_eq]
      exact mfderiv_comp t0 hζd hhd
    have hzero : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h t0 (1 : ℂ) = 0 := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℂ h t0 1 = 0
      rw [fderiv_deriv]
      exact h0
    have hone : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) R t0 (1 : ℂ) =
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) R t0 (0 : ℂ) := by
      rw [map_zero, hcomp]
      refine (congrArg _ hzero).trans ?_
      exact ContinuousLinearMap.map_zero _
    exact one_ne_zero (α := ℂ) (B.imm t0 ht0 hone)
  have hsd : HasStrictDerivAt h (deriv h t0) t0 := by
    have h' := (ha t0 ht0).hasStrictFDerivAt.hasStrictDerivAt
    rwa [fderiv_deriv] at h'
  have hsf := hsd.hasStrictFDerivAt_equiv hderiv
  set e0 := hsf.toPartialHomeomorph h with he0
  have he0c : ⇑e0 = h := hsf.toPartialHomeomorph_coe
  set U : Set ℂ := ball t0 ε ∩ deriv h ⁻¹' {0}ᶜ with hUdef
  have hU : IsOpen U :=
    ha.deriv.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  set e1 := e0.restrOpen U hU with he1def
  have he1 : ⇑e1 = h := he0c
  have hsub : e1.source ⊆ ball t0 ε := fun t ht => ht.2.1
  refine ⟨e1, ⟨hsf.mem_toPartialHomeomorph_source, ht0, hderiv⟩, hsub, he1, ?_, ?_⟩
  · rw [he1]
    exact hd.mono hsub
  · intro y hy
    have hs : e1.symm y ∈ e1.source := e1.map_target hy
    have hsU : e1.symm y ∈ U := hs.2
    have hdh : HasDerivAt e1 (deriv h (e1.symm y)) (e1.symm y) := by
      rw [he1]
      exact (hd.differentiableAt (isOpen_ball.mem_nhds hsU.1)).hasDerivAt
    exact (e1.hasDerivAt_symm hy hsU.2 hdh).differentiableAt.differentiableWithinAt

/-- Two branches meeting only at the node cannot both lie on the same coordinate axis. -/
private lemma match_not_both {F : CurveFamilyData g n} {b : F.B} {p : F.T}
    (D : LocalNodeChart F b p) {t1 t2 : ℂ} {ε : ℝ} {R1 R2 : ℂ → F.T}
    (B1 : NodeBranch F b p t1 ε R1) (B2 : NodeBranch F b p t2 ε R2)
    (h1 : MapsTo R1 (ball t1 ε) D.O) (h2 : MapsTo R2 (ball t2 ε) D.O)
    (hk1 : ∀ t ∈ ball t1 ε, D.Y (R1 t) = 0) (hk2 : ∀ t ∈ ball t2 ε, D.Y (R2 t) = 0)
    (hcross : ∀ t ∈ ball t1 ε, ∀ s ∈ ball t2 ε, R1 t = R2 s → t = t1) : False := by
  obtain ⟨e1, h1s, h1b, h1c, -, -⟩ := match_germ D B1 h1 hk1
  obtain ⟨e2, h2s, h2b, h2c, -, -⟩ := match_germ D B2 h2 hk2
  have h01 : (0 : ℂ) ∈ e1.target := by
    have h := e1.map_source h1s
    rw [h1c] at h
    simpa only [B1.center, D.zeroX] using h
  have h02 : (0 : ℂ) ∈ e2.target := by
    have h := e2.map_source h2s
    rw [h2c] at h
    simpa only [B2.center, D.zeroX] using h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e1.open_target.inter e2.open_target) 0
    ⟨h01, h02⟩
  set w : ℂ := ((r / 2 : ℝ) : ℂ) with hw
  have hw0 : w ≠ 0 := by
    rw [hw, Ne, Complex.ofReal_eq_zero]
    positivity
  have hwm : w ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, hw, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hwt := hball hwm
  set t := e1.symm w with ht
  set s := e2.symm w with hs
  have hts : t ∈ e1.source := e1.map_target hwt.1
  have hss : s ∈ e2.source := e2.map_target hwt.2
  have hX1 : D.X (R1 t) = w := by
    have h := e1.right_inv hwt.1
    rwa [h1c] at h
  have hX2 : D.X (R2 s) = w := by
    have h := e2.right_inv hwt.2
    rwa [h2c] at h
  have heq : R1 t = R2 s := by
    refine D.inj _ (h1 (h1b hts)) _ (h2 (h2b hss)) ?_ (hX1.trans hX2.symm) ?_
    · rw [B1.fibre t (h1b hts), B2.fibre s (h2b hss)]
    · rw [hk1 t (h1b hts), hk2 s (h2b hss)]
  have htt := hcross t (h1b hts) s (h2b hss) heq
  apply hw0
  rw [← hX1, htt, B1.center, D.zeroX]

/-- The composite `h ∘ h'⁻¹` of two branch coordinates. -/
private def matchGerm (e e' : PartialHomeomorph ℂ ℂ) (t0 : ℂ) (h0 : t0 ∈ e.source)
    (h0' : t0 ∈ e'.source) (hz : e t0 = 0) (hz' : e' t0 = 0)
    (hd : DifferentiableOn ℂ e e.source) (hd' : DifferentiableOn ℂ e' e'.source)
    (hs : DifferentiableOn ℂ e.symm e.target) (hs' : DifferentiableOn ℂ e'.symm e'.target) :
    PlanarGerm where
  φ := e'.symm.trans e
  mem := by
    have h1 : (0 : ℂ) ∈ e'.target := by
      have h := e'.map_source h0'
      rwa [hz'] at h
    have h2 : e'.symm 0 = t0 := by
      have h := e'.left_inv h0'
      rwa [hz'] at h
    rw [PartialHomeomorph.trans_source]
    refine ⟨h1, ?_⟩
    rw [mem_preimage, h2]
    exact h0
  zero := by
    have h2 : e'.symm 0 = t0 := by
      have h := e'.left_inv h0'
      rwa [hz'] at h
    show e (e'.symm 0) = 0
    rw [h2, hz]
  hol := by
    rw [PartialHomeomorph.trans_source]
    exact hd.comp (hs'.mono inter_subset_left) fun t ht => ht.2
  holsymm := by
    rw [PartialHomeomorph.trans_target]
    exact hd'.comp (hs.mono inter_subset_left) fun t ht => ht.2

private theorem match_core (F : CurveFamilyData g n) (b : F.B) (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val) (x : (F.obj b).val.curve.C)
    (D : LocalNodeChart F b (F.realise b x).val)
    (D' : LocalNodeChart Q c (Q.realise c (e.hom x)).val)
    (W : Set F.T) (W' : Set Q.T) (hDW : D.O ⊆ W) (hD'W : D'.O ⊆ W')
    (t1 t2 : ℂ) (ε : ℝ) (R1 R2 : ℂ → F.T) (R1' R2' : ℂ → Q.T)
    (B1 : NodeBranch F b (F.realise b x).val t1 ε R1)
    (B2 : NodeBranch F b (F.realise b x).val t2 ε R2)
    (B1' : NodeBranch Q c (Q.realise c (e.hom x)).val t1 ε R1')
    (B2' : NodeBranch Q c (Q.realise c (e.hom x)).val t2 ε R2')
    (m1 : MapsTo R1 (ball t1 ε) D.O) (m2 : MapsTo R2 (ball t2 ε) D.O)
    (m1' : MapsTo R1' (ball t1 ε) D'.O) (m2' : MapsTo R2' (ball t2 ε) D'.O)
    (link1 : ∀ t ∈ ball t1 ε, ∃ w, (F.realise b w).val = R1 t ∧
      (Q.realise c (e.hom w)).val = R1' t)
    (link2 : ∀ t ∈ ball t2 ε, ∃ w, (F.realise b w).val = R2 t ∧
      (Q.realise c (e.hom w)).val = R2' t)
    (hk1 : ∀ t ∈ ball t1 ε, D.Y (R1 t) = 0) (hh2 : ∀ t ∈ ball t2 ε, D.X (R2 t) = 0)
    (hk1' : ∀ t ∈ ball t1 ε, D'.Y (R1' t) = 0) (hh2' : ∀ t ∈ ball t2 ε, D'.X (R2' t) = 0) :
    ∃ M : MatchedNodeChart F b Q c e x, M.left.O ⊆ W ∧ M.right.O ⊆ W' := by
  obtain ⟨E1, s1, b1, c1, d1, v1⟩ := match_germ D B1 m1 hk1
  obtain ⟨E1', s1', b1', c1', d1', v1'⟩ := match_germ D' B1' m1' hk1'
  obtain ⟨E2, s2, b2, c2, d2, v2⟩ := match_germ D.swapXY B2 m2 hh2
  obtain ⟨E2', s2', b2', c2', d2', v2'⟩ := match_germ D'.swapXY B2' m2' hh2'
  have z1 : E1 t1 = 0 := by rw [c1]; show D.X (R1 t1) = 0; rw [B1.center, D.zeroX]
  have z1' : E1' t1 = 0 := by rw [c1']; show D'.X (R1' t1) = 0; rw [B1'.center, D'.zeroX]
  have z2 : E2 t2 = 0 := by rw [c2]; show D.Y (R2 t2) = 0; rw [B2.center, D.zeroY]
  have z2' : E2' t2 = 0 := by rw [c2']; show D'.Y (R2' t2) = 0; rw [B2'.center, D'.zeroY]
  set φ := matchGerm E1 E1' t1 s1 s1' z1 z1' d1 d1' v1 v1' with hφ
  set ψ := matchGerm E2 E2' t2 s2 s2' z2 z2' d2 d2' v2 v2' with hψ
  obtain ⟨K, Kx, Ky⟩ := match_correction φ ψ D'.radius D'.radius_pos
  have hS : ∀ (E E' : PartialHomeomorph ℂ ℂ) (t0 : ℂ), t0 ∈ E.source → t0 ∈ E'.source →
      E t0 = 0 → ∃ r > (0 : ℝ), ∀ y : ℂ, ‖y‖ < r → y ∈ E.target ∧ E.symm y ∈ E'.source := by
    intro E E' t0 h h' hz
    have ho : IsOpen (E.target ∩ E.symm ⁻¹' E'.source) :=
      E.continuousOn_symm.isOpen_inter_preimage E.open_target E'.open_source
    have h0 : (0 : ℂ) ∈ E.target ∩ E.symm ⁻¹' E'.source := by
      have h1 : (0 : ℂ) ∈ E.target := by
        have := E.map_source h
        rwa [hz] at this
      have h2 : E.symm 0 = t0 := by
        have := E.left_inv h
        rwa [hz] at this
      refine ⟨h1, ?_⟩
      rw [mem_preimage, h2]
      exact h'
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho 0 h0
    exact ⟨r, hr, fun y hy => hball (mem_ball_zero_iff.2 hy)⟩
  obtain ⟨r1, hr1, hHr⟩ := Metric.isOpen_iff.1 K.openH 0 K.memH
  obtain ⟨r2, hr2, hS1⟩ := hS E1 E1' t1 s1 s1' z1
  obtain ⟨r3, hr3, hS2⟩ := hS E2 E2' t2 s2 s2' z2
  set r : ℝ := min r1 (min r2 (min r3 D.radius)) with hrdef
  have hr : 0 < r := lt_min hr1 (lt_min hr2 (lt_min hr3 D.radius_pos))
  have hrr1 : r ≤ r1 := min_le_left _ _
  have hrr2 : r ≤ r2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrr3 : r ≤ r3 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrD : r ≤ D.radius :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hKH : ∀ u v : ℂ, ‖u‖ < r → ‖v‖ < r → (u, v) ∈ K.H := by
    intro u v hu hv
    apply hHr
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨lt_of_lt_of_le hu hrr1, lt_of_lt_of_le hv hrr1⟩
  set L := D.shrink r hr hrD with hL
  set M := D'.correct K r hr hKH with hM
  have hLX : ∀ z, L.X z = D.X z := fun _ => rfl
  have hLY : ∀ z, L.Y z = D.Y z := fun _ => rfl
  have hMX : ∀ z, M.X z = (K.Φ (D'.X z, D'.Y z)).1 := fun _ => rfl
  have hMY : ∀ z, M.Y z = (K.Φ (D'.X z, D'.Y z)).2 := fun _ => rfl
  have Hx : ∀ u : ℂ, ‖u‖ < r → ∃ w, (F.realise b w).val ∈ L.O ∧
      (Q.realise c (e.hom w)).val ∈ M.O ∧ L.X (F.realise b w).val = u ∧
      L.Y (F.realise b w).val = 0 ∧ M.X (Q.realise c (e.hom w)).val = u ∧
      M.Y (Q.realise c (e.hom w)).val = 0 := by
    intro u hu
    obtain ⟨hut, hus⟩ := hS1 u (lt_of_lt_of_le hu hrr2)
    set t := E1.symm u with ht
    have hts : t ∈ E1.source := E1.map_target hut
    have htb : t ∈ ball t1 ε := b1 hts
    obtain ⟨w, hw, hw'⟩ := link1 t htb
    have hX : D.X (R1 t) = u := by
      have h := E1.right_inv hut
      rwa [c1] at h
    have hY : D.Y (R1 t) = 0 := hk1 t htb
    have hX' : D'.X (R1' t) = E1' t := by rw [c1']
    have hY' : D'.Y (R1' t) = 0 := hk1' t htb
    have hsrc : E1' t ∈ φ.φ.source := by
      show E1' t ∈ (E1'.symm.trans E1).source
      rw [PartialHomeomorph.trans_source]
      refine ⟨E1'.map_source hus, ?_⟩
      rw [mem_preimage, E1'.left_inv hus]
      exact hts
    have hφv : φ.φ (E1' t) = u := by
      show E1 (E1'.symm (E1' t)) = u
      rw [E1'.left_inv hus]
      exact E1.right_inv hut
    have hnorm : ‖E1' t‖ < D'.radius := by
      rw [← hX']
      exact (D'.radii _ (m1' htb)).1
    obtain ⟨hG, hΦv⟩ := Kx _ hsrc hnorm
    rw [hφv] at hΦv
    have hpair : (D'.X (R1' t), D'.Y (R1' t)) = (E1' t, 0) := by rw [hX', hY']
    have hΦp : K.Φ (D'.X (R1' t), D'.Y (R1' t)) = (u, 0) := by rw [hpair, hΦv]
    refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hw]
      refine ⟨m1 htb, ?_⟩
      rw [mem_preimage, hX, hY]
      exact ⟨mem_ball_zero_iff.2 hu, mem_ball_self hr⟩
    · rw [hw']
      refine ⟨m1' htb, ?_⟩
      rw [mem_preimage]
      refine ⟨by rw [hpair]; exact hG, ?_⟩
      rw [mem_preimage, hΦp]
      exact ⟨mem_ball_zero_iff.2 hu, mem_ball_self hr⟩
    · rw [hw, hLX, hX]
    · rw [hw, hLY, hY]
    · rw [hw', hMX, hΦp]
    · rw [hw', hMY, hΦp]
  have Hy : ∀ u : ℂ, ‖u‖ < r → ∃ w, (F.realise b w).val ∈ L.O ∧
      (Q.realise c (e.hom w)).val ∈ M.O ∧ L.X (F.realise b w).val = 0 ∧
      L.Y (F.realise b w).val = u ∧ M.X (Q.realise c (e.hom w)).val = 0 ∧
      M.Y (Q.realise c (e.hom w)).val = u := by
    intro u hu
    obtain ⟨hut, hus⟩ := hS2 u (lt_of_lt_of_le hu hrr3)
    set t := E2.symm u with ht
    have hts : t ∈ E2.source := E2.map_target hut
    have htb : t ∈ ball t2 ε := b2 hts
    obtain ⟨w, hw, hw'⟩ := link2 t htb
    have hY : D.Y (R2 t) = u := by
      have h := E2.right_inv hut
      rw [c2] at h
      exact h
    have hX : D.X (R2 t) = 0 := hh2 t htb
    have hY' : D'.Y (R2' t) = E2' t := by rw [c2']; rfl
    have hX' : D'.X (R2' t) = 0 := hh2' t htb
    have hsrc : E2' t ∈ ψ.φ.source := by
      show E2' t ∈ (E2'.symm.trans E2).source
      rw [PartialHomeomorph.trans_source]
      refine ⟨E2'.map_source hus, ?_⟩
      rw [mem_preimage, E2'.left_inv hus]
      exact hts
    have hψv : ψ.φ (E2' t) = u := by
      show E2 (E2'.symm (E2' t)) = u
      rw [E2'.left_inv hus]
      exact E2.right_inv hut
    have hnorm : ‖E2' t‖ < D'.radius := by
      rw [← hY']
      exact (D'.radii _ (m2' htb)).2
    obtain ⟨hG, hΦv⟩ := Ky _ hsrc hnorm
    rw [hψv] at hΦv
    have hpair : (D'.X (R2' t), D'.Y (R2' t)) = (0, E2' t) := by rw [hX', hY']
    have hΦp : K.Φ (D'.X (R2' t), D'.Y (R2' t)) = (0, u) := by rw [hpair, hΦv]
    refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hw]
      refine ⟨m2 htb, ?_⟩
      rw [mem_preimage, hX, hY]
      exact ⟨mem_ball_self hr, mem_ball_zero_iff.2 hu⟩
    · rw [hw']
      refine ⟨m2' htb, ?_⟩
      rw [mem_preimage]
      refine ⟨by rw [hpair]; exact hG, ?_⟩
      rw [mem_preimage, hΦp]
      exact ⟨mem_ball_self hr, mem_ball_zero_iff.2 hu⟩
    · rw [hw, hLX, hX]
    · rw [hw, hLY, hY]
    · rw [hw', hMX, hΦp]
    · rw [hw', hMY, hΦp]
  have hFp : ∀ w, F.F.proj (F.realise b w).val = b := fun w => (F.realise b w).2
  have hQp : ∀ w, Q.F.proj (Q.realise c (e.hom w)).val = c := fun w => (Q.realise c (e.hom w)).2
  have key : ∀ w, (F.realise b w).val ∈ L.O → (Q.realise c (e.hom w)).val ∈ M.O ∧
      L.X (F.realise b w).val = M.X (Q.realise c (e.hom w)).val ∧
      L.Y (F.realise b w).val = M.Y (Q.realise c (e.hom w)).val := by
    intro w hw
    have hm := L.mult _ hw
    rw [hFp w, L.zeroτ] at hm
    rcases mul_eq_zero.1 hm with hX | hY
    · obtain ⟨w0, h1, h2, h3, h4, h5, h6⟩ := Hy _ (L.radii _ hw).2
      have heq : (F.realise b w0).val = (F.realise b w).val :=
        L.inj _ h1 _ hw (by rw [hFp, hFp]) (by rw [h3, hX]) h4
      have hww : w0 = w := (F.realise b).injective (Subtype.ext heq)
      subst hww
      exact ⟨h2, by rw [h3, h5], by rw [h6]⟩
    · obtain ⟨w0, h1, h2, h3, h4, h5, h6⟩ := Hx _ (L.radii _ hw).1
      have heq : (F.realise b w0).val = (F.realise b w).val :=
        L.inj _ h1 _ hw (by rw [hFp, hFp]) h3 (by rw [h4, hY])
      have hww : w0 = w := (F.realise b).injective (Subtype.ext heq)
      subst hww
      exact ⟨h2, by rw [h5], by rw [h4, h6]⟩
  have back : ∀ w, (Q.realise c (e.hom w)).val ∈ M.O → (F.realise b w).val ∈ L.O := by
    intro w hw
    have hm := M.mult _ hw
    rw [hQp w, M.zeroτ] at hm
    rcases mul_eq_zero.1 hm with hX | hY
    · obtain ⟨w0, h1, h2, h3, h4, h5, h6⟩ := Hy _ (M.radii _ hw).2
      have heq : (Q.realise c (e.hom w0)).val = (Q.realise c (e.hom w)).val :=
        M.inj _ h2 _ hw (by rw [hQp, hQp]) (by rw [h5, hX]) h6
      have hww : w0 = w := e.hom.injective ((Q.realise c).injective (Subtype.ext heq))
      exact hww ▸ h1
    · obtain ⟨w0, h1, h2, h3, h4, h5, h6⟩ := Hx _ (M.radii _ hw).1
      have heq : (Q.realise c (e.hom w0)).val = (Q.realise c (e.hom w)).val :=
        M.inj _ h2 _ hw (by rw [hQp, hQp]) h5 (by rw [h6, hY])
      have hww : w0 = w := e.hom.injective ((Q.realise c).injective (Subtype.ext heq))
      exact hww ▸ h1
  refine ⟨⟨L, M, rfl, fun w => ⟨fun h => (key w h).1, back w⟩, fun w h => (key w h).2⟩, ?_, ?_⟩
  · exact fun z hz => hDW hz.1
  · exact fun z hz => hD'W hz.1

/-! ### The geometry of the normalization at a node -/

private lemma match_balls (Γ : NodalCurve) (a1 a2 : Γ.N) (h12 : a1 ≠ a2)
    (U : Set Γ.N) (hU : IsOpen U) (h1 : a1 ∈ U) (h2 : a2 ∈ U) :
    ∃ ε > (0 : ℝ),
      (ball (chartAt ℂ a1 a1) ε ⊆ (chartAt ℂ a1).target) ∧
      (ball (chartAt ℂ a2 a2) ε ⊆ (chartAt ℂ a2).target) ∧
      (∀ t ∈ ball (chartAt ℂ a1 a1) ε, (chartAt ℂ a1).symm t ∈ U) ∧
      (∀ t ∈ ball (chartAt ℂ a2 a2) ε, (chartAt ℂ a2).symm t ∈ U) ∧
      (∀ t ∈ ball (chartAt ℂ a1 a1) ε, ∀ s ∈ ball (chartAt ℂ a1 a1) ε,
        Γ.ν ((chartAt ℂ a1).symm t) = Γ.ν ((chartAt ℂ a1).symm s) → t = s) ∧
      (∀ t ∈ ball (chartAt ℂ a2 a2) ε, ∀ s ∈ ball (chartAt ℂ a2 a2) ε,
        Γ.ν ((chartAt ℂ a2).symm t) = Γ.ν ((chartAt ℂ a2).symm s) → t = s) ∧
      (∀ t ∈ ball (chartAt ℂ a1 a1) ε, ∀ s ∈ ball (chartAt ℂ a2 a2) ε,
        Γ.ν ((chartAt ℂ a1).symm t) = Γ.ν ((chartAt ℂ a2).symm s) → t = chartAt ℂ a1 a1) ∧
      (∀ t ∈ ball (chartAt ℂ a2 a2) ε, ∀ s ∈ ball (chartAt ℂ a1 a1) ε,
        Γ.ν ((chartAt ℂ a2).symm t) = Γ.ν ((chartAt ℂ a1).symm s) → t = chartAt ℂ a2 a2) := by
  have hfin : Γ.branchPoints.Finite := (finite_ncard_branchPoints Γ).1
  obtain ⟨V1, V2, hV1, hV2, hm1, hm2, hd⟩ := t2_separation h12
  set W1 : Set Γ.N := U ∩ V1 ∩ (Γ.branchPoints \ {a1})ᶜ with hW1
  set W2 : Set Γ.N := U ∩ V2 ∩ (Γ.branchPoints \ {a2})ᶜ with hW2
  have hW1o : IsOpen W1 := (hU.inter hV1).inter (hfin.subset diff_subset).isClosed.isOpen_compl
  have hW2o : IsOpen W2 := (hU.inter hV2).inter (hfin.subset diff_subset).isClosed.isOpen_compl
  have hchart : ∀ (a : Γ.N) (W : Set Γ.N), IsOpen W → a ∈ W → ∃ ε > (0 : ℝ),
      ball (chartAt ℂ a a) ε ⊆ (chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' W := by
    intro a W hW ha
    have ho : IsOpen ((chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' W) :=
      (chartAt ℂ a).continuousOn_symm.isOpen_inter_preimage (chartAt ℂ a).open_target hW
    refine Metric.isOpen_iff.1 ho _ ⟨mem_chart_target ℂ a, ?_⟩
    rw [mem_preimage, (chartAt ℂ a).left_inv (mem_chart_source ℂ a)]
    exact ha
  obtain ⟨ε1, hε1, hb1⟩ := hchart a1 W1 hW1o ⟨⟨h1, hm1⟩, fun h => h.2 rfl⟩
  obtain ⟨ε2, hε2, hb2⟩ := hchart a2 W2 hW2o ⟨⟨h2, hm2⟩, fun h => h.2 rfl⟩
  refine ⟨min ε1 ε2, lt_min hε1 hε2, ?_⟩
  have m1 : ∀ t ∈ ball (chartAt ℂ a1 a1) (min ε1 ε2),
      t ∈ (chartAt ℂ a1).target ∧ (chartAt ℂ a1).symm t ∈ W1 := fun t ht =>
    hb1 (ball_subset_ball (min_le_left _ _) ht)
  have m2 : ∀ t ∈ ball (chartAt ℂ a2 a2) (min ε1 ε2),
      t ∈ (chartAt ℂ a2).target ∧ (chartAt ℂ a2).symm t ∈ W2 := fun t ht =>
    hb2 (ball_subset_ball (min_le_right _ _) ht)
  have hbr : ∀ (u v : Γ.N), u ≠ v → Γ.ν u = Γ.ν v → u ∈ Γ.branchPoints := fun u v h h' =>
    ⟨v, h, h'⟩
  have honly : ∀ (a : Γ.N) (W : Set Γ.N), W ⊆ (Γ.branchPoints \ {a})ᶜ → ∀ u ∈ W,
      u ∈ Γ.branchPoints → u = a := by
    intro a W hW u hu hb
    by_contra h
    exact hW hu ⟨hb, h⟩
  have hin : ∀ (a : Γ.N) (W : Set Γ.N), W ⊆ (Γ.branchPoints \ {a})ᶜ →
      ∀ t ∈ (chartAt ℂ a).target, ∀ s ∈ (chartAt ℂ a).target,
      (chartAt ℂ a).symm t ∈ W → (chartAt ℂ a).symm s ∈ W →
      Γ.ν ((chartAt ℂ a).symm t) = Γ.ν ((chartAt ℂ a).symm s) → t = s := by
    intro a W hW t ht s hs htW hsW h
    have huv : (chartAt ℂ a).symm t = (chartAt ℂ a).symm s := by
      by_contra hne
      have h1 := honly a W hW _ htW (hbr _ _ hne h)
      have h2 := honly a W hW _ hsW (hbr _ _ (Ne.symm hne) h.symm)
      exact hne (h1.trans h2.symm)
    have h' := congrArg (chartAt ℂ a) huv
    rwa [(chartAt ℂ a).right_inv ht, (chartAt ℂ a).right_inv hs] at h'
  have s1 : W1 ⊆ (Γ.branchPoints \ {a1})ᶜ := inter_subset_right
  have s2 : W2 ⊆ (Γ.branchPoints \ {a2})ᶜ := inter_subset_right
  have hcross : ∀ (a a' : Γ.N) (W : Set Γ.N), W ⊆ (Γ.branchPoints \ {a})ᶜ →
      ∀ t ∈ (chartAt ℂ a).target, ∀ v : Γ.N, (chartAt ℂ a).symm t ∈ W →
      (chartAt ℂ a).symm t ≠ v → Γ.ν ((chartAt ℂ a).symm t) = Γ.ν v → t = chartAt ℂ a a := by
    intro a _ W hW t ht v htW hne h
    have h1 := honly a W hW _ htW (hbr _ _ hne h)
    have h' := congrArg (chartAt ℂ a) h1
    rwa [(chartAt ℂ a).right_inv ht] at h'
  refine ⟨fun t ht => (m1 t ht).1, fun t ht => (m2 t ht).1, fun t ht => (m1 t ht).2.1.1,
    fun t ht => (m2 t ht).2.1.1, ?_, ?_, ?_, ?_⟩
  · intro t ht s hs h
    exact hin a1 W1 s1 t (m1 t ht).1 s (m1 s hs).1 (m1 t ht).2 (m1 s hs).2 h
  · intro t ht s hs h
    exact hin a2 W2 s2 t (m2 t ht).1 s (m2 s hs).1 (m2 t ht).2 (m2 s hs).2 h
  · intro t ht s hs h
    refine hcross a1 a2 W1 s1 t (m1 t ht).1 _ (m1 t ht).2 (fun hne => ?_) h
    exact Set.disjoint_left.1 hd (m1 t ht).2.1.2 (hne ▸ (m2 s hs).2.1.2)
  · intro t ht s hs h
    refine hcross a2 a1 W2 s2 t (m2 t ht).1 _ (m2 t ht).2 (fun hne => ?_) h
    exact Set.disjoint_left.1 hd (hne ▸ (m1 s hs).2.1.2) (m2 t ht).2.1.2

/-- A holomorphic map which is real immersive is complex immersive. -/
private lemma match_complex_injective {E F' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F' N] (f : M → N) (x : M)
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F') f x)
    (hr : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F') f x)) :
    Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F') f x) := by
  have hc := h.hasMFDerivAt
  set L : E →L[ℂ] F' := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F') f x with hL
  have hr' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F') f x (L.restrictScalars ℝ) := by
    refine ⟨hc.1, ?_⟩
    have h2 := hc.2
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      Set.range_id] at h2 ⊢
    exact h2.restrictScalars ℝ
  rw [hr'.mfderiv] at hr
  exact hr

private lemma match_normalization (F : CurveFamilyData g n) (b : F.B) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
        (fun a => (F.realise b ((F.obj b).val.curve.ν a)).val) ∧
      ∀ a, Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n)
        (fun a => (F.realise b ((F.obj b).val.curve.ν a)).val) a) := by
  have heq : (fun a => (F.realise b ((F.obj b).val.curve.ν a)).val) =
      (fun z => ((F.geom.norm b).ν z).val) ∘ (F.norm b) := by
    funext a
    exact congrArg Subtype.val (F.descent b a)
  rw [heq]
  have hν : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun z => ((F.geom.norm b).ν z).val) :=
    F.holNorm b
  have hω : (1 : WithTop ℕ∞) ≤ ω := le_top
  refine ⟨hν.comp (F.norm b).contMDiff, fun a => ?_⟩
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n)
      (fun z => ((F.geom.norm b).ν z).val) (F.norm b a) := (hν.mdifferentiable hω) _
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b) a :=
    ((F.norm b).contMDiff.mdifferentiable hω) _
  have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b).symm (F.norm b a) :=
    ((F.norm b).symm.contMDiff.mdifferentiable hω) _
  have hinj2 : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b) a) := by
    have hid : (F.norm b).symm ∘ (F.norm b) = id := by
      funext z
      exact (F.norm b).symm_apply_apply z
    have h := mfderiv_comp a h3 h2
    rw [hid, mfderiv_id] at h
    intro u v huv
    have hu := congrArg (fun L : ℂ →L[ℂ] ℂ => L u) h
    have hv := congrArg (fun L : ℂ →L[ℂ] ℂ => L v) h
    refine hu.trans (Eq.trans ?_ hv.symm)
    exact congrArg (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b).symm (F.norm b a)) huv
  have hinj1 := match_complex_injective (fun z => ((F.geom.norm b).ν z).val) (F.norm b a) h1
    ((F.geom.norm b).immersion (F.norm b a))
  rw [mfderiv_comp a h1 h2]
  exact hinj1.comp hinj2

private lemma match_branch (F : CurveFamilyData g n) (b : F.B) (p : F.T)
    {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (P : M → F.T) (hP : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω P)
    (hPi : ∀ a, Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) P a))
    (hfib : ∀ a, F.F.proj (P a) = b) (a : M) (hp : P a = p) (ε : ℝ) (hε : 0 < ε)
    (ht : ball (chartAt ℂ a a) ε ⊆ (chartAt ℂ a).target)
    (hinj : ∀ t ∈ ball (chartAt ℂ a a) ε, ∀ s ∈ ball (chartAt ℂ a a) ε,
      P ((chartAt ℂ a).symm t) = P ((chartAt ℂ a).symm s) → t = s) :
    NodeBranch F b p (chartAt ℂ a a) ε (fun t => P ((chartAt ℂ a).symm t)) := by
  have hω : (1 : WithTop ℕ∞) ≤ ω := le_top
  refine ⟨hε, ?_, fun t _ => hfib _, ?_, ?_, ?_⟩
  · show P ((chartAt ℂ a).symm (chartAt ℂ a a)) = p
    rw [(chartAt ℂ a).left_inv (mem_chart_source ℂ a), hp]
  · exact hP.comp_contMDiffOn (contMDiffOn_chart_symm.mono ht)
  · intro t htb
    have hc : (chartAt ℂ a).MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) := mdifferentiable_chart a
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) P ((chartAt ℂ a).symm t) :=
      (hP.mdifferentiable hω) _
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ a).symm t :=
      hc.mdifferentiableAt_symm (ht htb)
    have hcomp := mfderiv_comp t h1 h2
    show Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (P ∘ (chartAt ℂ a).symm) t)
    rw [hcomp]
    exact (hPi _).comp (hc.symm.mfderiv_injective (ht htb))
  · intro t htb s hsb h
    exact hinj t htb s hsb h

/-- Matched node charts of two families at a node of the central fibre. -/
theorem exists_matched_local_node :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
      (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      ∀ x : (F.obj b).val.curve.C, x ∈ (F.obj b).val.curve.nodes →
      ∀ (W : Set F.T) (W' : Set Q.T), IsOpen W → IsOpen W' →
        (F.realise b x).val ∈ W → (Q.realise c (e.hom x)).val ∈ W' →
      ∃ D : MatchedNodeChart F b Q c e x, D.left.O ⊆ W ∧ D.right.O ⊆ W' := by
  intro g n hg F b Q c e x hx W W' hW hW' hxW hxW'
  have hxnode := hx
  obtain ⟨a1, a2, h12, ha1, ha2⟩ := hx
  have hx' : e.hom x ∈ (Q.obj c).val.curve.nodes :=
    ⟨e.lift a1, e.lift a2, fun h => h12 (e.lift.injective h),
      by rw [← e.hom_ν, ha1], by rw [← e.hom_ν, ha2]⟩
  have hp := (not_mem_smoothLocus_iff_mem_nodes F b x).2 hxnode
  have hp' := (not_mem_smoothLocus_iff_mem_nodes Q c (e.hom x)).2 hx'
  obtain ⟨D, hDW⟩ := exists_local_node_chart g n hg F b _ (F.realise b x).2 hp W hW hxW
  obtain ⟨D', hD'W⟩ :=
    exists_local_node_chart g n hg Q c _ (Q.realise c (e.hom x)).2 hp' W' hW' hxW'
  set P : (F.obj b).val.curve.N → F.T :=
    fun a => (F.realise b ((F.obj b).val.curve.ν a)).val with hPdef
  set P' : (F.obj b).val.curve.N → Q.T :=
    fun a => (Q.realise c (e.hom ((F.obj b).val.curve.ν a))).val with hP'def
  obtain ⟨hP, hPi⟩ := match_normalization F b
  obtain ⟨hQ, hQi⟩ := match_normalization Q c
  have hP'eq : P' = (fun a => (Q.realise c ((Q.obj c).val.curve.ν a)).val) ∘ e.lift := by
    funext a
    show (Q.realise c (e.hom ((F.obj b).val.curve.ν a))).val = _
    rw [e.hom_ν]
    rfl
  have hω : (1 : WithTop ℕ∞) ≤ ω := le_top
  have hP' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω P' := by
    rw [hP'eq]
    exact hQ.comp e.lift.contMDiff
  have hP'i : ∀ a, Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) P' a) := by
    intro a
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n)
        (fun a => (Q.realise c ((Q.obj c).val.curve.ν a)).val) (e.lift a) :=
      (hQ.mdifferentiable hω) _
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.lift a :=
      (e.lift.contMDiff.mdifferentiable hω) _
    have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.lift.symm (e.lift a) :=
      (e.lift.symm.contMDiff.mdifferentiable hω) _
    have hinj2 : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.lift a) := by
      have hid : e.lift.symm ∘ e.lift = id := by
        funext z
        exact e.lift.symm_apply_apply z
      have h := mfderiv_comp a h3 h2
      rw [hid, mfderiv_id] at h
      intro u v huv
      have hu := congrArg (fun L : ℂ →L[ℂ] ℂ => L u) h
      have hv := congrArg (fun L : ℂ →L[ℂ] ℂ => L v) h
      refine hu.trans (Eq.trans ?_ hv.symm)
      exact congrArg (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.lift.symm (e.lift a)) huv
    rw [hP'eq, mfderiv_comp a h1 h2]
    exact (hQi _).comp hinj2
  have hPfib : ∀ a, F.F.proj (P a) = b := fun a => (F.realise b _).2
  have hP'fib : ∀ a, Q.F.proj (P' a) = c := fun a => (Q.realise c _).2
  have hPsep : ∀ a a', P a = P a' → (F.obj b).val.curve.ν a = (F.obj b).val.curve.ν a' :=
    fun a a' h => (F.realise b).injective (Subtype.ext h)
  have hP'sep : ∀ a a', P' a = P' a' → (F.obj b).val.curve.ν a = (F.obj b).val.curve.ν a' :=
    fun a a' h => e.hom.injective ((Q.realise c).injective (Subtype.ext h))
  have hPa : ∀ a, (F.obj b).val.curve.ν a = x → P a = (F.realise b x).val := by
    intro a ha
    show (F.realise b ((F.obj b).val.curve.ν a)).val = _
    rw [ha]
  have hP'a : ∀ a, (F.obj b).val.curve.ν a = x → P' a = (Q.realise c (e.hom x)).val := by
    intro a ha
    show (Q.realise c (e.hom ((F.obj b).val.curve.ν a))).val = _
    rw [ha]
  set U : Set (F.obj b).val.curve.N := P ⁻¹' D.O ∩ P' ⁻¹' D'.O with hUdef
  have hU : IsOpen U :=
    (D.openO.preimage hP.continuous).inter (D'.openO.preimage hP'.continuous)
  have hUm : ∀ a, (F.obj b).val.curve.ν a = x → a ∈ U := by
    intro a ha
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, hPa a ha]; exact D.memO
    · rw [mem_preimage, hP'a a ha]; exact D'.memO
  obtain ⟨ε, hε, t1, t2, u1, u2, i1, i2, x12, x21⟩ :=
    match_balls (F.obj b).val.curve a1 a2 h12 U hU (hUm a1 ha1) (hUm a2 ha2)
  have B1 := match_branch F b _ P hP hPi hPfib a1 (hPa a1 ha1) ε hε t1
    fun t ht s hs h => i1 t ht s hs (hPsep _ _ h)
  have B2 := match_branch F b _ P hP hPi hPfib a2 (hPa a2 ha2) ε hε t2
    fun t ht s hs h => i2 t ht s hs (hPsep _ _ h)
  have B1' := match_branch Q c _ P' hP' hP'i hP'fib a1 (hP'a a1 ha1) ε hε t1
    fun t ht s hs h => i1 t ht s hs (hP'sep _ _ h)
  have B2' := match_branch Q c _ P' hP' hP'i hP'fib a2 (hP'a a2 ha2) ε hε t2
    fun t ht s hs h => i2 t ht s hs (hP'sep _ _ h)
  have m1 : MapsTo (fun t => P ((chartAt ℂ a1).symm t)) (ball (chartAt ℂ a1 a1) ε) D.O :=
    fun t ht => (u1 t ht).1
  have m2 : MapsTo (fun t => P ((chartAt ℂ a2).symm t)) (ball (chartAt ℂ a2 a2) ε) D.O :=
    fun t ht => (u2 t ht).1
  have m1' : MapsTo (fun t => P' ((chartAt ℂ a1).symm t)) (ball (chartAt ℂ a1 a1) ε) D'.O :=
    fun t ht => (u1 t ht).2
  have m2' : MapsTo (fun t => P' ((chartAt ℂ a2).symm t)) (ball (chartAt ℂ a2 a2) ε) D'.O :=
    fun t ht => (u2 t ht).2
  have link : ∀ a : (F.obj b).val.curve.N, ∃ w, (F.realise b w).val = P a ∧
      (Q.realise c (e.hom w)).val = P' a := fun a => ⟨_, rfl, rfl⟩
  have c12 : ∀ t ∈ ball (chartAt ℂ a1 a1) ε, ∀ s ∈ ball (chartAt ℂ a2 a2) ε,
      P ((chartAt ℂ a1).symm t) = P ((chartAt ℂ a2).symm s) → t = chartAt ℂ a1 a1 :=
    fun t ht s hs h => x12 t ht s hs (hPsep _ _ h)
  have c12' : ∀ t ∈ ball (chartAt ℂ a1 a1) ε, ∀ s ∈ ball (chartAt ℂ a2 a2) ε,
      P' ((chartAt ℂ a1).symm t) = P' ((chartAt ℂ a2).symm s) → t = chartAt ℂ a1 a1 :=
    fun t ht s hs h => x12 t ht s hs (hP'sep _ _ h)
  -- the two branches of each family lie on different coordinate axes
  have hF : ((∀ t ∈ ball (chartAt ℂ a1 a1) ε, D.Y (P ((chartAt ℂ a1).symm t)) = 0) ∧
        (∀ t ∈ ball (chartAt ℂ a2 a2) ε, D.X (P ((chartAt ℂ a2).symm t)) = 0)) ∨
      ((∀ t ∈ ball (chartAt ℂ a1 a1) ε, D.X (P ((chartAt ℂ a1).symm t)) = 0) ∧
        (∀ t ∈ ball (chartAt ℂ a2 a2) ε, D.Y (P ((chartAt ℂ a2).symm t)) = 0)) := by
    rcases match_dichotomy D B1 m1 with h1 | h1 <;>
      rcases match_dichotomy D B2 m2 with h2 | h2
    · exact (match_not_both D B1 B2 m1 m2 h1 h2 c12).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (match_not_both D.swapXY B1 B2 m1 m2 h1 h2 c12).elim
  have hQ' : ∃ E : LocalNodeChart Q c (Q.realise c (e.hom x)).val, E.O = D'.O ∧
      (((∀ t ∈ ball (chartAt ℂ a1 a1) ε, E.Y (P' ((chartAt ℂ a1).symm t)) = 0) ∧
        (∀ t ∈ ball (chartAt ℂ a2 a2) ε, E.X (P' ((chartAt ℂ a2).symm t)) = 0)) ∧
      ((∀ t ∈ ball (chartAt ℂ a1 a1) ε, D.Y (P ((chartAt ℂ a1).symm t)) = 0) →
        True)) := by
    rcases match_dichotomy D' B1' m1' with h1 | h1 <;>
      rcases match_dichotomy D' B2' m2' with h2 | h2
    · exact (match_not_both D' B1' B2' m1' m2' h1 h2 c12').elim
    · exact ⟨D', rfl, ⟨h1, h2⟩, fun _ => trivial⟩
    · exact ⟨D'.swapXY, rfl, ⟨h1, h2⟩, fun _ => trivial⟩
    · exact (match_not_both D'.swapXY B1' B2' m1' m2' h1 h2 c12').elim
  obtain ⟨E', hE'O, ⟨hk1', hh2'⟩, -⟩ := hQ'
  have hE'W : E'.O ⊆ W' := hE'O ▸ hD'W
  have n1' : MapsTo (fun t => P' ((chartAt ℂ a1).symm t)) (ball (chartAt ℂ a1 a1) ε) E'.O :=
    hE'O.symm ▸ m1'
  have n2' : MapsTo (fun t => P' ((chartAt ℂ a2).symm t)) (ball (chartAt ℂ a2 a2) ε) E'.O :=
    hE'O.symm ▸ m2'
  rcases hF with ⟨hk1, hh2⟩ | ⟨hh1, hk2⟩
  · exact match_core F b Q c e x D E' W W' hDW hE'W _ _ ε _ _ _ _ B1 B2 B1' B2' m1 m2 n1' n2'
      (fun t _ => link _) (fun t _ => link _) hk1 hh2 hk1' hh2'
  · exact match_core F b Q c e x D.swapXY E' W W' hDW hE'W _ _ ε _ _ _ _ B1 B2 B1' B2'
      m1 m2 n1' n2' (fun t _ => link _) (fun t _ => link _) hh1 hk2 hk1' hh2'

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
