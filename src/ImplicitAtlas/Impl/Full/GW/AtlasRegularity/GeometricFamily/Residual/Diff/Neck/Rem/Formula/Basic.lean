import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Formula.Base

/-!
# The neck/end remainder is the second-order remainder of a local one-jet operator

Proves `ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem.UniformNeckRemFormula`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical Manifold

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Formula.Basic

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Formula

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {I : Context}

private lemma mem_exp2Dom {g : G I} {w : W g} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) {η : (w.f p).X} (hdom : η ∈ w.dom p) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hval : valid (p.1 j) (y 1)) :
    (flatPlane g p j b y, g.neckField p (w.fld p η) j b y) ∈ exp2Dom g j := by
  have hpre := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hpre1 : g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (flatPlane g p j b y) := hpre.1
  have htar1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, flatPlane g p j b y⟩ hpre.2.1).1
  have htar1' := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1).1
  have hpt_inv : g.tube.pt (g.node j) (g.tube.exp (g.node j) (flatPlane g p j b y))
      ((g.nodeFrame j).symm (g.neckField p (w.fld p η) j b y)) =
      w.fld p η (g.c.endPt p j b y) := by
    rw [G.neckField, G.anchored, LinearEquiv.symm_apply_apply, hpre1]
    exact (((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1').2.2.2 _).1)
  refine ⟨hpre.2.1, ?_⟩
  rw [hpt_inv, ← hpre1]
  exact hdom.2.2.1 (g.c.endPt p j b y)

private lemma neckForm_remForm {g : G I} (w : W g) (p : g.D.P) (ξ h : (w.f p).X)
    (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) :
    g.neckForm p (remForm w p ξ h) j b y =
      g.neckForm p (w.form p ((w.f p).F (ξ + h))) j b y -
        g.neckForm p (w.form p ((w.f p).F ξ)) j b y -
          g.neckForm p (diffForm w p ξ h) j b y := by
  funext l
  simp only [G.neckForm, G.anchored, remForm, map_sub, Pi.sub_apply]

private lemma form_neg {g : G I} {w : W g} {p : g.D.P} (hsp : w.SpacesAt p) (η : (w.f p).H)
    (z : g.D.Riem p) (v : ℂ) : w.form p η z (-v) = -w.form p η z v := by
  obtain ⟨l, hl⟩ := ((hsp.2.2.2.1 η).1 z).1
  rw [hl, map_neg]

private lemma remForm_neg {g : G I} {w : W g} {p : g.D.P} (hsp : w.SpacesAt p)
    (ξ h : (w.f p).X) (z : g.D.Riem p) (v : ℂ) :
    remForm w p ξ h z (-v) = -remForm w p ξ h z v := by
  have hd : diffForm w p ξ h z (-v) = -diffForm w p ξ h z v := by
    unfold diffForm
    have hfun : (fun t : ℝ => w.form p ((w.f p).F (ξ + t • h)) z (-v)) =
        fun t : ℝ => -(w.form p ((w.f p).F (ξ + t • h)) z v) :=
      funext fun t => form_neg hsp _ z v
    rw [hfun, deriv.neg]
  unfold remForm
  rw [form_neg hsp, form_neg hsp, hd]
  abel

private lemma cylSq_continuousOn {ι : Type} [Fintype ι] {src : Bool} {k : ℕ} {δ : ℝ} {a : ℂ}
    {f : Bool → PlaneCoord → ι → ℝ} {v : ι → ℝ} {r : ℝ} (h : CylSq src k δ a f v r)
    (b : Bool) (hb : a = 0 ∨ b = true) : ContinuousOn (f b) {y | valid a (y 1)} := by
  by_cases ha : a = 0
  · simp only [CylSq, ha, ↓reduceIte] at h
    obtain ⟨x, y, hx, hy, -⟩ := h
    rw [ha]
    cases b
    · exact hy.1
    · exact hx.1
  · have hbt : b = true := hb.resolve_left ha
    subst hbt
    simp only [CylSq, ha, ↓reduceIte] at h
    obtain ⟨c, hc⟩ := h
    exact hc.1

private lemma strip_eq_interior (a : ℂ) :
    (if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)).region.strip =
      AtlasFamilyNeck.interior a := by
  by_cases ha : a = 0 <;> ext y <;>
    simp [ha, PieceKind.region, CylinderRegion.strip, AtlasFamilyNeck.interior]

private lemma interior_open (a : ℂ) : IsOpen (AtlasFamilyNeck.interior a) := by
  rw [← strip_eq_interior]
  exact CylinderRegion.isOpen_strip _

private lemma interior_valid {a : ℂ} {y : PlaneCoord} (hy : y ∈ AtlasFamilyNeck.interior a) :
    valid a (y 1) :=
  ⟨hy.1.le, hy.2.imp id le_of_lt⟩

private lemma interior_add {a : ℂ} {y : PlaneCoord} (hy : y ∈ AtlasFamilyNeck.interior a) :
    y + planeDir 0 ∈ AtlasFamilyNeck.interior a := by
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
  change 0 < (y + planeDir 0) 1 ∧ (a = 0 ∨ (y + planeDir 0) 1 < 6 * length a)
  rw [h1]
  exact hy

private lemma fderiv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set PlaneCoord} (hs : IsOpen s) (φ : PlaneCoord → E)
    (h : ∀ z ∈ s, φ (z + planeDir 0) = φ z) {y : PlaneCoord} (hy : y ∈ s) :
    fderiv ℝ φ (y + planeDir 0) = fderiv ℝ φ y := by
  have hev : (fun z => φ (z + planeDir 0)) =ᶠ[𝓝 y] φ := by
    filter_upwards [hs.mem_nhds hy] with z hz using h z hz
  rw [← fderiv_comp_add_right (planeDir 0), hev.fderiv_eq]

private lemma neckField_differentiableAt {g : G I} {w : W g} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (η : (w.f p).X) (j : Fin g.D.N) (b : Bool)
    (hb : p.1 j = 0 ∨ b = true) {y : PlaneCoord} (hval : valid (p.1 j) (y 1)) :
    DifferentiableAt ℝ (g.neckField p (w.fld p η) j b) y := by
  have hk2 : 1 ≤ g.D.k - 2 := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  exact (neckField_contDiffAt_valid hg hp (hsp.2.2.1 η) j b hb hval).differentiableAt
    (by exact_mod_cast hk2)

/-- The formula on the pieces where the one-jet formulas are available directly. -/
private lemma remForm_eq_remOp {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (heq : w.EquationAt p) {ξ h : (w.f p).X}
    (hξ : ξ ∈ w.dom p) (hξh : ξ + h ∈ w.dom p)
    (hline : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ξ + t • h ∈ w.dom p)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    {y : PlaneCoord} (hval : valid (p.1 j) (y 1)) :
    g.neckForm p (remForm w p ξ h) j b y =
      remOp (psi g j)
        (flatPlane g p j b y, fderiv ℝ (flatPlane g p j b) y)
        (g.neckField p (w.fld p ξ) j b y, fderiv ℝ (g.neckField p (w.fld p ξ) j b) y)
        (g.neckField p (w.fld p h) j b y, fderiv ℝ (g.neckField p (w.fld p h) j b) y) := by
  have hdu := neckField_differentiableAt hg hp hsp ξ j b hb hval
  have hdv := neckField_differentiableAt hg hp hsp h j b hb hval
  have hq : (flatPlane g p j b y, g.neckField p (w.fld p ξ) j b y) ∈ exp2Dom g j :=
    mem_exp2Dom hg hp hξ j b hval
  have hadd : g.neckField p (w.fld p (ξ + h)) j b =
      fun z => g.neckField p (w.fld p ξ) j b z + g.neckField p (w.fld p h) j b z := by
    funext z
    simp only [G.neckField, G.anchored, _root_.map_add, Pi.add_apply]
  have hfd : fderiv ℝ (g.neckField p (w.fld p (ξ + h)) j b) y =
      fderiv ℝ (g.neckField p (w.fld p ξ) j b) y +
        fderiv ℝ (g.neckField p (w.fld p h) j b) y := by
    rw [hadd]
    exact fderiv_add hdu hdv
  rw [neckForm_remForm]
  funext l
  obtain ⟨a, i⟩ := l
  simp only [Pi.sub_apply, remOp]
  rw [neckForm_eq_nform2_valid hg hp hsp heq hξh j b hb hval a i,
    neckForm_eq_nform2_valid hg hp hsp heq hξ j b hb hval a i,
    neckForm_diffForm_eq hg hp hsp heq hline j b hb hval a i,
    fderiv_psi_apply hg j _ hq, hfd, hadd]
  rfl

theorem proved : UniformNeckRemFormula := by
  intro I g w hg hw
  obtain ⟨K, ρ, hρ, hK, hKev⟩ := base_jets g hg
  obtain ⟨R1, hR1, hex⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.Basic.proved
      I g w hg hw
  rcases hw.2.2.2.2.1 with ⟨C_emb, r₀, _, hr₀_pos, hemb⟩
  have hΩ : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨min R1 (r₀ / 2), psi g, lt_min hR1 (half_pos hr₀_pos), K, psiDom g, ρ, hρ,
    fun j => ⟨(hK j).1, psiDom_open hg j, (hK j).2, psi_smooth hg j⟩, ?_⟩
  filter_upwards [hΩ, hemb, hw.2.2.2.2.2, hex, hKev] with p hp hemb_p hgood hex_p hKp
  refine ⟨hKp, ?_⟩
  intro ξ hξ h hh j b kind x u v
  have hsp : w.SpacesAt p := hgood.1
  have heq : w.EquationAt p := hgood.2.1
  have hξr : ‖ξ‖ ≤ r₀ / 2 := hξ.trans (min_le_right _ _)
  have hhr : ‖h‖ ≤ r₀ / 2 := hh.trans (min_le_right _ _)
  have hξd : ξ ∈ w.dom p := (hemb_p ξ).1 (by linarith)
  have hξhd : ξ + h ∈ w.dom p := (hemb_p _).1 ((norm_add_le _ _).trans (by linarith))
  have hline : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ξ + t • h ∈ w.dom p := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have ht1 : ‖t‖ ≤ 1 := (mem_ball_zero_iff.1 ht).le
    refine (hemb_p _).1 ((norm_add_le _ _).trans ?_)
    rw [norm_smul]
    have := mul_le_mul ht1 hhr (norm_nonneg h) zero_le_one
    linarith
  obtain ⟨bd, hbd⟩ := hex_p ξ (hξ.trans (min_le_left _ _)) h
  -- the pieces with direct formulas
  have hcont : ∀ b' : Bool, (p.1 j = 0 ∨ b' = true) →
      ContinuousOn (g.neckForm p (remForm w p ξ h) j b') {y | valid (p.1 j) (y 1)} := by
    intro b' hb'
    have hc : ∀ η : (w.f p).X,
        ContinuousOn (g.neckForm p (w.form p ((w.f p).F η)) j b') {y | valid (p.1 j) (y 1)} := by
      intro η
      obtain ⟨_, _, _, _, hcyl, _⟩ := hsp.2.2.2.1 ((w.f p).F η)
      exact cylSq_continuousOn (hcyl j) b' hb'
    have hcd := cylSq_continuousOn (hbd j) b' hb'
    have hfun : g.neckForm p (remForm w p ξ h) j b' = fun y =>
        g.neckForm p (w.form p ((w.f p).F (ξ + h))) j b' y -
          g.neckForm p (w.form p ((w.f p).F ξ)) j b' y -
            g.neckForm p (diffForm w p ξ h) j b' y :=
      funext fun y => neckForm_remForm w p ξ h j b' y
    rw [hfun]
    exact ((hc (ξ + h)).sub (hc ξ)).sub hcd
  have hform : ∀ b' : Bool, (p.1 j = 0 ∨ b' = true) → ∀ y ∈ AtlasFamilyNeck.interior (p.1 j),
      g.neckForm p (remForm w p ξ h) j b' y =
        remOp (psi g j)
          (flatPlane g p j b' y, fderiv ℝ (flatPlane g p j b') y)
          (g.neckField p (w.fld p ξ) j b' y, fderiv ℝ (g.neckField p (w.fld p ξ) j b') y)
          (g.neckField p (w.fld p h) j b' y, fderiv ℝ (g.neckField p (w.fld p h) j b') y) :=
    fun b' hb' y hy =>
      remForm_eq_remOp hg hp hsp heq hξd hξhd hline j b' hb' (interior_valid hy)
  have hper : ∀ b' : Bool, (p.1 j = 0 ∨ b' = true) → ∀ y ∈ AtlasFamilyNeck.interior (p.1 j),
      g.neckForm p (remForm w p ξ h) j b' (y + planeDir 0) =
        g.neckForm p (remForm w p ξ h) j b' y := by
    intro b' hb' y hy
    have hfp : ∀ z ∈ AtlasFamilyNeck.interior (p.1 j),
        flatPlane g p j b' (z + planeDir 0) = flatPlane g p j b' z := fun z hz => by
      simpa using flatPlane_add_int_valid hg hp j b' (interior_valid hz) 1
    have hfl : ∀ η : (w.f p).X, ∀ z ∈ AtlasFamilyNeck.interior (p.1 j),
        g.neckField p (w.fld p η) j b' (z + planeDir 0) =
          g.neckField p (w.fld p η) j b' z := fun η z hz => by
      simpa using neckField_add_int_wide hg hp (w.fld p η) j b'
        (valid_mem_wide_pf (interior_valid hz)) 1
    rw [hform b' hb' _ (interior_add hy), hform b' hb' y hy, hfp y hy, hfl ξ y hy, hfl h y hy,
      fderiv_periodic (interior_open _) _ hfp hy, fderiv_periodic (interior_open _) _ (hfl ξ) hy,
      fderiv_periodic (interior_open _) _ (hfl h) hy]
  -- periodicity and the formula on both ends
  have hmain : ContinuousOn (g.neckForm p (remForm w p ξ h) j b) {y | valid (p.1 j) (y 1)} ∧
      (∀ y ∈ AtlasFamilyNeck.interior (p.1 j),
        g.neckForm p (remForm w p ξ h) j b (y + planeDir 0) =
          g.neckForm p (remForm w p ξ h) j b y) ∧
      ∀ y ∈ AtlasFamilyNeck.interior (p.1 j),
        g.neckForm p (remForm w p ξ h) j b y =
          remOp (psi g j)
            (flatPlane g p j b y, fderiv ℝ (flatPlane g p j b) y)
            (g.neckField p (w.fld p ξ) j b y, fderiv ℝ (g.neckField p (w.fld p ξ) j b) y)
            (g.neckField p (w.fld p h) j b y, fderiv ℝ (g.neckField p (w.fld p h) j b) y) := by
    by_cases hb : p.1 j = 0 ∨ b = true
    · exact ⟨hcont b hb, hper b hb, hform b hb⟩
    · rw [not_or] at hb
      have ha : p.1 j ≠ 0 := hb.1
      have hbf : b = false := by simpa using hb.2
      subst hbf
      have hS4 : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
      have hrefl : ∀ y ∈ wide (p.1 j),
          g.neckForm p (remForm w p ξ h) j false y =
            -g.neckForm p (remForm w p ξ h) j true (seam (p.1 j) y) := fun y hy =>
        neckForm_false_eq hg hp ha _ (remForm_neg hsp ξ h) hy
      refine ⟨?_, ?_, ?_⟩
      · have hc := (hcont true (Or.inr rfl)).comp (continuous_seam (p.1 j)).continuousOn
          (fun y (hy : valid (p.1 j) (y 1)) => seam_valid ha hy)
        exact hc.neg.congr fun y hy => hrefl y (valid_mem_wide_pf hy)
      · intro y hy
        have hy' := interior_add hy
        rw [hrefl _ (valid_mem_wide_pf (interior_valid hy')),
          hrefl _ (valid_mem_wide_pf (interior_valid hy))]
        have hs : seam (p.1 j) (y + planeDir 0) + planeDir 0 = seam (p.1 j) y := by
          rw [seam_eq_const_sub]; simp only; abel
        have hmem : seam (p.1 j) (y + planeDir 0) ∈ AtlasFamilyNeck.interior (p.1 j) :=
          seam_mem_interior ha hy'
        rw [← hs, hper true (Or.inr rfl) _ hmem]
      · intro y hy
        have hsy := seam_mem_interior ha hy
        have hwide : y ∈ wide (p.1 j) := valid_mem_wide_pf (interior_valid hy)
        have hfp : flatPlane g p j false = fun z => flatPlane g p j true (seam (p.1 j) z) :=
          flatPlane_false_eq ha hS4
        have hfpd : DifferentiableAt ℝ (flatPlane g p j true) (seam (p.1 j) y) := by
          obtain ⟨ε, hε0, _, hsm, _⟩ := flatPlane_smooth_and_decay hg hp j true (Or.inr rfl)
          have hU : IsOpen {y' : PlaneCoord |
              -ε < y' 1 ∧ (p.1 j = 0 ∨ y' 1 < 6 * length (p.1 j) + ε)} := by
            have : {y' : PlaneCoord | -ε < y' 1 ∧ (p.1 j = 0 ∨ y' 1 < 6 * length (p.1 j) + ε)} =
                {y' | -ε < y' 1} ∩ {y' | y' 1 < 6 * length (p.1 j) + ε} := by ext y'; simp [ha]
            rw [this]
            exact (isOpen_lt continuous_const coord1_cont).inter
              (isOpen_lt coord1_cont continuous_const)
          refine (hsm.contDiffAt (hU.mem_nhds ⟨?_, Or.inr ?_⟩)).differentiableAt (by simp)
          · linarith [hsy.1]
          · linarith [hsy.2.resolve_left ha]
        have hfl : ∀ η : (w.f p).X, g.neckField p (w.fld p η) j false y =
              g.neckField p (w.fld p η) j true (seam (p.1 j) y) ∧
            fderiv ℝ (g.neckField p (w.fld p η) j false) y =
              -(fderiv ℝ (g.neckField p (w.fld p η) j true) (seam (p.1 j) y)) := by
          intro η
          refine ⟨neckField_false_eq hg hp ha _ hwide, ?_⟩
          have hev : g.neckField p (w.fld p η) j false =ᶠ[𝓝 y]
              fun z => g.neckField p (w.fld p η) j true (seam (p.1 j) z) := by
            filter_upwards [(wide_open _).mem_nhds hwide] with z hz
            exact neckField_false_eq hg hp ha _ hz
          rw [hev.fderiv_eq]
          exact fderiv_comp_seam _ _
            (neckField_differentiableAt hg hp hsp η j true (Or.inr rfl) (interior_valid hsy))
        rw [hrefl y hwide, hform true (Or.inr rfl) _ hsy, (hfl ξ).1, (hfl ξ).2, (hfl h).1,
          (hfl h).2, hfp, fderiv_comp_seam _ _ hfpd]
        exact (remOp_psi_neg hg j _ _ (mem_exp2Dom hg hp hξd j true (interior_valid hsy))).symm
  refine ⟨hmain.1, ?_, hmain.2.2⟩
  have hstrip : kind.region.strip = AtlasFamilyNeck.interior (p.1 j) := strip_eq_interior _
  change ∀ᵐ y ∂(volume.restrict kind.region.strip),
    g.neckForm p (remForm w p ξ h) j b (y + planeDir 0) =
      g.neckForm p (remForm w p ξ h) j b y
  filter_upwards [ae_restrict_mem kind.region.isOpen_strip.measurableSet] with y hy
  exact hmain.2.1 y (hstrip ▸ hy)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Formula.Basic
