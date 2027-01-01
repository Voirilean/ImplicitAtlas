import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.PieceExist
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.FieldReg
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev.BaseDecay
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev.TaylorOp
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev.WeightedAlgebra

/-!
# Coordinate 1-Jet Inputs and Uniform `C^{k-3}` / `WeightedL2On` Bounds (`JetInputs`)

Extracts coordinate representations, `ContDiffOn ℝ (g.D.k - 3)` regularity, `HasCovJet` weak jets,
and quantitative `L^∞` and `WeightedL2On` bounds for:
1. The base map 1-jet `xJet g p j b : PlaneCoord → BaseIdx I → ℝ`.
2. Centered and uncentered field 1-jets `ftJet` and `fJet` for `ξ : (w.f p).X` from `w.SpacesAt p`
   and `w.Embedded`.
3. Product/sum weak-jet combinators for combining coordinate jets into `κ₁ ⊕ κ₂ → ℝ`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical BigOperators

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4000

variable {I : Context}

/-! ### 1. Uniqueness of `PieceKind.IsConstant` and `SourceSq` extraction -/

lemma isConstant_neckKind_unique {ι : Type*} [Fintype ι] {a : ℂ} {f : PlaneCoord → ι → ℝ}
    {c₁ c₂ : ι → ℝ}
    (h1 : (if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)).IsConstant f c₁)
    (h2 : (if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)).IsConstant f c₂) :
    c₁ = c₂ := by
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte, PieceKind.IsConstant] at h1 h2
    by_contra hne
    have hpos : 0 < ‖c₁ - c₂‖ / 2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    obtain ⟨R₁, hR₁⟩ := h1 (‖c₁ - c₂‖ / 2) hpos
    obtain ⟨R₂, hR₂⟩ := h2 (‖c₁ - c₂‖ / 2) hpos
    let y : PlaneCoord := plane (max (max R₁ R₂) 1) 0
    have hy0 : 0 < y 1 := by simp [y, plane]
    have hlt1 := hR₁ y hy0 ((le_max_left R₁ R₂).trans (le_max_left _ _))
    have hlt2 := hR₂ y hy0 ((le_max_right R₁ R₂).trans (le_max_left _ _))
    have htri : ‖c₁ - c₂‖ ≤ ‖f y - c₁‖ + ‖f y - c₂‖ := by
      have heq : c₁ - c₂ = -(f y - c₁) + (f y - c₂) := by abel
      rw [heq]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith
  · simp only [ha, ↓reduceIte, PieceKind.IsConstant] at h1 h2
    rw [h1.2.2, h2.2.2]

/-- Extract `HasPieceNormSq` with bound `s ≤ ‖ξ‖ ^ 2` for the `w.Embedded` constant `c`. -/
lemma sourceSq_hasPieceNormSq_le {g : G I} {w : W g} {p : g.D.P}
    (hsp : w.SpacesAt p) (ξ : (w.f p).X) (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    {c : I.R}
    (hc : (neckKind g p j).IsConstant (g.neckField p (w.fld p ξ) j true) c) :
    ∃ s : ℝ, HasPieceNormSq (neckKind g p j).region 0 g.D.k g.D.δ c
      (g.neckField p (w.fld p ξ) j b) s ∧ s ≤ ‖ξ‖ ^ 2 := by
  rcases (hsp.2.2.1 ξ).2 with ⟨a, b_arr, ha_sq, hb_sq, hnorm_eq⟩
  have ha_nn : ∀ i, 0 ≤ a i := fun i => by
    rcases (ha_sq i).2 with ⟨J, _, _, hs⟩
    rw [hs]; unfold weightedIntegral
    exact add_nonneg (by simp [frameNormSq])
      (integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
  have hpiece_nn : ∀ {r : CylinderRegion} {v : I.R} {f : PlaneCoord → I.R} {s : ℝ},
      HasPieceNormSq r 0 g.D.k g.D.δ v f s → 0 ≤ s := by
    rintro r v f s ⟨J, _, _, hs⟩
    rw [hs]; unfold weightedIntegral
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
  have hb_nn : ∀ j', 0 ≤ b_arr j' := fun j' => by
    have hcyl := hb_sq j'
    unfold CylSq at hcyl
    by_cases h0 : p.1 j' = 0
    · simp only [h0, ↓reduceIte] at hcyl
      rcases hcyl with ⟨x, y, hx, hy, hsum⟩
      rw [hsum]
      exact add_nonneg (hpiece_nn hx.2.2.2) (hpiece_nn hy.2.2.2)
    · simp only [h0, ↓reduceIte] at hcyl
      rcases hcyl with ⟨c', hc'⟩
      exact hpiece_nn hc'.2.2.2
  have hbj_le : b_arr j ≤ ‖ξ‖ ^ 2 := by
    have h1 : b_arr j ≤ ∑ j', b_arr j' :=
      Finset.single_le_sum (fun j' _ => hb_nn j') (Finset.mem_univ j)
    have h2 : 0 ≤ ‖w.coeff p ξ‖ ^ 2 + ∑ i, a i :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => ha_nn i)
    linarith
  have hcyl := hb_sq j
  unfold CylSq at hcyl
  by_cases ha : p.1 j = 0
  · simp only [ha, ↓reduceIte] at hcyl
    rcases hcyl with ⟨x, y, hx, hy, hsum⟩
    have hc_eq : c = g.nodeFrame j (w.fld p ξ (g.c.pair p j 0)) :=
      isConstant_neckKind_unique (a := p.1 j) hc (by simpa [ha] using hx.2.2.1)
    subst hc_eq
    cases b
    · refine ⟨y, ?_, by linarith [hpiece_nn hx.2.2.2]⟩
      simpa [neckKind, ha] using hy.2.2.2
    · refine ⟨x, ?_, by linarith [hpiece_nn hy.2.2.2]⟩
      simpa [neckKind, ha] using hx.2.2.2
  · have hbt : b = true := hb.resolve_left ha
    subst hbt
    simp only [ha, ↓reduceIte] at hcyl
    rcases hcyl with ⟨c', hc'⟩
    have hc_eq : c = c' := isConstant_neckKind_unique (a := p.1 j) hc (by simpa [ha] using hc'.2.2.1)
    subst hc_eq
    exact ⟨b_arr j, by simpa [neckKind, ha] using hc'.2.2.2, hbj_le⟩

/-! ### 2. Combining `HasCovJet` over `Sum` and `Prod` -/

lemma hasCovJet_sum_elim {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f₁ : PlaneCoord → κ₁ → ℝ} {J₁ : List (Fin 2) → PlaneCoord → κ₁ → ℝ}
    {f₂ : PlaneCoord → κ₂ → ℝ} {J₂ : List (Fin 2) → PlaneCoord → κ₂ → ℝ}
    (h1 : HasCovJet U 0 m f₁ J₁) (h2 : HasCovJet U 0 m f₂ J₂) :
    HasCovJet U 0 m (fun y => Sum.elim (f₁ y) (f₂ y))
      (fun w y => Sum.elim (J₁ w y) (J₂ w y)) := by
  refine hasCovJet_pi_of_coord hU (fun idx w y _ => Sum.elim (J₁ w y) (J₂ w y) idx) fun idx => ?_
  rcases idx with a | b
  · intro w; induction w with
    | nil =>
      intro _; filter_upwards [h1 [] (Nat.zero_le m)] with y hy
      funext _; exact congrFun hy a
    | cons d w ih =>
      intro hlen
      refine ⟨fun y _ => J₁ w y a, ih (Nat.le_of_succ_le hlen), fun y _ => J₁ (d :: w) y a,
        fun _ => hasCovJet_step_weakDeriv hU h1 hlen a, Eventually.of_forall fun _ => by simp⟩
  · intro w; induction w with
    | nil =>
      intro _; filter_upwards [h2 [] (Nat.zero_le m)] with y hy
      funext _; exact congrFun hy b
    | cons d w ih =>
      intro hlen
      refine ⟨fun y _ => J₂ w y b, ih (Nat.le_of_succ_le hlen), fun y _ => J₂ (d :: w) y b,
        fun _ => hasCovJet_step_weakDeriv hU h2 hlen b, Eventually.of_forall fun _ => by simp⟩

lemma hasCovJet_const_pi {κ : Type} [Fintype κ] {U : Set PlaneCoord} (hU : IsOpen U)
    (m : ℕ) (c : κ → ℝ) :
    HasCovJet U 0 m (fun _ => c) (fun w _ a => if w = [] then c a else 0) := by
  intro w; induction w with
  | nil => intro _; exact Eventually.of_forall fun _ => by funext a; simp
  | cons d w ih =>
    intro hlen
    refine ⟨fun _ a => if w = [] then c a else 0, ih (Nat.le_of_succ_le hlen),
      fun _ _ => 0, fun a => ?_, Eventually.of_forall fun _ => by simp⟩
    simpa using chartWeakDeriv_of_contDiffOn hU (contDiffOn_const (c := if w = [] then c a else 0)) d

lemma hasCovJet_add_const_pi {κ : Type} [Fintype κ] {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → κ → ℝ} {J : List (Fin 2) → PlaneCoord → κ → ℝ}
    (c : κ → ℝ) (hJ : HasCovJet U 0 m f J) :
    HasCovJet U 0 m (fun y a => c a + f y a)
      (fun w y a => (if w = [] then c a else 0) + J w y a) := by
  intro w; induction w with
  | nil =>
    intro _
    filter_upwards [hJ [] (Nat.zero_le m)] with y hy
    funext a; simp [congrFun hy a]
  | cons d w ih =>
    intro hlen
    refine ⟨fun y a => (if w = [] then c a else 0) + J w y a, ih (Nat.le_of_succ_le hlen),
      fun y a => 0 + J (d :: w) y a, fun a => ?_, Eventually.of_forall fun _ => by simp⟩
    have h1 := chartWeakDeriv_of_contDiffOn hU
      (contDiffOn_const (c := if w = [] then c a else 0)) d
    have h2 := hasCovJet_step_weakDeriv hU hJ hlen a
    simpa using chartWeakDeriv_add hU (planeDir d) h1 h2

lemma hasCovJet_sub_const {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (c : ι → ℝ) (hJ : HasCovJet U 0 m f J) :
    HasCovJet U 0 m (fun y => f y - c) (fun w y => if w = [] then f y - c else J w y) := by
  intro w; induction w with
  | nil => intro _; exact Eventually.of_forall fun _ => by simp
  | cons d w ih =>
    intro hlen
    refine ⟨fun y => if w = [] then f y - c else J w y, ih (Nat.le_of_succ_le hlen),
      J (d :: w), fun a => ?_, Eventually.of_forall fun _ => by simp⟩
    have hstep := hasCovJet_step_weakDeriv hU hJ hlen a
    cases w with
    | nil =>
      have h0 : (fun y => f y a - c a) =ᵐ[volume.restrict U] (fun y => (-c a) + J [] y a) := by
        filter_upwards [hJ [] (Nat.zero_le m)] with y hy
        rw [congrFun hy a]; ring
      have h1 := chartWeakDeriv_of_contDiffOn hU (contDiffOn_const (c := -c a)) d
      have hadd := chartWeakDeriv_add hU (planeDir d) h1 hstep
      refine chartWeakDeriv_congr_right (Eventually.of_forall fun _ => by simp)
        (chartWeakDeriv_congr_left h0.symm hadd)
    | cons d' w' =>
      simpa using hstep

/-! ### 3. Base map 1-jet `xJet` and uniform `L^∞` / `WeightedL2On` bounds -/

/-- Coordinate 1-jet of `flatPlane g p j b` in `BaseIdx I → ℝ`. -/
def xJet (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) : BaseIdx I → ℝ :=
  jetBaseEquiv g j (flatPlane g p j b y, fderiv ℝ (flatPlane g p j b) y)

lemma xJet_contDiffOn {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true) :
    ContDiffOn ℝ ∞ (xJet g p j b) (neckKind g p j).region.strip := by
  have hsm := flatPlane_contDiffOn_strip hg hp j b hb
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (flatPlane g p j b)) (neckKind g p j).region.strip :=
    hsm.fderiv_of_isOpen (neckKind g p j).region.isOpen_strip (by simp)
  exact (jetBaseEquiv g j).contDiff.comp_contDiffOn (hsm.prod hfd)

/-- Uniform `C^∞`, `HasCovJet`, `L^∞`, and `WeightedL2On` bounds for `xJet g p j b`. -/
theorem xJet_uniform_bounds (g : G I) (hg : g.Good) :
    ∃ M_x L_x : ℝ, 0 < M_x ∧ 0 < L_x ∧
      ∀ p ∈ g.D.Ω, ∀ j : Fin g.D.N, ∀ b : Bool, (p.1 j = 0 ∨ b = true) →
        let r := (neckKind g p j).region
        let Jx : List (Fin 2) → PlaneCoord → BaseIdx I → ℝ :=
          fun w y idx => partialWord w (fun z => xJet g p j b z idx) y
        HasCovJet r.strip 0 (g.D.k - 1) (xJet g p j b) Jx ∧
        (∀ w : List (Fin 2), w.length ≤ g.D.k - 1 →
          ∀ y ∈ r.strip, ‖Jx w y‖ ≤ M_x * Real.exp (-r.distance y)) ∧
        (∀ w : List (Fin 2), w.length ≤ g.D.k - 1 → ∀ idx : BaseIdx I,
          WeightedL2On r g.D.δ r.period (fun y => Jx w y idx) L_x) := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : T2Space I.V := ⟨fun x y hxy => by
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    rw [Metric.mem_ball] at hzx hzy; linarith [dist_triangle x z y, dist_comm z x]⟩
  haveI : T2Space I.R := ⟨fun x y hxy => by
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    rw [Metric.mem_ball] at hzx hzy; linarith [dist_triangle x z y, dist_comm z x]⟩
  obtain ⟨C_base, hCbase_pos, hCbase⟩ := flatPlane_uniform_decay g hg
  obtain ⟨I₀, hI₀_pos, hI₀⟩ := exp_neg_two_one_sub_delta_bound g hg
  let C_nf : ℝ := 1 + ∑ j : Fin g.D.N, ‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖
  have hCnf_pos : 0 < C_nf := by
    have : 0 ≤ ∑ j : Fin g.D.N, ‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp only [C_nf]; linarith
  have hnf_le : ∀ j : Fin g.D.N, ‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖ ≤ C_nf := fun j => by
    have h1 := Finset.single_le_sum (f := fun j' : Fin g.D.N =>
      ‖(g.nodeFrame j').toLinearMap.toContinuousLinearMap‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    dsimp only [C_nf]; linarith
  let M_x : ℝ := C_nf * C_base
  let L_x : ℝ := M_x * Real.sqrt I₀
  refine ⟨M_x, L_x, mul_pos hCnf_pos hCbase_pos, mul_pos (mul_pos hCnf_pos hCbase_pos) (Real.sqrt_pos.mpr hI₀_pos),
    fun p hp j b hb => ?_⟩
  dsimp only
  let r := (neckKind g p j).region
  let Jx : List (Fin 2) → PlaneCoord → BaseIdx I → ℝ :=
    fun w y idx => partialWord w (fun z => xJet g p j b z idx) y
  have hsm_f := flatPlane_contDiffOn_strip hg hp j b hb
  have hsm_x := xJet_contDiffOn hg hp j b hb
  have hcov : HasCovJet r.strip 0 (g.D.k - 1) (xJet g p j b) Jx :=
    hasCovJet_of_contDiffOn_nat r.isOpen_strip fun idx =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BaseIdx I => ℝ) idx).contDiff.comp_contDiffOn
        hsm_x).of_le (WithTop.coe_le_coe.mpr le_top))
  -- Linear map commutes with `partialWord`
  have hpw_clm : ∀ (L : I.V →L[ℝ] ℝ) (f : PlaneCoord → I.V), ContDiffOn ℝ ∞ f r.strip →
      ∀ (w : List (Fin 2)) (y : PlaneCoord), y ∈ r.strip →
        partialWord w (fun z => L (f z)) y = L (partialWord w f y) := by
    intro L f hf w
    induction w with
    | nil => intro y _; rfl
    | cons d w ih =>
      intro y hy
      have hcd : ContDiffOn ℝ ∞ (partialWord w f) r.strip :=
        partialWord_contDiffOn_open r.isOpen_strip hf w
      have hdiff : DifferentiableAt ℝ (partialWord w f) y :=
        (hcd.contDiffAt (r.isOpen_strip.mem_nhds hy)).differentiableAt (by simp)
      have hev : partialWord w (fun z => L (f z)) =ᶠ[𝓝 y] fun z => L (partialWord w f z) := by
        filter_upwards [r.isOpen_strip.mem_nhds hy] with z hz using ih z hz
      change fderiv ℝ (partialWord w (fun z => L (f z))) y (planeDir d) = _
      rw [hev.fderiv_eq]
      change fderiv ℝ (L ∘ partialWord w f) y (planeDir d) = _
      rw [(L.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv]; rfl
  have hpt : ∀ w : List (Fin 2), w.length ≤ g.D.k - 1 →
      ∀ y ∈ r.strip, ‖Jx w y‖ ≤ M_x * Real.exp (-r.distance y) := by
    intro w hw y hy
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro idx
    rcases idx with a | ⟨e, a⟩
    · let L : I.V →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a).comp
          (g.nodeFrame j).toLinearMap.toContinuousLinearMap
      have hL_norm : ‖L‖ ≤ C_nf := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have hproj : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.UnitFrame (I := I) => ℝ) a)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            simpa using norm_le_pi_norm v a
        calc ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.UnitFrame (I := I) => ℝ) a‖ *
              ‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖
            ≤ 1 * C_nf := mul_le_mul hproj (hnf_le j) (norm_nonneg _) zero_le_one
          _ = C_nf := one_mul _
      have heq : (fun z => xJet g p j b z (.inl a)) = fun z => L (flatPlane g p j b z) := rfl
      dsimp only [Jx]; rw [heq, hpw_clm L (flatPlane g p j b) hsm_f w y hy]
      calc ‖L (partialWord w (flatPlane g p j b) y)‖
          ≤ ‖L‖ * ‖partialWord w (flatPlane g p j b) y‖ := L.le_opNorm _
        _ ≤ C_nf * (C_base * Real.exp (-r.distance y)) :=
            mul_le_mul hL_norm (hCbase p hp j b hb y hy w (by omega)) (norm_nonneg _) hCnf_pos.le
        _ = M_x * Real.exp (-r.distance y) := by ring
    · let L : I.V →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a).comp
          (g.nodeFrame j).toLinearMap.toContinuousLinearMap
      have hL_norm : ‖L‖ ≤ C_nf := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have hproj : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.UnitFrame (I := I) => ℝ) a)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            simpa using norm_le_pi_norm v a
        calc ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.UnitFrame (I := I) => ℝ) a‖ *
              ‖(g.nodeFrame j).toLinearMap.toContinuousLinearMap‖
            ≤ 1 * C_nf := mul_le_mul hproj (hnf_le j) (norm_nonneg _) zero_le_one
          _ = C_nf := one_mul _
      have heq : (fun z => xJet g p j b z (.inr (e, a))) =
          fun z => L (partialWord [e] (flatPlane g p j b) z) := rfl
      dsimp only [Jx]
      rw [heq, hpw_clm L (partialWord [e] (flatPlane g p j b))
        (partialWord_contDiffOn_open r.isOpen_strip hsm_f [e]) w y hy,
        ← Small.partialWord_append w [e]]
      calc ‖L (partialWord (w ++ [e]) (flatPlane g p j b) y)‖
          ≤ ‖L‖ * ‖partialWord (w ++ [e]) (flatPlane g p j b) y‖ := L.le_opNorm _
        _ ≤ C_nf * (C_base * Real.exp (-r.distance y)) :=
            mul_le_mul hL_norm (hCbase p hp j b hb y hy (w ++ [e]) (by
              have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1; simp; omega))
              (norm_nonneg _) hCnf_pos.le
        _ = M_x * Real.exp (-r.distance y) := by ring
  refine ⟨hcov, hpt, fun w hw idx => ?_⟩
  have hae := ae_mem_strip_neckKind hg hp j
  have hcont_idx : ContinuousOn (fun y => Jx w y idx) r.strip :=
    (partialWord_contDiffOn_open r.isOpen_strip
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BaseIdx I => ℝ) idx).contDiff.comp_contDiffOn
        hsm_x) w).continuousOn
  have hmeas : AEStronglyMeasurable (fun y => Jx w y idx) (volume.restrict r.period) :=
    aestronglyMeasurable_on_period_of_continuousOn_strip hae hcont_idx
  obtain ⟨hexp_int, hexp_le⟩ := hI₀ p hp j
  have hdom : IntegrableOn (fun y => M_x ^ 2 * Real.exp (-2 * (1 - g.D.δ) * r.distance y)) r.period volume :=
    hexp_int.const_mul (M_x ^ 2)
  have hle_ae : ∀ᵐ y ∂(volume.restrict r.period),
      (Jx w y idx) ^ 2 * Real.exp (2 * g.D.δ * r.distance y) ≤
        M_x ^ 2 * Real.exp (-2 * (1 - g.D.δ) * r.distance y) := by
    filter_upwards [hae] with y hy
    have h1 : ‖Jx w y idx‖ ≤ M_x * Real.exp (-r.distance y) :=
      (norm_le_pi_norm (Jx w y) idx).trans (hpt w hw y hy)
    have hsq : (Jx w y idx) ^ 2 ≤ (M_x * Real.exp (-r.distance y)) ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [norm_nonneg (Jx w y idx)]) h1
    have hexp_eq : (Real.exp (-r.distance y)) ^ 2 * Real.exp (2 * g.D.δ * r.distance y) =
        Real.exp (-2 * (1 - g.D.δ) * r.distance y) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (Jx w y idx) ^ 2 * Real.exp (2 * g.D.δ * r.distance y)
        ≤ (M_x * Real.exp (-r.distance y)) ^ 2 * Real.exp (2 * g.D.δ * r.distance y) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = M_x ^ 2 * ((Real.exp (-r.distance y)) ^ 2 * Real.exp (2 * g.D.δ * r.distance y)) := by ring
      _ = M_x ^ 2 * Real.exp (-2 * (1 - g.D.δ) * r.distance y) := by rw [hexp_eq]
  have hint : IntegrableOn (fun y => (Jx w y idx) ^ 2 * Real.exp (2 * g.D.δ * r.distance y)) r.period volume := by
    refine hdom.mono' ((hmeas.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable) ?_
    filter_upwards [hle_ae] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact hy
  refine ⟨by positivity, hmeas, hint, ?_⟩
  calc (∫ y in r.period, (Jx w y idx) ^ 2 * Real.exp (2 * g.D.δ * r.distance y))
      ≤ ∫ y in r.period, M_x ^ 2 * Real.exp (-2 * (1 - g.D.δ) * r.distance y) :=
        integral_mono_ae hint hdom hle_ae
    _ = M_x ^ 2 * ∫ y in r.period, Real.exp (-2 * (1 - g.D.δ) * r.distance y) := integral_mul_left _ _
    _ ≤ M_x ^ 2 * I₀ := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg M_x)
    _ = L_x ^ 2 := by dsimp only [L_x]; rw [mul_pow M_x, Real.sq_sqrt hI₀_pos.le]

/-! ### 4. Centered field 1-jet `ftJet` and quantitative bounds -/

private lemma partialWord_eq_iteratedFDeriv_ji {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → E} :
    ∀ (u : List (Fin 2)), ContDiffOn ℝ (u.length : WithTop ℕ∞) f U →
      ∀ y ∈ U, partialWord u f y = iteratedFDeriv ℝ u.length f y (fun i => planeDir (u.get i))
  | [], _, y, _ => by simp [partialWord, iteratedFDeriv_zero_apply]
  | d :: u, hcd, y, hy => by
    have hcd_u : ContDiffOn ℝ (u.length : WithTop ℕ∞) f U :=
      hcd.of_le (by exact_mod_cast Nat.le_succ u.length)
    have hcd_at : ContDiffAt ℝ ((u.length + 1 : ℕ) : WithTop ℕ∞) f y := by
      simpa [List.length_cons] using hcd.contDiffAt (hU.mem_nhds hy)
    have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ u.length f) y :=
      (hcd_at.iteratedFDeriv_right (m := (1 : ℕ)) (by norm_cast; omega)).differentiableAt (by norm_cast)
    let v : Fin u.length → PlaneCoord := fun i => planeDir (u.get i)
    have hev : partialWord u f =ᶠ[𝓝 y] fun z =>
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin u.length => PlaneCoord) E v
          (iteratedFDeriv ℝ u.length f z) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact partialWord_eq_iteratedFDeriv_ji hU u hcd_u z hz
    change fderiv ℝ (partialWord u f) y (planeDir d) = _
    rw [hev.fderiv_eq]
    have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin u.length => PlaneCoord) E v).hasFDerivAt.comp
      y hdiff_it.hasFDerivAt
    change fderiv ℝ ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin u.length => PlaneCoord) E v) ∘
      iteratedFDeriv ℝ u.length f) y (planeDir d) = _
    rw [hcomp.fderiv]
    simp only [List.length_cons, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_succ_apply_left]
    rfl

/-- Centered field 1-jet `y ↦ jetFieldEquiv I (f y - c, fderiv ℝ (f - c) y)` with `ContDiffOn`,
`HasCovJet`, `L^∞`, and `WeightedL2On` bounds. -/
theorem centeredFieldJet_bounds {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (ξ : (w.f p).X) (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    {C_emb : ℝ} (hCemb_pos : 0 < C_emb) {c : I.R}
    (hc_const : (neckKind g p j).IsConstant (g.neckField p (w.fld p ξ) j true) c)
    (hc_dec : ∀ b' (y : PlaneCoord), valid (p.1 j) (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (fun z => g.neckField p (w.fld p ξ) j b' z - c) y‖ ≤
        C_emb * Real.exp (-g.D.δ * (neckKind g p j).region.distance y) * ‖ξ‖) :
    let r := (neckKind g p j).region
    let ft : PlaneCoord → I.R := fun y => g.neckField p (w.fld p ξ) j b y - c
    let ftJet : PlaneCoord → FieldIdx I → ℝ := fun y => jetFieldEquiv I (ft y, fderiv ℝ ft y)
    ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞) ftJet r.strip ∧
    (∀ y ∈ r.strip, ‖(ft y, fderiv ℝ ft y)‖ ≤ C_emb * ‖ξ‖) ∧
    ∃ Jft : List (Fin 2) → PlaneCoord → FieldIdx I → ℝ,
      HasCovJet r.strip 0 (g.D.k - 1) ftJet Jft ∧
      (∀ u : List (Fin 2), u.length ≤ g.D.k - 3 →
        ∀ᵐ y ∂(volume.restrict r.period), ‖Jft u y‖ ≤ C_emb * ‖ξ‖) ∧
      (∀ u : List (Fin 2), u.length ≤ g.D.k - 1 → ∀ idx : FieldIdx I,
        WeightedL2On r g.D.δ r.period (fun y => Jft u y idx) ‖ξ‖) := by
  dsimp only
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  let r := (neckKind g p j).region
  let f : PlaneCoord → I.R := g.neckField p (w.fld p ξ) j b
  let ft : PlaneCoord → I.R := fun y => f y - c
  let ftJet : PlaneCoord → FieldIdx I → ℝ := fun y => jetFieldEquiv I (ft y, fderiv ℝ ft y)
  have hstrip_val : ∀ y ∈ r.strip, valid (p.1 j) (y 1) := by
    intro y hy
    by_cases ha : p.1 j = 0
    · have hy1 : 0 < y 1 := by simpa [r, neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
      exact ⟨hy1.le, Or.inl ha⟩
    · have hy1 : 0 < y 1 ∧ y 1 < 6 * length (p.1 j) := by
        simpa [r, neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
      exact ⟨hy1.1.le, Or.inr hy1.2.le⟩
  have hf_cd : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) f r.strip := fun y hy =>
    (neckField_contDiffAt_valid hg hp (hsp.2.2.1 ξ) j b hb (hstrip_val y hy)).contDiffWithinAt
  have hft_cd : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) ft r.strip := hf_cd.sub contDiffOn_const
  have hft_cd3 : ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞) ft r.strip :=
    hft_cd.of_le (by exact_mod_cast (by omega : g.D.k - 3 ≤ g.D.k - 2))
  have hdft_cd3 : ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞) (fderiv ℝ ft) r.strip :=
    hft_cd.fderiv_of_isOpen r.isOpen_strip (by exact_mod_cast (by omega : g.D.k - 3 + 1 ≤ g.D.k - 2))
  have hftJet_cd : ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞) ftJet r.strip :=
    (jetFieldEquiv I).contDiff.comp_contDiffOn (hft_cd3.prod hdft_cd3)
  have hft_pt : ∀ y ∈ r.strip, ‖(ft y, fderiv ℝ ft y)‖ ≤ C_emb * ‖ξ‖ := by
    intro y hy
    have hd_nn : 0 ≤ r.distance y := cylinderRegion_distance_nonneg_of_mem_strip r hy
    have hexp1 : Real.exp (-g.D.δ * r.distance y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have h0 := hc_dec b y (hstrip_val y hy) 0 (by omega)
    have h1 := hc_dec b y (hstrip_val y hy) 1 (by omega)
    rw [norm_iteratedFDeriv_zero] at h0
    have h1' : ‖fderiv ℝ ft y‖ ≤ C_emb * Real.exp (-g.D.δ * r.distance y) * ‖ξ‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hv_eq : fderiv ℝ ft y v = iteratedFDeriv ℝ 1 ft y (fun _ => v) := by
        rw [iteratedFDeriv_one_apply]
      rw [hv_eq]
      calc ‖iteratedFDeriv ℝ 1 ft y (fun _ => v)‖
          ≤ ‖iteratedFDeriv ℝ 1 ft y‖ * ∏ _i : Fin 1, ‖v‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 1 ft y‖ * ‖v‖ := by simp
        _ ≤ (C_emb * Real.exp (-g.D.δ * r.distance y) * ‖ξ‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
    rw [Prod.norm_def, max_le_iff]
    refine ⟨h0.trans ?_, h1'.trans ?_⟩
    · calc C_emb * Real.exp (-g.D.δ * r.distance y) * ‖ξ‖
          ≤ C_emb * 1 * ‖ξ‖ := by gcongr
        _ = C_emb * ‖ξ‖ := by ring
    · calc C_emb * Real.exp (-g.D.δ * r.distance y) * ‖ξ‖
          ≤ C_emb * 1 * ‖ξ‖ := by gcongr
        _ = C_emb * ‖ξ‖ := by ring
  obtain ⟨s, hs_norm, hs_le⟩ := sourceSq_hasPieceNormSq_le hsp ξ j b hb hc_const
  rcases hs_norm with ⟨Jf, hJf_cov, hJf_int, hs_eq⟩
  have hae := ae_mem_strip_neckKind hg hp j
  let Jft_base : List (Fin 2) → PlaneCoord → I.R := fun w y => if w = [] then ft y else Jf w y
  have hJf_base : HasCovJet r.strip 0 g.D.k ft Jft_base :=
    hasCovJet_sub_const r.isOpen_strip c hJf_cov
  let Jft : List (Fin 2) → PlaneCoord → FieldIdx I → ℝ := fun w y idx =>
    match idx with
    | .inl a => Jft_base w y a
    | .inr (e, a) => shiftedJet ft Jft_base e a w y 0
  have hJft_cov : HasCovJet r.strip 0 (g.D.k - 1) ftJet Jft := by
    refine hasCovJet_pi_of_coord r.isOpen_strip (fun idx w y _ => Jft w y idx) fun idx => ?_
    rcases idx with a | ⟨e, a⟩
    · intro w; induction w with
      | nil => intro _; exact Eventually.of_forall fun _ => by funext _; rfl
      | cons d w ih =>
        intro hlen
        refine ⟨fun y _ => Jft_base w y a, ih (Nat.le_of_succ_le hlen),
          fun y _ => Jft_base (d :: w) y a,
          fun _ => hasCovJet_step_weakDeriv r.isOpen_strip hJf_base (by omega) a,
          Eventually.of_forall fun _ => by simp only [Pi.zero_apply, Matrix.zero_mulVec, add_zero]; rfl⟩
    · have hm : g.D.k - 1 = (g.D.k - 2) + 1 := by omega
      have hkm : g.D.k = (g.D.k - 2) + 2 := by omega
      have hshift := hasCovJet_shift r.isOpen_strip (m := g.D.k - 2)
        (hft_cd.of_le (by exact_mod_cast (by omega : 1 ≤ g.D.k - 2)))
        (hkm ▸ hJf_base) e a
      have hJ_eq : shiftedJet ft Jft_base e a = fun w y _ => Jft w y (.inr (e, a)) := by
        funext w y x; rw [Fin.eq_zero x]
      dsimp only
      rw [hm, ← hJ_eq]
      exact hshift
  -- `L^∞` bound for `Jft u` when `u.length ≤ g.D.k - 3`
  have hJft_inf : ∀ u : List (Fin 2), u.length ≤ g.D.k - 3 →
      ∀ᵐ y ∂(volume.restrict r.period), ‖Jft u y‖ ≤ C_emb * ‖ξ‖ := by
    intro u hu
    have hae_u : ∀ᵐ y ∂(volume.restrict r.strip), partialWord u ftJet y = Jft u y := by
      have hcoord : ∀ idx : FieldIdx I, ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞) (fun y => ftJet y idx) r.strip :=
        fun idx => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FieldIdx I => ℝ) idx).contDiff.comp_contDiffOn
          hftJet_cd
      have h := partialWord_ae_eq_of_hasCovJet r.isOpen_strip (by omega) hcoord hJft_cov hu
      filter_upwards [ae_restrict_mem r.isOpen_strip.measurableSet, h] with y hy hyeq
      funext idx
      rw [partialWord_pi_apply r.isOpen_strip hftJet_cd u hu y hy idx]
      exact congrFun hyeq idx
    rw [ae_restrict_iff' r.isOpen_strip.measurableSet] at hae_u
    filter_upwards [hae, ae_restrict_of_ae hae_u] with y hy hyeq
    rw [← hyeq hy, pi_norm_le_iff_of_nonneg (by positivity)]
    intro idx
    have hd_nn : 0 ≤ r.distance y := cylinderRegion_distance_nonneg_of_mem_strip r hy
    have hexp1 : Real.exp (-g.D.δ * r.distance y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    rw [partialWord_pi_apply r.isOpen_strip hftJet_cd u hu y hy idx]
    rcases idx with a | ⟨e, a⟩
    · have hcoord_eq : (fun z => ftJet z (.inl a)) = fun z => ft z a := rfl
      rw [hcoord_eq, ← partialWord_pi_apply r.isOpen_strip hft_cd3 u hu y hy a]
      have hpw_eq := partialWord_eq_iteratedFDeriv_ji r.isOpen_strip u
        (hft_cd3.of_le (by exact_mod_cast hu)) y hy
      have hnorm_u : ‖partialWord u ft y‖ ≤ ‖iteratedFDeriv ℝ u.length ft y‖ := by
        rw [hpw_eq]
        calc ‖iteratedFDeriv ℝ u.length ft y (fun i => planeDir (u.get i))‖
            ≤ ‖iteratedFDeriv ℝ u.length ft y‖ * ∏ i : Fin u.length, ‖planeDir (u.get i)‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ u.length ft y‖ := by simp [planeDir, EuclideanSpace.norm_single]
      have hdec := hc_dec b y (hstrip_val y hy) u.length (by omega)
      calc ‖partialWord u ft y a‖ ≤ ‖partialWord u ft y‖ := norm_le_pi_norm _ a
        _ ≤ ‖iteratedFDeriv ℝ u.length ft y‖ := hnorm_u
        _ ≤ C_emb * Real.exp (-g.D.δ * r.distance y) * ‖ξ‖ := hdec
        _ ≤ C_emb * 1 * ‖ξ‖ := by gcongr
        _ = C_emb * ‖ξ‖ := by ring
    · have hcoord_eq : (fun z => ftJet z (.inr (e, a))) =
          fun z => partialWord [e] ft z a := rfl
      have hpe_cd : ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞) (partialWord [e] ft) r.strip :=
        hdft_cd3.clm_apply contDiffOn_const
      rw [hcoord_eq, ← partialWord_pi_apply r.isOpen_strip hpe_cd u hu y hy a,
        ← Small.partialWord_append u [e]]
      have hue_le : (u ++ [e]).length ≤ g.D.k - 2 := by simp; omega
      have hpw_eq := partialWord_eq_iteratedFDeriv_ji r.isOpen_strip (u ++ [e])
        (hft_cd.of_le (by exact_mod_cast hue_le)) y hy
      have hnorm_u : ‖partialWord (u ++ [e]) ft y‖ ≤ ‖iteratedFDeriv ℝ (u ++ [e]).length ft y‖ := by
        rw [hpw_eq]
        calc ‖iteratedFDeriv ℝ (u ++ [e]).length ft y (fun i => planeDir ((u ++ [e]).get i))‖
            ≤ ‖iteratedFDeriv ℝ (u ++ [e]).length ft y‖ *
                ∏ i : Fin (u ++ [e]).length, ‖planeDir ((u ++ [e]).get i)‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ (u ++ [e]).length ft y‖ := by
              simp [planeDir, EuclideanSpace.norm_single]
      have hdec := hc_dec b y (hstrip_val y hy) (u ++ [e]).length (by simp; omega)
      calc ‖partialWord (u ++ [e]) ft y a‖ ≤ ‖partialWord (u ++ [e]) ft y‖ := norm_le_pi_norm _ a
        _ ≤ ‖iteratedFDeriv ℝ (u ++ [e]).length ft y‖ := hnorm_u
        _ ≤ C_emb * Real.exp (-g.D.δ * r.distance y) * ‖ξ‖ := hdec
        _ ≤ C_emb * 1 * ‖ξ‖ := by gcongr
        _ = C_emb * ‖ξ‖ := by ring
  -- `WeightedL2On` bound for `Jft_base` up to order `g.D.k`
  have hwt_le : weightedIntegral (volume.restrict r.period) g.D.k g.D.δ r.distance (pieceJets c f Jf) ≤
      ‖ξ‖ ^ 2 := by
    have hc_nn : 0 ≤ frameNormSq c := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hJft_base_l2 : ∀ u : List (Fin 2), u.length ≤ g.D.k → ∀ a : G.UnitFrame (I := I),
      WeightedL2On r g.D.δ r.period (fun y => Jft_base u y a) ‖ξ‖ := by
    intro u hu a
    cases u with
    | nil =>
      have hmeas : AEStronglyMeasurable (fun y => ft y a) (volume.restrict r.period) :=
        aestronglyMeasurable_on_period_of_continuousOn_strip hae
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a).continuous.comp_continuousOn
            hft_cd.continuousOn)
      have hle : ∀ y : PlaneCoord, (ft y a) ^ 2 * Real.exp (2 * g.D.δ * r.distance y) ≤
          (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets c f Jf y l) ^ 2) *
            Real.exp (2 * g.D.δ * r.distance y) := fun y => by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h0_mem : (0 : ℕ) ∈ Finset.range (g.D.k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
        refine le_trans ?_ (Finset.single_le_sum (f := fun l => (pieceJets c f Jf y l) ^ 2)
          (fun _ _ => sq_nonneg _) h0_mem)
        simp only [pieceJets, frameNormSq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Finset.single_le_sum (f := fun i => (f y i - c i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have hint : IntegrableOn (fun y => (ft y a) ^ 2 * Real.exp (2 * g.D.δ * r.distance y)) r.period volume :=
        hJf_int.mono' ((hmeas.pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]; exact hle y)
      refine ⟨norm_nonneg ξ, hmeas, hint, (integral_mono hint hJf_int hle).trans hwt_le⟩
    | cons d u' =>
      have hwd := hasCovJet_step_weakDeriv r.isOpen_strip hJf_cov hu a
      have hmeas : AEStronglyMeasurable (fun y => Jf (d :: u') y a) (volume.restrict r.period) :=
        aestronglyMeasurable_on_period_of_locallyIntegrableOn_strip hae hwd.2.1
      have hle : ∀ y : PlaneCoord, (Jf (d :: u') y a) ^ 2 * Real.exp (2 * g.D.δ * r.distance y) ≤
          (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets c f Jf y l) ^ 2) *
            Real.exp (2 * g.D.δ * r.distance y) := fun y => by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hl_mem : (d :: u').length ∈ Finset.range (g.D.k + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hu)
        refine le_trans ?_ (Finset.single_le_sum (f := fun l => (pieceJets c f Jf y l) ^ 2)
          (fun _ _ => sq_nonneg _) hl_mem)
        simp only [List.length_cons, pieceJets, covTensorNormSq, frameNormSq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        let wf : Fin (u'.length + 1) → Fin 2 := fun i => (d :: u').get i
        have hwf : List.ofFn wf = d :: u' := List.ofFn_get (d :: u')
        have h1 : (Jf (d :: u') y a) ^ 2 ≤ ∑ i : G.UnitFrame (I := I), (Jf (List.ofFn wf) y i) ^ 2 := by
          rw [hwf]; exact Finset.single_le_sum (f := fun i => (Jf (d :: u') y i) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        exact h1.trans (Finset.single_le_sum (f := fun v : Fin (u'.length + 1) → Fin 2 =>
          ∑ i : G.UnitFrame (I := I), (Jf (List.ofFn v) y i) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ wf))
      have hint : IntegrableOn (fun y => (Jf (d :: u') y a) ^ 2 * Real.exp (2 * g.D.δ * r.distance y)) r.period volume :=
        hJf_int.mono' ((hmeas.pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]; exact hle y)
      exact ⟨norm_nonneg ξ, hmeas, hint, (integral_mono hint hJf_int hle).trans hwt_le⟩
  -- Lift `WeightedL2On` to `Jft`
  have hJft_l2 : ∀ u : List (Fin 2), u.length ≤ g.D.k - 1 → ∀ idx : FieldIdx I,
      WeightedL2On r g.D.δ r.period (fun y => Jft u y idx) ‖ξ‖ := by
    intro u hu idx
    rcases idx with a | ⟨e, a⟩
    · exact hJft_base_l2 u (by omega) a
    · cases u with
      | nil =>
        have hkm : g.D.k = (g.D.k - 2) + 2 := by omega
        have hnil_ae : ∀ᵐ y ∂(volume.restrict r.strip),
            shiftedJet ft Jft_base e a [] y 0 = Jft_base [e] y a :=
          shiftedJet_nil_ae_eq r.isOpen_strip (m := g.D.k - 2)
            (hft_cd.of_le (by exact_mod_cast (by omega : 1 ≤ g.D.k - 2)))
            (hkm ▸ hJf_base) e a
        rw [ae_restrict_iff' r.isOpen_strip.measurableSet] at hnil_ae
        have hper_ae : (fun y => Jft_base [e] y a) =ᵐ[volume.restrict r.period]
            (fun y => shiftedJet ft Jft_base e a [] y 0) := by
          filter_upwards [hae, ae_restrict_of_ae hnil_ae] with y hy hyeq using (hyeq hy).symm
        exact weightedL2On_congr_ae hper_ae (hJft_base_l2 [e] (by simp; omega) a)
      | cons d u' =>
        exact hJft_base_l2 ((d :: u') ++ [e]) (by simp at hu ⊢; omega) a
  exact ⟨hftJet_cd, hft_pt, Jft, hJft_cov, hJft_inf, hJft_l2⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev
