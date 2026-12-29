import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.TargetTopo
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.Rotation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.ConstOrbitVanish
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Cylinder
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Ends
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Sobolev

/-!
# Vanishing of the Fredholm index on the constant-orbit cylinder (`Dq`)

For the constant-orbit cylinder `nd.sq` (`u(t,s) = q.loop t`, `H s = q.H`, `J s = nd.Jq`),
proves that `rs.Dq : rs.Wq →L[ℝ] rs.Yq` is bijective and hence `operatorIndex rs.Dq = 0`
([FH93, Prop. 9]).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd

open Set Filter Topology MeasureTheory Metric Matrix
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange hiding pt pt_zero pt_one contDiff_coord
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation hiding localMap_eq
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ENNReal ContDiff Manifold RealInnerProductSpace

/-! ### 1. Constant-in-`s` unitary frame, `EndPack`, and admissible cylindrical data -/

theorem sq_path_plus {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) : nd.sq.path.plus = nd.Jq := by
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 nd.sq.path.atPlus
  exact ((hs₀ s₀ le_rfl).2.symm).trans (nd.sq_J s₀)

theorem sq_path_minus {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) : nd.sq.path.minus = nd.Jq := by
  obtain ⟨s₀, hs₀⟩ := eventually_atBot.1 nd.sq.path.atMinus
  exact ((hs₀ s₀ le_rfl).2.symm).trans (nd.sq_J s₀)

/-- Bundle of translation-invariant presentation data for the constant-orbit cylinder `nd.sq`. -/
structure ConstOrbitPack {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) : Type 1 where
  Cn : FloerConnectionData nd.sq.includeData.1.raw
  C : CylFrame nd.sq.includeData.1.raw 0
  F_indep : ∀ y : PlaneCoord, efr C y = efr C (pt (y 0) C.T)
  P : EndPack C q nd.Jq C.T δ
  gap : ℝ
  gap_pos : 0 < gap
  δ_lt_gap : δ < gap
  hbound : ∀ u : ↥(orbitH1 (EuclideanSpace ℝ (Fin (2 * C.d)))), gap * ‖u.val‖ ≤ ‖P.A u‖
  D : CylindricalEllipticData (Fin (2 * C.d))
  hD : D.Admissible k (1 / 2) δ
  e : D.E
  e_lim : (D.endData e).limit = endLimit C.d P.S P.hS P.hSp
  e_wt : D.endWeight (1 / 2) δ e = δ

theorem constOrbitPack_exists {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (hnt : Nontrivial T.E) (nd : NeckGluingData T p q r k δ)
    (Cn : FloerConnectionData nd.sq.includeData.1.raw) :
    Nonempty (ConstOrbitPack nd) := by
  classical
  letI := T.σ.manifold
  letI := T.σ.finite
  letI : Nontrivial T.E := hnt
  let X := nd.sq.includeData.1.raw
  letI : ChartedSpace T.B X.target.M := X.target.charts
  letI : ChartedSpace X.target.B T.M := X.target.charts
  letI : SecondCountableTopology X.target.M := secondCountable_target T
  letI : Nontrivial X.target.E := hnt
  have hlift_sq : ∀ y : PlaneCoord, X.liftMap y = q.loop (y 0 : FloerTime) := nd.sq_map
  have hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap := by
    have h : X.liftMap = fun w : PlaneCoord => q.loop (w 0 : FloerTime) := funext hlift_sq
    rw [h]
    exact q.smooth.comp (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contMDiff
  obtain ⟨C0⟩ := exists_cylFrame (X := X) hu 0 (fun y _ => by
    rw [hlift_sq]; split_ifs <;> rfl)
  let C : CylFrame X 0 :=
    { d := C0.d
      T := C0.T
      pos := C0.pos
      le := C0.le
      jplus := fun s _ => by show nd.sq.path.J s = nd.sq.path.plus; rw [nd.sq_J, sq_path_plus nd]
      jminus := fun s _ => by show nd.sq.path.J s = nd.sq.path.minus; rw [nd.sq_J, sq_path_minus nd]
      F := fun y => C0.F (pt (y 0) C0.T)
      smooth := fun a v y hy => by
        have hlift_eq : ∀ w : PlaneCoord, X.liftMap w = X.liftMap (pt (w 0) C0.T) := fun w => by
          rw [hlift_sq, hlift_sq, pt_zero]
        have hy' : X.liftMap (pt (y 0) C0.T) ∈ (extChartAt X.target.I a).source := by
          rwa [← hlift_eq y]
        have hsm := (C0.smooth a v (pt (y 0) C0.T) hy').comp y
          (contDiff_pt (contDiff_coord 0) (contDiff_const (c := C0.T))).contDiffAt
        refine hsm.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        show toC X a (X.liftMap w) (C0.F (pt (w 0) C0.T) v) =
          toC X a (X.liftMap (pt (w 0) C0.T)) (C0.F (pt (w 0) C0.T) v)
        rw [hlift_eq w]
      periodic := fun y v => by
        have h1 : pt ((y + planeDir 0) 0) C0.T = pt (y 0) C0.T + planeDir 0 := by
          have : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir, EuclideanSpace.single_apply]
          rw [this]
          ext i; fin_cases i <;> simp [pt, planeDir, EuclideanSpace.single_apply]
        dsimp only
        rw [h1]
        exact C0.periodic (pt (y 0) C0.T) v
      cplx := fun y v => by
        have hlift : X.liftMap y = X.liftMap (pt (y 0) C0.T) := by
          rw [hlift_sq, hlift_sq, pt_zero]
        have hJ : X.path.J (y 1) = X.path.J (pt (y 0) C0.T 1) := by
          show nd.sq.path.J (y 1) = nd.sq.path.J (pt (y 0) C0.T 1)
          rw [nd.sq_J, nd.sq_J]
        have hkey : ∀ (m₁ m₂ : T.M) (J₁ J₂ : AlmostComplexStructure T.I T.M),
            m₁ = m₂ → J₁ = J₂ → (J₁.endo m₁ (C0.F (pt (y 0) C0.T) v) : T.E) =
              (J₂.endo m₂ (C0.F (pt (y 0) C0.T) v) : T.E) := by
          rintro m _ J _ rfl rfl; rfl
        exact (hkey _ _ _ _ hlift hJ).trans (C0.cplx (pt (y 0) C0.T) v)
      unitary := fun y v w => by
        have hlift : X.liftMap y = X.liftMap (pt (y 0) C0.T) := by
          rw [hlift_sq, hlift_sq, pt_zero]
        have hkey : ∀ (m₁ m₂ : T.M), m₁ = m₂ →
            T.σ.omega m₁ (C0.F (pt (y 0) C0.T) v) (C0.F (pt (y 0) C0.T) (J0 C0.d w)) =
            T.σ.omega m₂ (C0.F (pt (y 0) C0.T) v) (C0.F (pt (y 0) C0.T) (J0 C0.d w)) := by
          rintro m _ rfl; rfl
        exact (hkey _ _ hlift).trans (C0.unitary (pt (y 0) C0.T) v w)
      tail_pos := fun y v _ => by simp [pt_zero]
      tail_neg := fun y v _ => by simp [pt_zero] }
  have hF_indep : ∀ y : PlaneCoord, efr C y = efr C (pt (y 0) C.T) := fun y => by
    ext v
    rw [efr_apply, efr_apply]
    dsimp only [C]
    rw [pt_zero]
  have hJ_comp : T.σ.IsCompatibleWith nd.Jq := nd.sq_J C.T ▸ nd.sq.path.compatible C.T
  have hav : q.avoids nd.Jq δ := by
    have h : q.avoids nd.sq.path.plus δ := nd.sq.small.2.2.2.2
    rwa [sq_path_plus nd] at h
  obtain ⟨P⟩ := exists_endPack C q nd.Jq hJ_comp C.T δ (nd.sq_J C.T)
    (fun t => by rw [hlift_sq, pt_zero]) hav
  have hb := Asymptotic.Transport.transportBijective T.I T.boundaryless P.frame
  obtain ⟨-, A', hA', -, hgap⟩ := spectralClaim T.I T.boundaryless P.frame hb
  haveI : Nontrivial (EuclideanSpace ℝ (Fin (2 * C.d))) := (efr C 0).toEquiv.nontrivial
  obtain ⟨gap', hgap_is, hbound'⟩ := hgap inferInstance P.nonDegenerate
  have hAA' : A' = P.A := P.frame.operator_unique hA' P.isAsymptotic
  subst hAA'
  have hδ_lt_gap' : δ < gap' := by
    obtain ⟨a, ⟨u, hu0, ha⟩, hab⟩ := hgap_is.2.1
    exact hab ▸ hav (2 * C.d) P.frame u a hu0 ((P.isAsymptotic.2 u _).2 ha)
  let T' : ℝ := C.T
  let N : ℝ := max (T' + 3) 3
  have hN : 3 ≤ N := le_max_right _ _
  have hTN : T' + 3 ≤ N := le_max_left _ _
  let E : ∀ b : Bool, EndInput C δ T' b := fun b =>
    { p := q
      J := nd.Jq
      sref := C.T
      pack := P
      tail := ⟨fun w _ => hlift_sq w, fun w _ => hF_indep w, fun w _ => nd.sq_H (w 1)⟩ }
  let D := cylD C Cn hN (k + 2) E
  have hD : D.Admissible k (1 / 2) δ :=
    cylD_admissible C Cn hN (k + 2) E hu hTN nd.sq.small.1 nd.sq.small.2.1 nd.sq.small.2.2.1
  exact ⟨{
    Cn := Cn, C := C, F_indep := hF_indep, P := P, gap := gap', gap_pos := hgap_is.1,
    δ_lt_gap := hδ_lt_gap', hbound := hbound', D := D, hD := hD,
    e := (true : Bool), e_lim := rfl, e_wt := rfl }⟩

/-! ### 2. Global weak-equation equivalence and exponential conjugation -/

private theorem endOp_weakEquation_iff_Dinf {d : ℕ}
    {S : ℝ → EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d))}
    (hS : ContDiff ℝ ∞ S) (hSp : Function.Periodic S 1)
    {v g : PlaneCoord → (Fin (2 * d) → ℝ)} :
    (endOp d S).WeakEquation univ v g ↔
      (Dinf (endLimit d S hS hSp) 0).WeakEquation univ v ((2 : ℝ) • g) := by
  let L := endLimit d S hS hSp
  have hP := smoothElliptic_Dinf L 0 (endLimit_det_a₁ hS hSp) (endLimit_elliptic hS hSp)
  have hinv : ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ))⁻¹ = (2 : ℝ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hA : ∀ y dir, (endOp d S).A y dir = (1 / 2 : ℝ) • (Dinf L 0).A y dir := by
    intro y dir
    fin_cases dir
    · ext i j
      simp only [Fin.zero_eta, Fin.isValue]
      rw [Dinf_A_zero]
      unfold ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.M0
      simp only [endOp, L, endLimit, Fin.isValue, Fin.zero_eta,
        show (0 : Fin 2) = 0 from rfl, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
      rw [hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    · ext i j; simp [endOp, Dinf_A_one]
  have hB : ∀ y, (endOp d S).B y = (1 / 2 : ℝ) • (Dinf L 0).B y := by
    intro y; ext i j
    change (-(1 / 2 : ℝ) • (Jm d * matOf (S (y 0)))) i j = (1 / 2 : ℝ) * (N0 L 0 (y 0)) i j
    unfold N0
    simp only [L, endLimit, zero_smul, sub_zero, Matrix.smul_apply, smul_eq_mul]
    rw [hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hadj : ∀ b φ, IsChartTestFunction univ φ → ∀ y a,
      (endOp d S).adjointTest b φ y a = (1 / 2 : ℝ) * (Dinf L 0).adjointTest b φ y a := by
    intro b φ hφ y a
    rw [ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.adjointTest_apply,
      ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.adjointTest_apply]
    have h1 : (endOp d S).B y b a * φ y = (1 / 2 : ℝ) * ((Dinf L 0).B y b a * φ y) := by
      rw [hB y, Matrix.smul_apply, smul_eq_mul]; ring
    have h2 : ∀ dir : Fin 2,
        fderiv ℝ (fun z => (endOp d S).A z dir b a * φ z) y (planeDir dir) =
          (1 / 2 : ℝ) * fderiv ℝ (fun z => (Dinf L 0).A z dir b a * φ z) y (planeDir dir) := by
      intro dir
      have heq : (fun z => (endOp d S).A z dir b a * φ z) =
          fun z => (1 / 2 : ℝ) • ((Dinf L 0).A z dir b a * φ z) := by
        funext z; rw [hA z dir, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      have hdiff : DifferentiableAt ℝ (fun z => (Dinf L 0).A z dir b a * φ z) y :=
        ((((hP.1 dir b a 1).contDiffAt (isOpen_univ.mem_nhds (mem_univ y))).differentiableAt (by norm_num)).mul
          ((hφ.1 1).differentiable (by norm_num) y))
      rw [heq, fderiv_const_smul hdiff, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [h1, Finset.sum_congr rfl fun dir _ => h2 dir, ← Finset.mul_sum, ← mul_sub]
  have hdef : ∀ b φ, IsChartTestFunction univ φ →
      (endOp d S).defect univ v g b φ = (1 / 2 : ℝ) * (Dinf L 0).defect univ v ((2 : ℝ) • g) b φ := by
    intro b φ hφ
    unfold ChartFirstOrder.defect nodeDefectPairing
    have h1 : (∫ x in univ, ∑ a, v x a * (endOp d S).adjointTest b φ x a) =
        (1 / 2 : ℝ) * ∫ x in univ, ∑ a, v x a * (Dinf L 0).adjointTest b φ x a := by
      rw [← integral_mul_left]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hadj b φ hφ x a]; ring
    have h2 : (∫ x in univ, g x b * φ x) =
        (1 / 2 : ℝ) * ∫ x in univ, ((2 : ℝ) • g) x b * φ x := by
      rw [← integral_mul_left]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, h2, ← mul_sub]
  have hloc_iff : LocallyIntegrableOn g univ volume ↔ LocallyIntegrableOn ((2 : ℝ) • g) univ volume := by
    constructor
    · intro hg x hx; obtain ⟨s, hs, hi⟩ := hg x hx; exact ⟨s, hs, hi.smul (2 : ℝ)⟩
    · intro hg x hx
      obtain ⟨s, hs, hi⟩ := hg x hx
      refine ⟨s, hs, (hi.smul (1 / 2 : ℝ)).congr (Eventually.of_forall fun y => ?_)⟩
      simp only [Pi.smul_apply, smul_smul]; norm_num
  constructor
  · rintro ⟨hv, hg, heq⟩
    refine ⟨hv, hloc_iff.1 hg, fun b φ hφ => ?_⟩
    have h := heq b φ hφ
    rw [hdef b φ hφ] at h
    linarith
  · rintro ⟨hv, hg, heq⟩
    refine ⟨hv, hloc_iff.2 hg, fun b φ hφ => ?_⟩
    rw [hdef b φ hφ, heq b φ hφ, mul_zero]

/-- Exponential conjugation `Dinf L κ (e^{κ y₁} u) = e^{κ y₁} Dinf L 0 u` in weak form. -/
theorem Dinf_weakEquation_exp {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : EndLimit ι) (h₁ : ∀ t, (L.a₁ t).det ≠ 0) (κ : ℝ)
    {v g : PlaneCoord → ι → ℝ}
    (h : (Dinf L κ).WeakEquation univ v (fun y => Real.exp (κ * y 1) • g y)) :
    (Dinf L 0).WeakEquation univ (fun y => Real.exp (-(κ * y 1)) • v y) g := by
  have hloc_smul : ∀ (c : ℝ) {f : PlaneCoord → ι → ℝ},
      LocallyIntegrableOn f univ volume →
      LocallyIntegrableOn (fun y => Real.exp (c * y 1) • f y) univ volume := by
    intro c f hf x hx
    have hcont : Continuous (fun y : PlaneCoord => Real.exp (c * y 1)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1))
    obtain ⟨s, hs, hi⟩ := hf x hx
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hs
    obtain ⟨M, hM⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨univ ∩ ball x (r / 2), inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x (half_pos hr)), ?_⟩
    have hsub' : univ ∩ ball x (r / 2) ⊆ s := fun y ⟨hyu, hy⟩ =>
      hsub ⟨ball_subset_ball (by linarith) hy, hyu⟩
    have hi' : IntegrableOn f (univ ∩ ball x (r / 2)) volume := hi.mono_set hsub'
    refine (hi'.norm.const_mul (max M 0)).mono'
      (hcont.aestronglyMeasurable.smul hi'.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (isOpen_univ.inter isOpen_ball).measurableSet] with y hy
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hMy : Real.exp (c * y 1) ≤ max M 0 := by
      have h1 := hM y (ball_subset_closedBall hy.2)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      exact h1.trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hMy (norm_nonneg _)
  have h1 : LocallyIntegrableOn (fun y => Real.exp (-(κ * y 1)) • v y) univ volume := by
    simpa [neg_mul] using hloc_smul (-κ) h.1
  have h2 : LocallyIntegrableOn g univ volume := by
    have h' := hloc_smul (-κ) h.2.1
    have heq : (fun y => Real.exp (-κ * y 1) • (Real.exp (κ * y 1) • g y)) = g := by
      funext y; rw [smul_smul, ← Real.exp_add]; simp
    rwa [heq] at h'
  refine ⟨h1, h2, fun b φ hφ => ?_⟩
  let e : PlaneCoord → ℝ := fun y => Real.exp (-(κ * y 1))
  have he_sm : ContDiff ℝ ∞ e :=
    Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_coord 1)).neg)
  let ψ : PlaneCoord → ℝ := fun y => e y * φ y
  have hψ : IsChartTestFunction univ ψ :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.test_mul isOpen_univ
      (fun m => (he_sm.of_le (by exact_mod_cast le_top)).contDiffOn) hφ
  have he_d0 : ∀ y, fderiv ℝ e y (planeDir 0) = 0 := fun y => by
    have hf : HasFDerivAt e (e y • -(κ • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) y :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul κ).neg).exp
    rw [hf.fderiv]
    simp [planeDir, EuclideanSpace.single_apply]
  have he_d1 : ∀ y, fderiv ℝ e y (planeDir 1) = -κ * e y := fun y => by
    have hf : HasFDerivAt e (e y • -(κ • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) y :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul κ).neg).exp
    rw [hf.fderiv]
    simp [planeDir, EuclideanSpace.single_apply]; ring
  have hadj : ∀ y a, (Dinf L κ).adjointTest b ψ y a = e y * (Dinf L 0).adjointTest b φ y a := by
    intro y a
    rw [ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.adjointTest_apply,
      ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.adjointTest_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hM_sm : DifferentiableAt ℝ (fun z => M0 L (z 0) b a) y :=
      ((contDiff_M0 L h₁ b a).comp (contDiff_coord 0)).differentiable (by simp) y
    have hφ_d : DifferentiableAt ℝ φ y := (hφ.1 1).differentiable (by norm_num) y
    have he_d : DifferentiableAt ℝ e y := he_sm.differentiable (by simp) y
    have h0 : fderiv ℝ (fun z => (Dinf L κ).A z 0 b a * ψ z) y (planeDir 0) =
        e y * fderiv ℝ (fun z => (Dinf L 0).A z 0 b a * φ z) y (planeDir 0) := by
      have hLHS : (fun z => (Dinf L κ).A z 0 b a * ψ z) =
          fun z => e z * (M0 L (z 0) b a * φ z) := by
        funext z; rw [Dinf_A_zero]; simp only [ψ]; ring
      have hRHS : (fun z => (Dinf L 0).A z 0 b a * φ z) =
          fun z => M0 L (z 0) b a * φ z := by
        funext z; rw [Dinf_A_zero]
      rw [hLHS, hRHS, fderiv_mul he_d (hM_sm.mul hφ_d)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        he_d0 y, mul_zero, add_zero]
    have h1_d : fderiv ℝ (fun z => (Dinf L κ).A z 1 b a * ψ z) y (planeDir 1) =
        (1 : Matrix ι ι ℝ) b a * (-κ * e y * φ y + e y * fderiv ℝ φ y (planeDir 1)) := by
      have hLHS : (fun z => (Dinf L κ).A z 1 b a * ψ z) =
          fun z => (1 : Matrix ι ι ℝ) b a • (e z * φ z) := by
        funext z; rw [Dinf_A_one]; simp [ψ]
      rw [hLHS, fderiv_const_smul (he_d.mul hφ_d), fderiv_mul he_d hφ_d]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
        he_d1 y]
      ring
    have h1_0 : fderiv ℝ (fun z => (Dinf L 0).A z 1 b a * φ z) y (planeDir 1) =
        (1 : Matrix ι ι ℝ) b a * fderiv ℝ φ y (planeDir 1) := by
      have hRHS : (fun z => (Dinf L 0).A z 1 b a * φ z) =
          fun z => (1 : Matrix ι ι ℝ) b a • φ z := by
        funext z; rw [Dinf_A_one]; simp
      rw [hRHS, fderiv_const_smul hφ_d]
      simp [smul_eq_mul]
    have hB_eq : (Dinf L κ).B y b a = (Dinf L 0).B y b a - κ * (1 : Matrix ι ι ℝ) b a := by
      simp [Dinf, N0]
    rw [h0, h1_d, h1_0, hB_eq]
    simp only [ψ]
    ring
  have hdef0 := h.2.2 b ψ hψ
  unfold ChartFirstOrder.defect nodeDefectPairing at hdef0 ⊢
  refine Eq.trans ?_ hdef0
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hadj x a]
    simp only [Pi.smul_apply, smul_eq_mul, e]
    ring
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, ψ, e]
    have hexp : Real.exp (κ * x 1) * Real.exp (-(κ * x 1)) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination g x b * φ x * hexp.symm

/-- Equivalence of `FloerWeakEquation cp.Cn .trajectory ξ η` and `(Dinf L 0).WeakEquation univ v (2 • g)`
on the constant-orbit cylinder. -/
theorem weakEq_iff_Dinf_const {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) (cp : ConstOrbitPack nd)
    {ξ : FloerAlong nd.sq.includeData.1.raw} {η : FloerForms nd.sq.includeData.1.raw}
    (hξp : IsPeriodicAE ξ) (hηp : IsPeriodicAE η)
    (hηA : AntiLinearForm nd.sq.includeData.1.raw η)
    (hξs : nd.sq.includeData.1.raw.IsLocalSobolev k ξ)
    (hηs : nd.sq.includeData.1.raw.IsLocalSobolev (k - 1) (fun y => η y (planeDir 0))) :
    FloerWeakEquation cp.Cn .trajectory ξ η ↔
      (Dinf (endLimit cp.C.d cp.P.S cp.P.hS cp.P.hSp) 0).WeakEquation univ
        (fun y => (esrc cp.C cp.C.T (y 0)).symm (ξ y))
        ((2 : ℝ) • fun y => (etgt cp.C cp.C.T (y 0)).symm (η y (planeDir 0))) := by
  classical
  letI := T.σ.manifold
  letI := T.σ.finite
  let X := nd.sq.includeData.1.raw
  letI : ChartedSpace T.B X.target.M := X.target.charts
  letI : ChartedSpace X.target.B T.M := X.target.charts
  have hlift_sq : ∀ y : PlaneCoord, X.liftMap y = q.loop (y 0 : FloerTime) := nd.sq_map
  have hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap := by
    have h : X.liftMap = fun w : PlaneCoord => q.loop (w 0 : FloerTime) := funext hlift_sq
    rw [h]
    exact q.smooth.comp (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contMDiff
  have hmatch : FloerLocalCoefficients cp.Cn univ id (fun _ => ContinuousLinearMap.id ℝ PlaneCoord)
      (fun y => esrc cp.C cp.C.T (y 0)) (fun y => etgt cp.C cp.C.T (y 0)) (endOp cp.C.d cp.P.S) :=
    end_coefficients cp.C cp.Cn hu cp.P.S cp.C.T isOpen_univ (fun z _ => cp.F_indep z)
      (fun z _ x => by
        rw [neg_smul]
        exact Bc_end cp.C cp.Cn hu cp.P isOpen_univ (fun w _ => hlift_sq w)
          (fun w _ => cp.F_indep w) (fun w _ => nd.sq_H (w 1)) z trivial x)
  have hS_sm : IsSmoothFrameAlong X univ id (fun y => esrc cp.C cp.C.T (y 0)) := by
    intro P v z hz
    have hsm := (P.frame.contDiff.contDiffAt).comp z (efr_smooth cp.C P.base ((eu cp.C.d).symm v) z hz.2)
    refine (hsm.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).contDiffWithinAt
    show P.frame (toC X P.base (X.liftMap y) (efr cp.C (pt (y 0) cp.C.T) ((eu cp.C.d).symm v))) =
      P.frame (toC X P.base (X.liftMap y) (efr cp.C y ((eu cp.C.d).symm v)))
    rw [← cp.F_indep y]
  have hT_sm : IsSmoothFrameAlong X univ id (fun y => etgt cp.C cp.C.T (y 0)) := by
    intro P v z hz
    have hsm := (P.frame.contDiff.contDiffAt).comp z (efr_smooth cp.C P.base (negJ cp.C.d ((eu cp.C.d).symm v)) z hz.2)
    refine (hsm.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).contDiffWithinAt
    show P.frame (toC X P.base (X.liftMap y) (efr cp.C (pt (y 0) cp.C.T) (negJ cp.C.d ((eu cp.C.d).symm v)))) =
      P.frame (toC X P.base (X.liftMap y) (efr cp.C y (negJ cp.C.d ((eu cp.C.d).symm v))))
    rw [← cp.F_indep y]
  have hL_sm : SmoothCoeff (endOp cp.C.d cp.P.S) univ := by
    refine ⟨fun d i j m => contDiffOn_const, fun i j m => ?_⟩
    have hcd : ContDiff ℝ ∞ (fun y : PlaneCoord => (endOp cp.C.d cp.P.S).B y i j) := by
      have h1 := ((endLimit cp.C.d cp.P.S cp.P.hS cp.P.hSp).smooth_b.2 i j).comp (contDiff_coord 0)
      exact h1
    exact (hcd.of_le (by exact_mod_cast le_top)).contDiffOn
  have hids : IsSmoothLiftModPeriod univ id (fun _ => ContinuousLinearMap.id ℝ PlaneCoord) :=
    fun y _ => ⟨univ, id, ⟨isOpen_univ, mem_univ y, contDiffOn_id, fun _ _ => ⟨0, by simp⟩⟩,
      Subset.rfl, fderiv_id⟩
  have hidb : ∀ y ∈ (univ : Set PlaneCoord), Function.Bijective (ContinuousLinearMap.id ℝ PlaneCoord) :=
    fun _ _ => Function.bijective_id
  have hu_patch : ∀ P : FloerPatch X, ContDiffOn ℝ ∞ P.uCoord P.region := fun P => by
    have h : P.uCoord = uC X P.base := by
      funext y; show X.localMap P.base (floerTS y) = uC X P.base y
      rw [FloerThickening.Bridge.localMap_eq]; rfl
    rw [h]
    exact (contDiffOn_uC hu P.base).mono fun y hy => P.inPatch (subset_closure hy)
  rw [← endOp_weakEquation_iff_Dinf cp.P.hS cp.P.hSp]
  constructor
  · intro hw
    have hsolve : ∀ P : FloerPatch X, ∃ G, P.WeakColumns (P.vCoord ξ) G ∧
        ∀ᵐ y ∂(volume.restrict P.region), Cond cp.Cn ξ η P.base G y := by
      intro P
      obtain ⟨⟨U, V, hj⟩, hall⟩ := hw P
      refine ⟨V, hj.2, ?_⟩
      filter_upwards [hall U V hj, first_columns P U hj.1 (hu_patch P)] with y h1 h2
      have h := h1 (planeDir 0)
      rw [h2, floerTS_time] at h
      exact h
    exact chart_forward cp.Cn ξ η hξp hηp hξs hηs hsolve isOpen_univ hids hidb
      hS_sm hT_sm hL_sm hmatch (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  · intro hweq P
    let LL : LocalLift id univ :=
      { V := univ, f := id, g := id, isOpen_V := isOpen_univ, V_sub := Subset.rfl,
        smooth_f := fun _ => contDiffOn_id, isOpen_image := by rw [image_id]; exact isOpen_univ,
        smooth_g := fun _ => contDiffOn_id, left_inv := fun _ _ => rfl,
        lift_eq := fun _ _ => ⟨0, by simp⟩ }
    have hcond : ∀ G : FloerColumns X, P.WeakColumns (P.vCoord ξ) G →
        ∀ᵐ y ∂(volume.restrict P.region), Cond cp.Cn ξ η P.base G y := by
      intro G hG
      have hloc : ∀ y0 : P.region, ∃ N : Set PlaneCoord, IsOpen N ∧ y0.1 ∈ N ∧
          ∀ᵐ y ∂volume.restrict N, Cond cp.Cn ξ η P.base G y := fun y0 => by
        obtain ⟨N, hNo, hy0N, -, hN⟩ := chart_backward cp.Cn ξ η hξp hηp hξs hηs isOpen_univ
          hids hidb hS_sm hT_sm hL_sm hmatch (Eventually.of_forall fun _ => rfl)
          (Eventually.of_forall fun _ => rfl) hweq P G hG LL (mem_univ y0.1) 0 y0.2 (by simp [LL])
        exact ⟨N, hNo, hy0N, hN⟩
      choose N hNo hy0N hNae using hloc
      -- Exhaust `P.region` by compact sets `K n := closure P.region ∩ {y | ∀ z ∈ P.regionᶜ, 1/(n+1) ≤ dist y z}`
      let K : ℕ → Set PlaneCoord := fun n =>
        closure P.region ∩ {y : PlaneCoord | ∀ z ∈ P.regionᶜ, (1 : ℝ) / (n + 1 : ℕ) ≤ dist y z}
      have hK_sub : ∀ n, K n ⊆ P.region := fun n y ⟨_, hdist⟩ => by
        by_contra hy
        have h := hdist y hy
        rw [dist_self] at h
        have hpos : (0 : ℝ) < (1 : ℝ) / (n + 1 : ℕ) := by positivity
        linarith
      have hK_closed : ∀ n, IsClosed (K n) := fun n => by
        refine isClosed_closure.inter ?_
        have : {y : PlaneCoord | ∀ z ∈ P.regionᶜ, (1 : ℝ) / (n + 1 : ℕ) ≤ dist y z} =
            ⋂ z ∈ P.regionᶜ, {y : PlaneCoord | (1 : ℝ) / (n + 1 : ℕ) ≤ dist y z} := by
          ext y; simp
        rw [this]
        exact isClosed_biInter fun z _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
      have hK_comp : ∀ n, IsCompact (K n) := fun n =>
        P.isCompact_closure.of_isClosed_subset (hK_closed n) inter_subset_left
      have hK_ae : ∀ n, ∀ᵐ y ∂volume.restrict (K n), Cond cp.Cn ξ η P.base G y := fun n => by
        obtain ⟨t, ht⟩ := (hK_comp n).elim_finite_subcover
          (fun y0 : P.region => N y0) (fun y0 => hNo y0)
          (fun y hy => mem_iUnion.2 ⟨⟨y, hK_sub n hy⟩, hy0N ⟨y, hK_sub n hy⟩⟩)
        refine ae_restrict_of_ae_restrict_of_subset ht ?_
        have hunion : ∀ s : Finset P.region,
            ∀ᵐ y ∂volume.restrict (⋃ y0 ∈ s, N y0), Cond cp.Cn ξ η P.base G y := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons y0 s hy0 ih =>
            have hbi : (⋃ a ∈ Finset.cons y0 s hy0, N a) = N y0 ∪ ⋃ a ∈ s, N a := by ext y; simp
            rw [hbi, ae_restrict_union_iff]
            exact ⟨hNae y0, ih⟩
        exact hunion t
      have hK_meas : ∀ n, MeasurableSet (K n) := fun n => (hK_closed n).measurableSet
      have hmem : ∀ n, ∀ᵐ y ∂volume, y ∈ K n → Cond cp.Cn ξ η P.base G y := fun n =>
        (ae_restrict_iff' (hK_meas n)).1 (hK_ae n)
      rw [ae_restrict_iff' P.isOpen_region.measurableSet]
      filter_upwards [ae_all_iff.2 hmem] with y hy hyP
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 P.isOpen_region y hyP
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      refine hy n ⟨subset_closure hyP, fun z hz => ?_⟩
      have hle : r ≤ dist y z := by
        by_contra hlt; push_neg at hlt; exact hz (hball (by rwa [mem_ball, dist_comm]))
      push_cast; linarith
    have hsm := hu_patch P
    have hk1 : 1 ≤ k := le_trans (by norm_num) nd.sq.small.1
    refine ⟨?_, fun U V hj => ?_⟩
    · have hV := hξs P
      choose g hg using fun (c : Fin P.dim) (d : Fin 2) =>
        (FloerThickening.Bridge.weak_one P.isOpen_region (k := k) hk1 (hV c)).2 d
      refine ⟨fun d y => fderiv ℝ P.uCoord y (planeDir d),
        fun d y => P.frame.symm (fun c => g c d y), fun d c => classical_component P hsm d c,
        fun d c => ?_⟩
      refine FloerThickening.Bridge.weak_congr P.isOpen_region (hg c d).1
        EventuallyEq.rfl (Eventually.of_forall fun y => ?_)
      exact (congrFun (P.frame.apply_symm_apply (fun c => g c d y)) c).symm
    · show ∀ᵐ y ∂(volume.restrict P.region), ∀ v : PlaneCoord, _
      filter_upwards [hcond V hj.2, first_columns P U hj.1 hsm, ae_restrict_of_ae hηA,
        ae_restrict_mem P.isOpen_region.measurableSet] with y h1 h2 h3 hy v
      have h := all_of_cond cp.Cn ξ η (P.inPatch (subset_closure hy)) h3 h1 v
      rw [h2]; exact h

/-! ### 3. Relative frame transfer between `esrc` / `etgt` and tube coordinates -/

theorem esrc_relFrame {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) (cp : ConstOrbitPack nd) (A : FloerTube q) (m : ℕ) :
    ∃ RF : FloerRelativeFrame nd.sq.includeData.1.raw A (Fin (2 * cp.C.d)) m univ,
      ∀ y : PlaneCoord, RF.frame y = esrc cp.C cp.C.T (y 0) := by
  letI := T.σ.manifold
  letI : ChartedSpace T.B nd.sq.includeData.1.raw.target.M := nd.sq.includeData.1.raw.target.charts
  letI : ChartedSpace nd.sq.includeData.1.raw.target.B T.M := nd.sq.includeData.1.raw.target.charts
  have hlift_sq : ∀ y : PlaneCoord, nd.sq.includeData.1.raw.liftMap y = q.loop (y 0 : FloerTime) :=
    nd.sq_map
  have hes : ∀ (t0 : ℝ) (v : Fin (2 * cp.C.d) → ℝ),
      ContDiffAt ℝ ∞ (fun t : ℝ => toC nd.sq.includeData.1.raw (q.loop (t0 : FloerTime)) (q.loop (t : FloerTime))
        (esrc cp.C cp.C.T t v)) t0 := by
    intro t0 v
    have hy : nd.sq.includeData.1.raw.liftMap (pt t0 cp.C.T) ∈ (extChartAt nd.sq.includeData.1.raw.target.I (q.loop (t0 : FloerTime))).source := by
      rw [hlift_sq, pt_zero]; exact mem_extChartAt_source _
    have hsm := (efr_smooth cp.C (q.loop (t0 : FloerTime)) ((eu cp.C.d).symm v) (pt t0 cp.C.T) hy).comp t0
      (contDiff_pt contDiff_id (contDiff_const (c := cp.C.T))).contDiffAt
    refine hsm.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show toC nd.sq.includeData.1.raw (q.loop (t0 : FloerTime)) (q.loop (t : FloerTime)) (efr cp.C (pt t cp.C.T) ((eu cp.C.d).symm v)) =
      toC nd.sq.includeData.1.raw (q.loop (t0 : FloerTime)) (nd.sq.includeData.1.raw.liftMap (pt t cp.C.T)) (efr cp.C (pt t cp.C.T) ((eu cp.C.d).symm v))
    rw [hlift_sq, pt_zero]
  have hper : ∀ t : ℝ, esrc cp.C cp.C.T (t + 1) = esrc cp.C cp.C.T t := fun t => by
    ext v; unfold esrc; simp [efr_pt_per]
  refine ⟨relFrame (C := cp.C) (A := A) (esrc cp.C cp.C.T) hper hes m univ (fun y _ => hlift_sq y), fun _ => rfl⟩

theorem etgt_relFrame {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) (cp : ConstOrbitPack nd) (A : FloerTube q) (m : ℕ) :
    ∃ RF : FloerRelativeFrame nd.sq.includeData.1.raw A (Fin (2 * cp.C.d)) m univ,
      ∀ y : PlaneCoord, RF.frame y = etgt cp.C cp.C.T (y 0) := by
  letI := T.σ.manifold
  letI : ChartedSpace T.B nd.sq.includeData.1.raw.target.M := nd.sq.includeData.1.raw.target.charts
  letI : ChartedSpace nd.sq.includeData.1.raw.target.B T.M := nd.sq.includeData.1.raw.target.charts
  have hlift_sq : ∀ y : PlaneCoord, nd.sq.includeData.1.raw.liftMap y = q.loop (y 0 : FloerTime) :=
    nd.sq_map
  have hes : ∀ (t0 : ℝ) (v : Fin (2 * cp.C.d) → ℝ),
      ContDiffAt ℝ ∞ (fun t : ℝ => toC nd.sq.includeData.1.raw (q.loop (t0 : FloerTime)) (q.loop (t : FloerTime))
        (etgt cp.C cp.C.T t v)) t0 := by
    intro t0 v
    have hy : nd.sq.includeData.1.raw.liftMap (pt t0 cp.C.T) ∈ (extChartAt nd.sq.includeData.1.raw.target.I (q.loop (t0 : FloerTime))).source := by
      rw [hlift_sq, pt_zero]; exact mem_extChartAt_source _
    have hsm := (efr_smooth cp.C (q.loop (t0 : FloerTime)) (negJ cp.C.d ((eu cp.C.d).symm v))
      (pt t0 cp.C.T) hy).comp t0 (contDiff_pt contDiff_id (contDiff_const (c := cp.C.T))).contDiffAt
    refine hsm.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show toC nd.sq.includeData.1.raw (q.loop (t0 : FloerTime)) (q.loop (t : FloerTime))
        (efr cp.C (pt t cp.C.T) (negJ cp.C.d ((eu cp.C.d).symm v))) =
      toC nd.sq.includeData.1.raw (q.loop (t0 : FloerTime)) (nd.sq.includeData.1.raw.liftMap (pt t cp.C.T))
        (efr cp.C (pt t cp.C.T) (negJ cp.C.d ((eu cp.C.d).symm v)))
    rw [hlift_sq, pt_zero]
  have hper : ∀ t : ℝ, etgt cp.C cp.C.T (t + 1) = etgt cp.C cp.C.T t := fun t => by
    ext v; unfold etgt; simp [efr_pt_per]
  refine ⟨relFrame (C := cp.C) (A := A) (etgt cp.C cp.C.T) hper hes m univ (fun y _ => hlift_sq y), fun _ => rfl⟩

theorem relFrame_bdCoeff {X : FloerCylinderInput} {e : FloerEnd X.target}
    {A : FloerTube e} {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (R : FloerRelativeFrame X A ι m univ) (N : ℝ) :
    (∀ (i : Fin A.n) (j : ι),
      BdCoeff N m (fun y => R.toTube y (Pi.single j 1) i)) ∧
    (∀ (j : ι) (i : Fin A.n),
      BdCoeff N m (fun y => R.ofTube y (Pi.single i 1) j)) := by
  have hto : ∀ (i : Fin A.n) (j : ι), BdCoeff N m (fun y => R.toTube y (Pi.single j 1) i) := by
    intro i j
    let L : ((ι → ℝ) →L[ℝ] (Fin A.n → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin A.n => ℝ) i).comp
        (ContinuousLinearMap.apply ℝ (Fin A.n → ℝ) (Pi.single j 1))
    refine ⟨fun r => L.contDiff.comp_contDiffOn ((R.smooth_toTube r).mono (subset_univ _)),
      fun y => congrArg L (R.periodic_toTube y), fun l hl => ?_⟩
    obtain ⟨C, hC⟩ := R.bound_toTube
    refine ⟨‖L‖ * C, fun y _ => ?_⟩
    have hsm : ContDiffAt ℝ (l : WithTop ℕ∞) R.toTube y :=
      (R.smooth_toTube l).contDiffAt (isOpen_univ.mem_nhds (mem_univ y))
    change ‖iteratedFDeriv ℝ l (L ∘ R.toTube) y‖ ≤ _
    rw [L.iteratedFDeriv_comp_left hsm le_rfl]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (hC y (mem_univ y) l hl) (norm_nonneg L))
  have hof : ∀ (j : ι) (i : Fin A.n), BdCoeff N m (fun y => R.ofTube y (Pi.single i 1) j) := by
    intro j i
    let L : ((Fin A.n → ℝ) →L[ℝ] (ι → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp
        (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single i 1))
    refine ⟨fun r => L.contDiff.comp_contDiffOn ((R.smooth_ofTube r).mono (subset_univ _)),
      fun y => congrArg L (R.periodic_ofTube y), fun l hl => ?_⟩
    obtain ⟨C, hC⟩ := R.bound_ofTube
    refine ⟨‖L‖ * C, fun y _ => ?_⟩
    have hsm : ContDiffAt ℝ (l : WithTop ℕ∞) R.ofTube y :=
      (R.smooth_ofTube l).contDiffAt (isOpen_univ.mem_nhds (mem_univ y))
    change ‖iteratedFDeriv ℝ l (L ∘ R.ofTube) y‖ ≤ _
    rw [L.iteratedFDeriv_comp_left hsm le_rfl]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (hC y (mem_univ y) l hl) (norm_nonneg L))
  exact ⟨hto, hof⟩

/-! ### 4. Injectivity of `rs.Dq` -/

/-- Local `L²` regularity of the periodic frame-coordinate representative `v` of `ξ ∈ sourceCarrier`. -/
private theorem constOrbit_v_loc {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) (rs : RotationSystem nd) (cp : ConstOrbitPack nd)
    {ξ : FloerAlong nd.sq.includeData.1.raw}
    (hξ_mem : ξ ∈ rs.msq.choice.sourceCarrier)
    {v : PlaneCoord → (Fin (2 * cp.C.d) → ℝ)}
    (hv_ae : (fun y => (esrc cp.C cp.C.T (y 0)).symm (ξ y)) =ᵐ[volume] v) :
    IsChartSobolevLocVec univ 0 2 v := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X := nd.sq.includeData.1.raw
  letI : ChartedSpace T.B X.target.M := X.target.charts
  letI : ChartedSpace X.target.B T.M := X.target.charts
  have hlift_sq : ∀ y : PlaneCoord, X.liftMap y = q.loop (y 0 : FloerTime) := nd.sq_map
  have hu : ContMDiff 𝓘(ℝ, PlaneCoord) X.target.I ∞ X.liftMap := by
    have h : X.liftMap = fun w : PlaneCoord => q.loop (w 0 : FloerTime) := funext hlift_sq
    rw [h]
    exact q.smooth.comp (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contMDiff
  intro i V hVo hVc
  refine FloerBridge.sob_ae hVo ?_ (ae_restrict_of_ae (hv_ae.mono fun y hy => congrFun hy i))
  refine isChartSobolev_of_compact_local hVo hVc.1 fun z _ => ?_
  have hsrc_open : IsOpen {y : PlaneCoord | X.liftMap y ∈ (extChartAt X.target.I (X.liftMap z)).source} :=
    (isOpen_extChartAt_source (I := X.target.I) _).preimage (Norm.continuous_liftMap X)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hsrc_open z (mem_extChartAt_source _)
  let c0 := rs.msq.choice
  have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
    c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
      ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
  let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
  let P : FloerPatch X :=
    { base := X.liftMap z, dim := (c0.patch j0).dim, frame := (c0.patch j0).frame,
      region := ball z (r / 2), isOpen_region := isOpen_ball,
      isCompact_closure := (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall,
      inPatch := fun w hw => hsub (closedBall_subset_ball (by linarith) (closure_ball_subset_closedBall hw)) }
  have hP0 : ∀ j : Fin P.dim, IsChartSobolev (ball z (r / 2)) 0 2 (fun y => P.expr ξ y j) := fun j => by
    obtain ⟨G, hG⟩ := hξ_mem.2.1 P j
    exact ⟨G, fun ab hab => hG ab (by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
      omega)⟩
  let U0 := ball z (3 * r / 4)
  have hU0_src : ∀ y ∈ U0, X.liftMap y ∈ (extChartAt X.target.I (X.liftMap z)).source := fun y hy =>
    hsub (ball_subset_ball (by linarith) hy)
  let A : PlaneCoord → ((Fin P.dim → ℝ) →L[ℝ] (Fin (2 * cp.C.d) → ℝ)) := fun y =>
    ((esrc cp.C cp.C.T (y 0)).symm : X.target.E →L[ℝ] (Fin (2 * cp.C.d) → ℝ)).comp
      ((X.fromCoords (X.liftMap z) (extChartAt X.target.I (X.liftMap z) (X.liftMap y))).comp
        (P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] X.target.E))
  have hA_sm : ∀ m : ℕ, ContDiffOn ℝ m A U0 := by
    intro m
    refine (ContDiffOn.of_le ?_ (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) :
      (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))
    intro y hy
    have hinv := (contDiffOn_invPsi cp.C hu (X.liftMap z)).contDiffAt
      ((isOpen_dom hu (X.liftMap z)).mem_nhds (hU0_src y hy))
    have hcomp : ContDiffAt ℝ ∞ (fun w =>
        ((eu cp.C.d : EuclideanSpace ℝ (Fin (2 * cp.C.d)) →L[ℝ] (Fin (2 * cp.C.d) → ℝ)).comp
          ((Psi cp.C (X.liftMap z) w).inverse.comp (P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] X.target.E)))) y :=
      contDiffAt_const.clm_comp (hinv.clm_comp contDiffAt_const)
    refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_dom hu (X.liftMap z)).mem_nhds (hU0_src y hy)] with w hw
    refine ContinuousLinearMap.ext fun u => ?_
    have h1 := Psi_inv_apply cp.C (X.liftMap z) w hw
      ((efr cp.C w).symm (fromC X (X.liftMap z) (extChartAt X.target.I (X.liftMap z) (X.liftMap w))
        (P.frame.symm u)))
    rw [Psi_apply, ContinuousLinearEquiv.apply_symm_apply, toC_fromC hw] at h1
    change eu cp.C.d ((efr cp.C (pt (w 0) cp.C.T)).symm
        (fromC X (X.liftMap z) (extChartAt X.target.I (X.liftMap z) (X.liftMap w)) (P.frame.symm u))) =
      eu cp.C.d ((Psi cp.C (X.liftMap z) w).inverse (P.frame.symm u))
    rw [← cp.F_indep w, ← h1]
  refine ⟨ball z (r / 2), isOpen_ball, mem_ball_self (half_pos hr), ?_⟩
  have hsob_A := FloerBridge.sob_clm isOpen_ball isOpen_ball
    ⟨(isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩ A hA_sm hP0 i
  refine FloerBridge.sob_ae isOpen_ball hsob_A ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
  have hys : X.liftMap y ∈ (extChartAt X.target.I (X.liftMap z)).source :=
    hU0_src y (ball_subset_ball (by linarith) hy)
  change (esrc cp.C cp.C.T (y 0)).symm
      (X.fromCoords (X.liftMap z) (extChartAt X.target.I (X.liftMap z) (X.liftMap y))
        (P.frame.symm (P.frame (X.toCoords (X.liftMap z) (X.liftMap y) (ξ y))))) i =
    (esrc cp.C cp.C.T (y 0)).symm (ξ y) i
  rw [P.frame.symm_apply_apply]
  have hfc := FloerConnectionSection.Connection.fromCoords_toCoords X (X.liftMap z) hys.1 (ξ y)
  exact congrArg (fun v => (esrc cp.C cp.C.T (y 0)).symm v i) hfc

/-- Weighted `L²` integrability of `e^{-δ |y 1|} v (reflectAt b y)` on `endPeriod`. -/
private theorem constOrbit_v_decay_end {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) (rs : RotationSystem nd) (cp : ConstOrbitPack nd)
    {ξ : FloerAlong nd.sq.includeData.1.raw}
    (hξ_mem : ξ ∈ rs.msq.choice.sourceCarrier)
    {v : PlaneCoord → (Fin (2 * cp.C.d) → ℝ)}
    (hv_ae : (fun y => (esrc cp.C cp.C.T (y 0)).symm (ξ y)) =ᵐ[volume] v)
    (hv_meas : AEStronglyMeasurable v volume)
    (b : Bool) :
    IntegrableOn (fun y => Real.exp (-(2 * δ * |y 1|)) * (v (reflectAt b y) ⬝ᵥ v (reflectAt b y)))
      (endPeriod rs.msq.choice.cut) := by
  letI := T.σ.manifold
  let X := nd.sq.includeData.1.raw
  letI : ChartedSpace T.B X.target.M := X.target.charts
  letI : ChartedSpace X.target.B T.M := X.target.charts
  have hlift_sq : ∀ y : PlaneCoord, X.liftMap y = q.loop (y 0 : FloerTime) := nd.sq_map
  have hR : (0 : ℝ) ≤ rs.msq.choice.cut := rs.msq.choice.zero_le_cut
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have hstrip_ae : ∀ᵐ y ∂volume.restrict (endPeriod rs.msq.choice.cut),
      y ∈ endStrip rs.msq.choice.cut :=
    ae_mono (FloerEndMap.period_le rs.msq.choice.cut)
      (ae_restrict_mem (FloerEndMap.isOpen_endStrip rs.msq.choice.cut).measurableSet)
  have hmeas_v : AEStronglyMeasurable (fun y => Real.exp (-(2 * δ * |y 1|)) *
      (v (reflectAt b y) ⬝ᵥ v (reflectAt b y))) (volume.restrict (endPeriod rs.msq.choice.cut)) := by
    have h2 : AEStronglyMeasurable (fun y => v (reflectAt b y)) volume := by
      have := hv_meas.comp_measurePreserving (reflIso b).measurePreserving
      exact this.congr (Eventually.of_forall fun y => by simp [reflIso_apply])
    have h3 : AEStronglyMeasurable (fun y => v (reflectAt b y) ⬝ᵥ v (reflectAt b y)) volume :=
      Finset.aestronglyMeasurable_sum _ fun i _ =>
        (((continuous_apply i).comp_aestronglyMeasurable h2).mul
          ((continuous_apply i).comp_aestronglyMeasurable h2))
    exact ((Real.continuous_exp.comp ((continuous_const.mul (continuous_coord 1).abs).neg)).aestronglyMeasurable.mul h3).restrict
  have hae_v : (fun y => (esrc cp.C cp.C.T (reflectAt b y 0)).symm (ξ (reflectAt b y))) =ᵐ[volume]
      fun y => v (reflectAt b y) := by
    have hmp : MeasurePreserving (reflIso b) := (reflIso b).measurePreserving
    have := hmp.quasiMeasurePreserving.ae hv_ae
    filter_upwards [this] with y hy
    simpa [reflIso_apply] using hy
  have hcore : ∀ (Ab : FloerTube q) (htb : floerOrbitAt X.p X.q b = q)
      (htube_eq_Ab : Ab = htb ▸ rs.msq.choice.tube b),
      IntegrableOn (fun y => Real.exp (-(2 * δ * |y 1|)) * (v (reflectAt b y) ⬝ᵥ v (reflectAt b y)))
        (endPeriod rs.msq.choice.cut) := by
    intro Ab htb htube_eq_Ab
    subst htube_eq_Ab
    obtain ⟨RF, hRF_frame⟩ := esrc_relFrame nd cp (htb ▸ rs.msq.choice.tube b) 0
    obtain ⟨G, hG, hfin⟩ := hξ_mem.2.2 b
    obtain ⟨Crf, hCrf⟩ := RF.bound_ofTube
    have hG00_p : ∀ i, ∀ᵐ y ∂volume.restrict (endPeriod rs.msq.choice.cut),
        X.tubeExpr b (rs.msq.choice.tube b) ξ y i = G i (0, 0) y := fun i => by
      have := (ae_restrict_iff' (FloerEndMap.isOpen_endStrip _).measurableSet).1 (hG i (0, 0) h00).1
      filter_upwards [ae_restrict_of_ae this, hstrip_ae] with y hy hys
      exact hy hys
    have hdot_le : ∀ᵐ y ∂volume.restrict (endPeriod rs.msq.choice.cut),
        Real.exp (-(2 * δ * |y 1|)) * (v (reflectAt b y) ⬝ᵥ v (reflectAt b y)) ≤
          (Fintype.card (Fin (2 * cp.C.d)) : ℝ) * (max Crf 0) ^ 2 *
            ∑ i : Fin (rs.msq.choice.tube b).n,
              (G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1) := by
      filter_upwards [ae_restrict_of_ae hae_v, hstrip_ae, ae_all_iff.2 hG00_p] with y hyv hys hGeq
      rw [← hyv]
      have h0 : reflectAt b y 0 = y 0 := FloerBridge.reflectAt_apply_zero b y
      rw [h0]
      let ξ0 := ξ (reflectAt b y)
      have hfr := RF.frame_rel y (mem_univ y) ((esrc cp.C cp.C.T (y 0)).symm ξ0)
      rw [hRF_frame y, ContinuousLinearEquiv.apply_symm_apply] at hfr
      have hinv := RF.left_inv y (mem_univ y) ((esrc cp.C cp.C.T (y 0)).symm ξ0)
      rw [← hfr] at hinv
      rw [← hinv]
      set u_tube : Fin (htb ▸ rs.msq.choice.tube b).n → ℝ :=
        mfderiv T.I 𝓘(ℝ, Fin (htb ▸ rs.msq.choice.tube b).n → ℝ)
          ((htb ▸ rs.msq.choice.tube b).log (y 0 : FloerTime)) (X.liftMap y) ξ0
      have hu_norm : ‖u_tube‖ ^ 2 ≤ ∑ i : Fin (rs.msq.choice.tube b).n, (G i (0, 0) y) ^ 2 := by
        have hlift_y : X.liftMap y = X.map.outward b y := by
          cases b with
          | true => rfl
          | false =>
            show X.liftMap y = X.map.u ((y 0 : FloerTime), -(y 1))
            rw [hlift_sq]
            have h1 := hlift_sq (pt (y 0) (-(y 1)))
            simpa [FloerCylinderInput.liftMap, FloerCylinderMap.outward, pt_zero, pt_one] using h1.symm
        cases b with
        | true =>
          have heq_u : u_tube = X.tubeExpr true (rs.msq.choice.tube true) ξ y := rfl
          rw [heq_u]
          have h1 := sq_norm_le_dot (X.tubeExpr true (rs.msq.choice.tube true) ξ y)
          refine h1.trans_eq ?_; simp only [dotProduct, sq, hGeq]
        | false =>
          have heq_u : u_tube = X.tubeExpr false (rs.msq.choice.tube false) ξ y := by
            unfold FloerCylinderInput.tubeExpr
            have hkey : ∀ (m₁ m₂ : T.M), m₁ = m₂ →
                mfderiv T.I 𝓘(ℝ, Fin (rs.msq.choice.tube false).n → ℝ)
                  ((rs.msq.choice.tube false).log (y 0 : FloerTime)) m₁ ξ0 =
                mfderiv T.I 𝓘(ℝ, Fin (rs.msq.choice.tube false).n → ℝ)
                  ((rs.msq.choice.tube false).log (y 0 : FloerTime)) m₂ ξ0 := by
              rintro m _ rfl; rfl
            exact hkey _ _ hlift_y
          rw [heq_u]
          have h1 := sq_norm_le_dot (X.tubeExpr false (rs.msq.choice.tube false) ξ y)
          refine h1.trans_eq ?_; simp only [dotProduct, sq, hGeq]
      have hnorm : ‖RF.ofTube y u_tube‖ ≤ max Crf 0 * ‖u_tube‖ := by
        have h1 := (RF.ofTube y).le_opNorm u_tube
        have h2 : ‖RF.ofTube y‖ ≤ max Crf 0 := by
          have := hCrf y (mem_univ y) 0 (Nat.zero_le _)
          rw [norm_iteratedFDeriv_zero] at this
          exact this.trans (le_max_left _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      have hdot1 : (RF.ofTube y u_tube) ⬝ᵥ (RF.ofTube y u_tube) ≤
          (Fintype.card (Fin (2 * cp.C.d)) : ℝ) * (max Crf 0) ^ 2 * ‖u_tube‖ ^ 2 := by
        have hle := dot_le_sq_norm (RF.ofTube y u_tube)
        have hsq : ‖RF.ofTube y u_tube‖ ^ 2 ≤ (max Crf 0) ^ 2 * ‖u_tube‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        exact hle.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
      have hexp_le : Real.exp (-(2 * δ * |y 1|)) ≤ Real.exp (2 * δ * y 1) := by
        refine Real.exp_le_exp.2 ?_
        have hδ := nd.sq.small.2.1
        have hypos : 0 < y 1 := lt_of_le_of_lt hR hys
        rw [abs_of_pos hypos]; nlinarith
      have hnn : 0 ≤ (Fintype.card (Fin (2 * cp.C.d)) : ℝ) * (max Crf 0) ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left (hdot1.trans (mul_le_mul_of_nonneg_left hu_norm hnn))
        (Real.exp_pos (-(2 * δ * |y 1|))).le
      calc Real.exp (-(2 * δ * |y 1|)) * (RF.ofTube y u_tube ⬝ᵥ RF.ofTube y u_tube)
          ≤ Real.exp (-(2 * δ * |y 1|)) *
            ((Fintype.card (Fin (2 * cp.C.d)) : ℝ) * (max Crf 0) ^ 2 *
              ∑ i : Fin (rs.msq.choice.tube b).n, (G i (0, 0) y) ^ 2) := h1
        _ = (Fintype.card (Fin (2 * cp.C.d)) : ℝ) * (max Crf 0) ^ 2 *
            ∑ i : Fin (rs.msq.choice.tube b).n,
              (G i (0, 0) y) ^ 2 * Real.exp (-(2 * δ * |y 1|)) := by
            simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (Fintype.card (Fin (2 * cp.C.d)) : ℝ) * (max Crf 0) ^ 2 *
            ∑ i : Fin (rs.msq.choice.tube b).n,
              (G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hnn
            exact mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
    have hdom_int : IntegrableOn (fun y => (Fintype.card (Fin (2 * cp.C.d)) : ℝ) * (max Crf 0) ^ 2 *
        ∑ i : Fin (rs.msq.choice.tube b).n, (G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1))
        (endPeriod rs.msq.choice.cut) := by
      refine Integrable.const_mul (integrable_finset_sum _ fun i _ => ?_) _
      have hlt : ∫⁻ y in endPeriod rs.msq.choice.cut,
          ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) < ⊤ := by
        refine lt_of_le_of_lt ?_ hfin
        unfold floerTailJetPow
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i))
        exact Finset.single_le_sum (f := fun ab => ∫⁻ y in endPeriod rs.msq.choice.cut,
          ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) (fun _ _ => zero_le _) h00
      have hm : AEStronglyMeasurable (fun y => (G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1))
          (volume.restrict (endPeriod rs.msq.choice.cut)) :=
        ((hG i (0, 0) h00).2.2.mono_measure (FloerEndMap.period_le _) |>.pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1))).aestronglyMeasurable
      refine ⟨hm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y =>
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact hlt
    refine hdom_int.mono' hmeas_v ?_
    filter_upwards [hdot_le] with y hy
    have hnn : 0 ≤ Real.exp (-(2 * δ * |y 1|)) * (v (reflectAt b y) ⬝ᵥ v (reflectAt b y)) :=
      mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    exact hy
  have htb : floerOrbitAt X.p X.q b = q := by cases b <;> rfl
  exact hcore (htb ▸ rs.msq.choice.tube b) htb rfl

/-- Weighted `L²` integrability of `e^{-δ |y 1|} v` on `strip01` for `ξ ∈ sourceCarrier`. -/
private theorem constOrbit_v_decay {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) (rs : RotationSystem nd) (cp : ConstOrbitPack nd)
    {ξ : FloerAlong nd.sq.includeData.1.raw}
    (hξ_mem : ξ ∈ rs.msq.choice.sourceCarrier)
    {v : PlaneCoord → (Fin (2 * cp.C.d) → ℝ)}
    (hv_ae : (fun y => (esrc cp.C cp.C.T (y 0)).symm (ξ y)) =ᵐ[volume] v)
    (hv_loc : IsChartSobolevLocVec univ 0 2 v)
    (hv_meas : AEStronglyMeasurable v volume) :
    IntegrableOn (fun y => Real.exp (-(2 * δ * |y 1|)) * (v y ⬝ᵥ v y)) strip01 := by
  have hR : (0 : ℝ) ≤ rs.msq.choice.cut := rs.msq.choice.zero_le_cut
  let R0 := rs.msq.choice.cut + 1
  have hmid : IntegrableOn (fun y => Real.exp (-(2 * δ * |y 1|)) * (v y ⬝ᵥ v y))
      (strip01 ∩ {y : PlaneCoord | |y 1| ≤ R0}) := by
    have hK_sub : strip01 ∩ {y : PlaneCoord | |y 1| ≤ R0} ⊆ ball (0 : PlaneCoord) (R0 + 2) := by
      intro y ⟨hy0, hy1⟩
      rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' (by positivity), Fin.sum_univ_two]
      have h0 : ‖y 0‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg hy0.1]; exact hy0.2.le
      have h1 : ‖y 1‖ ≤ R0 := by rwa [Real.norm_eq_abs]
      nlinarith [norm_nonneg (y 0), norm_nonneg (y 1), hR]
    have hball_rc : IsChartRelCompact (ball (0 : PlaneCoord) (R0 + 2)) univ := by
      refine ⟨?_, subset_univ _⟩
      rw [closure_ball (0 : PlaneCoord) (by positivity)]
      exact isCompact_closedBall _ _
    have hv_L2 : ∀ i, IntegrableOn (fun y => v y i ^ 2) (ball (0 : PlaneCoord) (R0 + 2)) := fun i => by
      obtain ⟨G, hG⟩ := hv_loc i (ball 0 (R0 + 2)) isOpen_ball hball_rc
      have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices 0 := by simp [chartMultiIndices]
      have hm := (hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm
      exact hm.integrable_sq
    have hdot_int : IntegrableOn (fun y => v y ⬝ᵥ v y) (ball (0 : PlaneCoord) (R0 + 2)) := by
      have e : (fun y => v y ⬝ᵥ v y) = fun y => ∑ i, v y i ^ 2 := by
        funext y; simp [dotProduct, sq]
      rw [e]; exact integrable_finset_sum _ fun i _ => hv_L2 i
    have hle : IntegrableOn (fun y => Real.exp (-(2 * δ * |y 1|)) * (v y ⬝ᵥ v y))
        (ball (0 : PlaneCoord) (R0 + 2)) := by
      refine hdot_int.mono'
        (((Real.continuous_exp.comp ((continuous_const.mul (continuous_coord 1).abs).neg)).aestronglyMeasurable).mul
          hdot_int.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      have hdot_nn : 0 ≤ v y ⬝ᵥ v y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hexp_le : Real.exp (-(2 * δ * |y 1|)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by have hδ := nd.sq.small.2.1; nlinarith [abs_nonneg (y 1)])
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hdot_nn)]
      exact (mul_le_mul_of_nonneg_right hexp_le hdot_nn).trans (by simp)
    exact hle.mono_set hK_sub
  have hend_t := constOrbit_v_decay_end nd rs cp hξ_mem hv_ae hv_meas true
  have hend_f := constOrbit_v_decay_end nd rs cp hξ_mem hv_ae hv_meas false
  have hpos : IntegrableOn (fun y => Real.exp (-(2 * δ * |y 1|)) * (v y ⬝ᵥ v y))
      (strip01 ∩ {y : PlaneCoord | R0 < y 1}) :=
    hend_t.mono_set fun y ⟨hy0, hy1⟩ =>
      ⟨hy0.1, hy0.2, by have h1 : R0 < y 1 := hy1; dsimp only [R0] at h1; linarith⟩
  have hneg : IntegrableOn (fun y => Real.exp (-(2 * δ * |y 1|)) * (v y ⬝ᵥ v y))
      (strip01 ∩ {y : PlaneCoord | y 1 < -R0}) := by
    have hmp : MeasurePreserving (reflIso false) := (reflIso false).measurePreserving
    let g_end : PlaneCoord → ℝ := fun y =>
      Real.exp (-(2 * δ * |y 1|)) * (v (reflectAt false y) ⬝ᵥ v (reflectAt false y))
    have hpre : IntegrableOn (g_end ∘ reflIso false) (reflIso false ⁻¹' endPeriod rs.msq.choice.cut) :=
      (hmp.integrableOn_comp_preimage (reflIso false).toHomeomorph.measurableEmbedding).2 hend_f
    refine (hpre.congr_fun (fun y _ => ?_) ?_).mono_set ?_
    · have h1 : (reflIso false y) 1 = -(y 1) := by
        rw [reflIso_apply, FloerBridge.reflectAt_apply_one]; simp
      have h2 : reflectAt false (reflIso false y) = y := by
        rw [reflIso_apply, FloerBridge.reflect_reflect]
      simp only [Function.comp_apply, g_end, h1, abs_neg, h2]
    · exact ((reflIso false).continuous.measurable (by
        have : endPeriod rs.msq.choice.cut = strip01 ∩ {y : PlaneCoord | rs.msq.choice.cut ≤ y 1} := by
          ext y; simp [endPeriod, strip01, mem_Ico, and_assoc]
        rw [this]
        exact measurableSet_strip01.inter (isClosed_le continuous_const (continuous_coord 1)).measurableSet))
    · intro y ⟨hy0, hy1⟩
      have h0 : (reflIso false y) 0 = y 0 := by
        rw [reflIso_apply, FloerBridge.reflectAt_apply_zero]
      have h1 : (reflIso false y) 1 = -(y 1) := by
        rw [reflIso_apply, FloerBridge.reflectAt_apply_one]; simp
      have hy1' : y 1 < -R0 := hy1
      dsimp only [R0] at hy1'
      exact ⟨by rw [h0]; exact hy0.1, by rw [h0]; exact hy0.2,
        by show rs.msq.choice.cut ≤ (reflIso false y) 1; rw [h1]; linarith⟩
  have hunion := (hmid.union hpos).union hneg
  refine hunion.mono_set fun y hy => ?_
  by_cases h1 : |y 1| ≤ R0
  · exact Or.inl (Or.inl ⟨hy, h1⟩)
  · push_neg at h1
    rcases lt_abs.mp h1 with hgt | hlt
    · exact Or.inl (Or.inr ⟨hy, hgt⟩)
    · exact Or.inr ⟨hy, show y 1 < -R0 by linarith⟩

theorem constOrbit_inj {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) (rs : RotationSystem nd) (cp : ConstOrbitPack nd)
    (hCn : ∀ w ξ η, rs.msq.rel w ξ → rs.mtq.rel (rs.Dq w) η →
      FloerWeakEquation cp.Cn .trajectory ξ η) :
    Function.Injective rs.Dq := by
  let X := nd.sq.includeData.1.raw
  let L := endLimit cp.C.d cp.P.S cp.P.hS cp.P.hSp
  refine (injective_iff_map_eq_zero rs.Dq).2 fun w hw => ?_
  obtain ⟨ξ, hξ⟩ := rs.msq.isRealization.exists_rep w
  have hξ_mem : ξ ∈ rs.msq.choice.sourceCarrier := rs.msq.isRealization.rep_mem w ξ hξ
  have h0_rel : rs.mtq.rel (rs.Dq w) 0 := by
    rw [hw]
    obtain ⟨ζ, hζ⟩ := rs.mtq.isRealization.exists_rep (0 : rs.Yq)
    have h0' := rs.mtq.isRealization.rel_smul 0 (0 : rs.Yq) ζ hζ
    rwa [zero_smul, zero_smul] at h0'
  have hweq_F : FloerWeakEquation cp.Cn .trajectory ξ 0 := hCn w ξ 0 hξ h0_rel
  have hweq_D : (Dinf L 0).WeakEquation univ (fun y => (esrc cp.C cp.C.T (y 0)).symm (ξ y)) 0 := by
    have h0_mem := rs.mtq.isRealization.rep_mem _ _ h0_rel
    have h := (weakEq_iff_Dinf_const nd cp hξ_mem.1 h0_mem.1 h0_mem.2.1 hξ_mem.2.1
      (h0_mem.2.2 0).1).1 hweq_F
    have h20 : ((2 : ℝ) • fun y : PlaneCoord =>
        (etgt cp.C cp.C.T (y 0)).symm ((0 : FloerForms X) y (planeDir 0))) = 0 := by
      funext y i; simp
    rwa [h20] at h
  let v0 : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) := fun y => (esrc cp.C cp.C.T (y 0)).symm (ξ y)
  have hv0_per : IsPeriodicAE v0 := by
    filter_upwards [hξ_mem.1] with y hy
    have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir, EuclideanSpace.single_apply]
    simp only [v0, h0, hy, esrc, efr_pt_per]
  let v : PlaneCoord → (Fin (2 * cp.C.d) → ℝ) := fun y => v0 (fold y)
  have hv_per : ∀ y, v (y + planeDir 0) = v y := fun y => by simp [v, fold_add_period]
  have hv_ae : v0 =ᵐ[volume] v := by
    filter_upwards [ae_periodic_int hv0_per] with y hy
    unfold v fold
    have h1 := hy (-⌊y 0⌋)
    have heq : y - (⌊y 0⌋ : ℝ) • planeDir 0 = y + ((-⌊y 0⌋ : ℤ) : ℝ) • planeDir 0 := by
      push_cast; rw [neg_smul, sub_eq_add_neg]
    rw [heq, h1]
  have hv_weak : (Dinf L 0).WeakEquation univ v 0 := by
    refine ⟨fun x hx => let ⟨s, hs, hi⟩ := hweq_D.1 x hx; ⟨s, hs, hi.congr (ae_restrict_of_ae hv_ae)⟩,
      hweq_D.2.1, fun b φ hφ => ?_⟩
    have h0 := hweq_D.2.2 b φ hφ
    refine Eq.trans ?_ h0
    unfold ChartFirstOrder.defect nodeDefectPairing
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hv_ae] with x hx
    dsimp only [v0] at hx
    rw [hx]
  have hv_loc := constOrbit_v_loc nd rs cp hξ_mem hv_ae
  have hv_meas : AEStronglyMeasurable v volume := by
    have hcov : (univ : Set PlaneCoord) = ⋃ n : ℕ, ball (0 : PlaneCoord) (n + 1 : ℝ) := by
      ext y; simp only [mem_univ, mem_iUnion, mem_ball_zero_iff, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
      exact ⟨n, by linarith⟩
    have h_i : ∀ i : Fin (2 * cp.C.d), AEStronglyMeasurable (fun y => v y i) volume := fun i => by
      rw [← Measure.restrict_univ (μ := volume), hcov, aestronglyMeasurable_iUnion_iff]
      intro n
      have hrc : IsChartRelCompact (ball (0 : PlaneCoord) (n + 1 : ℝ)) univ := by
        refine ⟨?_, subset_univ _⟩
        rw [closure_ball (0 : PlaneCoord) (by positivity)]
        exact isCompact_closedBall _ _
      obtain ⟨G, hG⟩ := hv_loc i (ball 0 (n + 1 : ℝ)) isOpen_ball hrc
      have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices 0 := by simp [chartMultiIndices]
      exact (hG (0, 0) h00).2.1.congr (hG (0, 0) h00).1.symm
    have hv_eq : v = fun y => ∑ i : Fin (2 * cp.C.d), v y i • (Pi.single i (1 : ℝ) : Fin (2 * cp.C.d) → ℝ) :=
      funext fun y => by ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq]
    exact Finset.aestronglyMeasurable_sum _ fun i _ => (h_i i).smul aestronglyMeasurable_const
  have hdecay := constOrbit_v_decay nd rs cp hξ_mem hv_ae hv_loc hv_meas
  have hv_zero : v =ᵐ[volume] 0 :=
    eq_zero_of_weak_Dinf_zero cp.P.hS cp.P.hSp cp.P.limit cp.P.selfAdjoint
      cp.gap_pos cp.δ_lt_gap cp.hbound hv_per hv_loc hv_weak hdecay
  have hξ_zero : ∀ᵐ y : PlaneCoord, ξ y = 0 := by
    filter_upwards [hv_ae, hv_zero] with y h1 h2
    have h3 : (esrc cp.C cp.C.T (y 0)).symm (ξ y) = 0 := h1.trans h2
    exact (esrc cp.C cp.C.T (y 0)).symm.injective (h3.trans (map_zero _).symm)
  have hnorm0 : ‖w‖ = 0 := by
    rw [rs.msq.isRealization.norm_rep w ξ hξ]
    exact FloerModels.alongNorm_eq_zero hξ_zero
  exact norm_eq_zero.1 hnorm0

/-! ### 5. Density of compactly supported target forms -/

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
end
