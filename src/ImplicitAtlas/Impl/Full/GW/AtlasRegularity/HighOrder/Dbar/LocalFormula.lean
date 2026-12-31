import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.LocalCharts

/-!
Tube neighborhood and affine-in-derivative local representation of `M.H.target (rawDbar c t)`
on an enlarged chart `Ui ⊂⊂ coverFitSet M.H i`, parameterized by any finite regularity order `N`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

section LocalFormula

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

private def dbarDy {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M)
    (i : Fin M.H.count) (m : Fin 2) (q : PlaneCoord × (Fin M.H.dim → ℝ)) : V :=
  fderiv ℝ (expChart M c i) q (planeDir m, 0)

private def dbarDw {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M)
    (i : Fin M.H.count) (j' : Fin M.H.dim) (q : PlaneCoord × (Fin M.H.dim → ℝ)) : V :=
  fderiv ℝ (expChart M c i) q (0, Pi.single j' 1)

private def dbarT0 {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M)
    (i : Fin M.H.count) (m : Fin 2) (q : PlaneCoord × (Fin M.H.dim → ℝ)) : V :=
  transChart M c i q (dbarDy M c i m q)

private def dbarT1 {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M)
    (i : Fin M.H.count) (j' : Fin M.H.dim) (q : PlaneCoord × (Fin M.H.dim → ℝ)) : V :=
  transChart M c i q (dbarDw M c i j' q)

private def dbarA {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M)
    (i : Fin M.H.count) (l : Fin 2) (j : Fin M.H.dim)
    (q : PlaneCoord × (Fin M.H.dim → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (M.H.frame (dbarT0 M c i l q) j +
    ∑ m : Fin 2, jDomChart M i l q.1 m * M.H.frame (jEndoChart M i q.1 (dbarT0 M c i m q)) j)

private def dbarB {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M)
    (i : Fin M.H.count) (l : Fin 2) (j : Fin M.H.dim) (m : Fin 2) (j' : Fin M.H.dim)
    (q : PlaneCoord × (Fin M.H.dim → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ((if m = l then M.H.frame (dbarT1 M c i j' q) j else 0) +
    jDomChart M i l q.1 m * M.H.frame (jEndoChart M i q.1 (dbarT1 M c i j' q)) j)

set_option maxHeartbeats 800000 in
private lemma pointwise_dbar_formula [IsManifold 𝓘(ℝ, V) ∞ X] {k : ℕ} {p : ℝ}
    (M : Model a k p) (c : Coordinates M)
    (i : Fin M.H.count) {Ui : Set PlaneCoord} (hUi : IsOpen Ui)
    (hUfit : IsChartRelCompact Ui (coverFitSet M.H i))
    {Ω : Set (PlaneCoord × (Fin M.H.dim → ℝ))} (hΩ_open : IsOpen Ω)
    (hΩ_ch : ∀ q ∈ Ω, c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2 ∈
      (chartAt V (M.H.center i)).source)
    (hexp_cd : ContDiffOn ℝ ∞ (expChart M c i) Ω)
    (t : M.U) (ht : t ∈ c.radius)
    (hΩt : ∀ y ∈ Ui, (y, fun j' => M.H.source (M.ξ t) i j' y) ∈ Ω)
    (l : Fin 2) (j : Fin M.H.dim) (y : PlaneCoord) (hy : y ∈ Ui) :
    M.H.target (rawDbar c t) l i j y =
      dbarA M c i l j (y, fun j' => M.H.source (M.ξ t) i j' y) +
        ∑ m : Fin 2, ∑ j' : Fin M.H.dim,
          dbarB M c i l j m j' (y, fun j' => M.H.source (M.ξ t) i j' y) *
            fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) := by
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set w : PlaneCoord → (Fin M.H.dim → ℝ) := fun y' j' => M.H.source (M.ξ t) i j' y'
  set q := (y, w y)
  have hq : q ∈ Ω := hΩt y hy
  have hy_fit : y ∈ coverFitSet M.H i := hUfit.2 (subset_closure hy)
  set z := (M.H.coord i).symm y
  set x := a.u (a.domain.curve.ν z)
  set ξz := M.ξ t (a.domain.curve.ν z)
  have hlift_eq : Coords.liftPoint M i q = ⟨x, ξz⟩ :=
    liftPoint_eq_fitSet M i (fun z' => M.ξ t (a.domain.curve.ν z')) hy_fit
  have hchain_dir : ∀ m : Fin 2,
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x
        (c.transport x ξz
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c t ∘ a.domain.curve.ν) z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m)))) =
      dbarT0 M c i m q + ∑ j' : Fin M.H.dim,
        fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) • dbarT1 M c i j' q := by
    intro m
    have hmd_u : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c t ∘ a.domain.curve.ν) z :=
      (c.continuousRep t ht z).mdifferentiableAt (by simp)
    have hmd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y :=
      ((M.H.inv i).mdifferentiableOn (mod_cast le_top) y hy_fit.1).mdifferentiableAt
        ((M.H.coord i).open_target.mem_nhds hy_fit.1)
    have hw_cd : ContDiffAt ℝ 1 (fun y' => (y', w y')) y :=
      contDiffAt_id.prod (contDiffAt_pi.2 fun j' =>
        (contDiffOn_source_fitSet M t i j').contDiffAt
          ((isOpen_coverFitSet M.H i).mem_nhds hy_fit))
    have hΦ_diff : DifferentiableAt ℝ (expChart M c i) q :=
      (hexp_cd.contDiffAt (hΩ_open.mem_nhds hq)).differentiableAt (by simp)
    have hcomp_diff : DifferentiableAt ℝ (fun y' => expChart M c i (y', w y')) y :=
      DifferentiableAt.comp (g := expChart M c i) (f := fun y' => (y', w y')) y
        hΦ_diff (hw_cd.differentiableAt le_rfl)
    have hch_mem : c.exp x ξz ∈ (chartAt V (M.H.center i)).source := by
      have h1 := hΩ_ch q hq
      rwa [hlift_eq] at h1
    have hev_u : ((chartAt V (M.H.center i)).symm ∘ fun y' => expChart M c i (y', w y')) =ᶠ[𝓝 y]
        ((vary c t ∘ a.domain.curve.ν) ∘ (M.H.coord i).symm) := by
      filter_upwards [hUi.mem_nhds hy] with y' hy'
      have hy'_fit : y' ∈ coverFitSet M.H i := hUfit.2 (subset_closure hy')
      have hl' : Coords.liftPoint M i (y', w y') =
          ⟨a.u (a.domain.curve.ν ((M.H.coord i).symm y')),
            M.ξ t (a.domain.curve.ν ((M.H.coord i).symm y'))⟩ :=
        liftPoint_eq_fitSet M i (fun z' => M.ξ t (a.domain.curve.ν z')) hy'_fit
      have hmem' : c.exp (Coords.liftPoint M i (y', w y')).1 (Coords.liftPoint M i (y', w y')).2 ∈
          (chartAt V (M.H.center i)).source := hΩ_ch _ (hΩt y' hy')
      dsimp only [Function.comp_apply, expChart, vary]
      rw [(chartAt V (M.H.center i)).left_inv hmem', hl']
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        (expChart M c i q) := by
      have hEq : expChart M c i q = (chartAt V (M.H.center i)) (c.exp x ξz) := by
        unfold expChart; rw [hlift_eq]
      rw [hEq]
      exact ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).2 _
        ((chartAt V (M.H.center i)).map_source hch_mem)).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_target.mem_nhds
          ((chartAt V (M.H.center i)).map_source hch_mem))
    have hdu_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c t ∘ a.domain.curve.ν) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m)) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm (expChart M c i q)
          (fderiv ℝ (fun y' => expChart M c i (y', w y')) y (planeDir m)) := by
      have hmc : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V)
            ((vary c t ∘ a.domain.curve.ν) ∘ (M.H.coord i).symm) y =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c t ∘ a.domain.curve.ν) z).comp
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y) :=
        mfderiv_comp y hmd_u hmd_inv
      rw [← ContinuousLinearMap.comp_apply, ← hmc, ← hev_u.mfderiv_eq,
        mfderiv_comp y hmd_symm hcomp_diff.mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
    have hfd_comp : fderiv ℝ (fun y' => expChart M c i (y', w y')) y (planeDir m) =
        dbarDy M c i m q + ∑ j' : Fin M.H.dim,
          fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) • dbarDw M c i j' q := by
      have hw_diff : DifferentiableAt ℝ w y :=
        differentiableAt_pi.2 fun j' =>
          ((contDiffOn_source_fitSet M t i j').contDiffAt
            ((isOpen_coverFitSet M.H i).mem_nhds hy_fit)).differentiableAt le_rfl
      have h1 : HasFDerivAt (fun y' : PlaneCoord => (y', w y'))
          ((ContinuousLinearMap.id ℝ PlaneCoord).prod (fderiv ℝ w y)) y :=
        (hasFDerivAt_id y).prod hw_diff.hasFDerivAt
      have hfd1 : fderiv ℝ (fun y' => expChart M c i (y', w y')) y =
          (fderiv ℝ (expChart M c i) q).comp
            ((ContinuousLinearMap.id ℝ PlaneCoord).prod (fderiv ℝ w y)) :=
        (HasFDerivAt.comp (g := expChart M c i) (f := fun y' => (y', w y')) y
          hΦ_diff.hasFDerivAt h1).fderiv
      have hvec : (planeDir m, fderiv ℝ w y (planeDir m)) =
          (planeDir m, (0 : Fin M.H.dim → ℝ)) +
            ∑ j' : Fin M.H.dim,
              fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) •
                ((0 : PlaneCoord), (Pi.single j' (1 : ℝ) : Fin M.H.dim → ℝ)) := by
        ext
        · simp [Prod.fst_sum]
        · rename_i j'
          simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Pi.zero_apply,
            zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          have hproj : ((ContinuousLinearMap.proj (R := ℝ) j').comp (fderiv ℝ w y)) (planeDir m) =
              fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) := by
            have h1 := ((ContinuousLinearMap.proj (R := ℝ) j').hasFDerivAt.comp y
              hw_diff.hasFDerivAt).fderiv
            exact congrArg (fun L => L (planeDir m)) h1.symm
          exact hproj
      rw [hfd1, ContinuousLinearMap.comp_apply]
      change (fderiv ℝ (expChart M c i) q) (planeDir m, fderiv ℝ w y (planeDir m)) = _
      rw [hvec, map_add, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j' _ => map_smul _ _ _
    rw [hdu_eq, hfd_comp]
    have htr_eq : ∀ v : V,
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x
          (c.transport x ξz
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm (expChart M c i q) v)) =
        transChart M c i q v := by
      intro v
      unfold transChart expChart
      rw [hlift_eq]
    rw [map_add, map_sum, map_add, map_sum, map_add, map_sum]
    simp only [map_smul]
    rw [htr_eq]
    congr 1
    exact Finset.sum_congr rfl fun j' _ => by rw [htr_eq]; rfl
  have hj_expand : a.domain.curve.surface.j z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l)) =
      ∑ m : Fin 2, jDomChart M i l y m •
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m) := by
    have hz_src : z ∈ (M.H.coord i).source := (M.H.coord i).map_target hy_fit.1
    have hmd_c : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i) z :=
      ((M.H.smooth i).mdifferentiableOn (mod_cast le_top) z hz_src).mdifferentiableAt
        ((M.H.coord i).open_source.mem_nhds hz_src)
    have hmd_s : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm
        ((M.H.coord i) z) := by
      rw [(M.H.coord i).right_inv hy_fit.1]
      exact ((M.H.inv i).mdifferentiableOn (mod_cast le_top) y hy_fit.1).mdifferentiableAt
        ((M.H.coord i).open_target.mem_nhds hy_fit.1)
    have hev : ((M.H.coord i).symm ∘ (M.H.coord i)) =ᶠ[𝓝 z] id := by
      filter_upwards [(M.H.coord i).open_source.mem_nhds hz_src] with w hw
      exact (M.H.coord i).left_inv hw
    have hlinv := mfderiv_comp z hmd_s hmd_c
    rw [hev.mfderiv_eq, mfderiv_id, (M.H.coord i).right_inv hy_fit.1] at hlinv
    have hback : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (jDomChart M i l y) =
        a.domain.curve.surface.j z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l)) := by
      unfold jDomChart
      exact (DFunLike.congr_fun hlinv _).symm
    rw [← hback]
    have hv_exp : jDomChart M i l y = ∑ m : Fin 2, jDomChart M i l y m • planeDir m := by
      ext j'
      fin_cases j' <;>
        simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          planeDir, Pi.single_apply] <;>
        norm_num <;> rfl
    conv_lhs => rw [hv_exp]
    rw [map_sum]
    simp only [map_smul]
  have hJ_pull : ∀ v : TangentSpace 𝓘(ℝ, V) x,
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x (J.ac.endo x v) =
        jEndoChart M i y (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x v) := by
    intro v
    have hmd_ch : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).1 x hy_fit.2).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_source.mem_nhds hy_fit.2)
    have hmd_s : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).2 _
        ((chartAt V (M.H.center i)).map_source hy_fit.2)).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_target.mem_nhds
          ((chartAt V (M.H.center i)).map_source hy_fit.2))
    have hev : ((chartAt V (M.H.center i)).symm ∘ (chartAt V (M.H.center i))) =ᶠ[𝓝 x] id := by
      filter_upwards [(chartAt V (M.H.center i)).open_source.mem_nhds hy_fit.2] with w hw
      exact (chartAt V (M.H.center i)).left_inv hw
    have hlinv := mfderiv_comp x hmd_s hmd_ch
    rw [hev.mfderiv_eq, mfderiv_id] at hlinv
    unfold jEndoChart
    dsimp only [z, x]
    have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x v) = v := by
      have := DFunLike.congr_fun hlinv v
      simpa [ContinuousLinearMap.comp_apply] using this.symm
    rw [h1]
  unfold Cover.target Cover.components rawDbar normalizedDbar curveDbar AN.antilinearPart
  dsimp only [z, x, ξz]
  rw [map_smul, map_add]
  simp only [ContinuousLinearMap.coe_coe]
  have hcl : ∀ v, c.transport x ξz (J.ac.endo (vary c t (a.domain.curve.ν z)) v) =
      J.ac.endo x (c.transport x ξz v) := c.complexLinear x ξz
  rw [hcl, map_smul, map_add, map_smul, map_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [hchain_dir l, hj_expand, map_sum]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ m : Fin 2,
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i))
        (a.u (a.domain.curve.ν ((M.H.coord i).symm y)))
        (J.ac.endo x (c.transport x ξz
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c t ∘ a.domain.curve.ν) ((M.H.coord i).symm y)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m))))) =
      jEndoChart M i y (dbarT0 M c i m q) + ∑ j' : Fin M.H.dim,
        fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) • jEndoChart M i y (dbarT1 M c i j' q) := by
    intro m
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x
      (J.ac.endo x (c.transport x ξz
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c t ∘ a.domain.curve.ν) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m))))) = _
    rw [hJ_pull, hchain_dir m]
    simp only [jEndoChart, map_add, map_sum, map_smul]
  simp_rw [hterm, map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  dsimp only [dbarA, dbarB, q]
  conv_rhs =>
    arg 2
    rw [Finset.sum_comm]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
    mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [Finset.sum_comm]
  ac_rfl

set_option maxHeartbeats 800000 in
/-- On a compactly contained open chart `Ui ⊂⊂ coverFitSet M.H i` and for any finite regularity
order `N : ℕ`, there exist `ρ > 0`, an open neighborhood `Ω ⊇ closure Ui ×ˢ closedBall 0 ρ`, and
`C^N` functions `A`, `B` on `Ω` such that `M.H.target (rawDbar c t) l i j y` is affine in
`fderiv (M.H.source (M.ξ t) i j') y (planeDir m)` whenever `(y, w_t(y)) ∈ Ω` on `Ui`. -/
theorem exists_local_dbar_formula {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M)
    {O : Set (TangentBundle 𝓘(ℝ, V) X)}
    (hO : letI := J.ac.manifold; IsOpen O)
    (h0 : ∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O)
    (hexp : letI := J.ac.manifold
      ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
        (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) O)
    (i : Fin M.H.count) {Ui : Set PlaneCoord} (hUi : IsOpen Ui)
    (hUfit : IsChartRelCompact Ui (coverFitSet M.H i)) (N : ℕ) :
    ∃ (ρ : ℝ) (Ω : Set (PlaneCoord × (Fin M.H.dim → ℝ)))
      (A : Fin 2 → Fin M.H.dim → PlaneCoord × (Fin M.H.dim → ℝ) → ℝ)
      (B : Fin 2 → Fin M.H.dim → Fin 2 → Fin M.H.dim → PlaneCoord × (Fin M.H.dim → ℝ) → ℝ),
      0 < ρ ∧ IsOpen Ω ∧
      closure Ui ×ˢ closedBall (0 : Fin M.H.dim → ℝ) ρ ⊆ Ω ∧
      (∀ l j, ContDiffOn ℝ N (A l j) Ω) ∧
      (∀ l j m j', ContDiffOn ℝ N (B l j m j') Ω) ∧
      ∀ (t : M.U), t ∈ c.radius →
        (∀ y ∈ Ui, (y, fun j' => M.H.source (M.ξ t) i j' y) ∈ Ω) →
        ∀ (l : Fin 2) (j : Fin M.H.dim) (y : PlaneCoord), y ∈ Ui →
          M.H.target (rawDbar c t) l i j y =
            A l j (y, fun j' => M.H.source (M.ξ t) i j' y) +
              ∑ m : Fin 2, ∑ j' : Fin M.H.dim,
                B l j m j' (y, fun j' => M.H.source (M.ξ t) i j' y) *
                  fderiv ℝ (M.H.source (M.ξ t) i j') y (planeDir m) := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let eV : Fin M.H.dim → V := fun b => M.H.frame.symm (Pi.single b 1)
  have hfit_prod_open : IsOpen (coverFitSet M.H i ×ˢ (univ : Set (Fin M.H.dim → ℝ))) :=
    (isOpen_coverFitSet M.H i).prod isOpen_univ
  have hO_pre_open : IsOpen (coverFitSet M.H i ×ˢ univ ∩ Coords.liftPoint M i ⁻¹' O) :=
    (contMDiffOn_liftPoint_fitSet M i).continuousOn.isOpen_inter_preimage hfit_prod_open hO
  set Ω₀ := coverFitSet M.H i ×ˢ univ ∩ Coords.liftPoint M i ⁻¹' O
  have hexp_Ω₀ : ContMDiffOn 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V) ∞
      (fun q => c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2) Ω₀ :=
    hexp.comp ((contMDiffOn_liftPoint_fitSet M i).mono inter_subset_left) fun _ hq => hq.2
  set Ω₁ := Ω₀ ∩ (fun q => c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2) ⁻¹'
    (chartAt V (M.H.center i)).source
  have hΩ₁_open : IsOpen Ω₁ :=
    hexp_Ω₀.continuousOn.isOpen_inter_preimage hO_pre_open (chartAt V (M.H.center i)).open_source
  -- Around each `(y₀, 0)` with `y₀ ∈ closure Ui`, `transChart M c i · (eV b)` is `C^N` on an open set.
  have htr_open : ∀ y₀ ∈ closure Ui, ∃ W₀ : Set (PlaneCoord × (Fin M.H.dim → ℝ)),
      IsOpen W₀ ∧ (y₀, (0 : Fin M.H.dim → ℝ)) ∈ W₀ ∧ W₀ ⊆ Ω₁ ∧
      ∀ b : Fin M.H.dim, ContDiffOn ℝ N (fun q => transChart M c i q (eV b)) W₀ := by
    intro y₀ hy₀
    have hy₀_fit : y₀ ∈ coverFitSet M.H i := hUfit.2 hy₀
    have hmem_Ω₁ : (y₀, (0 : Fin M.H.dim → ℝ)) ∈ Ω₁ := by
      refine ⟨⟨⟨hy₀_fit, mem_univ _⟩, ?_⟩, ?_⟩
      · show Coords.liftPoint M i (y₀, 0) ∈ O
        rw [liftPoint_zero_fitSet M i hy₀_fit]; exact h0 _
      · show c.exp (Coords.liftPoint M i (y₀, 0)).1 (Coords.liftPoint M i (y₀, 0)).2 ∈
          (chartAt V (M.H.center i)).source
        rw [liftPoint_zero_fitSet M i hy₀_fit, c.based]; exact hy₀_fit.2
    have hcd : ∀ b : Fin M.H.dim, ∃ s ∈ 𝓝 (y₀, (0 : Fin M.H.dim → ℝ)),
        ContDiffOn ℝ N (fun q => transChart M c i q (eV b)) s := fun b => by
      obtain ⟨u, hu, p, hp⟩ := (contDiffAt_transChart_zero M c i hy₀_fit (eV b)) N (mod_cast le_top)
      rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ] at hu
      obtain ⟨s, hsu, hs_open, hsmem⟩ := _root_.mem_nhds_iff.1 hu
      exact ⟨s, hs_open.mem_nhds hsmem, fun x hx m hm =>
        ⟨s, by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin, p,
          (hp.mono hsu).of_le (by exact_mod_cast hm)⟩⟩
    choose s hs hscd using hcd
    have hinter : Ω₁ ∩ ⋂ b : Fin M.H.dim, s b ∈ 𝓝 (y₀, (0 : Fin M.H.dim → ℝ)) :=
      Filter.inter_mem (hΩ₁_open.mem_nhds hmem_Ω₁) (Filter.iInter_mem.2 hs)
    obtain ⟨W₀, hW₀_sub, hW₀_open, hW₀_mem⟩ := _root_.mem_nhds_iff.1 hinter
    exact ⟨W₀, hW₀_open, hW₀_mem, hW₀_sub.trans inter_subset_left, fun b =>
      (hscd b).mono (hW₀_sub.trans (inter_subset_right.trans (iInter_subset _ b)))⟩
  -- Take union over `y₀ ∈ closure Ui` and apply generalized tube lemma to `closure Ui × {0}`.
  let Ω : Set (PlaneCoord × (Fin M.H.dim → ℝ)) :=
    ⋃ y₀ : PlaneCoord, ⋃ hy₀ : y₀ ∈ closure Ui, (htr_open y₀ hy₀).choose
  have hΩ_open : IsOpen Ω :=
    isOpen_iUnion fun y₀ => isOpen_iUnion fun hy₀ => (htr_open y₀ hy₀).choose_spec.1
  have hΩ_sub : Ω ⊆ Ω₁ := by
    intro q hq
    rcases mem_iUnion.1 hq with ⟨y₀, hy₀⟩
    rcases mem_iUnion.1 hy₀ with ⟨hy₀', hq'⟩
    exact (htr_open y₀ hy₀').choose_spec.2.2.1 hq'
  have hsub0 : closure Ui ×ˢ ({0} : Set (Fin M.H.dim → ℝ)) ⊆ Ω := by
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    rw [mem_singleton_iff] at hw; subst hw
    exact mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨hy, (htr_open y hy).choose_spec.2.1⟩⟩
  obtain ⟨u, v, _, hv, hKu, h0v, huv⟩ :=
    generalized_tube_lemma hUfit.1 isCompact_singleton hΩ_open hsub0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  set ρ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  have htube : closure Ui ×ˢ closedBall (0 : Fin M.H.dim → ℝ) ρ ⊆ Ω := by
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    refine huv ⟨hKu hy, hball ?_⟩
    exact (closedBall_subset_ball (half_lt_self hε)) hw
  -- Smoothness of `expChart` (`C^∞`) and `transChart` (`C^N`) on `Ω`.
  have hexp_cd : ContDiffOn ℝ ∞ (expChart M c i) Ω := by
    have h1 := (contMDiffOn_chart (I := 𝓘(ℝ, V))).comp (hexp_Ω₀.mono (hΩ_sub.trans inter_subset_left))
      fun q hq => (hΩ_sub hq).2
    exact contMDiffOn_iff_contDiffOn.1
      (show ContMDiffOn 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V) ∞ (expChart M c i) Ω from h1)
  have htr_cd : ∀ b : Fin M.H.dim, ContDiffOn ℝ N (fun q => transChart M c i q (eV b)) Ω := by
    intro b q hq
    rcases mem_iUnion.1 hq with ⟨y₀, hy₀⟩
    rcases mem_iUnion.1 hy₀ with ⟨hy₀', hq'⟩
    have hspec := (htr_open y₀ hy₀').choose_spec
    exact ((hspec.2.2.2 b).contDiffAt (hspec.1.mem_nhds hq')).contDiffWithinAt
  have htr_apply : ∀ {f : PlaneCoord × (Fin M.H.dim → ℝ) → V}, ContDiffOn ℝ N f Ω →
      ContDiffOn ℝ N (fun q => transChart M c i q (f q)) Ω := by
    intro f hf
    have hsum : ContDiffOn ℝ N (fun q => ∑ b : Fin M.H.dim,
        M.H.frame (f q) b • transChart M c i q (eV b)) Ω :=
      ContDiffOn.sum fun b _ =>
        ((((ContinuousLinearMap.proj (R := ℝ) b).comp
          (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.of_le (mod_cast le_top)).comp_contDiffOn
          hf).smul (htr_cd b)
    refine hsum.congr fun q _ => ?_
    have hdec : f q = ∑ b : Fin M.H.dim, M.H.frame (f q) b • eV b := by
      apply M.H.frame.injective
      ext b'
      simp [eV, map_sum, map_smul, Pi.single_apply]
    conv_lhs => rw [hdec]
    simp only [transChart, map_sum, map_smul]
  have hJ_apply : ∀ {f : PlaneCoord × (Fin M.H.dim → ℝ) → V}, ContDiffOn ℝ N f Ω →
      ContDiffOn ℝ N (fun q => jEndoChart M i q.1 (f q)) Ω := by
    intro f hf
    have hΩ_fit : MapsTo Prod.fst Ω (coverFitSet M.H i) :=
      fun q hq => (hΩ_sub hq).1.1.1
    have hsum : ContDiffOn ℝ N (fun q => ∑ b : Fin M.H.dim,
        M.H.frame (f q) b • jEndoChart M i q.1 (eV b)) Ω :=
      ContDiffOn.sum fun b _ =>
        ((((ContinuousLinearMap.proj (R := ℝ) b).comp
          (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.of_le (mod_cast le_top)).comp_contDiffOn
          hf).smul
          (((contDiffOn_jEndoChart M i (eV b)).of_le (mod_cast le_top)).comp contDiffOn_fst hΩ_fit)
    refine hsum.congr fun q _ => ?_
    have hdec : f q = ∑ b : Fin M.H.dim, M.H.frame (f q) b • eV b := by
      apply M.H.frame.injective
      ext b'
      simp [eV, map_sum, map_smul, Pi.single_apply]
    conv_lhs => rw [hdec]
    simp only [jEndoChart, map_sum, map_smul]
  -- Smoothness of `dbarDy`, `dbarDw`, `dbarA`, and `dbarB`.
  have hDy_cd : ∀ m, ContDiffOn ℝ N (dbarDy M c i m) Ω := fun m =>
    ((ContinuousLinearMap.apply ℝ _ (planeDir m, (0 : Fin M.H.dim → ℝ))).contDiff.comp_contDiffOn
      (hexp_cd.fderiv_of_isOpen hΩ_open (m := ∞) (by simp))).of_le (mod_cast le_top)
  have hDw_cd : ∀ j', ContDiffOn ℝ N (dbarDw M c i j') Ω := fun j' =>
    ((ContinuousLinearMap.apply ℝ _ ((0 : PlaneCoord), Pi.single j' (1 : ℝ))).contDiff.comp_contDiffOn
      (hexp_cd.fderiv_of_isOpen hΩ_open (m := ∞) (by simp))).of_le (mod_cast le_top)
  have hΩ_tgt : MapsTo Prod.fst Ω (M.H.coord i).target :=
    fun q hq => (hΩ_sub hq).1.1.1.1
  have hA_cd : ∀ l j, ContDiffOn ℝ N (dbarA M c i l j) Ω := fun l j => by
    unfold dbarA dbarT0
    refine contDiffOn_const.mul (ContDiffOn.add ?_ (ContDiffOn.sum fun m _ => ?_))
    · exact (((ContinuousLinearMap.proj (R := ℝ) j).comp
        (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.of_le (mod_cast le_top)).comp_contDiffOn
        (htr_apply (hDy_cd l))
    · have hjdom : ContDiffOn ℝ N (fun q : PlaneCoord × (Fin M.H.dim → ℝ) =>
          jDomChart M i l q.1 m) Ω :=
        (((EuclideanSpace.proj m).contDiff.comp_contDiffOn
          ((contDiffOn_jDomChart M i l).comp contDiffOn_fst hΩ_tgt))).of_le (mod_cast le_top)
      exact hjdom.mul ((((ContinuousLinearMap.proj (R := ℝ) j).comp
        (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.of_le (mod_cast le_top)).comp_contDiffOn
        (hJ_apply (htr_apply (hDy_cd m))))
  have hB_cd : ∀ l j m j', ContDiffOn ℝ N (dbarB M c i l j m j') Ω := fun l j m j' => by
    unfold dbarB dbarT1
    refine contDiffOn_const.mul (ContDiffOn.add ?_ ?_)
    · by_cases hml : m = l
      · simp only [hml, ↓reduceIte]
        exact (((ContinuousLinearMap.proj (R := ℝ) j).comp
          (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.of_le (mod_cast le_top)).comp_contDiffOn
          (htr_apply (hDw_cd j'))
      · simp only [hml, ↓reduceIte]; exact contDiffOn_const
    · have hjdom : ContDiffOn ℝ N (fun q : PlaneCoord × (Fin M.H.dim → ℝ) =>
          jDomChart M i l q.1 m) Ω :=
        (((EuclideanSpace.proj m).contDiff.comp_contDiffOn
          ((contDiffOn_jDomChart M i l).comp contDiffOn_fst hΩ_tgt))).of_le (mod_cast le_top)
      exact hjdom.mul ((((ContinuousLinearMap.proj (R := ℝ) j).comp
        (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))).contDiff.of_le (mod_cast le_top)).comp_contDiffOn
        (hJ_apply (htr_apply (hDw_cd j'))))
  exact ⟨ρ, Ω, dbarA M c i, dbarB M c i, hρ, hΩ_open, htube, hA_cd, hB_cd,
    fun t ht hΩt l j y hy =>
      pointwise_dbar_formula M c i hUi hUfit hΩ_open (fun q hq => (hΩ_sub hq).2) hexp_cd
        t ht hΩt l j y hy⟩

end LocalFormula

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

end
