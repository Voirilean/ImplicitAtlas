import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.DbarId
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.PertEval
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.PertRealize
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.FullLinear

/-!
# Unified linearized PDE identity for both ordinary charts and gluing rays

Combines `PertEval`, `PertRealize`, and `DbarId` with `Change.Up.FullLinear` to produce, on any
ordinary cover chart `(H, i')`, a single smooth elliptic operator `fullOp H i' B_pert` and a single
smooth inhomogeneous term `η_pert` such that:
1. For any ordinary model `M`, chart `f : Chart M`, and `(v, e) : M.U × M.E`,
   `H.target (M.η (fderiv ℝ f.F f.center (v, e))) 0 i' · y = (fullOp H i' B_pert).applySmooth (H.source (M.ξ v) i') y + η_pert (M.ξ v) (M.coeff e) y`
   for all `y ∈ chartDomain H i'`.
2. For any gluing-ray direction `ξ' : (w.f p).X` at a zero `ξ` where `(w.f p).F` is Fréchet
   differentiable, on the regular locus `H.core i' \ nodeSet H i' e`, the transported image of
   `w.form p (fderiv ℝ (w.f p).F ξ ξ')` equals
   `(fullOp H i' B_pert).applySmooth (H.source (velDir ξ ξ' e) i') y + η_pert (velDir ξ ξ' e) (g.D.S.coeff (w.coeff p ξ')) y`.
-/
noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open scoped Manifold ContDiff Topology BigOperators
open Filter Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section PertId

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

local instance : FiniteDimensional ℝ I.V := I.J.ac.finite

private lemma nat_le_infty_stab (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)

/-- Chain rule for `mfderiv` under precomposition with the biholomorphism `normIso e`, without
requiring an a priori differentiability proof on `f`. -/
private lemma mfderiv_comp_normIso
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (f : g.D.Riem p → M') (z : a.val.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) I' (f ∘ normIso (g := g) (p := p) e) z v =
      mfderiv 𝓘(ℝ, ℂ) I' f (normIso (g := g) (p := p) e z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z v) := by
  let Φ := normIso (g := g) (p := p) e
  have hΦ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z :=
    (contMDiff_normIso_real (g := g) (p := p) e).mdifferentiable (mod_cast le_top) z
  have hΦs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm (Φ z) :=
    (contMDiff_normIso_symm_real (g := g) (p := p) e).mdifferentiable (mod_cast le_top) (Φ z)
  by_cases hfd : MDifferentiableAt 𝓘(ℝ, ℂ) I' f (Φ z)
  · exact congrArg (fun L => L v) (mfderiv_comp z hfd hΦ)
  · have hnd : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) I' (f ∘ Φ) z := by
      intro hcomp
      have hcomp' : MDifferentiableAt 𝓘(ℝ, ℂ) I' (f ∘ Φ) (Φ.symm (Φ z)) := by
        rw [Φ.symm_apply_apply]; exact hcomp
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) I' ((f ∘ Φ) ∘ Φ.symm) (Φ z) :=
        hcomp'.comp (Φ z) hΦs
      have heq : (f ∘ Φ) ∘ Φ.symm = f := by funext q; simp [Function.comp]
      rw [heq] at h1
      exact hfd h1
    rw [mfderiv_zero_of_not_mdifferentiableAt hnd, mfderiv_zero_of_not_mdifferentiableAt hfd]
    rfl

/-- Single-index perturbation derivative decomposition for both ordinary charts and gluing rays. -/theorem exists_pert_decomp_single_both (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    (hw_eq : w.EquationAt p) {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    (hdom_lift : ∀ i, (g.D.base p, fun r => (w.pts p ξ (g.D.S.index ⟨i, r⟩)).val) ∈ (g.D.S.lift i).domain)
    (hφ_same : ∀ i c, g.D.S.lifting (fun k => (w.pts p ξ k).val) i
      (g.D.S.P.realise (g.D.base p) (e.hom c)).val = a.val.φ i c)
    {k₁ : ℕ} (M₁ : Model a.val k₁ 2) (b₁ : Chart M₁)
    (H : Cover a.val) (i' : Fin H.count) (j : ↥I.B) (l : ℕ) (hl : 2 ≤ l)
    (hb₁_φ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U))
      𝓘(ℝ, DM.TotalModel I.g (I.n + (FinFam I.data I.B j).r)) l
      (fun q : a.val.domain.curve.N × M₁.U => b₁.φ q.2 j (a.val.domain.curve.ν q.1))
      (Set.univ ×ˢ b₁.radius)) :
    letI := I.J.ac.manifold
    ∃ (B_j : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ)
      (η_j : (∀ c : a.val.domain.curve.C, TangentSpace 𝓘(ℝ, I.V) (a.val.u c)) →
        (FinFam I.data I.B j).E → PlaneCoord → Fin H.dim → ℝ),
      (∀ r s, ContDiffOn ℝ ∞ (fun y => B_j y r s) (chartDomain H i')) ∧
      (∀ ξ_sec e_j, ContDiffOn ℝ (l - 2 : ℕ) (η_j ξ_sec e_j) (chartDomain H i')) ∧
      (∀ {k : ℕ} {p' : ℝ} (M : Model a.val k p') (f : Chart M) (v : M.U) (e_j : (FinFam I.data I.B j).E)
        {y : PlaneCoord} (_hy : y ∈ chartDomain H i'),
        HasDerivAt
          (fun t : ℝ => H.frame
            (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i'))
              (vary f.toCoordinates (t • v) (a.val.domain.curve.ν ((H.coord i').symm y)))
              ((FinFam I.data I.B j).pulledForm a.val.domain (vary f.toCoordinates (t • v))
                (f.φ (t • v) j) (a.val.param j + t • e_j)
                ((H.coord i').symm y)
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)))))
          ((B_j y).mulVec (fun r => H.source (M.ξ v) i' r y) + η_j (M.ξ v) e_j y) 0) ∧
      (∀ (ξ' : (w.f p).X) (_hdom_ev : ∀ᶠ t : ℝ in 𝓝 0, ξ + t • ξ' ∈ w.dom p)
        (e_j : (FinFam I.data I.B j).E)
        {y : PlaneCoord} (_hy : y ∈ H.core i' \ nodeSet (g := g) (p := p) H i' e),
        let u_t : ℝ → a.val.domain.curve.C → I.X :=
          fun t c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
        HasDerivAt
          (fun t : ℝ => H.frame
            (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i'))
              (u_t t (a.val.domain.curve.ν ((H.coord i').symm y)))
              ((FinFam I.data I.B j).pulledForm a.val.domain (u_t t)
                (glueLift (g := g) (w := w) (p := p) ξ ξ' e t j) (a.val.param j + t • e_j)
                ((H.coord i').symm y)
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)))))
          ((B_j y).mulVec (fun r => H.source (velDir (g := g) (p := p) ξ ξ' e) i' r y) +
            η_j (velDir (g := g) (p := p) ξ ξ' e) e_j y) 0) := by
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  obtain ⟨L_j, hL_ord, hL_glue⟩ :=
    exists_lift_realizer_both hg hp hw_sp hw_eq hdom e hmap hdom_lift hφ_same M₁ b₁ j
  let c₀ := chartAt I.V (H.center i')
  let U₀ : PlaneCoord → I.V := baseChartMap H i'
  let P_main : PlaneCoord × M₁.U × I.V → Fin H.dim → ℝ :=
    pertEval b₁ H i' j (a.val.param j)
  let B_j : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ := fun y r s =>
    fderiv ℝ (fun p : PlaneCoord × I.V => P_main (p.1, 0, p.2)) (y, U₀ y)
      (0, H.frame.symm (Pi.single s (1 : ℝ))) r
  let η_j : (∀ c : a.val.domain.curve.C, TangentSpace 𝓘(ℝ, I.V) (a.val.u c)) →
      (FinFam I.data I.B j).E → PlaneCoord → Fin H.dim → ℝ := fun ξ_sec e_j y =>
    fderiv ℝ P_main (y, 0, U₀ y) (0, L_j ξ_sec, 0) + pertEval b₁ H i' j e_j (y, 0, U₀ y)
  -- Shared derivative lemma given any `q_t` with `q_t 0 = U₀ y`, `HasDerivAt q_t ξ_V 0`, and
  -- `w_path` with `w_path 0 = 0`, `HasDerivAt w_path (L_j ξ_sec) 0`.
  have hderiv_abstract :
      ∀ (ξ_sec : ∀ c : a.val.domain.curve.C, TangentSpace 𝓘(ℝ, I.V) (a.val.u c))
        (e_j : (FinFam I.data I.B j).E) {y : PlaneCoord} (hy : y ∈ chartDomain H i')
        (q_t : ℝ → I.V) (w_path : ℝ → M₁.U),
        q_t 0 = U₀ y →
        HasDerivAt q_t (H.frame.symm (fun r => H.source ξ_sec i' r y)) 0 →
        w_path 0 = 0 →
        HasDerivAt w_path (L_j ξ_sec) 0 →
        HasDerivAt
          (fun t : ℝ => P_main (y, w_path t, q_t t) + t • pertEval b₁ H i' j e_j (y, w_path t, q_t t))
          ((B_j y).mulVec (fun r => H.source ξ_sec i' r y) + η_j ξ_sec e_j y) 0 := by
    intro ξ_sec e_j y hy q_t w_path hq0 hq_deriv hw0 hw_deriv
    set u_src : Fin H.dim → ℝ := fun r => H.source ξ_sec i' r y
    set ξ_V : I.V := H.frame.symm u_src
    have hq₀ : U₀ y ∈ c₀.target := baseChartMap_mapsTo H i' hy
    have hP1_diff : DifferentiableAt ℝ P_main (y, 0, U₀ y) :=
      ((pertEval_contDiffAt b₁ H i' j (a.val.param j) l (by omega) hb₁_φ hy hq₀).1.of_le
        (show (1 : WithTop ℕ∞) ≤ ((l - 1 : ℕ) : WithTop ℕ∞) by
          exact_mod_cast (by omega : 1 ≤ l - 1))).differentiableAt le_rfl
    have hpath_deriv : HasDerivAt (fun t : ℝ => (y, w_path t, q_t t)) (0, L_j ξ_sec, ξ_V) 0 :=
      (hasDerivAt_const (0 : ℝ) y).prod (hw_deriv.prod hq_deriv)
    have hd1 : HasDerivAt (fun t : ℝ => P_main (y, w_path t, q_t t))
        (fderiv ℝ P_main (y, 0, U₀ y) (0, L_j ξ_sec, ξ_V)) 0 := by
      have h1 := (by simpa [hw0, hq0] using hP1_diff.hasFDerivAt :
        HasFDerivAt P_main (fderiv ℝ P_main (y, 0, U₀ y)) (y, w_path 0, q_t 0))
      exact h1.comp_hasDerivAt (0 : ℝ) hpath_deriv
    have hd1_val : fderiv ℝ P_main (y, 0, U₀ y) (0, L_j ξ_sec, ξ_V) =
        (B_j y).mulVec u_src + fderiv ℝ P_main (y, 0, U₀ y) (0, L_j ξ_sec, 0) := by
      have hsplit : ((0 : PlaneCoord), L_j ξ_sec, ξ_V) =
          (0, (0 : M₁.U), ξ_V) + (0, L_j ξ_sec, 0) := by ext <;> simp
      rw [hsplit, map_add]
      congr 1
      have hslice : fderiv ℝ (fun p : PlaneCoord × I.V => P_main (p.1, 0, p.2)) (y, U₀ y) (0, ξ_V) =
          fderiv ℝ P_main (y, 0, U₀ y) (0, 0, ξ_V) := by
        have hcomp := hP1_diff.hasFDerivAt.comp (y, U₀ y)
          (((ContinuousLinearMap.fst ℝ PlaneCoord I.V).hasFDerivAt).prod
            ((hasFDerivAt_const (𝕜 := ℝ) (0 : M₁.U) (y, U₀ y)).prod
              ((ContinuousLinearMap.snd ℝ PlaneCoord I.V).hasFDerivAt)))
        simpa using congrArg (fun L => L (0, ξ_V)) hcomp.fderiv
      rw [← hslice]
      have hξ_exp : ξ_V = ∑ s : Fin H.dim, u_src s • H.frame.symm (Pi.single s (1 : ℝ)) := by
        have hfv : u_src = ∑ s : Fin H.dim, u_src s • (Pi.single s (1 : ℝ) : Fin H.dim → ℝ) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        calc ξ_V = H.frame.symm u_src := rfl
          _ = H.frame.symm (∑ s : Fin H.dim, u_src s • (Pi.single s (1 : ℝ) : Fin H.dim → ℝ)) := by
              conv_lhs => rw [hfv]
          _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
      have hpair_exp : ((0 : PlaneCoord), ξ_V) =
          ∑ s : Fin H.dim, u_src s • ((0 : PlaneCoord), H.frame.symm (Pi.single s (1 : ℝ))) := by
        ext
        · simp [Prod.fst_sum]
        · simp [hξ_exp, Prod.snd_sum]
      rw [hpair_exp, map_sum]
      ext r
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, B_j, mul_comm]
    have hP2_cont : ContinuousAt (fun t : ℝ => pertEval b₁ H i' j e_j (y, w_path t, q_t t)) 0 := by
      have hc := (pertEval_contDiffAt b₁ H i' j e_j l (by omega) hb₁_φ hy hq₀).1.continuousAt
      have hc' : ContinuousAt (pertEval b₁ H i' j e_j) (y, w_path 0, q_t 0) := by
        rw [hw0, hq0]; exact hc
      have harg : ContinuousAt (fun t : ℝ => (y, w_path t, q_t t)) 0 :=
        Filter.Tendsto.prod_mk_nhds continuousAt_const
          (Filter.Tendsto.prod_mk_nhds hw_deriv.continuousAt hq_deriv.continuousAt)
      exact ContinuousAt.comp (g := pertEval b₁ H i' j e_j) (f := fun t : ℝ => (y, w_path t, q_t t)) hc' harg
    have hd2 : HasDerivAt (fun t : ℝ => t • pertEval b₁ H i' j e_j (y, w_path t, q_t t))
        (pertEval b₁ H i' j e_j (y, 0, U₀ y)) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h1 : Tendsto (fun t : ℝ => pertEval b₁ H i' j e_j (y, w_path t, q_t t)) (𝓝[≠] 0)
          (𝓝 (pertEval b₁ H i' j e_j (y, 0, U₀ y))) := by
        rw [← hw0, ← hq0]; exact hP2_cont.tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp [slope_def_field, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ ht]
    have hsum := (hd1_val ▸ hd1).add hd2
    have hval_sum : (B_j y).mulVec u_src + fderiv ℝ P_main (y, 0, U₀ y) (0, L_j ξ_sec, 0) +
        pertEval b₁ H i' j e_j (y, 0, U₀ y) =
        (B_j y).mulVec u_src + η_j ξ_sec e_j y := by
      dsimp only [η_j]; abel
    rwa [hval_sum] at hsum
  refine ⟨B_j, η_j, ?_, ?_, ?_, ?_⟩
  · intro r s y hy
    have hP0 := (pertEval_contDiffAt b₁ H i' j (a.val.param j) l (by omega) hb₁_φ hy
      (baseChartMap_mapsTo H i' hy)).2
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (fun p : PlaneCoord × I.V => P_main (p.1, 0, p.2))) (y, U₀ y) :=
      hP0.fderiv_right (by simp)
    have hU : ContDiffAt ℝ ∞ U₀ y :=
      (baseChartMap_contDiffOn H i').contDiffAt ((isOpen_chartDomain H i').mem_nhds hy)
    have hcomp := (hfd.comp y (contDiffAt_id.prod hU)).clm_apply
      (contDiffAt_const (c := ((0 : PlaneCoord), H.frame.symm (Pi.single s (1 : ℝ)))))
    exact ((ContinuousLinearMap.proj (R := ℝ) r).contDiff.contDiffAt.comp y hcomp).contDiffWithinAt
  · intro ξ_sec e_j y hy
    have hU : ContDiffAt ℝ ∞ U₀ y :=
      (baseChartMap_contDiffOn H i').contDiffAt ((isOpen_chartDomain H i').mem_nhds hy)
    have hP1 := (pertEval_contDiffAt b₁ H i' j (a.val.param j) l (by omega) hb₁_φ hy
      (baseChartMap_mapsTo H i' hy)).1
    have hl' : ((l - 2 : ℕ) : WithTop ℕ∞) + 1 ≤ ((l - 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : l - 2 + 1 ≤ l - 1)
    have hfd : ContDiffAt ℝ (l - 2 : ℕ) (fderiv ℝ P_main) (y, 0, U₀ y) :=
      (hP1.of_le hl').fderiv_right (by simp)
    have h1 : ContDiffAt ℝ (l - 2 : ℕ) (fun y' => fderiv ℝ P_main (y', 0, U₀ y') (0, L_j ξ_sec, 0)) y :=
      (hfd.comp y (contDiffAt_id.prod (contDiffAt_const.prod
        (hU.of_le (nat_le_infty_stab (l - 2)))))).clm_apply contDiffAt_const
    have hP2 := (pertEval_contDiffAt b₁ H i' j e_j l (by omega) hb₁_φ hy
      (baseChartMap_mapsTo H i' hy)).2
    have h2 : ContDiffAt ℝ (l - 2 : ℕ) (fun y' => pertEval b₁ H i' j e_j (y', 0, U₀ y')) y :=
      ContDiffAt.comp (g := fun p : PlaneCoord × I.V => pertEval b₁ H i' j e_j (p.1, 0, p.2))
        (f := fun y' => (y', U₀ y')) y
        (hP2.of_le (nat_le_infty_stab (l - 2)))
        (contDiffAt_id.prod (hU.of_le (nat_le_infty_stab (l - 2))))
    exact (h1.add h2).contDiffWithinAt
  · -- Ordinary chart case
    intro k p' M f v e_j y hy
    obtain ⟨w_path, hw0, hw_deriv, hw_eq⟩ := hL_ord M f v
    set z := (H.coord i').symm y
    set u_src : Fin H.dim → ℝ := fun r => H.source (M.ξ v) i' r y
    set ξ_V : I.V := H.frame.symm u_src
    have hq₀ : U₀ y ∈ c₀.target := baseChartMap_mapsTo H i' hy
    let q_t : ℝ → I.V := fun t => c₀ (vary f.toCoordinates (t • v) (a.val.domain.curve.ν z))
    have hq_eq : ∀ t : ℝ, q_t t = Change.Up.expChart f (H.center i') (U₀ y, t • ξ_V) := by
      intro t
      have hc_inv : c₀.symm (U₀ y) = a.val.u (a.val.domain.curve.ν z) := c₀.left_inv hy.2
      have hmf_inv : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (U₀ y) ξ_V = M.ξ v (a.val.domain.curve.ν z) := by
        have hξx : ξ_V = mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (a.val.u (a.val.domain.curve.ν z))
            (M.ξ v (a.val.domain.curve.ν z)) := H.frame.symm_apply_apply _
        rw [hξx]
        exact mfderiv_chart_symm_comp_chart (H.center i') hy.2 _
      have hsmul : M.ξ (t • v) (a.val.domain.curve.ν z) = t • M.ξ v (a.val.domain.curve.ν z) := by
        rw [map_smul]; rfl
      change c₀ (f.exp (a.val.u (a.val.domain.curve.ν z)) (M.ξ (t • v) (a.val.domain.curve.ν z))) =
        c₀ (f.exp (c₀.symm (U₀ y)) (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (U₀ y) (t • ξ_V)))
      rw [hsmul, map_smul, hc_inv]
      congr 2
      exact congrArg (t • ·) hmf_inv.symm
    have hq_deriv : HasDerivAt q_t ξ_V 0 := by
      have hd_E : HasFDerivAt (Change.Up.expChart f (H.center i'))
          (fderiv ℝ (Change.Up.expChart f (H.center i')) (U₀ y, 0)) (U₀ y, (0 : ℝ) • ξ_V) := by
        simpa using ((Change.Up.expChart_contDiffAt f (H.center i') hq₀).differentiableAt (by simp)).hasFDerivAt
      have hd_in : HasDerivAt (fun t : ℝ => (U₀ y, t • ξ_V)) (0, ξ_V) 0 :=
        (hasDerivAt_const (0 : ℝ) (U₀ y)).prod
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ_V)
      have h1 := hd_E.comp_hasDerivAt (0 : ℝ) hd_in
      rw [show fderiv ℝ (Change.Up.expChart f (H.center i')) (U₀ y, 0) (0, ξ_V) = ξ_V by
        simpa using Change.Up.fderiv_expChart_zero f (H.center i') hq₀ 0 ξ_V] at h1
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hq_eq)
    have hq0 : q_t 0 = U₀ y := by simp [q_t, vary, f.based, U₀, baseChartMap, z, c₀]
    have hsum := hderiv_abstract (M.ξ v) e_j hy q_t w_path hq0 hq_deriv hw0 hw_deriv
    refine hsum.congr_of_eventuallyEq ?_
    have ht_src : ∀ᶠ t : ℝ in 𝓝 0, vary f.toCoordinates (t • v) (a.val.domain.curve.ν z) ∈ c₀.source := by
      have hcont : ContinuousAt (fun t : ℝ => vary f.toCoordinates (t • v) (a.val.domain.curve.ν z)) 0 := by
        let triv := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (a.val.u (a.val.domain.curve.ν z))
        have hx_base : a.val.u (a.val.domain.curve.ν z) ∈ triv.baseSet :=
          mem_chart_source I.V (a.val.u (a.val.domain.curve.ν z))
        let g_triv : ℝ → I.X × I.V := fun t =>
          (a.val.u (a.val.domain.curve.ν z), t • triv.continuousLinearMapAt ℝ (a.val.u (a.val.domain.curve.ν z))
            (M.ξ v (a.val.domain.curve.ν z)))
        have htriv : Continuous (fun t : ℝ => triv.toPartialHomeomorph.symm (g_triv t)) :=
          triv.toPartialHomeomorph.continuousOn_symm.comp_continuous
            (continuous_const.prod_mk (continuous_id.smul continuous_const)) fun _ => by
              rw [triv.target_eq]; exact ⟨hx_base, trivial⟩
        let path : ℝ → TangentBundle 𝓘(ℝ, I.V) I.X :=
          fun t => ⟨a.val.u (a.val.domain.curve.ν z), M.ξ (t • v) (a.val.domain.curve.ν z)⟩
        have hpath : ContinuousAt path 0 := by
          refine htriv.continuousAt.congr (Filter.Eventually.of_forall fun t => ?_)
          have hsm : M.ξ (t • v) (a.val.domain.curve.ν z) = t • M.ξ v (a.val.domain.curve.ν z) := by
            rw [map_smul]; rfl
          have hmap_t : triv (path t) = g_triv t := by
            ext
            · exact triv.coe_fst (by rw [triv.source_eq]; exact hx_base)
            · dsimp only [g_triv, path]
              rw [hsm, ← map_smul,
                congrFun (triv.continuousLinearMapAt_apply ℝ (a.val.u (a.val.domain.curve.ν z))),
                triv.linearMapAt_def_of_mem hx_base]
              rfl
          change triv.toPartialHomeomorph.symm (g_triv t) = path t
          rw [← hmap_t]
          exact triv.toPartialHomeomorph.left_inv (by rw [triv.source_eq]; exact hx_base)
        have hpath0 : path 0 = ⟨a.val.u (a.val.domain.curve.ν z),
            (0 : TangentSpace 𝓘(ℝ, I.V) (a.val.u (a.val.domain.curve.ν z)))⟩ := by
          dsimp only [path]; rw [zero_smul, map_zero]; rfl
        have hexp : ContinuousAt (fun r : TangentBundle 𝓘(ℝ, I.V) I.X => f.exp r.1 r.2) (path 0) := by
          rw [hpath0]; exact (f.smooth (a.val.u (a.val.domain.curve.ν z))).continuousAt
        exact hexp.comp hpath
      exact hcont.preimage_mem_nhds (by
        have h0 : vary f.toCoordinates ((0 : ℝ) • v) (a.val.domain.curve.ν z) = a.val.u (a.val.domain.curve.ν z) := by
          rw [zero_smul]; exact congrFun (vary_zero f.toCoordinates) _
        rw [h0]; exact c₀.open_source.mem_nhds hy.2)
    filter_upwards [ht_src, hw_eq] with t ht_s ht_φ
    have hinv_qt : c₀.symm (q_t t) = vary f.toCoordinates (t • v) (a.val.domain.curve.ν z) := c₀.left_inv ht_s
    have hlin : (FinFam I.data I.B j).pulledForm a.val.domain (vary f.toCoordinates (t • v)) (f.φ (t • v) j)
        (a.val.param j + t • e_j) z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)) =
        (FinFam I.data I.B j).pulledForm a.val.domain (vary f.toCoordinates (t • v)) (f.φ (t • v) j) (a.val.param j) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)) +
        t • (FinFam I.data I.B j).pulledForm a.val.domain (vary f.toCoordinates (t • v)) (f.φ (t • v) j) e_j z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)) := by
      have h1 := ((FinFam I.data I.B j).pulled a.val.domain (vary f.toCoordinates (t • v)) (f.φ (t • v) j)).map_add
        (a.val.param j) (t • e_j)
      have h2 := ((FinFam I.data I.B j).pulled a.val.domain (vary f.toCoordinates (t • v)) (f.φ (t • v) j)).map_smul t e_j
      have h1' := congrFun (congrFun h1 z) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0))
      have h2' := congrFun (congrFun h2 z) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0))
      refine h1'.trans ?_; rw [Pi.add_apply, Pi.add_apply, h2', Pi.smul_apply, Pi.smul_apply]; rfl
    rw [hlin, map_add, map_smul, map_add, map_smul]
    have hp_congr : ∀ e' : (FinFam I.data I.B j).E,
        H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (vary f.toCoordinates (t • v) (a.val.domain.curve.ν z))
          ((FinFam I.data I.B j).pulledForm a.val.domain (vary f.toCoordinates (t • v)) (f.φ (t • v) j) e' z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)))) =
        pertEval b₁ H i' j e' (y, w_path t, q_t t) := fun e' => by
      dsimp only [pertEval, ThickeningDatum.pulledForm, z]; rw [hinv_qt, ht_φ]
    rw [hp_congr (a.val.param j), hp_congr e_j]
  · -- Gluing ray case
    intro ξ' hdom_ev e_j y hy
    obtain ⟨w_path, hw0, hw_deriv, hw_eq⟩ := hL_glue ξ' hdom_ev
    have hy_cd : y ∈ chartDomain H i' := core_subset_chartDomain H i' hy.1
    set z := (H.coord i').symm y
    set q := (g.D.norm p).ν (normIso (g := g) (p := p) e z)
    have hq_norm : g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν z)) = q :=
      (normIso_ν (g := g) (p := p) e z).symm
    let u_t : ℝ → a.val.domain.curve.C → I.X :=
      fun t c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
    let q_t : ℝ → I.V := fun t => c₀ (u_t t (a.val.domain.curve.ν z))
    let c₁ := chartAt I.V (g.u p q)
    have huq : g.tube.exp (g.u p q) (w.fld p ξ q) = a.val.u (a.val.domain.curve.ν z) := by
      rw [← hmap, hq_norm]; rfl
    have hq0 : q_t 0 = U₀ y := by
      dsimp only [q_t, u_t, U₀, baseChartMap, z, c₀]
      rw [zero_smul, add_zero, hmap]
    have hE_form := expChart_deriv_formula hg (g.u p q) (H.center i') (g.u p q)
      (w.fld p ξ q) (w.fld p ξ' q) (mem_chart_source I.V _) (hdom.2.2.1 q) (by rw [huq]; exact hy_cd.2)
    let v₀ : I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ q)
    let v' : I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ' q)
    have hq_deriv : HasDerivAt q_t (H.frame.symm (fun r => H.source (velDir (g := g) (p := p) ξ ξ' e) i' r y)) 0 := by
      have hline : HasDerivAt (fun t : ℝ => (c₁ (g.u p q), v₀ + t • v')) (0, v') 0 :=
        (hasDerivAt_const (0 : ℝ) (c₁ (g.u p q))).prod
          (by simpa using (hasDerivAt_const (0 : ℝ) v₀).add ((hasDerivAt_id (0 : ℝ)).smul_const v'))
      have hE_fd : HasFDerivAt (expChart g (g.u p q) (H.center i'))
          (fderiv ℝ (expChart g (g.u p q) (H.center i')) (c₁ (g.u p q), v₀))
          (c₁ (g.u p q), v₀ + (0 : ℝ) • v') := by
        simpa only [zero_smul, add_zero] using (hE_form.1.differentiableAt (by simp)).hasFDerivAt
      have hcomp := hE_fd.comp_hasDerivAt (0 : ℝ) hline
      dsimp only [v₀, v', c₁] at hcomp
      rw [← hE_form.2] at hcomp
      have hval : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (g.tube.exp (g.u p q) (w.fld p ξ q))
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (g.u p q)) (w.fld p ξ q) (w.fld p ξ' q)) =
          H.frame.symm (fun r => H.source (velDir (g := g) (p := p) ξ ξ' e) i' r y) := by
        have hξx : H.frame.symm (fun r => H.source (velDir (g := g) (p := p) ξ ξ' e) i' r y) =
            mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (a.val.u (a.val.domain.curve.ν z))
              (velDir (g := g) (p := p) ξ ξ' e (a.val.domain.curve.ν z)) := H.frame.symm_apply_apply _
        rw [hξx]; dsimp only [velDir]; rw [hq_norm, huq]
      rw [hval] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [Function.comp_apply, expChart, q_t, u_t, hq_norm, v₀, v', c₁.left_inv (mem_chart_source I.V _),
        map_add, map_smul]
      erw [mfderiv_chart_symm_comp_chart (g.u p q) (mem_chart_source I.V _) (w.fld p ξ q),
           mfderiv_chart_symm_comp_chart (g.u p q) (mem_chart_source I.V _) (w.fld p ξ' q)]
      rw [show w.fld p ξ q + t • w.fld p ξ' q = w.fld p (ξ + t • ξ') q from by rw [map_add, map_smul]; rfl]
      rw [(chartAt I.V (g.u p q)).left_inv (mem_chart_source I.V _)]
      rfl
    have hsum := hderiv_abstract (velDir (g := g) (p := p) ξ ξ' e) e_j hy_cd q_t w_path hq0 hq_deriv hw0 hw_deriv
    refine hsum.congr_of_eventuallyEq ?_
    have ht_src : ∀ᶠ t : ℝ in 𝓝 0, u_t t (a.val.domain.curve.ν z) ∈ c₀.source := by
      have hcont : ContinuousAt (fun t : ℝ => u_t t (a.val.domain.curve.ν z)) 0 :=
        (glue_ray_continuousAt hg hdom ξ' q).congr
          (Eventually.of_forall fun t => by dsimp only [u_t]; rw [hq_norm])
      exact hcont.preimage_mem_nhds (by
        have h0 : u_t 0 (a.val.domain.curve.ν z) = a.val.u (a.val.domain.curve.ν z) := by
          dsimp only [u_t]; rw [zero_smul, add_zero, hmap]
        rw [h0]; exact c₀.open_source.mem_nhds hy_cd.2)
    filter_upwards [ht_src, hw_eq] with t ht_s ht_φ
    have hinv_qt : c₀.symm (q_t t) = u_t t (a.val.domain.curve.ν z) := c₀.left_inv ht_s
    have hlin : (FinFam I.data I.B j).pulledForm a.val.domain (u_t t) (glueLift (g := g) (w := w) (p := p) ξ ξ' e t j)
        (a.val.param j + t • e_j) z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)) =
        (FinFam I.data I.B j).pulledForm a.val.domain (u_t t) (glueLift (g := g) (w := w) (p := p) ξ ξ' e t j) (a.val.param j) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)) +
        t • (FinFam I.data I.B j).pulledForm a.val.domain (u_t t) (glueLift (g := g) (w := w) (p := p) ξ ξ' e t j) e_j z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)) := by
      have h1 := ((FinFam I.data I.B j).pulled a.val.domain (u_t t) (glueLift (g := g) (w := w) (p := p) ξ ξ' e t j)).map_add
        (a.val.param j) (t • e_j)
      have h2 := ((FinFam I.data I.B j).pulled a.val.domain (u_t t) (glueLift (g := g) (w := w) (p := p) ξ ξ' e t j)).map_smul t e_j
      have h1' := congrFun (congrFun h1 z) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0))
      have h2' := congrFun (congrFun h2 z) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0))
      refine h1'.trans ?_; rw [Pi.add_apply, Pi.add_apply, h2', Pi.smul_apply, Pi.smul_apply]; rfl
    rw [hlin, map_add, map_smul, map_add, map_smul]
    have hp_congr : ∀ e' : (FinFam I.data I.B j).E,
        H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_t t (a.val.domain.curve.ν z))
          ((FinFam I.data I.B j).pulledForm a.val.domain (u_t t) (glueLift (g := g) (w := w) (p := p) ξ ξ' e t j) e' z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)))) =
        pertEval b₁ H i' j e' (y, w_path t, q_t t) := fun e' => by
      dsimp only [pertEval, ThickeningDatum.pulledForm, z]; rw [hinv_qt, ht_φ]
    rw [hp_congr (a.val.param j), hp_congr e_j]

/-- Full perturbation derivative decomposition summed over all `j : ↥I.B` for both ordinary charts
and gluing rays. -/theorem exists_pert_decomp_both (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    (hw_eq : w.EquationAt p) {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    (hdom_lift : ∀ i, (g.D.base p, fun r => (w.pts p ξ (g.D.S.index ⟨i, r⟩)).val) ∈ (g.D.S.lift i).domain)
    (hφ_same : ∀ i c, g.D.S.lifting (fun k => (w.pts p ξ k).val) i
      (g.D.S.P.realise (g.D.base p) (e.hom c)).val = a.val.φ i c)
    {k₁ : ℕ} (M₁ : Model a.val k₁ 2) (b₁ : Chart M₁)
    (H : Cover a.val) (i' : Fin H.count) (l : ℕ) (hl : 2 ≤ l)
    (hb₁_φ : ∀ j : ↥I.B, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U))
      𝓘(ℝ, DM.TotalModel I.g (I.n + (FinFam I.data I.B j).r)) l
      (fun q : a.val.domain.curve.N × M₁.U => b₁.φ q.2 j (a.val.domain.curve.ν q.1))
      (Set.univ ×ˢ b₁.radius)) :
    letI := I.J.ac.manifold
    ∃ (B_pert : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ)
      (η_pert : (∀ c : a.val.domain.curve.C, TangentSpace 𝓘(ℝ, I.V) (a.val.u c)) →
        (∀ j : ↥I.B, (FinFam I.data I.B j).E) → PlaneCoord → Fin H.dim → ℝ),
      (∀ r s, ContDiffOn ℝ ∞ (fun y => B_pert y r s) (chartDomain H i')) ∧
      (∀ ξ_sec e_sec, ContDiffOn ℝ (l - 2 : ℕ) (η_pert ξ_sec e_sec) (chartDomain H i')) ∧
      (∀ {k : ℕ} {p' : ℝ} (M : Model a.val k p') (f : Chart M) (v : M.U) (e_m : M.E)
        {y : PlaneCoord} (_hy : y ∈ chartDomain H i'),
        HasDerivAt
          (fun t : ℝ => H.frame
            (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i'))
              (vary f.toCoordinates (t • v) (a.val.domain.curve.ν ((H.coord i').symm y)))
              (∑ j : ↥I.B, (FinFam I.data I.B j).pulledForm a.val.domain (vary f.toCoordinates (t • v))
                (f.φ (t • v) j) (a.val.param j + t • M.coeff e_m j)
                ((H.coord i').symm y)
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)))))
          ((B_pert y).mulVec (fun r => H.source (M.ξ v) i' r y) +
            η_pert (M.ξ v) (M.coeff e_m) y) 0) ∧
      (∀ (ξ' : (w.f p).X) (_hdom_ev : ∀ᶠ t : ℝ in 𝓝 0, ξ + t • ξ' ∈ w.dom p)
        {y : PlaneCoord} (_hy : y ∈ H.core i' \ nodeSet (g := g) (p := p) H i' e),
        let u_t : ℝ → a.val.domain.curve.C → I.X :=
          fun t c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
        HasDerivAt
          (fun t : ℝ => H.frame
            (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i'))
              (u_t t (a.val.domain.curve.ν ((H.coord i').symm y)))
              (∑ j : ↥I.B, (FinFam I.data I.B j).pulledForm a.val.domain (u_t t)
                (glueLift (g := g) (w := w) (p := p) ξ ξ' e t j)
                (a.val.param j + t • g.D.S.coeff (w.coeff p ξ') j)
                ((H.coord i').symm y)
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)))))
          ((B_pert y).mulVec (fun r => H.source (velDir (g := g) (p := p) ξ ξ' e) i' r y) +
            η_pert (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ')) y) 0) := by
  have hall := fun j : ↥I.B =>
    exists_pert_decomp_single_both hg hp hw_sp hw_eq hdom e hmap hdom_lift hφ_same M₁ b₁ H i' j l hl (hb₁_φ j)
  choose B_j η_j hB_cd hη_cd hord hglue using hall
  refine ⟨fun y => ∑ j : ↥I.B, B_j j y, fun ξ_sec e_sec y => ∑ j : ↥I.B, η_j j ξ_sec (e_sec j) y,
    ?_, ?_, ?_, ?_⟩
  · intro r s
    have : (fun y => (∑ j : ↥I.B, B_j j y) r s) = fun y => ∑ j : ↥I.B, B_j j y r s := by
      funext y; simp [Matrix.sum_apply]
    rw [this]; exact ContDiffOn.sum fun j _ => hB_cd j r s
  · intro ξ_sec e_sec; exact ContDiffOn.sum fun j _ => hη_cd j ξ_sec (e_sec j)
  · intro k p' M f v e_m y hy
    have hsum := HasDerivAt.sum (u := Finset.univ) fun j _ => hord j M f v (M.coeff e_m j) hy
    have hrhs : (∑ j : ↥I.B, ((B_j j y).mulVec (fun r => H.source (M.ξ v) i' r y) +
        η_j j (M.ξ v) (M.coeff e_m j) y)) =
        (∑ j : ↥I.B, B_j j y).mulVec (fun r => H.source (M.ξ v) i' r y) +
          ∑ j : ↥I.B, η_j j (M.ξ v) (M.coeff e_m j) y := by
      rw [Finset.sum_add_distrib]; congr 1; ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
      exact Finset.sum_comm
    rw [hrhs] at hsum
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only; rw [map_sum, map_sum]
  · intro ξ' hdom_ev y hy
    have hsum := HasDerivAt.sum (u := Finset.univ) fun j _ =>
      hglue j ξ' hdom_ev (g.D.S.coeff (w.coeff p ξ') j) hy
    have hrhs : (∑ j : ↥I.B, ((B_j j y).mulVec (fun r => H.source (velDir (g := g) (p := p) ξ ξ' e) i' r y) +
        η_j j (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ') j) y)) =
        (∑ j : ↥I.B, B_j j y).mulVec (fun r => H.source (velDir (g := g) (p := p) ξ ξ' e) i' r y) +
          ∑ j : ↥I.B, η_j j (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ') j) y := by
      rw [Finset.sum_add_distrib]; congr 1; ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
      exact Finset.sum_comm
    rw [hrhs] at hsum
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only; rw [map_sum, map_sum]

/-- Unified linearized PDE identity on chart `(H, i')` for both ordinary charts and gluing rays. -/theorem target_deriv_eq_fullOp_both (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    (hw_eq : w.EquationAt p) {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p) (hF0 : (w.f p).F ξ = 0)
    (hF_diff : DifferentiableAt ℝ (w.f p).F ξ)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hcoeff_same : g.D.S.coeff (g.D.S.center.param + w.coeff p ξ) = a.val.param)
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    (hdom_lift : ∀ i, (g.D.base p, fun r => (w.pts p ξ (g.D.S.index ⟨i, r⟩)).val) ∈ (g.D.S.lift i).domain)
    (hφ_same : ∀ i c, g.D.S.lifting (fun k => (w.pts p ξ k).val) i
      (g.D.S.P.realise (g.D.base p) (e.hom c)).val = a.val.φ i c)
    {k₁ : ℕ} (M₁ : Model a.val k₁ 2) (b₁ : Chart M₁)
    (H : Cover a.val) (i' : Fin H.count) (l : ℕ) (hl : 2 ≤ l)
    (hb₁_φ : ∀ j : ↥I.B, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U))
      𝓘(ℝ, DM.TotalModel I.g (I.n + (FinFam I.data I.B j).r)) l
      (fun q : a.val.domain.curve.N × M₁.U => b₁.φ q.2 j (a.val.domain.curve.ν q.1))
      (Set.univ ×ˢ b₁.radius)) :
    letI := I.J.ac.manifold
    ∃ (B_pert : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ)
      (η_pert : (∀ c : a.val.domain.curve.C, TangentSpace 𝓘(ℝ, I.V) (a.val.u c)) →
        (∀ j : ↥I.B, (FinFam I.data I.B j).E) → PlaneCoord → Fin H.dim → ℝ),
      (fullOp H i' B_pert).SmoothEllipticOn (chartDomain H i') ∧
      (∀ ξ_sec e_sec, ContDiffOn ℝ (l - 2 : ℕ) (η_pert ξ_sec e_sec) (chartDomain H i')) ∧
      (∀ {k : ℕ} {p' : ℝ} (M : Model a.val k p') (f : Chart M) (v : M.U) (e_m : M.E)
        {y : PlaneCoord} (_hy : y ∈ chartDomain H i'),
        (fun j => H.target (M.η (fderiv ℝ f.F f.center (v, e_m))) 0 i' j y) =
          (fullOp H i' B_pert).applySmooth (fun x j => H.source (M.ξ v) i' j x) y +
          η_pert (M.ξ v) (M.coeff e_m) y) ∧
      (∀ (ξ' : (w.f p).X) (_hdom_ev : ∀ᶠ t : ℝ in 𝓝 0, ξ + t • ξ' ∈ w.dom p)
        {y : PlaneCoord} (_hy : y ∈ H.core i' \ nodeSet (g := g) (p := p) H i' e),
        let z := (H.coord i').symm y
        let q := (g.D.norm p).ν (normIso (g := g) (p := p) e z)
        H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i')) (a.val.u (a.val.domain.curve.ν z))
          (g.tube.pt (g.u p q) (a.val.u (a.val.domain.curve.ν z))
            (w.form p (fderiv ℝ (w.f p).F ξ ξ') (normIso (g := g) (p := p) e z)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)))))) =
          (fullOp H i' B_pert).applySmooth (fun x j => H.source (velDir (g := g) (p := p) ξ ξ' e) i' j x) y +
          η_pert (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ')) y) := by
  letI := I.J.ac.manifold
  obtain ⟨B_pert, η_pert, hB_cd, hη_cd, hpert_ord, hpert_glue⟩ :=
    exists_pert_decomp_both hg hp hw_sp hw_eq hdom e hmap hdom_lift hφ_same M₁ b₁ H i' l hl hb₁_φ
  refine ⟨B_pert, η_pert, fullOp_smoothEllipticOn H i' B_pert hB_cd, hη_cd, ?_, ?_⟩
  · -- Ordinary chart identity (identical to `Change.Up.FullLinear.target_deriv_eq_fullOp`)
    intro k p' M f v e_m y hy
    set z := (H.coord i').symm y
    set v₀ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)
    have hξ_cd : ∀ j : Fin H.dim, ContDiffAt ℝ 1 (H.source (M.ξ v) i' j) y := fun j =>
      (source_contDiffOn_cover M H v i' j).contDiffAt ((isOpen_chartDomain H i').mem_nhds hy)
    have hd_dbar := hasDerivAt_normalizedDbar_zero f H i' v hy hξ_cd
    have hd_pert := hpert_ord M f v e_m hy
    have hd_sum := hd_dbar.add hd_pert
    let R : ℝ → I.V := fun t =>
      normalizedDbar I.J a.val.domain.curve.surface a.val.domain.curve.ν (vary f.toCoordinates (t • v)) z v₀ +
      ∑ j : ↥I.B, (FinFam I.data I.B j).pulledForm a.val.domain (vary f.toCoordinates (t • v))
        (f.φ (t • v) j) (a.val.param j + t • M.coeff e_m j) z v₀
    have hR0 : R 0 = 0 := by
      have aux : ∀ u : a.val.domain.curve.C → I.X, u = a.val.u →
          (normalizedDbar I.J a.val.domain.curve.surface a.val.domain.curve.ν u z v₀ +
            ∑ j : ↥I.B, (FinFam I.data I.B j).pulledForm a.val.domain u
              (f.φ ((0 : ℝ) • v) j) (a.val.param j + (0 : ℝ) • M.coeff e_m j) z v₀ : I.V) = 0 := by
        rintro _ rfl
        have hpt := congrFun (congrFun a.val.equation z) v₀
        simp only [GW.residual, ThickeningDatum.pulled, Finset.sum_apply, Pi.add_apply,
          Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk] at hpt
        simp only [zero_smul, add_zero, f.extendsMap.1]
        exact hpt
      exact aux _ (by rw [zero_smul]; exact vary_zero f.toCoordinates)
    have hd_R_frame : HasDerivAt
        (fun t : ℝ => H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i'))
          (f.exp (a.val.u (a.val.domain.curve.ν z)) (M.ξ (t • v) (a.val.domain.curve.ν z))) (R t)))
        ((fullOp H i' B_pert).applySmooth (fun x j => H.source (M.ξ v) i' j x) y +
          η_pert (M.ξ v) (M.coeff e_m) y) 0 := by
      have hrhs : (dbarOp H i').applySmooth (fun x j => H.source (M.ξ v) i' j x) y +
          ((B_pert y).mulVec (fun r => H.source (M.ξ v) i' r y) + η_pert (M.ξ v) (M.coeff e_m) y) =
          (fullOp H i' B_pert).applySmooth (fun x j => H.source (M.ξ v) i' j x) y +
          η_pert (M.ξ v) (M.coeff e_m) y := by
        ext r; simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, fullOp, Pi.add_apply,
          Matrix.add_mulVec]; ring
      rw [hrhs] at hd_sum
      refine hd_sum.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      dsimp only [R, vary]; rw [map_add, map_add]
    have hd_R : HasDerivAt
        (fun t : ℝ => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i'))
          (f.exp (a.val.u (a.val.domain.curve.ν z)) (M.ξ (t • v) (a.val.domain.curve.ν z))) (R t))
        (H.frame.symm ((fullOp H i' B_pert).applySmooth (fun x j => H.source (M.ξ v) i' j x) y +
          η_pert (M.ξ v) (M.coeff e_m) y)) 0 := by
      simpa [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
        H.frame.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_R_frame
    have hd_tr := hasDerivAt_transport_zero f z v (H.center i') hy.2 hR0 hd_R
    have hd_tr_frame : HasDerivAt
        (fun t : ℝ => H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i'))
          (a.val.u (a.val.domain.curve.ν z))
          (f.transport (a.val.u (a.val.domain.curve.ν z)) (M.ξ (t • v) (a.val.domain.curve.ν z)) (R t))))
        ((fullOp H i' B_pert).applySmooth (fun x j => H.source (M.ξ v) i' j x) y +
          η_pert (M.ξ v) (M.coeff e_m) y) 0 := by
      simpa [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
        H.frame.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_tr
    have hd_raw := hasDerivAt_target_raw_cover f H v e_m i' hy
    have hraw_eq : (fun t : ℝ => fun j : Fin H.dim =>
        H.target (raw f.toCoordinates f.φ (t • v, M.coeff.symm a.val.param + t • e_m)) 0 i' j y) =
        (fun t : ℝ => H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i'))
          (a.val.u (a.val.domain.curve.ν z))
          (f.transport (a.val.u (a.val.domain.curve.ν z)) (M.ξ (t • v) (a.val.domain.curve.ν z)) (R t)))) := by
      funext t j; dsimp only [Cover.target, Cover.components, raw, GW.residual, R, z, v₀]; congr 3
      have hcoeff : ∀ j' : ↥I.B, M.coeff (M.coeff.symm a.val.param + t • e_m) j' =
          a.val.param j' + t • M.coeff e_m j' := fun j' => by
        rw [map_add, map_smul, LinearEquiv.apply_symm_apply]; rfl
      simp only [hcoeff, Pi.add_apply, Finset.sum_apply, ThickeningDatum.pulled,
        LinearMap.coe_mk, AddHom.coe_mk]
    rw [hraw_eq] at hd_raw
    exact hd_raw.unique hd_tr_frame
  · -- Gluing ray identity
    intro ξ' hdom_ev y hy
    set z := (H.coord i').symm y
    set z_g := normIso (g := g) (p := p) e z
    set q := (g.D.norm p).ν z_g
    set v₀ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)
    set v_g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z v₀
    let u_t : ℝ → a.val.domain.curve.C → I.X :=
      fun t c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
    let R : ℝ → I.V := fun t =>
      normalizedDbar I.J a.val.domain.curve.surface a.val.domain.curve.ν (u_t t) z v₀ +
      ∑ j : ↥I.B, (FinFam I.data I.B j).pulledForm a.val.domain (u_t t)
        (glueLift (g := g) (w := w) (p := p) ξ ξ' e t j)
        (a.val.param j + t • g.D.S.coeff (w.coeff p ξ') j) z v₀
    have hd_dbar := hasDerivAt_normalizedDbar_glue hg hp hw_sp hdom ξ' e hmap H i' hy
    have hd_pert := hpert_glue ξ' hdom_ev hy
    have hd_sum := hd_dbar.add hd_pert
    have hd_R_frame : HasDerivAt
        (fun t : ℝ => H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i'))
          (u_t t (a.val.domain.curve.ν z)) (R t)))
        ((fullOp H i' B_pert).applySmooth (fun x j => H.source (velDir (g := g) (p := p) ξ ξ' e) i' j x) y +
          η_pert (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ')) y) 0 := by
      have hrhs : (dbarOp H i').applySmooth (fun x j => H.source (velDir (g := g) (p := p) ξ ξ' e) i' j x) y +
          ((B_pert y).mulVec (fun r => H.source (velDir (g := g) (p := p) ξ ξ' e) i' r y) +
            η_pert (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ')) y) =
          (fullOp H i' B_pert).applySmooth (fun x j => H.source (velDir (g := g) (p := p) ξ ξ' e) i' j x) y +
          η_pert (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ')) y := by
        ext r; simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, fullOp, Pi.add_apply,
          Matrix.add_mulVec]; ring
      rw [hrhs] at hd_sum
      refine hd_sum.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      dsimp only [R]; rw [map_add, map_add]
    have hR_eq : ∀ᶠ t : ℝ in 𝓝 0,
        w.form p ((w.f p).F (ξ + t • ξ')) z_g v_g =
        g.tube.pt ((w.tuple p (ξ + t • ξ')).map q) (g.u p q) (R t) := by
      have hreg : q.val ∈ g.D.reg := by
        by_contra hn; exact hy.2 ⟨hy.1, hn⟩
      filter_upwards [hdom_ev] with t hdt
      obtain ⟨hx, hpts_t, hres_t⟩ := hw_eq.1 (ξ + t • ξ') hdt
      rw [hres_t z_g hreg v_g]
      congr 1
      have hlab := (hg.2.2.2.2.2.2 p hp).2.2 (fun k => (w.pts p (ξ + t • ξ') k).val) (fun k => (hpts_t k).1)
      have hpull : g.D.S.lam.pullback (w.tuple p (ξ + t • ξ')).param (g.D.base p)
          (fun k => (w.pts p (ξ + t • ξ') k).val) (fun k => ⟨hx k, (w.pts p (ξ + t • ξ') k).property⟩)
          z_g ((w.tuple p (ξ + t • ξ')).map q) v_g =
          g.D.S.sum (fun k => (w.pts p (ξ + t • ξ') k).val) (w.tuple p (ξ + t • ξ')).param
            (g.D.base p) z_g ((w.tuple p (ξ + t • ξ')).map q) v_g :=
        hlab.2 _ _ _ _ _
      unfold gwResidual
      dsimp only
      erw [hpull]
      congr 1
      · -- `antilinearPart` agrees with `normalizedDbar` via `normIso e`.
        have hu_comp : (fun l => u_t t (a.val.domain.curve.ν l)) =
            (fun l => (w.tuple p (ξ + t • ξ')).map ((g.D.norm p).ν l)) ∘ normIso (g := g) (p := p) e := by
          funext l; dsimp only [Function.comp_apply, u_t]; rw [normIso_ν (g := g) (p := p) e l]
        have hu_pt : (w.tuple p (ξ + t • ξ')).map q = u_t t (a.val.domain.curve.ν z) := by
          dsimp only [u_t, q, z_g]; rw [normIso_ν (g := g) (p := p) e z]
        have hd1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => u_t t (a.val.domain.curve.ν l)) z v₀ =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p (ξ + t • ξ')).map ((g.D.norm p).ν l)) z_g v_g := by
          rw [hu_comp]; exact mfderiv_comp_normIso e _ z v₀
        have hd2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => u_t t (a.val.domain.curve.ν l)) z
              (a.val.domain.curve.surface.j z v₀) =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p (ξ + t • ξ')).map ((g.D.norm p).ν l)) z_g
              ((g.D.norm p).surface.j z_g v_g) := by
          rw [hu_comp]
          exact (mfderiv_comp_normIso e (fun l => (w.tuple p (ξ + t • ξ')).map ((g.D.norm p).ν l)) z
            (a.val.domain.curve.surface.j z v₀)).trans (by rw [mfderiv_normIso_j (g := g) (p := p) e z v₀])
        unfold normalizedDbar curveDbar antilinearPart
        dsimp only [Function.comp_def]
        rw [show (g.D.norm p).ν z_g = q from rfl, hu_pt]
        exact congrArg ((1 / 2 : ℝ) • ·)
          (congrArg₂ (· + ·) hd1.symm
            (congrArg (I.J.ac.endo (u_t t (a.val.domain.curve.ν z))) hd2.symm))
      · -- `Slice.sum` agrees with `∑ j, (FinFam I.data I.B j).pulledForm ...`.
        unfold Slice.sum
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold Slice.term ThickeningDatum.pulledForm
        have hf_comp : (fun l => glueLift (g := g) (w := w) (p := p) ξ ξ' e t j (a.val.domain.curve.ν l)) =
            (fun l => g.D.S.lifting (fun k => (w.pts p (ξ + t • ξ') k).val) j ((g.D.norm p).ν l).val) ∘
              normIso (g := g) (p := p) e := by
          funext l; dsimp only [Function.comp_apply, glueLift]
          rw [normIso_ν (g := g) (p := p) e l]
        have hf_pt : g.D.S.lifting (fun k => (w.pts p (ξ + t • ξ') k).val) j
            ((g.D.S.P.geom.norm (g.D.base p)).ν z_g).val =
            glueLift (g := g) (w := w) (p := p) ξ ξ' e t j (a.val.domain.curve.ν z) := by
          dsimp only [glueLift, z_g]; rw [normIso_ν (g := g) (p := p) e z]
        have hdw : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel I.g (I.n + (FinFam I.data I.B j).r))
            (fun l => g.D.S.lifting (fun k => (w.pts p (ξ + t • ξ') k).val) j
              ((g.D.S.P.geom.norm (g.D.base p)).ν l).val) z_g v_g =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel I.g (I.n + (FinFam I.data I.B j).r))
              (fun l => glueLift (g := g) (w := w) (p := p) ξ ξ' e t j (a.val.domain.curve.ν l)) z v₀ := by
          symm; rw [hf_comp]; exact mfderiv_comp_normIso e _ z v₀
        have hu_pt : (w.tuple p (ξ + t • ξ')).map q = u_t t (a.val.domain.curve.ν z) := by
          dsimp only [u_t, q, z_g]; rw [normIso_ν (g := g) (p := p) e z]
        have hparam : g.D.S.coeff (w.tuple p (ξ + t • ξ')).param j =
            a.val.param j + t • g.D.S.coeff (w.coeff p ξ') j := by
          dsimp only [W.tuple]
          rw [map_add (w.coeff p), map_smul (w.coeff p), ← add_assoc,
            map_add g.D.S.coeff, map_smul g.D.S.coeff, Pi.add_apply, Pi.smul_apply, hcoeff_same]
        have hdite_eq :
            ∀ (p₁ p₂ : (FinFam I.data I.B j).C)
              (v₁ : TangentSpace 𝓘(ℝ, DM.TotalModel I.g (I.n + (FinFam I.data I.B j).r)) p₁)
              (v₂ : TangentSpace 𝓘(ℝ, DM.TotalModel I.g (I.n + (FinFam I.data I.B j).r)) p₂)
              (u₁ u₂ : I.X) (e₁ e₂ : (FinFam I.data I.B j).E)
              (d₁ : Decidable (p₁ ∈ (FinFam I.data I.B j).family.regular ∧ v₁ ∈ (FinFam I.data I.B j).family.vertical p₁))
              (d₂ : Decidable (p₂ ∈ (FinFam I.data I.B j).family.regular ∧ v₂ ∈ (FinFam I.data I.B j).family.vertical p₂)),
              p₁ = p₂ → HEq v₁ v₂ → u₁ = u₂ → e₁ = e₂ →
              (@dite _ _ d₁
                (fun h => (FinFam I.data I.B j).lam e₁ ((FinFam I.data I.B j).family.atRegular p₁ h.1) u₁ ⟨v₁, h.2⟩)
                (fun _ => 0)) =
              (@dite _ _ d₂
                (fun hc => (FinFam I.data I.B j).lam e₂ ((FinFam I.data I.B j).family.atRegular p₂ hc.1) u₂ ⟨v₂, hc.2⟩)
                (fun _ => 0)) := by
          rintro p₁ _ v₁ _ u₁ _ e₁ _ d₁ d₂ rfl hv rfl rfl
          cases hv; cases Subsingleton.elim d₁ d₂; rfl
        exact hdite_eq _ _ _ _ _ _ _ _ _ _ hf_pt (heq_of_eq hdw) hu_pt hparam
    have hd_tr := hasDerivAt_transport_glue hg hp hw_sp hdom hF0 hF_diff ξ' e hmap H i' hy hR_eq hdom_ev
    exact hd_tr.unique hd_R_frame

end PertId

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
