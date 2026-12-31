import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedDbarAux

/-!
Pointwise linearization of `rawDbar` at `t = 0` in chart coordinates `M.H.coord i`:
computes `HasDerivAt (fun s => M.H.target (rawDbar c (s • u)) l i j y) ... 0` on
`coverFitSet M.H i`, showing that the principal symbol is
`(1/2) (∂_l w_j + ∑ m, jDomChart M i l y m * ∑ j', jMat M i y j j' * ∂_m w_{j'})`
plus the smooth zero-order term `∑ j', dbarLinA M c i l j j' y * w_{j'}`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

section LinearizedDbar

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

set_option maxHeartbeats 600000 in
/-- Pointwise linearization of `rawDbar` along `s ↦ s • u` at `s = 0`. -/
theorem hasDerivAt_rawDbar {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M)
    (i : Fin M.H.count) (u : M.U) (l : Fin 2) (j : Fin M.H.dim)
    {y : PlaneCoord} (hy : y ∈ coverFitSet M.H i) :
    HasDerivAt (fun s : ℝ => M.H.target (rawDbar c (s • u)) l i j y)
      ((1 / 2 : ℝ) * (fderiv ℝ (M.H.source (M.ξ u) i j) y (planeDir l) +
        ∑ m : Fin 2, jDomChart M i l y m *
          ∑ j' : Fin M.H.dim, jMat M i y j j' *
            fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m)) +
      ∑ j' : Fin M.H.dim, dbarLinA M c i l j j' y * M.H.source (M.ξ u) i j' y) 0 := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set w : PlaneCoord → (Fin M.H.dim → ℝ) := fun y' j' => M.H.source (M.ξ u) i j' y'
  set z := (M.H.coord i).symm y
  set x := a.u (a.domain.curve.ν z)
  let γ : ℝ → PlaneCoord × (Fin M.H.dim → ℝ) := fun s => (y, s • w y)
  have hγ0 : γ 0 = (y, 0) := by simp [γ]
  have hpath : HasDerivAt γ (0, w y) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => y) 0 0 := hasDerivAt_const 0 y
    have h2 : HasDerivAt (fun s : ℝ => s • w y) (w y) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (w y)
    exact h1.prod h2
  -- Smoothness of `s ↦ linT0 M c i m (γ s)` and continuity of `linT1` at `s = 0`
  have hT0_deriv : ∀ m : Fin 2, HasDerivAt (fun s : ℝ => linT0 M c i m (γ s))
      (∑ j' : Fin M.H.dim, w y j' • fderiv ℝ (linT0 M c i m) (y, 0) (0, Pi.single j' 1)) 0 := by
    intro m
    have hfd0 : HasFDerivAt (linT0 M c i m) (fderiv ℝ (linT0 M c i m) (y, 0)) (γ 0) := by
      rw [hγ0]
      exact ((contDiffAt_linT0_zero M c i m hy).differentiableAt (by simp)).hasFDerivAt
    have hd : HasDerivAt (linT0 M c i m ∘ γ) (fderiv ℝ (linT0 M c i m) (y, 0) (0, w y)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd0 hpath
    convert hd using 1
    have hdec : ((0 : PlaneCoord), w y) =
        ∑ j' : Fin M.H.dim, w y j' • ((0 : PlaneCoord), (Pi.single j' 1 : Fin M.H.dim → ℝ)) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdec]
    simp only [map_sum, map_smul]
  have hT1_deriv : ∀ m : Fin 2, HasDerivAt
      (fun s : ℝ => ∑ j' : Fin M.H.dim, (s * fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m)) •
        linT1 M c i j' (γ s))
      (∑ j' : Fin M.H.dim, fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m) •
        M.H.frame.symm (Pi.single j' 1)) 0 := by
    intro m
    refine HasDerivAt.sum fun j' _ => ?_
    have hc1 : ContinuousAt (linT1 M c i j') (γ 0) := by
      rw [hγ0]; exact (contDiffAt_linT1_zero M c i j' hy).continuousAt
    have hc : ContinuousAt (fun s : ℝ => linT1 M c i j' (γ s)) 0 :=
      hc1.comp hpath.continuousAt
    have hsm : HasDerivAt (fun s : ℝ => (s * fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m)) •
        linT1 M c i j' (γ s))
        (fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m) • linT1 M c i j' (y, 0)) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [zero_mul, zero_smul, sub_zero, smul_smul, zero_add]
      have hev : (fun t : ℝ => (t⁻¹ * (t * fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m))) •
          linT1 M c i j' (γ t)) =ᶠ[𝓝[≠] 0]
          fun t : ℝ => fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m) • linT1 M c i j' (γ t) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
      refine (Tendsto.congr' hev.symm ?_)
      have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa only [hγ0] using (continuous_const_smul _).continuousAt.tendsto.comp h0
    rwa [linT1_zero M c i j' hy] at hsm
  -- Assemble the `HasDerivAt` of the local RHS expression
  let rhs : ℝ → ℝ := fun s =>
    (1 / 2 : ℝ) * (M.H.frame (linT0 M c i l (γ s) +
        ∑ j' : Fin M.H.dim, (s * fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir l)) •
          linT1 M c i j' (γ s)) j +
      ∑ m : Fin 2, jDomChart M i l y m *
        M.H.frame (jEndoChart M i y (linT0 M c i m (γ s) +
          ∑ j' : Fin M.H.dim, (s * fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m)) •
            linT1 M c i j' (γ s))) j)
  have hrhs_deriv : HasDerivAt rhs
      ((1 / 2 : ℝ) * (fderiv ℝ (M.H.source (M.ξ u) i j) y (planeDir l) +
        ∑ m : Fin 2, jDomChart M i l y m *
          ∑ j' : Fin M.H.dim, jMat M i y j j' *
            fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m)) +
      ∑ j' : Fin M.H.dim, dbarLinA M c i l j j' y * M.H.source (M.ξ u) i j' y) 0 := by
    let φj : V →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) j).comp
      (M.H.frame : V →L[ℝ] (Fin M.H.dim → ℝ))
    let jCLM : V →L[ℝ] V :=
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x).comp
        ((J.ac.endo x).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm ((chartAt V (M.H.center i)) x)))
    have h1 := (φj.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hT0_deriv l).add (hT1_deriv l)))
    have h2 : HasDerivAt (fun s => ∑ m : Fin 2, jDomChart M i l y m *
        φj (jCLM (linT0 M c i m (γ s) +
          ∑ j' : Fin M.H.dim, (s * fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m)) •
            linT1 M c i j' (γ s))))
        (∑ m : Fin 2, jDomChart M i l y m *
          φj (jCLM ((∑ j' : Fin M.H.dim, w y j' • fderiv ℝ (linT0 M c i m) (y, 0) (0, Pi.single j' 1)) +
            ∑ j' : Fin M.H.dim, fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m) •
              M.H.frame.symm (Pi.single j' 1)))) 0 :=
      HasDerivAt.sum fun m _ =>
        ((φj.comp jCLM).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hT0_deriv m).add (hT1_deriv m))).const_mul _
    have htot := (h1.add h2).const_mul (1 / 2 : ℝ)
    convert htot using 1
    have hjCLM : ∀ v : V, jCLM v = jEndoChart M i y v := fun _ => rfl
    simp only [φj, hjCLM, jEndoChart, jMat, dbarLinA, w, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, map_add, map_sum, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, Pi.single_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hswap : (∑ x_1 : Fin M.H.dim, ∑ x_2 : Fin 2, (1 / 2 : ℝ) * (jDomChart M i l y x_2 * M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x (J.ac.endo x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm ((chartAt V (M.H.center i)) x) (fderiv ℝ (linT0 M c i x_2) (y, 0) (0, Pi.single x_1 1))))) j) * M.H.source (M.ξ u) i x_1 y) =
      ∑ x_2 : Fin 2, ∑ x_1 : Fin M.H.dim, (1 / 2 : ℝ) * (jDomChart M i l y x_2 * (M.H.source (M.ξ u) i x_1 y * M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x (J.ac.endo x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm ((chartAt V (M.H.center i)) x) (fderiv ℝ (linT0 M c i x_2) (y, 0) (0, Pi.single x_1 1))))) j)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h1eq : (∑ x_1 : Fin M.H.dim, (1 / 2 : ℝ) * M.H.frame (fderiv ℝ (linT0 M c i l) (y, 0) (0, Pi.single x_1 1)) j * M.H.source (M.ξ u) i x_1 y) =
      ∑ x_1 : Fin M.H.dim, (1 / 2 : ℝ) * (M.H.source (M.ξ u) i x_1 y * M.H.frame (fderiv ℝ (linT0 M c i l) (y, 0) (0, Pi.single x_1 1)) j) := Finset.sum_congr rfl fun _ _ => by ring
    have h2eq : (∑ x_2 : Fin 2, ∑ x_1 : Fin M.H.dim, (1 / 2 : ℝ) * (jDomChart M i l y x_2 * (M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x (J.ac.endo x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm ((chartAt V (M.H.center i)) x) (M.H.frame.symm (Pi.single x_1 1))))) j * fderiv ℝ (M.H.source (M.ξ u) i x_1) y (planeDir x_2)))) =
      ∑ x_2 : Fin 2, ∑ x_1 : Fin M.H.dim, (1 / 2 : ℝ) * (jDomChart M i l y x_2 * (fderiv ℝ (M.H.source (M.ξ u) i x_1) y (planeDir x_2) * M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x (J.ac.endo x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm ((chartAt V (M.H.center i)) x) (M.H.frame.symm (Pi.single x_1 1))))) j)) := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, ContinuousLinearMap.coe_comp', Function.comp_apply]
    dsimp only [x, z] at hswap h2eq ⊢; rw [← h1eq, ← h2eq, ← hswap]; ring
  refine hrhs_deriv.congr_of_eventuallyEq ?_
  have hs_rad : ∀ᶠ s : ℝ in 𝓝 0, s • u ∈ c.radius :=
    ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds (by simpa only [id_eq, zero_smul] using c.isOpen.mem_nhds c.zero_mem))
  have hs_ch : ∀ᶠ s : ℝ in 𝓝 0, c.exp (Coords.liftPoint M i (γ s)).1 (Coords.liftPoint M i (γ s)).2 ∈ (chartAt V (M.H.center i)).source := by
    have hl_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V).tangent ∞ (Coords.liftPoint M i) (y, 0) :=
      (contMDiffOn_liftPoint_fitSet M i).contMDiffAt (((isOpen_coverFitSet M.H i).prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)
    have hl0 : Coords.liftPoint M i (y, 0) = ⟨x, 0⟩ := liftPoint_zero_fitSet M i hy
    have hexp_c : ContinuousAt (fun q => c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2) (γ 0) := by
      rw [hγ0]; exact ((by rw [hl0]; exact c.smooth x : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞ (fun r : TangentBundle 𝓘(ℝ, V) X => c.exp r.1 r.2) (Coords.liftPoint M i (y, 0))).comp (y, 0) hl_at).continuousAt
    have h0 : c.exp (Coords.liftPoint M i (γ 0)).1 (Coords.liftPoint M i (γ 0)).2 = x := by rw [hγ0, hl0]; exact c.based x
    exact (hexp_c.comp hpath.continuousAt).preimage_mem_nhds (by change (chartAt V (M.H.center i)).source ∈ 𝓝 (c.exp (Coords.liftPoint M i (γ 0)).1 (Coords.liftPoint M i (γ 0)).2); rw [h0]; exact (chartAt V (M.H.center i)).open_source.mem_nhds hy.2)
  have hdiff_exp : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ (HighOrder.Dbar.expChart M c i) (γ s) := by
    have hcd1 : ContDiffAt ℝ 1 (HighOrder.Dbar.expChart M c i) (γ 0) := by
      rw [hγ0]; exact (contDiffAt_expChart_zero M c i hy).of_le (by simp)
    have hev_cd : ∀ᶠ q in 𝓝 (γ 0), ContDiffAt ℝ 1 (HighOrder.Dbar.expChart M c i) q :=
      hcd1.eventually (by simp)
    filter_upwards [hpath.continuousAt.tendsto.eventually hev_cd] with s hs
    exact hs.differentiableAt le_rfl
  filter_upwards [hs_rad, hs_ch, hdiff_exp] with s hs_r hs_c hs_d
  have hws : ∀ y' j', M.H.source (M.ξ (s • u)) i j' y' = s * w y' j' := fun y' j' => by
    simp only [Cover.source, Cover.components, _root_.map_smul, Pi.smul_apply, smul_eq_mul, w]
  have hlift_s : Coords.liftPoint M i (γ s) = ⟨x, M.ξ (s • u) (a.domain.curve.ν z)⟩ := by
    have h1 := liftPoint_eq_fitSet M i (fun z' => M.ξ (s • u) (a.domain.curve.ν z')) hy
    convert h1 using 2
    exact Prod.ext rfl (funext fun j' => (hws y j').symm)
  have hchain : ∀ m : Fin 2,
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x
        (c.transport x (M.ξ (s • u) (a.domain.curve.ν z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c (s • u) ∘ a.domain.curve.ν) z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m)))) =
      linT0 M c i m (γ s) +
        ∑ j' : Fin M.H.dim, (s * fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m)) •
          linT1 M c i j' (γ s) := by
    intro m
    have hmd_u : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c (s • u) ∘ a.domain.curve.ν) z :=
      (c.continuousRep (s • u) hs_r z).mdifferentiableAt (by simp)
    have hmd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y :=
      ((M.H.inv i).mdifferentiableOn (mod_cast le_top) y hy.1).mdifferentiableAt
        ((M.H.coord i).open_target.mem_nhds hy.1)
    have hw_diff : DifferentiableAt ℝ (fun y' => s • w y') y :=
      differentiableAt_pi.2 fun j' =>
        ((contDiffOn_source_fitSet M u i j').contDiffAt
          ((isOpen_coverFitSet M.H i).mem_nhds hy)).differentiableAt le_rfl |>.const_smul s
    have hcomp_diff : DifferentiableAt ℝ (fun y' => HighOrder.Dbar.expChart M c i (y', s • w y')) y :=
      DifferentiableAt.comp (f := fun y' => (y', s • w y')) (g := HighOrder.Dbar.expChart M c i)
        y hs_d (differentiableAt_id.prod hw_diff)
    have hev_u : ((chartAt V (M.H.center i)).symm ∘ fun y' => HighOrder.Dbar.expChart M c i (y', s • w y')) =ᶠ[𝓝 y]
        ((vary c (s • u) ∘ a.domain.curve.ν) ∘ (M.H.coord i).symm) := by
      have hmem_y : ∀ᶠ y' in 𝓝 y, y' ∈ coverFitSet M.H i ∧
          c.exp (Coords.liftPoint M i (y', s • w y')).1 (Coords.liftPoint M i (y', s • w y')).2 ∈
            (chartAt V (M.H.center i)).source := by
        have h1 : ∀ᶠ y' in 𝓝 y, y' ∈ coverFitSet M.H i := (isOpen_coverFitSet M.H i).mem_nhds hy
        have h2 : ContinuousAt (fun y' => vary c (s • u) (a.domain.curve.ν ((M.H.coord i).symm y'))) y :=
          hmd_u.continuousAt.comp hmd_inv.continuousAt
        have h3 : ∀ᶠ y' in 𝓝 y, vary c (s • u) (a.domain.curve.ν ((M.H.coord i).symm y')) ∈
            (chartAt V (M.H.center i)).source :=
          h2.preimage_mem_nhds ((chartAt V (M.H.center i)).open_source.mem_nhds
            (by change c.exp x (M.ξ (s • u) (a.domain.curve.ν z)) ∈ (chartAt V (M.H.center i)).source
                have := hs_c; rw [hlift_s] at this; exact this))
        filter_upwards [h1, h3] with y' hy' hvy'
        have hl' : Coords.liftPoint M i (y', s • w y') =
            ⟨a.u (a.domain.curve.ν ((M.H.coord i).symm y')), M.ξ (s • u) (a.domain.curve.ν ((M.H.coord i).symm y'))⟩ := by
          have := liftPoint_eq_fitSet M i (fun z' => M.ξ (s • u) (a.domain.curve.ν z')) hy'
          convert this using 2; exact Prod.ext rfl (funext fun j' => (hws y' j').symm)
        exact ⟨hy', by rw [hl']; exact hvy'⟩
      filter_upwards [hmem_y] with y' ⟨hy', hc'⟩
      have hl' : Coords.liftPoint M i (y', s • w y') =
          ⟨a.u (a.domain.curve.ν ((M.H.coord i).symm y')), M.ξ (s • u) (a.domain.curve.ν ((M.H.coord i).symm y'))⟩ := by
        have := liftPoint_eq_fitSet M i (fun z' => M.ξ (s • u) (a.domain.curve.ν z')) hy'
        convert this using 2; exact Prod.ext rfl (funext fun j' => (hws y' j').symm)
      dsimp only [Function.comp_apply, HighOrder.Dbar.expChart, vary]
      rw [(chartAt V (M.H.center i)).left_inv hc', hl']
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        (HighOrder.Dbar.expChart M c i (γ s)) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).2 _
        ((chartAt V (M.H.center i)).map_source hs_c)).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_target.mem_nhds ((chartAt V (M.H.center i)).map_source hs_c))
    have hdu : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c (s • u) ∘ a.domain.curve.ν) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m)) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm (HighOrder.Dbar.expChart M c i (γ s))
          (fderiv ℝ (fun y' => HighOrder.Dbar.expChart M c i (y', s • w y')) y (planeDir m)) := by
      have hmc := mfderiv_comp y (g := vary c (s • u) ∘ a.domain.curve.ν) (f := (M.H.coord i).symm)
        hmd_u hmd_inv
      change ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c (s • u) ∘ a.domain.curve.ν) ((M.H.coord i).symm y)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y)) (planeDir m) = _
      rw [← hmc, ← hev_u.mfderiv_eq,
        mfderiv_comp y hmd_symm hcomp_diff.mdifferentiableAt, mfderiv_eq_fderiv]; rfl
    have hfd : fderiv ℝ (fun y' => HighOrder.Dbar.expChart M c i (y', s • w y')) y (planeDir m) =
        linDy M c i m (γ s) +
          ∑ j' : Fin M.H.dim, (s * fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m)) •
            linDw M c i j' (γ s) := by
      have h1 := (hs_d.hasFDerivAt.comp y ((hasFDerivAt_id y).prod hw_diff.hasFDerivAt)).fderiv
      change fderiv ℝ (HighOrder.Dbar.expChart M c i ∘ fun x => (id x, s • w x)) y (planeDir m) = _
      rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
      have hvec : (planeDir m, fderiv ℝ (fun y' => s • w y') y (planeDir m)) =
          (planeDir m, 0) + ∑ j' : Fin M.H.dim,
            (s * fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m)) •
              ((0 : PlaneCoord), (Pi.single j' 1 : Fin M.H.dim → ℝ)) := by
        ext
        · simp [Prod.fst_sum]
        · rename_i j'
          have hdj : DifferentiableAt ℝ (M.H.source (M.ξ u) i j') y :=
            ((contDiffOn_source_fitSet M u i j').contDiffAt
              ((isOpen_coverFitSet M.H i).mem_nhds hy)).differentiableAt le_rfl
          have hcomp_j : fderiv ℝ (fun y' => s • w y') y (planeDir m) j' =
              s * fderiv ℝ (M.H.source (M.ξ u) i j') y (planeDir m) := by
            have hc := ((ContinuousLinearMap.proj (R := ℝ) j').hasFDerivAt.comp y hw_diff.hasFDerivAt).fderiv
            have heq : (⇑(ContinuousLinearMap.proj (R := ℝ) j') ∘ fun y' => s • w y') =
                fun y' => s • M.H.source (M.ξ u) i j' y' := rfl
            change (ContinuousLinearMap.proj (R := ℝ) j') (fderiv ℝ (fun y' => s • w y') y (planeDir m)) = _
            rw [← ContinuousLinearMap.comp_apply, ← hc, heq, fderiv_const_smul hdj]; rfl
          simp [hcomp_j, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hvec, map_add, map_sum]; simp only [map_smul]; rfl
    rw [hdu, hfd, map_add, map_sum, map_add, map_sum, map_add, map_sum]
    simp only [map_smul, linT0, linT1, transChart, HighOrder.Dbar.expChart]
    generalize hq : Coords.liftPoint M i (γ s) = q
    rw [hlift_s] at hq; subst hq; rfl
  -- Evaluate `M.H.target (rawDbar c (s • u)) l i j y`
  have hjdom : a.domain.curve.surface.j z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l)) =
      ∑ m : Fin 2, jDomChart M i l y m •
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir m) := by
    have hmd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y :=
      ((M.H.inv i).mdifferentiableOn (mod_cast le_top) y hy.1).mdifferentiableAt
        ((M.H.coord i).open_target.mem_nhds hy.1)
    have hmd_i : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i) z :=
      ((M.H.smooth i).mdifferentiableOn (mod_cast le_top) z ((M.H.coord i).map_target hy.1)).mdifferentiableAt
        ((M.H.coord i).open_source.mem_nhds ((M.H.coord i).map_target hy.1))
    have hinv_z : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i) z) = ContinuousLinearMap.id ℝ _ := by
      have hcomp := mfderiv_comp z (by rwa [(M.H.coord i).right_inv hy.1]) hmd_i
      rw [(M.H.coord i).right_inv hy.1] at hcomp
      have hev : ((M.H.coord i).symm ∘ M.H.coord i) =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem ((M.H.coord i).open_source.mem_nhds ((M.H.coord i).map_target hy.1))
          fun z' hz' => (M.H.coord i).left_inv hz'
      rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
    have hid : a.domain.curve.surface.j z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l)) =
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (jDomChart M i l y) :=
      (DFunLike.congr_fun hinv_z _).symm
    have hdec : jDomChart M i l y = ∑ m : Fin 2, jDomChart M i l y m • planeDir m := by
      ext k'; fin_cases k' <;> simp [Fin.sum_univ_two, planeDir]
    conv_lhs => rw [hid, hdec, map_sum]
    simp only [map_smul]
  have htr_J : ∀ v : TangentSpace 𝓘(ℝ, V) (vary c (s • u) (a.domain.curve.ν z)),
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x
        (c.transport x (M.ξ (s • u) (a.domain.curve.ν z))
          (J.ac.endo (vary c (s • u) (a.domain.curve.ν z)) v)) =
      jEndoChart M i y (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x
        (c.transport x (M.ξ (s • u) (a.domain.curve.ν z)) v)) := by
    intro v
    dsimp only [vary]
    rw [c.complexLinear]
    unfold jEndoChart
    dsimp only
    have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).1 x hy.2).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_source.mem_nhds hy.2)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).2 _
        ((chartAt V (M.H.center i)).map_source hy.2)).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_target.mem_nhds ((chartAt V (M.H.center i)).map_source hy.2))
    have hinv_l : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
          ((chartAt V (M.H.center i)) x)).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x) = ContinuousLinearMap.id ℝ _ := by
      have hcomp := mfderiv_comp x hmd2 hmd1
      have hev : ((chartAt V (M.H.center i)).symm ∘ chartAt V (M.H.center i)) =ᶠ[𝓝 x] id :=
        Filter.eventually_of_mem ((chartAt V (M.H.center i)).open_source.mem_nhds hy.2) fun w' hw' =>
          (chartAt V (M.H.center i)).left_inv hw'
      rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
    congr 2; exact (DFunLike.congr_fun hinv_l _).symm
  unfold Cover.target Cover.components rawDbar normalizedDbar curveDbar AN.antilinearPart
  dsimp only [rhs]
  dsimp only [x, z] at hchain htr_J
  rw [hjdom]
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, ContinuousLinearEquiv.coe_coe]
  congr 1; congr 1
  · rw [hchain l, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  · refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    exact congrArg (fun v => M.H.frame v j)
      ((htr_J _).trans (congrArg (jEndoChart M i y) (hchain m)))

end LinearizedDbar

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
