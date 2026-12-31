import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetEstimate

/-! Local reconstruction of `Ω^{0,1} ⊗ u^*TX` sections and `(J, j)`-antilinear projection. -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
set_option maxHeartbeats 800000

open Set Filter Topology
open scoped Manifold ContDiff BigOperators Classical
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Reconstruct a pointwise `ℝ`-linear section supported in chart `i` from its `H.core i`
components `g l j`. -/
def reconstructSection {a : ThickenedMap J β α} (H : Cover a) (i : Fin H.count)
    (g : Fin 2 → Fin H.dim → PlaneCoord → ℝ) : NormalizedSections J a.domain a.u :=
  fun z v =>
    if z ∈ (H.coord i).source ∧ H.coord i z ∈ H.core i then
      let y := H.coord i z
      let w : PlaneCoord := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z v
      ∑ l : Fin 2, (w l) •
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
          (chartAt V (H.center i) (a.u (a.domain.curve.ν z)))
          (H.frame.symm (fun j => g l j y))
    else 0

theorem reconstructSection_linear {a : ThickenedMap J β α} (H : Cover a) (i : Fin H.count)
    (g : Fin 2 → Fin H.dim → PlaneCoord → ℝ) (z : a.domain.curve.N) :
    ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
      reconstructSection H i g z = ⇑L := by
  by_cases hz : z ∈ (H.coord i).source ∧ H.coord i z ∈ H.core i
  · let y := H.coord i z
    refine ⟨{
      toFun := fun v =>
        ∑ l : Fin 2, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z v l) •
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
            (chartAt V (H.center i) (a.u (a.domain.curve.ν z)))
            (H.frame.symm (fun j => g l j y))
      map_add' := fun v₁ v₂ => by
        simp only [map_add]
        exact (Finset.sum_congr rfl fun l _ => add_smul _ _ _).trans Finset.sum_add_distrib
      map_smul' := fun c v => by
        simp only [_root_.map_smul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ => mul_smul _ _ _
    }, ?_⟩
    funext v; simp [reconstructSection, hz, y]
  · refine ⟨0, ?_⟩
    funext v; simp [reconstructSection, hz]

theorem reconstructSection_supp {a : ThickenedMap J β α} (H : Cover a) (i : Fin H.count)
    {K' : Set PlaneCoord} (_hK'c : K' ⊆ H.core i)
    {g : Fin 2 → Fin H.dim → PlaneCoord → ℝ} (hg : ∀ l j, ∀ y ∉ K', g l j y = 0)
    {z : a.domain.curve.N} (hz : z ∉ (H.coord i).symm '' K') (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    reconstructSection H i g z v = 0 := by
  dsimp only [reconstructSection]
  split_ifs with h
  · have hy : H.coord i z ∉ K' := fun hmem =>
      hz ⟨H.coord i z, hmem, (H.coord i).left_inv h.1⟩
    refine Finset.sum_eq_zero fun l _ => ?_
    have h0 : (fun j => g l j (H.coord i z)) = 0 := funext fun j => hg l j _ hy
    rw [h0, map_zero, map_zero, smul_zero]
  · rfl

theorem target_reconstructSection {a : ThickenedMap J β α} (H : Cover a) (i : Fin H.count)
    (g : Fin 2 → Fin H.dim → PlaneCoord → ℝ) {y : PlaneCoord} (hy : y ∈ H.core i)
    (l : Fin 2) (j : Fin H.dim) :
    H.target (reconstructSection H i g) l i j y = g l j y := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure hy)
  set z := (H.coord i).symm y; have hz_src : z ∈ (H.coord i).source := (H.coord i).map_target hy_tgt
  have hzy : H.coord i z = y := (H.coord i).right_inv hy_tgt
  have hfit : a.u (a.domain.curve.ν z) ∈ (chartAt V (H.center i)).source := H.fits i y (subset_closure hy)
  have hw : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l)) = planeDir l := by
    have hmd1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y :=
      ((H.inv i).mdifferentiableOn (by exact_mod_cast le_top) y hy_tgt).mdifferentiableAt
        ((H.coord i).open_target.mem_nhds hy_tgt)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z :=
      ((H.smooth i).mdifferentiableOn (by exact_mod_cast le_top) z hz_src).mdifferentiableAt
        ((H.coord i).open_source.mem_nhds hz_src)
    have hev : ((H.coord i) ∘ (H.coord i).symm) =ᶠ[𝓝 y] id :=
      Filter.eventually_of_mem ((H.coord i).open_target.mem_nhds hy_tgt) fun _ hu => (H.coord i).right_inv hu
    exact congrArg (fun L => L (planeDir l)) ((mfderiv_comp y hmd2 hmd1).symm.trans (hev.mfderiv_eq.trans mfderiv_id))
  have hchart : ∀ u : V, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
        (chartAt V (H.center i) (a.u (a.domain.curve.ν z))) u) = u := by
    intro u; set q := chartAt V (H.center i) (a.u (a.domain.curve.ν z))
    have hq_tgt : q ∈ (chartAt V (H.center i)).target := (chartAt V (H.center i)).map_source hfit
    have hleft : (chartAt V (H.center i)).symm q = a.u (a.domain.curve.ν z) := (chartAt V (H.center i)).left_inv hfit
    have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm q :=
      ((contMDiffOn_chart_symm (n := ∞) (H := V) (x := H.center i)).mdifferentiableOn
        (by exact_mod_cast le_top) q hq_tgt).mdifferentiableAt ((chartAt V (H.center i)).open_target.mem_nhds hq_tgt)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) ((chartAt V (H.center i)).symm q) := by
      rw [hleft]; exact ((contMDiffOn_chart (n := ∞) (H := V) (x := H.center i)).mdifferentiableOn
        (by exact_mod_cast le_top) _ hfit).mdifferentiableAt ((chartAt V (H.center i)).open_source.mem_nhds hfit)
    have hev : ((chartAt V (H.center i)) ∘ (chartAt V (H.center i)).symm) =ᶠ[𝓝 q] id :=
      Filter.eventually_of_mem ((chartAt V (H.center i)).open_target.mem_nhds hq_tgt) fun _ hr =>
        (chartAt V (H.center i)).right_inv hr
    have hval := congrArg (fun L => L u) ((mfderiv_comp q hmd2 hmd1).symm.trans (hev.mfderiv_eq.trans mfderiv_id))
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) ((chartAt V (H.center i)).symm q)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm q u) = u at hval
    rwa [hleft] at hval
  unfold Cover.target Cover.components reconstructSection; dsimp only
  rw [if_pos ⟨hz_src, hzy.symm ▸ hy⟩, show (H.coord i).symm y = z from rfl, hzy]
  have hsum : (∑ l₁ : Fin 2,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l)) l₁) •
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
        (chartAt V (H.center i) (a.u (a.domain.curve.ν z))) (H.frame.symm (fun j => g l₁ j y))) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
        (chartAt V (H.center i) (a.u (a.domain.curve.ν z))) (H.frame.symm (fun j => g l j y)) := by
    calc _ = ∑ l₁ : Fin 2, (planeDir l l₁) • mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
            (chartAt V (H.center i) (a.u (a.domain.curve.ν z))) (H.frame.symm (fun j => g l₁ j y)) :=
          Finset.sum_congr rfl fun l₁ _ => congrArg (· • _) (congrArg (fun x : PlaneCoord => x l₁) hw)
      _ = _ := by simp only [planeDir, EuclideanSpace.single_apply, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (congrArg (fun v => H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
    (a.u (a.domain.curve.ν z)) v) j) hsum).trans (by rw [hchart, H.frame.apply_symm_apply])

/-- Projection of a pointwise `ℝ`-linear section onto `(J, j)`-antilinear forms. -/
def antiProj {a : ThickenedMap J β α} (s : NormalizedSections J a.domain a.u) :
    NormalizedSections J a.domain a.u :=
  fun z v => (1 / 2 : ℝ) •
    (s z v + J.ac.endo (a.u (a.domain.curve.ν z)) (s z (a.domain.curve.surface.j z v)))

theorem antiProj_form {a : ThickenedMap J β α} {s : NormalizedSections J a.domain a.u}
    (hs_lin : ∀ z, ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
      s z = ⇑L) :
    Form a (antiProj s) := by
  intro z
  obtain ⟨L, hL⟩ := hs_lin z
  have hj_lin : ∀ v₁ v₂ : ℂ, a.domain.curve.surface.j z (v₁ + v₂) =
      a.domain.curve.surface.j z v₁ + a.domain.curve.surface.j z v₂ := fun v₁ v₂ => by
    change Complex.I * (v₁ + v₂) = Complex.I * v₁ + Complex.I * v₂; ring
  have hj_smul : ∀ (c : ℝ) (v : ℂ), a.domain.curve.surface.j z (c • v) =
      c • a.domain.curve.surface.j z v := fun c v => by
    change Complex.I * ((c : ℂ) * v) = (c : ℂ) * (Complex.I * v); ring
  have hj_sq : ∀ v : ℂ, a.domain.curve.surface.j z (a.domain.curve.surface.j z v) = -v := fun v => by
    change Complex.I * (Complex.I * v) = -v
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  constructor
  · refine ⟨{
      toFun := antiProj s z
      map_add' := fun v₁ v₂ => by
        simp only [antiProj, hL, hj_lin, map_add, smul_add]; abel
      map_smul' := fun c v => by
        simp only [antiProj, hL, hj_smul, _root_.map_smul, RingHom.id_apply]; module
    }, rfl⟩
  · intro v
    dsimp only [antiProj]
    rw [hL, hj_sq, map_neg, map_neg, _root_.map_smul, map_add, J.ac.sq]; module

theorem antiProj_eq_self {a : ThickenedMap J β α} {s : NormalizedSections J a.domain a.u}
    (hs : Form a s) : antiProj s = s := by
  funext z v; simp only [antiProj, (hs z).2 v, map_neg, J.ac.sq, neg_neg]; module

theorem antiProj_supp {a : ThickenedMap J β α} {s : NormalizedSections J a.domain a.u}
    {z : a.domain.curve.N} (hz : ∀ v, s z v = 0) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    antiProj s z v = 0 := by simp only [antiProj, hz, map_zero, add_zero, smul_zero]

/-- Smooth chart matrix representing `antiProj` in chart `i` of `H`. -/
def antiProjMatrix {a : ThickenedMap J β α} (H : Cover a) (i : Fin H.count)
    (y : PlaneCoord) : Matrix (Fin 2 × Fin H.dim) (Fin 2 × Fin H.dim) ℝ :=
  fun p q =>
    (1 / 2 : ℝ) *
      ((if p = q then (1 : ℝ) else 0) +
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) ((H.coord i).symm y)
          (a.domain.curve.surface.j ((H.coord i).symm y)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir p.1))) : PlaneCoord) q.1) *
        (H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
          ((chartAt V (H.center i)).symm
            (chartAt V (H.center i) (a.u (a.domain.curve.ν ((H.coord i).symm y)))))
          (J.ac.endo ((chartAt V (H.center i)).symm
            (chartAt V (H.center i) (a.u (a.domain.curve.ν ((H.coord i).symm y)))))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
              (chartAt V (H.center i) (a.u (a.domain.curve.ν ((H.coord i).symm y))))
              (H.frame.symm (Pi.single q.2 1))))) p.2))

theorem antiProjMatrix_contDiffOn {a : ThickenedMap J β α} (H : Cover a) (i : Fin H.count)
    (p q : Fin 2 × Fin H.dim) :
    ContDiffOn ℝ ∞ (fun y => antiProjMatrix H i y p q)
      ((H.coord i).target ∩
        (fun y => a.u (a.domain.curve.ν ((H.coord i).symm y))) ⁻¹'
          (chartAt V (H.center i)).source) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : FiniteDimensional ℝ V := H.frame.symm.finiteDimensional
  intro y hy
  have hj : ContDiffAt ℝ ∞ (fun y' =>
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) ((H.coord i).symm y')
        (a.domain.curve.surface.j ((H.coord i).symm y')
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y' (planeDir p.1))) : PlaneCoord) q.1) y :=
    j_local_contDiffAt H i hy.1 p.1 q.1
  have hg_cd : ContDiffAt ℝ ∞
      (fun y' => chartAt V (H.center i) (a.u (a.domain.curve.ν ((H.coord i).symm y')))) y := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i).symm y :=
      (H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy.1)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) ((H.coord i).symm y) :=
      a.smooth.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V (H.center i))
        (a.u (a.domain.curve.ν ((H.coord i).symm y))) :=
      (contMDiffOn_chart (H := V) (x := H.center i)).contMDiffAt
        ((chartAt V (H.center i)).open_source.mem_nhds hy.2)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y (h2.comp y h1))
  have he : ContDiffAt ℝ ∞ (fun y' =>
      H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
        ((chartAt V (H.center i)).symm
          (chartAt V (H.center i) (a.u (a.domain.curve.ν ((H.coord i).symm y')))))
        (J.ac.endo ((chartAt V (H.center i)).symm
          (chartAt V (H.center i) (a.u (a.domain.curve.ν ((H.coord i).symm y')))))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
            (chartAt V (H.center i) (a.u (a.domain.curve.ν ((H.coord i).symm y'))))
            (H.frame.symm (Pi.single q.2 1))))) p.2) y := by
    let ev : V →L[ℝ] ℝ := (ContinuousLinearMap.proj p.2).comp H.frame.toLinearMap.toContinuousLinearMap
    exact (ev.contDiff.contDiffAt.comp _ (endo_local_contDiffAt (J := J) hy.2
      (H.frame.symm (Pi.single q.2 1)))).comp y hg_cd
  exact (contDiffAt_const.mul (contDiffAt_const.add (hj.mul he))).contDiffWithinAt

theorem target_antiProj_eq_mulVec {a : ThickenedMap J β α} (H : Cover a) (i : Fin H.count)
    {s : NormalizedSections J a.domain a.u}
    (hs_lin : ∀ z, ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
      s z = ⇑L)
    {y : PlaneCoord} (hy : y ∈ H.core i) (l : Fin 2) (j : Fin H.dim) :
    H.target (antiProj s) l i j y =
      (antiProjMatrix H i y).mulVec (fun q => H.target s q.1 i q.2 y) (l, j) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure hy)
  set z := (H.coord i).symm y; have hz_src : z ∈ (H.coord i).source := (H.coord i).map_target hy_tgt
  have hfit : a.u (a.domain.curve.ν z) ∈ (chartAt V (H.center i)).source := H.fits i y (subset_closure hy)
  have hleft_V : (chartAt V (H.center i)).symm (chartAt V (H.center i) (a.u (a.domain.curve.ν z))) =
      a.u (a.domain.curve.ν z) := (chartAt V (H.center i)).left_inv hfit
  have hcancel_N : ∀ v : TangentSpace 𝓘(ℝ, ℂ) z,
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z v) = v := by
    intro v
    have hmd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z :=
      (H.smooth i).mdifferentiableOn (by exact_mod_cast le_top) z hz_src |>.mdifferentiableAt
        ((H.coord i).open_source.mem_nhds hz_src)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm (H.coord i z) := by
      rw [(H.coord i).right_inv hy_tgt]
      exact (H.inv i).mdifferentiableOn (by exact_mod_cast le_top) y hy_tgt |>.mdifferentiableAt
        ((H.coord i).open_target.mem_nhds hy_tgt)
    have hev : ((H.coord i).symm ∘ (H.coord i)) =ᶠ[𝓝 z] id := by
      filter_upwards [(H.coord i).open_source.mem_nhds hz_src] with u hu
      exact (H.coord i).left_inv hu
    have hcomp := (mfderiv_comp z hmd2 hmd1).symm.trans (hev.mfderiv_eq.trans mfderiv_id)
    have hval := congrArg (fun L => L v) hcomp
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm (H.coord i z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z v) = v at hval
    rwa [(H.coord i).right_inv hy_tgt] at hval
  have hcancel_V : ∀ v : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
        (chartAt V (H.center i) (a.u (a.domain.curve.ν z)))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) v) = v := by
    intro v
    have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) :=
      (contMDiffOn_chart (n := ∞) (H := V) (x := H.center i)).mdifferentiableOn
        (by exact_mod_cast le_top) _ hfit |>.mdifferentiableAt
        ((chartAt V (H.center i)).open_source.mem_nhds hfit)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
        (chartAt V (H.center i) (a.u (a.domain.curve.ν z))) :=
      (contMDiffOn_chart_symm (n := ∞) (H := V) (x := H.center i)).mdifferentiableOn
        (by exact_mod_cast le_top) _ ((chartAt V (H.center i)).map_source hfit) |>.mdifferentiableAt
        ((chartAt V (H.center i)).open_target.mem_nhds ((chartAt V (H.center i)).map_source hfit))
    have hev : ((chartAt V (H.center i)).symm ∘ (chartAt V (H.center i))) =ᶠ[𝓝 (a.u (a.domain.curve.ν z))] id := by
      filter_upwards [(chartAt V (H.center i)).open_source.mem_nhds hfit] with u hu
      exact (chartAt V (H.center i)).left_inv hu
    have hcomp := (mfderiv_comp (a.u (a.domain.curve.ν z)) hmd2 hmd1).symm.trans
      (hev.mfderiv_eq.trans mfderiv_id)
    exact congrArg (fun L => L v) hcomp
  obtain ⟨L, hL⟩ := hs_lin z
  let w : PlaneCoord := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z
    (a.domain.curve.surface.j z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l)))
  have hterm : H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z))
      (J.ac.endo (a.u (a.domain.curve.ν z)) (s z (a.domain.curve.surface.j z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l)))))) j =
      ∑ l' : Fin 2, ∑ j' : Fin H.dim,
        (w l' * H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z))
          (J.ac.endo (a.u (a.domain.curve.ν z))
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
              (chartAt V (H.center i) (a.u (a.domain.curve.ν z)))
              (H.frame.symm (Pi.single j' (1 : ℝ)))))) j) * H.target s l' i j' y := by
    have hj_exp : a.domain.curve.surface.j z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l)) =
        ∑ l' : Fin 2, (w l') • mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l') := by
      conv_lhs => rw [← hcancel_N (a.domain.curve.surface.j z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l))),
        show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z _ = w from rfl, planeCoord_eq_sum w]
      rw [map_sum]; exact Finset.sum_congr rfl fun l' _ => _root_.map_smul _ _ _
    rw [hj_exp, hL, map_sum, map_sum, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [_root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
    set xₗ : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z))
      (L (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l')))
    have hL_eq : L (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l')) =
        ∑ j' : Fin H.dim, (H.frame xₗ j') •
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
            (chartAt V (H.center i) (a.u (a.domain.curve.ν z)))
            (H.frame.symm (Pi.single j' (1 : ℝ))) := by
      conv_lhs => rw [← hcancel_V (L (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l')))]
      have hx_eq : xₗ = ∑ j' : Fin H.dim, (H.frame xₗ j') • H.frame.symm (Pi.single j' (1 : ℝ)) := by
        calc xₗ = H.frame.symm (H.frame xₗ) := (H.frame.symm_apply_apply xₗ).symm
          _ = H.frame.symm (∑ j' : Fin H.dim, (H.frame xₗ j') • (Pi.single j' (1 : ℝ) : Fin H.dim → ℝ)) := by
              congr 1; ext j'; simp [Finset.sum_apply, Pi.single_apply]
          _ = ∑ j' : Fin H.dim, (H.frame xₗ j') • H.frame.symm (Pi.single j' (1 : ℝ)) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun j' _ => _root_.map_smul _ _ _
      conv_lhs => rw [show mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z))
        (L (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir l'))) = xₗ from rfl, hx_eq]
      rw [map_sum]; exact Finset.sum_congr rfl fun j' _ => _root_.map_smul _ _ _
    conv_lhs => rw [hL_eq]
    rw [map_sum, map_sum, map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [_root_.map_smul, _root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
    have ht : H.frame xₗ j' = H.target s l' i j' y := by simp only [xₗ, hL, Cover.target, Cover.components, z]
    rw [ht]; ring
  simp only [Matrix.mulVec, dotProduct, antiProjMatrix, mul_add, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
  have hdiag : ∑ x : Fin 2, ∑ x₁ : Fin H.dim,
      (1 / 2 * if (l, j) = (x, x₁) then (1 : ℝ) else 0) * H.target s x i x₁ y =
      1 / 2 * H.target s l i j y := by simp [Prod.mk.injEq, ite_and, mul_ite, ite_mul]
  rw [hdiag]
  unfold Cover.target Cover.components antiProj; dsimp only
  rw [_root_.map_smul, _root_.map_smul, map_add, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * (H.target s l i j y + _) = _
  rw [hterm, mul_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun l' _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  change _ = 1 / 2 * (w l' * _) * H.target s l' i j' y
  have h1 : ∀ p (_ : p = a.u (a.domain.curve.ν z)),
      H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) p
        (J.ac.endo p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
          (chartAt V (H.center i) (a.u (a.domain.curve.ν z))) (H.frame.symm (Pi.single j' (1 : ℝ)))))) j =
      H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z))
        (J.ac.endo (a.u (a.domain.curve.ν z)) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm
          (chartAt V (H.center i) (a.u (a.domain.curve.ν z))) (H.frame.symm (Pi.single j' (1 : ℝ)))))) j :=
    fun _ hp => by subst hp; rfl
  rw [show (H.coord i).symm y = z from rfl, h1 _ hleft_V]; ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
end
