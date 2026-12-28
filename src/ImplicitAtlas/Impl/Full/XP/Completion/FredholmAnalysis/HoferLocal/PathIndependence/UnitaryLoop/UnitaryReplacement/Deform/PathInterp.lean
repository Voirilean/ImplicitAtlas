import ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Fiber
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.InterpHJ
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.Reparam
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.ChainCont

/-!
# Parameter-continuous interpolation of `FloerCylinderPath`s
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform

open Set Filter Topology Real
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open scoped Manifold ContDiff unitInterval

variable {T : FloerTarget}

def bilinCLM (B : T.E →ₗ[ℝ] T.E →ₗ[ℝ] ℝ) : T.E →L[ℝ] T.E →L[ℝ] ℝ :=
  haveI := T.σ.finite
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (T.E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (T.E →L[ℝ] ℝ)).toLinearMap.comp B)

@[simp] theorem bilinCLM_apply (B : T.E →ₗ[ℝ] T.E →ₗ[ℝ] ℝ) (u v : T.E) :
    bilinCLM (T := T) B u v = B u v := rfl

def endoCLM' (J : AlmostComplexStructure T.I T.M) (x : T.M) : T.E →L[ℝ] T.E :=
  J.endo x

@[simp] theorem endoCLM'_apply (J : AlmostComplexStructure T.I T.M) (x : T.M) (v : T.E) :
    endoCLM' (T := T) J x v = J.endo x v := rfl

def symmBilin (G : T.E →L[ℝ] T.E →L[ℝ] ℝ) : T.E →L[ℝ] T.E →L[ℝ] ℝ :=
  ((1 / 2 : ℝ) • (G + G.flip))

@[simp] theorem symmBilin_apply (G : T.E →L[ℝ] T.E →L[ℝ] ℝ) (u v : T.E) :
    symmBilin (T := T) G u v = (1 / 2 : ℝ) * (G u v + G v u) := by
  simp [symmBilin]; ring

theorem symmBilin_symm (G : T.E →L[ℝ] T.E →L[ℝ] ℝ) (u v : T.E) :
    symmBilin (T := T) G u v = symmBilin (T := T) G v u := by
  simp [symmBilin]; ring

theorem symmBilin_eq_self {G : T.E →L[ℝ] T.E →L[ℝ] ℝ} (hsym : ∀ u v, G u v = G v u) :
    symmBilin (T := T) G = G := by
  ext u v
  simp only [symmBilin_apply, hsym v u]
  ring

theorem contDiff_symmBilin : ContDiff ℝ ∞ (symmBilin (T := T)) := by
  haveI := T.σ.finite
  rw [← contDiffOn_univ]
  refine contDiffOn_clm_apply.2 fun a => contDiffOn_clm_apply.2 fun b => ?_
  have h1 : ContDiffOn ℝ ∞ (fun G : T.E →L[ℝ] T.E →L[ℝ] ℝ => G a b) univ :=
    (contDiffOn_id.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun G : T.E →L[ℝ] T.E →L[ℝ] ℝ => G b a) univ :=
    (contDiffOn_id.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  simpa only [symmBilin_apply] using contDiffOn_const.mul (h1.add h2)

theorem compat_metric_symm' {J : AlmostComplexStructure T.I T.M}
    (hJ : T.σ.IsCompatibleWith J) (x : T.M) (u v : T.E) :
    T.σ.omega x u (J.endo x v) = T.σ.omega x v (J.endo x u) := by
  have h1 := hJ.2 x u (J.endo x v)
  rw [J.sq x v, map_neg, T.σ.skew x (J.endo x u) v] at h1
  linarith

def interpMetric2 (t : ℝ) (J₀ J₁ : AlmostComplexStructure T.I T.M) (x : T.M) :
    T.E →L[ℝ] T.E →L[ℝ] ℝ :=
  let W := bilinCLM (T := T) (T.σ.omega x)
  (1 - Real.smoothTransition t) • W.bilinearComp (ContinuousLinearMap.id ℝ T.E) (endoCLM' J₀ x) +
    Real.smoothTransition t • W.bilinearComp (ContinuousLinearMap.id ℝ T.E) (endoCLM' J₁ x)

theorem interpMetric2_apply (t : ℝ) (J₀ J₁ : AlmostComplexStructure T.I T.M) (x : T.M) (u v : T.E) :
    interpMetric2 (T := T) t J₀ J₁ x u v =
      (1 - Real.smoothTransition t) * T.σ.omega x u (J₀.endo x v) +
        Real.smoothTransition t * T.σ.omega x u (J₁.endo x v) := rfl

theorem interpMetric2_good (t : ℝ) {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₀ : T.σ.IsCompatibleWith J₀) (h₁ : T.σ.IsCompatibleWith J₁) (x : T.M) :
    Good (interpMetric2 (T := T) t J₀ J₁ x) (bilinCLM (T := T) (T.σ.omega x)) where
  symm u v := by
    rw [interpMetric2_apply, interpMetric2_apply, compat_metric_symm' h₀ x u v,
      compat_metric_symm' h₁ x u v]
  pos u hu := by
    rw [interpMetric2_apply]
    have h0 := h₀.1 x u hu
    have h1 := h₁.1 x u hu
    have hχ0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
    have hχ1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
    rcases eq_or_lt_of_le hχ0 with h | h
    · rw [← h]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hχ1) h0.le) (mul_pos h h1)
  skew u v := T.σ.skew x u v
  nondeg u hu := T.σ.nondegenerate x u hu

def interpJEndo2 (t : ℝ) (J₀ J₁ : AlmostComplexStructure T.I T.M) (x : T.M) : T.E →L[ℝ] T.E :=
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  jOp (interpMetric2 (T := T) t J₀ J₁ x) (bilinCLM (T := T) (T.σ.omega x))

theorem jOp_of_compat' {J : AlmostComplexStructure T.I T.M}
    (hJ : T.σ.IsCompatibleWith J) (x : T.M) :
    letI := T.σ.finite
    letI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
    jOp ((bilinCLM (T := T) (T.σ.omega x)).bilinearComp
      (ContinuousLinearMap.id ℝ T.E) (endoCLM' J x)) (bilinCLM (T := T) (T.σ.omega x)) =
      endoCLM' J x := by
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  set W := bilinCLM (T := T) (T.σ.omega x)
  set G := W.bilinearComp (ContinuousLinearMap.id ℝ T.E) (endoCLM' J x)
  have hGapp : ∀ u v : T.E, G u v = T.σ.omega x u (J.endo x v) := fun _ _ => rfl
  have hgood : Good G W :=
    ⟨fun u v => by rw [hGapp, hGapp]; exact compat_metric_symm' hJ x u v,
      fun u hu => by rw [hGapp]; exact hJ.1 x u hu,
      fun u v => T.σ.skew x u v, fun u hu => T.σ.nondegenerate x u hu⟩
  have hA : aOp G W = endoCLM' J x := by
    ext u
    have hdiff : ∀ w : T.E, G (aOp G W u - endoCLM' J x u) w = 0 := by
      intro w
      rw [map_sub, ContinuousLinearMap.sub_apply, hgood.apply_aOp, hGapp]
      change T.σ.omega x u w - T.σ.omega x (J.endo x u) (J.endo x w) = 0
      rw [hJ.2 x u w, sub_self]
    exact sub_eq_zero.1 (by_contra fun hne => (hgood.pos _ hne).ne' (hdiff _))
  have hP : pOp G W = 1 := by
    ext u
    change -(aOp G W (aOp G W u)) = u
    rw [hA]
    change -(J.endo x (J.endo x u)) = u
    rw [J.sq x u, neg_neg]
  ext u
  change aOp G W (invSqrt (pOp G W) u) = endoCLM' J x u
  have hR : invSqrt (pOp G W) u = u := by
    have h1 := hgood.invSqrt_eigen one_pos (v := u) (by rw [hP]; simp)
    simpa using h1
  rw [hR, hA]

theorem interpJEndo2_zero {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₀ : T.σ.IsCompatibleWith J₀) (x : T.M) :
    interpJEndo2 (T := T) 0 J₀ J₁ x = endoCLM' J₀ x := by
  have h0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hmet : interpMetric2 (T := T) 0 J₀ J₁ x =
      (bilinCLM (T := T) (T.σ.omega x)).bilinearComp
        (ContinuousLinearMap.id ℝ T.E) (endoCLM' J₀ x) := by
    ext u v; simp [interpMetric2_apply, h0]; rfl
  unfold interpJEndo2
  rw [hmet]
  exact jOp_of_compat' h₀ x

theorem interpJEndo2_one {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₁ : T.σ.IsCompatibleWith J₁) (x : T.M) :
    interpJEndo2 (T := T) 1 J₀ J₁ x = endoCLM' J₁ x := by
  have h1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hmet : interpMetric2 (T := T) 1 J₀ J₁ x =
      (bilinCLM (T := T) (T.σ.omega x)).bilinearComp
        (ContinuousLinearMap.id ℝ T.E) (endoCLM' J₁ x) := by
    ext u v; simp [interpMetric2_apply, h1]; rfl
  unfold interpJEndo2
  rw [hmet]
  exact jOp_of_compat' h₁ x

theorem interpJEndo2_self (t : ℝ) {J : AlmostComplexStructure T.I T.M}
    (hJ : T.σ.IsCompatibleWith J) (x : T.M) :
    interpJEndo2 (T := T) t J J x = endoCLM' J x := by
  have hmet : interpMetric2 (T := T) t J J x =
      (bilinCLM (T := T) (T.σ.omega x)).bilinearComp
        (ContinuousLinearMap.id ℝ T.E) (endoCLM' J x) := by
    ext u v
    rw [interpMetric2_apply]
    change (1 - Real.smoothTransition t) * T.σ.omega x u (J.endo x v) +
        Real.smoothTransition t * T.σ.omega x u (J.endo x v) = T.σ.omega x u (J.endo x v)
    ring
  unfold interpJEndo2
  rw [hmet]
  exact jOp_of_compat' hJ x

def acChartCLM2 {D : Type*} (J : D → AlmostComplexStructure T.I T.M) (x₀ : T.M)
    (z : D × T.E) : T.E →L[ℝ] T.E :=
  let φ := extChartAt T.I x₀
  let y := φ.symm z.2
  (mfderiv T.I 𝓘(ℝ, T.E) φ y).comp
    ((endoCLM' (T := T) (J z.1) y).comp (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2))

def omegaChartCLM2 (x₀ : T.M) (y : T.E) : T.E →L[ℝ] T.E →L[ℝ] ℝ :=
  let φ := extChartAt T.I x₀
  let Dψ : T.E →L[ℝ] T.E := mfderiv 𝓘(ℝ, T.E) T.I φ.symm y
  (bilinCLM (T := T) (T.σ.omega (φ.symm y))).bilinearComp Dψ Dψ

theorem contDiffOn_omegaChartCLM2 (x₀ : T.M) :
    ContDiffOn ℝ ∞ (omegaChartCLM2 (T := T) x₀) (extChartAt T.I x₀).target := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  have hUo : IsOpen (extChartAt T.I x₀).target := isOpen_extChartAt_target x₀
  refine contDiffOn_clm_apply.2 fun a => contDiffOn_clm_apply.2 fun b => ?_
  refine (T.σ.smooth x₀ a b).congr fun y hy => ?_
  change T.σ.omega ((extChartAt T.I x₀).symm y)
      (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm y a)
      (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm y b) =
    T.σ.omega ((extChartAt T.I x₀).symm y)
      (mfderivWithin 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀).target y a)
      (mfderivWithin 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀).target y b)
  rw [mfderivWithin_of_isOpen hUo hy]

/-- Symmetrized interpolated chart metric as a smooth function of `(t, y, A, B)`. -/
def symInterpChartG (x₀ : T.M)
    (q : ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E)) : T.E →L[ℝ] T.E →L[ℝ] ℝ :=
  let W := omegaChartCLM2 (T := T) x₀ q.2.1
  symmBilin (T := T)
    ((1 - Real.smoothTransition q.1) • W.bilinearComp (ContinuousLinearMap.id ℝ T.E) q.2.2.1 +
      Real.smoothTransition q.1 • W.bilinearComp (ContinuousLinearMap.id ℝ T.E) q.2.2.2)

/-- Open domain on which `symInterpChartG x₀` is positive definite and `y ∈ φ.target`. -/
def symJOpDom (x₀ : T.M) : Set (ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E)) :=
  {q | q.2.1 ∈ (extChartAt T.I x₀).target ∧
    ∀ v : T.E, v ≠ 0 → 0 < symInterpChartG (T := T) x₀ q v v}

/-- Smooth chart formula for `interpJEndo2` on `symJOpDom x₀`. -/
def symJOpChart (x₀ : T.M)
    (q : ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E)) : T.E →L[ℝ] T.E :=
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  jOp (symInterpChartG (T := T) x₀ q) (omegaChartCLM2 (T := T) x₀ q.2.1)

theorem contDiffOn_symInterpChartG (x₀ : T.M) :
    ContDiffOn ℝ ∞ (symInterpChartG (T := T) x₀)
      (univ ×ˢ ((extChartAt T.I x₀).target ×ˢ (univ ×ˢ univ))) := by
  haveI := T.σ.finite
  set Vset : Set (ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E)) :=
    univ ×ˢ ((extChartAt T.I x₀).target ×ˢ (univ ×ˢ univ))
  have hW : ContDiffOn ℝ ∞ (fun q : ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E) =>
      omegaChartCLM2 (T := T) x₀ q.2.1) Vset :=
    (contDiffOn_omegaChartCLM2 x₀).comp
      (contDiff_fst.comp contDiff_snd).contDiffOn fun _ hq => hq.2.1
  have hχ : ContDiffOn ℝ ∞ (fun q : ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E) =>
      Real.smoothTransition q.1) Vset :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
  have hA : ContDiffOn ℝ ∞ (fun q : ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E) => q.2.2.1) Vset :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun q : ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E) => q.2.2.2) Vset :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hraw : ContDiffOn ℝ ∞ (fun q : ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E) =>
      (1 - Real.smoothTransition q.1) •
        (omegaChartCLM2 (T := T) x₀ q.2.1).bilinearComp (ContinuousLinearMap.id ℝ T.E) q.2.2.1 +
      Real.smoothTransition q.1 •
        (omegaChartCLM2 (T := T) x₀ q.2.1).bilinearComp (ContinuousLinearMap.id ℝ T.E) q.2.2.2) Vset := by
    refine contDiffOn_clm_apply.2 fun a => contDiffOn_clm_apply.2 fun b => ?_
    have h0 : ContDiffOn ℝ ∞ (fun q : ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E) =>
        omegaChartCLM2 (T := T) x₀ q.2.1 a (q.2.2.1 b)) Vset :=
      (hW.clm_apply contDiffOn_const).clm_apply (hA.clm_apply contDiffOn_const)
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E) =>
        omegaChartCLM2 (T := T) x₀ q.2.1 a (q.2.2.2 b)) Vset :=
      (hW.clm_apply contDiffOn_const).clm_apply (hB.clm_apply contDiffOn_const)
    exact ((contDiffOn_const.sub hχ).mul h0).add (hχ.mul h1)
  exact (contDiff_symmBilin (T := T)).comp_contDiffOn hraw

theorem isOpen_symJOpDom (x₀ : T.M) : IsOpen (symJOpDom (T := T) x₀) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  set U := (extChartAt T.I x₀).target
  have hUo : IsOpen U := isOpen_extChartAt_target x₀
  set Vset : Set (ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E)) :=
    univ ×ˢ (U ×ˢ (univ ×ˢ univ))
  have hVopen : IsOpen Vset :=
    isOpen_univ.prod (hUo.prod (isOpen_univ.prod isOpen_univ))
  have hGcont : ContinuousOn (symInterpChartG (T := T) x₀) Vset :=
    (contDiffOn_symInterpChartG x₀).continuousOn
  have hEvalCont : ContinuousOn (fun p : (ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E)) × T.E =>
      symInterpChartG (T := T) x₀ p.1 p.2 p.2) (Vset ×ˢ univ) :=
    ((hGcont.comp continuousOn_fst fun _ hp => hp.1).clm_apply continuousOn_snd).clm_apply continuousOn_snd
  rw [isOpen_iff_mem_nhds]
  intro q₀ hq₀
  have hq₀V : q₀ ∈ Vset := ⟨mem_univ _, hq₀.1, mem_univ _, mem_univ _⟩
  have hsph : IsCompact (Metric.sphere (0 : T.E) 1) := isCompact_sphere 0 1
  have hev_sph : ∀ᶠ q in 𝓝 q₀, ∀ v ∈ Metric.sphere (0 : T.E) 1,
      0 < symInterpChartG (T := T) x₀ q v v := by
    refine hsph.eventually_forall_of_forall_eventually fun v hv => ?_
    have hvne : v ≠ 0 := by
      intro h0; rw [h0, Metric.mem_sphere, dist_self] at hv; norm_num at hv
    have hca : ContinuousAt (fun p : (ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E)) × T.E =>
        symInterpChartG (T := T) x₀ p.1 p.2 p.2) (q₀, v) :=
      hEvalCont.continuousAt ((hVopen.prod isOpen_univ).mem_nhds ⟨hq₀V, mem_univ _⟩)
    exact hca.eventually (Ioi_mem_nhds (hq₀.2 v hvne))
  filter_upwards [hVopen.mem_nhds hq₀V, hev_sph] with q hqV hpos
  refine ⟨hqV.2.1, fun v hv => ?_⟩
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  set w : T.E := ‖v‖⁻¹ • v
  have hws : w ∈ Metric.sphere (0 : T.E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
  have hpw := hpos w hws
  have hscale : symInterpChartG (T := T) x₀ q w w = (‖v‖⁻¹) ^ 2 * symInterpChartG (T := T) x₀ q v v := by
    simp only [w, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  rw [hscale] at hpw
  exact pos_of_mul_pos_right hpw (sq_nonneg _)

theorem symJOpDom_good (x₀ : T.M) {q : ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E)}
    (hq : q ∈ symJOpDom (T := T) x₀) :
    Good (symInterpChartG (T := T) x₀ q) (omegaChartCLM2 (T := T) x₀ q.2.1) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  set φ := extChartAt T.I x₀
  have hsrc : φ.symm q.2.1 ∈ φ.source := φ.map_target hq.1
  let L : T.E ≃L[ℝ] T.E := (chartEquiv T.I x₀ hsrc).symm
  have hL : ∀ v, L v = mfderiv 𝓘(ℝ, T.E) T.I φ.symm q.2.1 v := fun v => by
    change mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (φ.symm q.2.1)) v = _
    rw [φ.right_inv hq.1]
  have hW : ∀ a b, omegaChartCLM2 (T := T) x₀ q.2.1 a b = T.σ.omega (φ.symm q.2.1) (L a) (L b) :=
    fun a b => by simp only [omegaChartCLM2, hL]; rfl
  exact
    { symm := symmBilin_symm _
      pos := hq.2
      skew := fun u v => by rw [hW, hW]; exact T.σ.skew _ _ _
      nondeg := fun u hu => by
        apply L.injective
        rw [map_zero]
        exact T.σ.nondegenerate _ _ fun w => by
          have := hu (L.symm w)
          rwa [hW, L.apply_symm_apply] at this }

theorem contDiffOn_symJOpChart (x₀ : T.M) :
    ContDiffOn ℝ ∞ (symJOpChart (T := T) x₀) (symJOpDom (T := T) x₀) := by
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  have hsub : symJOpDom (T := T) x₀ ⊆ univ ×ˢ ((extChartAt T.I x₀).target ×ˢ (univ ×ˢ univ)) :=
    fun _ hq => ⟨mem_univ _, hq.1, mem_univ _, mem_univ _⟩
  exact contDiffOn_jOp ((contDiffOn_symInterpChartG x₀).mono hsub)
    ((contDiffOn_omegaChartCLM2 x₀).comp (contDiff_fst.comp contDiff_snd).contDiffOn
      fun _ hq => hq.1)
    (fun _ hq => symJOpDom_good x₀ hq)

theorem symJOpChart_eq_interp (x₀ : T.M) (t : ℝ) {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₀ : T.σ.IsCompatibleWith J₀) (h₁ : T.σ.IsCompatibleWith J₁)
    {y : T.E} (hy : y ∈ (extChartAt T.I x₀).target) :
    let φ := extChartAt T.I x₀
    let A : T.E →L[ℝ] T.E := (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm y)).comp
      ((endoCLM' J₀ (φ.symm y)).comp (mfderiv 𝓘(ℝ, T.E) T.I φ.symm y))
    let B : T.E →L[ℝ] T.E := (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm y)).comp
      ((endoCLM' J₁ (φ.symm y)).comp (mfderiv 𝓘(ℝ, T.E) T.I φ.symm y))
    (t, y, A, B) ∈ symJOpDom (T := T) x₀ ∧
    symJOpChart (T := T) x₀ (t, y, A, B) =
      (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm y)).comp
        ((interpJEndo2 (T := T) t J₀ J₁ (φ.symm y)).comp (mfderiv 𝓘(ℝ, T.E) T.I φ.symm y)) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  set φ := extChartAt T.I x₀
  have hsrc : φ.symm y ∈ φ.source := φ.map_target hy
  let L : T.E ≃L[ℝ] T.E := (chartEquiv T.I x₀ hsrc).symm
  have hL : ∀ v : T.E, L v = mfderiv 𝓘(ℝ, T.E) T.I φ.symm y v := fun v => by
    change mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (φ.symm y)) v = _
    rw [φ.right_inv hy]
  have hLs : ∀ v : T.E, L.symm v = mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm y) v := fun _ => rfl
  let A : T.E →L[ℝ] T.E := (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm y)).comp
    ((endoCLM' J₀ (φ.symm y)).comp (mfderiv 𝓘(ℝ, T.E) T.I φ.symm y))
  let B : T.E →L[ℝ] T.E := (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm y)).comp
    ((endoCLM' J₁ (φ.symm y)).comp (mfderiv 𝓘(ℝ, T.E) T.I φ.symm y))
  have hLA : ∀ v : T.E, L (A v) = J₀.endo (φ.symm y) (L v) := fun v => by
    have h1 : A v = L.symm (J₀.endo (φ.symm y) (L v)) := by
      change mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm y)
        (J₀.endo (φ.symm y) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm y v)) = _
      rw [← hL, ← hLs]
    rw [h1, L.apply_symm_apply]
  have hLB : ∀ v : T.E, L (B v) = J₁.endo (φ.symm y) (L v) := fun v => by
    have h1 : B v = L.symm (J₁.endo (φ.symm y) (L v)) := by
      change mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm y)
        (J₁.endo (φ.symm y) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm y v)) = _
      rw [← hL, ← hLs]
    rw [h1, L.apply_symm_apply]
  have hW : ∀ a b : T.E, omegaChartCLM2 (T := T) x₀ y a b =
      bilinCLM (T := T) (T.σ.omega (φ.symm y)) (L a) (L b) :=
    fun a b => by simp only [omegaChartCLM2, hL]; rfl
  have hG : ∀ a b : T.E, symInterpChartG (T := T) x₀ (t, y, A, B) a b =
      interpMetric2 (T := T) t J₀ J₁ (φ.symm y) (L a) (L b) := by
    intro a b
    have hraw : ∀ u v : T.E, ((1 - Real.smoothTransition t) •
        (omegaChartCLM2 (T := T) x₀ y).bilinearComp (ContinuousLinearMap.id ℝ T.E) A +
        Real.smoothTransition t •
        (omegaChartCLM2 (T := T) x₀ y).bilinearComp (ContinuousLinearMap.id ℝ T.E) B) u v =
        interpMetric2 (T := T) t J₀ J₁ (φ.symm y) (L u) (L v) := fun u v => by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        hW, hLA, hLB, interpMetric2_apply, bilinCLM_apply]
      rfl
    have hgood := interpMetric2_good t h₀ h₁ (φ.symm y)
    simp only [symInterpChartG, symmBilin_apply, hraw, hgood.symm (L b) (L a)]
    ring
  have hgood := interpMetric2_good t h₀ h₁ (φ.symm y)
  refine ⟨⟨hy, fun v hv => by
    rw [hG]
    exact hgood.pos (L v) fun h0 => hv (L.injective (h0.trans (map_zero L).symm))⟩, ?_⟩
  ext v
  have hconj := hgood.jOp_conj L hG hW (L v)
  rw [L.symm_apply_apply] at hconj
  calc symJOpChart (T := T) x₀ (t, y, A, B) v
      = L.symm (interpJEndo2 (T := T) t J₀ J₁ (φ.symm y) (L v)) := hconj
    _ = ((mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm y)).comp
          ((interpJEndo2 (T := T) t J₀ J₁ (φ.symm y)).comp
            (mfderiv 𝓘(ℝ, T.E) T.I φ.symm y))) v := by
        change L.symm (interpJEndo2 (T := T) t J₀ J₁ (φ.symm y) (L v)) =
          mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm y)
            (interpJEndo2 (T := T) t J₀ J₁ (φ.symm y) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm y v))
        rw [← hL, ← hLs]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform
