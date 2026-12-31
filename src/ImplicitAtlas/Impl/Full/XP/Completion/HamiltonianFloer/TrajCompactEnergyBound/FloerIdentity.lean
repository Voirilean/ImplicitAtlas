import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Cylinder
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse.Variation
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral

/-!
# Pointwise Floer energy identity and uniform Hamiltonian derivative bound

For each main cylinder `i : Fin k` of a `FloerTrajectory`, proves:
1. Smoothness and the coordinate Floer equation `J ∂_s u + (1/2π) X_H = ∂_t u` via
   `TrajCompactLimitBreaking.main_equation`.
2. The pointwise identity
   `floerEnergyDensity = ω(∂_s u, ∂_t u) + (1/2π) d_X H(∂_s u)`.
3. `UniqueDiffOn ℝ (AN.floerSimplex n)` and a uniform bound `C_H ≥ 0` (independent of `k, a, i`)
   on the simplex-parameter derivative `fderivWithin` of a smooth representative `F` of `σ.hamiltonian`
   over `floerSimplex n × X × [0, 1]`.
-/

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Manifold ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity

section MainCylinder

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- The `i`-th main cylinder map lifted to `ℂ` via `w = s + i t`. -/
def mainCylC (a : FloerTrajectory σ γm γp k) (i : Fin k) (w : ℂ) : X :=
  a.tree.mainCylinderMap a.building.map i ((w.im : AN.AngleCircle), w.re)

/-- The `i`-th main cylinder map lifted to `ℝ × ℝ` via `(t, s)`. -/
def mainCylR (a : FloerTrajectory σ γm γp k) (i : Fin k) (q : ℝ × ℝ) : X :=
  a.tree.mainCylinderMap a.building.map i ((q.1 : AN.AngleCircle), q.2)

theorem mainCylC_smooth (a : FloerTrajectory σ γm γp k) (i : Fin k) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (mainCylC a i) := by
  have h := main_equation a.tree a.line a.building.map a.building.map_smooth a.equation i Set.univ
  rw [← contMDiffOn_univ]
  exact h.1

theorem mainCylC_floer_eq (a : FloerTrajectory σ γm γp k) (i : Fin k) (w : ℂ) :
    ((σ.almostComplex (a.line.line i w.re)).endo (mainCylC a i w))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (mainCylC a i) w (1 : ℂ)) +
      (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (a.line.line i w.re) y ((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime))
        (mainCylC a i w) =
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (mainCylC a i) w Complex.I := by
  have h := main_equation a.tree a.line a.building.map a.building.map_smooth a.equation i Set.univ
  simpa only [mainCylC, zero_add, one_mul] using h.2 w (Set.mem_univ w)

theorem mfderiv_mainCylR_s (a : FloerTrajectory σ γm γp k) (i : Fin k) (t s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => mainCylR a i (t, s')) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (mainCylC a i) ((s : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ) := by
  let g : ℝ → ℂ := fun s' => (s' : ℂ) + (t : ℂ) * Complex.I
  have hfun : (fun s' => mainCylR a i (t, s')) = mainCylC a i ∘ g := by
    funext s'; simp [mainCylR, mainCylC, g]
  have hg : HasDerivAt g (1 : ℂ) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((t : ℂ) * Complex.I)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g s := hg.differentiableAt.mdifferentiableAt
  have hud : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (mainCylC a i) (g s) :=
    (mainCylC_smooth a i (g s)).mdifferentiableAt (by simp)
  rw [hfun, mfderiv_comp s hud hgd]
  change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (mainCylC a i) (g s)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g s (1 : ℝ)) = _
  congr 1
  rw [mfderiv_eq_fderiv]; change fderiv ℝ g s (1 : ℝ) = (1 : ℂ)
  rw [hg.hasFDerivAt.fderiv]; simp

theorem mfderiv_mainCylR_t (a : FloerTrajectory σ γm γp k) (i : Fin k) (t s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => mainCylR a i (t', s)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (mainCylC a i) ((s : ℂ) + (t : ℂ) * Complex.I) Complex.I := by
  let g : ℝ → ℂ := fun t' => (s : ℂ) + (t' : ℂ) * Complex.I
  have hfun : (fun t' => mainCylR a i (t', s)) = mainCylC a i ∘ g := by
    funext t'; simp [mainCylR, mainCylC, g]
  have hg : HasDerivAt g Complex.I t := by
    have h1 : HasDerivAt (fun t' : ℝ => (t' : ℂ) * Complex.I) ((1 : ℂ) * Complex.I) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    simpa using h1.const_add (s : ℂ)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t := hg.differentiableAt.mdifferentiableAt
  have hud : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (mainCylC a i) (g t) :=
    (mainCylC_smooth a i (g t)).mdifferentiableAt (by simp)
  rw [hfun, mfderiv_comp t hud hgd]
  change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (mainCylC a i) (g t)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t (1 : ℝ)) = _
  congr 1
  rw [mfderiv_eq_fderiv]; change fderiv ℝ g t (1 : ℝ) = Complex.I
  rw [hg.hasFDerivAt.fderiv]; simp

/-- Pointwise Floer energy density equals `ω(∂_s u, ∂_t u) + (1/2π) d_X H(∂_s u)`. -/
theorem floerEnergyDensity_eq_symp_add_dH (a : FloerTrajectory σ γm γp k) (i : Fin k) (t s : ℝ) :
    AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) t s =
      diskDensity M (mainCylC a i) ((s : ℂ) + (t : ℂ) * Complex.I) +
        (1 / (2 * Real.pi)) *
          @id ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
            (fun y => σ.hamiltonian (a.line.line i s) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
            (mainCylR a i (t, s))
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => mainCylR a i (t, s')) s (1 : ℝ))) := by
  let w : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
  have hw_re : w.re = s := by simp [w]
  have hw_im : w.im = t := by simp [w]
  let vs := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => mainCylR a i (t, s')) s (1 : ℝ)
  let vt := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => mainCylR a i (t', s)) t (1 : ℝ)
  let J := (σ.almostComplex (a.line.line i s)).endo (mainCylR a i (t, s))
  let XH := AN.hamiltonianField M.symp
    (fun y => σ.hamiltonian (a.line.line i s) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
    (mainCylR a i (t, s))
  have hfe : J vs + (1 / (2 * Real.pi)) • XH = vt := by
    have h := mainCylC_floer_eq a i w
    rw [← mfderiv_mainCylR_s a i t s, ← mfderiv_mainCylR_t a i t s] at h
    have hpt : mainCylC a i w = mainCylR a i (t, s) := by simp [mainCylC, mainCylR, hw_re, hw_im]
    simp only [hw_re, hw_im] at h
    have h' : ∀ (x : X) (hx : mainCylC a i w = x),
        ((σ.almostComplex (a.line.line i s)).endo x) (hx ▸ vs) +
          (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
            (fun y => σ.hamiltonian (a.line.line i s) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x =
          (hx ▸ vt) := by
      rintro _ rfl; exact h
    simpa [J, XH, vs, vt] using h' (mainCylR a i (t, s)) hpt
  have hsub : vt - (1 / (2 * Real.pi)) • XH = J vs := (eq_sub_of_add_eq hfe).symm
  have hJ2 : J (J vs) = -vs := (σ.almostComplex (a.line.line i s)).sq (mainCylR a i (t, s)) vs
  have hskew : M.symp.omega (mainCylR a i (t, s)) (J vs) (-vs) =
      M.symp.omega (mainCylR a i (t, s)) vs (J vs) := by
    rw [map_neg, M.symp.skew, neg_neg]
  have hdens : AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) t s =
      M.symp.omega (mainCylR a i (t, s)) vs (J vs) := by
    unfold AN.floerEnergyDensity
    change (M.symp.omega (mainCylR a i (t, s)) vs (J vs) +
        M.symp.omega (mainCylR a i (t, s)) (vt - (1 / (2 * Real.pi)) • XH)
          (J (vt - (1 / (2 * Real.pi)) • XH))) / 2 = _
    rw [hsub, hJ2, hskew]
    ring
  rw [hdens, ← hsub, map_sub, _root_.map_smul, smul_eq_mul]
  have hXH : M.symp.omega (mainCylR a i (t, s)) vs XH =
      -(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
        (fun y => σ.hamiltonian (a.line.line i s) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
        (mainCylR a i (t, s)) vs) := by
    rw [M.symp.skew, AN.hamiltonianField_spec]
  rw [hXH]
  have hdisk : diskDensity M (mainCylC a i) w =
      M.symp.omega (mainCylR a i (t, s)) vs vt := by
    unfold diskDensity
    rw [← mfderiv_mainCylR_s a i t s, ← mfderiv_mainCylR_t a i t s]
    have hpt : mainCylC a i w = mainCylR a i (t, s) := by simp [mainCylC, mainCylR, hw_re, hw_im]
    exact congrArg (fun x => M.symp.omega x vs vt) hpt
  let dHv : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
    (fun y => σ.hamiltonian (a.line.line i s) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
    (mainCylR a i (t, s)) vs
  change M.symp.omega (mainCylR a i (t, s)) vs vt - (1 / (2 * Real.pi)) * (-dHv) =
    diskDensity M (mainCylC a i) w + (1 / (2 * Real.pi)) * dHv
  rw [hdisk]; ring

end MainCylinder

section UniformBound

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
  {n : ℕ} (σ : AN.FloerHamiltonianSimplex M.symp n)

/-- The Floer simplex `AN.floerSimplex n` has `UniqueDiffOn ℝ` for every `n : ℕ`. -/
theorem uniqueDiffOn_floerSimplex (n : ℕ) : UniqueDiffOn ℝ (AN.floerSimplex n) := by
  have hconv : Convex ℝ (AN.floerSimplex n) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 hij) ha)
        (mul_le_mul_of_nonneg_left (hy.1 hij) hb)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · exact add_nonneg (mul_nonneg ha (hx.2 i).1) (mul_nonneg hb (hy.2 i).1)
      · nlinarith [(hx.2 i).2, (hy.2 i).2]
  have hne : (interior (AN.floerSimplex n)).Nonempty := by
    let p0 : Fin n → ℝ := fun i => ((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)
    let ε : ℝ := 1 / (3 * ((n : ℝ) + 1))
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hε : 0 < ε := by positivity
    refine ⟨p0, mem_interior.mpr ⟨Metric.ball p0 ε, ?_, Metric.isOpen_ball, Metric.mem_ball_self hε⟩⟩
    intro y hy
    have hdist : ∀ i : Fin n, |y i - p0 i| < ε := fun i => by
      have h1 : ‖y i - p0 i‖ ≤ ‖y - p0‖ := norm_le_pi_norm (y - p0) i
      have h2 : ‖y - p0‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using h1) h2
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hij1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hgap : 2 * ε < p0 j - p0 i := by
          dsimp [p0, ε]
          rw [← sub_div, mul_one_div, div_lt_div_iff₀ (by positivity) hnpos]
          nlinarith
        have hi := (abs_lt.mp (hdist i)).2
        have hj := (abs_lt.mp (hdist j)).1
        linarith
    · have hi := abs_lt.mp (hdist i)
      have hlow : ε < p0 i := by
        dsimp [p0, ε]
        rw [div_lt_div_iff₀ (by positivity) hnpos]
        have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
        nlinarith
      have hhi : p0 i + ε < 1 := by
        dsimp [p0, ε]
        have hle : ((i : ℕ) + 1 : ℝ) ≤ n := by exact_mod_cast i.isLt
        rw [div_add_div _ _ hnpos.ne' (by positivity), div_lt_one (by positivity)]
        nlinarith
      exact ⟨by linarith, by linarith⟩
  exact uniqueDiffOn_convex hconv hne

omit [FiniteDimensional ℝ E] in
/-- Existence of a smooth ambient representative `F` of `σ.hamiltonian` and a uniform bound `C_H ≥ 0`
on its simplex-parameter derivative over `floerSimplex n × X × [0, 1]`. -/
theorem exists_hamiltonian_rep_and_bound :
    ∃ (F : (Fin n → ℝ) × X × ℝ → ℝ) (C_H : ℝ),
      ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ F
        (AN.floerSimplex n ×ˢ Set.univ) ∧
      (∀ (p : AN.FloerSimplex n) (x : X) (t : ℝ), F (p.val, x, t) = σ.hamiltonian p x (t : AN.FloerTime)) ∧
      0 ≤ C_H ∧
      ∀ (p : AN.FloerSimplex n) (x : X) (τ : ℝ), τ ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (v : Fin n → ℝ),
          |fderivWithin ℝ (fun q : Fin n → ℝ => F (q, x, τ)) (AN.floerSimplex n) p.val v| ≤
            C_H * ‖v‖ := by
  haveI := M.symp.manifold
  haveI := M.compact
  obtain ⟨F, hF, hFeq⟩ := σ.hamiltonian_smooth
  have hK_simplex : IsCompact (AN.floerSimplex n) := by
    have hcl : IsClosed (AN.floerSimplex n) := by
      have h1 : AN.floerSimplex n =
          (⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x : Fin n → ℝ | x i ≤ x j}) ∩
          (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i ∧ x i ≤ 1}) := by
        ext x; simp [AN.floerSimplex, Monotone]
      rw [h1]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le (continuous_apply i) (continuous_apply j)
      · exact isClosed_iInter fun i =>
          (isClosed_le continuous_const (continuous_apply i)).inter
            (isClosed_le (continuous_apply i) continuous_const)
    have hsub : AN.floerSimplex n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
      fun x hx i _ => hx.2 i
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
  let K : Set ((Fin n → ℝ) × X × ℝ) := AN.floerSimplex n ×ˢ ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := hK_simplex.prod (isCompact_univ.prod isCompact_Icc)
  let g : (Fin n → ℝ) × X × ℝ → ℝ :=
    fun z => ‖fderivWithin ℝ (fun q : Fin n → ℝ => F (q, z.2.1, z.2.2)) (AN.floerSimplex n) z.1‖
  have hg_cont : ContinuousOn g K := by
    intro z hz
    let e := chartAt E z.2.1
    have hsrc : z.2.1 ∈ e.source := mem_chart_source E z.2.1
    let S : Set ((Fin n → ℝ) × E × ℝ) := AN.floerSimplex n ×ˢ (e.target ×ˢ Set.univ)
    let φ : (Fin n → ℝ) × E × ℝ → ℝ := fun u => F (u.1, e.symm u.2.1, u.2.2)
    have hS_ud : UniqueDiffOn ℝ S :=
      (uniqueDiffOn_floerSimplex n).prod (e.open_target.uniqueDiffOn.prod uniqueDiffOn_univ)
    have hφ_cd : ContDiffOn ℝ 2 φ S := by
      have hsub : MapsTo (fun u : (Fin n → ℝ) × E × ℝ => (u.1, e.symm u.2.1, u.2.2)) S
          (AN.floerSimplex n ×ˢ Set.univ) :=
        fun u hu => ⟨hu.1, Set.mem_univ _⟩
      have hmap : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × E × ℝ)
          (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) ∞
          (fun u : (Fin n → ℝ) × E × ℝ => (u.1, e.symm u.2.1, u.2.2)) S := by
        refine contDiffOn_fst.contMDiffOn.prod_mk ?_
        have h1 : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × E × ℝ) 𝓘(ℝ, E) ∞
            (fun u : (Fin n → ℝ) × E × ℝ => e.symm u.2.1) S :=
          (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := z.2.1)).comp
            (contDiffOn_fst.comp contDiffOn_snd (fun _ hu => hu.2)).contMDiffOn (fun _ hu => hu.2.1)
        exact h1.prod_mk (contDiffOn_snd.comp contDiffOn_snd (fun _ hu => hu.2)).contMDiffOn
      have hcomp := (hF.comp hmap hsub).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
      exact contMDiffOn_iff_contDiffOn.mp hcomp
    have hφ_fd : ContinuousOn (fderivWithin ℝ φ S) S :=
      hφ_cd.continuousOn_fderivWithin hS_ud (by norm_num)
    let U : Set ((Fin n → ℝ) × X × ℝ) := Set.univ ×ˢ (e.source ×ˢ Set.univ)
    have hU_open : IsOpen U := isOpen_univ.prod (e.open_source.prod isOpen_univ)
    have hzU : z ∈ U := ⟨Set.mem_univ _, hsrc, Set.mem_univ _⟩
    let emb : (Fin n → ℝ) × X × ℝ → (Fin n → ℝ) × E × ℝ := fun w => (w.1, e w.2.1, w.2.2)
    have hemb_cont : ContinuousOn emb U :=
      continuousOn_fst.prod ((e.continuousOn.comp (continuousOn_fst.comp continuousOn_snd
        (fun _ hw => hw.2)) (fun _ hw => hw.2.1)).prod
        (continuousOn_snd.comp continuousOn_snd (fun _ hw => hw.2)))
    let g' : (Fin n → ℝ) × X × ℝ → ℝ :=
      fun w => ‖(fderivWithin ℝ φ S (emb w)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (E × ℝ))‖
    have hg'_cont : ContinuousWithinAt g' (K ∩ U) z := by
      have hmap_sub : MapsTo emb (K ∩ U) S := fun w hw =>
        ⟨hw.1.1, e.map_source hw.2.2.1, Set.mem_univ _⟩
      have h1 : ContinuousWithinAt (fun w => fderivWithin ℝ φ S (emb w)) (K ∩ U) z :=
        (hφ_fd (emb z) (hmap_sub ⟨hz, hzU⟩)).comp
          ((hemb_cont z hzU).mono Set.inter_subset_right) hmap_sub
      have h2 : Continuous (fun L : ((Fin n → ℝ) × E × ℝ) →L[ℝ] ℝ =>
          ‖L.comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (E × ℝ))‖) :=
        continuous_norm.comp ((ContinuousLinearMap.compL ℝ (Fin n → ℝ)
          ((Fin n → ℝ) × E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (E × ℝ))).continuous
      exact (h2.continuousAt).comp_continuousWithinAt h1
    have heq_on : ∀ w ∈ K ∩ U, g w = g' w := by
      intro w hw
      have hφ_hd : HasFDerivWithinAt φ (fderivWithin ℝ φ S (emb w)) S (emb w) :=
        (hφ_cd.differentiableOn (by norm_num) (emb w)
          ⟨hw.1.1, e.map_source hw.2.2.1, Set.mem_univ _⟩).hasFDerivWithinAt
      let ins : (Fin n → ℝ) → (Fin n → ℝ) × E × ℝ := fun q => (q, e w.2.1, w.2.2)
      have hins_hd : HasFDerivWithinAt ins (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (E × ℝ))
          (AN.floerSimplex n) w.1 :=
        (hasFDerivWithinAt_id w.1 (AN.floerSimplex n)).prod
          (hasFDerivWithinAt_const (e w.2.1, w.2.2) w.1 (AN.floerSimplex n))
      have hins_maps : MapsTo ins (AN.floerSimplex n) S :=
        fun q hq => ⟨hq, e.map_source hw.2.2.1, Set.mem_univ _⟩
      have hcomp := hφ_hd.comp w.1 hins_hd hins_maps
      have hfun : φ ∘ ins = fun q : Fin n → ℝ => F (q, w.2.1, w.2.2) := by
        funext q; simp only [Function.comp_apply, φ, ins, e.left_inv hw.2.2.1]
      rw [hfun] at hcomp
      dsimp only [g, g']
      rw [hcomp.fderivWithin (uniqueDiffOn_floerSimplex n w.1 hw.1.1)]
    have hmem : K ∩ U ∈ 𝓝[K] z := inter_mem_nhdsWithin K (hU_open.mem_nhds hzU)
    exact (hg'_cont.congr heq_on (heq_on z ⟨hz, hzU⟩)).mono_of_mem_nhdsWithin hmem
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg_cont
  refine ⟨F, max C 0, hF, hFeq, le_max_right C 0, fun p x τ hτ v => ?_⟩
  have hz : (p.val, x, τ) ∈ K := ⟨p.property, Set.mem_univ x, hτ⟩
  have h1 := ContinuousLinearMap.le_opNorm
    (fderivWithin ℝ (fun q : Fin n → ℝ => F (q, x, τ)) (AN.floerSimplex n) p.val) v
  have h2 : g (p.val, x, τ) ≤ C := by
    have := hC (p.val, x, τ) hz
    rw [Real.norm_eq_abs] at this
    exact le_trans (le_abs_self _) this
  have h3 : g (p.val, x, τ) ≤ max C 0 := le_trans h2 (le_max_left C 0)
  have h4 : |fderivWithin ℝ (fun q : Fin n → ℝ => F (q, x, τ)) (AN.floerSimplex n) p.val v| ≤
      g (p.val, x, τ) * ‖v‖ := by simpa [Real.norm_eq_abs, g] using h1
  exact le_trans h4 (mul_le_mul_of_nonneg_right h3 (norm_nonneg v))

end UniformBound

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity
end
