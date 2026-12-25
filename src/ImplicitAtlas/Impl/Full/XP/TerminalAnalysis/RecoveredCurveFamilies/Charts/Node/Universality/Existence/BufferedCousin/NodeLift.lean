import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Branch

/-!
# Local tangent lifts on the working node charts

On the working node domain `O j` the exact inverse `Z j` satisfies
`Z j (proj z) (X j z) (Y j z) = z`.  Differentiating this identity (inside the constraint set
`x * y = τ j a`) shows that the differential of `(proj, X j, Y j)` is injective.  At a smooth point
of the central fibre a lift is obtained from `(a, x) ↦ Z j a x (τ j a / x)`; at the node the lift
is the limit along a branch of the holomorphic solution of the linear system in a fixed chart.

Deligne–Mumford 1969 §1; Kodaira–Spencer, Acta Math. 100 (1958).
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

/-- The preferred chart has identity derivative at its centre. -/
theorem hasMFDerivAt_chartAt_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (x : M) :
    HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x) x (ContinuousLinearMap.id ℂ E) := by
  refine ⟨(chartAt E x).continuousAt (mem_chart_source E x), ?_⟩
  have h : HasFDerivAt (fun p => chartAt E x ((chartAt E x).symm p))
      (ContinuousLinearMap.id ℂ E) (chartAt E x x) := by
    refine (hasFDerivAt_id (𝕜 := ℂ) (chartAt E x x)).congr_of_eventuallyEq ?_
    exact (chartAt E x).eventually_right_inverse (mem_chart_target E x)
  exact h.hasFDerivWithinAt

namespace WorkingCover

variable (D : WorkingCover F b)

theorem mem_inverse_domain (j : Fin D.δ) {z : F.T} (hz : z ∈ D.Oplus j) :
    ((F.F.proj z, D.X j z), D.Y j z) ∈
      {p : (F.B × ℂ) × ℂ | p.1.1 ∈ D.Vn ∧ ‖p.1.2‖ < D.δrPlus ∧ ‖p.2‖ < D.δrPlus ∧
        p.1.2 * p.2 = D.τ j p.1.1} :=
  ⟨D.hproj j z hz, (D.hbound j z hz).1, (D.hbound j z hz).2, D.hprod j z hz⟩

theorem proj_mdiff (y : F.T) :
    MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y :=
  (F.hol y).mdifferentiableAt le_top

theorem X_mdiff (j : Fin D.δ) {y : F.T} (hy : y ∈ D.O j) :
    MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y :=
  ((D.hX j).contMDiffAt ((D.hOplus j).mem_nhds (D.O_subset j hy))).mdifferentiableAt le_top

theorem Y_mdiff (j : Fin D.δ) {y : F.T} (hy : y ∈ D.O j) :
    MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y :=
  ((D.hY j).contMDiffAt ((D.hOplus j).mem_nhds (D.O_subset j hy))).mdifferentiableAt le_top

theorem tau_mdiff (j : Fin D.δ) {a : F.B} (ha : a ∈ D.Vn) :
    MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ j) a :=
  ((D.hτ j).contMDiffAt (D.hVn.mem_nhds ha)).mdifferentiableAt le_top

/-- The differential of `(proj, X j, Y j)` is injective on the working node domain. -/
theorem tangent_zero {j : Fin D.δ} {y : F.T} (hy : y ∈ D.O j) (h : TotalModel g n)
    (hp : (show BaseModel g n from
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y h) = 0)
    (hx : (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y h) = 0)
    (hy' : (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y h) = 0) :
    h = 0 := by
  have dp := proj_mdiff (F := F) y
  have dx := D.X_mdiff j hy
  have dy := D.Y_mdiff j hy
  have dΦ := ((dp.prod_mk dx).prod_mk dy).hasMFDerivAt
  rw [(dp.prod_mk dx).mfderiv_prod dy, dp.mfderiv_prod dx] at dΦ
  have hZ := ((D.hZ j) _ (D.mem_inverse_domain j (D.O_subset j hy))).mdifferentiableWithinAt le_top
  have hmaps : D.O j ⊆ (fun z => ((F.F.proj z, D.X j z), D.Y j z)) ⁻¹'
      {p : (F.B × ℂ) × ℂ | p.1.1 ∈ D.Vn ∧ ‖p.1.2‖ < D.δrPlus ∧ ‖p.2‖ < D.δrPlus ∧
        p.1.2 * p.2 = D.τ j p.1.1} :=
    fun z hz => D.mem_inverse_domain j (D.O_subset j hz)
  have hc := (hZ.hasMFDerivWithinAt.comp y (dΦ.hasMFDerivWithinAt (s := D.O j)) hmaps).hasMFDerivAt
    ((D.hO j).mem_nhds hy)
  have hid := hc.congr_of_eventuallyEq (f₁ := (id : F.T → F.T)) (by
    filter_upwards [(D.hO j).mem_nhds hy] with z hz
    exact (D.work_inverse_left hz).symm)
  have huniq := hasMFDerivAt_unique hid (hasMFDerivAt_id (I := 𝓘(ℂ, TotalModel g n)) y)
  have happ := DFunLike.congr_fun huniq h
  have hzero : (((mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y).prod
      (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y)).prod
      (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y)) h = 0 :=
    Prod.ext (Prod.ext hp hx) hy'
  erw [ContinuousLinearMap.comp_apply, hzero, map_zero] at happ
  exact happ.symm

/-- Differentiation of `X j * Y j = τ j ∘ proj`. -/
theorem tangent_product {j : Fin D.δ} {y : F.T} (hy : y ∈ D.O j) (h : TotalModel g n) :
    D.X j y * (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y h) +
      D.Y j y * (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y h) =
    (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ j) (F.F.proj y)
      (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y h)) := by
  have hyp := D.O_subset j hy
  have m := (D.X_mdiff j hy).hasMFDerivAt.mul (D.Y_mdiff j hy).hasMFDerivAt
  have c := (D.tau_mdiff j (D.hproj j y hyp)).hasMFDerivAt.comp y
    (proj_mdiff (F := F) y).hasMFDerivAt
  have e : (D.X j * D.Y j) =ᶠ[𝓝 y] (D.τ j ∘ F.F.proj) := by
    filter_upwards [(D.hOplus j).mem_nhds hyp] with z hz
    exact D.hprod j z hz
  have huniq := hasMFDerivAt_unique m (c.congr_of_eventuallyEq e)
  exact DFunLike.congr_fun huniq h

/-- A lift at a point of the `X`-branch with prescribed base and `X` components. -/
theorem branch_lift_x {j : Fin D.δ} {y : F.T} (hy : y ∈ D.O j) (hyb : F.F.proj y = b)
    (hx : D.X j y ≠ 0) (v : BaseModel g n) (c : ℂ) :
    ∃ h : TotalModel g n,
      (show BaseModel g n from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y h) = v ∧
      (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y h) = c := by
  have hyp := D.O_subset j hy
  have hR : (0 : ℝ) < D.δrPlus := D.hδr.trans D.hδr_lt
  have hY0 : D.Y j y = 0 := by
    have h := D.hprod j y hyp
    rw [hyb, D.hτb] at h
    exact (mul_eq_zero.1 h).resolve_left hx
  set x : ℂ := D.X j y with hxdef
  set Ψ : F.B × ℂ → F.T := fun p => D.Z j p.1 p.2 (D.τ j p.1 / p.2) with hΨdef
  have hΨb : Ψ (b, x) = y := by
    have h := D.work_inverse_left hy
    rw [hyb, hY0, ← hxdef] at h
    simp only [hΨdef, D.hτb, zero_div]
    exact h
  set N : Set (F.B × ℂ) := ((D.Vn ×ˢ ({0}ᶜ ∩ ball (0 : ℂ) D.δr)) ∩
    (fun p => D.τ j p.1 / p.2) ⁻¹' ball (0 : ℂ) D.δr) with hNdef
  have hN : IsOpen N := by
    have h1 : IsOpen (D.Vn ×ˢ ({0}ᶜ ∩ ball (0 : ℂ) D.δr)) :=
      D.hVn.prod (isOpen_compl_singleton.inter isOpen_ball)
    have h2 : ContinuousOn (fun p : F.B × ℂ => D.τ j p.1 / p.2)
        (D.Vn ×ˢ ({0}ᶜ ∩ ball (0 : ℂ) D.δr)) := by
      refine ContinuousOn.div ?_ continuousOn_snd (fun p hp => hp.2.1)
      exact (D.hτ j).continuousOn.comp continuousOn_fst (fun p hp => hp.1)
    exact h2.isOpen_inter_preimage h1 isOpen_ball
  have hxN : (b, x) ∈ N := by
    refine ⟨⟨D.hbVn, hx, mem_ball_zero_iff.2 (D.work_bound hy).1⟩, ?_⟩
    show D.τ j b / x ∈ ball (0 : ℂ) D.δr
    rw [D.hτb, zero_div]
    exact mem_ball_self D.hδr
  have hsec : ∀ p ∈ N, Ψ p ∈ D.O j ∧ F.F.proj (Ψ p) = p.1 ∧ D.X j (Ψ p) = p.2 := by
    rintro p ⟨⟨hp1, hp2, hp3⟩, hp4⟩
    have h := D.work_inverse j p.1 hp1 p.2 (D.τ j p.1 / p.2) (mem_ball_zero_iff.1 hp3)
      (mem_ball_zero_iff.1 hp4) (mul_div_cancel₀ _ hp2)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  set ι : F.B × ℂ → (F.B × ℂ) × ℂ := fun p => ((p.1, p.2), D.τ j p.1 / p.2) with hιdef
  have hι : MDifferentiableAt (𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ))
      ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ι (b, x) := by
    refine (mdifferentiableAt_fst.prod_mk mdifferentiableAt_snd).prod_mk ?_
    have h1 : MDifferentiableAt (𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ)
        (fun p : F.B × ℂ => D.τ j p.1) (b, x) :=
      (D.tau_mdiff j D.hbVn).comp (b, x) mdifferentiableAt_fst
    have h2 : MDifferentiableAt (𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ)
        (fun p : F.B × ℂ => (p.2)⁻¹) (b, x) :=
      MDifferentiableAt.comp (b, x) (g := fun t : ℂ => t⁻¹) (differentiableAt_inv hx).mdifferentiableAt
        mdifferentiableAt_snd
    exact h1.mul h2
  have hmaps : N ⊆ ι ⁻¹' {p : (F.B × ℂ) × ℂ | p.1.1 ∈ D.Vn ∧ ‖p.1.2‖ < D.δrPlus ∧
      ‖p.2‖ < D.δrPlus ∧ p.1.2 * p.2 = D.τ j p.1.1} := by
    rintro p ⟨⟨hp1, hp2, hp3⟩, hp4⟩
    exact ⟨hp1, (mem_ball_zero_iff.1 hp3).trans D.hδr_lt,
      (mem_ball_zero_iff.1 hp4).trans D.hδr_lt, mul_div_cancel₀ _ hp2⟩
  have hZ := ((D.hZ j) (ι (b, x)) (hmaps hxN)).mdifferentiableWithinAt le_top
  have hΨ : MDifferentiableAt (𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, TotalModel g n)
      Ψ (b, x) :=
    (hZ.comp (b, x) hι.mdifferentiableWithinAt hmaps).mdifferentiableAt (hN.mem_nhds hxN)
  have key : ∀ z, Ψ (b, x) = z → ∃ h : TotalModel g n,
      (show BaseModel g n from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj z h) = v ∧
      (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) z h) = c := by
    rintro z rfl
    have hyO := (hsec _ hxN).1
    refine ⟨mfderiv (𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, TotalModel g n) Ψ (b, x) (v, c),
      ?_, ?_⟩
    · have hc := (proj_mdiff (F := F) (Ψ (b, x))).hasMFDerivAt.comp (b, x) hΨ.hasMFDerivAt
      have e : (Prod.fst : F.B × ℂ → F.B) =ᶠ[𝓝 (b, x)] (F.F.proj ∘ Ψ) := by
        filter_upwards [hN.mem_nhds hxN] with p hp
        exact (hsec p hp).2.1.symm
      have huniq := hasMFDerivAt_unique (hc.congr_of_eventuallyEq e)
        (hasMFDerivAt_fst (I := 𝓘(ℂ, BaseModel g n)) (I' := 𝓘(ℂ, ℂ)) (b, x))
      exact DFunLike.congr_fun huniq (v, c)
    · have hc := (D.X_mdiff j hyO).hasMFDerivAt.comp (b, x) hΨ.hasMFDerivAt
      have e : (Prod.snd : F.B × ℂ → ℂ) =ᶠ[𝓝 (b, x)] (D.X j ∘ Ψ) := by
        filter_upwards [hN.mem_nhds hxN] with p hp
        exact (hsec p hp).2.2.symm
      have huniq := hasMFDerivAt_unique (hc.congr_of_eventuallyEq e)
        (hasMFDerivAt_snd (I := 𝓘(ℂ, BaseModel g n)) (I' := 𝓘(ℂ, ℂ)) (b, x))
      exact DFunLike.congr_fun huniq (v, c)
  exact key y hΨb

/-- A lift at a point of the `Y`-branch with prescribed base and `Y` components. -/
theorem branch_lift_y {j : Fin D.δ} {y : F.T} (hy : y ∈ D.O j) (hyb : F.F.proj y = b)
    (hx : D.Y j y ≠ 0) (v : BaseModel g n) (c : ℂ) :
    ∃ h : TotalModel g n,
      (show BaseModel g n from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y h) = v ∧
      (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y h) = c := by
  have hyp := D.O_subset j hy
  have hR : (0 : ℝ) < D.δrPlus := D.hδr.trans D.hδr_lt
  have hX0 : D.X j y = 0 := by
    have h := D.hprod j y hyp
    rw [hyb, D.hτb] at h
    exact (mul_eq_zero.1 h).resolve_right hx
  set x : ℂ := D.Y j y with hxdef
  set Ψ : F.B × ℂ → F.T := fun p => D.Z j p.1 (D.τ j p.1 / p.2) p.2 with hΨdef
  have hΨb : Ψ (b, x) = y := by
    have h := D.work_inverse_left hy
    rw [hyb, hX0, ← hxdef] at h
    simp only [hΨdef, D.hτb, zero_div]
    exact h
  set N : Set (F.B × ℂ) := ((D.Vn ×ˢ ({0}ᶜ ∩ ball (0 : ℂ) D.δr)) ∩
    (fun p => D.τ j p.1 / p.2) ⁻¹' ball (0 : ℂ) D.δr) with hNdef
  have hN : IsOpen N := by
    have h1 : IsOpen (D.Vn ×ˢ ({0}ᶜ ∩ ball (0 : ℂ) D.δr)) :=
      D.hVn.prod (isOpen_compl_singleton.inter isOpen_ball)
    have h2 : ContinuousOn (fun p : F.B × ℂ => D.τ j p.1 / p.2)
        (D.Vn ×ˢ ({0}ᶜ ∩ ball (0 : ℂ) D.δr)) := by
      refine ContinuousOn.div ?_ continuousOn_snd (fun p hp => hp.2.1)
      exact (D.hτ j).continuousOn.comp continuousOn_fst (fun p hp => hp.1)
    exact h2.isOpen_inter_preimage h1 isOpen_ball
  have hxN : (b, x) ∈ N := by
    refine ⟨⟨D.hbVn, hx, mem_ball_zero_iff.2 (D.work_bound hy).2⟩, ?_⟩
    show D.τ j b / x ∈ ball (0 : ℂ) D.δr
    rw [D.hτb, zero_div]
    exact mem_ball_self D.hδr
  have hsec : ∀ p ∈ N, Ψ p ∈ D.O j ∧ F.F.proj (Ψ p) = p.1 ∧ D.Y j (Ψ p) = p.2 := by
    rintro p ⟨⟨hp1, hp2, hp3⟩, hp4⟩
    have h := D.work_inverse j p.1 hp1 (D.τ j p.1 / p.2) p.2 (mem_ball_zero_iff.1 hp4)
      (mem_ball_zero_iff.1 hp3) (div_mul_cancel₀ _ hp2)
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  set ι : F.B × ℂ → (F.B × ℂ) × ℂ := fun p => ((p.1, D.τ j p.1 / p.2), p.2) with hιdef
  have hι : MDifferentiableAt (𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ))
      ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ι (b, x) := by
    refine (mdifferentiableAt_fst.prod_mk ?_).prod_mk mdifferentiableAt_snd
    have h1 : MDifferentiableAt (𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ)
        (fun p : F.B × ℂ => D.τ j p.1) (b, x) :=
      (D.tau_mdiff j D.hbVn).comp (b, x) mdifferentiableAt_fst
    have h2 : MDifferentiableAt (𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ)
        (fun p : F.B × ℂ => (p.2)⁻¹) (b, x) :=
      MDifferentiableAt.comp (b, x) (g := fun t : ℂ => t⁻¹) (differentiableAt_inv hx).mdifferentiableAt
        mdifferentiableAt_snd
    exact h1.mul h2
  have hmaps : N ⊆ ι ⁻¹' {p : (F.B × ℂ) × ℂ | p.1.1 ∈ D.Vn ∧ ‖p.1.2‖ < D.δrPlus ∧
      ‖p.2‖ < D.δrPlus ∧ p.1.2 * p.2 = D.τ j p.1.1} := by
    rintro p ⟨⟨hp1, hp2, hp3⟩, hp4⟩
    exact ⟨hp1, (mem_ball_zero_iff.1 hp4).trans D.hδr_lt,
      (mem_ball_zero_iff.1 hp3).trans D.hδr_lt, div_mul_cancel₀ _ hp2⟩
  have hZ := ((D.hZ j) (ι (b, x)) (hmaps hxN)).mdifferentiableWithinAt le_top
  have hΨ : MDifferentiableAt (𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, TotalModel g n)
      Ψ (b, x) :=
    (hZ.comp (b, x) hι.mdifferentiableWithinAt hmaps).mdifferentiableAt (hN.mem_nhds hxN)
  have key : ∀ z, Ψ (b, x) = z → ∃ h : TotalModel g n,
      (show BaseModel g n from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj z h) = v ∧
      (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) z h) = c := by
    rintro z rfl
    have hyO := (hsec _ hxN).1
    refine ⟨mfderiv (𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, TotalModel g n) Ψ (b, x) (v, c),
      ?_, ?_⟩
    · have hc := (proj_mdiff (F := F) (Ψ (b, x))).hasMFDerivAt.comp (b, x) hΨ.hasMFDerivAt
      have e : (Prod.fst : F.B × ℂ → F.B) =ᶠ[𝓝 (b, x)] (F.F.proj ∘ Ψ) := by
        filter_upwards [hN.mem_nhds hxN] with p hp
        exact (hsec p hp).2.1.symm
      have huniq := hasMFDerivAt_unique (hc.congr_of_eventuallyEq e)
        (hasMFDerivAt_fst (I := 𝓘(ℂ, BaseModel g n)) (I' := 𝓘(ℂ, ℂ)) (b, x))
      exact DFunLike.congr_fun huniq (v, c)
    · have hc := (D.Y_mdiff j hyO).hasMFDerivAt.comp (b, x) hΨ.hasMFDerivAt
      have e : (Prod.snd : F.B × ℂ → ℂ) =ᶠ[𝓝 (b, x)] (D.Y j ∘ Ψ) := by
        filter_upwards [hN.mem_nhds hxN] with p hp
        exact (hsec p hp).2.2.symm
      have huniq := hasMFDerivAt_unique (hc.congr_of_eventuallyEq e)
        (hasMFDerivAt_snd (I := 𝓘(ℂ, BaseModel g n)) (I' := 𝓘(ℂ, ℂ)) (b, x))
      exact DFunLike.congr_fun huniq (v, c)
  exact key y hΨb

/-- The three equations of a tangent lift at a point of the node chart. -/
def LiftEq (j : Fin D.δ) (v : BaseModel g n) (u uy : Fin D.δ → ℂ → ℂ) (y : F.T)
    (h : TotalModel g n) : Prop :=
  (show BaseModel g n from
    mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y h) = v ∧
  (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y h) = -(u j (D.X j y)) ∧
  (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y h) = -(uy j (D.Y j y))

theorem liftEq_unique {j : Fin D.δ} {v : BaseModel g n} {u uy : Fin D.δ → ℂ → ℂ} {y : F.T}
    (hy : y ∈ D.O j) {h h' : TotalModel g n} (H : D.LiftEq j v u uy y h)
    (H' : D.LiftEq j v u uy y h') : h = h' := by
  have key : h - h' = 0 := by
    refine D.tangent_zero hy (h - h') ?_ ?_ ?_
    · show (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y) (h - h') = 0
      rw [map_sub]
      exact sub_eq_zero.2 (H.1.trans H'.1.symm)
    · show (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y) (h - h') = 0
      rw [map_sub]
      exact sub_eq_zero.2 (H.2.1.trans H'.2.1.symm)
    · show (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y) (h - h') = 0
      rw [map_sub]
      exact sub_eq_zero.2 (H.2.2.trans H'.2.2.symm)
  exact sub_eq_zero.1 key

/-- Existence of a lift at a smooth point of the central fibre. -/
theorem smooth_lift {v : BaseModel g n} {u uy : Fin D.δ → ℂ → ℂ} (hu : D.VFB u)
    (huy : D.VFB uy) (hdτ : ∀ j, D.dτ v j = 0) {j : Fin D.δ} {y : F.T} (hy : y ∈ D.O j)
    (hyb : F.F.proj y = b) (hne : D.X j y ≠ 0 ∨ D.Y j y ≠ 0) :
    ∃ h : TotalModel g n, D.LiftEq j v u uy y h := by
  have hprod : D.X j y * D.Y j y = 0 := by
    have h := D.hprod j y (D.O_subset j hy)
    rwa [hyb, D.hτb] at h
  have hτ0 : ∀ h : TotalModel g n,
      (show BaseModel g n from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y h) = v →
      D.X j y * (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y h) +
        D.Y j y * (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y h) = 0 := by
    intro h hp
    rw [D.tangent_product hy h]
    have hp' : (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y h :
        BaseModel g n) = v := hp
    have key : ∀ a : F.B, a = b →
        (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ j) a v) = 0 := by
      rintro a rfl
      exact hdτ j
    show (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ j) (F.F.proj y))
      (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y h) = (0 : ℂ)
    exact (congrArg _ hp').trans (key _ hyb)
  rcases hne with hx | hx
  · obtain ⟨h, hp, hX⟩ := D.branch_lift_x hy hyb hx v (-(u j (D.X j y)))
    have hY0 : D.Y j y = 0 := (mul_eq_zero.1 hprod).resolve_left hx
    refine ⟨h, hp, hX, ?_⟩
    have h0 := hτ0 h hp
    rw [hY0, zero_mul, add_zero] at h0
    rw [hY0, (huy j).2, neg_zero]
    exact (mul_eq_zero.1 h0).resolve_left hx
  · obtain ⟨h, hp, hY⟩ := D.branch_lift_y hy hyb hx v (-(uy j (D.Y j y)))
    have hX0 : D.X j y = 0 := (mul_eq_zero.1 hprod).resolve_right hx
    refine ⟨h, hp, ?_, hY⟩
    have h0 := hτ0 h hp
    rw [hX0, zero_mul, zero_add] at h0
    rw [hX0, (hu j).2, neg_zero]
    exact (mul_eq_zero.1 h0).resolve_left hx

/-- Near every point of the central node region the lift is the restriction of a holomorphic
expression in the preferred chart. -/
theorem local_lift {v : BaseModel g n} {u uy : Fin D.δ → ℂ → ℂ} (hu : D.VFB u)
    (huy : D.VFB uy) (hdτ : ∀ j, D.dτ v j = 0) {j : Fin D.δ} {y₀ : F.T} (hy₀ : y₀ ∈ D.O j)
    (hyb₀ : F.F.proj y₀ = b) :
    ∃ (U : Set F.T) (η : F.T → TotalModel g n), IsOpen U ∧ y₀ ∈ U ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω η U ∧
      ∀ y ∈ U, y ∈ D.O j → F.F.proj y = b →
        y ∈ (chartAt (TotalModel g n) y₀).source ∧
        ∃ h : TotalModel g n, D.LiftEq j v u uy y h ∧
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n)
            (chartAt (TotalModel g n) y₀) y h = η y := by
  set e := chartAt (TotalModel g n) y₀ with hedef
  set eB := chartAt (BaseModel g n) b with heBdef
  have he : e.MDifferentiable 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) :=
    mdifferentiable_chart y₀
  set W : Set (TotalModel g n) := e.target ∩ e.symm ⁻¹' (D.O j ∩ F.F.proj ⁻¹' eB.source)
    with hWdef
  have hWo : IsOpen W :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target
      ((D.hO j).inter (eB.open_source.preimage F.F.proj_continuous))
  set G1 : TotalModel g n → BaseModel g n := fun p => eB (F.F.proj (e.symm p)) with hG1def
  set G2 : TotalModel g n → ℂ := fun p => D.X j (e.symm p) with hG2def
  set G3 : TotalModel g n → ℂ := fun p => D.Y j (e.symm p) with hG3def
  have hsymm : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω e.symm W :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ, TotalModel g n)) (x := y₀)).mono inter_subset_left
  have hG1 : ContDiffOn ℂ ω G1 W := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    refine (contMDiffOn_chart (I := 𝓘(ℂ, BaseModel g n)) (x := b)).comp
      (F.hol.comp_contMDiffOn hsymm) ?_
    intro p hp
    exact hp.2.2
  have hG2 : ContDiffOn ℂ ω G2 W := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact (D.hX j).comp hsymm (fun p hp => D.O_subset j hp.2.1)
  have hG3 : ContDiffOn ℂ ω G3 W := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact (D.hY j).comp hsymm (fun p hp => D.O_subset j hp.2.1)
  set G : TotalModel g n → BaseModel g n × (ℂ × ℂ) := fun p => (G1 p, (G2 p, G3 p)) with hGdef
  have hG : ContDiffOn ℂ ω G W := hG1.prod (hG2.prod hG3)
  -- derivative of `G` at a central point, read through the chart
  have hchain : ∀ y ∈ e.source, y ∈ D.O j → F.F.proj y = b → ∀ h : TotalModel g n,
      fderiv ℂ G (e y) (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) e y h) =
        ((show BaseModel g n from
            mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y h),
          ((show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y h),
           (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y h))) := by
    intro y hys hyO hyb h
    have heyW : e y ∈ W := by
      refine ⟨e.map_source hys, ?_⟩
      show e.symm (e y) ∈ D.O j ∩ F.F.proj ⁻¹' eB.source
      rw [e.left_inv hys]
      refine ⟨hyO, ?_⟩
      show F.F.proj y ∈ eB.source
      rw [hyb]
      exact mem_chart_source _ b
    have hde := he.mdifferentiableAt hys
    have d1 : DifferentiableAt ℂ G1 (e y) :=
      ((hG1.contDiffAt (hWo.mem_nhds heyW)).differentiableAt le_top)
    have d2 : DifferentiableAt ℂ G2 (e y) :=
      ((hG2.contDiffAt (hWo.mem_nhds heyW)).differentiableAt le_top)
    have d3 : DifferentiableAt ℂ G3 (e y) :=
      ((hG3.contDiffAt (hWo.mem_nhds heyW)).differentiableAt le_top)
    have hGfd : fderiv ℂ G (e y) =
        (fderiv ℂ G1 (e y)).prod ((fderiv ℂ G2 (e y)).prod (fderiv ℂ G3 (e y))) := by
      rw [hGdef, DifferentiableAt.fderiv_prod d1 (d2.prod d3), DifferentiableAt.fderiv_prod d2 d3]
    have comp : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
        (f : F.T → E') (H : TotalModel g n → E'), DifferentiableAt ℂ H (e y) →
        (f =ᶠ[𝓝 y] fun z => H (e z)) →
        HasMFDerivAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E') f y
          ((fderiv ℂ H (e y)).comp
            (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) e y)) := by
      intro E' _ _ f H hH hf
      exact (hH.hasFDerivAt.hasMFDerivAt.comp y hde.hasMFDerivAt).congr_of_eventuallyEq hf
    have hsrc : ∀ᶠ z in 𝓝 y, z ∈ e.source := e.open_source.mem_nhds hys
    have h2 := comp (D.X j) G2 d2 (by
      filter_upwards [hsrc] with z hz
      simp only [hG2def, e.left_inv hz])
    have h3 := comp (D.Y j) G3 d3 (by
      filter_upwards [hsrc] with z hz
      simp only [hG3def, e.left_inv hz])
    have h1 := comp (fun z => eB (F.F.proj z)) G1 d1 (by
      filter_upwards [hsrc] with z hz
      simp only [hG1def, e.left_inv hz])
    have hB : HasMFDerivAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) (fun z => eB (F.F.proj z)) y
        ((ContinuousLinearMap.id ℂ (BaseModel g n)).comp
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y)) := by
      have hself : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) eB (F.F.proj y)
          (ContinuousLinearMap.id ℂ (BaseModel g n)) := by
        rw [hyb]
        exact hasMFDerivAt_chartAt_self (E := BaseModel g n) b
      exact hself.comp y (proj_mdiff (F := F) y).hasMFDerivAt
    have e1 := DFunLike.congr_fun (hasMFDerivAt_unique h1 hB) h
    have e2 := DFunLike.congr_fun (hasMFDerivAt_unique h2 (D.X_mdiff j hyO).hasMFDerivAt) h
    have e3 := DFunLike.congr_fun (hasMFDerivAt_unique h3 (D.Y_mdiff j hyO).hasMFDerivAt) h
    rw [hGfd]
    exact Prod.ext e1 (Prod.ext e2 e3)
  have hys₀ : y₀ ∈ e.source := mem_chart_source _ y₀
  set p₀ := e y₀ with hp₀def
  have hp₀W : p₀ ∈ W := by
    refine ⟨e.map_source hys₀, ?_⟩
    show e.symm (e y₀) ∈ D.O j ∩ F.F.proj ⁻¹' eB.source
    rw [e.left_inv hys₀]
    refine ⟨hy₀, ?_⟩
    show F.F.proj y₀ ∈ eB.source
    rw [hyb₀]
    exact mem_chart_source _ b
  -- the derivative at the centre is injective
  have hinj : Function.Injective (fderiv ℂ G p₀) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    set h : TotalModel g n := (he.mfderiv hys₀).symm w with hhdef
    have hew : mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) e y₀ h = w :=
      (he.mfderiv hys₀).apply_symm_apply w
    have hc := hchain y₀ hys₀ hy₀ hyb₀ h
    rw [hew, ← hp₀def, hw] at hc
    have h0 : h = 0 := D.tangent_zero hy₀ h (congrArg Prod.fst hc).symm
      (congrArg (fun q => q.2.1) hc).symm (congrArg (fun q => q.2.2) hc).symm
    rw [← hew, h0, map_zero]
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℂ G p₀).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  set L : BaseModel g n × (ℂ × ℂ) →L[ℂ] TotalModel g n := LinearMap.toContinuousLinearMap L₀
    with hLdef
  set A : TotalModel g n → (TotalModel g n →L[ℂ] TotalModel g n) :=
    fun p => L.comp (fderiv ℂ G p) with hAdef
  have hAcd : ContDiffOn ℂ ω A W :=
    contDiffOn_const.clm_comp (hG.fderiv_of_isOpen hWo le_top)
  have hA0 : A p₀ = 1 := by
    refine ContinuousLinearMap.ext fun w => ?_
    exact LinearMap.congr_fun hL₀ w
  set W' : Set (TotalModel g n) := W ∩ A ⁻¹' {T | IsUnit T} with hW'def
  have hW'o : IsOpen W' := hAcd.continuousOn.isOpen_inter_preimage hWo Units.isOpen
  have hp₀W' : p₀ ∈ W' := by
    refine ⟨hp₀W, ?_⟩
    show IsUnit (A p₀)
    rw [hA0]
    exact isUnit_one
  set η : TotalModel g n → BaseModel g n × (ℂ × ℂ) :=
    fun p => (v, (-(u j (G2 p)), -(uy j (G3 p)))) with hηdef
  have hηcd : ContDiffOn ℂ ω η W := by
    refine contDiffOn_const.prod (ContDiffOn.prod ?_ ?_)
    · refine (((hu j).1.contDiffOn isOpen_ball).comp hG2 ?_).neg
      intro p hp
      exact mem_ball_zero_iff.2 (D.work_bound hp.2.1).1
    · refine (((huy j).1.contDiffOn isOpen_ball).comp hG3 ?_).neg
      intro p hp
      exact mem_ball_zero_iff.2 (D.work_bound hp.2.1).2
  set ξ : TotalModel g n → TotalModel g n := fun p => Ring.inverse (A p) (L (η p)) with hξdef
  have hξcd : ContDiffOn ℂ ω ξ W' := by
    have hinv : ContDiffOn ℂ ω (fun p => Ring.inverse (A p)) W' := by
      intro p hp
      obtain ⟨T, hT⟩ := hp.2
      have h1 : ContDiffAt ℂ ω Ring.inverse (A p) := by
        rw [← hT]
        exact contDiffAt_ring_inverse ℂ T
      exact h1.comp_contDiffWithinAt p ((hAcd p hp.1).mono inter_subset_left)
    exact hinv.clm_apply (contDiffOn_const.clm_apply (hηcd.mono inter_subset_left))
  -- the equation at smooth points
  have hsmooth : ∀ p ∈ W', F.F.proj (e.symm p) = b →
      (D.X j (e.symm p) ≠ 0 ∨ D.Y j (e.symm p) ≠ 0) → fderiv ℂ G p (ξ p) = η p := by
    intro p hp hpb hne
    have hzs : e.symm p ∈ e.source := e.map_target hp.1.1
    have hzO : e.symm p ∈ D.O j := hp.1.2.1
    have hez : e (e.symm p) = p := e.right_inv hp.1.1
    obtain ⟨h, H⟩ := D.smooth_lift hu huy hdτ hzO hpb hne
    set w : TotalModel g n :=
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) e (e.symm p) h with hwdef
    have hc : fderiv ℂ G p w = η p := by
      have hc' := hchain (e.symm p) hzs hzO hpb h
      rw [← hwdef, hez] at hc'
      rw [hc']
      exact Prod.ext H.1 (Prod.ext H.2.1 H.2.2)
    have hAw : A p w = L (η p) := by
      show L (fderiv ℂ G p w) = L (η p)
      rw [hc]
    have hw : w = ξ p := by
      show w = Ring.inverse (A p) (L (η p))
      rw [← hAw]
      have h1 : Ring.inverse (A p) * A p = 1 := Ring.inverse_mul_cancel _ hp.2
      exact (DFunLike.congr_fun h1 w).symm
    rw [← hw]
    exact hc
  have hall : ∀ p ∈ W', F.F.proj (e.symm p) = b → fderiv ℂ G p (ξ p) = η p := by
    intro p hp hpb
    by_cases hne : D.X j (e.symm p) ≠ 0 ∨ D.Y j (e.symm p) ≠ 0
    · exact hsmooth p hp hpb hne
    · push_neg at hne
      set z := e.symm p with hzdef
      have hzs : z ∈ e.source := e.map_target hp.1.1
      have hzO : z ∈ D.O j := hp.1.2.1
      have hez : e z = p := e.right_inv hp.1.1
      set γ : ℂ → F.T := fun t => D.Z j b t 0 with hγdef
      have hγ0 : γ 0 = z := by
        have h := D.work_inverse_left hzO
        rwa [hpb, hne.1, hne.2] at h
      have hR : (0 : ℝ) < D.δrPlus := D.hδr.trans D.hδr_lt
      have hγc : ContinuousAt γ 0 :=
        (D.branch_smooth_x j).continuousOn.continuousAt (ball_mem_nhds _ hR)
      have hqc : ContinuousAt (fun t => e (γ t)) 0 := by
        have h1 : ContinuousAt e (γ 0) := by
          rw [hγ0]
          exact e.continuousAt hzs
        exact h1.comp hγc
      have hq0 : e (γ 0) = p := by rw [hγ0, hez]
      have hsrc : ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ e.source := by
        refine hγc.preimage_mem_nhds ?_
        rw [hγ0]
        exact e.open_source.mem_nhds hzs
      have hW'q : ∀ᶠ t in 𝓝 (0 : ℂ), e (γ t) ∈ W' := by
        refine hqc.preimage_mem_nhds ?_
        rw [hq0]
        exact hW'o.mem_nhds hp
      have heq : (fun t => fderiv ℂ G (e (γ t)) (ξ (e (γ t)))) =ᶠ[𝓝[≠] (0 : ℂ)]
          fun t => η (e (γ t)) := by
        filter_upwards [nhdsWithin_le_nhds hsrc, nhdsWithin_le_nhds hW'q,
          nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) D.hδr), self_mem_nhdsWithin]
          with t hts htW htr ht0
        have hinvt := D.work_inverse j b D.hbVn t 0 (mem_ball_zero_iff.1 htr)
          (by simpa using D.hδr) (by rw [mul_zero, D.hτb])
        have hback : e.symm (e (γ t)) = γ t := e.left_inv hts
        refine hsmooth _ htW ?_ (Or.inl ?_)
        · rw [hback]
          exact hinvt.2.1
        · rw [hback]
          show D.X j (D.Z j b t 0) ≠ 0
          rw [hinvt.2.2.1]
          exact ht0
      have c1 : ContinuousOn (fun q => fderiv ℂ G q (ξ q)) W' :=
        ((hG.continuousOn_fderiv_of_isOpen hWo le_top).mono inter_subset_left).clm_apply
          hξcd.continuousOn
      have c2 : ContinuousOn η W' := (hηcd.continuousOn).mono inter_subset_left
      have c1' : ContinuousAt (fun q => fderiv ℂ G q (ξ q)) (e (γ 0)) := by
        rw [hq0]
        exact c1.continuousAt (hW'o.mem_nhds hp)
      have c2' : ContinuousAt η (e (γ 0)) := by
        rw [hq0]
        exact c2.continuousAt (hW'o.mem_nhds hp)
      have t1 : Tendsto (fun t => fderiv ℂ G (e (γ t)) (ξ (e (γ t)))) (𝓝[≠] (0 : ℂ))
          (𝓝 (fderiv ℂ G (e (γ 0)) (ξ (e (γ 0))))) :=
        (c1'.comp_of_eq hqc rfl).tendsto.mono_left nhdsWithin_le_nhds
      have t2 : Tendsto (fun t => η (e (γ t))) (𝓝[≠] (0 : ℂ)) (𝓝 (η (e (γ 0)))) :=
        (c2'.comp_of_eq hqc rfl).tendsto.mono_left nhdsWithin_le_nhds
      have := tendsto_nhds_unique (t1.congr' heq) t2
      rwa [hq0] at this
  refine ⟨e.source ∩ e ⁻¹' W', fun y => ξ (e y),
    e.continuousOn.isOpen_inter_preimage e.open_source hW'o, ⟨hys₀, hp₀W'⟩, ?_, ?_⟩
  · have h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω ξ W' :=
      contMDiffOn_iff_contDiffOn.2 hξcd
    exact h1.comp ((contMDiffOn_chart (I := 𝓘(ℂ, TotalModel g n)) (x := y₀)).mono
      inter_subset_left) (fun y hy => hy.2)
  · intro y hy hyO hyb
    have hys : y ∈ e.source := hy.1
    refine ⟨hys, (he.mfderiv hys).symm (ξ (e y)), ?_, (he.mfderiv hys).apply_symm_apply _⟩
    set h : TotalModel g n := (he.mfderiv hys).symm (ξ (e y)) with hhdef
    have hew : mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) e y h = ξ (e y) :=
      (he.mfderiv hys).apply_symm_apply _
    have hc := hchain y hys hyO hyb h
    have hsym : e.symm (e y) = y := e.left_inv hys
    have ha := hall (e y) hy.2 (by rw [hsym]; exact hyb)
    rw [hew, ha] at hc
    have h2 : G2 (e y) = D.X j y := by simp only [hG2def, hsym]
    have h3 : G3 (e y) = D.Y j y := by simp only [hG3def, hsym]
    refine ⟨(congrArg Prod.fst hc).symm, ?_, ?_⟩
    · refine (congrArg (fun q => q.2.1) hc).symm.trans ?_
      show -(u j (G2 (e y))) = -(u j (D.X j y))
      rw [h2]
    · refine (congrArg (fun q => q.2.2) hc).symm.trans ?_
      show -(uy j (G3 (e y))) = -(uy j (D.Y j y))
      rw [h3]

end WorkingCover

/-- The trivialization of the tangent bundle is the derivative of the preferred chart. -/
theorem tangent_trivialization_eq (y₀ y : F.T) (hy : y ∈ (chartAt (TotalModel g n) y₀).source)
    (w : TotalModel g n) :
    (trivializationAt (TotalModel g n) (TangentSpace 𝓘(ℂ, TotalModel g n)) y₀ ⟨y, w⟩).2 =
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) (chartAt (TotalModel g n) y₀) y w := by
  have hd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n)
      (chartAt (TotalModel g n) y₀) y :=
    (mdifferentiable_chart y₀).mdifferentiableAt hy
  rw [hd.mfderiv]
  rfl

/-- Local tangent lifts on the central node region: injectivity of the coordinate differential and
existence of a holomorphic tangent section solving the base and both coordinate equations. -/
theorem node_lift_facts (D : WorkingCover F b) :
    (∀ j (y : F.T), y ∈ D.O j → F.F.proj y = b →
      ∀ h : TotalModel g n,
        (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y h) = 0 →
        (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y h) = 0 →
        (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y h) = 0 → h = 0) ∧
    (∀ (v : BaseModel g n) (u uy : Fin D.δ → ℂ → ℂ), D.VFB u → D.VFB uy → (∀ j, D.dτ v j = 0) →
      ∀ j, ∃ ξ : F.T → TotalModel g n,
        ContMDiffOn 𝓘(ℂ, TotalModel g n) (𝓘(ℂ, TotalModel g n)).tangent ω
          (fun y => (⟨y,ξ y⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T))
          (D.O j ∩ F.F.proj ⁻¹' {b}) ∧
        ∀ y ∈ D.O j, F.F.proj y = b →
          (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y (ξ y)) = v ∧
          (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X j) y (ξ y)) = -(u j (D.X j y)) ∧
          (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y j) y (ξ y)) = -(uy j (D.Y j y))) := by
  refine ⟨fun j y hy _ h hp hx hy' => D.tangent_zero hy h hp hx hy',
    fun v u uy hu huy hdτ j => ?_⟩
  classical
  have hex : ∀ y, y ∈ D.O j → F.F.proj y = b → ∃ h, D.LiftEq j v u uy y h := by
    intro y hy hyb
    obtain ⟨U, η, -, hyU, -, hU⟩ := D.local_lift hu huy hdτ hy hyb
    obtain ⟨-, h, hh, -⟩ := hU y hyU hy hyb
    exact ⟨h, hh⟩
  let ξ : F.T → TotalModel g n := fun y =>
    if hy : y ∈ D.O j ∧ F.F.proj y = b then (hex y hy.1 hy.2).choose else 0
  have hξ : ∀ y, y ∈ D.O j → F.F.proj y = b → D.LiftEq j v u uy y (ξ y) := by
    intro y hy hyb
    have he : ξ y = (hex y hy hyb).choose := dif_pos ⟨hy, hyb⟩
    rw [he]
    exact (hex y hy hyb).choose_spec
  refine ⟨ξ, ?_, fun y hy hyb => hξ y hy hyb⟩
  intro y₀ hy₀
  obtain ⟨U, η, hUo, hyU, hη, hU⟩ := D.local_lift hu huy hdτ hy₀.1 hy₀.2
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_id, ?_⟩
  have hval : ∀ y ∈ U, y ∈ D.O j ∩ F.F.proj ⁻¹' {b} →
      (trivializationAt (TotalModel g n) (TangentSpace 𝓘(ℂ, TotalModel g n)) y₀ ⟨y, ξ y⟩).2 =
        η y := by
    intro y hyU' hyS
    obtain ⟨hys, h, hh, hm⟩ := hU y hyU' hyS.1 hyS.2
    have he : ξ y = h := D.liftEq_unique hyS.1 (hξ y hyS.1 hyS.2) hh
    rw [tangent_trivialization_eq y₀ y hys, he]
    exact hm
  have hη' : ContMDiffWithinAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω η
      (D.O j ∩ F.F.proj ⁻¹' {b}) y₀ :=
    (hη.contMDiffAt (hUo.mem_nhds hyU)).contMDiffWithinAt
  refine hη'.congr_of_eventuallyEq ?_ (hval y₀ hyU hy₀)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hyU), self_mem_nhdsWithin]
    with y hyU' hyS
  exact hval y hyU' hyS

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

end
