import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalCoordinates

/-!
# Actual periodicity, the central frame and the vanishing residual

Pardon, arXiv:1309.2370v6, §C.11.4.  The exponential coordinates `e` of the orbit are periodic of
period one in time, hence so are the vertical derivative `∂₍v₎e`, the genuine time derivative
`∂ₜe`, the coefficient `C = (∂₍v₎e)⁻¹ J (∂₍v₎e)` and the residual
`R₀ = (∂₍v₎e)⁻¹ J (∂ₜe - X_H)` of the pulled back Floer equation, on the whole ball `‖v‖ < ρ`.
Only the chain rule for the time translation `t ↦ t + 1` is used; no choice of a chart, and no
local constancy of the preferred charts, enters.

At the centre `v = 0` the vertical derivative is the given frame of the orbit, so it is
bijective, the coefficient is `L t = frame t ⁻¹ J frame t`, and the residual vanishes because
the centre curve of the chart is the Hamiltonian trajectory through `γ 0`.
-/

noncomputable section

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

section Auxiliary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [TopologicalSpace F] {I : ModelWithCorners ℝ E F}
  {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The frame of the orbit, read as an equivalence of `V` onto the model space. -/
def orbitFrameE {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M}
    {H : ℝ → M → ℝ} {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (t : ℝ) : V ≃L[ℝ] E := G.frame t

/-- §C.11.4.  The vertical derivative of a periodic exponential chart is periodic: the chart at
time `t + 1` is the chart at time `t`. -/
theorem expChart_vertical_periodic (e : ℝ → V → M) (hper : Function.Periodic e 1) (v : V)
    (t : ℝ) : vertDeriv I (e (t + 1)) v = vertDeriv I (e t) v := by
  rw [hper t]

/-- §C.11.4.  The genuine time derivative of a periodic exponential chart is periodic.  Only the
chain rule for the translation `t ↦ t + 1`, whose derivative is the identity, enters. -/
theorem expChart_timeDeriv_periodic [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (e : ℝ → V → M) (ρ : ℝ)
    (hs : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (Function.uncurry e) {p | ‖p.2‖ < ρ})
    (hper : Function.Periodic e 1) {z : V} (hz : ‖z‖ < ρ) (t : ℝ) :
    curveVel I (fun s => e s z) (t + 1) = curveVel I (fun s => e s z) t := by
  have hf := mdifferentiableAt_time e ρ hs (t := t + 1) hz
  have hadd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + 1) t :=
    (differentiableAt_id.add_const (1 : ℝ)).mdifferentiableAt
  have hcomp := mfderiv_comp t hf hadd
  have heq : (fun s => e s z) ∘ (fun s : ℝ => s + 1) = fun s => e s z :=
    funext fun s => congrFun (hper s) z
  have hd : fderiv ℝ (fun s : ℝ => s + 1) t = ContinuousLinearMap.id ℝ ℝ := by
    rw [fderiv_add_const, fderiv_id']
  rw [heq, mfderiv_eq_fderiv (f := fun s : ℝ => s + 1), hd] at hcomp
  exact (DFunLike.congr_fun hcomp (1 : ℝ)).symm

/-- §C.11.4.  The coefficient `C = (∂₍v₎e)⁻¹ J (∂₍v₎e)` of a periodic exponential chart is
periodic on the whole parameter ball. -/
theorem expChart_coef_periodic (J : AlmostComplexStructure I M) (e : ℝ → V → M)
    (hper : Function.Periodic e 1) (t : ℝ) (z : V) :
    coefK J e (t + 1, z) = coefK J e (t, z) := by
  unfold coefK
  rw [hper t]

/-- §C.11.4.  The residual `R₀ = (∂₍v₎e)⁻¹ J (∂ₜe - X_H)` of a periodic exponential chart is
periodic on the whole parameter ball; the Hamiltonian is periodic as well. -/
theorem expChart_residual_periodic [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (σ : SymplecticStructure I M) (J : AlmostComplexStructure I M) (H : ℝ → M → ℝ)
    (hH : Function.Periodic H 1) (e : ℝ → V → M) (ρ : ℝ)
    (hs : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (Function.uncurry e) {p | ‖p.2‖ < ρ})
    (hper : Function.Periodic e 1) {z : V} (hz : ‖z‖ < ρ) (t : ℝ) :
    coefR σ J H e (t + 1, z) = coefR σ J H e (t, z) := by
  have hvel := expChart_timeDeriv_periodic e ρ hs hper hz t
  unfold coefR hamField
  rw [hper t, hvel, hH t]

end Auxiliary

/-- **Periodicity and the centre of the pulled back coefficients** (Pardon, §C.11.4).

`vertical` is the vertical derivative `∂₍v₎e`, `timeDeriv` the genuine time derivative `∂ₜe`,
`C` the coefficient and `R₀` the residual of the Floer equation in the exponential coordinates,
and `L` the same coefficient computed from the frame of the orbit. -/
theorem energyPulledPeriodAndCentre
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ) :
    let vertical : ℝ × V → V →L[ℝ] E := fun p => mfderiv 𝓘(ℝ,V) I (e p.1) p.2
    let timeDeriv : ℝ × V → E := fun p => mfderiv 𝓘(ℝ,ℝ) I (fun t => e t p.2) p.1 (1 : ℝ)
    let C : ℝ × V → V →L[ℝ] V := fun p =>
      (vertical p).inverse.comp ((J.endo (e p.1 p.2)).comp (vertical p))
    let R₀ : ℝ × V → V := fun p =>
      (vertical p).inverse (J.endo (e p.1 p.2) (timeDeriv p - (show E from hamiltonianField σ (H p.1) (e p.1 p.2))))
    let L : ℝ → V →L[ℝ] V := fun t => (G.frame t).symm.toContinuousLinearMap.comp
      ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)
    (∀ v : V, ‖v‖ < ρ →
      Function.Periodic (fun t : ℝ => vertical (t,v)) 1 ∧
      Function.Periodic (fun t : ℝ => timeDeriv (t,v)) 1 ∧
      Function.Periodic (fun t : ℝ => C (t,v)) 1 ∧
      Function.Periodic (fun t : ℝ => R₀ (t,v)) 1) ∧
    (∀ t : ℝ, Function.Bijective (vertical (t,0)) ∧ C (t,0) = L t ∧ R₀ (t,0) = 0) := by
  intro vertical timeDeriv C R₀ L
  haveI : I.Boundaryless := ⟨hI⟩
  haveI := σ.manifold
  haveI := σ.finite
  obtain ⟨_hρ, hper, hs, hat⟩ := he
  -- at the centre of the ball the vertical derivative is the given frame
  have hext : ∀ (t : ℝ) (v : V), mfderiv 𝓘(ℝ, V) I (e t) 0 v = (G.frame t v : E) := by
    intro t v
    have h := congrArg (fun w : TangentBundle I M => (show E from w.2)) ((hat t).2.2 v)
    exact h
  -- hence it is bijective
  have hbij : ∀ t : ℝ, Function.Bijective (mfderiv 𝓘(ℝ, V) I (e t) 0) := by
    intro t
    exact ⟨fun a b hab => (G.frame t).injective
        ((hext t a).symm.trans (hab.trans (hext t b))),
      fun w => ⟨(G.frame t).symm w,
        (hext t ((G.frame t).symm w)).trans ((G.frame t).apply_symm_apply w)⟩⟩
  -- and its inverse is the inverse frame
  have hinv : ∀ (t : ℝ) (y : E),
      (mfderiv 𝓘(ℝ, V) I (e t) 0).inverse y = (G.frame t).symm y := by
    intro t y
    have hA : ((orbitFrameE G t) : V →L[ℝ] E) = mfderiv 𝓘(ℝ, V) I (e t) 0 :=
      ContinuousLinearMap.ext fun v => (hext t v).symm
    have h1 : (mfderiv 𝓘(ℝ, V) I (e t) 0).inverse
        = ((orbitFrameE G t).symm : E →L[ℝ] V) := by
      rw [← hA]
      exact ContinuousLinearMap.inverse_equiv _
    have h2 : ((orbitFrameE G t).symm : E →L[ℝ] V) y = (orbitFrameE G t).symm y := rfl
    have h3 : (orbitFrameE G t).symm y = (G.frame t).symm y := rfl
    exact (DFunLike.congr_fun h1 y).trans (h2.trans h3)
  -- the coefficient at the centre
  have hC : ∀ t : ℝ,
      coefK J e (t, 0) = (G.frame t).symm.toContinuousLinearMap.comp
        ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap) := by
    intro t
    apply ContinuousLinearMap.ext
    intro w
    have e1 : (mfderiv 𝓘(ℝ, V) I (e t) 0) w = (G.frame t) w := hext t w
    have e2 : J.endo (e t 0) ((mfderiv 𝓘(ℝ, V) I (e t) 0) w)
        = J.endo (γ t) ((G.frame t) w) := by
      rw [e1, (hat t).1]
    have h1 : (mfderiv 𝓘(ℝ, V) I (e t) 0).inverse
        = ((orbitFrameE G t).symm : E →L[ℝ] V) := by
      have hA : ((orbitFrameE G t) : V →L[ℝ] E) = mfderiv 𝓘(ℝ, V) I (e t) 0 :=
        ContinuousLinearMap.ext fun v => (hext t v).symm
      rw [← hA]
      exact ContinuousLinearMap.inverse_equiv _
    have h2 : ((orbitFrameE G t).symm : E →L[ℝ] V) (J.endo (γ t) ((G.frame t) w))
        = (G.frame t).symm (J.endo (γ t) ((G.frame t) w)) := rfl
    show (mfderiv 𝓘(ℝ, V) I (e t) 0).inverse
        (J.endo (e t 0) ((mfderiv 𝓘(ℝ, V) I (e t) 0) w))
      = (G.frame t).symm ((J.endo (γ t)) ((G.frame t) w))
    rw [e2]
    exact (DFunLike.congr_fun h1 _).trans h2
  -- the residual at the centre
  have hR : ∀ t : ℝ, coefR σ J H e (t, 0) = 0 := by
    intro t
    have hf : (fun s => e s 0) = fun r => G.flow r (γ 0) :=
      funext fun s => ((hat s).1).trans (G.trajectory s).symm
    have hx : G.flow t (γ 0) = e t 0 := (G.trajectory t).trans ((hat t).1).symm
    have hv : curveVel I (fun s => e s 0) t = hamField σ H t (e t 0) := by
      have h1 : curveVel I (fun s => e s 0) t = curveVel I (fun r => G.flow r (γ 0)) t := by
        rw [hf]
      have h2 : curveVel I (fun r => G.flow r (γ 0)) t = hamField σ H t (G.flow t (γ 0)) :=
        G.ode t (γ 0) (G.along t)
      rw [h1, h2, hx]
    show (mfderiv 𝓘(ℝ, V) I (e t) 0).inverse
      (J.endo (e t 0) (curveVel I (fun s => e s 0) t - hamField σ H t (e t 0))) = 0
    rw [hv]
    simp
  exact ⟨fun v hv => ⟨fun t => expChart_vertical_periodic e hper v t,
      fun t => expChart_timeDeriv_periodic e ρ hs hper hv t,
      fun t => expChart_coef_periodic J e hper t v,
      fun t => expChart_residual_periodic σ J H G.hPeriodic e ρ hs hper hv t⟩,
    fun t => ⟨hbij t, hC t, hR t⟩⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

end
