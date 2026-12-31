import ImplicitAtlas.Specs.Full.GW.SliceHomeoStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Aux
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Local
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Graph
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Zero
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Charts

/-!
# Persistence of the transversality of the slice divisor

Near the slice centre, a fibre of a nearby solution meets the auxiliary divisor at most once
close to each central intersection point. The solutions are read on the local fibre
coordinate, where they solve a perturbed Cauchy–Riemann equation with smooth right hand side;
Gromov's graph trick gives `C¹` convergence, and the transverse zero stays unique.
-/

noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff Topology
open Filter Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.EL (BallModel)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Persist

set_option maxHeartbeats 1000000

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} (S : Slice a)

theorem mfderiv_point {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (χ : X → E')
    {x y : X} (e : x = y) (u : V) :
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') χ x u : E') = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') χ y u := by
  subst e; rfl

/-- The map of a solution, extended to the whole total space. -/
def ev (x₀ : X) (t : AN.GWTuple S.input) : S.P.T → X :=
  Function.extend (fun c : S.P.F.fibre t.base => (c : S.P.T)) (fun c => t.map c) (fun _ => x₀)

theorem ev_apply (x₀ : X) (t : AN.GWTuple S.input) (c : S.P.F.fibre t.base) :
    ev S x₀ t c.val = t.map c := by
  unfold ev
  exact Function.Injective.extend_apply
    (f := fun c : S.P.F.fibre t.base => (c : S.P.T)) Subtype.val_injective _ _ c

theorem value_congr (e : S.E) (p p' : Fin (∑ i, (α i).r) → S.P.T) (c c' : S.P.T)
    (hp : p = p') (hc : c = c') (x x' : X) (hx : x = x')
    (h : S.P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) p c)
    (h' : S.P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) p' c')
    (v : S.P.F.vertical 𝓘(ℝ, BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) c)
    (v' : S.P.F.vertical 𝓘(ℝ, BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) c')
    (hv : @Eq (TotalModel g (n+S.stab.ℓ)) v.val v'.val) :
    (S.lam.value e ⟨(p, c), h⟩ x v : V) = S.lam.value e ⟨(p', c'), h'⟩ x' v' := by
  subst hp hc hx
  obtain rfl : v = v' := Subtype.ext hv
  rfl

theorem pullback_smooth (e : S.E) (s : S.P.B) (t : Fin (∑ i, (α i).r) → S.P.T)
    (ht : ∀ i, t i ∈ S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) ∧ S.P.F.proj (t i) = s)
    (z : (S.P.geom.norm s).surface.carrier) (x : X) (v : TangentSpace 𝓘(ℝ, ℂ) z)
    (hc : ((S.P.geom.norm s).ν z).val ∈ S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ))) :
    S.lam.pullback e s t ht z x v =
      S.lam.value e ⟨(t, ((S.P.geom.norm s).ν z).val),
        ⟨hc, fun i => ⟨(ht i).1, (ht i).2.trans ((S.P.geom.norm s).ν z).property.symm⟩⟩⟩ x
        ((S.P.geom.norm s).dν z v) := by
  unfold AN.NodalPerturbation.pullback
  exact dif_pos hc

/-- The solution `t` read in the fibre coordinate at the base value `b` and in the chart `c`
of the target. -/
def discMap (x₀ : X) (t : AN.GWTuple S.input)
    (Pm : ℂ × BaseModel g (n+S.stab.ℓ) → S.P.T) (b : BaseModel g (n+S.stab.ℓ)) {k : ℕ}
    (c : ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Chart J k) : ℂ → BallModel k :=
  fun ζ => c.χ (ev S x₀ t (Pm (ζ, b)))

set_option maxHeartbeats 8000000 in
theorem fibre_eq (hhol : atlas.Holomorphic) (x₀ : X) (t : AN.GWTuple S.input)
    (ht : t.IsModuliPoint S.input)
    (U : Set (ℂ × BaseModel g (n+S.stab.ℓ))) (hU : IsOpen U)
    (Pm : ℂ × BaseModel g (n+S.stab.ℓ) → S.P.T)
    (Nb : Set S.P.T) (hN : IsOpen Nb) (Z : S.P.T → ℂ)
    (β₀ : PartialHomeomorph S.P.B (BaseModel g (n+S.stab.ℓ)))
    (hfib : ∀ u ∈ U, Pm u ∈ Nb ∧ u.2 ∈ β₀.target ∧ S.P.F.proj (Pm u) = β₀.symm u.2 ∧
      Z (Pm u) = u.1)
    (hback : ∀ q ∈ Nb, S.P.F.proj q ∈ β₀.source ∧ (Z q, β₀ (S.P.F.proj q)) ∈ U ∧
      Pm (Z q, β₀ (S.P.F.proj q)) = q)
    (hsl : Nb ⊆ S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)))
    (hZ : ContMDiffOn 𝓘(ℂ, TotalModel g (n+S.stab.ℓ)) 𝓘(ℂ, ℂ) ω Z Nb)
    (hinj : ∀ q ∈ Nb, ∀ v : TangentSpace 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) q,
      v ∈ S.P.F.vertical 𝓘(ℝ, BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) q →
      mfderiv 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) 𝓘(ℝ, ℂ) Z q v = 0 → v = 0)
    (hPm : ContMDiffOn 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) ∞ Pm U)
    {k : ℕ} (c : ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Chart J k) (ζ0 : ℂ)
    (hbs : t.base ∈ β₀.source) (hu : (ζ0, β₀ t.base) ∈ U)
    (w0 : (S.P.geom.norm t.base).surface.carrier)
    (hw0 : ((S.P.geom.norm t.base).ν w0).val = Pm (ζ0, β₀ t.base))
    (hW : t.map ((S.P.geom.norm t.base).ν w0) ∈ c.W) :
    ContDiffAt ℝ ∞ (discMap S x₀ t Pm (β₀ t.base) c) ζ0 ∧
    (∃ c0 : ℂ, c0 ≠ 0 ∧ ∀ v : ℂ,
      (fderiv ℝ (discMap S x₀ t Pm (β₀ t.base) c) ζ0 v : BallModel k) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ (t.map ((S.P.geom.norm t.base).ν w0))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun w => t.map ((S.P.geom.norm t.base).ν w)) w0
            (v * c0))) ∧
    ∃ (h : S.P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) (fun i => (t.pts i).val) (Pm (ζ0, β₀ t.base)))
      (v : S.P.F.vertical 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) (Pm (ζ0, β₀ t.base))),
      @Eq (TotalModel g (n+S.stab.ℓ)) v.val
        (mfderiv 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) Pm
          (ζ0, β₀ t.base) ((1:ℂ), (0 : BaseModel g (n+S.stab.ℓ)))) ∧
      fderiv ℝ (discMap S x₀ t Pm (β₀ t.base) c) ζ0 1 +
          c.j (discMap S x₀ t Pm (β₀ t.base) c ζ0)
            (fderiv ℝ (discMap S x₀ t Pm (β₀ t.base) c) ζ0 Complex.I) =
        (-2 : ℝ) • (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ
          (t.map ((S.P.geom.norm t.base).ν w0))
          (S.lam.value t.param ⟨(fun i => (t.pts i).val, Pm (ζ0, β₀ t.base)), h⟩
            (t.map ((S.P.geom.norm t.base).ν w0)) v) : BallModel k) := by
  obtain ⟨hpts, hsm, -, -, -, -, heq⟩ := ht
  have hq0N : Pm (ζ0, β₀ t.base) ∈ Nb := (hfib _ hu).1
  -- the normalization is holomorphic
  have hholν : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n+S.stab.ℓ)) ω
      (fun z => ((S.P.geom.norm t.base).ν z).val) := by
    obtain ⟨x, hx⟩ := S.fromAtlas
    have key : ∀ (P : CurvePatch g (n+S.stab.ℓ)),
        P = atlas.charts g (n+S.stab.ℓ) S.stab.range_ok x → ∀ b : P.B,
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n+S.stab.ℓ)) ω
          (fun z => ((P.geom.norm b).ν z).val) :=
      fun P hP => hP ▸ fun b => hhol g (n+S.stab.ℓ) S.stab.range_ok x b
    exact key S.P hx t.base
  obtain ⟨q, hqdef⟩ : ∃ q : ℂ → S.P.T,
      q = (fun z => ((S.P.geom.norm t.base).ν z).val) ∘ (chartAt ℂ w0).symm := ⟨_, rfl⟩
  obtain ⟨κ0, hκ0def⟩ : ∃ κ0 : ℂ → ℂ, κ0 = Z ∘ q := ⟨_, rfl⟩
  have hx0 : chartAt ℂ w0 w0 ∈ (chartAt ℂ w0).target := mem_chart_target ℂ w0
  have hleft : (chartAt ℂ w0).symm (chartAt ℂ w0 w0) = w0 :=
    (chartAt ℂ w0).left_inv (mem_chart_source ℂ w0)
  have hq0' : q (chartAt ℂ w0 w0) = Pm (ζ0, β₀ t.base) := by
    rw [hqdef]
    simp only [Function.comp_apply, hleft]
    exact hw0
  have hqx : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n+S.stab.ℓ)) ω q (chartAt ℂ w0 w0) := by
    rw [hqdef]
    exact hholν.contMDiffAt.comp _ (contMDiffOn_chart_symm.contMDiffAt
      ((chartAt ℂ w0).open_target.mem_nhds hx0))
  have hqN : q (chartAt ℂ w0 w0) ∈ Nb := by rw [hq0']; exact hq0N
  have hκ : ContDiffAt ℂ ω κ0 (chartAt ℂ w0 w0) := by
    rw [← contMDiffAt_iff_contDiffAt, hκ0def]
    exact (hZ.contMDiffAt (hN.mem_nhds hqN)).comp _ hqx
  -- the real derivative of the fibre coordinate is injective
  have hσr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ w0).symm (chartAt ℂ w0 w0) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt ℂ w0).open_target.mem_nhds hx0)
  have hνr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) ∞
      (fun z => ((S.P.geom.norm t.base).ν z).val) := (S.P.geom.norm t.base).smooth
  have hqr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) ∞ q (chartAt ℂ w0 w0) := by
    rw [hqdef]
    exact hνr.contMDiffAt.comp _ hσr
  have hZr : ContMDiffAt 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ Z
      (q (chartAt ℂ w0 w0)) :=
    (Local.realOfComplex hZ).contMDiffAt (hN.mem_nhds hqN)
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hqchain : ∀ v : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) q (chartAt ℂ w0 w0) v :
          TotalModel g (n+S.stab.ℓ)) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ))
          (fun z => ((S.P.geom.norm t.base).ν z).val) w0 v := by
    intro v
    have h2 := hqr.mdifferentiableAt h1le
    rw [hqdef] at h2 ⊢
    exact Aux.mfderiv_comp_chart_symm _ w0 (hνr.contMDiffAt.mdifferentiableAt h1le) h2 v
  have hκinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ0 (chartAt ℂ w0 w0)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hκ0def, mfderiv_comp _ (hZr.mdifferentiableAt h1le) (hqr.mdifferentiableAt h1le)] at hv
    have hv' : mfderiv 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) 𝓘(ℝ, ℂ) Z (q (chartAt ℂ w0 w0))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) q (chartAt ℂ w0 w0) v) = 0 := hv
    have hvert : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) q (chartAt ℂ w0 w0) v :
        TotalModel g (n+S.stab.ℓ)) ∈ S.P.F.vertical 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) (q (chartAt ℂ w0 w0)) := by
      rw [hqchain, hq0', ← hw0]
      exact (S.P.geom.norm t.base).vertical w0 v
    have h0 := hinj _ hqN _ hvert hv'
    have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) q (chartAt ℂ w0 w0) v :
        TotalModel g (n+S.stab.ℓ)) = 0 := h0
    rw [hqchain] at h1
    exact (injective_iff_map_eq_zero _).1 ((S.P.geom.norm t.base).immersion w0) v h1
  have hκd : DifferentiableAt ℂ κ0 (chartAt ℂ w0 w0) := hκ.differentiableAt le_top
  have hd0 : deriv κ0 (chartAt ℂ w0 w0) ≠ 0 := by
    intro h0
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ0 (chartAt ℂ w0 w0) (1:ℂ) = 0 := by
      rw [mfderiv_eq_fderiv, hκd.fderiv_restrictScalars ℝ]
      exact h0
    have h2 : (1:ℂ) = 0 := (injective_iff_map_eq_zero _).1 hκinj (1:ℂ) h1
    exact one_ne_zero h2
  -- the local inverse of the fibre coordinate
  obtain ⟨f', hf'def⟩ : ∃ f' : ℂ ≃L[ℂ] ℂ, f' = ContinuousLinearEquiv.unitsEquivAut ℂ
      (Units.mk0 _ hd0) := ⟨_, rfl⟩
  have hfd : HasFDerivAt κ0 (f' : ℂ →L[ℂ] ℂ) (chartAt ℂ w0 w0) := by
    rw [hf'def]
    exact ((hκ.hasStrictDerivAt le_top).hasStrictFDerivAt_equiv hd0).hasFDerivAt
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℂ → ℂ, κ = hκ.localInverse hfd le_top := ⟨_, rfl⟩
  have hstr := hκ.hasStrictFDerivAt' hfd (le_top : (1 : WithTop ℕ∞) ≤ ω)
  have hκ00 : κ0 (chartAt ℂ w0 w0) = ζ0 := by
    rw [hκ0def]
    simp only [Function.comp_apply, hq0']
    exact (hfib _ hu).2.2.2
  have hκx : κ ζ0 = chartAt ℂ w0 w0 := by
    rw [← hκ00, hκdef]
    exact hκ.localInverse_apply_image hfd le_top
  have hκc : ContDiffAt ℂ ω κ ζ0 := by
    rw [← hκ00, hκdef]
    exact hκ.to_localInverse hfd le_top
  have hκder : HasFDerivAt κ (f'.symm : ℂ →L[ℂ] ℂ) ζ0 := by
    rw [← hκ00, hκdef]
    exact hstr.to_localInverse.hasFDerivAt
  have hright : ∀ᶠ ζ in 𝓝 ζ0, κ0 (κ ζ) = ζ := by
    rw [← hκ00, hκdef]
    exact hstr.eventually_right_inverse
  have hsymm : ∀ v : ℂ, f'.symm v = v * (deriv κ0 (chartAt ℂ w0 w0))⁻¹ := by
    intro v
    have h' : f'.symm v * deriv κ0 (chartAt ℂ w0 w0) = v := by
      have h := f'.apply_symm_apply v
      generalize f'.symm v = y at h ⊢
      rw [hf'def] at h
      exact h
    calc f'.symm v = f'.symm v * deriv κ0 (chartAt ℂ w0 w0) *
          (deriv κ0 (chartAt ℂ w0 w0))⁻¹ := (mul_inv_cancel_right₀ hd0 _).symm
      _ = v * (deriv κ0 (chartAt ℂ w0 w0))⁻¹ := by rw [h']
  have hev : ∀ᶠ ζ in 𝓝 ζ0, q (κ ζ) = Pm (ζ, β₀ t.base) := by
    have h3 : ∀ᶠ ζ in 𝓝 ζ0, q (κ ζ) ∈ Nb := by
      have hc : ContinuousAt (q ∘ κ) ζ0 := by
        refine ContinuousAt.comp ?_ hκc.continuousAt
        rw [hκx]; exact hqx.continuousAt
      refine hc.preimage_mem_nhds (hN.mem_nhds ?_)
      show q (κ ζ0) ∈ Nb
      rw [hκx]; exact hqN
    filter_upwards [h3, hright] with ζ k3 k4
    have hb := (hback _ k3).2.2
    have hZ1 : Z (q (κ ζ)) = ζ := by rw [hκ0def] at k4; exact k4
    have hp1 : S.P.F.proj (q (κ ζ)) = t.base := by
      rw [hqdef]
      exact ((S.P.geom.norm t.base).ν ((chartAt ℂ w0).symm (κ ζ))).property
    rw [hZ1, hp1] at hb
    exact hb.symm
  -- the solution in the fibre coordinate
  obtain ⟨U0, hU0def⟩ : ∃ U0 : (S.P.geom.norm t.base).surface.carrier → X,
      U0 = fun w => t.map ((S.P.geom.norm t.base).ν w) := ⟨_, rfl⟩
  have hU0 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ U0 := by rw [hU0def]; exact hsm
  have hU0σ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (U0 ∘ (chartAt ℂ w0).symm) (chartAt ℂ w0 w0) :=
    hU0.contMDiffAt.comp _ hσr
  have hpt : (U0 ∘ (chartAt ℂ w0).symm) (chartAt ℂ w0 w0) = t.map ((S.P.geom.norm t.base).ν w0)
      := by
    rw [hU0def]
    simp only [Function.comp_apply, hleft]
  have hχ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) ∞ c.χ
      ((U0 ∘ (chartAt ℂ w0).symm) (chartAt ℂ w0 w0)) := by
    rw [hpt]
    exact c.χ_smooth.contMDiffAt (c.W_open.mem_nhds hW)
  have hG : ContDiffAt ℝ ∞ (c.χ ∘ (U0 ∘ (chartAt ℂ w0).symm)) (chartAt ℂ w0 w0) :=
    contMDiffAt_iff_contDiffAt.1 (hχ.comp _ hU0σ)
  have hGd : ∀ v : ℂ, (fderiv ℝ (c.χ ∘ (U0 ∘ (chartAt ℂ w0).symm)) (chartAt ℂ w0 w0) v :
        BallModel k) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ (t.map ((S.P.geom.norm t.base).ν w0))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) U0 w0 v) := by
    intro v
    have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (U0 ∘ (chartAt ℂ w0).symm) (chartAt ℂ w0 w0) v : V) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) U0 w0 v :=
      Aux.mfderiv_comp_chart_symm _ w0 (hU0.contMDiffAt.mdifferentiableAt h1le)
        (hU0σ.mdifferentiableAt h1le) v
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hχ.mdifferentiableAt h1le)
      (hU0σ.mdifferentiableAt h1le)]
    exact (mfderiv_point c.χ hpt _).trans
      (congrArg (fun y => (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ
        (t.map ((S.P.geom.norm t.base).ν w0)) y : BallModel k)) h2)
  have hFG : discMap S x₀ t Pm (β₀ t.base) c =ᶠ[𝓝 ζ0]
      (c.χ ∘ (U0 ∘ (chartAt ℂ w0).symm)) ∘ κ := by
    filter_upwards [hev] with ζ hζ
    unfold discMap
    rw [← hζ, hqdef, hU0def]
    exact congrArg c.χ (ev_apply S x₀ t ((S.P.geom.norm t.base).ν ((chartAt ℂ w0).symm (κ ζ))))
  have hκr : ContDiffAt ℝ ∞ κ ζ0 := (hκc.restrict_scalars ℝ).of_le le_top
  have hF : ContDiffAt ℝ ∞ (discMap S x₀ t Pm (β₀ t.base) c) ζ0 := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hFG
    refine ContDiffAt.comp ζ0 ?_ hκr
    rw [hκx]; exact hG
  have hFd : ∀ v : ℂ, (fderiv ℝ (discMap S x₀ t Pm (β₀ t.base) c) ζ0 v : BallModel k) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ (t.map ((S.P.geom.norm t.base).ν w0))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) U0 w0 (v * (deriv κ0 (chartAt ℂ w0 w0))⁻¹)) := by
    intro v
    have hGdd : HasFDerivAt (c.χ ∘ (U0 ∘ (chartAt ℂ w0).symm))
        (fderiv ℝ (c.χ ∘ (U0 ∘ (chartAt ℂ w0).symm)) (chartAt ℂ w0 w0)) (κ ζ0) := by
      rw [hκx]; exact (hG.differentiableAt h1le).hasFDerivAt
    have h3 := (hGdd.comp ζ0 (hκder.restrictScalars ℝ)).fderiv
    rw [hFG.fderiv_eq, h3]
    refine (congrArg _ (hsymm v)).trans ?_
    exact hGd _
  refine ⟨hF, ⟨(deriv κ0 (chartAt ℂ w0 w0))⁻¹, inv_ne_zero hd0, fun v => ?_⟩, ?_⟩
  · rw [hFd v, hU0def]
  -- the derivative of the fibre parametrization
  have hPmU : ContMDiffAt 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) ∞ Pm (ζ0, β₀ t.base) :=
    hPm.contMDiffAt (hU.mem_nhds hu)
  have hPmd : (mfderiv 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) Pm
        (ζ0, β₀ t.base) ((1:ℂ), (0 : BaseModel g (n+S.stab.ℓ))) :
        TotalModel g (n+S.stab.ℓ)) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ))
        (fun z => ((S.P.geom.norm t.base).ν z).val) w0 ((deriv κ0 (chartAt ℂ w0 w0))⁻¹ : ℂ) := by
    have hι : HasFDerivAt (fun ζ : ℂ => (ζ, β₀ t.base))
        (ContinuousLinearMap.inl ℝ ℂ (BaseModel g (n+S.stab.ℓ))) ζ0 :=
      (hasFDerivAt_id ζ0).prod (hasFDerivAt_const (β₀ t.base) ζ0)
    have hPmd' : MDifferentiableAt 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) Pm ((fun ζ : ℂ => (ζ, β₀ t.base)) ζ0) :=
      hPmU.mdifferentiableAt h1le
    have e1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ))
          (Pm ∘ fun ζ : ℂ => (ζ, β₀ t.base)) ζ0 (1:ℂ) : TotalModel g (n+S.stab.ℓ)) =
        mfderiv 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) Pm
          (ζ0, β₀ t.base) ((1:ℂ), (0 : BaseModel g (n+S.stab.ℓ))) := by
      rw [mfderiv_comp ζ0 hPmd' hι.differentiableAt.mdifferentiableAt]
      have h4 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
          (fun ζ : ℂ => (ζ, β₀ t.base)) ζ0 =
          ContinuousLinearMap.inl ℝ ℂ (BaseModel g (n+S.stab.ℓ)) := by
        rw [mfderiv_eq_fderiv]; exact hι.fderiv
      rw [h4]
      rfl
    have hqκ : (Pm ∘ fun ζ : ℂ => (ζ, β₀ t.base)) =ᶠ[𝓝 ζ0] q ∘ κ := by
      filter_upwards [hev] with ζ hζ
      exact hζ.symm
    have hqd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) q (κ ζ0) := by
      rw [hκx]; exact hqr.mdifferentiableAt h1le
    have e2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) (q ∘ κ) ζ0 (1:ℂ) :
          TotalModel g (n+S.stab.ℓ)) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) q (chartAt ℂ w0 w0)
          ((deriv κ0 (chartAt ℂ w0 w0))⁻¹ : ℂ) := by
      rw [mfderiv_comp ζ0 hqd (hκr.differentiableAt h1le).mdifferentiableAt]
      have h5 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ ζ0 (1:ℂ) : ℂ) =
          (deriv κ0 (chartAt ℂ w0 w0))⁻¹ := by
        rw [mfderiv_eq_fderiv, (hκder.restrictScalars ℝ).fderiv]
        exact (hsymm 1).trans (one_mul _)
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) q (κ ζ0)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ ζ0 (1:ℂ)) = _
      rw [h5, hκx]
    have e3 := hqκ.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)))
    rw [← e1, e3]
    exact e2.trans (hqchain _)
  have hc : ((S.P.geom.norm t.base).ν w0).val ∈ S.P.F.smoothLocus
      𝓘(ℝ, BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) := by
    rw [hw0]; exact hsl hq0N
  have h : S.P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) (fun i => (t.pts i).val) (Pm (ζ0, β₀ t.base)) := by
    refine ⟨hsl hq0N, fun i => ⟨hpts i, ?_⟩⟩
    rw [← hw0]
    exact (show S.P.F.proj (t.pts i).val = t.base from (t.pts i).property).trans
      (show S.P.F.proj ((S.P.geom.norm t.base).ν w0).val = t.base from
        ((S.P.geom.norm t.base).ν w0).property).symm
  have hvert : (mfderiv 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) Pm
        (ζ0, β₀ t.base) ((1:ℂ), (0 : BaseModel g (n+S.stab.ℓ))) :
        TotalModel g (n+S.stab.ℓ)) ∈ S.P.F.vertical 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) (Pm (ζ0, β₀ t.base)) := by
    rw [hPmd, ← hw0]
    exact (S.P.geom.norm t.base).vertical w0 _
  refine ⟨h, ⟨_, hvert⟩, rfl, ?_⟩
  -- the perturbed equation at the point `w0`
  set c0 : ℂ := (deriv κ0 (chartAt ℂ w0 w0))⁻¹ with hc0def
  have e2 : (1/2 : ℝ) • ((@id V (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) U0 w0 c0)) +
        (@id V (J.ac.endo (t.map ((S.P.geom.norm t.base).ν w0))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) U0 w0 (Complex.I * c0))))) +
      (@id V (S.lam.pullback t.param t.base (fun i => (t.pts i).val)
        (fun i => ⟨hpts i, (t.pts i).property⟩) w0 (t.map ((S.P.geom.norm t.base).ν w0)) c0))
        = 0 := by
    rw [hU0def]
    exact heq w0 c0
  simp only [id_eq] at e2
  rw [pullback_smooth S (hc := hc)] at e2
  have hval : (S.lam.value t.param ⟨(fun i => (t.pts i).val, ((S.P.geom.norm t.base).ν w0).val),
        ⟨hc, fun i => ⟨hpts i, (show S.P.F.proj (t.pts i).val = t.base from
          (t.pts i).property).trans (show S.P.F.proj ((S.P.geom.norm t.base).ν w0).val = t.base
            from ((S.P.geom.norm t.base).ν w0).property).symm⟩⟩⟩
        (t.map ((S.P.geom.norm t.base).ν w0)) ((S.P.geom.norm t.base).dν w0 c0) : V) =
      S.lam.value t.param ⟨(fun i => (t.pts i).val, Pm (ζ0, β₀ t.base)), h⟩
        (t.map ((S.P.geom.norm t.base).ν w0)) ⟨_, hvert⟩ :=
    value_congr S t.param _ _ _ _ rfl hw0 _ _ rfl _ _ _ _ hPmd.symm
  have alg : ∀ A B C D : V, (1/2:ℝ) • (A + B) + C = 0 → C = D → A + B = (-2:ℝ) • D := by
    intro A B C D h1 h2
    subst h2
    have h7 := eq_neg_of_add_eq_zero_left h1
    have h8 : A + B = (2:ℝ) • ((1/2:ℝ) • (A + B)) := by rw [smul_smul]; norm_num
    rw [h8, h7, smul_neg, neg_smul]
  have hsum : (@id V (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) U0 w0 c0)) +
        (@id V (J.ac.endo (t.map ((S.P.geom.norm t.base).ν w0))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) U0 w0 (Complex.I * c0)))) =
      (-2 : ℝ) • (@id V (S.lam.value t.param ⟨(fun i => (t.pts i).val, Pm (ζ0, β₀ t.base)), h⟩
        (t.map ((S.P.geom.norm t.base).ν w0)) ⟨_, hvert⟩)) :=
    alg _ _ _ _ e2 hval
  have hF0 : discMap S x₀ t Pm (β₀ t.base) c ζ0 = c.χ (t.map ((S.P.geom.norm t.base).ν w0)) := by
    unfold discMap
    rw [← hw0]
    exact congrArg c.χ (ev_apply S x₀ t ((S.P.geom.norm t.base).ν w0))
  have h1 := hFd 1
  rw [one_mul] at h1
  rw [h1, hFd Complex.I, hF0]
  have hj := c.j_χ _ hW (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) U0 w0 (Complex.I * c0))
  refine (congrArg _ hj.symm).trans ?_
  have fin : ∀ (L : V →L[ℝ] BallModel k) (A B D : V), A + B = (-2:ℝ) • D →
      L A + L B = (-2:ℝ) • L D := fun L A B D h1 => by rw [← map_add, h1, map_smul]
  exact fin (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ (t.map ((S.P.geom.norm t.base).ν w0)))
    _ _ _ hsum

section Helpers

variable (U : Set (ℂ × BaseModel g (n+S.stab.ℓ)))
  (Pm : ℂ × BaseModel g (n+S.stab.ℓ) → S.P.T)

/-- The derivative of a fibre chart in the fibre coordinate. -/
def fibreTangent (u : ℂ × BaseModel g (n+S.stab.ℓ)) :
    TangentBundle 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) S.P.T :=
  tangentMapWithin 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) Pm U
    ⟨u, ((1:ℂ), (0 : BaseModel g (n+S.stab.ℓ)))⟩

theorem fibreTangent_apply (hU : IsOpen U)
    (hPm : ContMDiffOn 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) ∞
      Pm U) {u : ℂ × BaseModel g (n+S.stab.ℓ)} (hu : u ∈ U) :
    fibreTangent S U Pm u = ⟨Pm u, mfderiv 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) Pm u ((1:ℂ), (0 : BaseModel g (n+S.stab.ℓ)))⟩ := by
  letI := S.P.geom.total
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  unfold fibreTangent
  rw [tangentMapWithin_eq_tangentMap (hU.uniqueMDiffWithinAt hu)
    ((hPm.contMDiffAt (hU.mem_nhds hu)).mdifferentiableAt h1le)]
  rfl

theorem fibreTangent_smooth (hU : IsOpen U)
    (hPm : ContMDiffOn 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) ∞
      Pm U) :
    letI := S.P.geom.total
    ContMDiffOn 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)).tangent ∞
      (fibreTangent S U Pm) U := by
  letI := S.P.geom.total
  have h1 := hPm.contMDiffOn_tangentMapWithin (m := ∞)
    (by exact_mod_cast (le_top : (⊤:ℕ∞) + 1 ≤ ⊤)) hU.uniqueMDiffOn
  have h2 : ContMDiff 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)).tangent ∞
      (fun u => (⟨u, ((1:ℂ), (0 : BaseModel g (n+S.stab.ℓ)))⟩ :
        TangentBundle 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
          (ℂ × BaseModel g (n+S.stab.ℓ)))) := by
    have h3 := contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))) (n := ⊤)
    have h4 : ContMDiff 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
        (𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)).prod 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))) ∞
        (fun u : ℂ × BaseModel g (n+S.stab.ℓ) =>
          (u, ((1:ℂ), (0 : BaseModel g (n+S.stab.ℓ))))) :=
      contMDiff_id.prod_mk contMDiff_const
    rw [chartedSpaceSelf_prod (H := ℂ × BaseModel g (n+S.stab.ℓ))
      (H' := ℂ × BaseModel g (n+S.stab.ℓ))] at h4
    exact h3.comp h4
  exact h1.comp h2.contMDiffOn (fun u hu => hu)

theorem dPm_vertical (β₀ : PartialHomeomorph S.P.B (BaseModel g (n+S.stab.ℓ)))
    (hU : IsOpen U) (hproj : ∀ u ∈ U, S.P.F.proj (Pm u) = β₀.symm u.2)
    (hPm : ContMDiffOn 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) ∞
      Pm U) (u : ℂ × BaseModel g (n+S.stab.ℓ)) (hu : u ∈ U) :
    (mfderiv 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) Pm u
        ((1:ℂ), (0 : BaseModel g (n+S.stab.ℓ))) : TotalModel g (n+S.stab.ℓ)) ∈
      S.P.F.vertical 𝓘(ℝ, BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ))
        (Pm u) := by
  letI := S.P.geom.total
  letI := S.P.geom.base
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hι : HasFDerivAt (fun ζ : ℂ => (ζ, u.2))
      (ContinuousLinearMap.inl ℝ ℂ (BaseModel g (n+S.stab.ℓ))) u.1 :=
    (hasFDerivAt_id u.1).prod (hasFDerivAt_const u.2 u.1)
  have hPmd : MDifferentiableAt 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) Pm ((fun ζ : ℂ => (ζ, u.2)) u.1) :=
    (hPm.contMDiffAt (hU.mem_nhds hu)).mdifferentiableAt h1le
  have hpr : MDifferentiableAt 𝓘(ℝ, TotalModel g (n+S.stab.ℓ))
      𝓘(ℝ, BaseModel g (n+S.stab.ℓ)) S.P.F.proj ((Pm ∘ fun ζ : ℂ => (ζ, u.2)) u.1) :=
    S.P.geom.projection.contMDiffAt.mdifferentiableAt h1le
  have hcomp : S.P.F.proj ∘ (Pm ∘ fun ζ : ℂ => (ζ, u.2)) =ᶠ[𝓝 u.1]
      fun _ => β₀.symm u.2 := by
    have : ∀ᶠ ζ in 𝓝 u.1, (ζ, u.2) ∈ U := hι.continuousAt.preimage_mem_nhds (hU.mem_nhds hu)
    filter_upwards [this] with ζ hζ
    exact hproj _ hζ
  have h2 := mfderiv_comp u.1 hpr (hPmd.comp u.1 hι.differentiableAt.mdifferentiableAt)
  have h3 := mfderiv_comp u.1 hPmd hι.differentiableAt.mdifferentiableAt
  have h4 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) (fun ζ : ℂ => (ζ, u.2)) u.1 =
      ContinuousLinearMap.inl ℝ ℂ (BaseModel g (n+S.stab.ℓ)) := by
    rw [mfderiv_eq_fderiv]; exact hι.fderiv
  rw [hcomp.mfderiv_eq, mfderiv_const, h3, h4] at h2
  have h5 := DFunLike.congr_fun h2 (1:ℂ)
  exact h5.symm

variable {k r d : ℕ} (c : ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Chart J k)
  (Pms : Fin r → ℂ × BaseModel g (n+S.stab.ℓ) → S.P.T)

/-- The arguments of the smooth perturbation in the fibre coordinates. -/
def theta (w : (ℂ × BallModel k) × (BaseModel g (n+S.stab.ℓ) × (Fin r → ℂ) × (Fin d → ℝ))) :
    (Fin r → S.P.T) × TangentBundle 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) S.P.T × X :=
  (fun i => Pms i (w.2.2.1 i, w.2.1), fibreTangent S U Pm (w.1.1, w.2.1), c.ψ w.1.2)

/-- The right hand side of the perturbed Cauchy–Riemann equation. -/
def rhs (Gf : Fin d → (Fin r → S.P.T) × TangentBundle 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) S.P.T × X →
      TangentBundle 𝓘(ℝ, V) X)
    (w : (ℂ × BallModel k) × (BaseModel g (n+S.stab.ℓ) × (Fin r → ℂ) × (Fin d → ℝ))) :
    BallModel k :=
  (-2 : ℝ) • ∑ j, w.2.2.2 j • ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, BallModel k)
    (tangentMapWithin 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ c.W
      (Gf j (theta S U Pm c Pms w)))).2 : BallModel k)

/-- The domain of the right hand side. -/
def dom (Us : Fin r → Set (ℂ × BaseModel g (n+S.stab.ℓ))) :
    Set ((ℂ × BallModel k) × (BaseModel g (n+S.stab.ℓ) × (Fin r → ℂ) × (Fin d → ℝ))) :=
  {w | (w.1.1, w.2.1) ∈ U ∧ (∀ i, (w.2.2.1 i, w.2.1) ∈ Us i) ∧ w.1.2 ∈ ball 0 2}

theorem isOpen_dom (hU : IsOpen U) (Us : Fin r → Set (ℂ × BaseModel g (n+S.stab.ℓ)))
    (hUs : ∀ i, IsOpen (Us i)) :
    IsOpen (dom S U (k := k) (d := d) Us) := by
  unfold dom
  rw [setOf_and, setOf_and, setOf_forall]
  refine (hU.preimage (by fun_prop)).inter
    ((isOpen_iInter_of_finite fun i => (hUs i).preimage (by fun_prop)).inter
      (isOpen_ball.preimage (by fun_prop)))

theorem rhs_smooth (hU : IsOpen U)
    (hPm : ContMDiffOn 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) ∞
      Pm U)
    (Us : Fin r → Set (ℂ × BaseModel g (n+S.stab.ℓ)))
    (hPms : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) ∞ (Pms i) (Us i))
    (D : Set ((Fin r → S.P.T) × TangentBundle 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) S.P.T × X))
    (Gf : Fin d → (Fin r → S.P.T) × TangentBundle 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) S.P.T × X →
      TangentBundle 𝓘(ℝ, V) X)
    (hGf : ∀ j, letI := S.P.geom.total; letI := J.ac.manifold;
      ContMDiffOn ((ModelWithCorners.pi (fun _ : Fin r => 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)))).prod
        (𝓘(ℝ, TotalModel g (n+S.stab.ℓ)).tangent.prod 𝓘(ℝ, V))) 𝓘(ℝ, V).tangent ∞ (Gf j) D)
    (hD : ∀ w ∈ dom S U (k := k) (d := d) Us, theta S U Pm c Pms w ∈ D)
    (hproj : ∀ w ∈ dom S U (k := k) (d := d) Us, ∀ j,
      (Gf j (theta S U Pm c Pms w)).proj = c.ψ w.1.2) :
    ContDiffOn ℝ ∞ (rhs S U Pm c Pms Gf) (dom S U (k := k) (d := d) Us) := by
  letI := S.P.geom.total
  letI := J.ac.manifold
  have hpts : ContMDiffOn 𝓘(ℝ, (ℂ × BallModel k) × (BaseModel g (n+S.stab.ℓ) × (Fin r → ℂ) ×
        (Fin d → ℝ)))
      (ModelWithCorners.pi (fun _ : Fin r => 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)))) ∞
      (fun w i => Pms i (w.2.2.1 i, w.2.1)) (dom S U (k := k) (d := d) Us) := by
    refine Aux.contMDiffOn_toPi fun i => ?_
    have h1 : ContDiff ℝ ∞ (fun w : (ℂ × BallModel k) × (BaseModel g (n+S.stab.ℓ) × (Fin r → ℂ) ×
        (Fin d → ℝ)) => (w.2.2.1 i, w.2.1)) := by fun_prop
    exact (hPms i).comp h1.contMDiff.contMDiffOn fun w hw => hw.2.1 i
  have hτ : ContMDiffOn 𝓘(ℝ, (ℂ × BallModel k) × (BaseModel g (n+S.stab.ℓ) × (Fin r → ℂ) ×
        (Fin d → ℝ))) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)).tangent ∞
      (fun w => fibreTangent S U Pm (w.1.1, w.2.1)) (dom S U (k := k) (d := d) Us) := by
    have h1 : ContDiff ℝ ∞ (fun w : (ℂ × BallModel k) × (BaseModel g (n+S.stab.ℓ) × (Fin r → ℂ) ×
        (Fin d → ℝ)) => (w.1.1, w.2.1)) := by fun_prop
    exact (fibreTangent_smooth S U Pm hU hPm).comp h1.contMDiff.contMDiffOn fun w hw => hw.1
  have hx : ContMDiffOn 𝓘(ℝ, (ℂ × BallModel k) × (BaseModel g (n+S.stab.ℓ) × (Fin r → ℂ) ×
        (Fin d → ℝ))) 𝓘(ℝ, V) ∞ (fun w => c.ψ w.1.2) (dom S U (k := k) (d := d) Us) := by
    have h1 : ContDiff ℝ ∞ (fun w : (ℂ × BallModel k) × (BaseModel g (n+S.stab.ℓ) × (Fin r → ℂ) ×
        (Fin d → ℝ)) => w.1.2) := by fun_prop
    exact c.ψ_smooth.comp h1.contMDiff.contMDiffOn fun w hw => hw.2.2
  have hθ := hpts.prod_mk (hτ.prod_mk hx)
  have hχ := c.χ_smooth.contMDiffOn_tangentMapWithin (m := ∞)
    (by exact_mod_cast (le_top : (⊤:ℕ∞) + 1 ≤ ⊤)) c.W_open.uniqueMDiffOn
  have hterm : ∀ j, ContDiffOn ℝ ∞ (fun w => ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, BallModel k)
      (tangentMapWithin 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ c.W
        (Gf j (theta S U Pm c Pms w)))).2 : BallModel k)) (dom S U (k := k) (d := d) Us) := by
    intro j
    have h1 := (hGf j).comp hθ hD
    have h2 := hχ.comp h1 (fun w hw => by
      show (Gf j (theta S U Pm c Pms w)).proj ∈ c.W
      rw [hproj w hw j]
      exact c.ψ_mem _ hw.2.2)
    have h3 := (contMDiff_tangentBundleModelSpaceHomeomorph
      (I := 𝓘(ℝ, BallModel k)) (n := ⊤)).comp_contMDiffOn h2
    have h4 : ContDiffOn ℝ ∞ (fun w => @id (BallModel k × BallModel k)
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, BallModel k)
          (tangentMapWithin 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ c.W
            (Gf j (theta S U Pm c Pms w)))))
        (dom S U (k := k) (d := d) Us) := by
      rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod]
      exact h3
    exact h4.snd
  unfold rhs
  refine (ContDiffOn.sum fun j _ => ?_).const_smul _
  refine ContDiffOn.smul ?_ (hterm j)
  have h4 : ContDiff ℝ ∞ (fun w : (ℂ × BallModel k) × (BaseModel g (n+S.stab.ℓ) × (Fin r → ℂ) ×
      (Fin d → ℝ)) => w.2.2.2 j) := by
    exact (contDiff_apply ℝ ℝ j).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact h4.contDiffOn

theorem rhs_value (hU : IsOpen U)
    (hPm : ContMDiffOn 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) ∞
      Pm U)
    (bs : Fin d → S.E)
    (Gf : Fin d → (Fin (∑ i, (α i).r) → S.P.T) ×
      TangentBundle 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) S.P.T × X → TangentBundle 𝓘(ℝ, V) X)
    (hGf : ∀ j t c' (h : S.P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) t c') x
        (v : S.P.F.vertical 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) c'),
      Gf j (t, ⟨c', v.val⟩, x) = ⟨x, S.lam.value (bs j) ⟨(t, c'), h⟩ x v⟩)
    (Qs : Fin (∑ i, (α i).r) → ℂ × BaseModel g (n+S.stab.ℓ) → S.P.T)
    (w : (ℂ × BallModel k) ×
      (BaseModel g (n+S.stab.ℓ) × (Fin (∑ i, (α i).r) → ℂ) × (Fin d → ℝ)))
    (hu : (w.1.1, w.2.1) ∈ U) (hy : w.1.2 ∈ ball 0 2)
    (pts : Fin (∑ i, (α i).r) → S.P.T) (hpts : (fun i => Qs i (w.2.2.1 i, w.2.1)) = pts)
    (h : S.P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) pts (Pm (w.1.1, w.2.1)))
    (v : S.P.F.vertical 𝓘(ℝ, BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ))
      (Pm (w.1.1, w.2.1)))
    (hv : @Eq (TotalModel g (n+S.stab.ℓ)) v.val (mfderiv 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) Pm (w.1.1, w.2.1)
        ((1:ℂ), (0 : BaseModel g (n+S.stab.ℓ)))))
    (e : S.E) (he : ∑ j, w.2.2.2 j • bs j = e) :
    rhs S U Pm c Qs Gf w = (-2 : ℝ) • (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ (c.ψ w.1.2)
      (S.lam.value e ⟨(pts, Pm (w.1.1, w.2.1)), h⟩ (c.ψ w.1.2) v) : BallModel k) := by
  letI := S.P.geom.total
  letI := J.ac.manifold
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hx : c.ψ w.1.2 ∈ c.W := c.ψ_mem _ hy
  have hterm : ∀ j, ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, BallModel k)
      (tangentMapWithin 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ c.W
        (Gf j (theta S U Pm c Qs w)))).2 : BallModel k) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ (c.ψ w.1.2)
        (S.lam.value (bs j) ⟨(pts, Pm (w.1.1, w.2.1)), h⟩ (c.ψ w.1.2) v) := by
    intro j
    have hθ : theta S U Pm c Qs w = (pts, ⟨Pm (w.1.1, w.2.1), v.val⟩, c.ψ w.1.2) := by
      unfold theta
      rw [hpts, fibreTangent_apply S U Pm hU hPm hu]
      exact congrArg (fun z : TotalModel g (n+S.stab.ℓ) =>
        (pts, (⟨Pm (w.1.1, w.2.1), z⟩ : TangentBundle 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) S.P.T),
          c.ψ w.1.2)) hv.symm
    rw [hθ, hGf j _ _ h _ v]
    have hm := (c.χ_smooth.contMDiffAt (c.W_open.mem_nhds hx)).mdifferentiableAt h1le
    rw [tangentMapWithin_eq_tangentMap (c.W_open.uniqueMDiffWithinAt hx) hm]
    rfl
  unfold rhs
  simp only [hterm]
  congr 1
  obtain ⟨f, hf⟩ : ∃ f : S.E →ₗ[ℝ] V, ∀ a,
      f a = S.lam.value a ⟨(pts, Pm (w.1.1, w.2.1)), h⟩ (c.ψ w.1.2) v :=
    ⟨{ toFun := fun a => S.lam.value a ⟨(pts, Pm (w.1.1, w.2.1)), h⟩ (c.ψ w.1.2) v
       map_add' := fun a b => by simp only [map_add]; rfl
       map_smul' := fun t a => by simp only [map_smul]; rfl }, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : V →L[ℝ] BallModel k, ∀ z : V,
      L z = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ (c.ψ w.1.2) z :=
    ⟨mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ (c.ψ w.1.2), fun _ => rfl⟩
  have key : ∑ j, w.2.2.2 j • L (f (bs j)) = L (f e) := by
    rw [← he, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul]
  simp only [hf, hL] at key
  exact key

end Helpers

/-- A tangent vector on the branch through `z`, read at an equal base point. -/
def curveTangent (z : a.domain.curve.C) (b : a.domain.curve.N)
    (tg : branchTangent a.domain z) : TangentSpace 𝓘(ℝ, ℂ) b := tg

/-- The derivative along the branch, without the transport of base points. -/
theorem curveDerivative_apply (z : a.domain.curve.C) (tg : branchTangent a.domain z) :
    (curveDerivative a.domain a.u z tg : V) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) (branchAt a.domain z) tg : V) := by
  unfold curveDerivative
  generalize branchAt_spec a.domain z = e
  revert tg e
  unfold branchTangent
  generalize branchAt a.domain z = b
  intro tg e
  subst e
  rfl

/-- The local equation of the divisor, pulled back by the limit fibre map, is transverse. -/
theorem surj_of_transverse [IsManifold 𝓘(ℝ, V) ∞ X] (z : a.domain.curve.C) (hz : a.u z ∈ S.stab.D.carrier)
    {k : ℕ} (c : ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Chart J k)
    (hcW : a.u z ∈ c.W) (hcχ : c.χ (a.u z) = 0)
    (cD : PartialHomeomorph X V) (hcD : cD ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    (hxcD : a.u z ∈ cD.source) (pr : V →L[ℝ] ℝ × ℝ)
    (hnsurj : ∀ y : ℝ × ℝ, ∃ s : V, pr (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cD (a.u z) s) = y)
    (hker : ∀ s : V, pr (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cD (a.u z) s) = 0 →
      (show TangentSpace 𝓘(ℝ, V) (a.u z) from s) ∈ S.stab.D.tangent (a.u z))
    (hker' : ∀ s : V, (show TangentSpace 𝓘(ℝ, V) (a.u z) from s) ∈ S.stab.D.tangent (a.u z) →
      pr (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cD (a.u z) s) = 0)
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace ℂ N']
    (u0 : N' → X) (hu0 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ u0)
    (θ : a.domain.curve.N → N') (hθ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ θ)
    (hcθ : ∀ b, u0 (θ b) = a.u (a.domain.curve.ν b))
    (A0 : ℂ →L[ℝ] BallModel k) (c0 : ℂ) (hc0 : c0 ≠ 0)
    (hfd : ∀ v : ℂ, (A0 v : BallModel k) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ (u0 (θ (branchAt a.domain z)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u0 (θ (branchAt a.domain z)) (v * c0))) :
    Function.Surjective ((fderiv ℝ (fun y => pr (cD (c.ψ y))) 0).comp A0) := by
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hψ0 : c.ψ 0 = a.u z := by rw [← hcχ]; exact c.ψχ _ hcW
  have hΩo : IsOpen (ball 0 2 ∩ c.ψ ⁻¹' cD.source) :=
    c.ψ_smooth.continuousOn.isOpen_inter_preimage isOpen_ball cD.open_source
  have h0Ω : (0 : BallModel k) ∈ ball 0 2 ∩ c.ψ ⁻¹' cD.source :=
    ⟨mem_ball_self two_pos, by show c.ψ 0 ∈ cD.source; rw [hψ0]; exact hxcD⟩
  have hfunsm : ContDiffOn ℝ ∞ (fun y => pr (cD (c.ψ y))) (ball 0 2 ∩ c.ψ ⁻¹' cD.source) :=
    pr.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_of_mem_maximalAtlas hcD).comp (c.ψ_smooth.mono inter_subset_left)
        inter_subset_right))
  have hfund : DifferentiableAt ℝ (fun y => pr (cD (c.ψ y))) 0 :=
    (hfunsm.differentiableOn h1le).differentiableAt (hΩo.mem_nhds h0Ω)
  have hkey : ∀ s : V, fderiv ℝ (fun y => pr (cD (c.ψ y))) 0
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ (a.u z) s) =
      pr (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cD (a.u z) s) := by
    intro s
    have hev : (fun y => pr (cD y)) =ᶠ[𝓝 (a.u z)] (fun y => pr (cD (c.ψ y))) ∘ c.χ := by
      filter_upwards [c.W_open.mem_nhds hcW] with y hy
      show pr (cD y) = pr (cD (c.ψ (c.χ y)))
      rw [c.ψχ y hy]
    have hcD' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) cD (a.u z) :=
      ((contMDiffOn_of_mem_maximalAtlas hcD).contMDiffAt
        (cD.open_source.mem_nhds hxcD)).mdifferentiableAt h1le
    have hχd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ (a.u z) :=
      (c.χ_smooth.contMDiffAt (c.W_open.mem_nhds hcW)).mdifferentiableAt h1le
    have hhd : MDifferentiableAt 𝓘(ℝ, BallModel k) 𝓘(ℝ, ℝ × ℝ) (fun y => pr (cD (c.ψ y)))
        (c.χ (a.u z)) := by
      rw [hcχ]; exact hfund.mdifferentiableAt
    have e1 := hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, ℝ × ℝ))
    rw [mfderiv_comp (a.u z) hhd hχd] at e1
    have e2 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) (fun y => pr (cD y)) (a.u z) =
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) pr (cD (a.u z))).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cD (a.u z)) :=
      mfderiv_comp (a.u z) pr.differentiableAt.mdifferentiableAt hcD'
    rw [e2, pr.mfderiv_eq, mfderiv_eq_fderiv, hcχ] at e1
    exact (DFunLike.congr_fun e1 s).symm
  intro y
  obtain ⟨v0, hv0⟩ := hnsurj y
  obtain ⟨tg, htg⟩ := (S.stab.transverse.2.2 z hz).2 (Submodule.Quotient.mk v0)
  have htg' : (Submodule.Quotient.mk (curveDerivative a.domain a.u z tg) :
      S.stab.D.normalSpace (a.u z)) = Submodule.Quotient.mk v0 := htg
  have hmem := (Submodule.Quotient.eq _).1 htg'
  obtain ⟨d, hd⟩ : ∃ d : V, d = curveDerivative a.domain a.u z tg := ⟨_, rfl⟩
  have hn : pr (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cD (a.u z) d) = y := by
    have h0 : pr (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cD (a.u z) (d - v0 : V)) = 0 :=
      hker' _ (by rw [hd]; exact hmem)
    have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cD (a.u z) (d - v0 : V) =
        ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cD (a.u z) d : V) -
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cD (a.u z) v0 : V) : V) :=
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cD (a.u z)).map_sub _ _
    rw [h1] at h0
    have h2 := (pr.map_sub _ _).symm.trans h0
    exact (sub_eq_zero.1 h2).trans hv0
  have hθd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ (branchAt a.domain z) :=
    (hθ _).mdifferentiableAt h1le
  have hud : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u0 (θ (branchAt a.domain z)) :=
    (hu0 _).mdifferentiableAt h1le
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ (branchAt a.domain z)
      (curveTangent (a := a) z (branchAt a.domain z) tg) := ⟨_, rfl⟩
  have hchain : d = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u0 (θ (branchAt a.domain z)) s := by
    refine hd.trans ((curveDerivative_apply z tg).trans ?_)
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) (branchAt a.domain z) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u0 (θ (branchAt a.domain z))).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ (branchAt a.domain z)) := by
      have hθc : u0 ∘ θ = a.u ∘ a.domain.curve.ν := funext hcθ
      rw [← hθc]; exact mfderiv_comp (branchAt a.domain z) hud hθd
    rw [hs]
    exact DFunLike.congr_fun h2 (curveTangent (a := a) z (branchAt a.domain z) tg)
  have hmap0 : u0 (θ (branchAt a.domain z)) = a.u z := by rw [hcθ, branchAt_spec]
  refine ⟨s * c0⁻¹, ?_⟩
  have h3 : (A0 (s * c0⁻¹) : BallModel k) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ (a.u z) d := by
    refine (hfd (s * c0⁻¹)).trans ?_
    rw [inv_mul_cancel_right₀ hc0, ← hchain]
    exact mfderiv_point c.χ hmap0 _
  show fderiv ℝ (fun y => pr (cD (c.ψ y))) 0 (A0 (s * c0⁻¹)) = y
  rw [h3, hkey]
  exact hn

set_option maxHeartbeats 8000000 in
/-- Transversality to the auxiliary divisor persists near the slice centre. -/
theorem persist (hhol : atlas.Holomorphic) (h : S.center.IsModuliPoint S.input) :
    ∀ (K : Type) (l : Ultrafilter K) (t : K → S.Solutions),
      Tendsto t l (𝓝 ⟨S.center, h⟩) →
      ∀ z : a.domain.curve.C, a.u z ∈ S.stab.D.carrier →
        ∃ N ∈ 𝓝 (S.P.realise S.s (S.iso.hom z)).val,
          ∀ᶠ k in (l : Filter K), ∀ w₁ w₂ : S.P.F.fibre (t k).val.base,
            w₁.val ∈ N → w₂.val ∈ N →
            (t k).val.map w₁ ∈ S.stab.D.carrier → (t k).val.map w₂ ∈ S.stab.D.carrier →
              w₁ = w₂ := by
  intro K l t ht z hz
  letI := S.P.geom.total
  letI := S.P.geom.base
  letI := J.ac.manifold
  haveI := J.ac.finite
  haveI : T2Space X := W.hausdorff
  haveI : T2Space S.P.T := S.P.geom.total_hausdorff
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hzsp : z ∉ specialPoints a.domain := (S.stab.transverse.2.2 z hz).1
  obtain ⟨p, hpdef⟩ : ∃ p : S.P.F.fibre S.s, p = S.P.realise S.s (S.iso.hom z) := ⟨_, rfl⟩
  rw [← hpdef]
  have hpsm : p.val ∈ S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n+S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) := by
    by_contra hns
    obtain ⟨w₁, w₂, hne, hw⟩ := (S.P.geom.norm S.s).two_lifts p hns
    have key : ∀ w : (S.P.geom.norm S.s).surface.carrier, (S.P.geom.norm S.s).ν w = p →
        a.domain.curve.ν (S.iso.lift.symm ((S.P.norm S.s).symm w)) = z := by
      intro w hww
      apply S.iso.hom.injective
      refine (S.iso.hom_ν _).trans ?_
      rw [Diffeomorph.apply_symm_apply]
      apply (S.P.realise S.s).injective
      rw [S.P.descent, Diffeomorph.apply_symm_apply]
      exact hww.trans hpdef
    refine hzsp (Or.inl ⟨S.iso.lift.symm ((S.P.norm S.s).symm w₁),
      S.iso.lift.symm ((S.P.norm S.s).symm w₂),
      fun e => hne ?_, key w₁ ((hw w₁).2 (Or.inl rfl)), key w₂ ((hw w₂).2 (Or.inr rfl))⟩)
    exact (S.P.norm S.s).symm.injective (S.iso.lift.symm.injective e)
  have hppr : S.P.F.proj p.val = S.s := p.property
  obtain ⟨U, Pm, Nb, Z, β₀, hβ₀, hU, hN, hpN, hu0, hPm0, hsl, hfib, hback, hPm, hZ, hinj⟩ :=
    Local.exists_fibreChart S.P p.val hpsm
  rw [hppr] at hu0 hPm0
  have hZ0 : Z p.val = 0 := by have := (hfib _ hu0).2.2.2; rwa [hPm0] at this
  have hpts0 := h.choose
  have hsm0 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (S.center.map ∘ (S.P.geom.norm S.s).ν) :=
    h.choose_spec.1
  have hprc : ∀ i, S.P.F.proj (S.center.pts i).val = S.s := fun i => (S.center.pts i).property
  choose Us Pms Ns Zs βs hβs hUs hNs hpNs hu0s hPm0s hsls hfibs hbacks hPms hZs hinjs using
    fun i => Local.exists_fibreChart S.P (S.center.pts i).val (hpts0 i)
  have hβs' : ∀ i, βs i = β₀ := fun i => by rw [hβs i, hβ₀, hprc i, hppr]
  obtain ⟨k, hk⟩ := Aux.even_finrank (E := V) ((J.ac.endo (a.u z)).toLinearMap) (J.ac.sq (a.u z))
  obtain ⟨c, hcW, hcχ⟩ :=
    ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.exists_chart J k hk (a.u z)
  have hmapc : Continuous S.center.map := Aux.continuous_of_comp (S.P.geom.norm S.s).ν
    (S.P.geom.norm S.s).continuous (S.P.geom.norm S.s).onto S.center.map hsm0.continuous
  have hG0c : IsCompact S.center.graph := by
    have : S.center.graph = Set.range (fun w : (S.P.geom.norm S.s).surface.carrier =>
        (((S.P.geom.norm S.s).ν w).val, S.center.map ((S.P.geom.norm S.s).ν w))) :=
      (Function.Surjective.range_comp (S.P.geom.norm S.s).onto
        (fun c : S.P.F.fibre S.s => (c.val, S.center.map c))).symm
    rw [this]
    exact isCompact_range ((continuous_subtype_val.comp (S.P.geom.norm S.s).continuous).prod_mk
      hsm0.continuous)
  have htv : Tendsto (fun j => (t j).val) (l : Filter K) (𝓝 S.center) := tendsto_subtype_rng.1 ht
  have hbase : Tendsto (fun j => (t j).val.base) (l : Filter K) (𝓝 S.s) :=
    ((AN.GWTuple.continuous_base S.input).tendsto S.center).comp htv
  have hpts : ∀ i, Tendsto (fun j => ((t j).val.pts i).val) (l : Filter K)
      (𝓝 (S.center.pts i).val) := fun i =>
    (((continuous_apply i).comp (AN.GWTuple.continuous_pts S.input)).tendsto S.center).comp htv
  have hparam : Tendsto (fun j => (t j).val.param) (l : Filter K) (𝓝 S.center.param) :=
    ((AN.GWTuple.continuous_param S.input).tendsto S.center).comp htv
  have hgraph : Tendsto (fun j => (t j).val.graph) (l : Filter K)
      (@nhds _ S.input.graphMetric.hausdorffTopology S.center.graph) :=
    (@Continuous.tendsto _ _ _ S.input.graphMetric.hausdorffTopology _
      (AN.GWTuple.continuous_graph S.input) S.center).comp htv
  have hsβ : S.s ∈ β₀.source := by rw [← hppr]; exact (hback p.val hpN).1
  have hfibre0 : ∀ ζ : ℂ, (ζ, β₀ S.s) ∈ U → S.P.F.proj (Pm (ζ, β₀ S.s)) = S.s := fun ζ hζ => by
    rw [(hfib _ hζ).2.2.1]; exact β₀.left_inv hsβ
  have hcp : S.center.map p = a.u z := by
    rw [hpdef]
    show a.u (S.iso.hom.symm ((S.P.realise S.s).symm (S.P.realise S.s (S.iso.hom z)))) = a.u z
    rw [Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]
  have hOo : IsOpen {ζ : ℂ | (ζ, β₀ S.s) ∈ U} :=
    hU.preimage (continuous_id.prod_mk continuous_const)
  have hcont0 : ContinuousOn (fun ζ : ℂ => ev S (a.u z) S.center (Pm (ζ, β₀ S.s)))
      {ζ : ℂ | (ζ, β₀ S.s) ∈ U} := by
    rw [continuousOn_iff_continuous_restrict]
    have : ({ζ : ℂ | (ζ, β₀ S.s) ∈ U}.restrict
        (fun ζ : ℂ => ev S (a.u z) S.center (Pm (ζ, β₀ S.s)))) =
        fun ζ : ↥{ζ : ℂ | (ζ, β₀ S.s) ∈ U} =>
          S.center.map (⟨Pm (ζ.val, β₀ S.s), hfibre0 ζ.val ζ.2⟩ : S.P.F.fibre S.s) := by
      funext ζ
      exact ev_apply S (a.u z) S.center (⟨_, hfibre0 ζ.val ζ.2⟩ : S.P.F.fibre S.s)
    rw [this]
    refine hmapc.comp (Continuous.subtype_mk ?_ _)
    exact hPm.continuousOn.comp_continuous (continuous_subtype_val.prod_mk continuous_const)
      (fun ζ => ζ.2)
  have hO'o := hcont0.isOpen_inter_preimage hOo c.W_open
  have h0O' : (0 : ℂ) ∈ {ζ : ℂ | (ζ, β₀ S.s) ∈ U} ∩
      (fun ζ : ℂ => ev S (a.u z) S.center (Pm (ζ, β₀ S.s))) ⁻¹' c.W := by
    refine ⟨hu0, ?_⟩
    have e1 : ev S (a.u z) S.center (Pm (0, β₀ S.s)) = a.u z := by
      rw [hPm0]; exact (ev_apply S (a.u z) S.center p).trans hcp
    show ev S (a.u z) S.center (Pm (0, β₀ S.s)) ∈ c.W
    rw [e1]; exact hcW
  obtain ⟨r1, hr1, hsub1⟩ := Metric.isOpen_iff.1 hO'o 0 h0O'
  obtain ⟨ρ, hρ, hrO⟩ : ∃ ρ : ℝ, 0 < ρ ∧ closedBall (0:ℂ) ρ ⊆ {ζ : ℂ | (ζ, β₀ S.s) ∈ U} ∩
      (fun ζ : ℂ => ev S (a.u z) S.center (Pm (ζ, β₀ S.s))) ⁻¹' c.W :=
    ⟨r1/2, by positivity, (closedBall_subset_ball (by linarith)).trans hsub1⟩
  have hβt : Tendsto (fun j => β₀ (t j).val.base) (l : Filter K) (𝓝 (β₀ S.s)) :=
    (β₀.continuousAt hsβ).tendsto.comp hbase
  have hsrc : ∀ᶠ j in (l : Filter K), (t j).val.base ∈ β₀.source :=
    hbase (β₀.open_source.mem_nhds hsβ)
  have hpair : ∀ ζ : ℂ, Tendsto (fun q : K × ℂ => (q.2, β₀ (t q.1).val.base))
      ((l : Filter K) ×ˢ 𝓝 ζ) (𝓝 (ζ, β₀ S.s)) := fun ζ => by
    rw [nhds_prod_eq]; exact tendsto_snd.prod_mk (hβt.comp tendsto_fst)
  have hunif1 : ∀ ζ : ℂ, (ζ, β₀ S.s) ∈ U →
      Tendsto (fun q : K × ℂ => ev S (a.u z) (t q.1).val (Pm (q.2, β₀ (t q.1).val.base)))
        ((l : Filter K) ×ˢ 𝓝 ζ) (𝓝 (ev S (a.u z) S.center (Pm (ζ, β₀ S.s)))) := by
    intro ζ hζ
    have hev : ∀ᶠ q : K × ℂ in (l : Filter K) ×ˢ 𝓝 ζ, (q.2, β₀ (t q.1).val.base) ∈ U ∧
        S.P.F.proj (Pm (q.2, β₀ (t q.1).val.base)) = (t q.1).val.base := by
      have h1 : ∀ᶠ q : K × ℂ in (l : Filter K) ×ˢ 𝓝 ζ, (q.2, β₀ (t q.1).val.base) ∈ U :=
        (hpair ζ).eventually (hU.mem_nhds hζ)
      have h2 : ∀ᶠ q : K × ℂ in (l : Filter K) ×ˢ 𝓝 ζ, (t q.1).val.base ∈ β₀.source :=
        tendsto_fst.eventually hsrc
      filter_upwards [h1, h2] with q hq1 hq2
      refine ⟨hq1, ?_⟩
      rw [(hfib _ hq1).2.2.1]; exact β₀.left_inv hq2
    refine Aux.tendsto_snd_of_graph S.input.graphMetric _ (fun q : K × ℂ => (t q.1).val.graph)
      S.center.graph hG0c (hgraph.comp tendsto_fst)
      (fun q => (Pm (q.2, β₀ (t q.1).val.base),
        ev S (a.u z) (t q.1).val (Pm (q.2, β₀ (t q.1).val.base)))) ?_
      (c := Pm (ζ, β₀ S.s)) ?_ ?_
    · filter_upwards [hev] with q hq
      unfold AN.GWTuple.graph
      refine Set.mem_range.2 ⟨⟨_, hq.2⟩, ?_⟩
      exact Prod.ext rfl (ev_apply S (a.u z) (t q.1).val ⟨_, hq.2⟩).symm
    · exact ((hPm.continuousOn.continuousAt (hU.mem_nhds hζ)).tendsto.comp (hpair ζ))
    · rintro w hw hw1
      obtain ⟨c', rfl⟩ := Set.mem_range.1 hw
      have hw' : c'.val = Pm (ζ, β₀ S.s) := hw1
      show S.center.map c' = ev S (a.u z) S.center (Pm (ζ, β₀ S.s))
      rw [← hw']; exact (ev_apply S (a.u z) S.center c').symm
  have hgood : ∀ᶠ j in (l : Filter K), ∀ ζ ∈ closedBall (0:ℂ) ρ,
      (ζ, β₀ (t j).val.base) ∈ U ∧ (t j).val.base ∈ β₀.source ∧
      ev S (a.u z) (t j).val (Pm (ζ, β₀ (t j).val.base)) ∈ c.W := by
    have hs : {q : K × ℂ | (q.2, β₀ (t q.1).val.base) ∈ U ∧ (t q.1).val.base ∈ β₀.source ∧
        ev S (a.u z) (t q.1).val (Pm (q.2, β₀ (t q.1).val.base)) ∈ c.W} ∈
        (l : Filter K) ×ˢ 𝓝ˢ (closedBall (0:ℂ) ρ) := by
      refine (isCompact_closedBall (0:ℂ) ρ).mem_prod_nhdsSet_of_forall fun ζ hζ => ?_
      have hζ' := hrO hζ
      have h1 : ∀ᶠ q : K × ℂ in (l : Filter K) ×ˢ 𝓝 ζ, (q.2, β₀ (t q.1).val.base) ∈ U :=
        (hpair ζ).eventually (hU.mem_nhds hζ'.1)
      have h2 : ∀ᶠ q : K × ℂ in (l : Filter K) ×ˢ 𝓝 ζ, (t q.1).val.base ∈ β₀.source :=
        tendsto_fst.eventually hsrc
      have h3 : ∀ᶠ q : K × ℂ in (l : Filter K) ×ˢ 𝓝 ζ,
          ev S (a.u z) (t q.1).val (Pm (q.2, β₀ (t q.1).val.base)) ∈ c.W :=
        (hunif1 ζ hζ'.1).eventually (c.W_open.mem_nhds hζ'.2)
      filter_upwards [h1, h2, h3] with q q1 q2 q3
      exact ⟨q1, q2, q3⟩
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hs
    filter_upwards [hA] with j hj ζ hζ
    exact hAB (Set.mk_mem_prod hj (subset_of_mem_nhdsSet hB hζ))
  have hsolve : ∀ t' : AN.GWTuple S.input, t'.base ∈ β₀.source →
      ∀ ζ : ℂ, (ζ, β₀ t'.base) ∈ U → ev S (a.u z) t' (Pm (ζ, β₀ t'.base)) ∈ c.W →
      ∃ w0 : (S.P.geom.norm t'.base).surface.carrier,
        ((S.P.geom.norm t'.base).ν w0).val = Pm (ζ, β₀ t'.base) ∧
          t'.map ((S.P.geom.norm t'.base).ν w0) ∈ c.W := by
    intro t' hbs ζ hu hW
    have hpr : S.P.F.proj (Pm (ζ, β₀ t'.base)) = t'.base := by
      rw [(hfib _ hu).2.2.1]; exact β₀.left_inv hbs
    obtain ⟨w0, hw0⟩ := (S.P.geom.norm t'.base).onto ⟨Pm (ζ, β₀ t'.base), hpr⟩
    have hv : ((S.P.geom.norm t'.base).ν w0).val = Pm (ζ, β₀ t'.base) := by rw [hw0]
    refine ⟨w0, hv, ?_⟩
    rw [← ev_apply S (a.u z) t' ((S.P.geom.norm t'.base).ν w0), hv]; exact hW
  let F : K → ℂ → BallModel k := fun j => discMap S (a.u z) (t j).val Pm (β₀ (t j).val.base) c
  let F0 : ℂ → BallModel k := discMap S (a.u z) S.center Pm (β₀ S.s) c
  have hF : ∀ᶠ j in (l : Filter K), ContDiffOn ℝ ∞ (F j) (ball (0:ℂ) ρ) := by
    filter_upwards [hgood] with j hj ζ hζ
    have hj' := hj ζ (ball_subset_closedBall hζ)
    obtain ⟨w0, hw0, hW'⟩ := hsolve (t j).val hj'.2.1 ζ hj'.1 hj'.2.2
    exact (fibre_eq S hhol (a.u z) (t j).val (t j).property U hU Pm Nb hN Z β₀ hfib hback hsl
      hZ hinj hPm c ζ hj'.2.1 hj'.1 w0 hw0 hW').1.contDiffWithinAt
  have hF0 : ContDiffOn ℝ ∞ F0 (ball (0:ℂ) ρ) := by
    intro ζ hζ
    have h' := hrO (ball_subset_closedBall hζ)
    obtain ⟨w0, hw0, hW'⟩ := hsolve S.center hsβ ζ h'.1 h'.2
    exact (fibre_eq S hhol (a.u z) S.center h U hU Pm Nb hN Z β₀ hfib hback hsl
      hZ hinj hPm c ζ hsβ h'.1 w0 hw0 hW').1.contDiffWithinAt
  have hF00 : F0 0 = 0 := by
    show c.χ (ev S (a.u z) S.center (Pm (0, β₀ S.s))) = 0
    rw [hPm0]; exact (congrArg c.χ ((ev_apply S (a.u z) S.center p).trans hcp)).trans hcχ
  have hunif : TendstoUniformlyOn F F0 (l : Filter K) (ball (0:ℂ) ρ) := by
    refine TendstoUniformlyOn.mono ?_ ball_subset_closedBall
    refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall (0:ℂ) ρ)).1 ?_
    refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx => ?_
    have hx' := hrO hx
    obtain ⟨w0, hw0, hW'⟩ := hsolve S.center hsβ x hx'.1 hx'.2
    have hc0 : ContinuousAt F0 x := (fibre_eq S hhol (a.u z) S.center h U hU Pm Nb hN Z β₀ hfib
      hback hsl hZ hinj hPm c x hsβ hx'.1 w0 hw0 hW').1.continuousAt
    have h1 : Tendsto (fun q : K × ℂ => F0 q.2) ((l : Filter K) ×ˢ 𝓝[closedBall (0:ℂ) ρ] x)
        (𝓝 (F0 x)) := hc0.tendsto.comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
    have h2 : Tendsto (fun q : K × ℂ => F q.1 q.2) ((l : Filter K) ×ˢ 𝓝[closedBall (0:ℂ) ρ] x)
        (𝓝 (F0 x)) := by
      have h3 := (hunif1 x hx'.1).mono_left
        (Filter.prod_mono le_rfl (nhdsWithin_le_nhds (s := closedBall (0:ℂ) ρ)))
      exact (c.χ_smooth.continuousOn.continuousAt (c.W_open.mem_nhds hx'.2)).tendsto.comp h3
    exact (h1.prod_mk_nhds h2).mono_right (nhds_le_uniformity _)
  set bs := Module.finBasis ℝ S.E
  let pk : K → BaseModel g (n+S.stab.ℓ) × (Fin (∑ i, (α i).r) → ℂ) ×
      (Fin (Module.finrank ℝ S.E) → ℝ) :=
    fun j => (β₀ (t j).val.base, fun i => Zs i ((t j).val.pts i).val,
      fun m => bs.repr (t j).val.param m)
  let p0 : BaseModel g (n+S.stab.ℓ) × (Fin (∑ i, (α i).r) → ℂ) ×
      (Fin (Module.finrank ℝ S.E) → ℝ) :=
    (β₀ S.s, fun i => Zs i (S.center.pts i).val, fun m => bs.repr S.center.param m)
  have hpk : Tendsto pk (l : Filter K) (𝓝 p0) := by
    refine hβt.prod_mk_nhds (Tendsto.prod_mk_nhds ?_ ?_)
    · exact tendsto_pi_nhds.2 fun i =>
        (((hZs i).continuousOn.continuousAt ((hNs i).mem_nhds (hpNs i))).tendsto.comp (hpts i))
    · refine tendsto_pi_nhds.2 fun m => ?_
      exact (((bs.coord m).continuous_of_finiteDimensional).tendsto _).comp hparam
  have hnear : ∀ᶠ j in (l : Filter K), ∀ i,
      Pms i (Zs i ((t j).val.pts i).val, β₀ (t j).val.base) = ((t j).val.pts i).val ∧
      (Zs i ((t j).val.pts i).val, β₀ (t j).val.base) ∈ Us i := by
    rw [eventually_all]; intro i
    filter_upwards [(hpts i) ((hNs i).mem_nhds (hpNs i))] with j hj
    have hb : S.P.F.proj ((t j).val.pts i).val = (t j).val.base := ((t j).val.pts i).property
    have h2 := (hbacks i _ hj).2.2
    have h3 := (hbacks i _ hj).2.1
    rw [hβs' i, hb] at h2 h3
    exact ⟨h2, h3⟩
  have hG : ∀ m, AN.IsSmoothVerticalForm (S.lam.value (bs m)) := fun m => S.lam.smooth (bs m)
  unfold AN.IsSmoothVerticalForm at hG
  choose Gf hGfs hGfv using hG
  have hfp : ∀ w ∈ dom S U (k := k) (d := Module.finrank ℝ S.E) Us,
      S.P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ))
        (fun i => Pms i (w.2.2.1 i, w.2.1)) (Pm (w.1.1, w.2.1)) := by
    rintro w ⟨hu, hus, -⟩
    refine ⟨hsl (hfib _ hu).1, fun i => ⟨hsls i (hfibs i _ (hus i)).1, ?_⟩⟩
    rw [(hfibs i _ (hus i)).2.2.1, (hfib _ hu).2.2.1, hβs' i]
  have hθ : ∀ w ∈ dom S U (k := k) (d := Module.finrank ℝ S.E) Us,
      theta S U Pm c Pms w = ((fun i => Pms i (w.2.2.1 i, w.2.1)),
        (⟨Pm (w.1.1, w.2.1), mfderiv 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) Pm
          (w.1.1, w.2.1) ((1:ℂ), (0 : BaseModel g (n+S.stab.ℓ)))⟩ :
          TangentBundle 𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) S.P.T), c.ψ w.1.2) := by
    rintro w ⟨hu, -, -⟩
    unfold theta
    rw [fibreTangent_apply S U Pm hU hPm hu]
  have hv : ∀ w ∈ dom S U (k := k) (d := Module.finrank ℝ S.E) Us,
      (mfderiv 𝓘(ℝ, ℂ × BaseModel g (n+S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n+S.stab.ℓ)) Pm (w.1.1, w.2.1)
        ((1:ℂ), (0 : BaseModel g (n+S.stab.ℓ))) : TotalModel g (n+S.stab.ℓ)) ∈
      S.P.F.vertical 𝓘(ℝ, BaseModel g (n+S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n+S.stab.ℓ))
        (Pm (w.1.1, w.2.1)) :=
    fun w hw => dPm_vertical S U Pm β₀ hU (fun u hu => (hfib u hu).2.2.1) hPm _ hw.1
  have hrhs : ContDiffOn ℝ ∞ (rhs S U Pm c Pms Gf)
      (dom S U (k := k) (d := Module.finrank ℝ S.E) Us) := by
    refine rhs_smooth S U Pm c Pms hU hPm Us hPms _ Gf hGfs ?_ ?_
    · intro w hw; rw [hθ w hw]; exact And.intro (hfp w hw) (hv w hw)
    · intro w hw m; rw [hθ w hw]
      exact congrArg Bundle.TotalSpace.proj (hGfv m _ _ (hfp w hw) (c.ψ w.1.2) ⟨_, hv w hw⟩)
  have h0 : (((0:ℂ), (0 : BallModel k)), p0) ∈ dom S U (k := k) (d := Module.finrank ℝ S.E) Us := by
    refine And.intro hu0 (And.intro (fun i => ?_) (mem_ball_self two_pos))
    have := (hbacks i _ (hpNs i)).2.1
    rwa [hβs' i, hprc i] at this
  have heq : ∀ᶠ j in (l : Filter K), ∀ ζ ∈ ball (0:ℂ) ρ,
      fderiv ℝ (F j) ζ 1 + c.j (F j ζ) (fderiv ℝ (F j) ζ Complex.I) =
        rhs S U Pm c Pms Gf ((ζ, F j ζ), pk j) := by
    filter_upwards [hgood, hnear] with j hj hnj ζ hζ
    have hj' := hj ζ (ball_subset_closedBall hζ)
    obtain ⟨w0, hw0, hW'⟩ := hsolve (t j).val hj'.2.1 ζ hj'.1 hj'.2.2
    obtain ⟨hIF, v, hv', hfe⟩ := (fibre_eq S hhol (a.u z) (t j).val (t j).property U hU Pm Nb hN Z
      β₀ hfib hback hsl hZ hinj hPm c ζ hj'.2.1 hj'.1 w0 hw0 hW').2.2
    have hFz : F j ζ = c.χ ((t j).val.map ((S.P.geom.norm (t j).val.base).ν w0)) := by
      show c.χ (ev S (a.u z) (t j).val (Pm (ζ, β₀ (t j).val.base))) = _
      rw [← hw0, ev_apply]
    have hψ : c.ψ (F j ζ) = (t j).val.map ((S.P.geom.norm (t j).val.base).ν w0) := by
      rw [hFz]; exact c.ψχ _ hW'
    have hy : F j ζ ∈ ball (0 : BallModel k) 2 := by rw [hFz]; exact c.χ_mem _ hW'
    have hval := rhs_value S U Pm c hU hPm bs Gf hGfv Pms ((ζ, F j ζ), pk j) hj'.1 hy
      (fun i => ((t j).val.pts i).val) (funext fun i => (hnj i).1) hIF v hv' (t j).val.param
      (bs.sum_repr _)
    have hcongr : ∀ x y : X, x = y →
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ x (S.lam.value (t j).val.param
          ⟨((fun i => ((t j).val.pts i).val), Pm (ζ, β₀ (t j).val.base)), hIF⟩ x v) :
            BallModel k) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel k) c.χ y (S.lam.value (t j).val.param
          ⟨((fun i => ((t j).val.pts i).val), Pm (ζ, β₀ (t j).val.base)), hIF⟩ y v) := by
      rintro x y rfl; rfl
    refine hfe.trans (Eq.trans ?_ hval.symm)
    exact congrArg ((-2 : ℝ) • ·) (hcongr ((t j).val.map ((S.P.geom.norm (t j).val.base).ν w0))
      (c.ψ (F j ζ)) hψ.symm)
  obtain ⟨δ, hδ, hδρ, hC1⟩ := Graph.tendsto_fderiv_perturbed (n := k) c.j c.j_smooth c.j_sq
    (rhs S U Pm c Pms Gf) (isOpen_dom S U hU Us hUs) hrhs (p0 := p0) h0 (l : Filter K) pk hpk F F0
    hρ hF hF0 hF00 hunif heq
  obtain ⟨cD, hcD, hxcD, pr, hpr, hnsurj, hker, hmodel⟩ := S.stab.D.localModel (a.u z) hz
  have hint : a.u z ∉ S.stab.D.bdry ∧ ∀ y ∈ cD.source,
      (y ∈ S.stab.D.carrier ↔ pr (𝓘(ℝ, V) (cD y)) = 0) ∧ y ∉ S.stab.D.bdry := by
    rcases hmodel with h' | ⟨hb, -⟩
    · exact h'
    · have hb' : z ∈ a.u ⁻¹' S.stab.D.bdry := hb
      rw [S.stab.transverse.2.1] at hb'
      exact absurd hb' (Set.not_mem_empty z)
  have hθν : ∀ b : a.domain.curve.N, (S.P.geom.norm S.s).ν (S.P.norm S.s (S.iso.lift b)) =
      S.P.realise S.s (S.iso.hom (a.domain.curve.ν b)) := by
    intro b
    rw [← S.P.descent]; exact congrArg (S.P.realise S.s) (S.iso.hom_ν b).symm
  have hcθ : ∀ b : a.domain.curve.N,
      S.center.map ((S.P.geom.norm S.s).ν (S.P.norm S.s (S.iso.lift b))) =
        a.u (a.domain.curve.ν b) := by
    intro b
    rw [hθν b]
    show a.u (S.iso.hom.symm ((S.P.realise S.s).symm (S.P.realise S.s
      (S.iso.hom (a.domain.curve.ν b))))) = _
    rw [Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]
  obtain ⟨θ, hθ⟩ : ∃ θ : a.domain.curve.N → (S.P.geom.norm S.s).surface.carrier,
      θ = fun b => S.P.norm S.s (S.iso.lift b) := ⟨_, rfl⟩
  have hθr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ θ := by
    rw [hθ]
    exact contMDiffOn_univ.1 (Local.realOfComplex
      (contMDiffOn_univ.2 ((S.P.norm S.s).contMDiff.comp S.iso.lift.contMDiff)))
  have hνw0 : (S.P.geom.norm S.s).ν (θ (branchAt a.domain z)) = p := by
    rw [hpdef, hθ]
    exact (hθν (branchAt a.domain z)).trans (by rw [branchAt_spec])
  have hw0v : ((S.P.geom.norm S.s).ν (θ (branchAt a.domain z))).val = Pm (0, β₀ S.s) := by
    rw [hνw0, hPm0]
  have hW0 : S.center.map ((S.P.geom.norm S.s).ν (θ (branchAt a.domain z))) ∈ c.W := by
    rw [hνw0, hcp]; exact hcW
  obtain ⟨c0, hc0, hfd⟩ := (fibre_eq S hhol (a.u z) S.center h U hU Pm Nb hN Z β₀ hfib hback hsl
    hZ hinj hPm c 0 hsβ hu0 (θ (branchAt a.domain z)) hw0v hW0).2.1
  have hL0 : Function.Surjective
      ((fderiv ℝ (fun y => pr (cD (c.ψ y))) 0).comp (fderiv ℝ F0 0)) :=
    surj_of_transverse S z hz c hcW hcχ cD hcD hxcD pr
      (fun y => by obtain ⟨v, hv⟩ := hnsurj y; exact ⟨v, hv⟩)
      (fun s hs => by rw [hker]; exact LinearMap.mem_ker.2 hs)
      (fun s hs => by rw [hker] at hs; exact LinearMap.mem_ker.1 hs)
      (fun w => S.center.map ((S.P.geom.norm S.s).ν w)) hsm0 θ hθr
      (fun b => by rw [hθ]; exact hcθ b) (fderiv ℝ F0 0) c0 hc0 hfd
  have hψ0 : c.ψ 0 = a.u z := by rw [← hcχ]; exact c.ψχ _ hcW
  obtain ⟨δ', hδ', hδ'ρ, hev⟩ := Zero.zeros_unique F F0 (fun y => pr (cD (c.ψ y)))
    (ball 0 2 ∩ c.ψ ⁻¹' cD.source)
    (c.ψ_smooth.continuousOn.isOpen_inter_preimage isOpen_ball cD.open_source)
    ⟨mem_ball_self two_pos, by show c.ψ 0 ∈ cD.source; rw [hψ0]; exact hxcD⟩
    (pr.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_of_mem_maximalAtlas hcD).comp (c.ψ_smooth.mono inter_subset_left)
        inter_subset_right)))
    ρ hρ hF0 hF00 hF hunif δ hδ hC1 hL0
  refine ⟨Nb ∩ Z ⁻¹' ball 0 δ', (hZ.continuousOn.isOpen_inter_preimage hN isOpen_ball).mem_nhds
    ⟨hpN, by show Z p.val ∈ ball 0 δ'; rw [hZ0]; exact mem_ball_self hδ'⟩, ?_⟩
  filter_upwards [hgood, hev] with j hj hej
  intro w₁ w₂ h1 h2 hD1 hD2
  have hzero : ∀ w : S.P.F.fibre (t j).val.base, w.val ∈ Nb ∩ Z ⁻¹' ball 0 δ' →
      (t j).val.map w ∈ S.stab.D.carrier →
      Z w.val ∈ closedBall (0:ℂ) δ' ∧ pr (cD (c.ψ (F j (Z w.val)))) = 0 ∧
        Pm (Z w.val, β₀ (t j).val.base) = w.val := by
    intro w hwN hwD
    have hζ : Z w.val ∈ closedBall (0:ℂ) δ' := ball_subset_closedBall hwN.2
    have hpr' : S.P.F.proj w.val = (t j).val.base := w.property
    have hPw : Pm (Z w.val, β₀ (t j).val.base) = w.val := by
      have := (hback w.val hwN.1).2.2; rwa [hpr'] at this
    refine ⟨hζ, ?_, hPw⟩
    have hj' := hj _ (closedBall_subset_closedBall hδ'ρ.le hζ)
    have hFw : F j (Z w.val) = c.χ ((t j).val.map w) := by
      show c.χ (ev S (a.u z) (t j).val (Pm (Z w.val, β₀ (t j).val.base))) = _
      rw [hPw, ev_apply]
    have hmapW : (t j).val.map w ∈ c.W := by
      have := hj'.2.2; rwa [hPw, ev_apply] at this
    have hsrc' : (t j).val.map w ∈ cD.source := by
      have : c.ψ (F j (Z w.val)) ∈ cD.source := (hej.1 _ hζ).2
      rwa [hFw, c.ψχ _ hmapW] at this
    rw [hFw, c.ψχ _ hmapW]
    exact (hint.2 _ hsrc').1.1 hwD
  obtain ⟨hz1, hG1, hP1⟩ := hzero w₁ h1 hD1
  obtain ⟨hz2, hG2, hP2⟩ := hzero w₂ h2 hD2
  have hZZ := hej.2 _ hz1 _ hz2 hG1 hG2
  apply Subtype.ext
  rw [← hP1, ← hP2, hZZ]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Persist
