import ImplicitAtlas.Impl.Full.GW.LiftUniqueness.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.DbarDeriv

/-!
# Local `C¹` regularity of varied maps in adapted charts and lift uniqueness along curves

Prepares the `C¹` regularity and partial derivatives required by `parametricLocalZero`, together
with a curve version of `LiftUniqueness` deducing `f.φ (t • u) i = b₁.φ (γ t) i` near `t = 0`
from equality of divisor preimages.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

section LocalZeroData

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Any chart in the maximal `C^∞` atlas is `ContMDiffAt` on its source. -/
lemma contMDiffAt_of_mem_maxAtlas [IsManifold 𝓘(ℝ, V) ∞ X] {ch : PartialHomeomorph X V}
    (hch : ch ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    {x : X} (hx : x ∈ ch.source) :
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ch x :=
  (contMDiffOn_of_mem_maximalAtlas hch).contMDiffAt (ch.open_source.mem_nhds hx)

/-- Coordinate expression of `ch ∘ c.exp` using the tangent trivialization at `x₀`. -/
def expInChart {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Model a k p}
    (c : Coordinates M) (x₀ : X) (ch : PartialHomeomorph X V) (q : V × V) : V :=
  ch (c.exp ((chartAt V x₀).symm q.1) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm q.1 q.2))

lemma contDiffAt_expInChart {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Model a k p}
    (c : Coordinates M) (x₀ : X) {ch : PartialHomeomorph X V}
    (hch : letI := J.ac.manifold; ch ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    (hx₀ : x₀ ∈ ch.source) :
    ContDiffAt ℝ ∞ (expInChart c x₀ ch) (chartAt V x₀ x₀, 0) := by
  letI := J.ac.manifold
  let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x₀
  have hx : x₀ ∈ (chartAt V x₀).source := mem_chart_source V x₀
  have htx : chartAt V x₀ x₀ ∈ (chartAt V x₀).target := (chartAt V x₀).map_source hx
  let ι : V × V → TangentBundle 𝓘(ℝ, V) X := fun q =>
    e.toPartialHomeomorph.symm ((chartAt V x₀).symm q.1, q.2)
  have hι_sm : ContMDiffAt (𝓘(ℝ, V × V)) 𝓘(ℝ, V).tangent ∞ ι (chartAt V x₀ x₀, 0) := by
    have hchi := contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := x₀) (H := V) (n := ∞)
    have hfst : ContMDiffAt (𝓘(ℝ, V × V)) 𝓘(ℝ, V) ∞
        (fun q : V × V => (chartAt V x₀).symm q.1) (chartAt V x₀ x₀, 0) :=
      (hchi.contMDiffAt ((chartAt V x₀).open_target.mem_nhds htx)).comp (chartAt V x₀ x₀, 0)
        contDiff_fst.contMDiff.contMDiffAt
    have hpair : ContMDiffAt (𝓘(ℝ, V × V)) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
        (fun q : V × V => ((chartAt V x₀).symm q.1, q.2)) (chartAt V x₀ x₀, 0) :=
      hfst.prod_mk contDiff_snd.contMDiff.contMDiffAt
    have hmem : ((chartAt V x₀).symm (chartAt V x₀ x₀), (0 : V)) ∈ e.target := by
      rw [(chartAt V x₀).left_inv hx]; exact e.mem_target.2 hx
    exact ((Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
      (e.open_target.mem_nhds hmem)).comp (chartAt V x₀ x₀, 0) hpair
  have hι0 : ι (chartAt V x₀ x₀, 0) = ⟨x₀, 0⟩ := by
    dsimp only [ι]
    rw [triv_symm_eq_mfderiv x₀ (chartAt V x₀ x₀) 0 htx, (chartAt V x₀).left_inv hx, map_zero]
  have hexp_sm : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
      (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) (ι (chartAt V x₀ x₀, 0)) := by
    rw [hι0]; exact c.smooth x₀
  have hch_sm : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ ch
      (c.exp (ι (chartAt V x₀ x₀, 0)).1 (ι (chartAt V x₀ x₀, 0)).2) := by
    rw [hι0, c.based]
    exact contMDiffAt_of_mem_maxAtlas hch hx₀
  have hcomp : ContMDiffAt (𝓘(ℝ, V × V)) 𝓘(ℝ, V) ∞
      (fun q : V × V => ch (c.exp (ι q).1 (ι q).2)) (chartAt V x₀ x₀, 0) :=
    hch_sm.comp (chartAt V x₀ x₀, 0) (hexp_sm.comp (chartAt V x₀ x₀, 0) hι_sm)
  have heq : expInChart c x₀ ch =ᶠ[𝓝 (chartAt V x₀ x₀, 0)]
      (fun q : V × V => ch (c.exp (ι q).1 (ι q).2)) := by
    have hnb : (chartAt V x₀).target ×ˢ (univ : Set V) ∈ 𝓝 (chartAt V x₀ x₀, 0) :=
      ((chartAt V x₀).open_target.prod isOpen_univ).mem_nhds ⟨htx, mem_univ _⟩
    filter_upwards [hnb] with q hq
    dsimp only [expInChart, ι]
    rw [triv_symm_eq_mfderiv x₀ q.1 q.2 hq.1]
  exact (contMDiffAt_iff_contDiffAt.mp hcomp).congr_of_eventuallyEq heq

/-- Directional derivative of `ch (c.exp x₀ (t • v))` at `t = 0`. -/
lemma hasDerivAt_ch_exp_ray {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Model a k p}
    (c : Coordinates M) {x₀ : X} {ch : PartialHomeomorph X V}
    (hch : letI := J.ac.manifold; ch ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    (hx₀ : x₀ ∈ ch.source) (v : TangentSpace 𝓘(ℝ, V) x₀) :
    HasDerivAt (fun t : ℝ => ch (c.exp x₀ (t • v)))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch x₀ v) 0 := by
  letI := J.ac.manifold
  let vV : V := v
  have hexp_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp x₀ w) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
        (fun w : V => (⟨x₀, w⟩ : TangentBundle 𝓘(ℝ, V) X)) 0 := by
      let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x₀
      have hx : x₀ ∈ (chartAt V x₀).source := mem_chart_source V x₀
      have htx : chartAt V x₀ x₀ ∈ (chartAt V x₀).target := (chartAt V x₀).map_source hx
      have heq : (fun w : V => (⟨x₀, w⟩ : TangentBundle 𝓘(ℝ, V) X)) =
          fun w => e.toPartialHomeomorph.symm (x₀, w) := by
        funext w
        have h := triv_symm_eq_mfderiv x₀ (chartAt V x₀ x₀) w htx
        rw [(chartAt V x₀).left_inv hx, mfderiv_chartAt_symm_self x₀] at h
        exact h.symm
      rw [heq]
      have hmem : ((x₀, (0 : V)) : X × V) ∈ e.target := e.mem_target.2 hx
      exact ((Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
        (e.open_target.mem_nhds hmem)).comp (0 : V)
        (contMDiffAt_const.prod_mk contMDiffAt_id)
    exact ((c.smooth x₀).comp (0 : V) h1).mdifferentiableAt (by simp)
  have hch_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) ch (c.exp x₀ 0) := by
    rw [c.based]
    exact (contMDiffAt_of_mem_maxAtlas hch hx₀).mdifferentiableAt (by simp)
  have hcomp_md : HasFDerivAt (fun w : V => ch (c.exp x₀ w))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch ∘ fun w : V => c.exp x₀ w) 0) 0 := by
    have hmd := hch_md.comp (0 : V) hexp_md
    exact hasMFDerivAt_iff_hasFDerivAt.mp hmd.hasMFDerivAt
  have hchain : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch ∘ fun w : V => c.exp x₀ w) 0 vV =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch x₀ v := by
    have h1 := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V)) (0 : V)
      (g := (ch : X → V)) (f := fun w : V => c.exp x₀ w) hch_md hexp_md
    have h2 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch ∘ fun w : V => c.exp x₀ w) 0 vV =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch (c.exp x₀ 0)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp x₀ w) 0 vV) :=
      congrArg (fun L => L vV) h1
    rw [c.based] at h2
    have hlin : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => c.exp x₀ w) 0 vV = v := c.linearization x₀ v
    exact h2.trans (congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ch x₀) hlin)
  have hray : HasDerivAt (fun t : ℝ => t • vV) vV 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const vV
  have hcomp_md' : HasFDerivAt (fun w : V => ch (c.exp x₀ w))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (ch ∘ fun w : V => c.exp x₀ w) 0) ((0 : ℝ) • vV) := by
    simpa using hcomp_md
  have hres := hcomp_md'.comp_hasDerivAt (0 : ℝ) hray
  exact hchain ▸ hres

/-- `C¹` regularity of `y ↦ mfderiv (chartAt V x₀) (a.u (ν (ψ.symm y))) (M.ξ u (ν (ψ.symm y)))`. -/
lemma contDiffAt_xi_in_planeChart {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    (M : Model a k p) (u : M.U)
    (ψ : PartialHomeomorph a.domain.curve.N EL.PlaneCoord)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target)
    {z₀ : a.domain.curve.N} (hz₀_src : z₀ ∈ ψ.source) :
    let x₀ := a.u (a.domain.curve.ν z₀)
    ContDiffAt ℝ 1
      (fun y : EL.PlaneCoord =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (a.u (a.domain.curve.ν (ψ.symm y)))
          (M.ξ u (a.domain.curve.ν (ψ.symm y))) : V))
      (ψ z₀) := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let x₀ := a.u (a.domain.curve.ν z₀)
  let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x₀
  obtain ⟨ic, hzc_src, hzc_core⟩ := M.H.covers z₀
  let y₀ := ψ z₀
  have hy₀_t : y₀ ∈ ψ.target := ψ.map_source hz₀_src
  let g_coord : EL.PlaneCoord → EL.PlaneCoord := fun y => M.H.coord ic (ψ.symm y)
  have hg_sm : ContMDiffAt 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, EL.PlaneCoord) ∞ g_coord y₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ∞ ψ.symm y₀ :=
      hψ_inv.contMDiffAt (ψ.open_target.mem_nhds hy₀_t)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) ∞ (M.H.coord ic) (ψ.symm y₀) := by
      rw [ψ.left_inv hz₀_src]
      exact (M.H.smooth ic).contMDiffAt ((M.H.coord ic).open_source.mem_nhds hzc_src)
    exact h2.comp y₀ h1
  have hg0 : g_coord y₀ = M.H.coord ic z₀ := by simp [g_coord, y₀, ψ.left_inv hz₀_src]
  have hg_c1 : ContDiffAt ℝ 1 g_coord y₀ :=
    (contMDiffAt_iff_contDiffAt.mp hg_sm).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcomp_c1 : ContDiffAt ℝ 1 (fun y : EL.PlaneCoord =>
      (g_coord y, fun j => M.H.source (M.ξ u) ic j (g_coord y))) y₀ := by
    refine hg_c1.prod (contDiffAt_pi.2 fun j => ?_)
    have hj := (Coords.contDiffOn_components M u ic j).contDiffAt
      ((M.H.isOpen ic).mem_nhds (hg0.symm ▸ hzc_core))
    exact hj.comp y₀ hg_c1
  have hlift_sm : ContMDiffAt 𝓘(ℝ, EL.PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V).tangent 1
      (Coords.liftPoint M ic)
      (g_coord y₀, fun j => M.H.source (M.ξ u) ic j (g_coord y₀)) :=
    ((Coords.contMDiffOn_liftPoint M ic).contMDiffAt
      (((M.H.isOpen ic).prod isOpen_univ).mem_nhds ⟨hg0.symm ▸ hzc_core, mem_univ _⟩)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hlift0 : Coords.liftPoint M ic
      (g_coord y₀, fun j => M.H.source (M.ξ u) ic j (g_coord y₀)) =
      ⟨x₀, M.ξ u (a.domain.curve.ν z₀)⟩ := by
    rw [hg0]
    exact Coords.liftPoint_eq M ic (fun z => M.ξ u (a.domain.curve.ν z)) hzc_src hzc_core
  have htriv_sm : ContMDiffAt 𝓘(ℝ, V).tangent (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 1 e
      (Coords.liftPoint M ic (g_coord y₀, fun j => M.H.source (M.ξ u) ic j (g_coord y₀))) := by
    rw [hlift0]
    have hmem : (⟨x₀, M.ξ u (a.domain.curve.ν z₀)⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ e.source :=
      e.mem_source.2 (mem_chart_source V x₀)
    exact ((Trivialization.contMDiffOn (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
      (e.open_source.mem_nhds hmem)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hcd_m : ContMDiffAt 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, V) 1
      (fun y : EL.PlaneCoord =>
        (e (Coords.liftPoint M ic (g_coord y, fun j => M.H.source (M.ξ u) ic j (g_coord y)))).2)
      y₀ :=
    (htriv_sm.comp y₀ (hlift_sm.comp y₀ (contMDiffAt_iff_contDiffAt.mpr hcomp_c1))).snd
  have hcd : ContDiffAt ℝ 1
      (fun y : EL.PlaneCoord =>
        (e (Coords.liftPoint M ic (g_coord y, fun j => M.H.source (M.ξ u) ic j (g_coord y)))).2)
      y₀ :=
    contMDiffAt_iff_contDiffAt.mp hcd_m
  refine hcd.congr_of_eventuallyEq ?_
  have hψ_cont : ContinuousAt ψ.symm y₀ :=
    hψ_inv.continuousOn.continuousAt (ψ.open_target.mem_nhds hy₀_t)
  have h1 : ∀ᶠ y in 𝓝 y₀, ψ.symm y ∈ (M.H.coord ic).source :=
    hψ_cont.eventually ((M.H.coord ic).open_source.mem_nhds (by rwa [ψ.left_inv hz₀_src]))
  have h2 : ∀ᶠ y in 𝓝 y₀, g_coord y ∈ M.H.core ic :=
    hg_c1.continuousAt.eventually ((M.H.isOpen ic).mem_nhds (hg0.symm ▸ hzc_core))
  have h3 : ∀ᶠ y in 𝓝 y₀, a.u (a.domain.curve.ν (ψ.symm y)) ∈ (chartAt V x₀).source :=
    (a.smooth.continuous.continuousAt.comp hψ_cont).eventually
      ((chartAt V x₀).open_source.mem_nhds
        (by dsimp only [Function.comp_apply]; rw [ψ.left_inv hz₀_src]; exact mem_chart_source V x₀))
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  change _ = (e (Coords.liftPoint M ic (M.H.coord ic (ψ.symm y),
    fun j => M.H.components (fun z => M.ξ u (a.domain.curve.ν z)) ic j (M.H.coord ic (ψ.symm y))))).2
  rw [Coords.liftPoint_eq M ic (fun z => M.ξ u (a.domain.curve.ν z)) hy1 hy2,
    triv_snd_eq_mfderiv x₀ _ hy3]

/-- `C^∞` regularity of `y ↦ chartAt V x₀ (a.u (ν (ψ.symm y)))` at `ψ z₀`. -/
lemma contDiffAt_u_in_planeChart {a : ThickenedMap J β α}
    (ψ : PartialHomeomorph a.domain.curve.N EL.PlaneCoord)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target)
    {z₀ : a.domain.curve.N} (hz₀_src : z₀ ∈ ψ.source) :
    let x₀ := a.u (a.domain.curve.ν z₀)
    ContDiffAt ℝ ∞
      (fun y : EL.PlaneCoord => chartAt V x₀ (a.u (a.domain.curve.ν (ψ.symm y))))
      (ψ z₀) := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let x₀ := a.u (a.domain.curve.ν z₀)
  have h1 : ContMDiffAt 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ∞ ψ.symm (ψ z₀) :=
    hψ_inv.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source hz₀_src))
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) (ψ.symm (ψ z₀)) :=
    a.smooth.contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V x₀) ((a.u ∘ a.domain.curve.ν) (ψ.symm (ψ z₀))) := by
    rw [Function.comp_apply, ψ.left_inv hz₀_src]
    exact (contMDiffOn_chart (I := 𝓘(ℝ, V)) (H := V) (x := x₀) (n := ∞)).contMDiffAt
      ((chartAt V x₀).open_source.mem_nhds (mem_chart_source V x₀))
  exact contMDiffAt_iff_contDiffAt.mp (h3.comp (ψ z₀) (h2.comp (ψ z₀) h1))

/-- `C¹` regularity of `(t, y) ↦ ch (vary c (t • u) (ν (ψ.symm y)))` at `(0, ψ z₀)`. -/
theorem contDiffAt_vary_ray_chart {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    {M : Model a k p} (c : Coordinates M) (u : M.U)
    (ψ : PartialHomeomorph a.domain.curve.N EL.PlaneCoord)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target)
    {z₀ : a.domain.curve.N} (hz₀_src : z₀ ∈ ψ.source)
    {ch : PartialHomeomorph X V}
    (hch : letI := J.ac.manifold; ch ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    (hx₀ : a.u (a.domain.curve.ν z₀) ∈ ch.source) :
    ContDiffAt ℝ 1
      (fun q : ℝ × EL.PlaneCoord =>
        ch (vary c (q.1 • u) (a.domain.curve.ν (ψ.symm q.2))))
      (0, ψ z₀) := by
  letI := J.ac.manifold
  let x₀ := a.u (a.domain.curve.ν z₀)
  let pMap : EL.PlaneCoord → V := fun y => chartAt V x₀ (a.u (a.domain.curve.ν (ψ.symm y)))
  let vMap : EL.PlaneCoord → V := fun y =>
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (a.u (a.domain.curve.ν (ψ.symm y)))
      (M.ξ u (a.domain.curve.ν (ψ.symm y)))
  have hp_c1 : ContDiffAt ℝ 1 pMap (ψ z₀) :=
    (contDiffAt_u_in_planeChart (J := J) ψ hψ_inv hz₀_src).of_le (WithTop.coe_le_coe.mpr le_top)
  have hv_c1 : ContDiffAt ℝ 1 vMap (ψ z₀) := contDiffAt_xi_in_planeChart M u ψ hψ_inv hz₀_src
  have hpair : ContDiffAt ℝ 1 (fun q : ℝ × EL.PlaneCoord => (pMap q.2, q.1 • vMap q.2)) ((0 : ℝ), ψ z₀) := by
    have h1 := hp_c1.comp ((0 : ℝ), ψ z₀) (contDiffAt_snd : ContDiffAt ℝ 1 Prod.snd ((0 : ℝ), ψ z₀))
    have h2 := hv_c1.comp ((0 : ℝ), ψ z₀) (contDiffAt_snd : ContDiffAt ℝ 1 Prod.snd ((0 : ℝ), ψ z₀))
    exact h1.prod (contDiffAt_fst.smul h2)
  have hpair0 : (pMap (ψ z₀), (0 : ℝ) • vMap (ψ z₀)) = (chartAt V x₀ x₀, (0 : V)) := by
    simp [pMap, ψ.left_inv hz₀_src, x₀]
  have hexp_c1 : ContDiffAt ℝ 1 (expInChart c x₀ ch) (pMap (ψ z₀), (0 : ℝ) • vMap (ψ z₀)) := by
    rw [hpair0]
    exact (contDiffAt_expInChart c x₀ hch hx₀).of_le (WithTop.coe_le_coe.mpr le_top)
  refine (hexp_c1.comp ((0 : ℝ), ψ z₀) hpair).congr_of_eventuallyEq ?_
  have hψ_cont : ContinuousAt (fun q : ℝ × EL.PlaneCoord => ψ.symm q.2) ((0 : ℝ), ψ z₀) :=
    ContinuousAt.comp (g := ψ.symm) (f := Prod.snd) (x := ((0 : ℝ), ψ z₀))
      (hψ_inv.continuousOn.continuousAt (ψ.open_target.mem_nhds (ψ.map_source hz₀_src)))
      continuousAt_snd
  have hsrc : ∀ᶠ q : ℝ × EL.PlaneCoord in 𝓝 (0, ψ z₀),
      a.u (a.domain.curve.ν (ψ.symm q.2)) ∈ (chartAt V x₀).source :=
    (a.smooth.continuous.continuousAt.comp hψ_cont).eventually
      ((chartAt V x₀).open_source.mem_nhds
        (by dsimp only [Function.comp_apply]; rw [ψ.left_inv hz₀_src]; exact mem_chart_source V x₀))
  filter_upwards [hsrc] with q hq
  change ch (c.exp (a.u (a.domain.curve.ν (ψ.symm q.2)))
      (M.ξ (q.1 • u) (a.domain.curve.ν (ψ.symm q.2)))) =
    ch (c.exp ((chartAt V x₀).symm (pMap q.2))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm (pMap q.2) (q.1 • vMap q.2)))
  have hinv := mfderiv_chartAt_symm_comp x₀ (a.u (a.domain.curve.ν (ψ.symm q.2))) hq
    (M.ξ u (a.domain.curve.ν (ψ.symm q.2)))
  rw [(chartAt V x₀).left_inv hq, map_smul, map_smul]
  exact congrArg (fun w => ch (c.exp (a.u (a.domain.curve.ν (ψ.symm q.2))) (q.1 • w))) hinv.symm

/-- `C¹` regularity of `(y, w) ↦ ch (vary c₁ (w 0 • u₀ + w 1 • u₁) (ν (ψ.symm y)))` at `(ψ z₀, 0)`. -/
theorem contDiffAt_vary_lin2_chart {a : ThickenedMap J β α} {k' : ℕ}
    {M₁ : Model a k' 2} (c₁ : Coordinates M₁) (u₀ u₁ : M₁.U)
    (ψ : PartialHomeomorph a.domain.curve.N EL.PlaneCoord)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target)
    {z₀ : a.domain.curve.N} (hz₀_src : z₀ ∈ ψ.source)
    {ch : PartialHomeomorph X V}
    (hch : letI := J.ac.manifold; ch ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    (hx₀ : a.u (a.domain.curve.ν z₀) ∈ ch.source) :
    ContDiffAt ℝ 1
      (fun q : EL.PlaneCoord × EL.PlaneCoord =>
        ch (vary c₁ (q.2 0 • u₀ + q.2 1 • u₁) (a.domain.curve.ν (ψ.symm q.1))))
      (ψ z₀, 0) := by
  letI := J.ac.manifold
  let x₀ := a.u (a.domain.curve.ν z₀)
  let pMap : EL.PlaneCoord → V := fun y => chartAt V x₀ (a.u (a.domain.curve.ν (ψ.symm y)))
  let v₀Map : EL.PlaneCoord → V := fun y =>
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (a.u (a.domain.curve.ν (ψ.symm y)))
      (M₁.ξ u₀ (a.domain.curve.ν (ψ.symm y)))
  let v₁Map : EL.PlaneCoord → V := fun y =>
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (a.u (a.domain.curve.ν (ψ.symm y)))
      (M₁.ξ u₁ (a.domain.curve.ν (ψ.symm y)))
  have hp_c1 : ContDiffAt ℝ 1 pMap (ψ z₀) :=
    (contDiffAt_u_in_planeChart (J := J) ψ hψ_inv hz₀_src).of_le (WithTop.coe_le_coe.mpr le_top)
  have hv₀_c1 : ContDiffAt ℝ 1 v₀Map (ψ z₀) := contDiffAt_xi_in_planeChart M₁ u₀ ψ hψ_inv hz₀_src
  have hv₁_c1 : ContDiffAt ℝ 1 v₁Map (ψ z₀) := contDiffAt_xi_in_planeChart M₁ u₁ ψ hψ_inv hz₀_src
  have hproj0 : ContDiffAt ℝ 1 (fun q : EL.PlaneCoord × EL.PlaneCoord => q.2 0) (ψ z₀, 0) :=
    ((EuclideanSpace.proj (0 : Fin 2) : EL.PlaneCoord →L[ℝ] ℝ).contDiff.contDiffAt).comp (ψ z₀, 0)
      contDiffAt_snd
  have hproj1 : ContDiffAt ℝ 1 (fun q : EL.PlaneCoord × EL.PlaneCoord => q.2 1) (ψ z₀, 0) :=
    ((EuclideanSpace.proj (1 : Fin 2) : EL.PlaneCoord →L[ℝ] ℝ).contDiff.contDiffAt).comp (ψ z₀, 0)
      contDiffAt_snd
  have hpair : ContDiffAt ℝ 1
      (fun q : EL.PlaneCoord × EL.PlaneCoord =>
        (pMap q.1, q.2 0 • v₀Map q.1 + q.2 1 • v₁Map q.1))
      (ψ z₀, (0 : EL.PlaneCoord)) := by
    have h1 := hp_c1.comp (ψ z₀, (0 : EL.PlaneCoord)) (contDiffAt_fst : ContDiffAt ℝ 1 Prod.fst (ψ z₀, (0 : EL.PlaneCoord)))
    have h2 := hv₀_c1.comp (ψ z₀, (0 : EL.PlaneCoord)) (contDiffAt_fst : ContDiffAt ℝ 1 Prod.fst (ψ z₀, (0 : EL.PlaneCoord)))
    have h3 := hv₁_c1.comp (ψ z₀, (0 : EL.PlaneCoord)) (contDiffAt_fst : ContDiffAt ℝ 1 Prod.fst (ψ z₀, (0 : EL.PlaneCoord)))
    exact h1.prod ((hproj0.smul h2).add (hproj1.smul h3))
  have hpair0 : (pMap (ψ z₀), (0 : EL.PlaneCoord) 0 • v₀Map (ψ z₀) +
      (0 : EL.PlaneCoord) 1 • v₁Map (ψ z₀)) = (chartAt V x₀ x₀, (0 : V)) := by
    simp [pMap, ψ.left_inv hz₀_src, x₀]
  have hexp_c1 : ContDiffAt ℝ 1 (expInChart c₁ x₀ ch)
      (pMap (ψ z₀), (0 : EL.PlaneCoord) 0 • v₀Map (ψ z₀) + (0 : EL.PlaneCoord) 1 • v₁Map (ψ z₀)) := by
    rw [hpair0]
    exact (contDiffAt_expInChart c₁ x₀ hch hx₀).of_le (WithTop.coe_le_coe.mpr le_top)
  refine (hexp_c1.comp (ψ z₀, (0 : EL.PlaneCoord)) hpair).congr_of_eventuallyEq ?_
  have hψ_cont : ContinuousAt (fun q : EL.PlaneCoord × EL.PlaneCoord => ψ.symm q.1) (ψ z₀, (0 : EL.PlaneCoord)) :=
    ContinuousAt.comp (g := ψ.symm) (f := Prod.fst) (x := (ψ z₀, (0 : EL.PlaneCoord)))
      (hψ_inv.continuousOn.continuousAt (ψ.open_target.mem_nhds (ψ.map_source hz₀_src)))
      continuousAt_fst
  have hsrc : ∀ᶠ q : EL.PlaneCoord × EL.PlaneCoord in 𝓝 (ψ z₀, (0 : EL.PlaneCoord)),
      a.u (a.domain.curve.ν (ψ.symm q.1)) ∈ (chartAt V x₀).source :=
    (a.smooth.continuous.continuousAt.comp hψ_cont).eventually
      ((chartAt V x₀).open_source.mem_nhds
        (by dsimp only [Function.comp_apply]; rw [ψ.left_inv hz₀_src]; exact mem_chart_source V x₀))
  filter_upwards [hsrc] with q hq
  change ch (c₁.exp (a.u (a.domain.curve.ν (ψ.symm q.1)))
      (M₁.ξ (q.2 0 • u₀ + q.2 1 • u₁) (a.domain.curve.ν (ψ.symm q.1)))) =
    ch (c₁.exp ((chartAt V x₀).symm (pMap q.1))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm (pMap q.1)
        (q.2 0 • v₀Map q.1 + q.2 1 • v₁Map q.1)))
  have hinv0 := mfderiv_chartAt_symm_comp x₀ (a.u (a.domain.curve.ν (ψ.symm q.1))) hq
    (M₁.ξ u₀ (a.domain.curve.ν (ψ.symm q.1)))
  have hinv1 := mfderiv_chartAt_symm_comp x₀ (a.u (a.domain.curve.ν (ψ.symm q.1))) hq
    (M₁.ξ u₁ (a.domain.curve.ν (ψ.symm q.1)))
  rw [(chartAt V x₀).left_inv hq, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  apply congrArg (fun w => ch (c₁.exp (a.u (a.domain.curve.ν (ψ.symm q.1))) w))
  exact congrArg₂ (· + ·) (congrArg (q.2 0 • ·) hinv0.symm) (congrArg (q.2 1 • ·) hinv1.symm)

/-- If two continuous lifts along `t ↦ t • u` and `t ↦ γ t` share the same divisor preimage
near `t = 0` and agree at `0`, they agree near `t = 0`. -/
theorem lift_eq_of_same_preimage {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {k' : ℕ}
    {M : Model a k p} (f : Chart M) (u : M.U)
    {M₁ : Model a k' 2} (b₁ : Chart M₁) (i : ι)
    {γ : ℝ → M₁.U} (hγ0 : γ 0 = 0) (hγ_cont : ContinuousAt γ 0)
    (hpre : ∀ᶠ t in 𝓝 (0 : ℝ),
      vary f.toCoordinates (t • u) ⁻¹' (α i).D.carrier =
        vary b₁.toCoordinates (γ t) ⁻¹' (α i).D.carrier) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f.φ (t • u) i = b₁.φ (γ t) i := by
  by_cases hC : Nonempty a.domain.curve.C
  swap
  · exact Eventually.of_forall fun t => funext fun z => absurd ⟨z⟩ hC
  haveI : T2Space (α i).C := (α i).family.geom.total_hausdorff
  have hfu_rad : ∀ᶠ t in 𝓝 (0 : ℝ), t • u ∈ f.radius :=
    (continuous_id.smul continuous_const).continuousAt.eventually
      (f.isOpen.mem_nhds (by simpa using f.zero_mem))
  have hγ_rad : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ b₁.radius :=
    hγ_cont.eventually (b₁.isOpen.mem_nhds (hγ0.symm ▸ b₁.zero_mem))
  have key : ∀ g : (α i).family.Γ, g ≠ 1 →
      ∀ᶠ t in 𝓝 (0 : ℝ), ¬ ∀ z, g • b₁.φ (γ t) i z = f.φ (t • u) i z := by
    intro g hg
    by_contra hfreq
    rw [Filter.not_eventually] at hfreq
    have hfreq' : ∃ᶠ t in 𝓝 (0 : ℝ), ∀ z, g • b₁.φ (γ t) i z = f.φ (t • u) i z :=
      hfreq.mono fun _ h => not_not.mp h
    have h0 : ∀ z, g • a.φ i z = a.φ i z := by
      intro z
      have hcf : ContinuousAt (fun t : ℝ => f.φ (t • u) i z) 0 := by
        have h1 : ContinuousAt (fun q : a.domain.curve.C × M.U => f.φ q.2 i q.1) (z, (0 : ℝ) • u) := by
          simpa using (f.extendsMap.2 i).1.continuousAt
            (prod_mem_nhds univ_mem (f.isOpen.mem_nhds f.zero_mem))
        have h2 : ContinuousAt (fun t : ℝ => (z, t • u)) 0 :=
          continuousAt_const.prod (continuous_id.smul continuous_const).continuousAt
        exact ContinuousAt.comp (f := fun t : ℝ => (z, t • u)) h1 h2
      have hcb : ContinuousAt (fun t : ℝ => b₁.φ (γ t) i z) 0 := by
        have h1 : ContinuousAt (fun q : a.domain.curve.C × M₁.U => b₁.φ q.2 i q.1) (z, γ 0) := by
          simpa [hγ0] using (b₁.extendsMap.2 i).1.continuousAt
            (prod_mem_nhds univ_mem (b₁.isOpen.mem_nhds b₁.zero_mem))
        have h2 : ContinuousAt (fun t : ℝ => (z, γ t)) 0 := continuousAt_const.prod hγ_cont
        exact ContinuousAt.comp (f := fun t : ℝ => (z, γ t)) h1 h2
      have hact : Continuous (fun c : (α i).C => g • c) := ((α i).family.actC g).continuous
      have hc1 : ContinuousAt (fun t : ℝ => g • b₁.φ (γ t) i z) 0 :=
        hact.continuousAt.comp hcb
      have heq0 : (fun t : ℝ => g • b₁.φ (γ t) i z) 0 = (fun t : ℝ => f.φ (t • u) i z) 0 := by
        have hfreq_z : ∃ᶠ t in 𝓝 (0 : ℝ), g • b₁.φ (γ t) i z = f.φ (t • u) i z :=
          hfreq'.mono fun _ h => h z
        exact tendsto_nhds_unique_of_frequently_eq hc1 hcf hfreq_z
      simpa [hγ0, f.extendsMap.1, b₁.extendsMap.1] using heq0
    have hmi0 : movingIdentification (α i) a.domain a.u (a.φ i) := by
      have h := (f.extendsMap.2 i).2 0 f.zero_mem
      rwa [vary_zero, f.extendsMap.1] at h
    exact hg (LiftUniqueness.eq_one_of_smul_lift (α i) a.domain a.u (a.φ i) hmi0 g h0)
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ g : (α i).family.Γ, g ≠ 1 →
      ¬ ∀ z, g • b₁.φ (γ t) i z = f.φ (t • u) i z := by
    haveI : Fintype (α i).family.Γ := Fintype.ofFinite _
    rw [eventually_all]
    intro g
    by_cases hg : g = 1
    · exact Eventually.of_forall fun _ h => (h hg).elim
    · exact (key g hg).mono fun _ h _ => h
  filter_upwards [hfu_rad, hγ_rad, hpre, hall] with t htf htb htpre htall
  have hmf := (f.extendsMap.2 i).2 (t • u) htf
  have hmb := (b₁.extendsMap.2 i).2 (γ t) htb
  have hmb_on_f : movingIdentification (α i) a.domain (vary f.toCoordinates (t • u)) (b₁.φ (γ t) i) := by
    refine ⟨hmf.1, hmf.2.1, ?_⟩
    obtain ⟨_, _, m, iso, hiso, hcar⟩ := hmb
    refine ⟨m, iso, hiso, fun z => ?_⟩
    have hmem : vary f.toCoordinates (t • u) z ∈ (α i).D.carrier ↔
        vary b₁.toCoordinates (γ t) z ∈ (α i).D.carrier := Set.ext_iff.mp htpre z
    exact hmem.trans (hcar z)
  obtain ⟨g, hg⟩ := LiftUniqueness.exists_smul_eq (α i) a.domain (vary f.toCoordinates (t • u))
    (b₁.φ (γ t) i) (f.φ (t • u) i) hmb_on_f hmf
  have hg1 : g = 1 := by
    by_contra hne
    exact htall g hne hg
  subst hg1
  funext z
  simpa using (hg z).symm

end LocalZeroData

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat
