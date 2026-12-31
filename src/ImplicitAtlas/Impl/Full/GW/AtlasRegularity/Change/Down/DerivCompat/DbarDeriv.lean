import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.Transport

/-!
# Chart-coordinate `t = 0` derivative of `normalizedDbar (vary c (t • u))`

Proves that the `t = 0` derivative of
`t ↦ mfderiv (chartAt V x) (vary c (t • u) (ν z)) (normalizedDbar J S ν (vary c (t • u)) z w)`
exists and equals `dbarChartDeriv a z w (M.ξ u)`, which depends only on `J, a, z, w, M.ξ u`
and is independent of the choice of model `M` and local addition `c`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

section DbarDeriv

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- `mfderiv (chartAt V x) ((chartAt V x).symm q) ∘ mfderiv (chartAt V x).symm q = id`. -/
lemma mfderiv_chartAt_comp_symm [IsManifold 𝓘(ℝ, V) ∞ X] (x : X) (q : V)
    (hq : q ∈ (chartAt V x).target) (v : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) ((chartAt V x).symm q)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm q v) = v := by
  have hch := contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)
  have hchi := contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)
  have hy : (chartAt V x).symm q ∈ (chartAt V x).source := (chartAt V x).map_target hq
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V)) q
    ((hch.mdifferentiableOn (by simp) _ hy).mdifferentiableAt
      ((chartAt V x).open_source.mem_nhds hy))
    ((hchi.mdifferentiableOn (by simp) _ hq).mdifferentiableAt
      ((chartAt V x).open_target.mem_nhds hq))
  have hid : (chartAt V x ∘ (chartAt V x).symm) =ᶠ[𝓝 q] id :=
    Filter.eventually_of_mem ((chartAt V x).open_target.mem_nhds hq)
      (fun r hr => (chartAt V x).right_inv hr)
  have h1 := congrArg (fun L => L v) (hcomp.symm.trans (by rw [hid.mfderiv_eq, mfderiv_id]))
  simpa using h1

/-- Chart-coordinate representation of `J.ac.endo` around `x`. -/
def jChart (J : TameJ W) (x : X) (q : V × V) : V :=
  mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) ((chartAt V x).symm q.1)
    (J.ac.endo ((chartAt V x).symm q.1)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm q.1 q.2))

lemma contDiffAt_jChart (J : TameJ W) (x : X) (v : V) :
    ContDiffAt ℝ ∞ (jChart J x) (chartAt V x x, v) := by
  letI := J.ac.manifold
  let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x
  have hx : x ∈ (chartAt V x).source := mem_chart_source V x
  have htx : chartAt V x x ∈ (chartAt V x).target := (chartAt V x).map_source hx
  let ι : V × V → TangentBundle 𝓘(ℝ, V) X := fun q =>
    e.toPartialHomeomorph.symm ((chartAt V x).symm q.1, q.2)
  have hι_sm : ContMDiffAt (𝓘(ℝ, V × V)) 𝓘(ℝ, V).tangent ∞ ι (chartAt V x x, v) := by
    have hchi := contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)
    have hfst : ContMDiffAt (𝓘(ℝ, V × V)) 𝓘(ℝ, V) ∞
        (fun q : V × V => (chartAt V x).symm q.1) (chartAt V x x, v) :=
      (hchi.contMDiffAt ((chartAt V x).open_target.mem_nhds htx)).comp (chartAt V x x, v)
        contDiff_fst.contMDiff.contMDiffAt
    have hpair : ContMDiffAt (𝓘(ℝ, V × V)) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
        (fun q : V × V => ((chartAt V x).symm q.1, q.2)) (chartAt V x x, v) :=
      hfst.prod_mk contDiff_snd.contMDiff.contMDiffAt
    have hmem : ((chartAt V x).symm (chartAt V x x), v) ∈ e.target := by
      rw [(chartAt V x).left_inv hx]; exact e.mem_target.2 hx
    exact ((Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
      (e.open_target.mem_nhds hmem)).comp (chartAt V x x, v) hpair
  let Jtot : TangentBundle 𝓘(ℝ, V) X → TangentBundle 𝓘(ℝ, V) X :=
    fun r => ⟨r.1, J.ac.endo r.1 r.2⟩
  have hJ_sm : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent ∞ Jtot (ι (chartAt V x x, v)) :=
    J.smooth.contMDiffAt
  have hJ0_mem : Jtot (ι (chartAt V x x, v)) ∈ e.source := by
    dsimp only [Jtot, ι]
    rw [triv_symm_eq_mfderiv x (chartAt V x x) v htx, (chartAt V x).left_inv hx]
    exact e.mem_source.2 hx
  have htriv : ContMDiffAt 𝓘(ℝ, V).tangent (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞ e
      (Jtot (ι (chartAt V x x, v))) :=
    (Trivialization.contMDiffOn (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
      (e.open_source.mem_nhds hJ0_mem)
  have hcomp : ContMDiffAt (𝓘(ℝ, V × V)) 𝓘(ℝ, V) ∞
      (fun q : V × V => (e (Jtot (ι q))).2) (chartAt V x x, v) :=
    contMDiffAt_snd.comp (chartAt V x x, v)
      (htriv.comp (chartAt V x x, v) (hJ_sm.comp (chartAt V x x, v) hι_sm))
  have heq : jChart J x =ᶠ[𝓝 (chartAt V x x, v)] (fun q : V × V => (e (Jtot (ι q))).2) := by
    have hnb : (chartAt V x).target ×ˢ (univ : Set V) ∈ 𝓝 (chartAt V x x, v) :=
      ((chartAt V x).open_target.prod isOpen_univ).mem_nhds ⟨htx, mem_univ _⟩
    filter_upwards [hnb] with q hq
    have hy : (chartAt V x).symm q.1 ∈ (chartAt V x).source := (chartAt V x).map_target hq.1
    dsimp only [jChart, Jtot, ι]
    rw [triv_symm_eq_mfderiv x q.1 q.2 hq.1, triv_snd_eq_mfderiv x _ hy]
  exact (contMDiffAt_iff_contDiffAt.mp hcomp).congr_of_eventuallyEq heq

/-- Chart-coordinate representation of `c.exp` around `x`. -/
def expChart {M : Model a k p} (c : Coordinates M) (x : X) (q : V × V) : V :=
  chartAt V x (c.exp ((chartAt V x).symm q.1)
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm q.1 q.2))

lemma contDiffAt_expChart {M : Model a k p} (c : Coordinates M) (x : X) :
    ContDiffAt ℝ ∞ (expChart c x) (chartAt V x x, 0) := by
  letI := J.ac.manifold
  let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x
  have hx : x ∈ (chartAt V x).source := mem_chart_source V x
  have htx : chartAt V x x ∈ (chartAt V x).target := (chartAt V x).map_source hx
  let ι : V × V → TangentBundle 𝓘(ℝ, V) X := fun q =>
    e.toPartialHomeomorph.symm ((chartAt V x).symm q.1, q.2)
  have hι_sm : ContMDiffAt (𝓘(ℝ, V × V)) 𝓘(ℝ, V).tangent ∞ ι (chartAt V x x, 0) := by
    have hchi := contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)
    have hfst : ContMDiffAt (𝓘(ℝ, V × V)) 𝓘(ℝ, V) ∞
        (fun q : V × V => (chartAt V x).symm q.1) (chartAt V x x, 0) :=
      (hchi.contMDiffAt ((chartAt V x).open_target.mem_nhds htx)).comp (chartAt V x x, 0)
        contDiff_fst.contMDiff.contMDiffAt
    have hpair : ContMDiffAt (𝓘(ℝ, V × V)) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
        (fun q : V × V => ((chartAt V x).symm q.1, q.2)) (chartAt V x x, 0) :=
      hfst.prod_mk contDiff_snd.contMDiff.contMDiffAt
    have hmem : ((chartAt V x).symm (chartAt V x x), (0 : V)) ∈ e.target := by
      rw [(chartAt V x).left_inv hx]; exact e.mem_target.2 hx
    exact ((Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
      (e.open_target.mem_nhds hmem)).comp (chartAt V x x, 0) hpair
  have hι0 : ι (chartAt V x x, 0) = ⟨x, 0⟩ := by
    dsimp only [ι]
    rw [triv_symm_eq_mfderiv x (chartAt V x x) 0 htx, (chartAt V x).left_inv hx, map_zero]
  have hexp_sm : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
      (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) (ι (chartAt V x x, 0)) := by
    rw [hι0]; exact c.smooth x
  have hch_sm : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V x)
      (c.exp (ι (chartAt V x x, 0)).1 (ι (chartAt V x x, 0)).2) := by
    rw [hι0, c.based]
    exact (contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)).contMDiffAt
      ((chartAt V x).open_source.mem_nhds hx)
  have hcomp : ContMDiffAt (𝓘(ℝ, V × V)) 𝓘(ℝ, V) ∞
      (fun q : V × V => chartAt V x (c.exp (ι q).1 (ι q).2)) (chartAt V x x, 0) :=
    hch_sm.comp (chartAt V x x, 0) (hexp_sm.comp (chartAt V x x, 0) hι_sm)
  have heq : expChart c x =ᶠ[𝓝 (chartAt V x x, 0)]
      (fun q : V × V => chartAt V x (c.exp (ι q).1 (ι q).2)) := by
    have hnb : (chartAt V x).target ×ˢ (univ : Set V) ∈ 𝓝 (chartAt V x x, 0) :=
      ((chartAt V x).open_target.prod isOpen_univ).mem_nhds ⟨htx, mem_univ _⟩
    filter_upwards [hnb] with q hq
    dsimp only [expChart, ι]
    rw [triv_symm_eq_mfderiv x q.1 q.2 hq.1]
  exact (contMDiffAt_iff_contDiffAt.mp hcomp).congr_of_eventuallyEq heq

lemma continuousAt_exp_ray {M : Model a k p} (c : Coordinates M) (x : X)
    (v : TangentSpace 𝓘(ℝ, V) x) :
    ContinuousAt (fun t : ℝ => c.exp x (t • v)) 0 := by
  letI := J.ac.manifold
  let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x
  have hx : x ∈ (chartAt V x).source := mem_chart_source V x
  have htx : chartAt V x x ∈ (chartAt V x).target := (chartAt V x).map_source hx
  have hmem : (x, (0 : ℝ) • (v : V)) ∈ e.target := e.mem_target.2 hx
  have hι : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V).tangent ∞
      (fun t : ℝ => (⟨x, t • v⟩ : TangentBundle 𝓘(ℝ, V) X)) 0 := by
    have heq : (fun t : ℝ => (⟨x, t • v⟩ : TangentBundle 𝓘(ℝ, V) X)) =
        fun t => e.toPartialHomeomorph.symm (x, t • (v : V)) := by
      funext t
      have h := triv_symm_eq_mfderiv x (chartAt V x x) (t • (v : V)) htx
      rw [(chartAt V x).left_inv hx, mfderiv_chartAt_symm_self x] at h
      exact h.symm
    rw [heq]
    exact ((Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
      (e.open_target.mem_nhds hmem)).comp 0
      (contMDiffAt_const.prod_mk ((contDiff_id.smul contDiff_const).contMDiff.contMDiffAt))
  have hsm : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
      (fun r : TangentBundle 𝓘(ℝ, V) X => c.exp r.1 r.2) (⟨x, (0 : ℝ) • v⟩ : TangentBundle 𝓘(ℝ, V) X) := by
    rw [zero_smul]; exact c.smooth x
  exact (hsm.comp 0 hι).continuousAt

lemma fderiv_expChart_snd {M : Model a k p} (c : Coordinates M) (x : X) (q : V)
    (hq : q ∈ (chartAt V x).target) (v : V)
    (hdiff : DifferentiableAt ℝ (expChart c x) (q, 0)) :
    fderiv ℝ (expChart c x) (q, 0) (0, v) = v := by
  letI := J.ac.manifold
  let y : X := (chartAt V x).symm q
  have hy : y ∈ (chartAt V x).source := (chartAt V x).map_target hq
  have h1 : HasFDerivAt (fun w : V => expChart c x (q, w))
      ((fderiv ℝ (expChart c x) (q, 0)).comp (ContinuousLinearMap.inr ℝ V V)) 0 := by
    simpa [Function.comp] using hdiff.hasFDerivAt.comp (0 : V)
      ((hasFDerivAt_const q (0 : V)).prod (hasFDerivAt_id (0 : V)))
  let expY : V → X := fun w => c.exp y w
  have hL : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) expY 0 := by
    let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) y
    have hyy : y ∈ (chartAt V y).source := mem_chart_source V y
    have hty : chartAt V y y ∈ (chartAt V y).target := (chartAt V y).map_source hyy
    have hmem : (y, (0 : V)) ∈ e.target := e.mem_target.2 hyy
    have hι : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
        (fun w : V => (⟨y, (w : TangentSpace 𝓘(ℝ, V) y)⟩ : TangentBundle 𝓘(ℝ, V) X)) 0 := by
      have heq : (fun w : V => (⟨y, (w : TangentSpace 𝓘(ℝ, V) y)⟩ : TangentBundle 𝓘(ℝ, V) X)) =
          fun w => e.toPartialHomeomorph.symm (y, w) := by
        funext w
        have h := triv_symm_eq_mfderiv y (chartAt V y y) w hty
        rw [(chartAt V y).left_inv hyy, mfderiv_chartAt_symm_self y] at h
        exact h.symm
      rw [heq]
      exact ((Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
        (e.open_target.mem_nhds hmem)).comp 0 (contMDiffAt_const.prod_mk contMDiffAt_id)
    exact ((c.smooth y).comp (0 : V) hι).mdifferentiableAt (by simp)
  have hch : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (expY 0) := by
    change MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (c.exp y 0)
    rw [c.based]
    exact ((contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)).mdifferentiableOn
      (by simp) _ hy).mdifferentiableAt ((chartAt V x).open_source.mem_nhds hy)
  let A : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm q
  let Af : V → V := fun w => A w
  have hA : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) Af 0 :=
    (A.contDiff (n := (∞ : WithTop ℕ∞))).contMDiff.mdifferentiableAt (by simp)
  have hLA : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) expY (Af 0) := by
    change MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) expY (A 0); rw [map_zero]; exact hL
  have hchA : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (expY (Af 0)) := by
    change MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (expY (A 0)); rw [map_zero]; exact hch
  have hcomp1 := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
    (f := Af) (g := expY) (0 : V) hLA hA
  have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
    (f := expY ∘ Af) (g := (chartAt V x : X → V)) (0 : V) hchA (hLA.comp 0 hA)
  have hA_d : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Af 0 = A := by rw [mfderiv_eq_fderiv]; exact A.fderiv
  have h2 : fderiv ℝ (fun w : V => expChart c x (q, w)) 0 v = v := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ((chartAt V x : X → V) ∘ expY ∘ Af) 0 v = v
    rw [hcomp2, hcomp1, hA_d]
    have hA0 : Af 0 = 0 := map_zero A
    rw [hA0]
    have hlin : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) expY 0 (A v) = A v := c.linearization y (A v)
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (expY (Af 0))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) expY 0 (A v)) = v
    rw [hA0, hlin]
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (c.exp y 0) (A v) = v
    rw [c.based]
    exact mfderiv_chartAt_comp_symm x q hq v
  have h3 := congrArg (fun L : V →L[ℝ] V => L v) h1.fderiv
  simpa [ContinuousLinearMap.comp_apply] using h3.symm.trans h2

/-- Second mixed partial of `expChart c x` at `(chartAt V x x, 0)` vanishes. -/
lemma snd_fderiv_expChart_zero {M : Model a k p} (c : Coordinates M) (x : X) (u v : V) :
    fderiv ℝ (fderiv ℝ (expChart c x)) (chartAt V x x, 0) (0, v) (u, 0) = 0 := by
  letI := J.ac.manifold
  have hx : x ∈ (chartAt V x).source := mem_chart_source V x
  have htx : chartAt V x x ∈ (chartAt V x).target := (chartAt V x).map_source hx
  have hsm := contDiffAt_expChart c x
  have h2le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
  have hsymm := hsm.isSymmSndFDerivAt (by simp [minSmoothness, h2le])
  rw [hsymm (0, v) (u, 0)]
  have hdiff_ev : ∀ᶠ r in 𝓝 (chartAt V x x, (0 : V)), DifferentiableAt ℝ (expChart c x) r :=
    ((hsm.of_le h1le).eventually (by simp)).mono fun _ h => h.differentiableAt le_rfl
  have hsm_fderiv : DifferentiableAt ℝ (fderiv ℝ (expChart c x)) (chartAt V x x, 0) :=
    (hsm.fderiv_right (m := (1 : WithTop ℕ∞)) h2le).differentiableAt le_rfl
  let evalV : (V × V →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V ((0 : V), v)
  have hγ : HasDerivAt (fun s : ℝ => (chartAt V x x + s • u, (0 : V))) (u, (0 : V)) 0 := by
    have hfst : HasDerivAt (fun s : ℝ => chartAt V x x + s • u) u 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (chartAt V x x)).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
    exact hfst.prod (hasDerivAt_const (0 : ℝ) (0 : V))
  have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ (expChart c x) (chartAt V x x + s • u, 0) (0, v))
      (fderiv ℝ (fderiv ℝ (expChart c x)) (chartAt V x x, 0) (u, 0) (0, v)) 0 := by
    have hF : HasFDerivAt (fun r => evalV (fderiv ℝ (expChart c x) r))
        (evalV.comp (fderiv ℝ (fderiv ℝ (expChart c x)) (chartAt V x x, 0)))
        (chartAt V x x + (0 : ℝ) • u, (0 : V)) := by
      simpa using evalV.hasFDerivAt.comp (chartAt V x x, (0 : V)) hsm_fderiv.hasFDerivAt
    simpa [Function.comp, evalV] using hF.comp_hasDerivAt (0 : ℝ) hγ
  have hconst : (fun s : ℝ => fderiv ℝ (expChart c x) (chartAt V x x + s • u, 0) (0, v)) =ᶠ[𝓝 0]
      fun _ => v := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), chartAt V x x + s • u ∈ (chartAt V x).target :=
      hγ.continuousAt.fst.eventually ((chartAt V x).open_target.mem_nhds (by simp [htx]))
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ),
        DifferentiableAt ℝ (expChart c x) (chartAt V x x + s • u, 0) :=
      hγ.continuousAt.eventually (by simpa using hdiff_ev)
    filter_upwards [h1, h2] with s hs1 hs2
    exact fderiv_expChart_snd c x (chartAt V x x + s • u) hs1 v hs2
  exact hcomp.unique ((hasDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq hconst)

/-- Chart-coordinate representation of `a.u ∘ ν` around `z`. -/
def uChart (a : ThickenedMap J β α) (z : a.domain.curve.N) (y : ℂ) : V :=
  chartAt V (a.u (a.domain.curve.ν z)) (a.u (a.domain.curve.ν ((chartAt ℂ z).symm y)))

/-- Chart-coordinate representation of a direction `ξ` around `z`. -/
def xiChart (a : ThickenedMap J β α) (ξ : Directions a) (z : a.domain.curve.N) (y : ℂ) : V :=
  mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
    (a.u (a.domain.curve.ν ((chartAt ℂ z).symm y)))
    (ξ (a.domain.curve.ν ((chartAt ℂ z).symm y)))

/-- Model-independent formula for the `t = 0` derivative of `normalizedDbar` in `chartAt V x`. -/
def dbarChartDeriv (a : ThickenedMap J β α) (z : a.domain.curve.N)
    (w : TangentSpace 𝓘(ℝ, ℂ) z) (ξ : Directions a) : V :=
  let x := a.u (a.domain.curve.ν z)
  let y₀ := chartAt ℂ z z
  let ξ₀ : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) x (ξ (a.domain.curve.ν z))
  let duJw : V := fderiv ℝ (uChart a z) y₀ (a.domain.curve.surface.j z w)
  (2 : ℝ)⁻¹ •
    (fderiv ℝ (xiChart a ξ z) y₀ w +
      fderiv ℝ (jChart J x) (chartAt V x x, duJw)
        (ξ₀, fderiv ℝ (xiChart a ξ z) y₀ (a.domain.curve.surface.j z w)))

lemma contDiffAt_uChart (a : ThickenedMap J β α) (z : a.domain.curve.N) :
    ContDiffAt ℝ ∞ (uChart a z) (chartAt ℂ z z) := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  have hz : z ∈ (chartAt ℂ z).source := mem_chart_source ℂ z
  have htz : chartAt ℂ z z ∈ (chartAt ℂ z).target := (chartAt ℂ z).map_source hz
  have hx : a.u (a.domain.curve.ν z) ∈ (chartAt V (a.u (a.domain.curve.ν z))).source :=
    mem_chart_source V _
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ z).symm (chartAt ℂ z z) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z) (H := ℂ) (n := ∞)).contMDiffAt
      ((chartAt ℂ z).open_target.mem_nhds htz)
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) ((chartAt ℂ z).symm (chartAt ℂ z z)) :=
    a.smooth.contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V (a.u (a.domain.curve.ν z)))
      ((a.u ∘ a.domain.curve.ν) ((chartAt ℂ z).symm (chartAt ℂ z z))) := by
    rw [Function.comp_apply, (chartAt ℂ z).left_inv hz]
    exact (contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := a.u (a.domain.curve.ν z)) (H := V) (n := ∞)).contMDiffAt
      ((chartAt V _).open_source.mem_nhds hx)
  exact contMDiffAt_iff_contDiffAt.mp (h3.comp (chartAt ℂ z z) (h2.comp (chartAt ℂ z z) h1))

lemma differentiableAt_xiChart (M : Model a k p) (u : M.U) (z : a.domain.curve.N) :
    DifferentiableAt ℝ (xiChart a (M.ξ u) z) (chartAt ℂ z z) := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  obtain ⟨i, hz_src, hz_core⟩ := M.H.covers z
  let x := a.u (a.domain.curve.ν z)
  let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x
  have hz : z ∈ (chartAt ℂ z).source := mem_chart_source ℂ z
  have htz : chartAt ℂ z z ∈ (chartAt ℂ z).target := (chartAt ℂ z).map_source hz
  have hx : x ∈ (chartAt V x).source := mem_chart_source V x
  let g_coord : ℂ → EL.PlaneCoord := fun y => M.H.coord i ((chartAt ℂ z).symm y)
  have hg_sm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) ∞ g_coord (chartAt ℂ z z) := by
    have h1 := (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z) (H := ℂ) (n := ∞)).contMDiffAt
      ((chartAt ℂ z).open_target.mem_nhds htz)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) ∞ (M.H.coord i)
        ((chartAt ℂ z).symm (chartAt ℂ z z)) := by
      rw [(chartAt ℂ z).left_inv hz]
      exact (M.H.smooth i).contMDiffAt ((M.H.coord i).open_source.mem_nhds hz_src)
    exact h2.comp (chartAt ℂ z z) h1
  have hg0 : g_coord (chartAt ℂ z z) = M.H.coord i z := by
    simp [g_coord, (chartAt ℂ z).left_inv hz]
  have hcomp_c1 : ContDiffAt ℝ 1 (fun y : ℂ =>
      (g_coord y, fun j => M.H.source (M.ξ u) i j (g_coord y))) (chartAt ℂ z z) := by
    have hg_cd : ContDiffAt ℝ 1 g_coord (chartAt ℂ z z) :=
      (contMDiffAt_iff_contDiffAt.mp hg_sm).of_le (WithTop.coe_le_coe.mpr le_top)
    refine hg_cd.prod (contDiffAt_pi.2 fun j => ?_)
    have hj := (Coords.contDiffOn_components M u i j).contDiffAt
      ((M.H.isOpen i).mem_nhds (hg0.symm ▸ hz_core))
    exact hj.comp (chartAt ℂ z z) hg_cd
  have hlift_sm : ContMDiffAt 𝓘(ℝ, EL.PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V).tangent 1
      (Coords.liftPoint M i)
      (g_coord (chartAt ℂ z z), fun j => M.H.source (M.ξ u) i j (g_coord (chartAt ℂ z z))) :=
    ((Coords.contMDiffOn_liftPoint M i).contMDiffAt
      (((M.H.isOpen i).prod isOpen_univ).mem_nhds ⟨hg0.symm ▸ hz_core, mem_univ _⟩)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hlift0 : Coords.liftPoint M i
      (g_coord (chartAt ℂ z z), fun j => M.H.source (M.ξ u) i j (g_coord (chartAt ℂ z z))) =
      ⟨x, M.ξ u (a.domain.curve.ν z)⟩ := by
    rw [hg0]
    exact Coords.liftPoint_eq M i (fun z' => M.ξ u (a.domain.curve.ν z')) hz_src hz_core
  have htriv_sm : ContMDiffAt 𝓘(ℝ, V).tangent (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 1 e
      (Coords.liftPoint M i
        (g_coord (chartAt ℂ z z), fun j => M.H.source (M.ξ u) i j (g_coord (chartAt ℂ z z)))) := by
    rw [hlift0]
    have hsrc : (⟨x, M.ξ u (a.domain.curve.ν z)⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ e.source :=
      e.mem_source.2 hx
    exact ((Trivialization.contMDiffOn (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
      (e.open_source.mem_nhds hsrc)).of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have htotal : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 1
      (fun y : ℂ => (e (Coords.liftPoint M i
        (g_coord y, fun j => M.H.source (M.ξ u) i j (g_coord y)))).2) (chartAt ℂ z z) := by
    have h1 := ContMDiffAt.comp (g := Coords.liftPoint M i) (chartAt ℂ z z)
      hlift_sm hcomp_c1.contMDiffAt
    have h2 := ContMDiffAt.comp (g := e) (chartAt ℂ z z) htriv_sm h1
    exact (contMDiffAt_snd (n := 1)).comp (chartAt ℂ z z) h2
  have heq : xiChart a (M.ξ u) z =ᶠ[𝓝 (chartAt ℂ z z)]
      (fun y : ℂ => (e (Coords.liftPoint M i
        (g_coord y, fun j => M.H.source (M.ξ u) i j (g_coord y)))).2) := by
    have hcont := ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z) (H := ℂ) (n := ∞)).contMDiffAt
      ((chartAt ℂ z).open_target.mem_nhds htz)).continuousAt
    have h1 : ∀ᶠ y in 𝓝 (chartAt ℂ z z), (chartAt ℂ z).symm y ∈ (M.H.coord i).source :=
      hcont.eventually ((M.H.coord i).open_source.mem_nhds (by simpa [(chartAt ℂ z).left_inv hz] using hz_src))
    have h2 : ∀ᶠ y in 𝓝 (chartAt ℂ z z), g_coord y ∈ M.H.core i :=
      hg_sm.continuousAt.eventually ((M.H.isOpen i).mem_nhds (hg0.symm ▸ hz_core))
    have h3 : ∀ᶠ y in 𝓝 (chartAt ℂ z z),
        a.u (a.domain.curve.ν ((chartAt ℂ z).symm y)) ∈ (chartAt V x).source :=
      (a.smooth.continuous.continuousAt.comp hcont).eventually
        ((chartAt V x).open_source.mem_nhds (by dsimp only [Function.comp]; rw [(chartAt ℂ z).left_inv hz]; exact hx))
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    change xiChart a (M.ξ u) z y =
      (e (Coords.liftPoint M i (M.H.coord i ((chartAt ℂ z).symm y),
        fun j => M.H.components (fun z' => M.ξ u (a.domain.curve.ν z')) i j
          (M.H.coord i ((chartAt ℂ z).symm y))))).2
    rw [Coords.liftPoint_eq M i (fun z' => M.ξ u (a.domain.curve.ν z')) hy1 hy2,
      triv_snd_eq_mfderiv x _ hy3]
    rfl
  exact ((contMDiffAt_iff_contDiffAt.mp htotal).differentiableAt (by simp)).congr_of_eventuallyEq heq

/-- `t = 0` derivative of `mfderiv (chartAt V x) (vary c (t • u) (ν z)) (mfderiv (vary c (t • u) ∘ ν) z w)`. -/
lemma hasDerivAt_du_chart {M : Model a k p} (c : Coordinates M) (u : M.U)
    (z : a.domain.curve.N) (w : TangentSpace 𝓘(ℝ, ℂ) z) :
    HasDerivAt
      (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary c (t • u) (a.domain.curve.ν z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c (t • u) ∘ a.domain.curve.ν) z w) : V))
      (fderiv ℝ (xiChart a (M.ξ u) z) (chartAt ℂ z z) w) 0 := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let x := a.u (a.domain.curve.ν z)
  let p₀ := chartAt V x x
  let y₀ := chartAt ℂ z z
  let ξ₀ : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) x (M.ξ u (a.domain.curve.ν z))
  have hz : z ∈ (chartAt ℂ z).source := mem_chart_source ℂ z
  have htz : y₀ ∈ (chartAt ℂ z).target := (chartAt ℂ z).map_source hz
  have hx : x ∈ (chartAt V x).source := mem_chart_source V x
  have htx : p₀ ∈ (chartAt V x).target := (chartAt V x).map_source hx
  have hU_diff : DifferentiableAt ℝ (uChart a z) y₀ :=
    (contDiffAt_uChart a z).differentiableAt (by simp)
  have hΞ_diff : DifferentiableAt ℝ (xiChart a (M.ξ u) z) y₀ :=
    differentiableAt_xiChart M u z
  have hU0 : uChart a z y₀ = p₀ := by
    dsimp only [uChart, p₀, y₀, x]; rw [(chartAt ℂ z).left_inv hz]
  have hΞ0 : xiChart a (M.ξ u) z y₀ = ξ₀ := by
    dsimp only [xiChart, ξ₀, y₀, x]; rw [(chartAt ℂ z).left_inv hz]
  have hE_sm := contDiffAt_expChart c x
  have hE_diff_ev : ∀ᶠ r in 𝓝 (p₀, (0 : V)), DifferentiableAt ℝ (expChart c x) r :=
    ((hE_sm.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).eventually (by simp)).mono
      fun _ h => h.differentiableAt le_rfl
  have hrad : ∀ᶠ t in 𝓝 (0 : ℝ), t • u ∈ c.radius :=
    ((continuous_id.smul continuous_const).continuousAt).eventually
      (c.isOpen.mem_nhds (by simpa using c.zero_mem))
  have hev : (fun t : ℝ =>
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (vary c (t • u) (a.domain.curve.ν z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c (t • u) ∘ a.domain.curve.ν) z w) : V))
      =ᶠ[𝓝 0]
      (fun t : ℝ =>
        fderiv ℝ (expChart c x) (p₀, t • ξ₀) (fderiv ℝ (uChart a z) y₀ w, 0) +
        t • fderiv ℝ (expChart c x) (p₀, t • ξ₀) (0, fderiv ℝ (xiChart a (M.ξ u) z) y₀ w)) := by
    have hE_at : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (expChart c x) (p₀, t • ξ₀) :=
      ((continuous_const.prod_mk (continuous_id.smul continuous_const)).continuousAt).eventually
        (by simpa using hE_diff_ev)
    have hsrc_t : ∀ᶠ t in 𝓝 (0 : ℝ), vary c (t • u) (a.domain.curve.ν z) ∈ (chartAt V x).source := by
      have hcont_t : ContinuousAt (fun t : ℝ => vary c (t • u) (a.domain.curve.ν z)) 0 := by
        simpa [vary, map_smul] using continuousAt_exp_ray c x (M.ξ u (a.domain.curve.ν z))
      exact hcont_t.eventually ((chartAt V x).open_source.mem_nhds (by simp [vary, c.based]; exact hx))
    filter_upwards [hrad, hE_at, hsrc_t] with t ht_rad ht_E ht_src
    have hvary_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c (t • u) ∘ a.domain.curve.ν) z :=
      (c.continuousRep (t • u) ht_rad).mdifferentiable (by simp) z
    have hch_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x)
        (vary c (t • u) (a.domain.curve.ν z)) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)).mdifferentiableOn
        (by simp) _ ht_src).mdifferentiableAt ((chartAt V x).open_source.mem_nhds ht_src)
    have hcomp_mf : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (chartAt V x ∘ vary c (t • u) ∘ a.domain.curve.ν) z) w =
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (vary c (t • u) (a.domain.curve.ν z)))
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c (t • u) ∘ a.domain.curve.ν) z) w) :=
      congrArg (fun L => L w)
        (mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V)) z hch_md hvary_md)
    have hlhs : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (vary c (t • u) (a.domain.curve.ν z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c (t • u) ∘ a.domain.curve.ν) z w) : V) =
        fderiv ℝ (fun y : ℂ => chartAt V x (vary c (t • u) (a.domain.curve.ν ((chartAt ℂ z).symm y))))
          y₀ w := by
      rw [← hcomp_mf]
      have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
          (chartAt V x ∘ vary c (t • u) ∘ a.domain.curve.ν) z := hch_md.comp z hvary_md
      rw [mfderiv, if_pos hmd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      rfl
    rw [hlhs]
    have hfg : (fun y : ℂ => chartAt V x (vary c (t • u) (a.domain.curve.ν ((chartAt ℂ z).symm y)))) =ᶠ[𝓝 y₀]
        (fun y : ℂ => expChart c x (uChart a z y, t • xiChart a (M.ξ u) z y)) := by
      have hcont_y := ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z) (H := ℂ) (n := ∞)).contMDiffAt
        ((chartAt ℂ z).open_target.mem_nhds htz)).continuousAt
      have hsrc_y : ∀ᶠ y in 𝓝 y₀,
          a.u (a.domain.curve.ν ((chartAt ℂ z).symm y)) ∈ (chartAt V x).source :=
        (a.smooth.continuous.continuousAt.comp hcont_y).eventually
          ((chartAt V x).open_source.mem_nhds (by dsimp only [Function.comp, y₀]; rw [(chartAt ℂ z).left_inv hz]; exact hx))
      filter_upwards [hsrc_y] with y hy
      dsimp only [vary, expChart, uChart, xiChart]
      have hinv := mfderiv_chartAt_symm_comp x _ hy (M.ξ u (a.domain.curve.ν ((chartAt ℂ z).symm y)))
      change chartAt V x (c.exp (a.u (a.domain.curve.ν ((chartAt ℂ z).symm y)))
          (M.ξ (t • u) (a.domain.curve.ν ((chartAt ℂ z).symm y)))) =
        chartAt V x (c.exp ((chartAt V x).symm (chartAt V x (a.u (a.domain.curve.ν ((chartAt ℂ z).symm y)))))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm
            (chartAt V x (a.u (a.domain.curve.ν ((chartAt ℂ z).symm y))))
            (t • mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x)
              (a.u (a.domain.curve.ν ((chartAt ℂ z).symm y)))
              (M.ξ u (a.domain.curve.ν ((chartAt ℂ z).symm y))))))
      rw [(chartAt V x).left_inv hy, map_smul, map_smul]
      exact congrArg (fun v => chartAt V x (c.exp _ (t • v))) hinv.symm
    rw [hfg.fderiv_eq]
    have hpair_fd : HasFDerivAt (fun y : ℂ => (uChart a z y, t • xiChart a (M.ξ u) z y))
        ((fderiv ℝ (uChart a z) y₀).prod (t • fderiv ℝ (xiChart a (M.ξ u) z) y₀)) y₀ :=
      hU_diff.hasFDerivAt.prod (hΞ_diff.hasFDerivAt.const_smul t)
    have hE_at' : HasFDerivAt (expChart c x) (fderiv ℝ (expChart c x) (p₀, t • ξ₀))
        (uChart a z y₀, t • xiChart a (M.ξ u) z y₀) := by
      rw [hU0, hΞ0]; exact ht_E.hasFDerivAt
    have hcomp_fd : (fderiv ℝ (expChart c x ∘ fun y : ℂ => (uChart a z y, t • xiChart a (M.ξ u) z y)) y₀) w =
        ((fderiv ℝ (expChart c x) (p₀, t • ξ₀)).comp
          ((fderiv ℝ (uChart a z) y₀).prod (t • fderiv ℝ (xiChart a (M.ξ u) z) y₀))) w :=
      congrArg (fun L => L w) (hE_at'.comp y₀ hpair_fd).fderiv
    change (fderiv ℝ (expChart c x ∘ fun y : ℂ => (uChart a z y, t • xiChart a (M.ξ u) z y)) y₀) w = _
    rw [hcomp_fd]
    have hsplit : (fderiv ℝ (uChart a z) y₀ w, t • fderiv ℝ (xiChart a (M.ξ u) z) y₀ w) =
        (fderiv ℝ (uChart a z) y₀ w, (0 : V)) +
        t • ((0 : V), fderiv ℝ (xiChart a (M.ξ u) z) y₀ w) := by
      ext <;> simp
    change fderiv ℝ (expChart c x) (p₀, t • ξ₀)
        (fderiv ℝ (uChart a z) y₀ w, t • fderiv ℝ (xiChart a (M.ξ u) z) y₀ w) = _
    rw [hsplit, map_add, map_smul]
  have hsm_fd : DifferentiableAt ℝ (fderiv ℝ (expChart c x)) (p₀, 0) :=
    (hE_sm.fderiv_right (m := (1 : WithTop ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).differentiableAt le_rfl
  have hγ : HasDerivAt (fun t : ℝ => (p₀, t • ξ₀)) ((0 : V), ξ₀) 0 :=
    (hasDerivAt_const (0 : ℝ) p₀).prod (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ₀)
  have hterm1 : HasDerivAt
      (fun t : ℝ => fderiv ℝ (expChart c x) (p₀, t • ξ₀) (fderiv ℝ (uChart a z) y₀ w, 0)) 0 0 := by
    let ev1 : (V × V →L[ℝ] V) →L[ℝ] V :=
      ContinuousLinearMap.apply ℝ V (fderiv ℝ (uChart a z) y₀ w, (0 : V))
    have hF1 : HasFDerivAt (fun r => ev1 (fderiv ℝ (expChart c x) r))
        (ev1.comp (fderiv ℝ (fderiv ℝ (expChart c x)) (p₀, 0))) (p₀, (0 : ℝ) • ξ₀) := by
      simpa using ev1.hasFDerivAt.comp (p₀, (0 : V)) hsm_fd.hasFDerivAt
    have hd1 := hF1.comp_hasDerivAt (0 : ℝ) hγ
    have hz1 : fderiv ℝ (fderiv ℝ (expChart c x)) (p₀, 0) (0, ξ₀) (fderiv ℝ (uChart a z) y₀ w, 0) = 0 :=
      snd_fderiv_expChart_zero c x (fderiv ℝ (uChart a z) y₀ w) ξ₀
    simpa [Function.comp, ev1, hz1] using hd1
  have hterm2 : HasDerivAt
      (fun t : ℝ => t • fderiv ℝ (expChart c x) (p₀, t • ξ₀) (0, fderiv ℝ (xiChart a (M.ξ u) z) y₀ w))
      (fderiv ℝ (xiChart a (M.ξ u) z) y₀ w) 0 := by
    let ev2 : (V × V →L[ℝ] V) →L[ℝ] V :=
      ContinuousLinearMap.apply ℝ V ((0 : V), fderiv ℝ (xiChart a (M.ξ u) z) y₀ w)
    have hF2 : HasFDerivAt (fun r => ev2 (fderiv ℝ (expChart c x) r))
        (ev2.comp (fderiv ℝ (fderiv ℝ (expChart c x)) (p₀, 0))) (p₀, (0 : ℝ) • ξ₀) := by
      simpa using ev2.hasFDerivAt.comp (p₀, (0 : V)) hsm_fd.hasFDerivAt
    have hd2 := hF2.comp_hasDerivAt (0 : ℝ) hγ
    have hsmul := (hasDerivAt_id (0 : ℝ)).smul hd2
    have hval0 : fderiv ℝ (expChart c x) (p₀, 0) (0, fderiv ℝ (xiChart a (M.ξ u) z) y₀ w) =
        fderiv ℝ (xiChart a (M.ξ u) z) y₀ w :=
      fderiv_expChart_snd c x p₀ htx _ (hE_sm.differentiableAt (by simp))
    simpa [Function.comp, ev2, zero_smul, hval0] using hsmul
  have hsum := hterm1.add hterm2
  rw [zero_add] at hsum
  exact hsum.congr_of_eventuallyEq hev

/-- Main theorem of `DbarDeriv`: `t = 0` derivative of `normalizedDbar` in `chartAt V x`. -/
theorem hasDerivAt_dbar_chart {M : Model a k p} (c : Coordinates M) (u : M.U)
    (z : a.domain.curve.N) (w : TangentSpace 𝓘(ℝ, ℂ) z) :
    HasDerivAt
      (fun t : ℝ =>
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (a.u (a.domain.curve.ν z)))
          (vary c (t • u) (a.domain.curve.ν z))
          (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (vary c (t • u)) z w) : V))
      (dbarChartDeriv a z w (M.ξ u)) 0 := by
  letI := J.ac.manifold
  let x := a.u (a.domain.curve.ν z)
  let p₀ := chartAt V x x
  let y₀ := chartAt ℂ z z
  let ξ₀ : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) x (M.ξ u (a.domain.curve.ν z))
  let jw : TangentSpace 𝓘(ℝ, ℂ) z := a.domain.curve.surface.j z w
  have hx : x ∈ (chartAt V x).source := mem_chart_source V x
  have htx : p₀ ∈ (chartAt V x).target := (chartAt V x).map_source hx
  have hdu_w := hasDerivAt_du_chart c u z w
  have hdu_jw := hasDerivAt_du_chart c u z jw
  have hp_eq : (fun t : ℝ => chartAt V x (vary c (t • u) (a.domain.curve.ν z))) =
      fun t => expChart c x (p₀, t • ξ₀) := by
    funext t
    change chartAt V x (c.exp x (M.ξ (t • u) (a.domain.curve.ν z))) =
      chartAt V x (c.exp ((chartAt V x).symm (chartAt V x x))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm (chartAt V x x) (t • ξ₀)))
    dsimp only [ξ₀]
    have hinv := mfderiv_chartAt_symm_comp x x hx (M.ξ u (a.domain.curve.ν z))
    rw [(chartAt V x).left_inv hx, map_smul, map_smul]
    exact congrArg (fun v => chartAt V x (c.exp x (t • v))) hinv.symm
  have hp_deriv : HasDerivAt (fun t : ℝ => chartAt V x (vary c (t • u) (a.domain.curve.ν z))) ξ₀ 0 := by
    rw [hp_eq]
    have hE_diff : DifferentiableAt ℝ (expChart c x) (p₀, 0) :=
      (contDiffAt_expChart c x).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => (p₀, t • ξ₀)) ((0 : V), ξ₀) 0 :=
      (hasDerivAt_const (0 : ℝ) p₀).prod (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ₀)
    have hcomp := (by simpa using hE_diff.hasFDerivAt : HasFDerivAt (expChart c x) _ (p₀, (0 : ℝ) • ξ₀)).comp_hasDerivAt (0 : ℝ) hγ
    have hval := fderiv_expChart_snd c x p₀ htx ξ₀ hE_diff
    simpa [Function.comp, hval] using hcomp
  have hp0 : chartAt V x (vary c ((0 : ℝ) • u) (a.domain.curve.ν z)) = p₀ := by
    simp [vary, c.based, p₀, x]
  have hduJw0 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (vary c ((0 : ℝ) • u) (a.domain.curve.ν z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c ((0 : ℝ) • u) ∘ a.domain.curve.ν) z jw) : V) =
      fderiv ℝ (uChart a z) y₀ jw := by
    have hv0 : vary c ((0 : ℝ) • u) = a.u := by rw [zero_smul]; exact vary_zero c
    rw [hv0]
    have hch_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) x :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := x) (H := V) (n := ∞)).mdifferentiableOn
        (by simp) _ hx).mdifferentiableAt ((chartAt V x).open_source.mem_nhds hx)
    have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z :=
      a.smooth.mdifferentiable (by simp) z
    have hcomp : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (chartAt V x ∘ a.u ∘ a.domain.curve.ν) z) jw =
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) ((a.u ∘ a.domain.curve.ν) z))
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z) jw) :=
      congrArg (fun L => L jw)
        (mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V)) z hch_md hu_md)
    change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) ((a.u ∘ a.domain.curve.ν) z))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z) jw) = _
    rw [← hcomp, mfderiv, if_pos (hch_md.comp z hu_md), modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  let duJwFun : ℝ → V := fun t =>
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (vary c (t • u) (a.domain.curve.ν z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c (t • u) ∘ a.domain.curve.ν) z jw) : V)
  let duWFun : ℝ → V := fun t =>
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (vary c (t • u) (a.domain.curve.ν z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c (t • u) ∘ a.domain.curve.ν) z w) : V)
  have hJ_fd : HasFDerivAt (jChart J x)
      (fderiv ℝ (jChart J x) (p₀, fderiv ℝ (uChart a z) y₀ jw))
      (chartAt V x (vary c ((0 : ℝ) • u) (a.domain.curve.ν z)), duJwFun 0) := by
    have hpt : (chartAt V x (vary c ((0 : ℝ) • u) (a.domain.curve.ν z)), duJwFun 0) =
        (p₀, fderiv ℝ (uChart a z) y₀ jw) := Prod.ext hp0 hduJw0
    rw [hpt]
    exact ((contDiffAt_jChart J x (fderiv ℝ (uChart a z) y₀ jw)).differentiableAt (by simp)).hasFDerivAt
  have hJ_deriv : HasDerivAt (fun t : ℝ => jChart J x (chartAt V x (vary c (t • u) (a.domain.curve.ν z)), duJwFun t))
      (fderiv ℝ (jChart J x) (p₀, fderiv ℝ (uChart a z) y₀ jw)
        (ξ₀, fderiv ℝ (xiChart a (M.ξ u) z) y₀ jw)) 0 := by
    simpa [Function.comp] using hJ_fd.comp_hasDerivAt (0 : ℝ) (hp_deriv.prod hdu_jw)
  have hcomb : HasDerivAt
      (fun t : ℝ => (2 : ℝ)⁻¹ • (duWFun t + jChart J x (chartAt V x (vary c (t • u) (a.domain.curve.ν z)), duJwFun t)))
      (dbarChartDeriv a z w (M.ξ u)) 0 :=
    (hdu_w.add hJ_deriv).const_smul (2 : ℝ)⁻¹
  have hev : (fun t : ℝ =>
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (vary c (t • u) (a.domain.curve.ν z))
        (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (vary c (t • u)) z w) : V))
      =ᶠ[𝓝 0]
      (fun t : ℝ => (2 : ℝ)⁻¹ •
        (duWFun t + jChart J x (chartAt V x (vary c (t • u) (a.domain.curve.ν z)), duJwFun t))) := by
    have hsrc_t : ∀ᶠ t in 𝓝 (0 : ℝ), vary c (t • u) (a.domain.curve.ν z) ∈ (chartAt V x).source := by
      have hcont_t : ContinuousAt (fun t : ℝ => vary c (t • u) (a.domain.curve.ν z)) 0 := by
        simpa [vary, map_smul] using continuousAt_exp_ray c x (M.ξ u (a.domain.curve.ν z))
      exact hcont_t.eventually ((chartAt V x).open_source.mem_nhds (by simp [vary, c.based]; exact hx))
    filter_upwards [hsrc_t] with t ht
    simp only [normalizedDbar, curveDbar, AN.antilinearPart, map_smul, map_add, jChart, one_div,
      duWFun, duJwFun]
    rw [(chartAt V x).left_inv ht]
    congr 2
    exact congrArg (fun v => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x) (vary c (t • u) (a.domain.curve.ν z))
      (J.ac.endo (vary c (t • u) (a.domain.curve.ν z)) v))
      (mfderiv_chartAt_symm_comp x (vary c (t • u) (a.domain.curve.ν z)) ht _).symm
  exact hcomb.congr_of_eventuallyEq hev

end DbarDeriv

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat
