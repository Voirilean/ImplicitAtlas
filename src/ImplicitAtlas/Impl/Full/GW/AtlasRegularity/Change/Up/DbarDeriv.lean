import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.DbarOp

/-!
Derivative at `t = 0` of `normalizedDbar` along `vary f.toCoordinates (t • v)` in a fixed chart,
showing it equals `(dbarOp H i).applySmooth (fun x j => H.source (M.ξ v) i j x) y`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

open Set Filter Topology
open scoped Manifold ContDiff
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- The exponential map `f.exp` expressed in the chart `chartAt V x₀`. -/
def expChart {k : ℕ} {p : ℝ} {M : Model a k p} (f : Chart M) (x₀ : X) (q : V × V) : V :=
  chartAt V x₀ (f.exp ((chartAt V x₀).symm q.1)
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm q.1 q.2))

/-- `expChart f x₀` is smooth at `(q₀, 0)` for any `q₀ ∈ (chartAt V x₀).target`. -/
theorem expChart_contDiffAt {k : ℕ} {p : ℝ} {M : Model a k p} (f : Chart M) (x₀ : X)
    {q₀ : V} (hq₀ : q₀ ∈ (chartAt V x₀).target) :
    ContDiffAt ℝ ∞ (expChart f x₀) (q₀, 0) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let c₀ := chartAt V x₀
  set x := c₀.symm q₀
  have hx_c₀ : x ∈ c₀.source := c₀.map_target hq₀
  let cx := chartAt V x
  let τ : V → V := fun q => cx (c₀.symm q)
  let O : Set V := c₀.target ∩ c₀.symm ⁻¹' cx.source
  have hO_open : IsOpen O :=
    c₀.continuousOn_symm.isOpen_inter_preimage c₀.open_target cx.open_source
  have hq₀O : q₀ ∈ O := ⟨hq₀, mem_chart_source V x⟩
  have hτ_cd : ContDiffOn ℝ ∞ τ O := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x)).comp
      ((contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).mono
        Set.inter_subset_left)
      (fun _ h => h.2)
  let r₀ : TangentBundle 𝓘(ℝ, V) X := ⟨x, 0⟩
  have hsm_exp : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
      (fun t : TangentBundle 𝓘(ℝ, V) X => f.exp t.1 t.2) r₀ := f.smooth x
  have hsm_c₀ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c₀ (f.exp r₀.1 r₀.2) := by
    rw [show f.exp r₀.1 r₀.2 = x from f.based x]
    exact (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).contMDiffAt
      (c₀.open_source.mem_nhds hx_c₀)
  have hcomp_md : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
      (fun t : TangentBundle 𝓘(ℝ, V) X => c₀ (f.exp t.1 t.2)) r₀ :=
    hsm_c₀.comp r₀ hsm_exp
  let Wmap : V × V → V :=
    fun s => c₀ (f.exp ((extChartAt 𝓘(ℝ, V).tangent r₀).symm s).1
      ((extChartAt 𝓘(ℝ, V).tangent r₀).symm s).2)
  have hW_cd : ContDiffAt ℝ ∞ Wmap (extChartAt 𝓘(ℝ, V).tangent r₀ r₀) := by
    have hrange : Set.range (𝓘(ℝ, V).tangent : ModelProd V V → V × V) = Set.univ := Set.range_id
    have h1 := (contMDiffAt_iff.mp hcomp_md).2.contDiffAt (by rw [hrange]; exact Filter.univ_mem)
    simpa [Wmap, Function.comp, extChartAt_model_space_eq_id] using h1
  let coordMap : V × V → V × V := fun p => (τ p.1, fderiv ℝ τ p.1 p.2)
  have hcoord_cd : ContDiffAt ℝ ∞ coordMap (q₀, 0) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : V × V => τ p.1) (q₀, 0) :=
      ContDiffAt.comp (g := τ) (f := Prod.fst) (q₀, 0)
        (hτ_cd.contDiffAt (hO_open.mem_nhds hq₀O)) contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun p : V × V => fderiv ℝ τ p.1) (q₀, 0) :=
      ContDiffAt.comp (g := fderiv ℝ τ) (f := Prod.fst) (q₀, 0)
        ((hτ_cd.fderiv_of_isOpen hO_open (by simp)).contDiffAt (hO_open.mem_nhds hq₀O))
        contDiffAt_fst
    exact h1.prod (h2.clm_apply contDiffAt_snd)
  have hcoord_val : coordMap (q₀, 0) = extChartAt 𝓘(ℝ, V).tangent r₀ r₀ := by
    ext
    · rfl
    · change (fderiv ℝ τ q₀) 0 =
        (tangentBundleCore 𝓘(ℝ, V) X).coordChange (achart V x) (achart V x) x 0
      rw [map_zero, VectorBundleCore.coordChange_self _ _ _ (mem_chart_source V x)]
  have hcomp_cd : ContDiffAt ℝ ∞ (Wmap ∘ coordMap) (q₀, 0) :=
    ContDiffAt.comp (g := Wmap) (f := coordMap) (q₀, 0) (hcoord_val ▸ hW_cd) hcoord_cd
  refine hcomp_cd.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ p : V × V in 𝓝 (q₀, 0), p.1 ∈ O :=
    continuousAt_fst.preimage_mem_nhds (hO_open.mem_nhds hq₀O)
  filter_upwards [hmem] with p hp
  set y := c₀.symm p.1
  have hy_cx : y ∈ cx.source := hp.2
  have h1 : (extChartAt 𝓘(ℝ, V).tangent r₀).symm (coordMap p) =
      ⟨y, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm p.1 p.2⟩ := by
    have hr_src : (⟨y, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm p.1 p.2⟩ : TangentBundle 𝓘(ℝ, V) X) ∈
        (extChartAt 𝓘(ℝ, V).tangent r₀).source := by
      rw [extChartAt_source]
      simp only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source,
        PartialHomeomorph.prod_source, PartialHomeomorph.refl_source, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
      refine ⟨?_, ?_⟩
      · change y ∈ cx.source; exact hy_cx
      · change (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x ⟨y, _⟩).1 ∈ cx.source
        rw [(trivializationAt V (TangentSpace 𝓘(ℝ, V)) x).coe_fst
          (by rw [(trivializationAt V (TangentSpace 𝓘(ℝ, V)) x).source_eq]; exact hy_cx)]
        exact hy_cx
    have hmap : extChartAt 𝓘(ℝ, V).tangent r₀ ⟨y, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm p.1 p.2⟩ =
        coordMap p := by
      have hd_c₀s : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm p.1 :=
        (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c₀.open_target.mem_nhds hp.1)
      have hd_cx : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) cx y :=
        (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (cx.open_source.mem_nhds hy_cx)
      have hch := mfderiv_comp p.1 hd_cx hd_c₀s
      have hval : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cx y (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm p.1 p.2) =
          fderiv ℝ τ p.1 p.2 := by
        have := congrArg (fun L => L p.2) hch.symm
        simpa [τ, mfderiv_eq_fderiv] using this
      ext
      · rfl
      · change (tangentBundleCore 𝓘(ℝ, V) X).coordChange (achart V y) (achart V x) y
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm p.1 p.2) = fderiv ℝ τ p.1 p.2
        rw [← hval]
        have hcc : (tangentBundleCore 𝓘(ℝ, V) X).coordChange (achart V y) (achart V x) y =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cx y := by
          ext u
          have h1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) cx y u =
              fderiv ℝ (cx ∘ (chartAt V y).symm) (chartAt V y y) u := by
            simp only [mfderiv, if_pos hd_cx, writtenInExtChartAt, extChartAt_model_space_eq_id,
              PartialEquiv.refl_coe, Function.id_comp, modelWithCornersSelf_coe, Set.range_id,
              fderivWithin_univ]
            rfl
          refine Eq.trans ?_ h1.symm
          simp [tangentBundleCore, achart, ContinuousLinearMap.coe_mk',
            writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp]
          rfl
        rw [hcc]
        rfl
    rw [← hmap]
    exact (extChartAt 𝓘(ℝ, V).tangent r₀).left_inv hr_src
  change expChart f x₀ p = Wmap (coordMap p)
  dsimp only [Wmap, expChart]
  rw [h1]

/-- At `(q, 0)` with `q ∈ (chartAt V x₀).target`, `fderiv ℝ (expChart f x₀) (q, 0) (w, u) = w + u`. -/
theorem fderiv_expChart_zero {k : ℕ} {p : ℝ} {M : Model a k p} (f : Chart M) (x₀ : X)
    {q : V} (hq : q ∈ (chartAt V x₀).target) (w u : V) :
    fderiv ℝ (expChart f x₀) (q, 0) (w, u) = w + u := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let c₀ := chartAt V x₀
  set x := c₀.symm q
  have hx_c₀ : x ∈ c₀.source := c₀.map_target hq
  have hd_E : DifferentiableAt ℝ (expChart f x₀) (q, 0) :=
    (expChart_contDiffAt f x₀ hq).differentiableAt (by simp)
  -- First component: `s ↦ expChart f x₀ (s, 0)` agrees with `id` near `q`.
  have h1 : fderiv ℝ (expChart f x₀) (q, 0) (w, 0) = w := by
    have hev : (fun s : V => expChart f x₀ (s, 0)) =ᶠ[𝓝 q] id :=
      Filter.eventually_of_mem (c₀.open_target.mem_nhds hq) fun s hs => by
        simp only [expChart, map_zero, f.based, id_eq]
        exact c₀.right_inv hs
    have hcomp := hd_E.hasFDerivAt.comp q
      ((hasFDerivAt_id (𝕜 := ℝ) q).prod (hasFDerivAt_const (𝕜 := ℝ) (0 : V) q))
    have hid : HasFDerivAt (fun s : V => expChart f x₀ (s, 0)) (ContinuousLinearMap.id ℝ V) q :=
      (hasFDerivAt_id (𝕜 := ℝ) q).congr_of_eventuallyEq hev
    have heq := congrArg (fun L => L w) (hcomp.unique hid)
    simpa using heq
  -- Second component: `v ↦ expChart f x₀ (q, v)` has derivative `id` at `0` by `f.linearization`.
  have h2 : fderiv ℝ (expChart f x₀) (q, 0) (0, u) = u := by
    let Lq : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm q
    have hmd_exp : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v : V => f.exp x v) 0 := by
      have hsec : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
          (fun v : V => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X)) 0 := by
        rw [contMDiffAt_iff]
        refine ⟨?_, ?_⟩
        · let triv := trivializationAt V (TangentSpace 𝓘(ℝ, V)) x
          have hpair : Continuous (fun v : V => (x, v)) := continuous_const.prod_mk continuous_id
          have hcont : Continuous (fun v : V => triv.toPartialHomeomorph.symm (x, v)) :=
            triv.toPartialHomeomorph.continuousOn_symm.comp_continuous hpair fun _ => by
              rw [triv.target_eq]; exact ⟨mem_chart_source V x, trivial⟩
          refine hcont.continuousAt.congr (Filter.Eventually.of_forall fun v => ?_)
          have hinv : triv (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X) = (x, v) := by
            ext
            · exact triv.coe_fst (by rw [triv.source_eq]; exact mem_chart_source V x)
            · exact (tangentBundleCore 𝓘(ℝ, V) X).coordChange_self (achart V x) x
                (mem_chart_source V x) v
          change triv.toPartialHomeomorph.symm (x, v) = ⟨x, v⟩
          rw [← hinv]
          exact triv.toPartialHomeomorph.left_inv
            (by rw [triv.source_eq]; exact mem_chart_source V x)
        · have hev : (fun v : V => extChartAt 𝓘(ℝ, V).tangent ⟨x, 0⟩
              (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X)) = fun v : V => (chartAt V x x, v) := by
            funext v
            ext
            · rfl
            · exact (tangentBundleCore 𝓘(ℝ, V) X).coordChange_self (achart V x) x
                (mem_chart_source V x) v
          have hcd : ContDiffWithinAt ℝ ∞ (fun v : V => (chartAt V x x, v)) Set.univ 0 :=
            contDiffWithinAt_const.prod contDiffWithinAt_id
          rw [show (extChartAt 𝓘(ℝ, V).tangent ⟨x, 0⟩ ∘
              (fun v : V => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X)) ∘
              (extChartAt 𝓘(ℝ, V) (0 : V)).symm) = fun v : V => (chartAt V x x, v) by
            funext v; simpa [Function.comp, extChartAt_model_space_eq_id] using congrFun hev v]
          simpa [modelWithCornersSelf_coe, Set.range_id] using hcd
      exact ((f.smooth x).comp (0 : V) hsec).mdifferentiableAt (mod_cast le_top)
    have hmd_c₀ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (f.exp x (0 : V)) := by
      rw [f.based x]
      exact (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt (c₀.open_source.mem_nhds hx_c₀)
    have hmd_Lq : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v : V => Lq v) (0 : V) :=
      Lq.differentiableAt.mdifferentiableAt
    have hch1 := mfderiv_comp (0 : V) hmd_c₀ hmd_exp
    have hch2 := mfderiv_comp (0 : V) (by rw [map_zero]; exact hmd_c₀.comp (0 : V) hmd_exp) hmd_Lq
    have h_fderiv : fderiv ℝ (fun v : V => expChart f x₀ (q, v)) 0 u = u := by
      have hfun : (fun v : V => expChart f x₀ (q, v)) = (c₀ ∘ (fun w : V => f.exp x w)) ∘ Lq := rfl
      rw [← mfderiv_eq_fderiv, hfun, hch2]
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (↑c₀ ∘ fun w : V => f.exp x w) (Lq 0)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v => Lq v) 0 u) = u
      rw [map_zero, hch1]
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (f.exp x 0)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => f.exp x w) 0
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v => Lq v) 0 u)) = u
      have hLq_d : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v : V => Lq v) (0 : V) u = Lq u := by
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
      rw [hLq_d]
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (f.exp x 0)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => f.exp x w) 0 (Lq u)) = u
      have hlin : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V => f.exp x w) 0 (Lq u) = Lq u :=
        f.linearization x (Lq u)
      rw [hlin, f.based x]
      have hev : c₀ ∘ c₀.symm =ᶠ[𝓝 q] id :=
        Filter.eventually_of_mem (c₀.open_target.mem_nhds hq) fun s hs => c₀.right_inv hs
      have hd_s : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm q :=
        (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c₀.open_target.mem_nhds hq)
      have hc0 := mfderiv_comp q (by simpa [f.based x] using hmd_c₀) hd_s
      have hid : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (c₀ ∘ c₀.symm) q =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) q) := by
        rw [hev.mfderiv_eq, mfderiv_id]
      have := congrArg (fun L => L u) (hc0.symm.trans hid)
      simpa [Lq] using this
    have hcomp := hd_E.hasFDerivAt.comp (0 : V)
      ((hasFDerivAt_const (𝕜 := ℝ) q (0 : V)).prod (hasFDerivAt_id (𝕜 := ℝ) (0 : V)))
    have heq := congrArg (fun L => L u) hcomp.fderiv
    change (fderiv ℝ (fun v : V => expChart f x₀ (q, v)) 0) u =
      (fderiv ℝ (expChart f x₀) (q, 0)) (0, u) at heq
    exact heq.symm.trans h_fderiv
  have hsplit : (w, u) = (w, (0 : V)) + ((0 : V), u) := by ext <;> simp
  rw [hsplit, map_add, h1, h2]

/-- By Schwarz symmetry, the mixed second derivative of `expChart f x₀` at `(q₀, 0)` vanishes
on `(0, u)` and `(w, 0)`. -/
theorem sndFDeriv_expChart_mixed_zero {k : ℕ} {p : ℝ} {M : Model a k p} (f : Chart M) (x₀ : X)
    {q₀ : V} (hq₀ : q₀ ∈ (chartAt V x₀).target) (u w : V) :
    (fderiv ℝ (fderiv ℝ (expChart f x₀)) (q₀, 0) (0, u)) (w, 0) = 0 := by
  have hcd2 : ContDiffAt ℝ 2 (expChart f x₀) (q₀, 0) :=
    (expChart_contDiffAt f x₀ hq₀).of_le (by decide)
  have hsymm : (fderiv ℝ (fderiv ℝ (expChart f x₀)) (q₀, 0) (0, u)) (w, 0) =
      (fderiv ℝ (fderiv ℝ (expChart f x₀)) (q₀, 0) (w, 0)) (0, u) :=
    hcd2.isSymmSndFDerivAt (by norm_num) (0, u) (w, 0)
  rw [hsymm]
  let constL : V × V →L[ℝ] V :=
    ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V
  have hev : (fun q : V => fderiv ℝ (expChart f x₀) (q, 0)) =ᶠ[𝓝 q₀] fun _ => constL :=
    Filter.eventually_of_mem ((chartAt V x₀).open_target.mem_nhds hq₀) fun q hq => by
      apply ContinuousLinearMap.ext
      rintro ⟨a, b⟩
      simpa [constL] using fderiv_expChart_zero f x₀ hq a b
  have hd_df : DifferentiableAt ℝ (fderiv ℝ (expChart f x₀)) (q₀, 0) := by
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (expChart f x₀)) (q₀, 0) := by
      obtain ⟨U, hU, hcdU⟩ := hcd2.contDiffOn (m := (2 : ℕ)) (le_refl _) (by simp)
      exact ((hcdU.mono interior_subset).fderiv_of_isOpen isOpen_interior (by norm_num)).contDiffAt
        (interior_mem_nhds.mpr hU)
    exact hcd1.differentiableAt (by simp)
  have hcomp := hd_df.hasFDerivAt.comp q₀
    ((hasFDerivAt_id (𝕜 := ℝ) q₀).prod (hasFDerivAt_const (𝕜 := ℝ) (0 : V) q₀))
  have hzero : HasFDerivAt (fun q : V => fderiv ℝ (expChart f x₀) (q, 0)) 0 q₀ :=
    (hasFDerivAt_const (𝕜 := ℝ) constL q₀).congr_of_eventuallyEq hev
  have heq := congrArg (fun L => (L w) (0, u)) (hcomp.unique hzero)
  simpa using heq

set_option maxHeartbeats 800000 in
/-- Derivative at `t = 0` of `normalizedDbar` along `vary f.toCoordinates (t • v)` in chart
`(H.coord i, chartAt V (H.center i), H.frame)` equals `(dbarOp H i).applySmooth`. -/
theorem hasDerivAt_normalizedDbar_zero {k : ℕ} {p : ℝ} {M : Model a k p} (f : Chart M)
    (H : Cover a) (i : Fin H.count) (v : M.U)
    {y : PlaneCoord} (hy : y ∈ chartDomain H i)
    (hξ : ∀ j : Fin H.dim, ContDiffAt ℝ 1 (H.source (M.ξ v) i j) y) :
    HasDerivAt
      (fun t : ℝ => H.frame
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
          (vary f.toCoordinates (t • v) (a.domain.curve.ν ((H.coord i).symm y)))
          (normalizedDbar J a.domain.curve.surface a.domain.curve.ν
            (vary f.toCoordinates (t • v)) ((H.coord i).symm y)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)))))
      ((dbarOp H i).applySmooth (fun x j => H.source (M.ξ v) i j x) y) 0 := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let c₀ := chartAt V (H.center i)
  set z := (H.coord i).symm y
  set U₀ := baseChartMap H i
  have hU₀_at : ContDiffAt ℝ ∞ U₀ y :=
    (baseChartMap_contDiffOn H i).contDiffAt ((isOpen_chartDomain H i).mem_nhds hy)
  have hq₀ : U₀ y ∈ c₀.target := baseChartMap_mapsTo H i hy
  let u_src : PlaneCoord → Fin H.dim → ℝ := fun x j => H.source (M.ξ v) i j x
  let ξ_V : PlaneCoord → V := fun x => H.frame.symm (u_src x)
  have hu_cd : ContDiffAt ℝ 1 u_src y := contDiffAt_pi.mpr hξ
  have hξ_cd : ContDiffAt ℝ 1 ξ_V y :=
    H.frame.symm.toContinuousLinearMap.contDiff.contDiffAt.comp y hu_cd
  let U_chart : ℝ → PlaneCoord → V := fun t x =>
    c₀ (vary f.toCoordinates (t • v) (a.domain.curve.ν ((H.coord i).symm x)))
  -- For `t` and `x ∈ chartDomain H i`, `U_chart t x = expChart f (H.center i) (U₀ x, t • ξ_V x)`.
  have hU_eq : ∀ t : ℝ, ∀ x ∈ chartDomain H i,
      U_chart t x = expChart f (H.center i) (U₀ x, t • ξ_V x) := by
    intro t x hx
    set zx := (H.coord i).symm x
    have hzx_c₀ : a.u (a.domain.curve.ν zx) ∈ c₀.source := hx.2
    have hc_inv : c₀.symm (U₀ x) = a.u (a.domain.curve.ν zx) := c₀.left_inv hzx_c₀
    have hmf_inv : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (U₀ x) (ξ_V x) =
        M.ξ v (a.domain.curve.ν zx) := by
      have hξx : ξ_V x = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u (a.domain.curve.ν zx))
          (M.ξ v (a.domain.curve.ν zx)) := by
        dsimp only [ξ_V, u_src, Cover.source, Cover.components]
        exact H.frame.symm_apply_apply _
      rw [hξx]
      have hev : c₀.symm ∘ c₀ =ᶠ[𝓝 (a.u (a.domain.curve.ν zx))] id :=
        Filter.eventually_of_mem (c₀.open_source.mem_nhds hzx_c₀) fun q hq => c₀.left_inv hq
      have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (c₀ (a.u (a.domain.curve.ν zx))) :=
        (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c₀.open_target.mem_nhds (c₀.map_source hzx_c₀))
      have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u (a.domain.curve.ν zx)) :=
        (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt (c₀.open_source.mem_nhds hzx_c₀)
      have hcid : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (c₀ (a.u (a.domain.curve.ν zx)))).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u (a.domain.curve.ν zx))) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν zx))) := by
        rw [← mfderiv_comp (a.u (a.domain.curve.ν zx)) hd1 hd2, hev.mfderiv_eq, mfderiv_id]
      exact congrArg (fun L => L (M.ξ v (a.domain.curve.ν zx))) hcid
    have hsmul : M.ξ (t • v) (a.domain.curve.ν zx) = t • M.ξ v (a.domain.curve.ν zx) := by
      rw [map_smul]; rfl
    change c₀ (f.exp (a.u (a.domain.curve.ν zx)) (M.ξ (t • v) (a.domain.curve.ν zx))) =
      c₀ (f.exp (c₀.symm (U₀ x)) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (U₀ x) (t • ξ_V x)))
    rw [hsmul, map_smul]
    have harg : (t • M.ξ v (a.domain.curve.ν zx) : V) =
        t • mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (U₀ x) (ξ_V x) :=
      congrArg (t • ·) hmf_inv.symm
    exact congrArg c₀ (by rw [hc_inv]; exact congrArg (f.exp (a.u (a.domain.curve.ν zx))) harg)
  -- (A) `HasDerivAt (fun t => U_chart t y) (ξ_V y) 0`.
  have hU_y_deriv : HasDerivAt (fun t : ℝ => U_chart t y) (ξ_V y) 0 := by
    have hd_E : HasFDerivAt (expChart f (H.center i))
        (fderiv ℝ (expChart f (H.center i)) (U₀ y, 0)) (U₀ y, (0 : ℝ) • ξ_V y) := by
      simpa using ((expChart_contDiffAt f (H.center i) hq₀).differentiableAt (by simp)).hasFDerivAt
    have hd_in : HasDerivAt (fun t : ℝ => (U₀ y, t • ξ_V y)) (0, ξ_V y) 0 :=
      (hasDerivAt_const (0 : ℝ) (U₀ y)).prod
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ξ_V y))
    have h1 := hd_E.comp_hasDerivAt (0 : ℝ) hd_in
    have hval : fderiv ℝ (expChart f (H.center i)) (U₀ y, 0) (0, ξ_V y) = ξ_V y := by
      simpa using fderiv_expChart_zero f (H.center i) hq₀ 0 (ξ_V y)
    rw [hval] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hU_eq t y hy)
  -- (B) `HasDerivAt (fun t => fderiv ℝ (U_chart t) y w) (fderiv ℝ ξ_V y w) 0` for any `w`.
  have hDU_deriv : ∀ w : PlaneCoord,
      HasDerivAt (fun t : ℝ => fderiv ℝ (U_chart t) y w) (fderiv ℝ ξ_V y w) 0 := by
    intro w
    have hcd2 : ContDiffAt ℝ 2 (expChart f (H.center i)) (U₀ y, 0) :=
      (expChart_contDiffAt f (H.center i) hq₀).of_le (by decide)
    obtain ⟨O_E, hO_E_nhds, hE_cd⟩ := hcd2.contDiffOn (m := (2 : ℕ)) (le_refl _) (by simp)
    have hE_open : IsOpen (interior O_E) := isOpen_interior
    have hE_mem_nhds : interior O_E ∈ 𝓝 (U₀ y, (0 : V)) := interior_mem_nhds.mpr hO_E_nhds
    have hE_cd_int : ContDiffOn ℝ 2 (expChart f (H.center i)) (interior O_E) :=
      hE_cd.mono interior_subset
    have hdf_cd : ContDiffAt ℝ 1 (fderiv ℝ (expChart f (H.center i))) (U₀ y, 0) :=
      (hE_cd_int.fderiv_of_isOpen hE_open (by norm_num)).contDiffAt hE_mem_nhds
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ (expChart f (H.center i)) (U₀ y, t • ξ_V y))
        (fderiv ℝ (fderiv ℝ (expChart f (H.center i))) (U₀ y, 0) (0, ξ_V y)) 0 := by
      have hd_df : HasFDerivAt (fderiv ℝ (expChart f (H.center i)))
          (fderiv ℝ (fderiv ℝ (expChart f (H.center i))) (U₀ y, 0)) (U₀ y, (0 : ℝ) • ξ_V y) := by
        simpa using (hdf_cd.differentiableAt (by simp)).hasFDerivAt
      have hd_in : HasDerivAt (fun t : ℝ => (U₀ y, t • ξ_V y)) (0, ξ_V y) 0 :=
        (hasDerivAt_const (0 : ℝ) (U₀ y)).prod
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ξ_V y))
      exact hd_df.comp_hasDerivAt (0 : ℝ) hd_in
    have h2 : HasDerivAt (fun t : ℝ => (fderiv ℝ U₀ y w, t • fderiv ℝ ξ_V y w))
        (0, fderiv ℝ ξ_V y w) 0 :=
      (hasDerivAt_const (0 : ℝ) (fderiv ℝ U₀ y w)).prod
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ ξ_V y w))
    have h3 := h1.clm_apply h2
    have h3_val : (fderiv ℝ (fderiv ℝ (expChart f (H.center i))) (U₀ y, 0) (0, ξ_V y))
        (fderiv ℝ U₀ y w, (0 : ℝ) • fderiv ℝ ξ_V y w) +
        fderiv ℝ (expChart f (H.center i)) (U₀ y, (0 : ℝ) • ξ_V y) (0, fderiv ℝ ξ_V y w) =
        fderiv ℝ ξ_V y w := by
      simp only [zero_smul]
      rw [sndFDeriv_expChart_mixed_zero f (H.center i) hq₀ (ξ_V y) (fderiv ℝ U₀ y w),
        fderiv_expChart_zero f (H.center i) hq₀ 0 (fderiv ℝ ξ_V y w), zero_add, zero_add]
    rw [h3_val] at h3
    refine h3.congr_of_eventuallyEq ?_
    have ht_mem : ∀ᶠ t : ℝ in 𝓝 0, (U₀ y, t • ξ_V y) ∈ interior O_E := by
      have hcont : ContinuousAt (fun t : ℝ => (U₀ y, t • ξ_V y)) 0 :=
        continuousAt_const.prod (continuousAt_id.smul continuousAt_const)
      exact hcont.preimage_mem_nhds (by simpa using hE_mem_nhds)
    filter_upwards [ht_mem] with t ht
    have hd_Et : HasFDerivAt (expChart f (H.center i))
        (fderiv ℝ (expChart f (H.center i)) (U₀ y, t • ξ_V y)) (U₀ y, t • ξ_V y) :=
      ((hE_cd_int.contDiffAt (hE_open.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    have hd_U₀ : HasFDerivAt U₀ (fderiv ℝ U₀ y) y :=
      (hU₀_at.differentiableAt (by simp)).hasFDerivAt
    have hd_ξ : HasFDerivAt (fun x => t • ξ_V x) (t • fderiv ℝ ξ_V y) y :=
      ((hξ_cd.differentiableAt (by simp)).hasFDerivAt).const_smul t
    have hcomp := hd_Et.comp y (hd_U₀.prod hd_ξ)
    have hev_x : U_chart t =ᶠ[𝓝 y] fun x => expChart f (H.center i) (U₀ x, t • ξ_V x) :=
      Filter.eventually_of_mem ((isOpen_chartDomain H i).mem_nhds hy) fun x hx => hU_eq t x hx
    have hfd := (hcomp.congr_of_eventuallyEq hev_x).fderiv
    have := congrArg (fun L => L w) hfd
    simpa using this
  -- (C) Derivative of `t ↦ JChart J (H.center i) (U_chart t y) (fderiv ℝ (U_chart t) y (jCoord H i y))`.
  have hJ_deriv : HasDerivAt
      (fun t : ℝ => JChart J (H.center i) (U_chart t y) (fderiv ℝ (U_chart t) y (jCoord H i y)))
      ((fderiv ℝ (JChart J (H.center i)) (U₀ y) (ξ_V y)) (fderiv ℝ U₀ y (jCoord H i y)) +
        JChart J (H.center i) (U₀ y) (fderiv ℝ ξ_V y (jCoord H i y))) 0 := by
    have hd_J : HasFDerivAt (JChart J (H.center i))
        (fderiv ℝ (JChart J (H.center i)) (U₀ y)) (U₀ y) :=
      (((JChart_contDiffOn H (H.center i)).contDiffAt
        (c₀.open_target.mem_nhds hq₀)).differentiableAt (by simp)).hasFDerivAt
    have hU0 : U_chart 0 y = U₀ y := by
      simp [U_chart, U₀, baseChartMap, vary, f.based, c₀]
    have hd_J' : HasFDerivAt (JChart J (H.center i))
        (fderiv ℝ (JChart J (H.center i)) (U₀ y)) (U_chart 0 y) := by
      simpa [hU0] using hd_J
    have hJt : HasDerivAt (fun t : ℝ => JChart J (H.center i) (U_chart t y))
        (fderiv ℝ (JChart J (H.center i)) (U₀ y) (ξ_V y)) 0 :=
      by simpa [Function.comp_def] using hd_J'.comp_hasDerivAt (0 : ℝ) hU_y_deriv
    have hDU0 : fderiv ℝ (U_chart 0) y (jCoord H i y) = fderiv ℝ U₀ y (jCoord H i y) := by
      have hev : U_chart 0 =ᶠ[𝓝 y] U₀ :=
        Filter.Eventually.of_forall fun x => by simp [U_chart, U₀, baseChartMap, vary, f.based, c₀]
      rw [hev.fderiv_eq]
    have hclm := hJt.clm_apply (hDU_deriv (jCoord H i y))
    simpa [hU0, hDU0] using hclm
  -- Combine (B) for `planeDir 0` and (C), scale by `1/2`, and apply `H.frame`.
  have hcomb : HasDerivAt
      (fun t : ℝ => H.frame ((1 / 2 : ℝ) • (fderiv ℝ (U_chart t) y (planeDir 0) +
        JChart J (H.center i) (U_chart t y) (fderiv ℝ (U_chart t) y (jCoord H i y)))))
      (H.frame ((1 / 2 : ℝ) • (fderiv ℝ ξ_V y (planeDir 0) +
        ((fderiv ℝ (JChart J (H.center i)) (U₀ y) (ξ_V y)) (fderiv ℝ U₀ y (jCoord H i y)) +
          JChart J (H.center i) (U₀ y) (fderiv ℝ ξ_V y (jCoord H i y)))))) 0 := by
    have h1 := ((hDU_deriv (planeDir 0)).add hJ_deriv).const_smul (1 / 2 : ℝ)
    exact H.frame.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  -- Identify the derivative value with `(dbarOp H i).applySmooth u_src y`.
  have hval_eq : H.frame ((1 / 2 : ℝ) • (fderiv ℝ ξ_V y (planeDir 0) +
      ((fderiv ℝ (JChart J (H.center i)) (U₀ y) (ξ_V y)) (fderiv ℝ U₀ y (jCoord H i y)) +
        JChart J (H.center i) (U₀ y) (fderiv ℝ ξ_V y (jCoord H i y))))) =
      (dbarOp H i).applySmooth u_src y := by
    have hframe_d : ∀ w : PlaneCoord, H.frame (fderiv ℝ ξ_V y w) = fderiv ℝ u_src y w := by
      intro w
      have h1 : fderiv ℝ ξ_V y = H.frame.symm.toContinuousLinearMap.comp (fderiv ℝ u_src y) :=
        (H.frame.symm.toContinuousLinearMap.hasFDerivAt.comp y
          (hu_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [h1]
      exact H.frame.apply_symm_apply _
    have hbasis : ∀ v' : V,
        v' = ∑ k : Fin H.dim, H.frame v' k • H.frame.symm (Pi.single k (1 : ℝ)) := by
      intro v'
      have hfv : H.frame v' =
          ∑ k : Fin H.dim, H.frame v' k • (Pi.single k (1 : ℝ) : Fin H.dim → ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      calc v' = H.frame.symm (H.frame v') := (H.frame.symm_apply_apply v').symm
        _ = H.frame.symm (∑ k : Fin H.dim,
              H.frame v' k • (Pi.single k (1 : ℝ) : Fin H.dim → ℝ)) := by conv_lhs => rw [hfv]
        _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
    have hJmul : ∀ v' : V,
        H.frame (JChart J (H.center i) (U₀ y) v') = (JMat H i y).mulVec (H.frame v') := by
      intro v'
      ext j
      conv_lhs => rw [hbasis v']
      simp [map_sum, map_smul, Finset.sum_apply, Matrix.mulVec, dotProduct, JMat, mul_comm, U₀]
    have hj_decomp : jCoord H i y =
        jCoord H i y 0 • planeDir 0 + jCoord H i y 1 • planeDir 1 := by
      ext d; fin_cases d <;> simp [planeDir]
    have hBmul : H.frame ((fderiv ℝ (JChart J (H.center i)) (U₀ y) (ξ_V y))
        (fderiv ℝ U₀ y (jCoord H i y))) =
        (2 : ℝ) • ((dbarOp H i).B y).mulVec (u_src y) := by
      ext j
      have hξ_exp : ξ_V y = ∑ k : Fin H.dim, u_src y k • H.frame.symm (Pi.single k (1 : ℝ)) := by
        simpa [ξ_V, H.frame.apply_symm_apply] using hbasis (ξ_V y)
      conv_lhs => rw [hξ_exp]
      simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, dbarOp, U₀]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    ext j
    simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      hframe_d, hJmul, hBmul]
    rw [hj_decomp, map_add, map_smul, map_smul]
    simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Fin.sum_univ_two, dbarOp,
      ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Pi.add_apply, Pi.smul_apply,
      Matrix.smul_mulVec_assoc, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, smul_eq_mul]
    ring
  rw [hval_eq] at hcomb
  -- Show the expression agrees with `normalizedDbar` in `chartAt V (H.center i)` for `t` near `0`.
  refine hcomb.congr_of_eventuallyEq ?_
  have ht_rad : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ f.radius :=
    (continuousAt_id.smul continuousAt_const).preimage_mem_nhds
      (by simpa using f.isOpen.mem_nhds f.zero_mem)
  have ht_src : ∀ᶠ t : ℝ in 𝓝 0, vary f.toCoordinates (t • v) (a.domain.curve.ν z) ∈ c₀.source := by
    have hcont : ContinuousAt (fun t : ℝ => vary f.toCoordinates (t • v) (a.domain.curve.ν z)) 0 := by
      let triv := trivializationAt V (TangentSpace 𝓘(ℝ, V)) (a.u (a.domain.curve.ν z))
      have hx_base : a.u (a.domain.curve.ν z) ∈ triv.baseSet :=
        mem_chart_source V (a.u (a.domain.curve.ν z))
      let g : ℝ → X × V := fun t =>
        (a.u (a.domain.curve.ν z), t • triv.continuousLinearMapAt ℝ (a.u (a.domain.curve.ν z))
          (M.ξ v (a.domain.curve.ν z)))
      have hg : Continuous g :=
        continuous_const.prod_mk (continuous_id.smul continuous_const)
      have htriv : Continuous (fun t : ℝ => triv.toPartialHomeomorph.symm (g t)) :=
        triv.toPartialHomeomorph.continuousOn_symm.comp_continuous hg fun _ => by
          rw [triv.target_eq]; exact ⟨hx_base, trivial⟩
      let path : ℝ → TangentBundle 𝓘(ℝ, V) X :=
        fun t => ⟨a.u (a.domain.curve.ν z), M.ξ (t • v) (a.domain.curve.ν z)⟩
      have hpath : ContinuousAt path 0 := by
        refine htriv.continuousAt.congr (Filter.Eventually.of_forall fun t => ?_)
        have hsm : M.ξ (t • v) (a.domain.curve.ν z) = t • M.ξ v (a.domain.curve.ν z) := by
          rw [map_smul]; rfl
        have hmap : triv (path t) = g t := by
          ext
          · exact triv.coe_fst (by rw [triv.source_eq]; exact hx_base)
          · dsimp only [g, path]
            rw [hsm, ← map_smul,
              congrFun (triv.continuousLinearMapAt_apply ℝ (a.u (a.domain.curve.ν z))),
              triv.linearMapAt_def_of_mem hx_base]
            rfl
        change triv.toPartialHomeomorph.symm (g t) = path t
        rw [← hmap]
        exact triv.toPartialHomeomorph.left_inv (by rw [triv.source_eq]; exact hx_base)
      have hexp : ContinuousAt (fun r : TangentBundle 𝓘(ℝ, V) X => f.exp r.1 r.2) (path 0) := by
        simpa [path, zero_smul, map_zero] using (f.smooth (a.u (a.domain.curve.ν z))).continuousAt
      exact ContinuousAt.comp (f := path) hexp hpath
    exact hcont.preimage_mem_nhds (by simpa [vary, f.based] using c₀.open_source.mem_nhds hy.2)
  filter_upwards [ht_rad, ht_src] with t ht_r ht_s
  congr 1
  set u_t := vary f.toCoordinates (t • v)
  have hd_ut : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u_t ∘ a.domain.curve.ν) z :=
    (f.continuousRep (t • v) ht_r).mdifferentiable (by simp) z
  have hd_c₀ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z)) :=
    (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)).mdifferentiableOn
      (mod_cast le_top) |>.mdifferentiableAt (c₀.open_source.mem_nhds ht_s)
  have hd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y :=
    (H.inv i).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
      ((H.coord i).open_target.mem_nhds hy.1)
  have hd_coord : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z :=
    (H.smooth i).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
      ((H.coord i).open_source.mem_nhds ((H.coord i).map_target hy.1))
  have hcomp_U : ∀ w : PlaneCoord,
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u_t ∘ a.domain.curve.ν) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y w)) =
      fderiv ℝ (U_chart t) y w := by
    intro w
    have h1 := mfderiv_comp y (hd_c₀.comp z hd_ut) hd_inv
    have h2 := mfderiv_comp z hd_c₀ hd_ut
    have h3 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) (U_chart t) y =
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z))).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u_t ∘ a.domain.curve.ν) z).comp
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y)) := by
      refine h1.trans ?_
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (c₀ ∘ u_t ∘ a.domain.curve.ν) z).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y) = _
      rw [h2]; rfl
    rw [← mfderiv_eq_fderiv, h3]
    rfl
  have hj_eq : a.domain.curve.surface.j z
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)) =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (jCoord H i y) := by
    have hev : (H.coord i).symm ∘ (H.coord i) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((H.coord i).open_source.mem_nhds ((H.coord i).map_target hy.1))
        fun z' hz' => (H.coord i).left_inv hz'
    have hcid : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z) := by
      have hrl : H.coord i z = y := (H.coord i).right_inv hy.1
      rw [← hrl, ← mfderiv_comp z (hrl.symm ▸ hd_inv) hd_coord, hev.mfderiv_eq, mfderiv_id]
    have hpt := congrArg (fun L => L (a.domain.curve.surface.j z
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)))) hcid
    exact hpt.symm
  have hJ_conj : ∀ w : TangentSpace 𝓘(ℝ, V) (u_t (a.domain.curve.ν z)),
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z))
        (J.ac.endo (u_t (a.domain.curve.ν z)) w) =
      JChart J (H.center i) (U_chart t y)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z)) w) := by
    intro w
    have hinv_p : c₀.symm (U_chart t y) = u_t (a.domain.curve.ν z) := c₀.left_inv ht_s
    have hev : c₀.symm ∘ c₀ =ᶠ[𝓝 (u_t (a.domain.curve.ν z))] id :=
      Filter.eventually_of_mem (c₀.open_source.mem_nhds ht_s) fun q hq => c₀.left_inv hq
    have hd_s : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (c₀ (u_t (a.domain.curve.ν z))) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt (c₀.open_target.mem_nhds (c₀.map_source ht_s))
    have hcid : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (c₀ (u_t (a.domain.curve.ν z)))).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z))) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) (u_t (a.domain.curve.ν z))) := by
      rw [← mfderiv_comp (u_t (a.domain.curve.ν z)) hd_s hd_c₀, hev.mfderiv_eq, mfderiv_id]
    have hw : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (U_chart t y)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z)) w) = w :=
      congrArg (fun L => L w) hcid
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z))
        (J.ac.endo (u_t (a.domain.curve.ν z)) w) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (c₀.symm (U_chart t y))
        (J.ac.endo (c₀.symm (U_chart t y))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (U_chart t y)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (u_t (a.domain.curve.ν z)) w)))
    rw [hw, hinv_p]
  unfold normalizedDbar curveDbar ImplicitAtlas.Full.AN.antilinearPart
  simp only [ContinuousLinearMap.coe_coe, map_smul, map_add, one_div]
  rw [hcomp_U (planeDir 0), hj_eq, hJ_conj, hcomp_U (jCoord H i y)]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
