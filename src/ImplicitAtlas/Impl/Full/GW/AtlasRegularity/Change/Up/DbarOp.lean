import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.TransportDeriv

/-!
The linearized `∂̄` first-order elliptic operator `dbarOp H i` on `chartDomain H i`,
together with smoothness of the chart complex structures `jCoord` and `JChart` and
`SmoothEllipticOn` verification.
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

/-- The domain complex structure `S.j` applied to the first coordinate direction `planeDir 0`,
expressed in the real chart `H.coord i`. -/
def jCoord (H : Cover a) (i : Fin H.count) (y : PlaneCoord) : PlaneCoord :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) ((H.coord i).symm y)
    (a.domain.curve.surface.j ((H.coord i).symm y)
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)))

/-- The target almost complex structure `J.ac.endo` conjugated into `chartAt V x₀`. -/
def JChart (J : TameJ W) (x₀ : X) (p : V) : V →L[ℝ] V :=
  (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) ((chartAt V x₀).symm p)).comp <|
    (J.ac.endo ((chartAt V x₀).symm p)).comp
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p)

/-- The base map `a.u ∘ ν` in the chart `(H.coord i, chartAt V (H.center i))`. -/
def baseChartMap (H : Cover a) (i : Fin H.count) (y : PlaneCoord) : V :=
  chartAt V (H.center i) (a.u (a.domain.curve.ν ((H.coord i).symm y)))

theorem baseChartMap_contDiffOn (H : Cover a) (i : Fin H.count) :
    ContDiffOn ℝ ∞ (baseChartMap H i) (chartDomain H i) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  exact contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_chart (n := ∞)).comp
      (a.smooth.comp_contMDiffOn ((H.inv i).mono Set.inter_subset_left))
      (fun _ hy => hy.2)

theorem baseChartMap_mapsTo (H : Cover a) (i : Fin H.count) :
    MapsTo (baseChartMap H i) (chartDomain H i) (chartAt V (H.center i)).target :=
  fun _ hy => (chartAt V (H.center i)).map_source hy.2

/-- On `H.coord i`, `jCoord H i` is smooth. -/
theorem jCoord_contDiffOn (H : Cover a) (i : Fin H.count) :
    ContDiffOn ℝ ∞ (jCoord H i) (H.coord i).target := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℂ, ℂ) ω a.domain.curve.N := a.domain.curve.surface.analytic
  intro y₀ hy₀
  set z₀ := (H.coord i).symm y₀
  set c := chartAt ℂ z₀
  let O : Set PlaneCoord := (H.coord i).target ∩ (H.coord i).symm ⁻¹' c.source
  have hO_open : IsOpen O :=
    (H.coord i).continuousOn_symm.isOpen_inter_preimage (H.coord i).open_target c.open_source
  have hy₀O : y₀ ∈ O := ⟨hy₀, mem_chart_source ℂ z₀⟩
  let ψ : PlaneCoord → ℂ := fun y => c ((H.coord i).symm y)
  have hψ : ContDiffOn ℝ ∞ ψ O := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, ℂ))).comp
      ((H.inv i).mono Set.inter_subset_left) (fun _ hy => hy.2)
  let O' : Set ℂ := c.target ∩ c.symm ⁻¹' (H.coord i).source
  have hO'_open : IsOpen O' :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target (H.coord i).open_source
  let φ : ℂ → PlaneCoord := fun w => H.coord i (c.symm w)
  have hφ : ContDiffOn ℝ ∞ φ O' := contMDiffOn_iff_contDiffOn.mp <|
    (H.smooth i).comp
      ((contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, ℂ))).mono Set.inter_subset_left)
      (fun _ hw => hw.2)
  have hψ_maps : MapsTo ψ O O' := fun y hy =>
    ⟨c.map_source hy.2, by
      change c.symm (c ((H.coord i).symm y)) ∈ (H.coord i).source
      rw [c.left_inv hy.2]
      exact (H.coord i).map_target hy.1⟩
  let g : PlaneCoord → PlaneCoord := fun y =>
    fderiv ℝ φ (ψ y) (Complex.I * fderiv ℝ ψ y (planeDir 0))
  have hg_cd : ContDiffOn ℝ ∞ g O := by
    have hdφ : ContDiffOn ℝ ∞ (fun y => fderiv ℝ φ (ψ y)) O :=
      (hφ.fderiv_of_isOpen hO'_open (by simp)).comp hψ hψ_maps
    have hdψ : ContDiffOn ℝ ∞ (fun y => Complex.I * fderiv ℝ ψ y (planeDir 0)) O :=
      contDiffOn_const.mul
        ((hψ.fderiv_of_isOpen hO_open (by simp)).clm_apply contDiffOn_const)
    exact hdφ.clm_apply hdψ
  have heq : EqOn (jCoord H i) g O := by
    intro y hy
    set z := (H.coord i).symm y
    have hz_src : z ∈ (H.coord i).source := (H.coord i).map_target hy.1
    have hd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y :=
      (H.inv i).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
        ((H.coord i).open_target.mem_nhds hy.1)
    have hd_c : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c z :=
      (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, ℂ))).mdifferentiableOn (mod_cast le_top)
        |>.mdifferentiableAt (c.open_source.mem_nhds hy.2)
    have hd_csymm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (ψ y) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, ℂ))).mdifferentiableOn (mod_cast le_top)
        |>.mdifferentiableAt (c.open_target.mem_nhds (c.map_source hy.2))
    have hd_coord : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z :=
      (H.smooth i).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
        ((H.coord i).open_source.mem_nhds hz_src)
    let Lc : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c z
    have hc_clin : ∀ v : ℂ, Lc (Complex.I * v) = Complex.I * Lc v := by
      intro v
      have hcd_C : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω c c.source :=
        contMDiffOn_chart (n := ω) (I := 𝓘(ℂ, ℂ)) (H := ℂ) (x := z₀)
      have hcd_C' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω c z :=
        hcd_C.contMDiffAt (c.open_source.mem_nhds hy.2)
      have htr_C : DifferentiableAt ℂ (c ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := by
        have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (c ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := by
          have hsym := (contMDiffOn_chart_symm (n := ω) (I := 𝓘(ℂ, ℂ)) (H := ℂ) (x := z)).contMDiffAt
            ((chartAt ℂ z).open_target.mem_nhds ((chartAt ℂ z).map_source (mem_chart_source ℂ z)))
          have hcd_C'' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 c ((chartAt ℂ z).symm (chartAt ℂ z z)) := by
            simpa [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)] using
              hcd_C'.of_le (by simp : (1 : WithTop ℕ∞) ≤ ω)
          exact hcd_C''.comp (chartAt ℂ z z) (hsym.of_le (by simp : (1 : WithTop ℕ∞) ≤ ω))
        exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
      have hmf : Lc = fderiv ℝ (c ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := by
        have h2 : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z c)
            Lc (extChartAt 𝓘(ℝ, ℂ) z z) := by
          simpa [hasFDerivWithinAt_univ] using hd_c.hasMFDerivAt.2
        have h3 : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z c = c ∘ (chartAt ℂ z).symm := by
          ext w; simp [writtenInExtChartAt, extChartAt]
        have h4 : extChartAt 𝓘(ℝ, ℂ) z z = chartAt ℂ z z := by simp [extChartAt]
        rw [h3, h4] at h2
        exact h2.fderiv.symm
      rw [hmf]
      have hfr : fderiv ℝ (c ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) =
          (fderiv ℂ (c ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)).restrictScalars ℝ :=
        (htr_C.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hfr]
      exact (fderiv ℂ (c ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)).map_smul Complex.I v
    let v₀ : ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)
    have h1 : fderiv ℝ ψ y (planeDir 0) = Lc v₀ := by
      rw [← mfderiv_eq_fderiv]
      exact congrArg (fun L => L (planeDir 0)) (mfderiv_comp y hd_c hd_inv)
    have h2 : fderiv ℝ φ (ψ y) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (ψ y)) := by
      rw [← mfderiv_eq_fderiv]
      have hc := mfderiv_comp (ψ y) (by simpa [ψ, c.left_inv hy.2] using hd_coord) hd_csymm
      have hcs : c.symm (ψ y) = z := c.left_inv hy.2
      rw [hcs] at hc
      exact hc
    have hinv_c : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (ψ y)).comp Lc = ContinuousLinearMap.id ℝ ℂ := by
      have hev : (↑c.symm ∘ ↑c) =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (c.open_source.mem_nhds hy.2) fun q hq => c.left_inv hq
      have hc := mfderiv_comp z hd_csymm hd_c
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (↑c.symm ∘ ↑c) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (ψ y)).comp Lc at hc
      rw [hev.mfderiv_eq, mfderiv_id] at hc
      exact hc.symm
    dsimp only [g, jCoord, ImplicitAtlas.Full.AN.NormalizingSurface.j]
    rw [h1, ← hc_clin, h2]
    have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (ψ y) (Lc (Complex.I * v₀)) = Complex.I * v₀ :=
      congrArg (fun L => L (Complex.I * v₀)) hinv_c
    exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z) h3.symm
  exact (hg_cd.congr heq).contDiffWithinAt hy₀O |>.mono_of_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (hO_open.mem_nhds hy₀O))

/-- The second component of `jCoord H i y` is nonzero on `(H.coord i).target`. -/
theorem jCoord_one_ne_zero (H : Cover a) (i : Fin H.count) {y : PlaneCoord}
    (hy : y ∈ (H.coord i).target) : jCoord H i y 1 ≠ 0 := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  set z := (H.coord i).symm y
  have hz : z ∈ (H.coord i).source := (H.coord i).map_target hy
  have hd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y :=
    (H.inv i).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
      ((H.coord i).open_target.mem_nhds hy)
  have hd_coord : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z :=
    (H.smooth i).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
      ((H.coord i).open_source.mem_nhds hz)
  have hcomp_id : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z).comp
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y) =
      ContinuousLinearMap.id ℝ PlaneCoord := by
    have hev : (↑(H.coord i) ∘ ↑(H.coord i).symm) =ᶠ[𝓝 y] id :=
      Filter.eventually_of_mem ((H.coord i).open_target.mem_nhds hy) fun q hq =>
        (H.coord i).right_inv hq
    have hc := mfderiv_comp y hd_coord hd_inv
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (↑(H.coord i) ∘ ↑(H.coord i).symm) y =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y) at hc
    rw [hev.mfderiv_eq, mfderiv_id] at hc
    exact hc.symm
  have hcomp_id' : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z) := by
    have hev : (↑(H.coord i).symm ∘ ↑(H.coord i)) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((H.coord i).open_source.mem_nhds hz) fun q hq =>
        (H.coord i).left_inv hq
    have h1 := mfderiv_comp z (by simpa [z, (H.coord i).right_inv hy] using hd_inv) hd_coord
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (↑(H.coord i).symm ∘ ↑(H.coord i)) z =
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm ((H.coord i) z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z) at h1
    rw [hev.mfderiv_eq, mfderiv_id, (H.coord i).right_inv hy] at h1
    exact h1.symm
  intro hzero
  set v₀ : ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)
  have hv₀_ne : v₀ ≠ 0 := by
    intro hv₀
    have h1 := congrArg (fun L => L (planeDir 0)) hcomp_id
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i) z v₀ = planeDir 0 at h1
    rw [hv₀, map_zero] at h1
    have h0 := congrFun h1 0
    simp [planeDir] at h0
    exact zero_ne_one h0
  have hj_eq : jCoord H i y = jCoord H i y 0 • planeDir 0 := by
    ext d
    fin_cases d
    · simp [planeDir]
    · simp [planeDir, hzero]
  have happly := congrArg (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y) hj_eq
  rw [map_smul] at happly
  have hleft : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (jCoord H i y) =
      Complex.I * v₀ := by
    have h1 := congrArg (fun L => L (Complex.I * v₀)) hcomp_id'
    simpa [jCoord, ImplicitAtlas.Full.AN.NormalizingSurface.j, v₀] using h1
  rw [hleft] at happly
  have hmul : Complex.I * v₀ = (jCoord H i y 0 : ℂ) * v₀ := by
    change Complex.I * v₀ = jCoord H i y 0 • v₀ at happly
    rwa [Complex.real_smul] at happly
  have hI : Complex.I = (jCoord H i y 0 : ℂ) := mul_right_cancel₀ hv₀_ne hmul
  have him := congrArg Complex.im hI
  simp at him

/-- `JChart J x₀ p` squares to `-1` on `(chartAt V x₀).target`. -/
theorem JChart_sq (J : TameJ W) (x₀ : X) {p : V} (hp : p ∈ (chartAt V x₀).target) (w : V) :
    JChart J x₀ p (JChart J x₀ p w) = -w := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  set q := (chartAt V x₀).symm p
  have hq : q ∈ (chartAt V x₀).source := (chartAt V x₀).map_target hp
  have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p :=
    (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).mdifferentiableOn
      (mod_cast le_top) |>.mdifferentiableAt ((chartAt V x₀).open_target.mem_nhds hp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q :=
    (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).mdifferentiableOn
      (mod_cast le_top) |>.mdifferentiableAt ((chartAt V x₀).open_source.mem_nhds hq)
  have h1 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p).comp
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) q) := by
    have hev : (↑(chartAt V x₀).symm ∘ ↑(chartAt V x₀)) =ᶠ[𝓝 q] id :=
      Filter.eventually_of_mem ((chartAt V x₀).open_source.mem_nhds hq) fun r hr =>
        (chartAt V x₀).left_inv hr
    have hc := mfderiv_comp q (by simpa [q, (chartAt V x₀).right_inv hp] using hd1) hd2
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (↑(chartAt V x₀).symm ∘ ↑(chartAt V x₀)) q =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm ((chartAt V x₀) q)).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q) at hc
    rw [hev.mfderiv_eq, mfderiv_id, (chartAt V x₀).right_inv hp] at hc
    exact hc.symm
  have h2 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q).comp
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p) = ContinuousLinearMap.id ℝ V := by
    have hev : (↑(chartAt V x₀) ∘ ↑(chartAt V x₀).symm) =ᶠ[𝓝 p] id :=
      Filter.eventually_of_mem ((chartAt V x₀).open_target.mem_nhds hp) fun r hr =>
        (chartAt V x₀).right_inv hr
    have hc := mfderiv_comp p hd2 hd1
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (↑(chartAt V x₀) ∘ ↑(chartAt V x₀).symm) p =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p) at hc
    rw [hev.mfderiv_eq, mfderiv_id] at hc
    exact hc.symm
  have ha : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p)
      ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q)
        (J.ac.endo q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w))) =
      J.ac.endo q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w) :=
    congrArg (fun L => L (J.ac.endo q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w))) h1
  have hb : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w) = w :=
    congrArg (fun L => L w) h2
  calc JChart J x₀ p (JChart J x₀ p w)
      = (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q)
          (J.ac.endo q ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p)
            ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q)
              (J.ac.endo q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w))))) := rfl
    _ = (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q)
          (J.ac.endo q (J.ac.endo q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w))) := by
        rw [ha]
    _ = -(mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w) := by
        rw [J.ac.sq q, map_neg]
    _ = -w := by rw [hb]

/-- `JChart J x₀` is smooth on `(chartAt V x₀).target`, proved via `J.smooth` on `TangentBundle`. -/
theorem JChart_contDiffOn (H : Cover a) (x₀ : X) :
    ContDiffOn ℝ ∞ (JChart J x₀) (chartAt V x₀).target := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  let Jtb : TangentBundle 𝓘(ℝ, V) X → TangentBundle 𝓘(ℝ, V) X :=
    fun r => ⟨r.1, J.ac.endo r.1 r.2⟩
  have hJtb : ContMDiff 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent ∞ Jtb := J.smooth
  have hcoord : ∀ (y₀ : X) {p : V} (hp : p ∈ (chartAt V y₀).target),
      let q := (chartAt V y₀).symm p
      (tangentBundleCore 𝓘(ℝ, V) X).coordChange (achart V y₀) (achart V q) q =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V y₀).symm p ∧
      (tangentBundleCore 𝓘(ℝ, V) X).coordChange (achart V q) (achart V y₀) q =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V y₀) q := by
    intro y₀ p hp
    dsimp only
    set q := (chartAt V y₀).symm p
    have hq : q ∈ (chartAt V y₀).source := (chartAt V y₀).map_target hp
    have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V y₀).symm p :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := y₀)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt ((chartAt V y₀).open_target.mem_nhds hp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V y₀) q :=
      (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := y₀)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt ((chartAt V y₀).open_source.mem_nhds hq)
    constructor
    · have hfd : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) p (chartAt V y₀).symm)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V y₀).symm p) (extChartAt 𝓘(ℝ, V) p p) := by
        simpa [hasFDerivWithinAt_univ] using hd1.hasMFDerivAt.2
      have hfn : writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) p (chartAt V y₀).symm =
          ↑((chartAt V q).extend 𝓘(ℝ, V)) ∘ ↑((chartAt V y₀).extend 𝓘(ℝ, V)).symm := by
        ext u; simp [writtenInExtChartAt, extChartAt, q]
      have hpt0 : extChartAt 𝓘(ℝ, V) p p = p := by simp [extChartAt]
      rw [hfn, hpt0] at hfd
      have hxq : ((chartAt V y₀).extend 𝓘(ℝ, V)) q = p := by
        simpa [PartialHomeomorph.extend] using (chartAt V y₀).right_inv hp
      simp only [tangentBundleCore, achart, modelWithCornersSelf_coe, range_id,
        fderivWithin_univ]
      rw [hxq]
      exact hfd.fderiv
    · have hfd : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) q (chartAt V y₀))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V y₀) q) (extChartAt 𝓘(ℝ, V) q q) := by
        simpa [hasFDerivWithinAt_univ] using hd2.hasMFDerivAt.2
      have hfn : writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) q (chartAt V y₀) =
          ↑((chartAt V y₀).extend 𝓘(ℝ, V)) ∘ ↑((chartAt V q).extend 𝓘(ℝ, V)).symm := by
        ext u; simp [writtenInExtChartAt, extChartAt]
      rw [hfn] at hfd
      simp only [tangentBundleCore, achart, modelWithCornersSelf_coe, range_id,
        fderivWithin_univ]
      exact hfd.fderiv
  have hpt : ∀ w : V, ContDiffOn ℝ ∞ (fun p : V => JChart J x₀ p w) (chartAt V x₀).target := by
    intro w p₀ hp₀
    set q₀ := (chartAt V x₀).symm p₀
    have hq₀ : q₀ ∈ (chartAt V x₀).source := (chartAt V x₀).map_target hp₀
    let O : Set V := (chartAt V x₀).target ∩ (chartAt V x₀).symm ⁻¹' (chartAt V q₀).source
    have hO_open : IsOpen O :=
      (chartAt V x₀).continuousOn_symm.isOpen_inter_preimage
        (chartAt V x₀).open_target (chartAt V q₀).open_source
    have hp₀O : p₀ ∈ O := ⟨hp₀, mem_chart_source V q₀⟩
    let τ : V → V := fun p => chartAt V q₀ ((chartAt V x₀).symm p)
    have hτ : ContDiffOn ℝ ∞ τ O := contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V))).comp
        ((contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V))).mono Set.inter_subset_left)
        (fun _ hp => hp.2)
    let O' : Set V := (chartAt V q₀).target ∩ (chartAt V q₀).symm ⁻¹' (chartAt V x₀).source
    have hO'_open : IsOpen O' :=
      (chartAt V q₀).continuousOn_symm.isOpen_inter_preimage
        (chartAt V q₀).open_target (chartAt V x₀).open_source
    let τinv : V → V := fun p' => chartAt V x₀ ((chartAt V q₀).symm p')
    have hτinv : ContDiffOn ℝ ∞ τinv O' := contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V))).comp
        ((contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V))).mono Set.inter_subset_left)
        (fun _ hp' => hp'.2)
    have hτ_maps : MapsTo τ O O' := fun p hp =>
      ⟨(chartAt V q₀).map_source hp.2, by
        change (chartAt V q₀).symm (chartAt V q₀ ((chartAt V x₀).symm p)) ∈ (chartAt V x₀).source
        rw [(chartAt V q₀).left_inv hp.2]
        exact (chartAt V x₀).map_target hp.1⟩
    set r₀ : TangentBundle 𝓘(ℝ, V) X := ⟨q₀, fderiv ℝ τ p₀ w⟩
    have hJtb_at : ContDiffAt ℝ ∞
        (writtenInExtChartAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent r₀ Jtb)
        (extChartAt 𝓘(ℝ, V).tangent r₀ r₀) := by
      have h1 := (contMDiffAt_iff.mp (hJtb.contMDiffAt (x := r₀))).2
      simpa [contDiffWithinAt_univ, range_id] using h1
    have hpt_r₀ : extChartAt 𝓘(ℝ, V).tangent r₀ r₀ = (τ p₀, fderiv ℝ τ p₀ w) := by
      have hbase : (extChartAt 𝓘(ℝ, V).tangent r₀ r₀).1 = τ p₀ := by
        simp [extChartAt, TangentBundle.chartAt, FiberBundle.chartedSpace_chartAt, r₀, τ, q₀]
      have hfib : (extChartAt 𝓘(ℝ, V).tangent r₀ r₀).2 = fderiv ℝ τ p₀ w := by
        change (tangentBundleCore 𝓘(ℝ, V) X).coordChange (achart V q₀) (achart V q₀) q₀
          (fderiv ℝ τ p₀ w) = fderiv ℝ τ p₀ w
        rw [VectorBundleCore.coordChange_self]
        exact mem_chart_source V q₀
      exact Prod.ext hbase hfib
    rw [hpt_r₀] at hJtb_at
    let Wmap : V × V → V × V := writtenInExtChartAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent r₀ Jtb
    have hWmap : ContDiffAt ℝ ∞ Wmap (τ p₀, fderiv ℝ τ p₀ w) := hJtb_at
    let F : V → V := fun p =>
      fderiv ℝ τinv (τ p) ((Wmap (τ p, fderiv ℝ τ p w)).2)
    have hF_at : ContDiffAt ℝ ∞ F p₀ := by
      have hdτ : ContDiffAt ℝ ∞ (fun p => fderiv ℝ τ p w) p₀ :=
        ((hτ.fderiv_of_isOpen hO_open (by simp)).contDiffAt (hO_open.mem_nhds hp₀O)).clm_apply
          contDiffAt_const
      have hτ_at : ContDiffAt ℝ ∞ τ p₀ := hτ.contDiffAt (hO_open.mem_nhds hp₀O)
      have hpair : ContDiffAt ℝ ∞ (fun p => (τ p, fderiv ℝ τ p w)) p₀ := hτ_at.prod hdτ
      have hWcomp : ContDiffAt ℝ ∞ (fun p => Wmap (τ p, fderiv ℝ τ p w)) p₀ :=
        ContDiffAt.comp (g := Wmap) (f := fun p => (τ p, fderiv ℝ τ p w)) p₀ hWmap hpair
      have hinner : ContDiffAt ℝ ∞ (fun p => (Wmap (τ p, fderiv ℝ τ p w)).2) p₀ :=
        contDiffAt_snd.comp p₀ hWcomp
      have hdτinv : ContDiffAt ℝ ∞ (fun p => fderiv ℝ τinv (τ p)) p₀ :=
        ((hτinv.fderiv_of_isOpen hO'_open (by simp)).contDiffAt
          (hO'_open.mem_nhds (hτ_maps hp₀O))).comp p₀ hτ_at
      exact hdτinv.clm_apply hinner
    have heq : (fun p => JChart J x₀ p w) =ᶠ[𝓝 p₀] F := by
      refine Filter.eventually_of_mem (hO_open.mem_nhds hp₀O) fun p hp => ?_
      set q := (chartAt V x₀).symm p
      have hq_x₀ : q ∈ (chartAt V x₀).source := (chartAt V x₀).map_target hp.1
      have hq_q₀ : q ∈ (chartAt V q₀).source := hp.2
      have hp'_tgt : τ p ∈ (chartAt V q₀).target := (chartAt V q₀).map_source hq_q₀
      have hsymm_eq : (chartAt V q₀).symm (τ p) = q := (chartAt V q₀).left_inv hq_q₀
      have hdx₀_inv : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p :=
        (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt ((chartAt V x₀).open_target.mem_nhds hp.1)
      have hdq₀ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀) q :=
        (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := q₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt ((chartAt V q₀).open_source.mem_nhds hq_q₀)
      have hdq₀_inv : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀).symm (τ p) :=
        (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := q₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt ((chartAt V q₀).open_target.mem_nhds hp'_tgt)
      have hdx₀ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q :=
        (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := x₀)).mdifferentiableOn
          (mod_cast le_top) |>.mdifferentiableAt ((chartAt V x₀).open_source.mem_nhds hq_x₀)
      have hdτ_eq : fderiv ℝ τ p w =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀) q
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w) := by
        rw [← mfderiv_eq_fderiv]
        exact congrArg (fun L => L w) (mfderiv_comp p hdq₀ hdx₀_inv)
      have hdτinv_eq : fderiv ℝ τinv (τ p) =
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q).comp
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀).symm (τ p)) := by
        rw [← mfderiv_eq_fderiv]
        have hc := mfderiv_comp (τ p) (by simpa [hsymm_eq] using hdx₀) hdq₀_inv
        rw [hsymm_eq] at hc
        exact hc
      have hinv_q₀ : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀).symm (τ p)).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀) q) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) q) := by
        have hev : (↑(chartAt V q₀).symm ∘ ↑(chartAt V q₀)) =ᶠ[𝓝 q] id :=
          Filter.eventually_of_mem ((chartAt V q₀).open_source.mem_nhds hq_q₀) fun s hs =>
            (chartAt V q₀).left_inv hs
        have hc := mfderiv_comp q (by simpa [τ, q] using hdq₀_inv) hdq₀
        change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (↑(chartAt V q₀).symm ∘ ↑(chartAt V q₀)) q =
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀).symm (τ p)).comp
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀) q) at hc
        rw [hev.mfderiv_eq, mfderiv_id] at hc
        exact hc.symm
      have hcc := hcoord q₀ hp'_tgt
      rw [hsymm_eq] at hcc
      have hcsymm_eval : (extChartAt 𝓘(ℝ, V).tangent r₀).symm (τ p, fderiv ℝ τ p w) =
          ⟨q, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w⟩ := by
        have hstep : (extChartAt 𝓘(ℝ, V).tangent r₀).symm (τ p, fderiv ℝ τ p w) =
            ⟨q, (tangentBundleCore 𝓘(ℝ, V) X).coordChange (achart V q₀) (achart V q) q
              (fderiv ℝ τ p w)⟩ := by
          change ((tangentBundleCore 𝓘(ℝ, V) X).toFiberBundleCore.localTriv
            (achart V q₀)).toPartialHomeomorph.symm
            ((chartAt V q₀).symm (τ p), fderiv ℝ τ p w) = _
          rw [hsymm_eq]
          rfl
        rw [hstep, hcc.1, hdτ_eq]
        have h3 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀).symm (τ p))
            ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀) q)
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w)) =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w :=
          congrArg (fun L => L (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w)) hinv_q₀
        exact congrArg (Bundle.TotalSpace.mk q) h3
      have hwrit : (Wmap (τ p, fderiv ℝ τ p w)).2 =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀) q
            (J.ac.endo q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w)) := by
        dsimp only [Wmap, writtenInExtChartAt, Function.comp_apply]
        rw [hcsymm_eval]
        have h2 : (extChartAt 𝓘(ℝ, V).tangent (Jtb r₀)
            (Jtb ⟨q, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w⟩)).2 =
            (tangentBundleCore 𝓘(ℝ, V) X).coordChange (achart V q) (achart V q₀) q
              (J.ac.endo q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w)) := rfl
        rw [h2, hcc.2]
        rfl
      dsimp only [F]
      rw [hwrit, hdτinv_eq]
      have h3 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀).symm (τ p))
          ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀) q)
            (J.ac.endo q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w))) =
          J.ac.endo q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w) :=
        congrArg (fun L => L (J.ac.endo q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w))) hinv_q₀
      change JChart J x₀ p w =
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) q)
          ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀).symm (τ p))
            ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V q₀) q)
              (J.ac.endo q (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm p w))))
      rw [h3]
      rfl
    exact (hF_at.congr_of_eventuallyEq heq).contDiffWithinAt
  have hsum : (JChart J x₀) = fun p => ∑ k : Fin H.dim,
      ((ContinuousLinearMap.proj (R := ℝ) k).comp H.frame.toContinuousLinearMap).smulRight
        (JChart J x₀ p (H.frame.symm (Pi.single k (1 : ℝ)))) := by
    funext p; ext u
    have hu : u = ∑ k : Fin H.dim, H.frame u k • H.frame.symm (Pi.single k (1 : ℝ)) := by
      have h1 : H.frame u =
          ∑ k : Fin H.dim, H.frame u k • (Pi.single k (1 : ℝ) : Fin H.dim → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      calc u = H.frame.symm (H.frame u) := (H.frame.symm_apply_apply u).symm
        _ = H.frame.symm (∑ k : Fin H.dim,
              H.frame u k • (Pi.single k (1 : ℝ) : Fin H.dim → ℝ)) := by
            conv_lhs => rw [h1]
        _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
    conv_lhs => rw [hu]
    simp [map_sum, map_smul]
  rw [hsum]
  refine ContDiffOn.sum fun k _ => ?_
  let L_k : V →L[ℝ] (V →L[ℝ] V) :=
    ContinuousLinearMap.smulRightL ℝ V V
      ((ContinuousLinearMap.proj (R := ℝ) k).comp H.frame.toContinuousLinearMap)
  exact L_k.contDiff.comp_contDiffOn (hpt (H.frame.symm (Pi.single k (1 : ℝ))))

/-- Matrix of `JChart J (H.center i) (baseChartMap H i y)` in the frame `H.frame`. -/
def JMat (H : Cover a) (i : Fin H.count) (y : PlaneCoord) : Matrix (Fin H.dim) (Fin H.dim) ℝ :=
  fun j k => H.frame (JChart J (H.center i) (baseChartMap H i y)
    (H.frame.symm (Pi.single k (1 : ℝ)))) j

theorem JMat_sq (H : Cover a) (i : Fin H.count) {y : PlaneCoord} (hy : y ∈ chartDomain H i) :
    JMat H i y * JMat H i y = -1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, JMat]
  have h1 : ∀ v : V, ∑ m : Fin H.dim,
      H.frame (JChart J (H.center i) (baseChartMap H i y)
        (H.frame.symm (Pi.single m (1 : ℝ)))) j * H.frame v m =
      H.frame (JChart J (H.center i) (baseChartMap H i y) v) j := by
    intro v
    have hv : v = ∑ m : Fin H.dim, H.frame v m • H.frame.symm (Pi.single m (1 : ℝ)) := by
      have hfv : H.frame v =
          ∑ m : Fin H.dim, H.frame v m • (Pi.single m (1 : ℝ) : Fin H.dim → ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      calc v = H.frame.symm (H.frame v) := (H.frame.symm_apply_apply v).symm
        _ = H.frame.symm (∑ m : Fin H.dim,
              H.frame v m • (Pi.single m (1 : ℝ) : Fin H.dim → ℝ)) := by
            conv_lhs => rw [hfv]
        _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
    conv_rhs => rw [hv]
    simp [map_sum, map_smul, Finset.sum_apply, mul_comm]
  rw [h1, JChart_sq J (H.center i) (baseChartMap_mapsTo H i hy), map_neg, Pi.neg_apply,
    H.frame.apply_symm_apply, Pi.single_apply]

/-- The linearized `∂̄` operator on `chartDomain H i` in the real frame `H.frame`. -/
def dbarOp (H : Cover a) (i : Fin H.count) : ChartFirstOrder (Fin H.dim) where
  A y d :=
    if d = 0 then (1 / 2 : ℝ) • (1 + jCoord H i y 0 • JMat H i y)
    else (1 / 2 : ℝ) • (jCoord H i y 1 • JMat H i y)
  B y j k :=
    (1 / 2 : ℝ) * H.frame
      ((fderiv ℝ (JChart J (H.center i)) (baseChartMap H i y)
        (H.frame.symm (Pi.single k (1 : ℝ))))
        (fderiv ℝ (baseChartMap H i) y (jCoord H i y))) j

/-- `dbarOp H i` is smooth and elliptic on `chartDomain H i`. -/
theorem dbarOp_smoothEllipticOn (H : Cover a) (i : Fin H.count) :
    (dbarOp H i).SmoothEllipticOn (chartDomain H i) := by
  have hU₀ : ContDiffOn ℝ ∞ (baseChartMap H i) (chartDomain H i) :=
    baseChartMap_contDiffOn H i
  have hmaps : MapsTo (baseChartMap H i) (chartDomain H i) (chartAt V (H.center i)).target :=
    baseChartMap_mapsTo H i
  have hjc : ContDiffOn ℝ ∞ (jCoord H i) (chartDomain H i) :=
    (jCoord_contDiffOn H i).mono Set.inter_subset_left
  have hj0 : ContDiffOn ℝ ∞ (fun y => jCoord H i y 0) (chartDomain H i) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp_contDiffOn hjc
  have hj1 : ContDiffOn ℝ ∞ (fun y => jCoord H i y 1) (chartDomain H i) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp_contDiffOn hjc
  have hJ : ContDiffOn ℝ ∞ (JChart J (H.center i)) (chartAt V (H.center i)).target :=
    JChart_contDiffOn H (H.center i)
  have hJmat : ∀ j k, ContDiffOn ℝ ∞ (fun y => JMat H i y j k) (chartDomain H i) := by
    intro j k
    have hcomp := (hJ.comp hU₀ hmaps).clm_apply
      (contDiffOn_const (c := H.frame.symm (Pi.single k (1 : ℝ))))
    exact ((ContinuousLinearMap.proj (R := ℝ) j).comp H.frame.toContinuousLinearMap).contDiff.comp_contDiffOn hcomp
  refine ⟨?_, ?_, ?_⟩
  · intro d j k
    fin_cases d
    · have hA : ContDiffOn ℝ ∞ (fun y => (dbarOp H i).A y 0 j k) (chartDomain H i) := by
        simp only [dbarOp, ite_true, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        exact contDiffOn_const.mul (contDiffOn_const.add (hj0.mul (hJmat j k)))
      intro m; exact hA.of_le (mod_cast le_top)
    · have hA : ContDiffOn ℝ ∞ (fun y => (dbarOp H i).A y 1 j k) (chartDomain H i) := by
        simp only [dbarOp, show (1 : Fin 2) ≠ 0 by decide, ite_false, Matrix.smul_apply, smul_eq_mul]
        exact contDiffOn_const.mul (hj1.mul (hJmat j k))
      intro m; exact hA.of_le (mod_cast le_top)
  · intro j k
    have hdJ : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (JChart J (H.center i)) (baseChartMap H i y))
        (chartDomain H i) :=
      (hJ.fderiv_of_isOpen (chartAt V (H.center i)).open_target (by simp)).comp hU₀ hmaps
    have hdU : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (baseChartMap H i) y (jCoord H i y))
        (chartDomain H i) :=
      (hU₀.fderiv_of_isOpen (isOpen_chartDomain H i) (by simp)).clm_apply hjc
    have hB : ContDiffOn ℝ ∞ (fun y => (dbarOp H i).B y j k) (chartDomain H i) := by
      have hvec := (hdJ.clm_apply (contDiffOn_const (c := H.frame.symm (Pi.single k (1 : ℝ))))).clm_apply hdU
      have hsc := ((ContinuousLinearMap.proj (R := ℝ) j).comp H.frame.toContinuousLinearMap).contDiff.comp_contDiffOn hvec
      exact contDiffOn_const.mul hsc
    intro m; exact hB.of_le (mod_cast le_top)
  · intro y hy ξ hξ
    set α := ξ 0
    set β := ξ 0 * jCoord H i y 0 + ξ 1 * jCoord H i y 1
    have hsq : JMat H i y * JMat H i y = -1 := JMat_sq H i hy
    have hsym : (dbarOp H i).symbol y ξ = (1 / 2 : ℝ) • (α • (1 : Matrix (Fin H.dim) (Fin H.dim) ℝ) + β • JMat H i y) := by
      ext j k
      simp only [ChartFirstOrder.symbol, Fin.sum_univ_two, dbarOp, ite_true,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, α, β]
      ring
    have hab_ne : α ^ 2 + β ^ 2 ≠ 0 := by
      intro h0
      have hα0 : α = 0 := by nlinarith
      have hβ0 : β = 0 := by nlinarith
      have hξ0 : ξ 0 = 0 := hα0
      have hξ1 : ξ 1 * jCoord H i y 1 = 0 := by
        simpa [β, hξ0] using hβ0
      have hξ1' : ξ 1 = 0 := (mul_eq_zero.mp hξ1).resolve_right (jCoord_one_ne_zero H i hy.1)
      apply hξ
      ext d; fin_cases d <;> assumption
    let invM : Matrix (Fin H.dim) (Fin H.dim) ℝ :=
      (2 / (α ^ 2 + β ^ 2)) • (α • (1 : Matrix (Fin H.dim) (Fin H.dim) ℝ) - β • JMat H i y)
    have hprod_lr : (α • (1 : Matrix (Fin H.dim) (Fin H.dim) ℝ) - β • JMat H i y) *
        (α • (1 : Matrix (Fin H.dim) (Fin H.dim) ℝ) + β • JMat H i y) =
        (α ^ 2 + β ^ 2) • (1 : Matrix (Fin H.dim) (Fin H.dim) ℝ) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul, hsq]
      ext j k
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring
    have hprod_rl : (α • (1 : Matrix (Fin H.dim) (Fin H.dim) ℝ) + β • JMat H i y) *
        (α • (1 : Matrix (Fin H.dim) (Fin H.dim) ℝ) - β • JMat H i y) =
        (α ^ 2 + β ^ 2) • (1 : Matrix (Fin H.dim) (Fin H.dim) ℝ) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul, hsq]
      ext j k
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring
    have hmul_lr : invM * (dbarOp H i).symbol y ξ = 1 := by
      rw [hsym]
      simp only [invM, Matrix.smul_mul, Matrix.mul_smul, hprod_lr, smul_smul]
      have hc : 1 / 2 * (2 / (α ^ 2 + β ^ 2) * (α ^ 2 + β ^ 2)) = 1 := by field_simp [hab_ne]
      rw [hc, one_smul]
    have hmul_rl : (dbarOp H i).symbol y ξ * invM = 1 := by
      rw [hsym]
      simp only [invM, Matrix.smul_mul, Matrix.mul_smul, hprod_rl, smul_smul]
      have hc : 2 / (α ^ 2 + β ^ 2) * (1 / 2 * (α ^ 2 + β ^ 2)) = 1 := by field_simp [hab_ne]
      rw [hc, one_smul]
    refine ⟨fun u₁ u₂ h => ?_, fun w => ⟨invM.mulVec w, ?_⟩⟩
    · calc u₁ = (1 : Matrix (Fin H.dim) (Fin H.dim) ℝ).mulVec u₁ := (Matrix.one_mulVec u₁).symm
        _ = (invM * (dbarOp H i).symbol y ξ).mulVec u₁ := by rw [hmul_lr]
        _ = invM.mulVec (((dbarOp H i).symbol y ξ).mulVec u₁) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = invM.mulVec (((dbarOp H i).symbol y ξ).mulVec u₂) := by rw [h]
        _ = (invM * (dbarOp H i).symbol y ξ).mulVec u₂ := Matrix.mulVec_mulVec _ _ _
        _ = u₂ := by rw [hmul_lr, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, hmul_rl, Matrix.one_mulVec]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
