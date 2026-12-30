import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation.HamFamilies
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation.TameBall
import ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
import ImplicitAtlas.Impl.Full.GW.TamePath.Smooth

/-!
# Continuation almost-complex families `J•(M)` and product families `JH•(M)`

Proves for any closed symplectic manifold `M`:
1. Parametric chart-representation smoothness equivalences for smooth families of tangent bundle
   endomorphisms (`contDiffOn_chartRep_param` and `contMDiff_of_chartRep_param`).
2. Closure of `IsJFamily M` under `pullback f` (`FamiliesClosed` almost-complex half).
3. `J•(M)` is a contractible Kan complex via the global smooth diffeomorphism
   `TameBall.tameToAnti` / `TameBall.antiToTame` to the vector space of `J₀`-antilinear
   endomorphisms and `SimplexExt.sphereExt` / `SimplexExt.edgeExt`.
4. `JH•(M) = J•(M) × H•(M)` is a contractible Kan complex (`FamiliesAreContractibleKan`).
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology BigOperators
open Set Filter
open ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep (chartD chartRep contDiffOn_chartRep)
open ImplicitAtlas.Impl.Full.GW.TamePath.Smooth (tameJ_ext)

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

private lemma t2Space_of_normed {E : Type} [NormedAddCommGroup E] : T2Space E :=
  ⟨fun {x y} hxy => by
    have hd : 0 < dist x y := dist_pos.mpr hxy
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd),
      Metric.mem_ball_self (half_pos hd), Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    have h1 := dist_triangle x z y
    rw [dist_comm x z] at h1
    rw [Metric.mem_ball] at hzx hzy
    linarith⟩

private def finCLM {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) : E →L[ℝ] F :=
  haveI : T2Space E := t2Space_of_normed
  LinearMap.toContinuousLinearMap f

private lemma clm_smul_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (A B : E →L[ℝ] E) : (c • A) * B = c • (A * B) := by
  ext v; rfl

private lemma clm_mul_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (A B : E →L[ℝ] E) : A * (c • B) = c • (A * B) := by
  ext v; simp

section ChartParam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [FiniteDimensional ℝ E] in
private lemma trivializationAt_snd_eq_chartD' (x₀ x : X) (hx : x ∈ (chartAt E x₀).source) (c : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
      (⟨x, c⟩ : TangentBundle 𝓘(ℝ, E) X)).2 = chartD x₀ x c := by
  have h1 := TangentBundle.trivializationAt_continuousLinearMapAt
    (I := 𝓘(ℝ, E)) (b₀ := x₀) (b := x) hx
  have h2 : chartD x₀ x = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x
      (extChartAt 𝓘(ℝ, E) x₀)) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) :=
    (mdifferentiableAt_extChartAt hx).mfderiv
  rw [h2, TangentBundle.trivializationAt_apply]
  congr 1

omit [FiniteDimensional ℝ E] in
/-- Existence of the chart transition linear equivalence `T` (`Dψ y` and `chartD x₀ (ψ y)`) on
`(extChartAt 𝓘(ℝ, E) x₀).target`. -/
theorem exists_chart_equiv (x₀ : X) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ∃ T : E ≃L[ℝ] E,
      (T : E →L[ℝ] E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y ∧
      (T.symm : E →L[ℝ] E) = chartD x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y) := by
  let φ := extChartAt 𝓘(ℝ, E) x₀
  let Dψ : E → (E →L[ℝ] E) := fun z => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm z
  have h1 : (chartD x₀ (φ.symm y)).comp (Dψ y) = ContinuousLinearMap.id ℝ E := by
    have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
      (I := 𝓘(ℝ, E)) (x := x₀) hy
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
    exact h
  have h2 : (Dψ y).comp (chartD x₀ (φ.symm y)) = ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt
      (I := 𝓘(ℝ, E)) (x := x₀) hy
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
    exact h
  exact ⟨ContinuousLinearEquiv.equivOfInverse (Dψ y) (chartD x₀ (φ.symm y))
    (fun v => DFunLike.congr_fun h1 v) (fun v => DFunLike.congr_fun h2 v), rfl, rfl⟩

/-- Local coordinate representation of `M.symp.omega` as a `C^∞` family of continuous bilinear
forms `E →L[ℝ] E →L[ℝ] ℝ` on `(extChartAt 𝓘(ℝ, E) x₀).target`. -/
def chartOmega (M : GW.ClosedSymplectic E X) (x₀ : X) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  finCLM
    { toFun := fun u => finCLM
        { toFun := fun v => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ y u v
          map_add' := fun v₁ v₂ => by
            unfold AN.chartTwoForm
            simp only [map_add]
          map_smul' := fun c v => by
            unfold AN.chartTwoForm
            simp only [map_smul, smul_eq_mul, RingHom.id_apply] }
      map_add' := fun u₁ u₂ => by
        ext v
        unfold AN.chartTwoForm finCLM
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.add_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c u => by
        ext v
        unfold AN.chartTwoForm finCLM
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply] }

theorem chartOmega_apply (M : GW.ClosedSymplectic E X) (x₀ : X) (y u v : E) :
    chartOmega M x₀ y u v = AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ y u v := rfl

theorem chartOmega_eq_pullback (M : GW.ClosedSymplectic E X) (x₀ : X) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (u v : E) :
    chartOmega M x₀ y u v =
      M.symp.omega ((extChartAt 𝓘(ℝ, E) x₀).symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v) := by
  rw [chartOmega_apply]
  unfold AN.chartTwoForm
  have hmd : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (extChartAt 𝓘(ℝ, E) x₀).target y =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y := by
    rw [mfderivWithin_eq_mfderiv ((isOpen_extChartAt_target x₀).uniqueMDiffOn y hy)]
    exact ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp)
  dsimp only
  rw [hmd]

theorem contDiffOn_chartOmega (M : GW.ClosedSymplectic E X) (x₀ : X) :
    ContDiffOn ℝ ∞ (chartOmega M x₀) (extChartAt 𝓘(ℝ, E) x₀).target := by
  let b := Module.finBasis ℝ E
  let n := Module.finrank ℝ E
  let coord : Fin n → (E →L[ℝ] ℝ) := fun i =>
    finCLM (b.coord i)
  have hfun : chartOmega M x₀ = fun y =>
      ∑ i : Fin n, ∑ j : Fin n,
        (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ y (b i) (b j)) •
          ((ContinuousLinearMap.smulRight (coord i) (coord j))) := by
    funext y
    ext u v
    rw [chartOmega_apply]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, coord, finCLM,
      LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
    have hu : u = ∑ i : Fin n, b.repr u i • b i := (b.sum_repr u).symm
    have hv : v = ∑ j : Fin n, b.repr v j • b j := (b.sum_repr v).symm
    conv_lhs => rw [hu, hv]
    unfold AN.chartTwoForm
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfun]
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  exact (M.symp.smooth x₀ (b i) (b j)).smul contDiffOn_const

/-- Parametric version of `contDiffOn_chartRep`: if `P : D → End(TX)` is jointly `C^∞` on
`D × TX`, then `(p, y) ↦ chartRep (P p) x₀ y` is `C^∞` on `univ ×ˢ (extChartAt x₀).target`. -/
theorem contDiffOn_chartRep_param {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (P : D → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hP : ContMDiff (𝓘(ℝ, D).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun q : D × TangentBundle 𝓘(ℝ, E) X =>
        (⟨q.2.1, P q.1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)))
    (x₀ : X) :
    ContDiffOn ℝ ∞ (fun q : D × E => chartRep (P q.1) x₀ q.2)
      ((Set.univ : Set D) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set U := φ.target with hU
  have hUo : IsOpen U := isOpen_extChartAt_target x₀
  let Dψ : E → (E →L[ℝ] E) := fun y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y
  let F : (D × E) × E → E := fun q => chartRep (P q.1.1) x₀ q.1.2 q.2
  have hF : ContDiffOn ℝ ∞ F (((Set.univ : Set D) ×ˢ U) ×ˢ (Set.univ : Set E)) := by
    intro q₀ hq₀
    rcases q₀ with ⟨⟨d₀, y₀⟩, c₀⟩
    have hy₀ : y₀ ∈ U := hq₀.1.2
    set x₁ := φ.symm y₀
    set φ₁ := extChartAt 𝓘(ℝ, E) x₁ with hφ₁
    have hx₁_src : x₁ ∈ φ.source := φ.map_target hy₀
    set V := U ∩ φ.symm ⁻¹' φ₁.source
    have hVo : IsOpen V :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).continuousOn.isOpen_inter_preimage
        hUo (isOpen_extChartAt_source x₁)
    have hy₀V : y₀ ∈ V := ⟨hy₀, mem_extChartAt_source x₁⟩
    let g : (D × E) × E → D × TangentBundle 𝓘(ℝ, E) X :=
      fun q => (q.1.1, ⟨φ.symm q.1.2, Dψ q.1.2 q.2⟩)
    have hψ_cmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm y₀ :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt (hUo.mem_nhds hy₀)
    have htrans : ContDiffOn ℝ ∞ (φ₁ ∘ φ.symm) V := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₁)).comp
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).mono inter_subset_left)
        (fun _ hy => by simpa [hφ₁, extChartAt_source] using hy.2)
    have hg_snd : ContMDiffAt 𝓘(ℝ, (D × E) × E) 𝓘(ℝ, E).tangent ∞
        (fun q : (D × E) × E => (g q).2) ((d₀, y₀), c₀) := by
      refine (Bundle.contMDiffAt_totalSpace (F := E) (E := TangentSpace 𝓘(ℝ, E))
        (fun q : (D × E) × E => (g q).2) ((d₀, y₀), c₀)).mpr ⟨?_, ?_⟩
      · change ContMDiffAt 𝓘(ℝ, (D × E) × E) 𝓘(ℝ, E) ∞ (φ.symm ∘ (Prod.snd ∘ Prod.fst)) ((d₀, y₀), c₀)
        exact hψ_cmd.comp ((d₀, y₀), c₀) (contDiffAt_snd.comp ((d₀, y₀), c₀) contDiffAt_fst).contMDiffAt
      · change ContMDiffAt 𝓘(ℝ, (D × E) × E) 𝓘(ℝ, E) ∞
          (fun q : (D × E) × E => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (g q).2).2)
          ((d₀, y₀), c₀)
        have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (φ₁ ∘ φ.symm)) V :=
          htrans.fderiv_of_isOpen hVo (by simp)
        have hmodel : ContMDiffAt 𝓘(ℝ, (D × E) × E) 𝓘(ℝ, E) ∞
            (fun q : (D × E) × E => fderiv ℝ (φ₁ ∘ φ.symm) q.1.2 q.2) ((d₀, y₀), c₀) :=
          (((hfd.contDiffAt (hVo.mem_nhds hy₀V)).comp ((d₀, y₀), c₀)
            (contDiffAt_snd.comp ((d₀, y₀), c₀) contDiffAt_fst)).clm_apply contDiffAt_snd).contMDiffAt
        refine hmodel.congr_of_eventuallyEq ?_
        have hnhds : (((Set.univ : Set D) ×ˢ V) ×ˢ (Set.univ : Set E)) ∈ 𝓝 ((d₀, y₀), c₀) :=
          ((isOpen_univ.prod hVo).prod isOpen_univ).mem_nhds ⟨⟨mem_univ _, hy₀V⟩, mem_univ _⟩
        filter_upwards [hnhds] with q hq
        have hpU : q.1.2 ∈ U := hq.1.2.1
        have hp1 : φ.symm q.1.2 ∈ φ₁.source := hq.1.2.2
        have hp1' : φ.symm q.1.2 ∈ (chartAt E x₁).source := by
          rwa [hφ₁, extChartAt_source] at hp1
        have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm q.1.2 :=
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
            (hUo.mem_nhds hpU)).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ (φ.symm q.1.2) :=
          mdifferentiableAt_extChartAt hp1'
        rw [trivializationAt_snd_eq_chartD' x₁ (φ.symm q.1.2) hp1']
        change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ (φ.symm q.1.2)) (Dψ q.1.2 q.2) =
          fderiv ℝ (φ₁ ∘ φ.symm) q.1.2 q.2
        rw [← mfderiv_eq_fderiv, mfderiv_comp q.1.2 h2 h1]
        rfl
    have hg : ContMDiffAt 𝓘(ℝ, (D × E) × E) (𝓘(ℝ, D).prod 𝓘(ℝ, E).tangent) ∞ g ((d₀, y₀), c₀) :=
      ((contDiffAt_fst.comp ((d₀, y₀), c₀) contDiffAt_fst).contMDiffAt).prod_mk hg_snd
    let Φ : D × TangentBundle 𝓘(ℝ, E) X → TangentBundle 𝓘(ℝ, E) X :=
      fun q => ⟨q.2.1, P q.1 q.2.1 q.2.2⟩
    have hΦg : ContMDiffAt 𝓘(ℝ, (D × E) × E) 𝓘(ℝ, E).tangent ∞ (Φ ∘ g) ((d₀, y₀), c₀) :=
      (hP (g ((d₀, y₀), c₀))).comp ((d₀, y₀), c₀) hg
    have hΦg_snd : ContMDiffAt 𝓘(ℝ, (D × E) × E) 𝓘(ℝ, E) ∞
        (fun q : (D × E) × E => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (Φ (g q))).2)
        ((d₀, y₀), c₀) :=
      ((Bundle.contMDiffAt_totalSpace (Φ ∘ g) ((d₀, y₀), c₀)).mp hΦg).2
    set W := φ₁.target ∩ φ₁.symm ⁻¹' φ.source
    have hWo : IsOpen W :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).continuousOn.isOpen_inter_preimage
        (isOpen_extChartAt_target x₁) (isOpen_extChartAt_source x₀)
    have hφ₁x₁_W : φ₁ x₁ ∈ W :=
      ⟨mem_extChartAt_target x₁, by
        simp only [mem_preimage, φ₁.left_inv (mem_extChartAt_source x₁)]
        exact hx₁_src⟩
    have htrans_back : ContDiffOn ℝ ∞ (φ ∘ φ₁.symm) W := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).comp
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).mono inter_subset_left)
        (fun _ hz => by simpa [hφ, extChartAt_source] using hz.2)
    have hfd_back : ContDiffOn ℝ ∞ (fderiv ℝ (φ ∘ φ₁.symm)) W :=
      htrans_back.fderiv_of_isOpen hWo (by simp)
    have htr_comp : ∀ (f : E → E), ContDiffAt ℝ ∞ f y₀ →
        ContDiffAt ℝ ∞ (fun q : (D × E) × E => f q.1.2) ((d₀, y₀), c₀) :=
      fun f hf => hf.comp ((d₀, y₀), c₀) (contDiffAt_snd.comp ((d₀, y₀), c₀) contDiffAt_fst)
    have htrans_q : ContDiffAt ℝ ∞ (fun q : (D × E) × E => (φ₁ ∘ φ.symm) q.1.2) ((d₀, y₀), c₀) :=
      htr_comp (φ₁ ∘ φ.symm) (htrans.contDiffAt (hVo.mem_nhds hy₀V))
    have hDchange : ContDiffAt ℝ ∞
        (fun q : (D × E) × E => fderiv ℝ (φ ∘ φ₁.symm) ((φ₁ ∘ φ.symm) q.1.2)) ((d₀, y₀), c₀) :=
      (hfd_back.contDiffAt (hWo.mem_nhds hφ₁x₁_W)).comp ((d₀, y₀), c₀) htrans_q
    have hF_cmd : ContMDiffAt 𝓘(ℝ, (D × E) × E) 𝓘(ℝ, E) ∞ F ((d₀, y₀), c₀) := by
      refine (hDchange.contMDiffAt.clm_apply hΦg_snd).congr_of_eventuallyEq ?_
      have hnhds : (((Set.univ : Set D) ×ˢ V) ×ˢ (Set.univ : Set E)) ∈ 𝓝 ((d₀, y₀), c₀) :=
        ((isOpen_univ.prod hVo).prod isOpen_univ).mem_nhds ⟨⟨mem_univ _, hy₀V⟩, mem_univ _⟩
      filter_upwards [hnhds] with q hq
      have hpU : q.1.2 ∈ U := hq.1.2.1
      have hp1 : φ.symm q.1.2 ∈ φ₁.source := hq.1.2.2
      have hp1' : φ.symm q.1.2 ∈ (chartAt E x₁).source := by
        rwa [hφ₁, extChartAt_source] at hp1
      have hp0 : φ.symm q.1.2 ∈ φ.source := φ.map_target hpU
      have hp0' : φ.symm q.1.2 ∈ (chartAt E x₀).source := by
        rwa [hφ, extChartAt_source] at hp0
      set x := φ.symm q.1.2
      set w : E := show E from P q.1.1 x (Dψ q.1.2 q.2)
      change chartD x₀ x w = fderiv ℝ (φ ∘ φ₁.symm) (φ₁ x)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) X)).2)
      rw [trivializationAt_snd_eq_chartD' x₁ x hp1']
      have hφ₁_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ x := mdifferentiableAt_extChartAt hp1'
      have hφ₁s_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.symm (φ₁ x) :=
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).contMDiffAt
          ((isOpen_extChartAt_target x₁).mem_nhds (φ₁.map_source hp1))).mdifferentiableAt (by simp)
      have hφ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := mdifferentiableAt_extChartAt hp0'
      have hφ_diff' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ₁.symm (φ₁ x)) := by
        rwa [φ₁.left_inv hp1]
      have hev : ((φ ∘ φ₁.symm) ∘ φ₁) =ᶠ[𝓝 x] φ := by
        filter_upwards [(isOpen_extChartAt_source x₁).mem_nhds hp1] with z hz
        simp only [Function.comp_apply, φ₁.left_inv hz]
      have hchain : fderiv ℝ (φ ∘ φ₁.symm) (φ₁ x) (chartD x₁ x w) = chartD x₀ x w := by
        rw [← mfderiv_eq_fderiv]
        change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ₁.symm) (φ₁ x))
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ x : E →L[ℝ] E) w) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x w
        have hcomp_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ₁.symm) (φ₁ x) :=
          hφ_diff'.comp (φ₁ x) hφ₁s_diff
        have h1 := mfderiv_comp x hcomp_diff hφ₁_diff
        have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((φ ∘ φ₁.symm) ∘ φ₁) x =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := hev.mfderiv_eq
        have h3 := DFunLike.congr_fun (h1.symm.trans h2) w
        simpa [ContinuousLinearMap.comp_apply] using h3
      exact hchain.symm
    exact (contMDiffAt_iff_contDiffAt.mp hF_cmd).contDiffWithinAt
  have hFd : ContDiffOn ℝ ∞ (fderiv ℝ F) (((Set.univ : Set D) ×ˢ U) ×ˢ (Set.univ : Set E)) :=
    hF.fderiv_of_isOpen ((isOpen_univ.prod hUo).prod isOpen_univ) (by simp)
  have hFd0 : ContDiffOn ℝ ∞ (fun q : D × E => fderiv ℝ F (q, (0 : E))) ((Set.univ : Set D) ×ˢ U) :=
    hFd.comp (contDiffOn_id.prod contDiffOn_const) (fun q hq => ⟨hq, mem_univ 0⟩)
  have hcomp_cd : ContDiffOn ℝ ∞
      (fun q : D × E => (fderiv ℝ F (q, (0 : E))).comp (ContinuousLinearMap.inr ℝ (D × E) E))
      ((Set.univ : Set D) ×ˢ U) :=
    ((ContinuousLinearMap.compL ℝ E ((D × E) × E) E).flip
      (ContinuousLinearMap.inr ℝ (D × E) E)).contDiff.comp_contDiffOn hFd0
  refine hcomp_cd.congr fun q hq => ?_
  have hF_diff : DifferentiableAt ℝ F (q, (0 : E)) :=
    (hF.contDiffAt (((isOpen_univ.prod hUo).prod isOpen_univ).mem_nhds ⟨hq, mem_univ 0⟩)).differentiableAt
      (by simp)
  have hinr : HasFDerivAt (fun c : E => (q, c)) (ContinuousLinearMap.inr ℝ (D × E) E) 0 := by
    simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const q (0 : E)).prod (hasFDerivAt_id (0 : E))
  have h1 : HasFDerivAt (fun c : E => F (q, c))
      ((fderiv ℝ F (q, (0 : E))).comp (ContinuousLinearMap.inr ℝ (D × E) E)) 0 :=
    hF_diff.hasFDerivAt.comp 0 hinr
  have h2 : HasFDerivAt (fun c : E => F (q, c)) (chartRep (P q.1) x₀ q.2) 0 :=
    (chartRep (P q.1) x₀ q.2).hasFDerivAt
  exact h2.unique h1

/-- Converse: if `(p, y) ↦ chartRep (P p) x₀ y` is `C^∞` on `univ ×ˢ (extChartAt x₀).target` for
every `x₀ : X`, then `P` is jointly `C^∞` on `D × TX`. -/
theorem contMDiff_of_chartRep_param {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (P : D → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hrep : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun q : D × E => chartRep (P q.1) x₀ q.2)
      ((Set.univ : Set D) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) :
    ContMDiff (𝓘(ℝ, D).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun q : D × TangentBundle 𝓘(ℝ, E) X =>
        (⟨q.2.1, P q.1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
  intro p
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, p.2.1 = x₀ := ⟨_, rfl⟩
  let φ := extChartAt 𝓘(ℝ, E) x₀
  have hG : ContDiffOn ℝ ∞ (fun q : (D × E) × E => chartRep (P q.1.1) x₀ q.1.2 q.2)
      (((Set.univ : Set D) ×ˢ φ.target) ×ˢ (Set.univ : Set E)) :=
    ((hrep x₀).comp contDiffOn_fst (fun _ hq => hq.1)).clm_apply contDiffOn_snd
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨?_, ?_⟩
  · change ContMDiffAt (𝓘(ℝ, D).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (Bundle.TotalSpace.proj ∘ Prod.snd) p
    exact (Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, E))).comp p contMDiffAt_snd
  change ContMDiffAt (𝓘(ℝ, D).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
    (fun q : D × TangentBundle 𝓘(ℝ, E) X =>
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.2.1
        (⟨q.2.1, P q.1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)).2) p
  rw [hx₀]
  have hw : ContMDiffAt (𝓘(ℝ, D).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun q : D × TangentBundle 𝓘(ℝ, E) X =>
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ q.2).2) p := by
    have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
        (id : TangentBundle 𝓘(ℝ, E) X → TangentBundle 𝓘(ℝ, E) X) p.2 := contMDiffAt_id
    rw [Bundle.contMDiffAt_totalSpace] at h1
    have h2 := h1.2
    change ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X =>
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.2.1 v).2) p.2 at h2
    rw [hx₀] at h2
    exact h2.comp p contMDiffAt_snd
  have hy : ContMDiffAt (𝓘(ℝ, D).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun q : D × TangentBundle 𝓘(ℝ, E) X => φ q.2.1) p := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ p.2.1 := by
      rw [hx₀]
      exact contMDiffAt_extChartAt
    exact h1.comp p ((Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, E))).comp p contMDiffAt_snd)
  have hinner : ContMDiffAt (𝓘(ℝ, D).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, (D × E) × E) ∞
      (fun q : D × TangentBundle 𝓘(ℝ, E) X =>
        ((q.1, φ q.2.1), (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ q.2).2)) p :=
    (contMDiffAt_fst.prod_mk_space hy).prod_mk_space hw
  have hGat : ContMDiffAt 𝓘(ℝ, (D × E) × E) 𝓘(ℝ, E) ∞
      (fun q : (D × E) × E => chartRep (P q.1.1) x₀ q.1.2 q.2)
      ((p.1, φ p.2.1), (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ p.2).2) := by
    have hmem : ((p.1, φ p.2.1), (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ p.2).2) ∈
        ((Set.univ : Set D) ×ˢ φ.target) ×ˢ (Set.univ : Set E) := by
      refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
      rw [hx₀]
      exact mem_extChartAt_target x₀
    exact (hG.contDiffAt (((isOpen_univ.prod (isOpen_extChartAt_target x₀)).prod
      isOpen_univ).mem_nhds hmem)).contMDiffAt
  refine (hGat.comp p hinner).congr_of_eventuallyEq ?_
  let N : Set (D × TangentBundle 𝓘(ℝ, E) X) := {q | q.2.1 ∈ (chartAt E x₀).source}
  have hNo : IsOpen N := (chartAt E x₀).open_source.preimage
    ((FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).comp continuous_snd)
  have hpN : p ∈ N := by show p.2.1 ∈ (chartAt E x₀).source; rw [hx₀]; exact mem_chart_source E _
  filter_upwards [hNo.mem_nhds hpN] with q hq
  have hxs : q.2.1 ∈ φ.source := by rwa [show φ.source = (chartAt E x₀).source from extChartAt_source _ _]
  dsimp only [Function.comp_apply]
  have hq2 : q.2 = ⟨q.2.1, q.2.2⟩ := rfl
  rw [trivializationAt_snd_eq_chartD' x₀ q.2.1 hq]
  conv_rhs => rw [hq2, trivializationAt_snd_eq_chartD' x₀ q.2.1 hq]
  exact ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep.chartRep_apply (P q.1) x₀ hxs q.2.2

end ChartParam

section TameFamilies

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

omit [FiniteDimensional ℝ E] in
theorem pullback_isJFamily {M : GW.ClosedSymplectic E X} {n m : ℕ}
    (f : Fin (m + 1) → Fin (n + 1)) (J : JFamily M n) (hJ : IsJFamily M J) :
    IsJFamily M (pullback f J) := by
  haveI := M.symp.manifold
  refine ⟨?_, pullback_constantNearVertices f J hJ.2.1, ?_⟩
  · unfold JFamilySmooth pullback
    have hmap : ContMDiff ((𝓘(ℝ, Fin m → ℝ)).prod 𝓘(ℝ, E).tangent)
        ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, E).tangent) ∞
        (fun q : (Fin m → ℝ) × TangentBundle 𝓘(ℝ, E) X => (simplexMap f q.1, q.2)) :=
      ((contDiff_simplexMap f).contMDiff.comp contMDiff_fst).prod_mk contMDiff_snd
    exact hJ.1.comp hmap
  · intro i
    unfold pullback
    rw [simplexMap_vertexPt f i]
    exact hJ.2.2 (f i)

/-- Complete proof of `ImplicitAtlas.Full.HF.FamiliesClosed`. -/
theorem familiesClosed_proved (M : GW.ClosedSymplectic E X) : FamiliesClosed M :=
  ⟨fun f _ H hH => pullback_isHFamily f H hH,
   fun f _ J hJ => pullback_isJFamily f J hJ⟩

/-- View `M.symp.omega x` with concrete type `E →ₗ[ℝ] E →ₗ[ℝ] ℝ` (definitionally equal to
`TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ`). -/
def fiberOmega (M : GW.ClosedSymplectic E X) (x : X) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  M.symp.omega x

/-- View an endomorphism section at `x` with concrete type `E →L[ℝ] E`. -/
def fiberEndo (P : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x : X) :
    E →L[ℝ] E :=
  P x

/-- View a map `X → (E →L[ℝ] E)` as a tangent bundle endomorphism section. -/
def toTangentEndo (B : X → (E →L[ℝ] E)) :
    ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  fun x => B x

/-- Build `TameBall.CompatData` at a point `x : X` from `J₀ : MC.CompatibleJ M`. -/
theorem compatData_at {M : GW.ClosedSymplectic E X} (J₀ : MC.CompatibleJ M) (x : X) :
    TameBall.CompatData (fiberOmega M x) (fiberEndo J₀.val.ac.endo x) where
  skew := M.symp.skew x
  sq := J₀.val.ac.sq x
  pos := J₀.property.1 x
  symm u v := by
    have h := J₀.property.2 x u (J₀.val.ac.endo x v)
    rw [J₀.val.ac.sq, map_neg, M.symp.skew x _ v, neg_neg] at h
    exact h.symm

/-- Build `TameBall.TameData` at a point `x : X` from `J : GW.TameJ M`. -/
theorem tameData_at {M : GW.ClosedSymplectic E X} (J : GW.TameJ M) (x : X) :
    TameBall.TameData (fiberOmega M x) (fiberEndo J.ac.endo x) where
  sq := J.ac.sq x
  pos := J.tame x

/-- Chart-level `CompatData` for `chartOmega M x₀ y` and `chartRep J₀ x₀ y`. -/
theorem chartCompatData_at {M : GW.ClosedSymplectic E X} (J₀ : MC.CompatibleJ M) (x₀ : X)
    {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    letI := M.symp.manifold
    TameBall.CompatData (TameBall.clmBilin (chartOmega M x₀ y))
      (chartRep J₀.val.ac.endo x₀ y) := by
  haveI := M.symp.manifold
  obtain ⟨T, hT, hTs⟩ := exists_chart_equiv x₀ hy
  have hrep : chartRep J₀.val.ac.endo x₀ y =
      (T.symm : E →L[ℝ] E) * fiberEndo J₀.val.ac.endo ((extChartAt 𝓘(ℝ, E) x₀).symm y) *
        (T : E →L[ℝ] E) := by
    unfold chartRep fiberEndo
    rw [← hT, ← hTs]
    rfl
  have h₀ := compatData_at J₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y)
  refine ⟨fun u v => ?_, fun v => ?_, fun v hv => ?_, fun u v => ?_⟩
  · change chartOmega M x₀ y u v = -chartOmega M x₀ y v u
    rw [chartOmega_eq_pullback M x₀ hy, chartOmega_eq_pullback M x₀ hy]
    exact h₀.skew _ _
  · rw [hrep]
    change T.symm (fiberEndo J₀.val.ac.endo _ (T (T.symm (fiberEndo J₀.val.ac.endo _ (T v))))) = -v
    rw [T.apply_symm_apply, h₀.sq, map_neg, T.symm_apply_apply]
  · rw [hrep]
    change 0 < chartOmega M x₀ y v (T.symm (fiberEndo J₀.val.ac.endo _ (T v)))
    rw [chartOmega_eq_pullback M x₀ hy, ← hT]
    change 0 < fiberOmega M _ (T v) (T (T.symm (fiberEndo J₀.val.ac.endo _ (T v))))
    rw [T.apply_symm_apply]
    exact h₀.pos (T v) (fun h => hv (T.injective (h.trans (map_zero T).symm)))
  · rw [hrep]
    change chartOmega M x₀ y u (T.symm (fiberEndo J₀.val.ac.endo _ (T v))) =
      chartOmega M x₀ y v (T.symm (fiberEndo J₀.val.ac.endo _ (T u)))
    rw [chartOmega_eq_pullback M x₀ hy, chartOmega_eq_pullback M x₀ hy, ← hT]
    change fiberOmega M _ (T u) (T (T.symm (fiberEndo J₀.val.ac.endo _ (T v)))) =
      fiberOmega M _ (T v) (T (T.symm (fiberEndo J₀.val.ac.endo _ (T u))))
    rw [T.apply_symm_apply, T.apply_symm_apply]
    exact h₀.symm (T u) (T v)

/-- Chart-level `TameData` for `chartOmega M x₀ y` and `chartRep J x₀ y`. -/
theorem chartTameData_at {M : GW.ClosedSymplectic E X} (J : GW.TameJ M) (x₀ : X)
    {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    letI := M.symp.manifold
    TameBall.TameData (TameBall.clmBilin (chartOmega M x₀ y))
      (chartRep J.ac.endo x₀ y) := by
  haveI := M.symp.manifold
  obtain ⟨T, hT, hTs⟩ := exists_chart_equiv x₀ hy
  have hrep : chartRep J.ac.endo x₀ y =
      (T.symm : E →L[ℝ] E) * fiberEndo J.ac.endo ((extChartAt 𝓘(ℝ, E) x₀).symm y) *
        (T : E →L[ℝ] E) := by
    unfold chartRep fiberEndo
    rw [← hT, ← hTs]
    rfl
  have hJ := tameData_at J ((extChartAt 𝓘(ℝ, E) x₀).symm y)
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · rw [hrep]
    change T.symm (fiberEndo J.ac.endo _ (T (T.symm (fiberEndo J.ac.endo _ (T v))))) = -v
    rw [T.apply_symm_apply, hJ.sq, map_neg, T.symm_apply_apply]
  · rw [hrep]
    change 0 < chartOmega M x₀ y v (T.symm (fiberEndo J.ac.endo _ (T v)))
    rw [chartOmega_eq_pullback M x₀ hy, ← hT]
    change 0 < fiberOmega M _ (T v) (T (T.symm (fiberEndo J.ac.endo _ (T v))))
    rw [T.apply_symm_apply]
    exact hJ.pos (T v) (fun h => hv (T.injective (h.trans (map_zero T).symm)))

/-- Build a `GW.TameJ M` from a smooth `J₀`-antilinear endomorphism section `B : X → (E →L[ℝ] E)`. -/
def tameJOfAnti {M : GW.ClosedSymplectic E X} (J₀ : MC.CompatibleJ M)
    (B : X → (E →L[ℝ] E))
    (hanti : ∀ x, fiberEndo J₀.val.ac.endo x * B x = -B x * fiberEndo J₀.val.ac.endo x)
    (hsmooth :
      letI := M.symp.manifold
      ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
        (fun v : TangentBundle 𝓘(ℝ, E) X =>
          (⟨v.1, TameBall.antiToTame (fiberOmega M v.1) (fiberEndo J₀.val.ac.endo v.1)
            (B v.1) v.2⟩ : TangentBundle 𝓘(ℝ, E) X))) :
    GW.TameJ M :=
  letI := M.symp.manifold
  let endo := toTangentEndo fun x =>
    TameBall.antiToTame (fiberOmega M x) (fiberEndo J₀.val.ac.endo x) (B x)
  have htame : ∀ x, TameBall.TameData (fiberOmega M x)
      (TameBall.antiToTame (fiberOmega M x) (fiberEndo J₀.val.ac.endo x) (B x)) :=
    fun x => (TameBall.antiToTame_properties (compatData_at J₀ x) (hanti x)).2.2.2.2.1
  { ac := {
      manifold := M.symp.manifold
      finite := inferInstance
      endo := endo
      sq := fun x v => (htame x).sq v
      smooth := fun Y hY => hsmooth.comp hY }
    smooth := hsmooth
    tame := fun x v hv => (htame x).pos v hv }

/-- The simplicial set `J•(M)` of Definition 10.1.3. -/
def JSimpBase (M : GW.ClosedSymplectic E X) : FA.SimpBase where
  cell n := JCell M n
  map c f _ := ⟨pullback f c.val, pullback_isJFamily f c.val c.property⟩
  map_id c := by
    apply Subtype.ext
    funext x
    dsimp only
    unfold pullback
    rw [simplexMap_id]
  map_comp c f g _ _ := by
    apply Subtype.ext
    funext x
    dsimp only
    unfold pullback
    rw [simplexMap_comp]

theorem JSimpBase_bullet (M : GW.ClosedSymplectic E X) :
    BulletStructure (JSimpBase M) (JCell M) (JFamily M) Subtype.val pullback :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

omit [FiniteDimensional ℝ E] in
private lemma chartRep_sum {ι : Type} (s : Finset ι)
    (f : ι → X → (E →L[ℝ] E)) (x₀ : X) (y : E) [IsManifold 𝓘(ℝ, E) ∞ X] :
    chartRep (toTangentEndo fun x => ∑ i ∈ s, f i x) x₀ y =
      ∑ i ∈ s, chartRep (toTangentEndo (f i)) x₀ y := by
  ext v
  change chartD x₀ _ ((∑ i ∈ s, f i _) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v)) =
    (∑ i ∈ s, chartRep (toTangentEndo (f i)) x₀ y) v
  simp only [ContinuousLinearMap.sum_apply, map_sum]
  rfl

omit [FiniteDimensional ℝ E] in
private lemma chartRep_smul (c : ℝ) (f : X → (E →L[ℝ] E)) (x₀ : X) (y : E)
    [IsManifold 𝓘(ℝ, E) ∞ X] :
    chartRep (toTangentEndo fun x => c • f x) x₀ y =
      c • chartRep (toTangentEndo f) x₀ y := by
  ext v
  change chartD x₀ _ ((c • f _) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v)) =
    (c • chartRep (toTangentEndo f) x₀ y) v
  simp only [ContinuousLinearMap.smul_apply, map_smul]
  rfl

omit [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
private lemma contDiffOn_simplex_pullback {n m : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    {V : Set E} {G : (Fin n → ℝ) × E → (E →L[ℝ] E)}
    (hG : ContDiffOn ℝ ∞ G ((Set.univ : Set (Fin n → ℝ)) ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × E => G (simplexMap f q.1, q.2))
      ((Set.univ : Set (Fin m → ℝ)) ×ˢ V) :=
  hG.comp (((contDiff_simplexMap f).comp contDiff_fst).contDiffOn.prod contDiffOn_snd)
    (fun _ hq => ⟨mem_univ _, hq.2⟩)

omit [FiniteDimensional ℝ E] in
private lemma contMDiff_tangent_slice {n : ℕ} {M : GW.ClosedSymplectic E X}
    (P : (Fin n → ℝ) → X → (E →L[ℝ] E))
    (hP : letI := M.symp.manifold; ContMDiff ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, E).tangent)
      𝓘(ℝ, E).tangent ∞ (fun q : (Fin n → ℝ) × TangentBundle 𝓘(ℝ, E) X =>
        (⟨q.2.1, P q.1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)))
    (y : Fin n → ℝ) :
    letI := M.symp.manifold
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X =>
        (⟨v.1, P y v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
  haveI := M.symp.manifold
  exact hP.comp (contMDiff_const.prod_mk contMDiff_id)

/-- `J•(M)` is a contractible Kan complex. -/
theorem JSimpBase_contractibleKan (M : GW.ClosedSymplectic E X) :
    ContractibleKan (JSimpBase M).toSemiBase := by
  haveI := M.symp.manifold
  have hMC := ImplicitAtlas.Impl.Full.XP.Completion.MorseComparison.proved E X M
  obtain ⟨J₀, _, _, _⟩ := hMC.1.1
  let toAnti : GW.TameJ M → X → (E →L[ℝ] E) :=
    fun J x => TameBall.tameToAnti (fiberOmega M x) (fiberEndo J₀.val.ac.endo x) (fiberEndo J.ac.endo x)
  have hchart_toAnti : ∀ (J : GW.TameJ M) (x₀ : X) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target),
      chartRep (toTangentEndo (toAnti J)) x₀ y =
        TameBall.tameToAnti (TameBall.clmBilin (chartOmega M x₀ y))
          (chartRep J₀.val.ac.endo x₀ y) (chartRep J.ac.endo x₀ y) := by
    intro J x₀ y hy
    obtain ⟨T, hT, hTs⟩ := exists_chart_equiv x₀ hy
    have h1 := TameBall.tameToAnti_conj (compatData_at J₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y))
      (tameData_at J ((extChartAt 𝓘(ℝ, E) x₀).symm y)) T
    have hom : (TameBall.clmBilin (chartOmega M x₀ y)) =
        ({ toFun := fun u => (fiberOmega M ((extChartAt 𝓘(ℝ, E) x₀).symm y) (T u)).comp T.toLinearMap
           map_add' := fun _ _ => by ext v; simp
           map_smul' := fun _ _ => by ext v; simp } : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) := by
      ext u v
      change chartOmega M x₀ y u v = _
      rw [chartOmega_eq_pullback M x₀ hy, ← hT]
      rfl
    have hJ₀c : chartRep J₀.val.ac.endo x₀ y =
        (T.symm : E →L[ℝ] E) * fiberEndo J₀.val.ac.endo ((extChartAt 𝓘(ℝ, E) x₀).symm y) *
          (T : E →L[ℝ] E) := by
      unfold chartRep fiberEndo; rw [← hT, ← hTs]; rfl
    have hJc : chartRep J.ac.endo x₀ y =
        (T.symm : E →L[ℝ] E) * fiberEndo J.ac.endo ((extChartAt 𝓘(ℝ, E) x₀).symm y) *
          (T : E →L[ℝ] E) := by
      unfold chartRep fiberEndo; rw [← hT, ← hTs]; rfl
    have hBc : chartRep (toTangentEndo (toAnti J)) x₀ y =
        (T.symm : E →L[ℝ] E) * toAnti J ((extChartAt 𝓘(ℝ, E) x₀).symm y) * (T : E →L[ℝ] E) := by
      unfold chartRep toTangentEndo; rw [← hT, ← hTs]; rfl
    rw [hBc, hom, hJ₀c, hJc]
    exact h1.symm
  have hchart_antiToTame : ∀ (B : X → (E →L[ℝ] E))
      (x₀ : X) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target),
      chartRep (toTangentEndo fun x => TameBall.antiToTame (fiberOmega M x)
          (fiberEndo J₀.val.ac.endo x) (B x)) x₀ y =
        TameBall.antiToTame (TameBall.clmBilin (chartOmega M x₀ y))
          (chartRep J₀.val.ac.endo x₀ y) (chartRep (toTangentEndo B) x₀ y) := by
    intro B x₀ y hy
    obtain ⟨T, hT, hTs⟩ := exists_chart_equiv x₀ hy
    have h1 := TameBall.antiToTame_conj (compatData_at J₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y))
      (B := B ((extChartAt 𝓘(ℝ, E) x₀).symm y)) T
    have hom : (TameBall.clmBilin (chartOmega M x₀ y)) =
        ({ toFun := fun u => (fiberOmega M ((extChartAt 𝓘(ℝ, E) x₀).symm y) (T u)).comp T.toLinearMap
           map_add' := fun _ _ => by ext v; simp
           map_smul' := fun _ _ => by ext v; simp } : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) := by
      ext u v
      change chartOmega M x₀ y u v = _
      rw [chartOmega_eq_pullback M x₀ hy, ← hT]
      rfl
    have hJ₀c : chartRep J₀.val.ac.endo x₀ y =
        (T.symm : E →L[ℝ] E) * fiberEndo J₀.val.ac.endo ((extChartAt 𝓘(ℝ, E) x₀).symm y) *
          (T : E →L[ℝ] E) := by
      unfold chartRep fiberEndo; rw [← hT, ← hTs]; rfl
    have hBc : chartRep (toTangentEndo B) x₀ y =
        (T.symm : E →L[ℝ] E) * B ((extChartAt 𝓘(ℝ, E) x₀).symm y) * (T : E →L[ℝ] E) := by
      unfold chartRep toTangentEndo; rw [← hT, ← hTs]; rfl
    have hTc : chartRep (toTangentEndo fun x => TameBall.antiToTame (fiberOmega M x)
          (fiberEndo J₀.val.ac.endo x) (B x)) x₀ y =
        (T.symm : E →L[ℝ] E) * TameBall.antiToTame (fiberOmega M ((extChartAt 𝓘(ℝ, E) x₀).symm y))
          (fiberEndo J₀.val.ac.endo ((extChartAt 𝓘(ℝ, E) x₀).symm y)) (B ((extChartAt 𝓘(ℝ, E) x₀).symm y)) *
          (T : E →L[ℝ] E) := by
      unfold chartRep toTangentEndo; rw [← hT, ← hTs]; rfl
    rw [hTc, hom, hJ₀c, hBc]
    exact h1.symm
  have hchart_anti_rel : ∀ (B : X → (E →L[ℝ] E))
      (hB : ∀ x, fiberEndo J₀.val.ac.endo x * B x = -B x * fiberEndo J₀.val.ac.endo x)
      (x₀ : X) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target),
      chartRep J₀.val.ac.endo x₀ y * chartRep (toTangentEndo B) x₀ y =
        -(chartRep (toTangentEndo B) x₀ y) * chartRep J₀.val.ac.endo x₀ y := by
    intro B hB x₀ y hy
    obtain ⟨T, hT, hTs⟩ := exists_chart_equiv x₀ hy
    have hJ₀c : chartRep J₀.val.ac.endo x₀ y =
        (T.symm : E →L[ℝ] E) * fiberEndo J₀.val.ac.endo ((extChartAt 𝓘(ℝ, E) x₀).symm y) *
          (T : E →L[ℝ] E) := by
      unfold chartRep fiberEndo; rw [← hT, ← hTs]; rfl
    have hBc : chartRep (toTangentEndo B) x₀ y =
        (T.symm : E →L[ℝ] E) * B ((extChartAt 𝓘(ℝ, E) x₀).symm y) * (T : E →L[ℝ] E) := by
      unfold chartRep toTangentEndo; rw [← hT, ← hTs]; rfl
    rw [hJ₀c, hBc]
    ext v
    have h := congrFun (congrArg DFunLike.coe (hB ((extChartAt 𝓘(ℝ, E) x₀).symm y))) (T v)
    change T.symm (fiberEndo J₀.val.ac.endo _ (T (T.symm (B _ (T v))))) =
      -(T.symm (B _ (T (T.symm (fiberEndo J₀.val.ac.endo _ (T v))))))
    simp only [T.apply_symm_apply]
    rw [← map_neg]
    exact congrArg T.symm h
  refine ⟨?_, ?_, ?_⟩
  · -- 0-simplex existence: constant family at `J₀.val`
    refine ⟨⟨fun _ => J₀.val, ?_, ?_, ?_⟩⟩
    · unfold JFamilySmooth
      exact J₀.val.smooth.comp contMDiff_snd
    · intro i
      exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ => rfl⟩
    · intro i
      exact J₀.property
  · -- 1-simplex filler
    intro σ₀ σ₁
    let J_a : GW.TameJ M := σ₀.val (vertexPt (0 : Fin 1))
    let J_b : GW.TameJ M := σ₁.val (vertexPt (0 : Fin 1))
    let B : (Fin 1 → ℝ) → X → (E →L[ℝ] E) :=
      edgeExt (toAnti J_a) (toAnti J_b)
    have hB_anti : ∀ y x, fiberEndo J₀.val.ac.endo x * B y x =
        -B y x * fiberEndo J₀.val.ac.endo x := by
      intro y x
      have ha := TameBall.tameToAnti_anti (compatData_at J₀ x) (tameData_at J_a x)
      have hb := TameBall.tameToAnti_anti (compatData_at J₀ x) (tameData_at J_b x)
      change fiberEndo J₀.val.ac.endo x *
          ((1 - edgeStep (y 0)) • toAnti J_b x + edgeStep (y 0) • toAnti J_a x) =
        -((1 - edgeStep (y 0)) • toAnti J_b x + edgeStep (y 0) • toAnti J_a x) *
          fiberEndo J₀.val.ac.endo x
      rw [mul_add, clm_mul_smul, clm_mul_smul, hb, ha]
      simp only [neg_add, add_mul, clm_smul_mul, neg_mul, smul_neg]
      rfl
    have hjoint : ContMDiff ((𝓘(ℝ, Fin 1 → ℝ)).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
        (fun q : (Fin 1 → ℝ) × TangentBundle 𝓘(ℝ, E) X =>
          (⟨q.2.1, TameBall.antiToTame (fiberOmega M q.2.1) (fiberEndo J₀.val.ac.endo q.2.1)
            (B q.1 q.2.1) q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
      apply contMDiff_of_chartRep_param
        (fun p => toTangentEndo fun x =>
          TameBall.antiToTame (fiberOmega M x) (fiberEndo J₀.val.ac.endo x) (B p x))
      intro x₀
      let U : Set ((Fin 1 → ℝ) × E) := (Set.univ : Set (Fin 1 → ℝ)) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target
      have hUo : IsOpen U := isOpen_univ.prod (isOpen_extChartAt_target x₀)
      have hom : ContDiffOn ℝ ∞ (fun q : (Fin 1 → ℝ) × E => chartOmega M x₀ q.2) U :=
        (contDiffOn_chartOmega M x₀).comp contDiffOn_snd (fun _ hq => hq.2)
      have hJ₀_cd : ContDiffOn ℝ ∞ (fun q : (Fin 1 → ℝ) × E => chartRep J₀.val.ac.endo x₀ q.2) U :=
        (contDiffOn_chartRep J₀.val.ac.endo J₀.val.smooth x₀).comp contDiffOn_snd (fun _ hq => hq.2)
      have hJa_cd : ContDiffOn ℝ ∞ (fun q : (Fin 1 → ℝ) × E => chartRep J_a.ac.endo x₀ q.2) U :=
        (contDiffOn_chartRep J_a.ac.endo J_a.smooth x₀).comp contDiffOn_snd (fun _ hq => hq.2)
      have hJb_cd : ContDiffOn ℝ ∞ (fun q : (Fin 1 → ℝ) × E => chartRep J_b.ac.endo x₀ q.2) U :=
        (contDiffOn_chartRep J_b.ac.endo J_b.smooth x₀).comp contDiffOn_snd (fun _ hq => hq.2)
      have hBa_cd : ContDiffOn ℝ ∞
          (fun q : (Fin 1 → ℝ) × E => chartRep (toTangentEndo (toAnti J_a)) x₀ q.2) U := by
        refine (TameBall.contDiffOn_tameToAnti hUo hom hJ₀_cd hJa_cd
          (fun q hq => chartCompatData_at J₀ x₀ hq.2)
          (fun q hq => chartTameData_at J_a x₀ hq.2)).congr fun q hq => ?_
        exact hchart_toAnti J_a x₀ hq.2
      have hBb_cd : ContDiffOn ℝ ∞
          (fun q : (Fin 1 → ℝ) × E => chartRep (toTangentEndo (toAnti J_b)) x₀ q.2) U := by
        refine (TameBall.contDiffOn_tameToAnti hUo hom hJ₀_cd hJb_cd
          (fun q hq => chartCompatData_at J₀ x₀ hq.2)
          (fun q hq => chartTameData_at J_b x₀ hq.2)).congr fun q hq => ?_
        exact hchart_toAnti J_b x₀ hq.2
      have hstep_cd : ContDiffOn ℝ ∞ (fun q : (Fin 1 → ℝ) × E => edgeStep (q.1 0)) U :=
        (contDiff_edgeStep.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst)).contDiffOn
      have hB_cd : ContDiffOn ℝ ∞
          (fun q : (Fin 1 → ℝ) × E => chartRep (toTangentEndo (B q.1)) x₀ q.2) U := by
        have hlin : ∀ q : (Fin 1 → ℝ) × E, chartRep (toTangentEndo (B q.1)) x₀ q.2 =
            (1 - edgeStep (q.1 0)) • chartRep (toTangentEndo (toAnti J_b)) x₀ q.2 +
              edgeStep (q.1 0) • chartRep (toTangentEndo (toAnti J_a)) x₀ q.2 := by
          intro q
          ext v
          unfold chartRep toTangentEndo
          simp [B, edgeExt, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul]
        simp_rw [hlin]
        exact ((contDiffOn_const.sub hstep_cd).smul hBb_cd).add (hstep_cd.smul hBa_cd)
      refine (TameBall.contDiffOn_antiToTame hUo hom hJ₀_cd hB_cd
        (fun q hq => chartCompatData_at J₀ x₀ hq.2)
        (fun q hq => hchart_anti_rel (B q.1) (hB_anti q.1) x₀ hq.2)).congr fun q hq => ?_
      exact hchart_antiToTame (B q.1) x₀ hq.2
    let τ_fam : JFamily M 1 := fun y =>
      tameJOfAnti J₀ (B y) (hB_anti y)
        (contMDiff_tangent_slice (M := M) (fun p x => TameBall.antiToTame (fiberOmega M x)
          (fiberEndo J₀.val.ac.endo x) (B p x)) hjoint y)
    have hτ_face0 : pullback (skip (N := 1) 0) τ_fam = σ₀.val := by
      funext x
      apply tameJ_ext
      intro pt
      have hx0 : x = vertexPt (0 : Fin 1) := funext fun j => Fin.elim0 j
      rw [hx0]
      change TameBall.antiToTame (fiberOmega M pt) (fiberEndo J₀.val.ac.endo pt)
          (B (simplexMap (skip (N := 1) 0) (vertexPt (0 : Fin 1))) pt) = fiberEndo J_a.ac.endo pt
      have hB0 : B (simplexMap (skip (N := 1) 0) (vertexPt (0 : Fin 1))) = toAnti J_a :=
        edgeExt_skip_zero (toAnti J_a) (toAnti J_b) (vertexPt (0 : Fin 1))
      rw [hB0]
      exact TameBall.antiToTame_tameToAnti (compatData_at J₀ pt) (tameData_at J_a pt)
    have hτ_face1 : pullback (skip (N := 1) 1) τ_fam = σ₁.val := by
      funext x
      apply tameJ_ext
      intro pt
      have hx0 : x = vertexPt (0 : Fin 1) := funext fun j => Fin.elim0 j
      rw [hx0]
      change TameBall.antiToTame (fiberOmega M pt) (fiberEndo J₀.val.ac.endo pt)
          (B (simplexMap (skip (N := 1) 1) (vertexPt (0 : Fin 1))) pt) = fiberEndo J_b.ac.endo pt
      have hB1 : B (simplexMap (skip (N := 1) 1) (vertexPt (0 : Fin 1))) = toAnti J_b :=
        edgeExt_skip_one (toAnti J_a) (toAnti J_b) (vertexPt (0 : Fin 1))
      rw [hB1]
      exact TameBall.antiToTame_tameToAnti (compatData_at J₀ pt) (tameData_at J_b pt)
    have hτ_const : ConstantNearVertices τ_fam := by
      intro i
      obtain ⟨ε, hε, hball⟩ := edgeExt_constantNearVertices (toAnti J_a) (toAnti J_b) i
      exact ⟨ε, hε, fun x hx y hy hnx hny => tameJ_ext fun pt => by
        change TameBall.antiToTame (fiberOmega M pt) (fiberEndo J₀.val.ac.endo pt) (B x pt) =
          TameBall.antiToTame (fiberOmega M pt) (fiberEndo J₀.val.ac.endo pt) (B y pt)
        dsimp only [B]
        rw [hball x hx y hy hnx hny]⟩
    have hτ_compat : CompatibleAtVertices M τ_fam := by
      intro i
      fin_cases i
      · have hs : simplexMap (skip (N := 1) 1) (vertexPt (0 : Fin 1)) = vertexPt (0 : Fin 2) := by
          rw [simplexMap_vertexPt]; rfl
        have hpt : τ_fam (vertexPt (0 : Fin 2)) = σ₁.val (vertexPt (0 : Fin 1)) := by
          rw [← hs]; exact congrFun hτ_face1 (vertexPt (0 : Fin 1))
        dsimp only
        rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hpt]
        exact σ₁.property.2.2 0
      · have hs : simplexMap (skip (N := 1) 0) (vertexPt (0 : Fin 1)) = vertexPt (1 : Fin 2) := by
          rw [simplexMap_vertexPt]; rfl
        have hpt : τ_fam (vertexPt (1 : Fin 2)) = σ₀.val (vertexPt (0 : Fin 1)) := by
          rw [← hs]; exact congrFun hτ_face0 (vertexPt (0 : Fin 1))
        dsimp only
        rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hpt]
        exact σ₀.property.2.2 0
    refine ⟨⟨τ_fam, hjoint, hτ_const, hτ_compat⟩, Subtype.ext hτ_face0, Subtype.ext hτ_face1⟩
  · -- (n+2)-simplex filler for any compatible sphere `s`
    intro n s
    let F : Fin (n + 3) → (Fin (n + 1) → ℝ) → (X → (E →L[ℝ] E)) :=
      fun i p => toAnti ((s.face i).val p)
    have hcompat : ∀ (i j : Fin (n + 3)) (h : i < j) (x : Fin n → ℝ),
        F i (simplexMap (skip (N := n + 1) (j.pred (Fin.ne_zero_of_lt h))) x) =
        F j (simplexMap (skip (N := n + 1) (i.castPred (Fin.ne_last_of_lt h))) x) := by
      intro i j h x
      have hc := congrArg (fun c : JCell M n => toAnti (c.val x)) (s.compat i j h)
      exact hc
    let B : (Fin (n + 2) → ℝ) → (X → (E →L[ℝ] E)) :=
      sphereExt F
    have hB_anti : ∀ y x, fiberEndo J₀.val.ac.endo x * B y x =
        -B y x * fiberEndo J₀.val.ac.endo x := by
      intro y x
      have hterm : ∀ (i : Fin (n + 3)) (p : Fin (n + 1) → ℝ),
          fiberEndo J₀.val.ac.endo x * F i p x = -(F i p x) * fiberEndo J₀.val.ac.endo x :=
        fun i p => TameBall.tameToAnti_anti (compatData_at J₀ x) (tameData_at ((s.face i).val p) x)
      change fiberEndo J₀.val.ac.endo x * (sphereExt F y x) =
        -(sphereExt F y x) * fiberEndo J₀.val.ac.endo x
      simp only [sphereExt, localSphereExt, Finset.sum_apply, Pi.smul_apply,
        Finset.mul_sum, Finset.sum_mul, neg_mul]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [clm_mul_smul, Finset.mul_sum, clm_smul_mul, ← smul_neg, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro I _
      split_ifs with h
      · rw [Pi.smul_apply, clm_mul_smul, hterm, neg_mul, clm_smul_mul, smul_neg]
      · simp
    have hB_cd_all : ∀ x₀ : X, ContDiffOn ℝ ∞
        (fun q : (Fin (n + 2) → ℝ) × E => chartRep (toTangentEndo (B q.1)) x₀ q.2)
        ((Set.univ : Set (Fin (n + 2) → ℝ)) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
      intro x₀
      let U : Set ((Fin (n + 2) → ℝ) × E) :=
        (Set.univ : Set (Fin (n + 2) → ℝ)) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target
      have hF_cd : ∀ i : Fin (n + 3), ContDiffOn ℝ ∞
          (fun q : (Fin (n + 1) → ℝ) × E => chartRep (toTangentEndo (F i q.1)) x₀ q.2)
          ((Set.univ : Set (Fin (n + 1) → ℝ)) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
        intro i
        let Ui : Set ((Fin (n + 1) → ℝ) × E) :=
          (Set.univ : Set (Fin (n + 1) → ℝ)) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target
        have hUio : IsOpen Ui := isOpen_univ.prod (isOpen_extChartAt_target x₀)
        have homi : ContDiffOn ℝ ∞ (fun q : (Fin (n + 1) → ℝ) × E => chartOmega M x₀ q.2) Ui :=
          (contDiffOn_chartOmega M x₀).comp contDiffOn_snd (fun _ hq => hq.2)
        have hJ₀i : ContDiffOn ℝ ∞ (fun q : (Fin (n + 1) → ℝ) × E => chartRep J₀.val.ac.endo x₀ q.2) Ui :=
          (contDiffOn_chartRep J₀.val.ac.endo J₀.val.smooth x₀).comp contDiffOn_snd (fun _ hq => hq.2)
        have hJi : ContDiffOn ℝ ∞
            (fun q : (Fin (n + 1) → ℝ) × E => chartRep ((s.face i).val q.1).ac.endo x₀ q.2) Ui :=
          contDiffOn_chartRep_param (fun p x => ((s.face i).val p).ac.endo x) (s.face i).property.1 x₀
        refine (TameBall.contDiffOn_tameToAnti hUio homi hJ₀i hJi
          (fun q hq => chartCompatData_at J₀ x₀ hq.2)
          (fun q hq => chartTameData_at ((s.face i).val q.1) x₀ hq.2)).congr fun q hq => ?_
        exact hchart_toAnti ((s.face i).val q.1) x₀ hq.2
      have hlin : ∀ q : (Fin (n + 2) → ℝ) × E, chartRep (toTangentEndo (B q.1)) x₀ q.2 =
          ∑ k : Fin (n + 3), facePartition n k q.1 •
            ∑ I : Finset (Fin (n + 3)),
              if h : k ∉ I ∧ I.Nonempty then
                ((-1 : ℝ) ^ (I.card + 1)) •
                  chartRep (toTangentEndo (F (I.min' h.2) (simplexMap (collapseMap n k I h.1 h.2) q.1))) x₀ q.2
              else 0 := by
        intro q
        have hBq : B q.1 = fun x => ∑ k : Fin (n + 3),
            facePartition n k q.1 • ∑ I : Finset (Fin (n + 3)),
              if h : k ∉ I ∧ I.Nonempty then
                ((-1 : ℝ) ^ (I.card + 1)) •
                  F (I.min' h.2) (simplexMap (collapseMap n k I h.1 h.2) q.1) x
              else 0 := by
          funext x
          simp only [B, sphereExt, localSphereExt, Finset.sum_apply, Pi.smul_apply]
          apply Finset.sum_congr rfl; intro k _; congr 1
          apply Finset.sum_congr rfl; intro I _
          split_ifs <;> rfl
        rw [hBq, chartRep_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [chartRep_smul, chartRep_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro I _
        by_cases h : k ∉ I ∧ I.Nonempty
        · simp only [dif_pos h]
          exact chartRep_smul _ _ x₀ q.2
        · simp only [dif_neg h]
          ext v; simp [chartRep, toTangentEndo]
      simp_rw [hlin]
      refine ContDiffOn.sum fun k _ => ?_
      refine ((contDiff_facePartition n k).comp contDiff_fst).contDiffOn.smul ?_
      refine ContDiffOn.sum fun I _ => ?_
      by_cases h : k ∉ I ∧ I.Nonempty
      · simp only [dif_pos h]
        refine contDiffOn_const.smul ?_
        exact contDiffOn_simplex_pullback (collapseMap n k I h.1 h.2) (hF_cd (I.min' h.2))
      · simp only [dif_neg h]
        exact contDiffOn_const
    have hjoint_aux : ∀ (B' : (Fin (n + 2) → ℝ) → X → (E →L[ℝ] E)),
        (∀ y x, fiberEndo J₀.val.ac.endo x * B' y x = -B' y x * fiberEndo J₀.val.ac.endo x) →
        (∀ x₀ : X, ContDiffOn ℝ ∞
          (fun q : (Fin (n + 2) → ℝ) × E => chartRep (toTangentEndo (B' q.1)) x₀ q.2)
          ((Set.univ : Set (Fin (n + 2) → ℝ)) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) →
        ContMDiff ((𝓘(ℝ, Fin (n + 2) → ℝ)).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
          (fun q : (Fin (n + 2) → ℝ) × TangentBundle 𝓘(ℝ, E) X =>
            (⟨q.2.1, TameBall.antiToTame (fiberOmega M q.2.1) (fiberEndo J₀.val.ac.endo q.2.1)
              (B' q.1 q.2.1) q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
      intro B' hB'_anti hB'_cd
      apply contMDiff_of_chartRep_param
        (fun p => toTangentEndo fun x =>
          TameBall.antiToTame (fiberOmega M x) (fiberEndo J₀.val.ac.endo x) (B' p x))
      intro x₀
      let U : Set ((Fin (n + 2) → ℝ) × E) :=
        (Set.univ : Set (Fin (n + 2) → ℝ)) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target
      have hUo : IsOpen U := isOpen_univ.prod (isOpen_extChartAt_target x₀)
      have hom : ContDiffOn ℝ ∞ (fun q : (Fin (n + 2) → ℝ) × E => chartOmega M x₀ q.2) U :=
        (contDiffOn_chartOmega M x₀).comp contDiffOn_snd (fun _ hq => hq.2)
      have hJ₀_cd : ContDiffOn ℝ ∞ (fun q : (Fin (n + 2) → ℝ) × E => chartRep J₀.val.ac.endo x₀ q.2) U :=
        (contDiffOn_chartRep J₀.val.ac.endo J₀.val.smooth x₀).comp contDiffOn_snd (fun _ hq => hq.2)
      refine (TameBall.contDiffOn_antiToTame hUo hom hJ₀_cd (hB'_cd x₀)
        (fun q hq => chartCompatData_at J₀ x₀ hq.2)
        (fun q hq => hchart_anti_rel (B' q.1) (hB'_anti q.1) x₀ hq.2)).congr fun q hq => ?_
      exact hchart_antiToTame (B' q.1) x₀ hq.2
    have hjoint := hjoint_aux B hB_anti hB_cd_all
    let buildTau : ∀ (B' : (Fin (n + 2) → ℝ) → X → (E →L[ℝ] E)),
        (∀ y x, fiberEndo J₀.val.ac.endo x * B' y x = -B' y x * fiberEndo J₀.val.ac.endo x) →
        ContMDiff ((𝓘(ℝ, Fin (n + 2) → ℝ)).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
          (fun q : (Fin (n + 2) → ℝ) × TangentBundle 𝓘(ℝ, E) X =>
            (⟨q.2.1, TameBall.antiToTame (fiberOmega M q.2.1) (fiberEndo J₀.val.ac.endo q.2.1)
              (B' q.1 q.2.1) q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
        JFamily M (n + 2) := fun B' hB' hj y =>
      tameJOfAnti J₀ (B' y) (hB' y)
        (contMDiff_tangent_slice (M := M) (fun p x => TameBall.antiToTame (fiberOmega M x)
          (fiberEndo J₀.val.ac.endo x) (B' p x)) hj y)
    let τ_fam : JFamily M (n + 2) := buildTau B hB_anti hjoint
    have hτ_face : ∀ j : Fin (n + 3), pullback (skip (N := n + 2) j) τ_fam = (s.face j).val := by
      intro j
      funext x
      apply tameJ_ext
      intro pt
      change TameBall.antiToTame (fiberOmega M pt) (fiberEndo J₀.val.ac.endo pt)
          (B (simplexMap (skip (N := n + 2) j) x) pt) = fiberEndo ((s.face j).val x).ac.endo pt
      have hBj : B (simplexMap (skip (N := n + 2) j) x) = F j x :=
        sphereExt_on_face F hcompat j x
      rw [hBj]
      exact TameBall.antiToTame_tameToAnti (compatData_at J₀ pt) (tameData_at ((s.face j).val x) pt)
    have hτ_const : ConstantNearVertices τ_fam := by
      have hFconst : ∀ i : Fin (n + 3), ConstantNearVertices (F i) := by
        intro i v
        obtain ⟨ε, hε, hball⟩ := (s.face i).property.2.1 v
        exact ⟨ε, hε, fun x hx y hy hnx hny => congrArg toAnti (hball x hx y hy hnx hny)⟩
      intro v
      obtain ⟨ε, hε, hball⟩ := sphereExt_constantNearVertices F hcompat hFconst v
      exact ⟨ε, hε, fun x hx y hy hnx hny => tameJ_ext fun pt => by
        change TameBall.antiToTame (fiberOmega M pt) (fiberEndo J₀.val.ac.endo pt) (B x pt) =
          TameBall.antiToTame (fiberOmega M pt) (fiberEndo J₀.val.ac.endo pt) (B y pt)
        dsimp only [B]
        rw [hball x hx y hy hnx hny]⟩
    have hτ_compat : CompatibleAtVertices M τ_fam := by
      intro v
      let j : Fin (n + 3) := if v = 0 then 1 else 0
      have hvj : v ≠ j := by
        dsimp only [j]
        split_ifs with hv
        · subst hv; exact zero_ne_one
        · exact hv
      let w : Fin (n + 2) := unskip j v hvj
      have hpt : τ_fam (vertexPt v) = (s.face j).val (vertexPt w) := by
        have hs : simplexMap (skip (N := n + 2) j) (vertexPt w) = vertexPt v := by
          rw [simplexMap_vertexPt, skip_unskip]
        rw [← hs]
        exact congrFun (hτ_face j) (vertexPt w)
      rw [hpt]
      exact (s.face j).property.2.2 w
    refine ⟨⟨τ_fam, hjoint, hτ_const, hτ_compat⟩, fun j => Subtype.ext (hτ_face j)⟩

/-- Product simplicial set `JH•(M) = J•(M) × H•(M)`. -/
def JHSimpBase (M : GW.ClosedSymplectic E X) : FA.SimpBase where
  cell n := JHCell M n
  map c f hf := ((JSimpBase M).map c.1 f hf, (HSimpBase M).map c.2 f hf)
  map_id c := Prod.ext ((JSimpBase M).map_id c.1) ((HSimpBase M).map_id c.2)
  map_comp c f g hf hg :=
    Prod.ext ((JSimpBase M).map_comp c.1 f g hf hg) ((HSimpBase M).map_comp c.2 f g hf hg)

theorem JHSimpBase_contractibleKan (M : GW.ClosedSymplectic E X) :
    ContractibleKan (JHSimpBase M).toSemiBase := by
  obtain ⟨⟨j₀⟩, hj1, hjS⟩ := JSimpBase_contractibleKan M
  obtain ⟨⟨h₀⟩, hh1, hhS⟩ := HSimpBase_contractibleKan M
  refine ⟨⟨(j₀, h₀)⟩, fun σ₀ σ₁ => ?_, fun n s => ?_⟩
  · obtain ⟨τJ, hJ0, hJ1⟩ := hj1 σ₀.1 σ₁.1
    obtain ⟨τH, hH0, hH1⟩ := hh1 σ₀.2 σ₁.2
    exact ⟨(τJ, τH), Prod.ext hJ0 hH0, Prod.ext hJ1 hH1⟩
  · let sJ : Sphere (JSimpBase M).toSemiBase n :=
      ⟨fun i => (s.face i).1, fun i j h => congrArg Prod.fst (s.compat i j h)⟩
    let sH : Sphere (HSimpBase M).toSemiBase n :=
      ⟨fun i => (s.face i).2, fun i j h => congrArg Prod.snd (s.compat i j h)⟩
    obtain ⟨τJ, hJ⟩ := hjS n sJ
    obtain ⟨τH, hH⟩ := hhS n sH
    exact ⟨(τJ, τH), fun i => Prod.ext (hJ i) (hH i)⟩

/-- Complete proof of `ImplicitAtlas.Full.HF.FamiliesAreContractibleKan`. -/
theorem familiesAreContractibleKan_proved (M : GW.ClosedSymplectic E X) :
    FamiliesAreContractibleKan M :=
  ⟨⟨HSimpBase M, HSimpBase_bullet M, HSimpBase_contractibleKan M⟩,
   ⟨JSimpBase M, JSimpBase_bullet M, JSimpBase_contractibleKan M⟩,
   ⟨JHSimpBase M, ⟨fun _ => rfl, fun _ _ _ => rfl⟩, JHSimpBase_contractibleKan M⟩⟩

end TameFamilies

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation
end
