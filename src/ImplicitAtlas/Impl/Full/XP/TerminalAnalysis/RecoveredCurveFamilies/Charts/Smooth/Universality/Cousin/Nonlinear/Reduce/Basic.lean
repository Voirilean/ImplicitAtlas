import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Specs.Full.DM.CousinDatum

/-!
# Reduction of the classification problem to the abstract Cousin problem

The matched product charts, written in base coordinates centred at the two central points, form a
`CousinDatum`.  The linearised hypothesis is its `LinearSolvable`, and a solution is transported
back to the two families.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

section Coordinates

variable {g n : ℕ} (X : CurveFamilyData g n) (x : X.B)

/-- Base coordinates centred at `x`. -/
private def coord (s : BaseModel g n) : X.B :=
  (extChartAt 𝓘(ℂ, BaseModel g n) x).symm (s + extChartAt 𝓘(ℂ, BaseModel g n) x x)

private theorem coord_zero : coord X x 0 = x := by
  unfold coord
  rw [zero_add, extChartAt_to_inv]

private theorem contMDiffOn_coord :
    ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (coord X x)
      ((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) x x) ⁻¹'
        (extChartAt 𝓘(ℂ, BaseModel g n) x).target) :=
  (contMDiffOn_extChartAt_symm x).comp
    ((contDiff_id.add contDiff_const).contMDiff).contMDiffOn fun _ hs => hs

private theorem zero_mem_coord :
    (0 : BaseModel g n) + extChartAt 𝓘(ℂ, BaseModel g n) x x ∈
      (extChartAt 𝓘(ℂ, BaseModel g n) x).target := by
  rw [zero_add]
  exact mem_extChartAt_target x

private theorem eventually_coord {V : Set X.B} (hV : IsOpen V) (hx : x ∈ V) :
    ∀ᶠ s in 𝓝 (0 : BaseModel g n),
      s + extChartAt 𝓘(ℂ, BaseModel g n) x x ∈ (extChartAt 𝓘(ℂ, BaseModel g n) x).target ∧
        coord X x s ∈ V := by
  have h0 : (0 : BaseModel g n) ∈ (fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) x x) ⁻¹'
      (extChartAt 𝓘(ℂ, BaseModel g n) x).target := zero_mem_coord X x
  have ho : IsOpen ((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) x x) ⁻¹'
      (extChartAt 𝓘(ℂ, BaseModel g n) x).target) :=
    (isOpen_extChartAt_target x).preimage (continuous_id.add continuous_const)
  have hc : ContinuousAt (coord X x) 0 :=
    (contMDiffOn_coord X x).continuousOn.continuousAt (ho.mem_nhds h0)
  refine Filter.Eventually.and (ho.mem_nhds h0) (hc.preimage_mem_nhds (hV.mem_nhds ?_))
  rwa [coord_zero]

variable {V : Set X.B} {ψ : ℂ → X.B → X.T}

/-- The derivative in centred coordinates is the manifold derivative. -/
private theorem fderiv_coord (h : X.B → ℂ)
    (hh : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) h x) (v : BaseModel g n) :
    fderiv ℂ (fun s => h (coord X x s)) 0 v =
      (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) h x v) := by
  have hd := hh.differentiableWithinAt_writtenInExtChartAt
  rw [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at hd
  have h1 := (show HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) x h)
      (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) x h)
        (extChartAt 𝓘(ℂ, BaseModel g n) x x))
      ((0 : BaseModel g n) + extChartAt 𝓘(ℂ, BaseModel g n) x x) by
    rw [zero_add]; exact hd.hasFDerivAt).comp (0 : BaseModel g n)
      ((hasFDerivAt_id (0 : BaseModel g n)).add_const (extChartAt 𝓘(ℂ, BaseModel g n) x x))
  have h2 : fderiv ℂ (fun s => h (coord X x s)) 0 =
      fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) x h)
        (extChartAt 𝓘(ℂ, BaseModel g n) x x) :=
    h1.fderiv.trans (ContinuousLinearMap.comp_id _)
  rw [h2, hh.mfderiv, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

attribute [local irreducible] coord

private theorem contDiffOn_of_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h : ℂ × E → ℂ} {s : Set (ℂ × E)}
    (hh : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, ℂ) ω h s) : ContDiffOn ℂ ω h s := by
  have e : ContMDiff 𝓘(ℂ, ℂ × E) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) ω (fun p : ℂ × E => (p.1, p.2)) :=
    (contDiff_fst.contMDiff).prod_mk contDiff_snd.contMDiff
  exact contMDiffOn_iff_contDiffOn.1 (hh.comp e.contMDiffOn fun _ hp => hp)

private theorem contMDiffOn_prod_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h : ℂ × E → ℂ} {s : Set (ℂ × E)} (hh : ContDiffOn ℂ ω h s) :
    ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, ℂ) ω h s := by
  have e : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, ℂ × E) ω (fun p : ℂ × E => (p.1, p.2)) :=
    contMDiff_fst.prod_mk_space contMDiff_snd
  exact (contMDiffOn_iff_contDiffOn.2 hh).comp e.contMDiffOn fun _ hp => hp

private theorem open_domain (hV : IsOpen V) :
    IsOpen (((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) x x) ⁻¹'
      (extChartAt 𝓘(ℂ, BaseModel g n) x).target) ∩ coord X x ⁻¹' V) :=
  (contMDiffOn_coord X x).continuousOn.isOpen_inter_preimage
    ((isOpen_extChartAt_target x).preimage (continuous_id.add continuous_const)) hV

/-- The product chart in centred coordinates. -/
private theorem contMDiffOn_joint
    (hψ : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
      (fun p : ℂ × X.B => ψ p.1 p.2) (ball (0 : ℂ) 1 ×ˢ V)) :
    ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
      (fun p : ℂ × BaseModel g n => ψ p.1 (coord X x p.2))
      (ball (0 : ℂ) 1 ×ˢ (((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) x x) ⁻¹'
        (extChartAt 𝓘(ℂ, BaseModel g n) x).target) ∩ coord X x ⁻¹' V)) := by
  set D : Set (BaseModel g n) := ((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) x x) ⁻¹'
    (extChartAt 𝓘(ℂ, BaseModel g n) x).target) ∩ coord X x ⁻¹' V with hD
  have h1 : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
      (fun p : ℂ × BaseModel g n => p.1) (ball (0 : ℂ) 1 ×ˢ D) := contMDiffOn_fst
  have h2 : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, BaseModel g n) ω
      (fun p : ℂ × BaseModel g n => coord X x p.2) (ball (0 : ℂ) 1 ×ˢ D) :=
    (contMDiffOn_coord X x).comp contMDiffOn_snd fun _ hp => hp.2.1
  exact hψ.comp (h1.prod_mk h2) fun _ hp => ⟨hp.1, hp.2.2⟩

private theorem continuousAt_joint (hV : IsOpen V) (hx : x ∈ V)
    (hψ : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
      (fun p : ℂ × X.B => ψ p.1 p.2) (ball (0 : ℂ) 1 ×ˢ V))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContinuousAt (fun p : ℂ × BaseModel g n => ψ p.1 (coord X x p.2)) (z, 0) := by
  refine (contMDiffOn_joint X x hψ).continuousOn.continuousAt
    ((isOpen_ball.prod (open_domain X x hV)).mem_nhds ⟨hz, zero_mem_coord X x, ?_⟩)
  change coord X x 0 ∈ V
  rwa [coord_zero]

private theorem analyticAt_of_chart {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace F M]
    {Φ : ℂ × E → M} {S : Set (ℂ × E)} (hS : IsOpen S)
    (hΦ : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, F) ω Φ S)
    {W : Set M} (hW : IsOpen W) {φ : M → ℂ} (hφ : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, ℂ) ω φ W)
    {p : ℂ × E} (hp : p ∈ S) (hpW : Φ p ∈ W) : AnalyticAt ℂ (fun q => φ (Φ q)) p := by
  have hopen := hΦ.continuousOn.isOpen_inter_preimage hS hW
  have h := contDiffOn_of_prod (hφ.comp (hΦ.mono inter_subset_left) fun _ hq => hq.2)
  exact (h.contDiffAt (hopen.mem_nhds ⟨hp, hpW⟩)).analyticAt

/-- The transition functions are analytic near the central fibre. -/
private theorem analyticAt_transition (hV : IsOpen V) (hx : x ∈ V)
    (hψ : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
      (fun p : ℂ × X.B => ψ p.1 p.2) (ball (0 : ℂ) 1 ×ˢ V))
    {W : Set X.T} (hW : IsOpen W) {φ : X.T → ℂ}
    (hφ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzW : ψ z x ∈ W) :
    AnalyticAt ℂ (fun p : ℂ × BaseModel g n => φ (ψ p.1 (coord X x p.2))) (z, 0) := by
  have h0 : coord X x 0 = x := coord_zero X x
  exact analyticAt_of_chart (Φ := fun p : ℂ × BaseModel g n => ψ p.1 (coord X x p.2))
    (isOpen_ball.prod (open_domain X x hV)) (contMDiffOn_joint X x hψ) hW hφ
    (p := (z, 0)) ⟨hz, zero_mem_coord X x, show coord X x 0 ∈ V by rwa [h0]⟩
    (show ψ z (coord X x 0) ∈ W by rwa [h0])

end Coordinates

/-- The classification problem reduces to the abstract Cousin problem. -/
theorem cousin_reduce :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
    (h1 : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (g n : ℕ), stableRange g n →
      Module.finrank ℂ (diffSpace M 1 0) = g →
      ∀ (s : Fin n → M), Function.Injective s →
      ∀ (ι : Type) [Finite ι] (U : ι → Set M), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      let Cocycle : (ι → ι → M → ℂ) → Prop := fun θ =>
        (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝 (chartAt ℂ p p), θ i j ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
          (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
        (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)
      ∃ κ : Fin (3*g+n-3) → ι → ι → M → ℂ, (∀ a, Cocycle (κ a)) ∧
        ∀ θ, Cocycle θ → ∃ (t : Fin (3*g+n-3) → ℂ) (w : ι → M → ℂ),
          (∀ i, ((∀ p ∈ (U i), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝 (chartAt ℂ p p), w i ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
          (∀ k, s k ∈ (U i) → w i (s k) = 0))) ∧
          ∀ i j, ∀ x ∈ U i ∩ U j, θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x)) →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∀ (m : ℕ) (V : Set F.B) (V' : Set Q.B) (W : Fin m → Set F.T) (W' : Fin m → Set Q.T)
      (φ : Fin m → F.T → ℂ) (φ' : Fin m → Q.T → ℂ)
      (ψ : Fin m → ℂ → F.B → F.T) (ψ' : Fin m → ℂ → Q.B → Q.T),
    IsOpen V → b ∈ V → IsOpen V' → c ∈ V' →
    (∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
        ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
      (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)) →
    (∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
        ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
      (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) →
    (∀ y : F.T, F.F.proj y = b → ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) →
    (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
      (F.realise b x).val = ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) →
    (∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧ (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
      ∀ j, j ≠ i → (∀ t ∈ V, F.F.mark k t ∉ W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) →
    (hlin : ∀ r : ℝ, 3/4 ≤ r → r < 1 →
          let O : Fin m → Fin m → Set ℂ := fun i j =>
            {z | z ∈ Metric.ball (0 : ℂ) r ∧ ∃ z' ∈ Metric.ball (0 : ℂ) r, ψ j z' b = ψ i z b}
          let G : Fin m → Fin m → ℂ → ℂ := fun i j z => φ j (ψ i z b)
          let KS : Fin m → Fin m → BaseModel g n → ℂ → ℂ := fun i j v z =>
            (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => φ j (ψ i z s)) b v) /
              deriv (G i j) z
          let δ : (Fin m → ℂ → ℂ) → Fin m → Fin m → ℂ → ℂ := fun w i j z =>
            w j (G i j z) / deriv (G i j) z - w i z
          let VF : (Fin m → ℂ → ℂ) → Prop := fun w =>
            (∀ i, DifferentiableOn ℂ (w i) (Metric.ball (0 : ℂ) r)) ∧
            (∀ i, (∃ k : Fin n, ∀ t ∈ V, ψ i 0 t = F.F.mark k t) → w i 0 = 0)
          ∃ C : ℝ, 0 < C ∧
            (∀ (M : ℝ) (θ : Fin m → Fin m → ℂ → ℂ),
              (∀ i j, DifferentiableOn ℂ (θ i j) (O i j)) →
              (∀ i j, ∀ z ∈ O i j, ‖θ i j z‖ ≤ M) →
              (∀ i j k, ∀ z ∈ O i j, z ∈ O i k →
                θ i k z = θ i j z + θ j k (G i j z) / deriv (G i j) z) →
              ∃ (v : BaseModel g n) (w : Fin m → ℂ → ℂ), VF w ∧ ‖v‖ ≤ C * M ∧
                (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖w i z‖ ≤ C * M) ∧
                ∀ i j, ∀ z ∈ O i j, θ i j z = KS i j v z + δ w i j z) ∧
            (∀ (v : BaseModel g n) (w : Fin m → ℂ → ℂ), VF w →
              (∀ i j, ∀ z ∈ O i j, KS i j v z + δ w i j z = 0) →
              v = 0 ∧ ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, w i z = 0)) →
    (∀ (k : ℕ) (D : CousinDatum (BaseModel g n) k), D.LinearSolvable → D.Solvable) →
    ∃ (U : Set Q.B) (f : Q.B → F.B) (u : Fin m → ℂ → Q.B → ℂ),
      IsOpen U ∧
      c ∈ U ∧
      U ⊆ V' ∧
      f c = b ∧
      Set.MapsTo f U V ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f U ∧
      (∀ i, ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
        (fun p : ℂ × Q.B => u i p.1 p.2) (Metric.ball (0 : ℂ) (3/4) ×ˢ U)) ∧
      (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), ∀ t ∈ U, u i z t ∈ Metric.ball (0 : ℂ) 1) ∧
      (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), u i z c = z) ∧
      (∀ (k : Fin n) (i : Fin m), (∀ t ∈ V, ψ i 0 t = F.F.mark k t) →
        (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) → ∀ t ∈ U, u i 0 t = 0) ∧
      (∀ i j, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), ∀ z' ∈ Metric.ball (0 : ℂ) (3/4), ∀ t ∈ U,
        ψ' i z t = ψ' j z' t → ψ i (u i z t) (f t) = ψ j (u j z' t) (f t))  := by
  intro g n _ F b _ _ _ Q c e m V V' W W' φ φ' ψ ψ' hV hbV hV' hcV' hW hW' hcover hmatch hmarks
    hlin habs
  haveI : T2Space F.T := F.geom.total_hausdorff
  haveI : T2Space Q.T := Q.geom.total_hausdorff
  have hψ := fun i => (hW i).2.2.2.1
  have hψ' := fun i => (hW' i).2.2.2.1
  have hprod := fun i => (hW i).2.2.2.2.1
  have hinv := fun i => (hW i).2.2.2.2.2
  have hprod' := fun i => (hW' i).2.2.2.2.1
  have hfib : ∀ y : F.T, F.F.proj y = b → ∃ x, (F.realise b x).val = y := fun y hy =>
    ⟨(F.realise b).symm ⟨y, hy⟩, by rw [Homeomorph.apply_symm_apply]⟩
  have hfwd : ∀ i j, ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      ψ i z b = ψ j w b → ψ' i z c = ψ' j w c := by
    intro i j z hz w hw h
    obtain ⟨x, hx⟩ := hfib (ψ i z b) (hprod i z hz b hbV).2.1
    rw [← hmatch i z hz x hx, ← hmatch j w hw x (hx.trans h)]
  have hbwd : ∀ i j, ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      ψ' i z c = ψ' j w c → ψ i z b = ψ j w b := by
    intro i j z hz w hw h
    obtain ⟨x, hx⟩ := hfib _ (hprod i z hz b hbV).2.1
    obtain ⟨y, hy⟩ := hfib _ (hprod j w hw b hbV).2.1
    have hxy : e.hom x = e.hom y := by
      apply (Q.realise c).injective
      apply Subtype.ext
      rw [hmatch i z hz x hx, hmatch j w hw y hy, h]
    rw [← hx, ← hy, e.hom.injective hxy]
  have hcentre : ∀ i j, ∀ z ∈ ball (0 : ℂ) 1, ψ i z b ∈ W j →
      φ j (ψ i z b) ∈ ball (0 : ℂ) 1 ∧ ψ j (φ j (ψ i z b)) b = ψ i z b ∧
        ψ' j (φ j (ψ i z b)) c = ψ' i z c := by
    intro i j z hz hzW
    have h := hinv j _ hzW
    rw [(hprod i z hz b hbV).2.1] at h
    exact ⟨h.1, h.2, hfwd j i _ h.1 z hz h.2⟩
  have hQW : ∀ i j, ∀ z ∈ ball (0 : ℂ) 1, ψ i z b ∈ W j →
      ψ' i z c ∈ W' j ∧ φ' j (ψ' i z c) = φ j (ψ i z b) := by
    intro i j z hz hzW
    obtain ⟨h1, _, h3⟩ := hcentre i j z hz hzW
    rw [← h3]
    exact ⟨(hprod' j _ h1 c hcV').1, (hprod' j _ h1 c hcV').2.2⟩
  have hψc : ∀ i, ContinuousOn (fun z => ψ i z b) (ball (0 : ℂ) 1) := fun i =>
    (hψ i).continuousOn.comp (continuous_id.prod_mk continuous_const).continuousOn
      fun _ hz => ⟨hz, hbV⟩
  let D : CousinDatum (BaseModel g n) m :=
    { Ω := fun i j => ball (0 : ℂ) 1 ∩ (fun z => ψ i z b) ⁻¹' W j
      g := fun i j z s => φ j (ψ i z (coord F b s))
      g' := fun i j z s => φ' j (ψ' i z (coord Q c s))
      marked := fun i => ∃ k : Fin n, ∀ t ∈ V, ψ i 0 t = F.F.mark k t
      isOpen := fun i j => (hψc i).isOpen_inter_preimage isOpen_ball (hW j).1
      subset := fun _ _ => inter_subset_left
      diag := fun i => inter_eq_left.2 fun z hz => (hprod i z hz b hbV).1
      analytic := fun i j z hz => analyticAt_transition F b hV hbV (hψ i) (hW j).1
        (hW j).2.2.1 hz.1 hz.2
      analytic' := fun i j z hz => analyticAt_transition Q c hV' hcV' (hψ' i) (hW' j).1
        (hW' j).2.2.1 hz.1 (hQW i j z hz.1 hz.2).1
      self := fun i z hz => by
        have h1 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), p.1 ∈ ball (0 : ℂ) 1 :=
          continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz)
        have h2 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), coord F b p.2 ∈ V :=
          (continuous_snd.tendsto (z, (0 : BaseModel g n))).eventually
            ((eventually_coord F b hV hbV).mono fun _ h => h.2)
        have h3 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), coord Q c p.2 ∈ V' :=
          (continuous_snd.tendsto (z, (0 : BaseModel g n))).eventually
            ((eventually_coord Q c hV' hcV').mono fun _ h => h.2)
        filter_upwards [h1, h2, h3] with p h1 h2 h3
        exact ⟨(hprod i p.1 h1 _ h2).2.2, (hprod' i p.1 h1 _ h3).2.2⟩
      central := fun i j z hz => by
        obtain ⟨h1, h2, _⟩ := hcentre i j z hz.1 hz.2
        simp only [coord_zero]
        refine ⟨(hQW i j z hz.1 hz.2).2, ⟨h1, ?_⟩, ?_⟩
        · change ψ j (φ j (ψ i z b)) b ∈ W i
          rw [h2]
          exact (hprod i z hz.1 b hbV).1
        · rw [h2]
          exact (hprod i z hz.1 b hbV).2.2
      cocycle := fun i j k z hz hjk => by
        simp only [coord_zero] at hjk
        obtain ⟨_, h2, _⟩ := hcentre i j z hz.1 hz.2
        have hik : ψ i z b ∈ W k := by
          have h := hjk.2
          change ψ j (φ j (ψ i z b)) b ∈ W k at h
          rwa [h2] at h
        refine ⟨⟨hz.1, hik⟩, ?_⟩
        have e1 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), p.1 ∈ ball (0 : ℂ) 1 :=
          continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz.1)
        have e2 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), coord F b p.2 ∈ V :=
          (continuous_snd.tendsto (z, (0 : BaseModel g n))).eventually
            ((eventually_coord F b hV hbV).mono fun _ h => h.2)
        have e3 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), coord Q c p.2 ∈ V' :=
          (continuous_snd.tendsto (z, (0 : BaseModel g n))).eventually
            ((eventually_coord Q c hV' hcV').mono fun _ h => h.2)
        have e4 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), ψ i p.1 (coord F b p.2) ∈ W j := by
          refine (continuousAt_joint F b hV hbV (hψ i) hz.1).preimage_mem_nhds
            ((hW j).1.mem_nhds ?_)
          change ψ i z (coord F b 0) ∈ W j
          rw [coord_zero]
          exact hz.2
        have e5 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), ψ' i p.1 (coord Q c p.2) ∈ W' j := by
          refine (continuousAt_joint Q c hV' hcV' (hψ' i) hz.1).preimage_mem_nhds
            ((hW' j).1.mem_nhds ?_)
          change ψ' i z (coord Q c 0) ∈ W' j
          rw [coord_zero]
          exact (hQW i j z hz.1 hz.2).1
        filter_upwards [e1, e2, e3, e4, e5] with p h1 h2 h3 h4 h5
        have a := (hinv j _ h4).2
        rw [(hprod i p.1 h1 _ h2).2.1] at a
        have a' := ((hW' j).2.2.2.2.2 _ h5).2
        rw [(hprod' i p.1 h1 _ h3).2.1] at a'
        refine ⟨?_, ?_⟩
        · change φ k (ψ i p.1 (coord F b p.2)) =
            φ k (ψ j (φ j (ψ i p.1 (coord F b p.2))) (coord F b p.2))
          rw [a]
        · change φ' k (ψ' i p.1 (coord Q c p.2)) =
            φ' k (ψ' j (φ' j (ψ' i p.1 (coord Q c p.2))) (coord Q c p.2))
          rw [a']
      cover := fun i z hz => by
        obtain ⟨j, w, hw, h⟩ := hcover (ψ i z b) (hprod i z hz b hbV).2.1
        have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hw
        refine ⟨j, ⟨hz, ?_⟩, ?_⟩
        · change ψ i z b ∈ W j
          rw [← h]
          exact (hprod j w hw1 b hbV).1
        · change φ j (ψ i z (coord F b 0)) ∈ ball (0 : ℂ) (1 / 2)
          rw [coord_zero, ← h, (hprod j w hw1 b hbV).2.2]
          exact hw
      compact := fun i j r hr => by
        change IsCompact {z | z ∈ closedBall (0 : ℂ) r ∧
          z ∈ ball (0 : ℂ) 1 ∩ (fun z => ψ i z b) ⁻¹' W j ∧
          φ j (ψ i z (coord F b 0)) ∈ closedBall (0 : ℂ) r}
        have heq : {z | z ∈ closedBall (0 : ℂ) r ∧
              z ∈ ball (0 : ℂ) 1 ∩ (fun z => ψ i z b) ⁻¹' W j ∧
              φ j (ψ i z (coord F b 0)) ∈ closedBall (0 : ℂ) r} =
            Prod.fst '' ((closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r) ∩
              (fun x : ℂ × ℂ => (ψ i x.1 b, ψ j x.2 b)) ⁻¹' diagonal F.T) := by
          ext z
          constructor
          · rintro ⟨hz, hΩ, hg⟩
            rw [coord_zero] at hg
            exact ⟨(z, φ j (ψ i z b)), ⟨⟨hz, hg⟩, (hcentre i j z hΩ.1 hΩ.2).2.1.symm⟩, rfl⟩
          · rintro ⟨⟨a, w⟩, ⟨⟨ha, hw⟩, hEq⟩, rfl⟩
            have ha1 : a ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr ha
            have hw1 : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr hw
            change ψ i a b = ψ j w b at hEq
            have hmem : ψ i a b ∈ W j := by
              rw [hEq]
              exact (hprod j w hw1 b hbV).1
            refine ⟨ha, ⟨ha1, hmem⟩, ?_⟩
            change φ j (ψ i a (coord F b 0)) ∈ closedBall (0 : ℂ) r
            rw [coord_zero, hEq, (hprod j w hw1 b hbV).2.2]
            exact hw
        rw [heq]
        have hK : IsCompact (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r) :=
          (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
        have hc : ContinuousOn (fun x : ℂ × ℂ => (ψ i x.1 b, ψ j x.2 b))
            (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r) :=
          ContinuousOn.prod
            ((hψc i).comp continuous_fst.continuousOn fun _ hx => closedBall_subset_ball hr hx.1)
            ((hψc j).comp continuous_snd.continuousOn fun _ hx => closedBall_subset_ball hr hx.2)
        exact (hK.of_isClosed_subset
          (hc.preimage_isClosed_of_isClosed hK.isClosed isClosed_diagonal)
          inter_subset_left).image continuous_fst
      marked_notMem := fun i j hi hji h0 => by
        obtain ⟨k, hk⟩ := hi
        obtain ⟨i0, _, _, hother⟩ := hmarks k
        have h01 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
        have hii : i = i0 := by
          by_contra h
          exact (hother i h).1 b hbV (hk b hbV ▸ (hprod i 0 h01 b hbV).1)
        rw [hii] at hji
        have h2 : ψ i 0 b ∈ W j := h0.2
        rw [hk b hbV] at h2
        exact (hother j hji).1 b hbV h2 }
  have hg0 : ∀ i j, (fun x => D.g i j x 0) = fun z => φ j (ψ i z b) := fun i j => by
    funext z
    change φ j (ψ i z (coord F b 0)) = _
    rw [coord_zero]
  have hg1 : ∀ i j z, D.g i j z 0 = φ j (ψ i z b) := fun i j z => congrFun (hg0 i j) z
  have hLS : D.LinearSolvable := by
    intro r hr1 hr2
    obtain ⟨C, hC, h1, h2⟩ := hlin r hr1 hr2
    have hr1' : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr2.le
    have hmemO : ∀ i j z, z ∈ D.overlap r i j ↔
        (z ∈ ball (0 : ℂ) r ∧ ∃ z' ∈ ball (0 : ℂ) r, ψ j z' b = ψ i z b) := by
      intro i j z
      constructor
      · rintro ⟨hz, hΩ, hg⟩
        rw [hg1] at hg
        exact ⟨hz, _, hg, (hcentre i j z hΩ.1 hΩ.2).2.1⟩
      · rintro ⟨hz, z', hz', h⟩
        have hmem : ψ i z b ∈ W j := by
          rw [← h]
          exact (hprod j z' (hr1' hz') b hbV).1
        refine ⟨hz, ⟨hr1' hz, hmem⟩, ?_⟩
        rw [hg1, ← h, (hprod j z' (hr1' hz') b hbV).2.2]
        exact hz'
    have hKS : ∀ i j v z, z ∈ D.overlap r i j → D.KS i j v z =
        (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => φ j (ψ i z s)) b v) /
          deriv (fun z => φ j (ψ i z b)) z := by
      intro i j v z hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := hz.2.1.1
      have hzW : ψ i z b ∈ W j := hz.2.1.2
      have hψz : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω (fun s => ψ i z s) V :=
        (hψ i).comp (contMDiffOn_const.prod_mk contMDiffOn_id) fun _ hs => ⟨hz1, hs⟩
      have a1 := (hψz b hbV).contMDiffAt (hV.mem_nhds hbV)
      have a2 := ((hW j).2.2.1 _ hzW).contMDiffAt ((hW j).1.mem_nhds hzW)
      have hmd : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => φ j (ψ i z s)) b :=
        (a2.comp b a1).mdifferentiableAt le_top
      have h3 := fderiv_coord F b (fun s => φ j (ψ i z s)) hmd v
      unfold CousinDatum.KS
      rw [hg0 i j]
      exact congrArg (· / deriv (fun z => φ j (ψ i z b)) z) h3
    refine ⟨C, hC, fun M θ hd hM hc => ?_, fun v w hvf h0 => ?_⟩
    · have hOeq : ∀ i j, {z | z ∈ ball (0 : ℂ) r ∧ ∃ z' ∈ ball (0 : ℂ) r, ψ j z' b = ψ i z b} =
          D.overlap r i j := fun i j => Set.ext fun z => (hmemO i j z).symm
      obtain ⟨v, w, hVF, hv, hw, heq⟩ := h1 M θ
        (fun i j => by simp only [hOeq]; exact hd i j)
        (fun i j z hz => hM i j z ((hmemO i j z).2 hz))
        (fun i j k z hz hz' => by
          have hh := hc i j k z ((hmemO i j z).2 hz) ((hmemO i k z).2 hz')
          rw [hg1 i j z, hg0 i j] at hh
          exact hh)
      refine ⟨v, w, hVF, hv, hw, fun i j z hz => ?_⟩
      rw [hKS i j v z hz]
      unfold CousinDatum.δ
      rw [hg1 i j z, hg0 i j]
      exact heq i j z ((hmemO i j z).1 hz)
    · refine h2 v w hvf fun i j z hz => ?_
      have hz' := (hmemO i j z).2 hz
      have hh := h0 i j z hz'
      rw [hKS i j v z hz'] at hh
      unfold CousinDatum.δ at hh
      rw [hg1 i j z, hg0 i j] at hh
      exact hh
  obtain ⟨ρ, hρ, f, u, hf0, hfan, huan, hu1, hu0, hum, hcomp⟩ := habs m D hLS
  have h78 : closedBall (0 : ℂ) (3 / 4) ⊆ ball (0 : ℂ) (7 / 8) :=
    closedBall_subset_ball (by norm_num)
  have h71 : ball (0 : ℂ) (3 / 4) ⊆ ball (0 : ℂ) (7 / 8) := ball_subset_ball (by norm_num)
  have h31 : closedBall (0 : ℂ) (3 / 4) ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num)
  have hfc : ContinuousAt f 0 := (hfan 0 (mem_ball_self hρ)).continuousAt
  have huc : ∀ i, ∀ z ∈ ball (0 : ℂ) (7 / 8),
      ContinuousAt (fun p : ℂ × BaseModel g n => u i p.1 p.2) (z, 0) := fun i z hz =>
    (huan i (z, 0) ⟨hz, mem_ball_self hρ⟩).continuousAt
  have hfT : Tendsto f (𝓝 0) (𝓝 0) := by
    have h := hfc.tendsto
    rwa [hf0] at h
  have hcompat : ∀ i j, ∀ᶠ s in 𝓝 (0 : BaseModel g n),
      ∀ x ∈ closedBall (0 : ℂ) (3 / 4) ×ˢ closedBall (0 : ℂ) (3 / 4),
        ψ' i x.1 (coord Q c s) = ψ' j x.2 (coord Q c s) → x.2 ∈ ball (0 : ℂ) 1 →
          ψ i (u i x.1 s) (coord F b (f s)) = ψ j (u j x.2 s) (coord F b (f s)) := by
    intro i j
    refine ((isCompact_closedBall (0 : ℂ) (3 / 4)).prod
      (isCompact_closedBall (0 : ℂ) (3 / 4))).eventually_forall_of_forall_eventually
      fun x hx => ?_
    have hx1 : x.1 ∈ ball (0 : ℂ) 1 := h31 hx.1
    have hx2 : x.2 ∈ ball (0 : ℂ) 1 := h31 hx.2
    have m1 : ContinuousAt (fun z : BaseModel g n × (ℂ × ℂ) => (z.2.1, z.1)) (0, x) :=
      (continuous_snd.fst.prod_mk continuous_fst).continuousAt
    have m2 : ContinuousAt (fun z : BaseModel g n × (ℂ × ℂ) => (z.2.2, z.1)) (0, x) :=
      (continuous_snd.snd.prod_mk continuous_fst).continuousAt
    by_cases heq : ψ' i x.1 c = ψ' j x.2 c
    swap
    · have a1 : ContinuousAt (fun z : BaseModel g n × (ℂ × ℂ) => ψ' i z.2.1 (coord Q c z.1))
          (0, x) :=
        ContinuousAt.comp_of_eq (continuousAt_joint Q c hV' hcV' (hψ' i) hx1) m1 rfl
      have a2 : ContinuousAt (fun z : BaseModel g n × (ℂ × ℂ) => ψ' j z.2.2 (coord Q c z.1))
          (0, x) :=
        ContinuousAt.comp_of_eq (continuousAt_joint Q c hV' hcV' (hψ' j) hx2) m2 rfl
      have hne : (ψ' i x.1 (coord Q c 0), ψ' j x.2 (coord Q c 0)) ∈ (diagonal Q.T)ᶜ := by
        rw [coord_zero]
        exact heq
      have a3 := (a1.prod a2).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)
      filter_upwards [a3] with z hz h
      exact absurd h hz
    · have hb := hbwd i j x.1 hx1 x.2 hx2 heq
      have hmem : ψ i x.1 b ∈ W j := by
        rw [hb]
        exact (hprod j x.2 hx2 b hbV).1
      have hgx : φ j (ψ i x.1 b) = x.2 := by
        rw [hb]
        exact (hprod j x.2 hx2 b hbV).2.2
      have hov : IsOpen (D.overlap (4 / 5) i j) := by
        have hs : D.overlap (4 / 5) i j = ball (0 : ℂ) (4 / 5) ∩
            (D.Ω i j ∩ (fun z => D.g i j z 0) ⁻¹' ball (0 : ℂ) (4 / 5)) := rfl
        rw [hs]
        refine isOpen_ball.inter (ContinuousOn.isOpen_inter_preimage ?_ (D.isOpen i j)
          isOpen_ball)
        intro z hz
        exact (ContinuousAt.comp_of_eq (D.analytic i j z hz).continuousAt
          (continuous_id.prod_mk continuous_const).continuousAt rfl).continuousWithinAt
      have hxov : x.1 ∈ D.overlap (4 / 5) i j := by
        refine ⟨closedBall_subset_ball (by norm_num) hx.1, ⟨hx1, hmem⟩, ?_⟩
        rw [hg1, hgx]
        exact closedBall_subset_ball (by norm_num) hx.2
      have e1 : ∀ᶠ z : BaseModel g n × (ℂ × ℂ) in 𝓝 (0, x), z.2.1 ∈ D.overlap (4 / 5) i j :=
        (continuous_snd.fst.tendsto ((0 : BaseModel g n), x)).eventually (hov.mem_nhds hxov)
      have e2 : ∀ᶠ z : BaseModel g n × (ℂ × ℂ) in 𝓝 (0, x), z.1 ∈ ball (0 : BaseModel g n) ρ :=
        (continuous_fst.tendsto ((0 : BaseModel g n), x)).eventually
          (isOpen_ball.mem_nhds (mem_ball_self hρ))
      have e3 : ∀ᶠ z : BaseModel g n × (ℂ × ℂ) in 𝓝 (0, x), coord Q c z.1 ∈ V' :=
        (continuous_fst.tendsto ((0 : BaseModel g n), x)).eventually
          ((eventually_coord Q c hV' hcV').mono fun _ h => h.2)
      have e4 : ∀ᶠ z : BaseModel g n × (ℂ × ℂ) in 𝓝 (0, x), coord F b (f z.1) ∈ V :=
        (hfT.comp (continuous_fst.tendsto ((0 : BaseModel g n), x))).eventually
          ((eventually_coord F b hV hbV).mono fun _ h => h.2)
      have e5 : ∀ᶠ z : BaseModel g n × (ℂ × ℂ) in 𝓝 (0, x),
          ψ i (u i z.2.1 z.1) (coord F b (f z.1)) ∈ W j := by
        have a1 : ContinuousAt (fun z : BaseModel g n × (ℂ × ℂ) => u i z.2.1 z.1) (0, x) :=
          ContinuousAt.comp_of_eq (huc i x.1 (h78 hx.1)) m1 rfl
        have a2 : ContinuousAt (fun z : BaseModel g n × (ℂ × ℂ) => f z.1) (0, x) :=
          ContinuousAt.comp_of_eq hfc continuous_fst.continuousAt rfl
        have a3 : ContinuousAt (fun z : BaseModel g n × (ℂ × ℂ) =>
            ψ i (u i z.2.1 z.1) (coord F b (f z.1))) (0, x) :=
          ContinuousAt.comp_of_eq (continuousAt_joint F b hV hbV (hψ i) hx1) (a1.prod a2)
            (by
              change (u i x.1 0, f 0) = (x.1, 0)
              rw [hu0 i x.1 (h78 hx.1), hf0])
        refine a3.preimage_mem_nhds ((hW j).1.mem_nhds ?_)
        change ψ i (u i x.1 0) (coord F b (f 0)) ∈ W j
        rw [hu0 i x.1 (h78 hx.1), hf0, coord_zero]
        exact hmem
      filter_upwards [e1, e2, e3, e4, e5] with z h1 h2 h3 h4 h5 h hz2
      have hg' : D.g' i j z.2.1 z.1 = z.2.2 := by
        change φ' j (ψ' i z.2.1 (coord Q c z.1)) = _
        rw [h]
        exact (hprod' j z.2.2 hz2 _ h3).2.2
      have hc := hcomp i j z.2.1 h1 z.1 h2
      rw [hg'] at hc
      change φ j (ψ i (u i z.2.1 z.1) (coord F b (f z.1))) = u j z.2.2 z.1 at hc
      have hu1' : u i z.2.1 z.1 ∈ ball (0 : ℂ) 1 :=
        hu1 i z.2.1 (ball_subset_ball (by norm_num) h1.1) z.1 h2
      have hinvj := (hinv j _ h5).2
      rw [hc, (hprod i _ hu1' _ h4).2.1] at hinvj
      exact hinvj.symm
  have hall : ∀ᶠ s in 𝓝 (0 : BaseModel g n),
      s ∈ ball (0 : BaseModel g n) ρ ∧
      (s + extChartAt 𝓘(ℂ, BaseModel g n) c c ∈ (extChartAt 𝓘(ℂ, BaseModel g n) c).target ∧
        coord Q c s ∈ V') ∧
      (f s + extChartAt 𝓘(ℂ, BaseModel g n) b b ∈ (extChartAt 𝓘(ℂ, BaseModel g n) b).target ∧
        coord F b (f s) ∈ V) ∧
      ∀ i j, ∀ x ∈ closedBall (0 : ℂ) (3 / 4) ×ˢ closedBall (0 : ℂ) (3 / 4),
        ψ' i x.1 (coord Q c s) = ψ' j x.2 (coord Q c s) → x.2 ∈ ball (0 : ℂ) 1 →
          ψ i (u i x.1 s) (coord F b (f s)) = ψ j (u j x.2 s) (coord F b (f s)) := by
    have a1 : ∀ᶠ s in 𝓝 (0 : BaseModel g n), s ∈ ball (0 : BaseModel g n) ρ :=
      isOpen_ball.mem_nhds (mem_ball_self hρ)
    have a2 := eventually_coord Q c hV' hcV'
    have a3 := hfT.eventually (eventually_coord F b hV hbV)
    have a4 := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hcompat i j
    filter_upwards [a1, a2, a3, a4] with s h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨ρ', hρ', hsub⟩ := Metric.eventually_nhds_iff_ball.1 hall
  let χ : Q.B → BaseModel g n := fun t =>
    extChartAt 𝓘(ℂ, BaseModel g n) c t - extChartAt 𝓘(ℂ, BaseModel g n) c c
  let U : Set Q.B := (extChartAt 𝓘(ℂ, BaseModel g n) c).source ∩ χ ⁻¹' ball 0 ρ'
  have hUo : IsOpen U :=
    ((continuousOn_extChartAt c).sub continuousOn_const).isOpen_inter_preimage
      (isOpen_extChartAt_source c) isOpen_ball
  have hback : ∀ t ∈ U, coord Q c (χ t) = t := fun t ht => by
    unfold coord
    change (extChartAt 𝓘(ℂ, BaseModel g n) c).symm
      (extChartAt 𝓘(ℂ, BaseModel g n) c t - extChartAt 𝓘(ℂ, BaseModel g n) c c +
        extChartAt 𝓘(ℂ, BaseModel g n) c c) = t
    rw [sub_add_cancel]
    exact (extChartAt 𝓘(ℂ, BaseModel g n) c).left_inv ht.1
  have hχ : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω χ U := by
    have h1 : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
        (extChartAt 𝓘(ℂ, BaseModel g n) c) U :=
      contMDiffOn_extChartAt.mono fun t ht => by
        rw [← extChartAt_source 𝓘(ℂ, BaseModel g n)]
        exact ht.1
    exact ((contDiff_id.sub contDiff_const).contMDiff).comp_contMDiffOn h1
  have hfm : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f (ball 0 ρ) :=
    contMDiffOn_iff_contDiffOn.2 fun s hs => (hfan s hs).contDiffAt.contDiffWithinAt
  refine ⟨U, fun t => coord F b (f (χ t)), fun i z t => u i z (χ t), hUo, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨mem_extChartAt_source c, ?_⟩
    change χ c ∈ ball 0 ρ'
    simp only [χ, sub_self]
    exact mem_ball_self hρ'
  · intro t ht
    have h := (hsub _ ht.2).2.1.2
    rwa [hback t ht] at h
  · change coord F b (f (χ c)) = b
    simp only [χ, sub_self, hf0, coord_zero]
  · exact fun t ht => (hsub _ ht.2).2.2.1.2
  · have h1 : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (fun t => f (χ t)) U :=
      hfm.comp hχ fun t ht => (hsub _ ht.2).1
    exact (contMDiffOn_coord F b).comp h1 fun t ht => (hsub _ ht.2).2.2.1.1
  · intro i
    have h1 : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
        (fun p : ℂ × BaseModel g n => u i p.1 p.2)
        (ball (0 : ℂ) (7 / 8) ×ˢ ball (0 : BaseModel g n) ρ) :=
      contMDiffOn_prod_of fun p hp => (huan i p hp).contDiffAt.contDiffWithinAt
    exact h1.comp (contMDiffOn_fst.prod_mk (hχ.comp contMDiffOn_snd fun p hp => hp.2))
      fun p hp => ⟨h71 hp.1, (hsub _ hp.2.2).1⟩
  · exact fun i z hz t ht => hu1 i z (h71 hz) _ (hsub _ ht.2).1
  · intro i z hz
    change u i z (χ c) = z
    simp only [χ, sub_self]
    exact hu0 i z (h71 hz)
  · exact fun k i hk _ t ht => hum i ⟨k, hk⟩ _ (hsub _ ht.2).1
  · intro i j z hz z' hz' t ht h
    refine (hsub _ ht.2).2.2.2 i j (z, z') ⟨ball_subset_closedBall hz,
      ball_subset_closedBall hz'⟩ ?_ (ball_subset_ball (by norm_num) hz')
    rw [hback t ht]
    exact h

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

end
