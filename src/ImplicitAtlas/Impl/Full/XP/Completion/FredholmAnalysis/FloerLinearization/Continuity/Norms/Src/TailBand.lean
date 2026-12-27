import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src.Setup
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src.Patch
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src.TailFar
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic

/-!
# Source-norm continuity on the bounded tail band and full tail (C.13)

Combines the far-tail estimate (`TailFar.lean`) with a finite ball cover of the bounded band
`[0, 1] × [N₀, R_far + 1]` using the local multiplier continuity hypothesis `hl` to obtain full
continuity of each source tail norm `floerTailNorm k δ c₀.cut` at `x₁ ∈ U`.
-/

noncomputable section

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter Metric Set
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src

/-! ### Reflection and algebraic helpers -/

theorem reflectAt_false_eq_refl1 (y : PlaneCoord) :
    reflectAt false y = FloerEndMap.Tube.refl1 y := by
  ext i
  fin_cases i
  · simp [reflectAt, planeDir, FloerEndMap.Tube.refl1_zero]
  · simp [reflectAt, planeDir, FloerEndMap.Tube.refl1_one]
    ring

theorem continuous_reflectAt (b : Bool) : Continuous (reflectAt b) := by
  cases b
  · have h : reflectAt false = fun y => FloerEndMap.Tube.refl1 y :=
      funext reflectAt_false_eq_refl1
    rw [h]
    exact FloerEndMap.Tube.refl1.continuous
  · have h : reflectAt true = id := funext fun _ => rfl
    rw [h]
    exact continuous_id

theorem isOpen_preimage_reflectAt (b : Bool) {U : Set PlaneCoord} (hU : IsOpen U) :
    IsOpen (reflectAt b ⁻¹' U) :=
  hU.preimage (continuous_reflectAt b)

theorem isRelCompact_preimage_reflectAt (b : Bool) {V U : Set PlaneCoord}
    (hVU : IsChartRelCompact V U) :
    IsChartRelCompact (reflectAt b ⁻¹' V) (reflectAt b ⁻¹' U) := by
  let hhomeo : Homeomorph PlaneCoord PlaneCoord :=
    { toFun := reflectAt b
      invFun := reflectAt b
      left_inv := reflectAt_reflectAt b
      right_inv := reflectAt_reflectAt b
      continuous_toFun := continuous_reflectAt b
      continuous_invFun := continuous_reflectAt b }
  have hfn : (hhomeo : PlaneCoord → PlaneCoord) = reflectAt b := rfl
  have hcl : closure (hhomeo ⁻¹' V) = hhomeo ⁻¹' closure V :=
    (hhomeo.preimage_closure V).symm
  refine ⟨?_, ?_⟩
  · rw [← hfn, hcl]
    exact hhomeo.isCompact_preimage.2 hVU.1
  · rw [← hfn, hcl]
    exact Set.preimage_mono hVU.2

theorem enorm_reflectAt_le (b : Bool) {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} (f : PlaneCoord → ℝ) :
    chartSobolevENorm (reflectAt b ⁻¹' U) k 2 (fun y => f (reflectAt b y)) ≤
      chartSobolevENorm U k 2 f := by
  cases b
  · have hfun : (fun y => f (reflectAt false y)) = fun y => f (FloerEndMap.Tube.refl1 y) :=
      funext fun y => congrArg f (reflectAt_false_eq_refl1 y)
    have hset : reflectAt false ⁻¹' U = FloerEndMap.Tube.refl1 ⁻¹' U := by
      ext y; simp [reflectAt_false_eq_refl1]
    rw [hfun, hset]
    exact FloerEndMap.Topo.enorm_refl_le hU f
  · simp only [reflectAt, ↓reduceIte, preimage_id_eq]
    exact le_rfl

theorem preimage_reflectAt_invol (b : Bool) (U : Set PlaneCoord) :
    reflectAt b ⁻¹' (reflectAt b ⁻¹' U) = U := by
  ext y
  simp [reflectAt_reflectAt]

theorem outward_reflect_eq {T : FloerTarget} {p q : FloerEnd T}
    (u : FloerCylinderMap T p q) (b : Bool) (y : PlaneCoord) :
    u.outward true (reflectAt b y) = u.outward b y := by
  cases b
  · unfold FloerCylinderMap.outward reflectAt
    have h0 : (y - (2 * y 1) • planeDir 1 : PlaneCoord) 0 = y 0 := by simp [planeDir]
    have h1 : (y - (2 * y 1) • planeDir 1 : PlaneCoord) 1 = -(y 1) := by
      simp [planeDir]; ring
    simp only [Bool.false_eq_true, ↓reduceIte, h0, h1, neg_neg]
  · rfl

theorem ennreal_sum_sq_le_sq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ≥0∞) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hexp : (a i + ∑ j ∈ s, a j) ^ 2 =
        a i ^ 2 + (∑ j ∈ s, a j) ^ 2 + (a i * ∑ j ∈ s, a j + (∑ j ∈ s, a j) * a i) := by
      simp only [sq]
      ring
    rw [hexp]
    exact (add_le_add_left ih _).trans le_self_add

/-! ### Smooth band multiplier map `tailBandPhi` -/

def tailBandDom {T : FloerTarget} {orb : FloerEnd T}
    (tr : FloerRealTransport T) (A : FloerTube orb) (p₁ p₂ : T.M)
    {d : ℕ} (fr : T.E ≃L[ℝ] (Fin d → ℝ)) : Set (ℝ × (Fin (d + d) → ℝ)) :=
  {z | fr.symm (tailToV₁ d z.2) ∈ (extChartAt T.I p₁).target ∧
       fr.symm (tailToV₂ d z.2) ∈ (extChartAt T.I p₂).target ∧
       (extChartAt T.I p₂).symm (fr.symm (tailToV₂ d z.2)) ∈ A.image (z.1 : FloerTime) ∧
       ((extChartAt T.I p₁).symm (fr.symm (tailToV₁ d z.2)),
        (extChartAt T.I p₂).symm (fr.symm (tailToV₂ d z.2))) ∈ tr.diagNbhd}

def tailBandPhi {T : FloerTarget} {orb : FloerEnd T}
    (tr : FloerRealTransport T) (A : FloerTube orb) (p₁ p₂ : T.M)
    {d : ℕ} (fr : T.E ≃L[ℝ] (Fin d → ℝ))
    (z : ℝ × (Fin (d + d) → ℝ)) : (Fin d → ℝ) →L[ℝ] (Fin A.n → ℝ) :=
  let w₁ : T.M := (extChartAt T.I p₁).symm (fr.symm (tailToV₁ d z.2))
  let w₂ : T.M := (extChartAt T.I p₂).symm (fr.symm (tailToV₂ d z.2))
  (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z.1 : FloerTime)) w₂).comp
    ((tr.map w₁ w₂).comp ((T.fromCoords p₁ w₁).comp fr.symm.toContinuousLinearMap))

theorem isOpen_tailBandDom {T : FloerTarget} {orb : FloerEnd T}
    (tr : FloerRealTransport T) (A : FloerTube orb) (p₁ p₂ : T.M)
    {d : ℕ} (fr : T.E ≃L[ℝ] (Fin d → ℝ)) :
    IsOpen (tailBandDom tr A p₁ p₂ fr) := by
  letI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let e₁ : ℝ × (Fin (d + d) → ℝ) → T.E := fun z => fr.symm (tailToV₁ d z.2)
  let e₂ : ℝ × (Fin (d + d) → ℝ) → T.E := fun z => fr.symm (tailToV₂ d z.2)
  have he₁ : Continuous e₁ :=
    fr.symm.continuous.comp (continuous_fst.comp ((pairEquiv d).symm.continuous.comp continuous_snd))
  have he₂ : Continuous e₂ :=
    fr.symm.continuous.comp (continuous_snd.comp ((pairEquiv d).symm.continuous.comp continuous_snd))
  let U12 : Set (ℝ × (Fin (d + d) → ℝ)) :=
    {z | e₁ z ∈ (extChartAt T.I p₁).target ∧ e₂ z ∈ (extChartAt T.I p₂).target}
  have hU12 : IsOpen U12 :=
    ((isOpen_extChartAt_target p₁).preimage he₁).inter
      ((isOpen_extChartAt_target p₂).preimage he₂)
  have hw₁ : ContinuousOn (fun z => (extChartAt T.I p₁).symm (e₁ z)) U12 :=
    (continuousOn_extChartAt_symm p₁).comp he₁.continuousOn fun _ h => h.1
  have hw₂ : ContinuousOn (fun z => (extChartAt T.I p₂).symm (e₂ z)) U12 :=
    (continuousOn_extChartAt_symm p₂).comp he₂.continuousOn fun _ h => h.2
  have hU_img : IsOpen (U12 ∩ (fun z => (z.1, (extChartAt T.I p₂).symm (e₂ z))) ⁻¹'
      {w : ℝ × T.M | w.2 ∈ A.image (w.1 : FloerTime)}) :=
    (continuous_fst.continuousOn.prod hw₂).isOpen_inter_preimage hU12 A.openImage
  have hU_diag : IsOpen (U12 ∩ (fun z => ((extChartAt T.I p₁).symm (e₁ z),
      (extChartAt T.I p₂).symm (e₂ z))) ⁻¹' tr.diagNbhd) :=
    (hw₁.prod hw₂).isOpen_inter_preimage hU12 tr.isOpen_diagNbhd
  have hEq : tailBandDom tr A p₁ p₂ fr =
      (U12 ∩ (fun z => (z.1, (extChartAt T.I p₂).symm (e₂ z))) ⁻¹'
        {w : ℝ × T.M | w.2 ∈ A.image (w.1 : FloerTime)}) ∩
      (U12 ∩ (fun z => ((extChartAt T.I p₁).symm (e₁ z),
        (extChartAt T.I p₂).symm (e₂ z))) ⁻¹' tr.diagNbhd) := by
    ext z; simp [tailBandDom, U12, e₁, e₂]; tauto
  rw [hEq]
  exact hU_img.inter hU_diag

theorem contDiffOn_tailBandPhi {T : FloerTarget} {orb : FloerEnd T}
    (tr : FloerRealTransport T) (A : FloerTube orb) (p₁ p₂ : T.M)
    {d : ℕ} (fr : T.E ≃L[ℝ] (Fin d → ℝ)) :
    ContDiffOn ℝ ∞ (tailBandPhi tr A p₁ p₂ fr) (tailBandDom tr A p₁ p₂ fr) := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  intro z₀ hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  let e₁ : ℝ × (Fin (d + d) → ℝ) → T.E := fun z => fr.symm (tailToV₁ d z.2)
  let e₂ : ℝ × (Fin (d + d) → ℝ) → T.E := fun z => fr.symm (tailToV₂ d z.2)
  have he₁ : ContDiff ℝ ∞ e₁ :=
    fr.symm.contDiff.comp (contDiff_fst.comp ((pairEquiv d).symm.contDiff.comp contDiff_snd))
  have he₂ : ContDiff ℝ ∞ e₂ :=
    fr.symm.contDiff.comp (contDiff_snd.comp ((pairEquiv d).symm.contDiff.comp contDiff_snd))
  let w₁₀ : T.M := (extChartAt T.I p₁).symm (e₁ z₀)
  let w₂₀ : T.M := (extChartAt T.I p₂).symm (e₂ z₀)
  have hw₁₀_src : w₁₀ ∈ (extChartAt T.I p₁).source :=
    (extChartAt T.I p₁).map_target hz₀.1
  have hw₂₀_src : w₂₀ ∈ (extChartAt T.I p₂).source :=
    (extChartAt T.I p₂).map_target hz₀.2.1
  obtain ⟨V₁, V₂, hV₁o, hV₂o, hw₁V₁, hw₂V₂, htr_smooth⟩ :=
    tr.smooth_in_charts w₁₀ w₂₀ hz₀.2.2.2 p₁ p₂ hw₁₀_src hw₂₀_src
  have he₁_eq : extChartAt T.I p₁ w₁₀ = e₁ z₀ :=
    (extChartAt T.I p₁).right_inv hz₀.1
  have he₂_eq : extChartAt T.I p₂ w₂₀ = e₂ z₀ :=
    (extChartAt T.I p₂).right_inv hz₀.2.1
  rw [he₁_eq] at hw₁V₁
  rw [he₂_eq] at hw₂V₂
  have hL₁ : ContDiffAt ℝ ∞
      (fun _ : ℝ × (Fin (d + d) → ℝ) => fr.symm.toContinuousLinearMap) z₀ :=
    contDiffAt_const
  have hL₂ : ContDiffAt ℝ ∞
      (fun z : ℝ × (Fin (d + d) → ℝ) =>
        let w₁ := (extChartAt T.I p₁).symm (e₁ z)
        let w₂ := (extChartAt T.I p₂).symm (e₂ z)
        (T.toCoords p₂ w₂).comp ((tr.map w₁ w₂).comp (T.fromCoords p₁ w₁))) z₀ := by
    have htr' : ContDiffAt ℝ ∞
        (fun p : T.E × T.E =>
          let w₁ := (extChartAt T.I p₁).symm p.1
          let w₂ := (extChartAt T.I p₂).symm p.2
          (T.toCoords p₂ w₂).comp ((tr.map w₁ w₂).comp (T.fromCoords p₁ w₁)))
        (e₁ z₀, e₂ z₀) :=
      htr_smooth.contDiffAt ((hV₁o.prod hV₂o).mem_nhds ⟨hw₁V₁, hw₂V₂⟩)
    exact htr'.comp z₀ (he₁.contDiffAt.prod he₂.contDiffAt)
  have hL₃ : ContDiffAt (F := T.E →L[ℝ] (Fin A.n → ℝ)) ℝ ∞
      (fun z : ℝ × (Fin (d + d) → ℝ) =>
        ((mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z.1 : FloerTime))
          ((extChartAt T.I p₂).symm (e₂ z))).comp
          (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I p₂).symm (e₂ z)) :
          T.E →L[ℝ] (Fin A.n → ℝ))) z₀ :=
    (contDiffAt_log_comp_fromCoords A p₂ hz₀.2.1 hz₀.2.2.1).comp z₀
      (contDiffAt_fst.prod he₂.contDiffAt)
  refine (hL₃.clm_comp (hL₂.clm_comp hL₁)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_tailBandDom tr A p₁ p₂ fr).mem_nhds hz₀] with z hz
  ext1 v
  let w₁ : T.M := (extChartAt T.I p₁).symm (e₁ z)
  let w₂ : T.M := (extChartAt T.I p₂).symm (e₂ z)
  have hw₂_src : w₂ ∈ (extChartAt T.I p₂).source :=
    (extChartAt T.I p₂).map_target hz.2.1
  have he₂_z : extChartAt T.I p₂ w₂ = e₂ z :=
    (extChartAt T.I p₂).right_inv hz.2.1
  have hfc2 : ∀ w : T.E, (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I p₂).symm (e₂ z))
      (T.toCoords p₂ w₂ w) = w := fun w => by
    have hid : ((extChartAt T.I p₂).symm ∘ extChartAt T.I p₂) =ᶠ[𝓝 w₂] id := by
      filter_upwards [(isOpen_extChartAt_source p₂).mem_nhds hw₂_src] with y hy
      exact (extChartAt T.I p₂).left_inv hy
    have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    have hd1 := mdifferentiableAt_extChartAt (I := T.I) (x := p₂)
      (by simpa [extChartAt_source] using hw₂_src)
    have hd2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I p₂).symm (extChartAt T.I p₂ w₂) :=
      ((contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) p₂).contMDiffAt
        ((isOpen_extChartAt_target p₂).mem_nhds ((extChartAt T.I p₂).map_source hw₂_src))).mdifferentiableAt hone
    have hD := hid.mfderiv_eq (I := T.I) (I' := T.I)
    rw [mfderiv_comp w₂ hd2 hd1, mfderiv_id, he₂_z] at hD
    exact DFunLike.congr_fun hD w
  change (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z.1 : FloerTime)) w₂)
      (tr.map w₁ w₂ (T.fromCoords p₁ w₁ (fr.symm v))) =
    (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z.1 : FloerTime)) w₂)
      ((mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I p₂).symm (e₂ z))
        (T.toCoords p₂ w₂ (tr.map w₁ w₂ (T.fromCoords p₁ w₁ (fr.symm v)))))
  exact congrArg _ (hfc2 _).symm

/-! ### Pointwise band transport identity -/

theorem tailBand_diff_pointwise {T : FloerTarget} {p q : FloerEnd T}
    {P₀ : FloerCylinderPath T p q} {u₀ : FloerCylinderMap T p q}
    {k : ℕ} {δ : ℝ} (hs₀ : P₀.admissible k δ)
    (hw₀ : IsFloerWeightedMap ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩)
    {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization
      ⟨⟨⟨T, p, q, P₀, u₀, k, δ, hs₀⟩, hw₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩ U)
    (b : Bool) (A : FloerTube (floerOrbitAt p q b)) (p₁ p₂ : T.M)
    {d : ℕ} (fr : T.E ≃L[ℝ] (Fin d → ℝ))
    (x' : U) (ξ : FloerAlong ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩) (y : PlaneCoord)
    (hu₀_src : u₀.outward b y ∈ (extChartAt T.I p₁).source)
    (hux_src : x'.1.castMap.outward b y ∈ (extChartAt T.I p₂).source) :
    let ζ : PlaneCoord → T.E := fun w =>
      x'.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x') ξ w)
    tailBandPhi g.transport A p₁ p₂ fr
      (y 0, pairEquiv d
        (u₀.coord p₁ fr (reflectAt b y), x'.1.castMap.coord p₂ fr (reflectAt b y)))
      (fr (T.toCoords p₁ (u₀.outward b y) (ξ (reflectAt b y)))) =
      castTubeExpr x'.1.castMap b A ζ y := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let t : FloerTime := (y 0 : FloerTime)
  let u : T.M := u₀.outward b y
  let ux : T.M := x'.1.castMap.outward b y
  have ho₀ : u₀.outward true (reflectAt b y) = u := outward_reflect_eq u₀ b y
  have hox : x'.1.castMap.outward true (reflectAt b y) = ux :=
    outward_reflect_eq x'.1.castMap b y
  have hcoord₀ : u₀.coord p₁ fr (reflectAt b y) = fr (extChartAt T.I p₁ u) := by
    unfold FloerCylinderMap.coord
    rw [ho₀]
  have hcoordx : x'.1.castMap.coord p₂ fr (reflectAt b y) = fr (extChartAt T.I p₂ ux) := by
    unfold FloerCylinderMap.coord
    rw [hox]
  have hl₁ : (extChartAt T.I p₁).symm (fr.symm (u₀.coord p₁ fr (reflectAt b y))) = u := by
    rw [hcoord₀, fr.symm_apply_apply, (extChartAt T.I p₁).left_inv hu₀_src]
  have hl₂ : (extChartAt T.I p₂).symm (fr.symm (x'.1.castMap.coord p₂ fr (reflectAt b y))) = ux := by
    rw [hcoordx, fr.symm_apply_apply, (extChartAt T.I p₂).left_inv hux_src]
  have hinv : T.fromCoords p₁ u (T.toCoords p₁ u (ξ (reflectAt b y))) = ξ (reflectAt b y) := by
    have hid : ((extChartAt T.I p₁).symm ∘ extChartAt T.I p₁) =ᶠ[𝓝 u] id := by
      filter_upwards [(isOpen_extChartAt_source p₁).mem_nhds hu₀_src] with w hw
      exact (extChartAt T.I p₁).left_inv hw
    have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    have hd1 := mdifferentiableAt_extChartAt (I := T.I) (x := p₁)
      (by simpa [extChartAt_source] using hu₀_src)
    have hd2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I p₁).symm (extChartAt T.I p₁ u) :=
      ((contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) p₁).contMDiffAt
        ((isOpen_extChartAt_target p₁).mem_nhds ((extChartAt T.I p₁).map_source hu₀_src))).mdifferentiableAt hone
    have hD := hid.mfderiv_eq (I := T.I) (I' := T.I)
    rw [mfderiv_comp u hd2 hd1, mfderiv_id] at hD
    exact DFunLike.congr_fun hD (ξ (reflectAt b y))
  have htr : x'.1.targetEquiv
      (floerTransportSection (g.toTrivialization.srcTransport x') ξ (reflectAt b y)) =
      g.transport.map u ux (ξ (reflectAt b y)) := by
    have h1 := g.srcTransport_eq x' (reflectAt b y) (ξ (reflectAt b y))
    change x'.1.targetEquiv (g.toTrivialization.srcTransport x' (reflectAt b y) (ξ (reflectAt b y))) = _
    rw [h1]
    dsimp only [FloerParameterFiber.targetEquiv, floerTargetEquiv,
      ContinuousLinearEquiv.refl_apply]
    change g.transport.map (u₀.outward true (reflectAt b y))
      (x'.1.castMap.outward true (reflectAt b y)) (ξ (reflectAt b y)) =
      g.transport.map u ux (ξ (reflectAt b y))
    rw [ho₀, hox]
  have hsymm : (pairEquiv d).symm (pairEquiv d
      (u₀.coord p₁ fr (reflectAt b y), x'.1.castMap.coord p₂ fr (reflectAt b y))) =
      (u₀.coord p₁ fr (reflectAt b y), x'.1.castMap.coord p₂ fr (reflectAt b y)) :=
    (pairEquiv d).symm_apply_apply _
  dsimp only [tailBandPhi, tailToV₁, tailToV₂, castTubeExpr]
  rw [hsymm]
  change (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t)
      ((extChartAt T.I p₂).symm (fr.symm (x'.1.castMap.coord p₂ fr (reflectAt b y)))))
    (g.transport.map
      ((extChartAt T.I p₁).symm (fr.symm (u₀.coord p₁ fr (reflectAt b y))))
      ((extChartAt T.I p₂).symm (fr.symm (x'.1.castMap.coord p₂ fr (reflectAt b y))))
      (T.fromCoords p₁ ((extChartAt T.I p₁).symm (fr.symm (u₀.coord p₁ fr (reflectAt b y))))
        (fr.symm (fr (T.toCoords p₁ u (ξ (reflectAt b y))))))) =
    (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) ux)
      (x'.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x') ξ (reflectAt b y)))
  rw [hl₁, hl₂, fr.symm_apply_apply, htr]
  exact congrArg (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) ux)
    (congrArg (g.transport.map u ux) hinv)

/-! ### Single-ball estimate on the bounded band -/

private theorem tail_band_ball_estimate {T : FloerTarget} {p q : FloerEnd T}
    {P₀ : FloerCylinderPath T p q} {u₀ : FloerCylinderMap T p q}
    {k : ℕ} {δ : ℝ} (hs₀ : P₀.admissible k δ)
    (hw₀ : IsFloerWeightedMap ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩)
    {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization
      ⟨⟨⟨T, p, q, P₀, u₀, k, δ, hs₀⟩, hw₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩ U)
    (x₁ : U) (b : Bool) (p₁ p₂ : T.M) {d : ℕ} (fr : T.E ≃L[ℝ] (Fin d → ℝ))
    {V U_mid U_big : Set PlaneCoord}
    (hV_open : IsOpen V) (hU_mid_open : IsOpen U_mid) (hU_big_open : IsOpen U_big)
    (hV_sub_mid : V ⊆ U_mid) (hU_mid_sub_big : U_mid ⊆ U_big)
    (hu₀_inMid : u₀.inPatch p₁ (reflectAt b ⁻¹' U_mid))
    (hu₁_inBig : x₁.1.castMap.inPatch p₂ (reflectAt b ⁻¹' U_big))
    {r C_ext C_emb η₁ η ε_b : ℝ}
    (hε_b : 0 < ε_b) (hr : 0 < r) (hC_ext_nn : 0 ≤ C_ext) (hC_emb : 0 < C_emb)
    (hη₁ : 0 < η₁) (hη_nn : 0 ≤ η)
    (hη_le₁ : η ≤ η₁ / ((d : ℝ) + 1)) (hη_le₂ : η ≤ r / (C_emb + 1))
    (P_mid : FloerPatch ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩)
    (hP_reg : P_mid.region = reflectAt b ⁻¹' U_mid)
    (hP_dim : P_mid.dim = d)
    (hP_expr : ∀ (ξ : FloerAlong ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩) (y : PlaneCoord) (a : Fin d),
      P_mid.expr ξ (reflectAt b y) (a.cast hP_dim.symm) =
        fr (T.toCoords p₁ (u₀.outward b y) (ξ (reflectAt b y))) a)
    (hC_ext : ∀ (ξ : FloerAlong ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩),
      ξ ∈ g.toTrivialization.srcRef.choice.sourceCarrier →
      IsChartSobolevVec P_mid.region k 2 (P_mid.expr ξ) ∧
      chartSobolevNormVec P_mid.region k 2 (P_mid.expr ξ) ≤
        C_ext * g.toTrivialization.srcRef.choice.sourceNorm ξ)
    (hemb : ∀ f : PlaneCoord → ℝ, ContinuousOn f U_big → ∀ ε' : ℝ, 0 ≤ ε' →
      chartSobolevENorm U_big k 2 f ≤ ENNReal.ofReal ε' → ∀ y ∈ U_mid, |f y| ≤ C_emb * ε')
    (K : Set (ℝ × (Fin (d + d) → ℝ)))
    (hK_thick : ∀ z₁ z₂ : ℝ × (Fin (d + d) → ℝ),
      (∃ y ∈ closure U_mid,
        (y 0, pairEquiv d
          (u₀.coord p₁ fr (reflectAt b y), x₁.1.castMap.coord p₂ fr (reflectAt b y))) = z₂) →
      dist z₁ z₂ ≤ r → z₁ ∈ K)
    (hloc_mult :
      let c₀ := g.toTrivialization.srcRef.choice
      let A := c₀.tube b
      let f₁ : PlaneCoord → Fin (d + d) → ℝ := fun y =>
        pairEquiv d (u₀.coord p₁ fr (reflectAt b y), x₁.1.castMap.coord p₂ fr (reflectAt b y))
      let R : ℝ≥0∞ := ∑ i : Fin (d + d), chartSobolevENorm U_mid k 2 (fun y => f₁ y i)
      ∀ (f f₁' : PlaneCoord → Fin (d + d) → ℝ) (g' : PlaneCoord → Fin d → ℝ),
        ContinuousOn f U_mid → ContinuousOn f₁' U_mid →
        (∀ y ∈ U_mid, (y 0, f y) ∈ K) → (∀ y ∈ U_mid, (y 0, f₁' y) ∈ K) →
        (∑ i, chartSobolevENorm U_mid k 2 (fun y => f₁' y i)) ≤ R →
        (∑ i, chartSobolevENorm U_mid k 2 (fun y => f y i - f₁' y i)) ≤ ENNReal.ofReal η₁ →
        (∀ i, IsChartSobolev U_mid k 2 (fun y => g' y i)) →
        (∀ j, IsChartSobolev V k 2
          (fun y => (tailBandPhi g.transport A p₁ p₂ fr (y 0, f y) -
                     tailBandPhi g.transport A p₁ p₂ fr (y 0, f₁' y)) (g' y) j)) ∧
        (∑ j, chartSobolevENorm V k 2
          (fun y => (tailBandPhi g.transport A p₁ p₂ fr (y 0, f y) -
                     tailBandPhi g.transport A p₁ p₂ fr (y 0, f₁' y)) (g' y) j)) ≤
          ENNReal.ofReal (ε_b / (C_ext + 1)) * ∑ i, chartSobolevENorm U_mid k 2 (fun y => g' y i))
    (x : U) (hxO : x.1 ∈ fiberCoreSet x₁.1.castMap p₂ (reflectAt b ⁻¹' U_big) d fr η)
    (ξ : FloerAlong ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩)
    (hξ : ξ ∈ g.toTrivialization.srcRef.choice.sourceCarrier) :
    let c₀ := g.toTrivialization.srcRef.choice
    let A := c₀.tube b
    let ζx : PlaneCoord → T.E := fun y =>
      x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
    let ζ₁ : PlaneCoord → T.E := fun y =>
      x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
    ∑ i : Fin A.n, chartSobolevENorm V k 2
      (fun y => (castTubeExpr x.1.castMap b A ζx y - castTubeExpr x₁.1.castMap b A ζ₁ y) i) ≤
      ENNReal.ofReal (ε_b * c₀.sourceNorm ξ) := by
  let c₀ := g.toTrivialization.srcRef.choice
  let A := c₀.tube b
  let u₁ := x₁.1.castMap
  let u_x := x.1.castMap
  have hux_inBig : u_x.inPatch p₂ (reflectAt b ⁻¹' U_big) := hxO.1
  have hux_inMid : u_x.inPatch p₂ (reflectAt b ⁻¹' U_mid) := fun y hy =>
    hux_inBig (closure_mono (preimage_mono hU_mid_sub_big) hy)
  have hu₁_inMid : u₁.inPatch p₂ (reflectAt b ⁻¹' U_mid) := fun y hy =>
    hu₁_inBig (closure_mono (preimage_mono hU_mid_sub_big) hy)
  have hcont_coord : ∀ (u : FloerCylinderMap T p q) (q' : T.M) (W' : Set PlaneCoord),
      u.inPatch q' (reflectAt b ⁻¹' W') →
      ContinuousOn (fun y => u.coord q' fr (reflectAt b y)) W' := by
    intro u q' W' hin
    have h1 : ContinuousOn (fun y => extChartAt T.I q' (u.outward true (reflectAt b y))) W' :=
      (continuousOn_extChartAt q').comp
        ((FloerEndMap.Tube.outward_cont u true).comp (continuous_reflectAt b)).continuousOn
        fun y hy => hin (subset_closure (by simp only [mem_preimage, reflectAt_reflectAt]; exact hy))
    exact fr.continuous.comp_continuousOn h1
  let f₁ : PlaneCoord → Fin (d + d) → ℝ := fun y =>
    pairEquiv d (u₀.coord p₁ fr (reflectAt b y), u₁.coord p₂ fr (reflectAt b y))
  let f_x : PlaneCoord → Fin (d + d) → ℝ := fun y =>
    pairEquiv d (u₀.coord p₁ fr (reflectAt b y), u_x.coord p₂ fr (reflectAt b y))
  have hf₁_cont : ContinuousOn f₁ U_mid :=
    (pairEquiv d).continuous.comp_continuousOn
      ((hcont_coord u₀ p₁ U_mid hu₀_inMid).prod (hcont_coord u₁ p₂ U_mid hu₁_inMid))
  have hfx_cont : ContinuousOn f_x U_mid :=
    (pairEquiv d).continuous.comp_continuousOn
      ((hcont_coord u₀ p₁ U_mid hu₀_inMid).prod (hcont_coord u_x p₂ U_mid hux_inMid))
  have hf₁_inK : ∀ y ∈ U_mid, (y 0, f₁ y) ∈ K := fun y hy =>
    hK_thick _ _ ⟨y, subset_closure hy, rfl⟩ (by rw [dist_self]; exact hr.le)
  have hdiff_big : ∀ a : Fin d,
      chartSobolevENorm U_big k 2
        (fun y => u_x.coord p₂ fr (reflectAt b y) a - u₁.coord p₂ fr (reflectAt b y) a) ≤
        ENNReal.ofReal η := by
    intro a
    have h1 := enorm_reflectAt_le b (isOpen_preimage_reflectAt b hU_big_open) (k := k)
      (fun y => u_x.coord p₂ fr y a - u₁.coord p₂ fr y a)
    rw [preimage_reflectAt_invol] at h1
    exact h1.trans (hxO.2 a).le
  have hfx_inK : ∀ y ∈ U_mid, (y 0, f_x y) ∈ K := by
    intro y hy
    refine hK_thick (y 0, f_x y) (y 0, f₁ y) ⟨y, subset_closure hy, rfl⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, norm_pairEquiv_sub]
    have hle_pi : ‖u_x.coord p₂ fr (reflectAt b y) - u₁.coord p₂ fr (reflectAt b y)‖ ≤ r := by
      rw [pi_norm_le_iff_of_nonneg hr.le]
      intro a
      have hcont_a : ContinuousOn
          (fun w => u_x.coord p₂ fr (reflectAt b w) a - u₁.coord p₂ fr (reflectAt b w) a) U_big :=
        ((continuous_apply a).comp_continuousOn (hcont_coord u_x p₂ U_big hux_inBig)).sub
          ((continuous_apply a).comp_continuousOn (hcont_coord u₁ p₂ U_big hu₁_inBig))
      have habs := hemb _ hcont_a η hη_nn (hdiff_big a) y hy
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have hmul : C_emb * η ≤ r := by
        calc C_emb * η ≤ C_emb * (r / (C_emb + 1)) :=
              mul_le_mul_of_nonneg_left hη_le₂ hC_emb.le
          _ = r * (C_emb / (C_emb + 1)) := by ring
          _ ≤ r * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hr.le
          _ = r := mul_one r
      exact habs.trans hmul
    simpa [sub_self, norm_zero, max_eq_right (norm_nonneg _)] using hle_pi
  have hdiff_sum : (∑ i : Fin (d + d),
      chartSobolevENorm U_mid k 2 (fun y => f_x y i - f₁ y i)) ≤ ENNReal.ofReal η₁ := by
    rw [Fin.sum_univ_add]
    have hleft : (∑ a : Fin d, chartSobolevENorm U_mid k 2
        (fun y => f_x y (Fin.castAdd d a) - f₁ y (Fin.castAdd d a))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have h0 : (fun y => f_x y (Fin.castAdd d a) - f₁ y (Fin.castAdd d a)) = fun _ => 0 := by
        funext y; simp only [f_x, f₁, pairEquiv_apply_castAdd, sub_self]
      rw [h0]
      exact FloerEndMap.Topo.enorm_zero U_mid
    rw [hleft, zero_add]
    have hright : (∑ a : Fin d, chartSobolevENorm U_mid k 2
        (fun y => f_x y (Fin.natAdd d a) - f₁ y (Fin.natAdd d a))) ≤
        ∑ _a : Fin d, ENNReal.ofReal η := by
      refine Finset.sum_le_sum fun a _ => ?_
      have heq : (fun y => f_x y (Fin.natAdd d a) - f₁ y (Fin.natAdd d a)) =
          fun y => u_x.coord p₂ fr (reflectAt b y) a - u₁.coord p₂ fr (reflectAt b y) a := by
        funext y; simp only [f_x, f₁, pairEquiv_apply_natAdd]
      rw [heq]
      exact (chartSobolevENorm_mono hU_big_open hU_mid_open hU_mid_sub_big _).trans (hdiff_big a)
    refine hright.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (d : ℝ) * η ≤ (d : ℝ) * (η₁ / ((d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hη_le₁ (Nat.cast_nonneg d)
      _ = η₁ * ((d : ℝ) / ((d : ℝ) + 1)) := by ring
      _ ≤ η₁ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hη₁.le
      _ = η₁ := mul_one η₁
  let g_ξ : PlaneCoord → Fin d → ℝ := fun y a =>
    P_mid.expr ξ (reflectAt b y) (a.cast hP_dim.symm)
  have hP_sob := (hC_ext ξ hξ).1
  have hP_norm := (hC_ext ξ hξ).2
  have hg_enorm_le : ∀ a : Fin d,
      chartSobolevENorm U_mid k 2 (fun y => g_ξ y a) ≤
        chartSobolevENorm P_mid.region k 2 (fun y => P_mid.expr ξ y (a.cast hP_dim.symm)) := by
    intro a
    rw [hP_reg]
    have h1 := enorm_reflectAt_le b (isOpen_preimage_reflectAt b hU_mid_open) (k := k)
      (fun y => P_mid.expr ξ y (a.cast hP_dim.symm))
    rw [preimage_reflectAt_invol] at h1
    exact h1
  have hg_sob : ∀ a : Fin d, IsChartSobolev U_mid k 2 (fun y => g_ξ y a) := fun a =>
    FloerEndMap.Topo.exists_jet
      (ne_top_of_le_ne_top
        (chartSobolevENorm_ne_top_of_isChartSobolev (hP_sob (a.cast hP_dim.symm)))
        (hg_enorm_le a))
  have hmult := (hloc_mult f_x f₁ g_ξ hfx_cont hf₁_cont hfx_inK hf₁_inK le_rfl hdiff_sum hg_sob).2
  let ζx : PlaneCoord → T.E := fun y =>
    x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
  let ζ₁ : PlaneCoord → T.E := fun y =>
    x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
  have hcongr : ∀ i : Fin A.n,
      chartSobolevENorm V k 2
        (fun y => (castTubeExpr u_x b A ζx y - castTubeExpr u₁ b A ζ₁ y) i) =
      chartSobolevENorm V k 2
        (fun y => (tailBandPhi g.transport A p₁ p₂ fr (y 0, f_x y) -
                   tailBandPhi g.transport A p₁ p₂ fr (y 0, f₁ y)) (g_ξ y) i) := by
    intro i
    refine FloerEndMap.Topo.enorm_congr ?_
    filter_upwards [ae_restrict_mem hV_open.measurableSet] with y hy
    have hy_mid : y ∈ U_mid := hV_sub_mid hy
    have hu₀_src : u₀.outward b y ∈ (extChartAt T.I p₁).source := by
      rw [← outward_reflect_eq u₀ b y]
      have : reflectAt b y ∈ reflectAt b ⁻¹' U_mid := by
        simp only [mem_preimage, reflectAt_reflectAt]; exact hy_mid
      exact hu₀_inMid (subset_closure this)
    have hux_src : u_x.outward b y ∈ (extChartAt T.I p₂).source := by
      rw [← outward_reflect_eq u_x b y]
      have : reflectAt b y ∈ reflectAt b ⁻¹' U_mid := by
        simp only [mem_preimage, reflectAt_reflectAt]; exact hy_mid
      exact hux_inMid (subset_closure this)
    have hu₁_src : u₁.outward b y ∈ (extChartAt T.I p₂).source := by
      rw [← outward_reflect_eq u₁ b y]
      have : reflectAt b y ∈ reflectAt b ⁻¹' U_mid := by
        simp only [mem_preimage, reflectAt_reflectAt]; exact hy_mid
      exact hu₁_inMid (subset_closure this)
    have hgx : g_ξ y = fr (T.toCoords p₁ (u₀.outward b y) (ξ (reflectAt b y))) := by
      funext a; exact hP_expr ξ y a
    have hpt : (tailBandPhi g.transport A p₁ p₂ fr (y 0, f_x y) -
        tailBandPhi g.transport A p₁ p₂ fr (y 0, f₁ y)) (g_ξ y) =
        castTubeExpr u_x b A ζx y - castTubeExpr u₁ b A ζ₁ y := by
      rw [ContinuousLinearMap.sub_apply, hgx]
      dsimp only [f_x, f₁]
      rw [tailBand_diff_pointwise hs₀ hw₀ g b A p₁ p₂ fr x ξ y hu₀_src hux_src,
          tailBand_diff_pointwise hs₀ hw₀ g b A p₁ p₂ fr x₁ ξ y hu₀_src hu₁_src]
    exact (congrFun hpt i).symm
  change ∑ i : Fin A.n, chartSobolevENorm V k 2
      (fun y => (castTubeExpr u_x b A ζx y - castTubeExpr u₁ b A ζ₁ y) i) ≤ _
  simp only [hcongr]
  refine hmult.trans ?_
  have hg_sum : (∑ a : Fin d, chartSobolevENorm U_mid k 2 (fun y => g_ξ y a)) ≤
      ENNReal.ofReal (C_ext * c₀.sourceNorm ξ) := by
    have h1 : (∑ a : Fin d, chartSobolevENorm U_mid k 2 (fun y => g_ξ y a)) ≤
        ∑ a : Fin d, chartSobolevENorm P_mid.region k 2 (fun y => P_mid.expr ξ y (a.cast hP_dim.symm)) :=
      Finset.sum_le_sum fun a _ => hg_enorm_le a
    have h2 : (∑ a : Fin d, chartSobolevENorm P_mid.region k 2
        (fun y => P_mid.expr ξ y (a.cast hP_dim.symm))) =
        ENNReal.ofReal (chartSobolevNormVec P_mid.region k 2 (P_mid.expr ξ)) := by
      unfold chartSobolevNormVec chartSobolevNorm
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      refine Finset.sum_equiv (Fin.castOrderIso hP_dim.symm).toEquiv (fun _ => by simp) fun a _ => ?_
      exact (ENNReal.ofReal_toReal
        (chartSobolevENorm_ne_top_of_isChartSobolev (hP_sob (a.cast hP_dim.symm)))).symm
    exact h1.trans (h2.le.trans (ENNReal.ofReal_le_ofReal hP_norm))
  refine (mul_le_mul_left' hg_sum _).trans ?_
  rw [← ENNReal.ofReal_mul (div_nonneg hε_b.le (by linarith))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsn : 0 ≤ c₀.sourceNorm ξ :=
    add_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  calc ε_b / (C_ext + 1) * (C_ext * c₀.sourceNorm ξ)
      = ε_b * c₀.sourceNorm ξ * (C_ext / (C_ext + 1)) := by ring
    _ ≤ ε_b * c₀.sourceNorm ξ * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith))
          (mul_nonneg hε_b.le hsn)
    _ = ε_b * c₀.sourceNorm ξ := mul_one _

/-- For a single ball `closedBall z r_z` inside the chart/tube/diag domain at `z`, yields an open
neighborhood `O_z` of `x₁` in `FloerOperatorTopology` on which the `W^{k,2}` norm of the tube
difference over `ball z (r_z / 4)` is at most `ε_b * c₀.sourceNorm ξ`. -/
theorem tail_band_ball_continuous (hl : FloerLocalMultiplierContinuity)
    {T : FloerTarget} {p q : FloerEnd T}
    {P₀ : FloerCylinderPath T p q} {u₀ : FloerCylinderMap T p q}
    {k : ℕ} {δ : ℝ} (hs₀ : P₀.admissible k δ)
    (hw₀ : IsFloerWeightedMap ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩)
    {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization
      ⟨⟨⟨T, p, q, P₀, u₀, k, δ, hs₀⟩, hw₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩ U)
    (x₁ : U) (b : Bool) (z : PlaneCoord) {r_z : ℝ} (hr_z : 0 < r_z)
    (hball : ∀ y ∈ closedBall z r_z,
      u₀.outward b y ∈ (extChartAt T.I (u₀.outward b z)).source ∧
      x₁.1.castMap.outward b y ∈ (extChartAt T.I (x₁.1.castMap.outward b z)).source ∧
      x₁.1.castMap.outward b y ∈ (g.toTrivialization.srcRef.choice.tube b).image (y 0 : FloerTime) ∧
      (u₀.outward b y, x₁.1.castMap.outward b y) ∈ g.transport.diagNbhd)
    {ε_b : ℝ} (hε_b : 0 < ε_b) :
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    let c₀ := g.toTrivialization.srcRef.choice
    let A := c₀.tube b
    ∃ O : Set (FloerParameterFiber T p q k δ), IsOpen O ∧ x₁.1 ∈ O ∧
      ∀ (x : U), x.1 ∈ O → ∀ (ξ : FloerAlong ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩),
        ξ ∈ c₀.sourceCarrier →
        let ζx : PlaneCoord → T.E := fun y =>
          x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
        let ζ₁ : PlaneCoord → T.E := fun y =>
          x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
        ∑ i : Fin A.n, chartSobolevENorm (ball z (r_z / 4)) k 2
          (fun y => (castTubeExpr x.1.castMap b A ζx y - castTubeExpr x₁.1.castMap b A ζ₁ y) i) ≤
          ENNReal.ofReal (ε_b * c₀.sourceNorm ξ) := by
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  haveI := T.σ.finite
  let c₀ := g.toTrivialization.srcRef.choice
  let A := c₀.tube b
  let u₁ := x₁.1.castMap
  have hu₁_w : u₁.weighted k δ := cast_weighted x₁.1
  have hk : 4 ≤ k := by have := hs₀.1; omega
  let p₁ : T.M := u₀.outward b z
  let p₂ : T.M := u₁.outward b z
  let d : ℕ := Module.finrank ℝ T.E
  let fr : T.E ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ T.E).equivFun.toContinuousLinearEquiv
  let V : Set PlaneCoord := ball z (r_z / 4)
  let U_mid : Set PlaneCoord := ball z (r_z / 2)
  let U_big : Set PlaneCoord := ball z (3 * r_z / 4)
  have hV_open : IsOpen V := isOpen_ball
  have hU_mid_open : IsOpen U_mid := isOpen_ball
  have hU_big_open : IsOpen U_big := isOpen_ball
  have hV_sub_mid : V ⊆ U_mid := ball_subset_ball (by linarith)
  have hU_mid_sub_big : U_mid ⊆ U_big := ball_subset_ball (by linarith)
  have hV_U_mid : IsChartRelCompact V U_mid :=
    ⟨(isCompact_closedBall z (r_z / 4)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
  have hU_mid_U_big : IsChartRelCompact U_mid U_big :=
    ⟨(isCompact_closedBall z (r_z / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
  have hU_big_comp : IsCompact (closure U_big) :=
    (isCompact_closedBall z (3 * r_z / 4)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hU_mid_cl_sub : closure U_mid ⊆ closedBall z r_z :=
    closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hU_big_cl_sub : closure U_big ⊆ closedBall z r_z :=
    closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hu₀_inMid : u₀.inPatch p₁ (reflectAt b ⁻¹' U_mid) := by
    intro w hw
    have hcl : closure (reflectAt b ⁻¹' U_mid) ⊆ reflectAt b ⁻¹' closure U_mid :=
      (continuous_reflectAt b).closure_preimage_subset U_mid
    have hw' : reflectAt b w ∈ closedBall z r_z := hU_mid_cl_sub (hcl hw)
    have heq : u₀.outward true w = u₀.outward b (reflectAt b w) := by
      rw [← outward_reflect_eq u₀ b (reflectAt b w), reflectAt_reflectAt]
    rw [heq]
    exact (hball (reflectAt b w) hw').1
  have hu₁_inBig : u₁.inPatch p₂ (reflectAt b ⁻¹' U_big) := by
    intro w hw
    have hcl : closure (reflectAt b ⁻¹' U_big) ⊆ reflectAt b ⁻¹' closure U_big :=
      (continuous_reflectAt b).closure_preimage_subset U_big
    have hw' : reflectAt b w ∈ closedBall z r_z := hU_big_cl_sub (hcl hw)
    have heq : u₁.outward true w = u₁.outward b (reflectAt b w) := by
      rw [← outward_reflect_eq u₁ b (reflectAt b w), reflectAt_reflectAt]
    rw [heq]
    exact (hball (reflectAt b w) hw').2.1
  have hu₁_inMid : u₁.inPatch p₂ (reflectAt b ⁻¹' U_mid) := fun w hw =>
    hu₁_inBig (closure_mono (preimage_mono hU_mid_sub_big) hw)
  have hpre_mid_comp : IsCompact (closure (reflectAt b ⁻¹' U_mid)) :=
    (isRelCompact_preimage_reflectAt b hU_mid_U_big).1
  have hpre_big_comp : IsCompact (closure (reflectAt b ⁻¹' U_big)) := by
    have hbig_ball : IsChartRelCompact U_big (ball z r_z) :=
      ⟨hU_big_comp, closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
    exact (isRelCompact_preimage_reflectAt b hbig_ball).1
  -- Build the single extra patch `P_mid` on `reflectAt b ⁻¹' U_mid`
  let P_mid : FloerPatch ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩ :=
    { region := reflectAt b ⁻¹' U_mid
      isOpen_region := isOpen_preimage_reflectAt b hU_mid_open
      isCompact_closure := hpre_mid_comp
      base := p₁
      inPatch := hu₀_inMid
      dim := d
      frame := fr }
  obtain ⟨C_ext, hC_ext_nn, hC_ext⟩ :=
    extra_patches_bound g.toTrivialization.srcRef (fun (_ : Fin 1) => P_mid)
  -- Build compact thickening K of the image of closure U_mid under (y 0, f₁ y)
  let f₁ : PlaneCoord → Fin (d + d) → ℝ := fun y =>
    pairEquiv d (u₀.coord p₁ fr (reflectAt b y), u₁.coord p₂ fr (reflectAt b y))
  have hf₁_cont_cl : ContinuousOn (fun y : PlaneCoord => (y 0, f₁ y)) (closure U_mid) := by
    have hc0 : ContinuousOn (fun y : PlaneCoord => y 0) (closure U_mid) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn
    have hcu₀ : ContinuousOn (fun y => u₀.coord p₁ fr (reflectAt b y)) (closure U_mid) :=
      fr.continuous.comp_continuousOn <|
        (continuousOn_extChartAt p₁).comp
          ((FloerEndMap.Tube.outward_cont u₀ true).comp (continuous_reflectAt b)).continuousOn
          fun y hy => by
            rw [outward_reflect_eq]
            exact (hball y (hU_mid_cl_sub hy)).1
    have hcu₁ : ContinuousOn (fun y => u₁.coord p₂ fr (reflectAt b y)) (closure U_mid) :=
      fr.continuous.comp_continuousOn <|
        (continuousOn_extChartAt p₂).comp
          ((FloerEndMap.Tube.outward_cont u₁ true).comp (continuous_reflectAt b)).continuousOn
          fun y hy => by
            rw [outward_reflect_eq]
            exact (hball y (hU_mid_cl_sub hy)).2.1
    exact hc0.prod ((pairEquiv d).continuous.comp_continuousOn (hcu₀.prod hcu₁))
  let W_band := tailBandDom g.transport A p₁ p₂ fr
  have hW_open : IsOpen W_band := isOpen_tailBandDom g.transport A p₁ p₂ fr
  have hΦ_smooth : ContDiffOn ℝ ∞ (tailBandPhi g.transport A p₁ p₂ fr) W_band :=
    contDiffOn_tailBandPhi g.transport A p₁ p₂ fr
  let K₀ : Set (ℝ × (Fin (d + d) → ℝ)) := (fun y => (y 0, f₁ y)) '' closure U_mid
  have hK₀_comp : IsCompact K₀ := hU_mid_U_big.1.image_of_continuousOn hf₁_cont_cl
  have hK₀_sub : K₀ ⊆ W_band := by
    rintro _ ⟨y, hy, rfl⟩
    have hb := hball y (hU_mid_cl_sub hy)
    have hsymm : (pairEquiv d).symm (f₁ y) =
        (u₀.coord p₁ fr (reflectAt b y), u₁.coord p₂ fr (reflectAt b y)) :=
      (pairEquiv d).symm_apply_apply _
    have h1 : fr.symm (tailToV₁ d (f₁ y)) = extChartAt T.I p₁ (u₀.outward b y) := by
      dsimp only [tailToV₁]; rw [hsymm]
      unfold FloerCylinderMap.coord
      rw [outward_reflect_eq, fr.symm_apply_apply]
    have h2 : fr.symm (tailToV₂ d (f₁ y)) = extChartAt T.I p₂ (u₁.outward b y) := by
      dsimp only [tailToV₂]; rw [hsymm]
      unfold FloerCylinderMap.coord
      rw [fr.symm_apply_apply, outward_reflect_eq u₁ b y]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1]; exact (extChartAt T.I p₁).map_source hb.1
    · rw [h2]; exact (extChartAt T.I p₂).map_source hb.2.1
    · rw [h2, (extChartAt T.I p₂).left_inv hb.2.1]; exact hb.2.2.1
    · rw [h1, h2, (extChartAt T.I p₁).left_inv hb.1, (extChartAt T.I p₂).left_inv hb.2.1]
      exact hb.2.2.2
  obtain ⟨r, hr, hK_comp, hK_sub⟩ := exists_compact_cthickening hW_open hK₀_comp hK₀_sub
  let K : Set (ℝ × (Fin (d + d) → ℝ)) := Metric.cthickening r K₀
  -- Finite W^{k,2} bound R for f₁ on U_mid
  have hf₁_sob : ∀ i : Fin (d + d), IsChartSobolev U_mid k 2 (fun y => f₁ y i) := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · have h := hw₀.1 p₁ (reflectAt b ⁻¹' U_mid) (isOpen_preimage_reflectAt b hU_mid_open)
        hpre_mid_comp hu₀_inMid d fr a
      have hle := enorm_reflectAt_le b (isOpen_preimage_reflectAt b hU_mid_open) (k := k)
        (fun y => u₀.coord p₁ fr y a)
      rw [preimage_reflectAt_invol] at hle
      have hfin := ne_top_of_le_ne_top (chartSobolevENorm_ne_top_of_isChartSobolev h) hle
      convert FloerEndMap.Topo.exists_jet hfin using 1
      funext y; exact pairEquiv_apply_castAdd _ _ a
    · have h := hu₁_w.1 p₂ (reflectAt b ⁻¹' U_mid) (isOpen_preimage_reflectAt b hU_mid_open)
        hpre_mid_comp hu₁_inMid d fr a
      have hle := enorm_reflectAt_le b (isOpen_preimage_reflectAt b hU_mid_open) (k := k)
        (fun y => u₁.coord p₂ fr y a)
      rw [preimage_reflectAt_invol] at hle
      have hfin := ne_top_of_le_ne_top (chartSobolevENorm_ne_top_of_isChartSobolev h) hle
      convert FloerEndMap.Topo.exists_jet hfin using 1
      funext y; exact pairEquiv_apply_natAdd _ _ a
  let R : ℝ≥0∞ := ∑ i : Fin (d + d), chartSobolevENorm U_mid k 2 (fun y => f₁ y i)
  have hR_ne_top : R ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ =>
      lt_top_iff_ne_top.2 (chartSobolevENorm_ne_top_of_isChartSobolev (hf₁_sob i))).ne
  let ε₁ : ℝ := ε_b / (C_ext + 1)
  have hε₁ : 0 < ε₁ := div_pos hε_b (by linarith)
  obtain ⟨η₁, hη₁, hloc_mult⟩ := hl (d + d) d A.n k hk U_mid V hU_mid_open hV_open hV_U_mid
    W_band K hW_open hK_comp hK_sub (tailBandPhi g.transport A p₁ p₂ fr) hΦ_smooth
    R hR_ne_top ε₁ hε₁
  obtain ⟨C_emb, hC_emb, hemb⟩ := FloerEndMap.Topo.embed (k := k) hU_big_open hU_mid_open hU_mid_U_big hk
  let η : ℝ := min (η₁ / ((d : ℝ) + 1)) (r / (C_emb + 1))
  have hη : 0 < η := lt_min (div_pos hη₁ (by positivity)) (div_pos hr (by linarith))
  refine ⟨fiberCoreSet u₁ p₂ (reflectAt b ⁻¹' U_big) d fr η,
    isOpen_fiberCoreSet hu₁_w p₂ (reflectAt b ⁻¹' U_big) (isOpen_preimage_reflectAt b hU_big_open)
      hpre_big_comp hu₁_inBig d fr hη,
    mem_fiberCoreSet_self p₂ (reflectAt b ⁻¹' U_big) hu₁_inBig d fr hη, ?_⟩
  intro x hxO ξ hξ
  exact tail_band_ball_estimate hs₀ hw₀ g x₁ b p₁ p₂ fr hV_open hU_mid_open hU_big_open
    hV_sub_mid hU_mid_sub_big hu₀_inMid hu₁_inBig hε_b hr hC_ext_nn hC_emb hη₁ hη.le
    (min_le_left _ _) (min_le_right _ _)
    P_mid rfl rfl
    (fun ξ' y a => by
      dsimp only [P_mid, FloerPatch.expr, Fin.cast_refl]
      change fr (T.toCoords p₁ (u₀.outward true (reflectAt b y)) (ξ' (reflectAt b y))) a = _
      rw [outward_reflect_eq])
    (fun ξ' hξ' => hC_ext ξ' hξ' 0) hemb K
    (fun z₁ z₂ ⟨y, hy, hz₂⟩ hdist =>
      Metric.mem_cthickening_of_dist_le z₁ z₂ r K₀ ⟨y, hy, hz₂⟩ hdist)
    hloc_mult x hxO ξ hξ

/-! ### Full tail continuity (`tail_diff_continuous`) -/

private theorem tail_diff_continuous_aux (hl : FloerLocalMultiplierContinuity)
    (ht : FloerTailMultiplierContinuity)
    {T : FloerTarget} {p q : FloerEnd T}
    {P₀ : FloerCylinderPath T p q} {u₀ : FloerCylinderMap T p q}
    {k : ℕ} {δ : ℝ} (hs₀ : P₀.admissible k δ)
    (hw₀ : IsFloerWeightedMap ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩)
    {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization
      ⟨⟨⟨T, p, q, P₀, u₀, k, δ, hs₀⟩, hw₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩ U)
    (x₁ : U) (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    let c₀ := g.toTrivialization.srcRef.choice
    let A := c₀.tube b
    ∃ O : Set (FloerParameterFiber T p q k δ), IsOpen O ∧ x₁.1 ∈ O ∧
      ∀ (x : U), x.1 ∈ O → ∀ (ξ : FloerAlong ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩),
        ξ ∈ c₀.sourceCarrier →
        let ζx : PlaneCoord → T.E := fun y =>
          x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
        let ζ₁ : PlaneCoord → T.E := fun y =>
          x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
        floerTailNorm k δ c₀.cut
          (fun y => castTubeExpr x.1.castMap b A ζx y - castTubeExpr x₁.1.castMap b A ζ₁ y) ≤
          ε * c₀.sourceNorm ξ := by
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  let c₀ := g.toTrivialization.srcRef.choice
  let A := c₀.tube b
  let N₀ := c₀.cut
  let u₁ := x₁.1.castMap
  have hδ0 : 0 ≤ δ := hs₀.2.1.le
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨R_far, O_far, hR_ge2, hO_far_open, hx₁_far, hfar_bound⟩ :=
    tail_far_continuous ht hs₀ hw₀ g x₁ b hε2
  have hu₁_in : u₁.inTube b A N₀ := cast_tube_inTube (g.same_src_choice x₁) b
  -- Compact rectangle `[0, 1] × [N₀, R_far + 1]`
  let Rect : Set PlaneCoord :=
    {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ N₀ ≤ y 1 ∧ y 1 ≤ R_far + 1}
  have hRect_closed : IsClosed Rect := by
    have c0 : Continuous fun y : PlaneCoord => y 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have c1 : Continuous fun y : PlaneCoord => y 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (isClosed_le continuous_const c0).inter
      ((isClosed_le c0 continuous_const).inter
        ((isClosed_le continuous_const c1).inter (isClosed_le c1 continuous_const)))
  have hRect_bounded : Bornology.IsBounded Rect := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : PlaneCoord)]
    refine ⟨1 + max |N₀| |R_far + 1|, fun y hy => ?_⟩
    rw [mem_closedBall_zero_iff]
    have h0 : |y 0| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], hy.2.1⟩
    have h1 : |y 1| ≤ max |N₀| |R_far + 1| := abs_le.2
      ⟨by linarith [neg_abs_le N₀, le_max_left |N₀| |R_far + 1|, hy.2.2.1],
       by linarith [le_abs_self (R_far + 1), le_max_right |N₀| |R_far + 1|, hy.2.2.2]⟩
    have hsq : ‖y‖ ^ 2 ≤ (1 + max |N₀| |R_far + 1|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      have ha : (y 0) ^ 2 ≤ 1 ^ 2 := by
        rw [← sq_abs (y 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hb : (y 1) ^ 2 ≤ (max |N₀| |R_far + 1|) ^ 2 := by
        rw [← sq_abs (y 1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hm : 0 ≤ max |N₀| |R_far + 1| := le_trans (abs_nonneg N₀) (le_max_left _ _)
      nlinarith [sq_abs (y 0), sq_abs (y 1)]
    have hnn : 0 ≤ 1 + max |N₀| |R_far + 1| := by
      linarith [abs_nonneg N₀, le_max_left |N₀| |R_far + 1|]
    nlinarith [norm_nonneg y]
  have hRect_comp : IsCompact Rect :=
    Metric.isCompact_of_isClosed_isBounded hRect_closed hRect_bounded
  -- At every z ∈ Rect, pick r_z > 0 with closedBall z r_z inside the open chart/tube/diag domain
  have hrad : ∀ z : PlaneCoord, z ∈ Rect →
      ∃ r_z : ℝ, 0 < r_z ∧ ∀ y ∈ closedBall z r_z,
        u₀.outward b y ∈ (extChartAt T.I (u₀.outward b z)).source ∧
        u₁.outward b y ∈ (extChartAt T.I (u₁.outward b z)).source ∧
        u₁.outward b y ∈ A.image (y 0 : FloerTime) ∧
        (u₀.outward b y, u₁.outward b y) ∈ g.transport.diagNbhd := by
    intro z hz
    let S : Set PlaneCoord :=
      (u₀.outward b ⁻¹' (extChartAt T.I (u₀.outward b z)).source) ∩
      (u₁.outward b ⁻¹' (extChartAt T.I (u₁.outward b z)).source) ∩
      ((fun y : PlaneCoord => (y 0, u₁.outward b y)) ⁻¹'
        {w : ℝ × T.M | w.2 ∈ A.image (w.1 : FloerTime)}) ∩
      ((fun y : PlaneCoord => (u₀.outward b y, u₁.outward b y)) ⁻¹' g.transport.diagNbhd)
    have hS_open : IsOpen S :=
      ((((isOpen_extChartAt_source _).preimage (FloerEndMap.Tube.outward_cont u₀ b)).inter
        ((isOpen_extChartAt_source _).preimage (FloerEndMap.Tube.outward_cont u₁ b))).inter
        (A.openImage.preimage
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prod_mk (FloerEndMap.Tube.outward_cont u₁ b)))).inter
        (g.transport.isOpen_diagNbhd.preimage ((FloerEndMap.Tube.outward_cont u₀ b).prod_mk (FloerEndMap.Tube.outward_cont u₁ b)))
    have hzS : z ∈ S := by
      refine ⟨⟨⟨mem_extChartAt_source _, mem_extChartAt_source _⟩, ?_⟩, ?_⟩
      · exact hu₁_in z hz.2.2.1
      · have hd := g.inDiagNbhd x₁ (reflectAt b z)
        change (u₀.outward true (reflectAt b z), u₁.outward true (reflectAt b z)) ∈
          g.transport.diagNbhd at hd
        rwa [outward_reflect_eq, outward_reflect_eq] at hd
    obtain ⟨r', hr', hsub⟩ := Metric.isOpen_iff.1 hS_open z hzS
    refine ⟨r' / 2, half_pos hr', fun y hy => ?_⟩
    have hyS : y ∈ S := hsub (closedBall_subset_ball (by linarith) hy)
    exact ⟨hyS.1.1.1, hyS.1.1.2, hyS.1.2, hyS.2⟩
  choose r_fn hr_fn using fun z : Rect => hrad z.1 z.2
  have hcov : Rect ⊆ ⋃ z : Rect, ball z.1 (r_fn z / 4) := fun z hz =>
    mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (by linarith [(hr_fn ⟨z, hz⟩).1])⟩
  obtain ⟨s, hs_cov⟩ := hRect_comp.elim_finite_subcover
    (fun z : Rect => ball z.1 (r_fn z / 4)) (fun _ => isOpen_ball) hcov
  let L : ℕ := Fintype.card s
  let eL : Fin L ≃ s := (Fintype.equivFin s).symm
  let ε_b : ℝ := (ε / 2) / (((L : ℝ) + 1) * Real.exp (δ * (R_far + 1)))
  have hL_pos : (0 : ℝ) < (L : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg L) one_pos
  have hε_b : 0 < ε_b := div_pos hε2 (mul_pos hL_pos (Real.exp_pos _))
  have hball_cont : ∀ l : Fin L,
      ∃ O : Set (FloerParameterFiber T p q k δ), IsOpen O ∧ x₁.1 ∈ O ∧
        ∀ (x : U), x.1 ∈ O → ∀ (ξ : FloerAlong ⟨T, p, q, P₀, u₀, k, δ, hs₀⟩),
          ξ ∈ c₀.sourceCarrier →
          let ζx : PlaneCoord → T.E := fun y =>
            x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
          let ζ₁ : PlaneCoord → T.E := fun y =>
            x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
          ∑ i : Fin A.n, chartSobolevENorm (ball (eL l).1.1 (r_fn (eL l).1 / 4)) k 2
            (fun y => (castTubeExpr x.1.castMap b A ζx y - castTubeExpr x₁.1.castMap b A ζ₁ y) i) ≤
            ENNReal.ofReal (ε_b * c₀.sourceNorm ξ) := fun l =>
    tail_band_ball_continuous hl hs₀ hw₀ g x₁ b (eL l).1.1 (hr_fn (eL l).1).1 (hr_fn (eL l).1).2 hε_b
  choose O_l hO_l_open hx₁_l hband_l using hball_cont
  refine ⟨O_far ∩ ⋂ l : Fin L, O_l l,
    hO_far_open.inter (isOpen_iInter_of_finite hO_l_open),
    ⟨hx₁_far, mem_iInter.2 hx₁_l⟩, ?_⟩
  intro x hxO ξ hξ
  let ζx : PlaneCoord → T.E := fun y =>
    x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
  let ζ₁ : PlaneCoord → T.E := fun y =>
    x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
  let q_fn : PlaneCoord → Fin A.n → ℝ := fun y =>
    castTubeExpr x.1.castMap b A ζx y - castTubeExpr u₁ b A ζ₁ y
  -- Show q_fn has a FloerTailJet on endStrip N₀
  have hqx_tail : IsFloerTail k δ N₀ (castTubeExpr x.1.castMap b A ζx) := by
    obtain ⟨w, hw⟩ := g.toTrivialization.srcRef.isRealization.surj ξ hξ
    have hmem := (g.toTrivialization.srcModel x).isRealization.rep_mem _ _
      (g.toTrivialization.src_rep x w ξ hw)
    exact (cast_sourceCarrier_mem _ x.1 c₀ (g.toTrivialization.srcModel x).choice
      (g.same_src_choice x) hmem).2 b
  have hq₁_tail : IsFloerTail k δ N₀ (castTubeExpr u₁ b A ζ₁) := by
    obtain ⟨w, hw⟩ := g.toTrivialization.srcRef.isRealization.surj ξ hξ
    have hmem := (g.toTrivialization.srcModel x₁).isRealization.rep_mem _ _
      (g.toTrivialization.src_rep x₁ w ξ hw)
    exact (cast_sourceCarrier_mem _ x₁.1 c₀ (g.toTrivialization.srcModel x₁).choice
      (g.same_src_choice x₁) hmem).2 b
  obtain ⟨Gx, hGx, _⟩ := isFloerTail_iff_jetQ.1 hqx_tail
  obtain ⟨G₁, hG₁, _⟩ := isFloerTail_iff_jetQ.1 hq₁_tail
  let G : Fin A.n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y => Gx i ab y - G₁ i ab y
  have hG : FloerTailJet k N₀ q_fn G := by
    intro i ab hab
    refine ⟨FloerEndMap.Topo.word_sub (isOpen_endStrip' N₀) (chartDirectionWord ab) _ _ _ _
      (hGx i ab hab).1 (hG₁ i ab hab).1, fun y => ?_, (hGx i ab hab).2.2.sub (hG₁ i ab hab).2.2⟩
    show Gx i ab (y + planeDir 0) - G₁ i ab (y + planeDir 0) = Gx i ab y - G₁ i ab y
    rw [(hGx i ab hab).2.1 y, (hG₁ i ab hab).2.1 y]
  -- Restrict G to endStrip (R_far + 1)
  have hN_le_R1 : N₀ ≤ R_far + 1 := by linarith
  have hG_far : FloerTailJet k (R_far + 1) q_fn G := by
    intro i ab hab
    have hsub : endStrip (R_far + 1) ⊆ endStrip N₀ := fun y hy => lt_of_le_of_lt hN_le_R1 hy
    exact ⟨FloerEndMap.Tube.word_restrict (isOpen_endStrip' (R_far + 1)) (isOpen_endStrip' N₀) hsub
      (chartDirectionWord ab) _ _ (hG i ab hab).1,
      (hG i ab hab).2.1,
      (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩
  -- Bound floerTailJetPow k δ N₀ G by splitting endPeriod N₀ into band balls + endPeriod (R_far + 1)
  have hpow_split : floerTailJetPow k δ N₀ G ≤
      (∑ l : Fin L, ∑ i : Fin A.n, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in ball (eL l).1.1 (r_fn (eL l).1 / 4) ∩ endStrip N₀ ∩ {y : PlaneCoord | y 1 ≤ R_far + 1},
          ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
      floerTailJetPow k δ (R_far + 1) G := by
    unfold floerTailJetPow
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := chartMultiIndices k)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ab _ => ?_
    let f_int : PlaneCoord → ℝ≥0∞ := fun y =>
      ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
    let BandU : Set PlaneCoord :=
      ⋃ l : Fin L, (ball (eL l).1.1 (r_fn (eL l).1 / 4) ∩ endStrip N₀ ∩ {y : PlaneCoord | y 1 ≤ R_far + 1})
    have hle1 : ∫⁻ y in endPeriod N₀, f_int y ≤
        ∫⁻ y in BandU ∪ endPeriod (R_far + 1), f_int y := by
      have hmeas : Measure.restrict volume (endPeriod N₀) ≤
          Measure.restrict volume (BandU ∪ endPeriod (R_far + 1)) := by
        refine Measure.restrict_mono_ae ?_
        filter_upwards [ae_ne_line N₀] with y hne hy
        by_cases hR : R_far + 1 ≤ y 1
        · exact Or.inr ⟨hy.1, hy.2.1, hR⟩
        · push_neg at hR
          left
          have hyRect : y ∈ Rect := ⟨hy.1, hy.2.1.le, hy.2.2, hR.le⟩
          obtain ⟨z, hzs, hyz⟩ := mem_iUnion₂.1 (hs_cov hyRect)
          refine mem_iUnion.2 ⟨eL.symm ⟨z, hzs⟩, ?_⟩
          rw [Equiv.apply_symm_apply]
          exact ⟨⟨hyz, lt_of_le_of_ne hy.2.2 (Ne.symm hne)⟩, hR.le⟩
      exact lintegral_mono' hmeas le_rfl
    have hle2 : ∫⁻ y in BandU ∪ endPeriod (R_far + 1), f_int y ≤
        (∫⁻ y in BandU, f_int y) + ∫⁻ y in endPeriod (R_far + 1), f_int y :=
      lintegral_union_le _ _ _
    have hle3 : ∫⁻ y in BandU, f_int y ≤
        ∑ l : Fin L, ∫⁻ y in ball (eL l).1.1 (r_fn (eL l).1 / 4) ∩ endStrip N₀ ∩
          {y : PlaneCoord | y 1 ≤ R_far + 1}, f_int y := by
      refine (lintegral_iUnion_le _ _).trans ?_
      rw [tsum_fintype]
    exact hle1.trans (hle2.trans (add_le_add_right hle3 _))
  -- Bound each band ball l using weakWordUnique_ae + hband_l
  have hband_bound : ∀ l : Fin L,
      (∑ i : Fin A.n, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in ball (eL l).1.1 (r_fn (eL l).1 / 4) ∩ endStrip N₀ ∩ {y : PlaneCoord | y 1 ≤ R_far + 1},
          ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ENNReal.ofReal (Real.exp (2 * δ * (R_far + 1)) * (ε_b * c₀.sourceNorm ξ) ^ 2) := by
    intro l
    let V_l : Set PlaneCoord := ball (eL l).1.1 (r_fn (eL l).1 / 4)
    have hV_l_open : IsOpen V_l := isOpen_ball
    have hW_l_open : IsOpen (V_l ∩ endStrip N₀) := hV_l_open.inter (isOpen_endStrip' N₀)
    have hstep1 : ∀ i : Fin A.n,
        (∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in V_l ∩ endStrip N₀ ∩ {y : PlaneCoord | y 1 ≤ R_far + 1},
            ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
          ENNReal.ofReal (Real.exp (2 * δ * (R_far + 1))) *
            (chartSobolevENorm V_l k 2 (fun y => q_fn y i)) ^ 2 := by
      intro i
      have hexp_le : ∀ ab ∈ chartMultiIndices k,
          ∫⁻ y in V_l ∩ endStrip N₀ ∩ {y : PlaneCoord | y 1 ≤ R_far + 1},
            ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
          ENNReal.ofReal (Real.exp (2 * δ * (R_far + 1))) *
            ∫⁻ y in V_l ∩ endStrip N₀, ENNReal.ofReal ((G i ab y) ^ 2) := by
        intro ab _
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono_ae' (hW_l_open.measurableSet.inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const).measurableSet)
          (ae_of_all _ fun y hy => ?_)).trans (lintegral_mono_set Set.inter_subset_left)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp _)]
        have hy1 : y 1 ≤ R_far + 1 := hy.2
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (by nlinarith)) (sq_nonneg _))
      refine (Finset.sum_le_sum hexp_le).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_left' ?_ _
      -- Compare with chartSobolevNormPow V_l k 2 (fun y => q_fn y i)
      have hpow_eq : (chartSobolevENorm V_l k 2 (fun y => q_fn y i)) ^ 2 =
          chartSobolevNormPow V_l k 2 (fun y => q_fn y i) := by
        unfold chartSobolevENorm
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [hpow_eq]
      unfold chartSobolevNormPow
      refine le_iInf₂ fun H hH => ?_
      rw [FloerEndMap.Tube.jetPow_eq]
      refine Finset.sum_le_sum fun ab hab => ?_
      have hwG := FloerEndMap.Tube.word_restrict hW_l_open (isOpen_endStrip' N₀) Set.inter_subset_right
        (chartDirectionWord ab) _ _ (hG i ab hab).1
      have hwH := FloerEndMap.Tube.word_restrict hW_l_open hV_l_open Set.inter_subset_left
        (chartDirectionWord ab) _ _ (hH ab hab).1
      have hae := weakWordUnique_ae _ hW_l_open _ _ _ _ _ (EventuallyEq.refl _ _) hwG hwH
      have heq_int : ∫⁻ y in V_l ∩ endStrip N₀, ENNReal.ofReal ((G i ab y) ^ 2) =
          ∫⁻ y in V_l ∩ endStrip N₀, ENNReal.ofReal ((H ab y) ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with y hy
        rw [hy]
      rw [heq_int]
      exact lintegral_mono_set Set.inter_subset_left
    refine (Finset.sum_le_sum fun i _ => hstep1 i).trans ?_
    rw [← Finset.mul_sum]
    have hsq := ennreal_sum_sq_le_sq_sum Finset.univ
      (fun i : Fin A.n => chartSobolevENorm V_l k 2 (fun y => q_fn y i))
    have hb_l := hband_l l x (mem_iInter.1 hxO.2 l) ξ hξ
    have hsq2 : (∑ i : Fin A.n, chartSobolevENorm V_l k 2 (fun y => q_fn y i)) ^ 2 ≤
        ENNReal.ofReal ((ε_b * c₀.sourceNorm ξ) ^ 2) := by
      have hsn : 0 ≤ c₀.sourceNorm ξ :=
        add_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      rw [ENNReal.ofReal_pow (mul_nonneg hε_b.le hsn)]
      exact pow_le_pow_left' hb_l 2
    refine (mul_le_mul_left' (hsq.trans hsq2) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  -- Bound the far part using hfar_bound
  have hfar_pow : floerTailJetPow k δ (R_far + 1) G ≤
      ENNReal.ofReal ((ε / 2 * c₀.sourceNorm ξ) ^ 2) := by
    rw [floerTailJetPow_eq hG_far]
    have hfn_eq : floerTailNorm k δ (R_far + 1) q_fn = (jetQ k δ (R_far + 1) G).toReal :=
      floerTailNorm_eq hG_far
    have hfn_le : floerTailNorm k δ (R_far + 1) q_fn ≤ ε / 2 * c₀.sourceNorm ξ :=
      hfar_bound x hxO.1 ξ hξ
    have hq_fin : jetQ k δ (R_far + 1) G ≠ ⊤ := by
      have hle_N0 : jetQ k δ (R_far + 1) G ≤ jetQ k δ N₀ G := by
        unfold jetQ
        have hsub_per : endPeriod (R_far + 1) ⊆ endPeriod N₀ :=
          fun y hy => ⟨hy.1, hy.2.1, le_trans hN_le_R1 hy.2.2⟩
        exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub_per le_rfl)
      have hG_fin : jetQ k δ N₀ G < ⊤ := by
        have h1 : G = fun i ab y => Gx i ab y + (-1 : ℝ) * G₁ i ab y := by funext i ab y; ring
        have hqx_f := (isFloerTail_iff_jetQ.1 hqx_tail).choose_spec
        -- Use jetQ_add_le directly with Gx and G₁!
        obtain ⟨Gx', hGx', hGx'_f⟩ := isFloerTail_iff_jetQ.1 hqx_tail
        obtain ⟨G₁', hG₁', hG₁'_f⟩ := isFloerTail_iff_jetQ.1 hq₁_tail
        have hGx_f : jetQ k δ N₀ Gx < ⊤ := by rwa [jetQ_unique hGx hGx']
        have hG₁_f : jetQ k δ N₀ G₁ < ⊤ := by rwa [jetQ_unique hG₁ hG₁']
        rw [h1]
        have hle := jetQ_add_le (δ := δ) hGx (jet_smul (-1) hG₁)
        rw [jetQ_smul] at hle
        exact lt_of_le_of_lt hle (ENNReal.add_lt_top.2 ⟨hGx_f, ENNReal.mul_lt_top (by simp) hG₁_f⟩)
      exact (lt_of_le_of_lt hle_N0 hG_fin).ne
    have hsn : 0 ≤ c₀.sourceNorm ξ :=
      add_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    rw [ENNReal.ofReal_pow (mul_nonneg hε2.le hsn)]
    refine pow_le_pow_left' ?_ 2
    rw [← ENNReal.ofReal_toReal hq_fin, ← hfn_eq]
    exact ENNReal.ofReal_le_ofReal hfn_le
  -- Combine band + far bounds
  have hsn : 0 ≤ c₀.sourceNorm ξ :=
    add_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hpow_total : floerTailJetPow k δ N₀ G ≤ ENNReal.ofReal ((ε * c₀.sourceNorm ξ) ^ 2) := by
    refine hpow_split.trans ((add_le_add (Finset.sum_le_sum fun l _ => hband_bound l) hfar_pow).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg L),
      ← ENNReal.ofReal_add
        (mul_nonneg (Nat.cast_nonneg L) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
        (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hband_alg : (L : ℝ) * (Real.exp (2 * δ * (R_far + 1)) * (ε_b * c₀.sourceNorm ξ) ^ 2) ≤
        (ε / 2 * c₀.sourceNorm ξ) ^ 2 := by
      have hexp_sq : Real.exp (2 * δ * (R_far + 1)) = (Real.exp (δ * (R_far + 1))) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hpos_e : (0 : ℝ) < Real.exp (δ * (R_far + 1)) := Real.exp_pos _
      have heq : Real.exp (2 * δ * (R_far + 1)) * (ε_b * c₀.sourceNorm ξ) ^ 2 =
          ((ε / 2 * c₀.sourceNorm ξ) ^ 2) / (((L : ℝ) + 1) ^ 2) := by
        rw [hexp_sq]
        dsimp only [ε_b]
        field_simp [hpos_e.ne', hL_pos.ne']
        ring
      rw [heq]
      have hfrac : (L : ℝ) / ((L : ℝ) + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hL_pos)]
        nlinarith [Nat.cast_nonneg (α := ℝ) L]
      calc (L : ℝ) * ((ε / 2 * c₀.sourceNorm ξ) ^ 2 / ((L : ℝ) + 1) ^ 2)
          = (ε / 2 * c₀.sourceNorm ξ) ^ 2 * ((L : ℝ) / ((L : ℝ) + 1) ^ 2) := by ring
        _ ≤ (ε / 2 * c₀.sourceNorm ξ) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
        _ = (ε / 2 * c₀.sourceNorm ξ) ^ 2 := mul_one _
    nlinarith
  -- Extract floerTailNorm ≤ ε * c₀.sourceNorm ξ from floerTailJetPow ≤ ofReal ((ε * S)^2)
  change floerTailNorm k δ N₀ q_fn ≤ ε * c₀.sourceNorm ξ
  rw [floerTailNorm_eq hG]
  rw [floerTailJetPow_eq hG, ENNReal.ofReal_pow (mul_nonneg hε.le hsn)] at hpow_total
  have hq_le : jetQ k δ N₀ G ≤ ENNReal.ofReal (ε * c₀.sourceNorm ξ) := by
    by_contra hlt
    push_neg at hlt
    have hlt2 : ENNReal.ofReal (ε * c₀.sourceNorm ξ) ^ 2 < jetQ k δ N₀ G ^ 2 := by
      have hsq_mono : ∀ a b : ℝ≥0∞, a < b → a ^ 2 < b ^ 2 := fun a b hab => by
        rw [sq, sq]
        exact ENNReal.mul_lt_mul hab hab
      exact hsq_mono _ _ hlt
    exact not_lt_of_ge hpow_total hlt2
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq_le).trans
    (by rw [ENNReal.toReal_ofReal (mul_nonneg hε.le hsn)])

/-- Full continuity of the `b`-th source tail norm at `x₁ ∈ U`. -/
theorem tail_diff_continuous (hl : FloerLocalMultiplierContinuity)
    (ht : FloerTailMultiplierContinuity)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {x₀ : FloerParameterFiber T p q k δ} {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x₀ U) (x₁ : U) (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    let c₀ := g.toTrivialization.srcRef.choice
    let A := x₀.castTube b (c₀.tube b)
    ∃ O : Set (FloerParameterFiber T p q k δ), IsOpen O ∧ x₁.1 ∈ O ∧
      ∀ (x : U), x.1 ∈ O → ∀ (ξ : FloerAlong x₀.1.raw), ξ ∈ c₀.sourceCarrier →
        let ζx : PlaneCoord → T.E := fun y =>
          x.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x) ξ y)
        let ζ₁ : PlaneCoord → T.E := fun y =>
          x₁.1.targetEquiv (floerTransportSection (g.toTrivialization.srcTransport x₁) ξ y)
        floerTailNorm k δ c₀.cut
          (fun y => castTubeExpr x.1.castMap b A ζx y - castTubeExpr x₁.1.castMap b A ζ₁ y) ≤
          ε * c₀.sourceNorm ξ := by
  rcases x₀ with ⟨⟨⟨T₀, p₀, q₀, P₀, u₀, k₀, δ₀, hs₀⟩, hw₀⟩, hT₀, hp₀, hq₀, hk₀, hδ₀⟩
  change T₀ = T at hT₀; cases hT₀
  change HEq p₀ p at hp₀; cases eq_of_heq hp₀
  change HEq q₀ q at hq₀; cases eq_of_heq hq₀
  change k₀ = k at hk₀; cases hk₀
  change δ₀ = δ at hδ₀; cases hδ₀
  exact tail_diff_continuous_aux hl ht hs₀ hw₀ g x₁ b hε

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src
end
