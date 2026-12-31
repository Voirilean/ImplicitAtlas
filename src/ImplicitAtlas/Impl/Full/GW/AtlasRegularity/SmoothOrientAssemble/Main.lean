import ImplicitAtlas.Specs.Full.GW.SmoothOrientStages
import ImplicitAtlas.Impl.Full.WT.StableInput.Small
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Main

/-! SMOOTH_ORIENT 的装配：由见证图、转移可微性和符号三个前提，
经 XT3_GW_REG_ORIENT_CRITERION 的正行列式图册判据给出连续定向。 -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientAssemble.Main

/-- XT3_GW_REG_ORIENT_CRITERION 的命题，逐字照录，只在本文件内用作 `glue_orientation` 的前提名。 -/
def OrientCriterion : Prop :=
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] (S : Set Y), IsOpen S →
      ∀ (m : ℕ) (e : ↥S → PartialHomeomorph Y (EuclideanSpace ℝ (Fin m))),
        (∀ x : ↥S, x.val ∈ (e x).source) →
        (∀ x : ↥S, ∃ U : Set Y, IsOpen U ∧ x.val ∈ U ∧
          ∀ y : ↥S, y.val ∈ U → y.val ∈ (e x).source ∧
            ∃ D : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m),
              HasFDerivAt (fun v => e y ((e x).symm v)) D (e x y.val) ∧
              0 < LinearMap.det D.toLinearMap) →
        ∃ f : ∀ x : ↥S, ℤ ≃ₗ[ℤ] localLine m x.val, continuousOrientation m S f

section Small
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

theorem small_thickened : Small.{0} (ThickenedMapSpace J β α) := by
  classical
  let Code : Type := Σ c : ImplicitAtlas.Full.WT.CurveCode g n,
    (c.T → X) × (∀ i, c.T → (α i).C) × Coeff α
  let encode : ThickenedMapSpace J β α → Code := fun x =>
    let a := Quotient.out x
    let hc := ImplicitAtlas.Full.WT.exists_code a.val.domain
    let e := hc.choose_spec.some
    ⟨hc.choose, fun y => a.val.u (e.hom.symm y), fun i y => a.val.φ i (e.hom.symm y), a.val.param⟩
  have h_iso : ∀ {a b : StableThickened J β α} {ca cb : ImplicitAtlas.Full.WT.CurveCode g n}
      (ea : MarkedCurve.Iso a.val.domain ca.curve) (eb : MarkedCurve.Iso b.val.domain cb.curve),
      (⟨ca, fun y => a.val.u (ea.hom.symm y), fun i y => a.val.φ i (ea.hom.symm y),
          a.val.param⟩ : Code) =
        ⟨cb, fun y => b.val.u (eb.hom.symm y), fun i y => b.val.φ i (eb.hom.symm y),
          b.val.param⟩ →
      Nonempty (ThickenedMap.Iso a.val b.val) := by
    intro a b ca cb ea eb h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    have h3 := eq_of_heq h2
    simp only [Prod.mk.injEq] at h3
    obtain ⟨hu, hφ, hp⟩ := h3
    refine ⟨{
      hom := ea.trans eb.symm
      u_eq := fun z => ?_
      φ_eq := fun i z => ?_
      param_eq := fun i => congrFun hp i }⟩
    · have hz := congrFun hu (ea.hom z)
      rw [Equiv.symm_apply_apply] at hz
      exact hz
    · have hz := congrFun (congrFun hφ i) (ea.hom z)
      rw [Equiv.symm_apply_apply] at hz
      exact hz
  refine small_of_injective (f := encode) fun x y hxy => ?_
  have h := h_iso (ImplicitAtlas.Full.WT.exists_code (Quotient.out x).val.domain).choose_spec.some
    (ImplicitAtlas.Full.WT.exists_code (Quotient.out y).val.domain).choose_spec.some hxy
  calc x = Quotient.mk _ (Quotient.out x) := (Quotient.out_eq x).symm
    _ = Quotient.mk _ (Quotient.out y) := Quotient.sound h
    _ = y := Quotient.out_eq y

end Small

/-- 给定符号，取一个以它为行列式的线性自同构（维数为 0 时无要求）。 -/
theorem exists_det_equiv (k : ℕ) (s : ℤˣ) :
    ∃ ρ : Par k ≃L[ℝ] Par k,
      0 < k → LinearMap.det (ρ.toLinearEquiv : Par k →ₗ[ℝ] Par k) = ((s : ℤ) : ℝ) := by
  classical
  by_cases hk : 0 < k
  swap
  · exact ⟨ContinuousLinearEquiv.refl ℝ _, fun h => absurd h hk⟩
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  let w : Fin k → ℝ := fun i => if i = ⟨0, hk⟩ then ((s : ℤ) : ℝ) else 1
  have hw : ∀ i, w i * w i = 1 := by
    intro i
    by_cases hi : i = ⟨0, hk⟩
    · rcases Int.units_eq_one_or s with h | h <;> simp [w, hi, h]
    · simp [w, hi]
  let T : Par k →ₗ[ℝ] Par k := Matrix.toLin b b (Matrix.diagonal w)
  have hT : T.comp T = LinearMap.id := by
    have : (Matrix.diagonal w) * (Matrix.diagonal w) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg _ (funext hw)
    rw [← Matrix.toLin_mul b b b, this, Matrix.toLin_one]
  have hinv : Function.Involutive T := fun v => by
    simpa using LinearMap.congr_fun hT v
  refine ⟨(LinearEquiv.ofInvolutive T hinv).toContinuousLinearEquiv, fun _ => ?_⟩
  have : (((LinearEquiv.ofInvolutive T hinv).toContinuousLinearEquiv).toLinearEquiv :
      Par k →ₗ[ℝ] Par k) = T := rfl
  rw [this]
  show LinearMap.det (Matrix.toLin b b (Matrix.diagonal w)) = _
  rw [LinearMap.det_toLin, Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hk⟩]
  · simp [w]
  · intro i _ hi
    simp [w, hi]
  · simp

/-- 参数空间（带题面指定的拓扑）与欧氏空间同胚。 -/
theorem coeff_homeo {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W}
    {ι : Type} [Fintype ι] (α : ι → ThickeningDatum g n atlas J) :
    letI := paramTopology α
    Nonempty (Coeff α ≃ₜ Par (Module.finrank ℝ (Coeff α))) := by
  classical
  letI : ∀ i, TopologicalSpace ((α i).E) := fun i => moduleTopology ℝ (α i).E
  haveI : ∀ i, IsModuleTopology ℝ ((α i).E) := fun i => ⟨rfl⟩
  haveI : ∀ i, Module.Finite ℝ ((α i).E) := fun i => by
    haveI := (α i).family.fin
    haveI := (α i).obstruction.finite
    haveI : Module.Finite ℝ (MonoidAlgebra ℝ (α i).family.Γ) :=
      inferInstanceAs (Module.Finite ℝ ((α i).family.Γ →₀ ℝ))
    exact Module.Finite.trans (MonoidAlgebra ℝ (α i).family.Γ) (α i).obstruction.E
  change Nonempty (Coeff α ≃ₜ Par (Module.finrank ℝ (Coeff α)))
  haveI : ∀ i, ContinuousAdd ((α i).E) := fun i => IsModuleTopology.toContinuousAdd ℝ _
  haveI : ∀ i, ContinuousSMul ℝ ((α i).E) := fun i => IsModuleTopology.toContinuousSMul ℝ _
  haveI : ContinuousAdd (Coeff α) := inferInstanceAs (ContinuousAdd (∀ i, (α i).E))
  haveI : ContinuousSMul ℝ (Coeff α) := inferInstanceAs (ContinuousSMul ℝ (∀ i, (α i).E))
  haveI : TopologicalAddGroup (Coeff α) :=
    { continuous_neg := by
        have := (continuous_const_smul (-1 : ℝ) : Continuous fun v : Coeff α => (-1 : ℝ) • v)
        simpa using this }
  haveI : T2Space (Par (Module.finrank ℝ (Coeff α))) := inferInstance
  let L : Coeff α ≃ₗ[ℝ] Par (Module.finrank ℝ (Coeff α)) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  have h : ∀ i, Continuous fun x : (α i).E => L (Pi.single i x) := fun i =>
    IsModuleTopology.continuous_of_linearMap
      (L.toLinearMap.comp (LinearMap.single ℝ (fun j => (α j).E) i))
  have hL : Continuous fun v : Coeff α => L v := by
    have hsum : (fun v : Coeff α => L v) = fun v => ∑ i, L (Pi.single i (v i)) := by
      funext v
      rw [← map_sum]
      exact congrArg L (Finset.univ_sum_single v).symm
    rw [hsum]
    exact continuous_finset_sum _ fun i _ => (h i).comp (continuous_apply i)
  exact ⟨{
    toEquiv := L.toEquiv
    continuous_toFun := hL
    continuous_invFun := L.symm.toLinearMap.continuous_of_finiteDimensional }⟩

/-- 粘合步骤：(a)(b)(c) 的结论加 (d) 给出 `S` 上的连续定向。与曲线和映射无关。 -/
theorem glue_orientation {R : Type*} [TopologicalSpace R] [T2Space R] [Small.{0} R]
    (S : Set R) {k : ℕ} (P : PartialHomeomorph R (Par k) → R → Prop)
    (ha : ∀ x ∈ S, ∃ (e : PartialHomeomorph R (Par k)) (N : Set R),
      IsOpen N ∧ x ∈ N ∧ ∀ z ∈ N, z ∈ S ∧ P e z)
    (hmem : ∀ e z, P e z → z ∈ e.source)
    (hb : ∀ e e' z, P e z → P e' z → ∃ L : Par k →L[ℝ] Par k,
      HasFDerivAt (fun v => e' (e.symm v)) L (e z) ∧ LinearMap.det L.toLinearMap ≠ 0)
    (σ : PartialHomeomorph R (Par k) → R → ℤˣ)
    (hσ : ∀ e e' z (L : Par k →L[ℝ] Par k), P e z → P e' z →
      HasFDerivAt (fun v => e' (e.symm v)) L (e z) →
      0 < ((σ e z : ℤ) : ℝ) * ((σ e' z : ℤ) : ℝ) * LinearMap.det L.toLinearMap)
    (hσc : ∀ e x, P e x → ∀ᶠ z in 𝓝 x, P e z → σ e z = σ e x)
    (hd : OrientCriterion) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (h : R ≃ₜ Y)
      (f : ∀ y : ↥(h '' S), ℤ ≃ₗ[ℤ] localLine k y.val),
      continuousOrientation k (h '' S) f := by
  classical
  choose ec N hNo hxN hN using fun x : ↥S => ha x.val x.property
  have hSopen : IsOpen S := by
    have : S = ⋃ x : ↥S, N x := by
      ext z
      constructor
      · intro hz
        exact mem_iUnion.2 ⟨⟨z, hz⟩, hxN _⟩
      · intro hz
        obtain ⟨x, hx⟩ := mem_iUnion.1 hz
        exact (hN x z hx).1
    rw [this]
    exact isOpen_iUnion hNo
  let Y : Type := Shrink.{0} R
  letI : TopologicalSpace Y := TopologicalSpace.induced (equivShrink R).symm inferInstance
  let h : R ≃ₜ Y :=
    { toEquiv := equivShrink R
      continuous_toFun := continuous_induced_rng.2 (by
        have : ((equivShrink R).symm ∘ (equivShrink R)) = id := by
          funext z; simp
        change Continuous ((equivShrink R).symm ∘ (equivShrink R))
        rw [this]
        exact continuous_id)
      continuous_invFun := continuous_induced_dom }
  haveI : T2Space Y := h.t2Space
  refine ⟨Y, inferInstance, h, ?_⟩
  have mem : ∀ y : ↥(h '' S), h.symm y.val ∈ S := by
    rintro ⟨y, z, hz, rfl⟩
    simpa using hz
  let p : ↥(h '' S) → ↥S := fun y => ⟨h.symm y.val, mem y⟩
  choose ρ hρ using fun x : ↥S => exists_det_equiv k (σ (ec x) x.val)
  let F : ↥(h '' S) → PartialHomeomorph Y (Par k) := fun y =>
    h.symm.toPartialHomeomorph.trans ((ec (p y)).trans (ρ (p y)).toHomeomorph.toPartialHomeomorph)
  have hwit : ∀ x : ↥S, P (ec x) x.val := fun x => (hN x x.val (hxN x)).2
  have hsrc : ∀ (y : ↥(h '' S)) (z : Y), h.symm z ∈ (ec (p y)).source → z ∈ (F y).source := by
    intro y z hz
    simpa [F] using hz
  refine hd Y (h '' S) (h.isOpenMap _ hSopen) k F
    (fun y => hsrc y _ (hmem _ _ (hwit (p y)))) ?_
  intro x
  obtain ⟨x0, hx0⟩ : ∃ z, p x = z := ⟨_, rfl⟩
  have hev : {z : R | P (ec x0) z → σ (ec x0) z = σ (ec x0) x0.val} ∈ 𝓝 x0.val :=
    hσc (ec x0) x0.val (hwit x0)
  obtain ⟨V0, hV0, hV0o, hxV0⟩ := mem_nhds_iff.1 hev
  refine ⟨h '' (V0 ∩ N x0), h.isOpenMap _ (hV0o.inter (hNo x0)), ?_, ?_⟩
  · refine ⟨x0.val, ⟨hxV0, hxN x0⟩, ?_⟩
    rw [← hx0]
    exact h.apply_symm_apply _
  intro y hy
  have hyV : h.symm y.val ∈ V0 ∩ N x0 := by
    obtain ⟨z, hz, hzy⟩ := hy
    rw [← hzy]
    simpa using hz
  obtain ⟨y0, hy0⟩ : ∃ z, p y = z := ⟨_, rfl⟩
  have hy0v : y0.val = h.symm y.val := by rw [← hy0]
  have w1 : P (ec x0) y0.val := (hN x0 _ (by rw [hy0v]; exact hyV.2)).2
  have w2 : P (ec y0) y0.val := hwit y0
  refine ⟨hsrc x _ (by rw [hx0, ← hy0v]; exact hmem _ _ w1), ?_⟩
  obtain ⟨L, hL, _⟩ := hb (ec x0) (ec y0) y0.val w1 w2
  let Dg : Par k →L[ℝ] Par k :=
    (ρ y0 : Par k →L[ℝ] Par k).comp (L.comp ((ρ x0).symm : Par k →L[ℝ] Par k))
  refine ⟨Dg, ?_, ?_⟩
  · have hfun : (fun v => F y ((F x).symm v)) =
        fun v => ρ y0 (ec y0 ((ec x0).symm ((ρ x0).symm v))) := by
      funext v
      simp [F, hx0, hy0]
    have hpt : F x y.val = ρ x0 (ec x0 y0.val) := by
      simp [F, hx0, hy0v]
    rw [hfun, hpt]
    refine (ρ y0).hasFDerivAt.comp _ ?_
    refine HasFDerivAt.comp (g := fun w => ec y0 ((ec x0).symm w)) _ ?_ (ρ x0).symm.hasFDerivAt
    simpa using hL
  · by_cases hk0 : 0 < k
    swap
    · have : Module.finrank ℝ (Par k) = 0 := by
        simp only [finrank_euclideanSpace_fin]
        omega
      haveI : Subsingleton (Par k) := Module.finrank_zero_iff.1 this
      have h1 : Dg.toLinearMap = LinearMap.id := Subsingleton.elim _ _
      rw [h1, LinearMap.det_id]
      exact one_pos
    have hsame : σ (ec x0) y0.val = σ (ec x0) x0.val :=
      hV0 (show y0.val ∈ V0 by rw [hy0v]; exact hyV.1) w1
    have hpos := hσ (ec x0) (ec y0) y0.val L w1 w2 hL
    have hdx := hρ x0 hk0
    have hdy := hρ y0 hk0
    have hsq : ((σ (ec x0) x0.val : ℤ) : ℝ) * ((σ (ec x0) x0.val : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (σ (ec x0) x0.val) with h1 | h1 <;> simp [h1]
    have hinv : LinearMap.det ((ρ x0).symm.toLinearEquiv : Par k →ₗ[ℝ] Par k) =
        ((σ (ec x0) x0.val : ℤ) : ℝ) := by
      have hprod : LinearMap.det ((ρ x0).toLinearEquiv : Par k →ₗ[ℝ] Par k) *
          LinearMap.det ((ρ x0).symm.toLinearEquiv : Par k →ₗ[ℝ] Par k) = 1 := by
        rw [← LinearMap.det_comp]
        have : ((ρ x0).toLinearEquiv : Par k →ₗ[ℝ] Par k).comp
            ((ρ x0).symm.toLinearEquiv : Par k →ₗ[ℝ] Par k) = LinearMap.id := by
          ext v; simp
        rw [this, LinearMap.det_id]
      rw [hdx] at hprod
      calc _ = (((σ (ec x0) x0.val : ℤ) : ℝ) * ((σ (ec x0) x0.val : ℤ) : ℝ)) *
            LinearMap.det ((ρ x0).symm.toLinearEquiv : Par k →ₗ[ℝ] Par k) := by
            rw [hsq, one_mul]
        _ = _ := by rw [mul_assoc, hprod, mul_one]
    have hD : LinearMap.det Dg.toLinearMap =
        ((σ (ec y0) y0.val : ℤ) : ℝ) * (LinearMap.det L.toLinearMap *
          ((σ (ec x0) x0.val : ℤ) : ℝ)) := by
      have : Dg.toLinearMap = ((ρ y0).toLinearEquiv : Par k →ₗ[ℝ] Par k).comp
          (L.toLinearMap.comp ((ρ x0).symm.toLinearEquiv : Par k →ₗ[ℝ] Par k)) := rfl
      rw [this, LinearMap.det_comp, LinearMap.det_comp, hdy, hinv]
    rw [hsame] at hpos
    rw [hD]
    calc (0:ℝ) < ((σ (ec x0) x0.val : ℤ) : ℝ) * ((σ (ec y0) y0.val : ℤ) : ℝ) *
          LinearMap.det L.toLinearMap := hpos
      _ = _ := by ring

open AtlasRegularityStages in
theorem smoothOrientation_of (ha : ChartExistence) (hb : ChartTransition) (hs : ChartSign)
    (hd : OrientCriterion) : SmoothOrientation := by
  intro E X _ _ _ _ M atlas J β D g n hD hhol Idx _ data hch hinc hglue
  intro c hc1 τ htop hT2 A
  letI := τ A
  letI := paramTopology (FinFam data A)
  intro d m R hopen hlm hman
  have Ha := ha M atlas J β D g n hD hhol Idx data hch hinc hglue c hc1 τ htop hT2 A hopen hlm hman
  have Hb := hb M atlas J β D g n hD hhol Idx data hch hinc hglue c hc1 τ htop hT2 A hopen hlm hman
  have Hs := hs M atlas J β D g n hD hhol Idx data hch hinc hglue c hc1 τ htop hT2 A hopen hlm hman
    Hb
  obtain ⟨σ, hσ, hσc⟩ := Hs
  haveI : @T2Space _ (τ A) := hT2 A
  haveI : Small.{0} (ThickenedMapSpace J β (FinFam data A)) := small_thickened
  haveI : Small.{0} ↥(locus J β (FinFam data A)) := inferInstance
  obtain ⟨Y, tY, h, f, hf⟩ := glue_orientation (smoothPart J β (FinFam data A))
    (fun e z => SmoothAt e z) Ha (fun _ _ hz => And.left hz) Hb σ hσ hσc hd
  -- 源直线
  obtain ⟨q⟩ := coeff_homeo (FinFam data A)
  haveI : T2Space (Coeff (FinFam data A)) := q.symm.t2Space
  obtain ⟨f0, _⟩ := hd (Coeff (FinFam data A)) Set.univ isOpen_univ d
    (fun _ => q.toPartialHomeomorph) (fun _ => by simp) (fun _ =>
      ⟨Set.univ, isOpen_univ, trivial, fun _ _ =>
        ⟨by simp, ContinuousLinearMap.id ℝ _, by
          have : (fun v => q.toPartialHomeomorph (q.toPartialHomeomorph.symm v)) = id := by
            funext v; simp
          rw [this]; exact hasFDerivAt_id _, by
          simp⟩⟩)
  let g0 := f0 ⟨0, trivial⟩
  refine ⟨Y, tY, h, fun y => g0.symm.trans (f y), fun y v => ?_⟩
  obtain ⟨U, hU, hyU, hUS, z, hz, hrep⟩ := hf y (g0.symm v)
  exact ⟨U, hU, hyU, hUS, z, hz, fun w hw => hrep w hw⟩

theorem proved :
    ImplicitAtlas.Full.GW.SmoothOrient.ChartExistence →
    ImplicitAtlas.Full.GW.SmoothOrient.ChartTransition →
    ImplicitAtlas.Full.GW.SmoothOrient.ChartSign →
    ImplicitAtlas.Full.GW.AtlasRegularityStages.SmoothOrientation :=
  fun ha hb hs => smoothOrientation_of ha hb hs
    @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Main.proved

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientAssemble.Main
