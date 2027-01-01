import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Impl.Full.GW.ForgetStable.Main
import ImplicitAtlas.Impl.Full.WT.StableInput.Small

/-!
# Pardon §9.2: Reduction of the covering axiom to pointwise covering

Given `CoveringPoint a` at every stable map `a : StableMap J β g n`, we construct a small
indexing type `Idx := Shrink.{0} (StableMapSpace J β g n)` (using `WT.CurveCode` to prove
`Small.{0}`), pick a representative stable map and its covering thickening datum for each
isomorphism class, take `hst := forgetStableStatement`, and show that every class in `M_∅`
lies in the image of the regular zero locus of its singleton index `{i}`.
-/

noncomputable section

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.CoveringReduction.Main

section Helpers

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}

/-- `StableMapSpace J β g n` is small (lives in `Type 0` up to equivalence), via `WT.CurveCode`. -/
private theorem small_stableMapSpace : Small.{0} (StableMapSpace J β g n) := by
  classical
  let Code : Type := Σ c : ImplicitAtlas.Full.WT.CurveCode g n, (c.T → X)
  let encode : StableMapSpace J β g n → Code := fun x =>
    let a := Quotient.out x
    let hc := ImplicitAtlas.Full.WT.exists_code a.domain
    let e := hc.choose_spec.some
    ⟨hc.choose, fun y => a.u (e.hom.symm y)⟩
  have h_iso : ∀ {a b : StableMap J β g n} {ca cb : ImplicitAtlas.Full.WT.CurveCode g n}
      (ea : MarkedCurve.Iso a.domain ca.curve) (eb : MarkedCurve.Iso b.domain cb.curve),
      (⟨ca, fun y => a.u (ea.hom.symm y)⟩ : Code) =
        ⟨cb, fun y => b.u (eb.hom.symm y)⟩ →
      a.Isomorphic b := by
    intro a b ca cb ea eb h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    have hu := eq_of_heq h2
    refine ⟨ea.trans eb.symm, fun z => ?_⟩
    have hz := congrFun hu (ea.hom z)
    rw [Equiv.symm_apply_apply] at hz
    exact hz
  refine small_of_injective (f := encode) fun x y hxy => ?_
  have h := h_iso (ImplicitAtlas.Full.WT.exists_code (Quotient.out x).domain).choose_spec.some
    (ImplicitAtlas.Full.WT.exists_code (Quotient.out y).domain).choose_spec.some hxy
  calc x = Quotient.mk _ (Quotient.out x) := (Quotient.out_eq x).symm
    _ = Quotient.mk _ (Quotient.out y) := Quotient.sound h
    _ = y := Quotient.out_eq y

/-- Reindexing the finite index type leaves `residual` unchanged. -/
private theorem residual_reindex {ι ι' : Type} [Fintype ι] [Fintype ι']
    {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (σ : ι' ≃ ι) (b : Y) (L : ∀ i, E i →ₗ[ℝ] Y) (e : ∀ i, E i) :
    GW.residual (E := fun j => E (σ j)) b (fun j => L (σ j)) (fun j => e (σ j)) =
      GW.residual b L e := by
  unfold GW.residual
  congr 1
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

/-- Reindex a `ThickenedMap` along an equivalence `σ : ι' ≃ ι` of index types. -/
private def reindexThickenedMap {ι ι' : Type} [Fintype ι] [Fintype ι']
    {α : ι → ThickeningDatum g n atlas J} (σ : ι' ≃ ι)
    (b : ThickenedMap J β α) : ThickenedMap J β (α ∘ σ) where
  domain := b.domain
  u := b.u
  smooth := b.smooth
  incident j := b.incident (σ j)
  φ j := b.φ (σ j)
  identifies j := b.identifies (σ j)
  param j := b.param (σ j)
  equation := (residual_reindex σ _ (fun i => (α i).pulled b.domain b.u (b.φ i)) b.param).trans
    b.equation
  represents := b.represents

/-- Reindexing preserves `thickAut`. -/
private theorem thickAut_reindex {ι ι' : Type} [Fintype ι] [Fintype ι']
    {α : ι → ThickeningDatum g n atlas J} (σ : ι' ≃ ι) (b : ThickenedMap J β α) :
    thickAut (reindexThickenedMap σ b) = thickAut b := by
  ext τ
  simp only [thickAut, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun i z => ?_⟩
    have hk : ∀ i', σ (σ.symm i) = i' → b.φ i' (τ z) = b.φ i' z := by
      rintro _ rfl
      exact h4 (σ.symm i) z
    exact hk i (σ.apply_symm_apply i)
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun j z => h4 (σ j) z⟩

/-- Reindexing preserves stability. -/
private theorem isStable_reindex {ι ι' : Type} [Fintype ι] [Fintype ι']
    {α : ι → ThickeningDatum g n atlas J} (σ : ι' ≃ ι) (b : ThickenedMap J β α)
    (hb : b.IsStable) : (reindexThickenedMap σ b).IsStable := by
  change (thickAut (reindexThickenedMap σ b)).Finite
  rw [thickAut_reindex]
  exact hb

/-- Linear equivalence of coefficient spaces induced by an index equivalence `σ : ι' ≃ ι`. -/
private def reindexCoeff {ι ι' : Type} [Fintype ι] [Fintype ι']
    {α : ι → ThickeningDatum g n atlas J} (σ : ι' ≃ ι) :
    Coeff α ≃ₗ[ℝ] Coeff (α ∘ σ) where
  toFun e j := e (σ j)
  invFun e i := cast (congrArg (fun k => (α k).E) (σ.apply_symm_apply i)) (e (σ.symm i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv e := funext fun i => by
    change cast (congrArg (fun k => (α k).E) (σ.apply_symm_apply i)) (e (σ (σ.symm i))) = e i
    have haux : ∀ (i' : ι) (h : i' = i), cast (congrArg (fun k => (α k).E) h) (e i') = e i := by
      rintro _ rfl; rfl
    exact haux (σ (σ.symm i)) (σ.apply_symm_apply i)
  right_inv e := funext fun j => by
    change cast (congrArg (fun k => (α k).E) (σ.apply_symm_apply (σ j))) (e (σ.symm (σ j))) = e j
    have haux : ∀ (j' : ι') (h : σ j' = σ j),
        cast (congrArg (fun k => (α k).E) h) (e j') = e j := by
      intro j' h
      have hj : j' = j := σ.injective h
      subst hj
      rfl
    exact haux (σ.symm (σ j)) (σ.apply_symm_apply (σ j))

/-- Reindexing preserves `Vertical.Regular`. -/
private theorem regular_reindex {ι ι' : Type} [Fintype ι] [Fintype ι']
    {α : ι → ThickeningDatum g n atlas J} (σ : ι' ≃ ι) {b : ThickenedMap J β α}
    (hb : Vertical.Regular b) : Vertical.Regular (reindexThickenedMap σ b) := by
  obtain ⟨k, p, M, ch, hreg⟩ := hb
  let b' := reindexThickenedMap σ b
  let H' : Vertical.Cover b' :=
    { count := M.H.count
      dim := M.H.dim
      frame := M.H.frame
      coord := M.H.coord
      smooth := M.H.smooth
      inv := M.H.inv
      core := M.H.core
      isOpen := M.H.isOpen
      compact := M.H.compact
      covers := M.H.covers
      center := M.H.center
      fits := M.H.fits }
  let M' : Vertical.Model b' k p :=
    { order := M.order
      H := H'
      U := M.U
      E := M.E
      coeff := M.coeff.trans (reindexCoeff σ)
      Y := M.Y
      ξ := M.ξ
      η := M.η
      source := M.source
      target := M.target
      snorm := M.snorm
      tnorm := M.tnorm }
  let c' : Vertical.Coordinates M' :=
    { exp := ch.exp
      based := ch.based
      smooth := ch.smooth
      linearization := ch.linearization
      transport := ch.transport
      complexLinear := ch.complexLinear
      identity := ch.identity
      smoothTransport := ch.smoothTransport
      radius := ch.radius
      isOpen := ch.isOpen
      zero_mem := ch.zero_mem
      continuousRep := ch.continuousRep }
  let φ' : M'.U → Vertical.Lifts b' := fun t j z => ch.φ t (σ j) z
  have hext : Vertical.Extends c' φ' := by
    refine ⟨?_, fun j => ⟨(ch.extendsMap.2 (σ j)).1, (ch.extendsMap.2 (σ j)).2⟩⟩
    funext j z
    exact congrFun (congrFun ch.extendsMap.1 (σ j)) z
  have heq : ∀ q : M'.U × M'.E, q.1 ∈ c'.radius → M'.η (ch.F q) = Vertical.raw c' φ' q := by
    intro q hq
    refine (ch.equation q hq).trans ?_
    funext z v
    unfold Vertical.raw
    dsimp only
    congr 1
    have hres := residual_reindex σ
      (normalizedDbar J b.domain.curve.surface b.domain.curve.ν (Vertical.vary ch.toCoordinates q.1))
      (fun i => (α i).pulled b.domain (Vertical.vary ch.toCoordinates q.1) (ch.φ q.1 i))
      (M.coeff q.2)
    exact congrFun (congrFun hres.symm z) v
  let ch' : Vertical.Chart M' :=
    { toCoordinates := c'
      φ := φ'
      extendsMap := hext
      F := ch.F
      equation := heq
      differentiable := ch.differentiable }
  have hcenter : ch'.center = ch.center := by
    refine Prod.ext rfl ?_
    change (M.coeff.trans (reindexCoeff σ)).symm (reindexCoeff σ b.param) = M.coeff.symm b.param
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
  refine ⟨k, p, M', ch', ?_⟩
  change verticalRegular ch.F ch'.center (thickAut b')
  rw [hcenter, thickAut_reindex]
  exact hreg

/-- Transport a regular zero on `singleData (data i)` to `FinFam data {i}`. -/
private theorem exists_singleton_lift {Idx : Type} [DecidableEq Idx]
    (data : Idx → ThickeningDatum g n atlas J) (i : Idx)
    (b : StableThickened J β (singleData (data i)))
    (hreg : Vertical.Regular b.1) (hparam : b.1.param () = 0) :
    ∃ b' : StableThickened J β (FinFam data ({i} : Finset Idx)),
      (∀ k : ↥({i} : Finset Idx), b'.1.param k = 0) ∧
      Vertical.Regular b'.1 ∧
      ∃ e : MarkedCurve.Iso b'.1.domain b.1.domain, ∀ z, b'.1.u z = b.1.u (e.hom z) := by
  let σ : ↥({i} : Finset Idx) ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨i, Finset.mem_singleton_self i⟩,
     fun j => Subtype.ext (Finset.mem_singleton.mp j.2).symm, fun _ => rfl⟩
  have hα : singleData (data i) ∘ σ = FinFam data ({i} : Finset Idx) := by
    funext j
    simp [FinFam, singleData, Finset.mem_singleton.mp j.2]
  have aux : ∀ (α' : ↥({i} : Finset Idx) → ThickeningDatum g n atlas J),
      singleData (data i) ∘ σ = α' →
      ∃ b' : StableThickened J β α',
        (∀ k : ↥({i} : Finset Idx), b'.1.param k = 0) ∧
        Vertical.Regular b'.1 ∧
        ∃ e : MarkedCurve.Iso b'.1.domain b.1.domain, ∀ z, b'.1.u z = b.1.u (e.hom z) := by
    rintro _ rfl
    exact ⟨⟨reindexThickenedMap σ b.1, isStable_reindex σ b.1 b.2⟩,
      fun _ => hparam, regular_reindex σ hreg, ⟨MarkedCurve.Iso.refl _, fun _ => rfl⟩⟩
  exact aux _ hα

end Helpers

/-- **Pardon §9.2**: pointwise covering (`CoveringPoint` at every stable map) implies the
covering axiom (`CoveringAxiom`). -/
theorem proved :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
      (β : H₂ X) (g n : ℕ),
      (∀ a : StableMap J β g n, CoveringPoint (atlas := atlas) a) →
        CoveringAxiom atlas J β g n := by
  classical
  intro V _ _ X _ _ W atlas J β g n hcov
  haveI : Small.{0} (StableMapSpace J β g n) := small_stableMapSpace
  let Idx : Type := Shrink.{0} (StableMapSpace J β g n)
  let rep : Idx → StableMap J β g n := fun i =>
    Quotient.out ((equivShrink (StableMapSpace J β g n)).symm i)
  have hrep : ∀ i : Idx, (rep i).classOf = (equivShrink (StableMapSpace J β g n)).symm i :=
    fun i => Quotient.out_eq _
  have hpt : ∀ i : Idx, ∃ (d : ThickeningDatum g n atlas J)
      (h : d.incident (rep i).domain (rep i).u)
      (φ : (rep i).domain.curve.C → d.C)
      (hφ : d.IsFibreIdentification (rep i).domain (rep i).u h φ),
      pointAtZero (rep i) d h φ hφ ∈ Vertical.locus J β (singleData d) := by
    intro i
    obtain ⟨m, lam, _, _, D, r, hr, F, hp, lamF, h, φ, hφ, _, hreg⟩ := hcov (rep i)
    exact ⟨datumOfExtension D hr F hp lamF, h, φ, hφ, hreg⟩
  choose data hinc φ hφ hreg using hpt
  let hst : ForgetStableStatement data β := forgetStableStatement data β
  refine ⟨Idx, inferInstance, data, hst, ?_⟩
  unfold Covering regularImage
  ext x
  simp only [Set.mem_univ, iff_true, Set.mem_iUnion, Set.mem_image]
  let i : Idx := equivShrink (StableMapSpace J β g n)
    (emptyEquiv (J := J) (β := β) (α := FinFam data (∅ : Finset Idx)) x)
  obtain ⟨b, hb_eq, hb_reg⟩ := hreg i
  have hb_param : b.1.param () = 0 := by
    have h1 : sParam () b.classOf = sParam () (pointAtZero (rep i) (data i) (hinc i) (φ i) (hφ i)) :=
      congrArg (sParam ()) hb_eq
    simpa [pointAtZero, thickenedAtZero] using h1
  obtain ⟨e_iso⟩ := Quotient.exact hb_eq
  obtain ⟨b', hb'_param, hb'_reg, e_dom, he_u⟩ :=
    exists_singleton_lift data i b hb_reg hb_param
  have hb'_zero : b'.classOf ∈ zeroLocus data β ∅ {i} := fun k _ => hb'_param k
  refine ⟨{i}, ⟨b'.classOf, hb'_zero⟩, ⟨b', rfl, hb'_reg⟩, ?_⟩
  change forget (hst ∅ {i} (Finset.empty_subset {i})) b'.classOf hb'_zero = x
  rw [forget_mk (hst ∅ {i} (Finset.empty_subset {i})) b' (fun k _ => hb'_param k) hb'_zero]
  apply (emptyEquiv (J := J) (β := β) (α := FinFam data (∅ : Finset Idx))).injective
  have hclass :
      emptyEquiv (J := J) (β := β) (α := FinFam data (∅ : Finset Idx))
        (StableThickened.classOf ⟨b'.1.restrict (Finset.empty_subset {i})
          (fun k _ => hb'_param k), hst ∅ {i} (Finset.empty_subset {i}) b'.1
            (fun k _ => hb'_param k) b'.2⟩) = (rep i).classOf := by
    refine Quotient.sound (s := stableMapSetoid J β g n) ?_
    refine ⟨e_dom.trans e_iso.hom, fun z => ?_⟩
    exact (he_u z).trans (e_iso.u_eq (e_dom.hom z))
  rw [hclass, hrep i]
  exact Equiv.symm_apply_apply (equivShrink (StableMapSpace J β g n)) _

end ImplicitAtlas.Impl.Full.GW.CoveringReduction.Main

end
