import ImplicitAtlas.Specs.Full.GW.SliceComparisonStages

/-!
# Restriction of a vertical chart from `B` to `A`

Given `A ⊆ B`, `a.classOf ∈ zeroLocus data β A B`, and `forget hs a.classOf hx ∈ locus J β (FinFam data A)`,
restricting any `B`-chart `b : Chart M` to `M.U × supported data A B` yields an `A`-chart for
`a.val.restrict h hz`. By `ChartObligations` invariance, `fderiv ℝ b.F b.center` is surjective on
`M.U × supported data A B`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg

section Restrict

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {Idx : Type} [DecidableEq Idx] {data : Idx → ThickeningDatum g n atlas J}

/-- The restricted vertical derivative is surjective onto `M.Y` using only coefficients in
`supported data A B`. -/
theorem restrict_surjective
    (hChart : ∀ I : Finset Idx, ChartObligations J β (FinFam data I))
    {A B : Finset Idx} (h : A ⊆ B) (hs : ForgetStable (data := data) β A B h)
    (a : StableThickened J β (FinFam data B))
    (hx : a.classOf ∈ zeroLocus data β A B)
    (hregA : forget hs a.classOf hx ∈ locus J β (FinFam data A))
    {k : ℕ} {p : ℝ} {M : Model a.val k p} (b : Chart M) :
    ∀ y : M.Y, ∃ w : M.U × M.E,
      fderiv ℝ b.F b.center w = y ∧ M.coeff w.2 ∈ supported data A B := by
  have hz : ∀ j : ↥B, j.1 ∉ A → a.val.param j = 0 := hx
  let aA : StableThickened J β (FinFam data A) :=
    ⟨a.val.restrict h hz, hs a.val hz a.2⟩
  let Esub : Submodule ℝ M.E := (supported data A B).comap M.coeff.toLinearMap
  have hmem_ext : ∀ eA : Coeff (FinFam data A),
      M.coeff (M.coeff.symm (fun j : ↥B =>
        if hj : j.1 ∈ A then eA ⟨j.1, hj⟩ else 0)) ∈ supported data A B := by
    intro eA j hj
    rw [M.coeff.apply_symm_apply]
    exact dif_neg hj
  let coeffA : ↥Esub ≃ₗ[ℝ] Coeff (FinFam data A) :=
    { toFun := fun e i => M.coeff e.val (inclEmb h i)
      map_add' := fun e₁ e₂ => by
        funext i
        change M.coeff (e₁.val + e₂.val) (inclEmb h i) = _
        rw [map_add]; rfl
      map_smul' := fun c e => by
        funext i
        change M.coeff (c • e.val) (inclEmb h i) = _
        rw [map_smul]; rfl
      invFun := fun eA =>
        ⟨M.coeff.symm (fun j : ↥B => if hj : j.1 ∈ A then eA ⟨j.1, hj⟩ else 0),
          hmem_ext eA⟩
      left_inv := fun e => by
        apply Subtype.ext
        apply M.coeff.injective
        rw [M.coeff.apply_symm_apply]
        funext j
        by_cases hj : j.1 ∈ A
        · rw [dif_pos hj]; rfl
        · rw [dif_neg hj]
          exact (e.property j hj).symm
      right_inv := fun eA => by
        funext i
        change M.coeff (M.coeff.symm (fun j : ↥B =>
          if hj : j.1 ∈ A then eA ⟨j.1, hj⟩ else 0)) (inclEmb h i) = eA i
        rw [M.coeff.apply_symm_apply]
        exact dif_pos i.2 }
  let HA : Cover aA.val :=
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
  let MA : Model aA.val k p :=
    { order := M.order
      H := HA
      U := M.U
      E := ↥Esub
      coeff := coeffA
      Y := M.Y
      ξ := M.ξ
      η := M.η
      source := M.source
      target := M.target
      snorm := M.snorm
      tnorm := M.tnorm }
  let cA : Coordinates MA :=
    { exp := b.exp
      based := b.based
      smooth := b.smooth
      linearization := b.linearization
      transport := b.transport
      complexLinear := b.complexLinear
      identity := b.identity
      smoothTransport := b.smoothTransport
      radius := b.radius
      isOpen := b.isOpen
      zero_mem := b.zero_mem
      continuousRep := b.continuousRep }
  let φA : MA.U → Lifts aA.val := fun t i => b.φ t (inclEmb h i)
  have hextA : Extends cA φA := by
    refine ⟨?_, fun i => ⟨(b.extendsMap.2 (inclEmb h i)).1, (b.extendsMap.2 (inclEmb h i)).2⟩⟩
    funext i z
    exact congrFun (congrFun b.extendsMap.1 (inclEmb h i)) z
  let incl : MA.U × MA.E →L[ℝ] M.U × M.E :=
    ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ M.U) Esub.subtypeL
  let FA : MA.U × MA.E → MA.Y := fun q => b.F (incl q)
  have heqA : ∀ q : MA.U × MA.E, q.1 ∈ cA.radius → MA.η (FA q) = raw cA φA q := by
    intro q hq
    refine (b.equation (incl q) hq).trans ?_
    funext z v
    unfold raw
    dsimp only [incl, ContinuousLinearMap.id_apply, Submodule.subtypeL_apply]
    congr 1
    have hres : residual
        (normalizedDbar J a.val.domain.curve.surface a.val.domain.curve.ν
          (vary b.toCoordinates q.1))
        (fun i => (FinFam data A i).pulled a.val.domain (vary b.toCoordinates q.1) (φA q.1 i))
        (MA.coeff q.2) =
      residual
        (normalizedDbar J a.val.domain.curve.surface a.val.domain.curve.ν
          (vary b.toCoordinates q.1))
        (fun j => (FinFam data B j).pulled a.val.domain (vary b.toCoordinates q.1) (b.φ q.1 j))
        (M.coeff q.2.val) :=
      residual_restrict (inclEmb h) _
        (fun j => (FinFam data B j).pulled a.val.domain (vary b.toCoordinates q.1) (b.φ q.1 j))
        (M.coeff q.2.val)
        (fun j hj => q.2.property j (fun hjA => hj ⟨⟨j.1, hjA⟩, rfl⟩))
    exact (congrFun (congrFun hres z) v).symm
  have hdiffA : ContDiffOn ℝ 1 FA (cA.radius ×ˢ Set.univ) :=
    b.differentiable.comp incl.contDiff.contDiffOn (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  let bA : Chart MA :=
    { toCoordinates := cA
      φ := φA
      extendsMap := hextA
      F := FA
      equation := heqA
      differentiable := hdiffA }
  have hcenter : incl bA.center = b.center := by
    refine Prod.ext rfl ?_
    apply M.coeff.injective
    change M.coeff (coeffA.symm aA.val.param).val = M.coeff (M.coeff.symm a.val.param)
    rw [M.coeff.apply_symm_apply]
    funext j
    show M.coeff (M.coeff.symm (fun k : ↥B =>
      if hk : k.1 ∈ A then aA.val.param ⟨k.1, hk⟩ else 0)) j = a.val.param j
    rw [M.coeff.apply_symm_apply]
    by_cases hj : j.1 ∈ A
    · rw [dif_pos hj]; rfl
    · rw [dif_neg hj, hz j hj]
  have hsurjA : Function.Surjective (fderiv ℝ bA.F bA.center) := by
    obtain ⟨a', ha', k', p', N', h', hreg'⟩ := hregA
    have heq_cls : aA.classOf = a'.classOf := by
      rw [← forget_mk hs a hz hx, ← ha']
    exact ((hChart A).2 aA a' heq_cls k p k' p' MA N' bA h').2 hreg'.2.1
  have hderiv : ∀ q : MA.U × MA.E,
      fderiv ℝ bA.F bA.center q = fderiv ℝ b.F b.center (incl q) := by
    intro q
    have hmem : b.center ∈ b.radius ×ˢ (Set.univ : Set M.E) := ⟨b.zero_mem, Set.mem_univ _⟩
    have hdb : DifferentiableAt ℝ b.F (incl bA.center) := by
      rw [hcenter]
      exact (b.differentiable.differentiableOn (by simp)).differentiableAt
        ((b.isOpen.prod isOpen_univ).mem_nhds hmem)
    have hcomp : HasFDerivAt FA ((fderiv ℝ b.F (incl bA.center)).comp incl) bA.center :=
      hdb.hasFDerivAt.comp bA.center incl.hasFDerivAt
    have := DFunLike.congr_fun hcomp.fderiv q
    rw [hcenter] at this
    exact this
  intro y
  obtain ⟨q, hq⟩ := hsurjA y
  refine ⟨incl q, ?_, q.2.property⟩
  rw [← hderiv q]
  exact hq

end Restrict

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg
