import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Atlas
import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts
import ImplicitAtlas.Specs.Full.GW.GromovWitten

/-!
# Equivariance of the regular locus on GW charts

Pardon, arXiv:1309.2370v6, Definition 9.2.4:
* `movingIdentification_smul`: `movingIdentification` is preserved by `γ • φ`.
* `pulledForm_smul_of_moving`: `(γ • φ)^* λ(γ • e) = φ^* λ(e)` assuming only `movingIdentification`.
* `reg_act`: the regular locus `chartReg` is invariant under `chartAct`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.ChartEquivariance

section MovingPullback

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}

theorem movingIdentification_smul (d : ThickeningDatum g n atlas J) (A : MarkedCurve g n)
    (u : A.curve.C → X) (φ : A.curve.C → d.C)
    (hφ : movingIdentification d A u φ) (γ : d.Γ) :
    movingIdentification d A u (fun z => γ • φ z) := by
  obtain ⟨hbdry, htrans, m, f, hf, hcar⟩ := hφ
  obtain ⟨τ, ε, hε⟩ := d.family.actsByIso γ m
  let ε' : MarkedCurve.Iso (dropAux (n := n) (r := d.r) (d.family.obj m).val)
      (dropAux (n := n) (r := d.r) (d.family.obj (γ • m)).val) :=
    { lift := ε.lift
      hom := ε.hom
      hom_ν := ε.hom_ν
      hom_mark := fun i => by
        have hm := ε.hom_mark (Fin.castAdd d.r i)
        change ε.hom ((d.family.obj m).val.mark (Fin.castAdd d.r i)) =
          (d.family.obj (γ • m)).val.mark (auxIndex n τ (Fin.castAdd d.r i)) at hm
        have hc : auxIndex n τ (Fin.castAdd d.r i) = Fin.castAdd d.r i := by
          rw [← finSumFinEquiv_apply_left, auxIndex_apply]
          rfl
        rw [hc] at hm
        exact hm }
  refine ⟨hbdry, htrans, γ • m, f.trans ε', ?_, ?_⟩
  · intro z
    show γ • φ z = (d.family.realise (γ • m) (ε.hom (f.hom z))).val
    rw [hf z]
    exact hε (f.hom z)
  · intro z
    rw [hcar z]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨τ⁻¹ j, ?_⟩
      show ε.hom (f.hom z) = (d.family.obj (γ • m)).val.mark (Fin.natAdd n (τ⁻¹ j))
      rw [hj]
      have hm := ε.hom_mark (Fin.natAdd n j)
      change ε.hom ((d.family.obj m).val.mark (Fin.natAdd n j)) =
        (d.family.obj (γ • m)).val.mark (auxIndex n τ (Fin.natAdd n j)) at hm
      have hn : auxIndex n τ (Fin.natAdd n j) = Fin.natAdd n (τ⁻¹ j) := by
        rw [← finSumFinEquiv_apply_right, auxIndex_apply]
        rfl
      rw [hn] at hm
      exact hm
    · rintro ⟨k, hk⟩
      refine ⟨τ k, ?_⟩
      apply ε.hom.injective
      have hm := ε.hom_mark (Fin.natAdd n (τ k))
      change ε.hom ((d.family.obj m).val.mark (Fin.natAdd n (τ k))) =
        (d.family.obj (γ • m)).val.mark (auxIndex n τ (Fin.natAdd n (τ k))) at hm
      have hn : auxIndex n τ (Fin.natAdd n (τ k)) = Fin.natAdd n k := by
        rw [← finSumFinEquiv_apply_right, auxIndex_apply]
        simp
      rw [hn] at hm
      exact hk.trans hm.symm

theorem movingIdentification_map_eq {d : ThickeningDatum g n atlas J} {A : MarkedCurve g n}
    {u : A.curve.C → X} {φ : A.curve.C → d.C}
    (hφ : movingIdentification d A u φ) :
    ∃ (m : d.M) (ψ : A.curve.surface.carrier → (d.family.geom.norm m).surface.carrier),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ∧
      (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) =
        fun z => ((d.family.geom.norm m).ν (ψ z)).val := by
  obtain ⟨_, _, m, f, hf, _⟩ := hφ
  refine ⟨m, fun z => d.family.norm m (f.lift z), ?_, ?_⟩
  · exact contMDiff_real_of_complex ((d.family.norm m).contMDiff.comp f.lift.contMDiff)
  · funext z
    rw [hf]
    have h1 : f.hom (A.curve.ν z) = (d.family.obj m).val.curve.ν (f.lift z) := f.hom_ν z
    rw [h1]
    exact congrArg Subtype.val (d.family.descent m _)

theorem movingIdentification_contMDiff_comp {d : ThickeningDatum g n atlas J} {A : MarkedCurve g n}
    {u : A.curve.C → X} {φ : A.curve.C → d.C}
    (hφ : movingIdentification d A u φ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r)) ∞
      (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) := by
  obtain ⟨m, ψ, hψ, hf⟩ := movingIdentification_map_eq hφ
  rw [hf]
  exact (d.family.geom.norm m).smooth.comp hψ

theorem movingIdentification_deriv_mem_vertical {d : ThickeningDatum g n atlas J}
    {A : MarkedCurve g n} {u : A.curve.C → X} {φ : A.curve.C → d.C}
    (hφ : movingIdentification d A u φ)
    (z : A.curve.surface.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r))
      (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) z v ∈
        d.family.vertical (φ (A.curve.ν z)) := by
  obtain ⟨m, ψ, hψ, hf⟩ := movingIdentification_map_eq hφ
  have key : ∀ Ψ : A.curve.surface.carrier → d.C,
      Ψ = (fun z => ((d.family.geom.norm m).ν (ψ z)).val) →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r)) Ψ z v ∈ d.family.vertical (Ψ z) := by
    intro Ψ hΨ
    subst hΨ
    have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, TotalModel g (n + d.r))) z
      (g := fun q => ((d.family.geom.norm m).ν q).val) (f := ψ)
      (((d.family.geom.norm m).smooth).mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r))
      ((fun q => ((d.family.geom.norm m).ν q).val) ∘ ψ) z v ∈ _
    rw [h1]
    exact (d.family.geom.norm m).vertical (ψ z) _
  exact key _ hf

open Classical in
theorem pulledForm_of_regular_of_moving {d : ThickeningDatum g n atlas J} {A : MarkedCurve g n}
    {u : A.curve.C → X} {φ : A.curve.C → d.C}
    (hφ : movingIdentification d A u φ) (e : d.E)
    (z : A.curve.surface.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) z)
    (hc : φ (A.curve.ν z) ∈ d.family.regular) :
    d.pulledForm A u φ e z v =
      d.lam e (d.family.atRegular _ hc) (u (A.curve.ν z))
        ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r))
          (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) z v,
          movingIdentification_deriv_mem_vertical hφ z v⟩ := by
  unfold ThickeningDatum.pulledForm
  exact dif_pos ⟨hc, movingIdentification_deriv_mem_vertical hφ z v⟩

theorem pulledForm_smul_of_moving {d : ThickeningDatum g n atlas J} {A : MarkedCurve g n}
    {u : A.curve.C → X} {φ : A.curve.C → d.C}
    (hφ : movingIdentification d A u φ) (γ : d.Γ) (e : d.E) :
    d.pulledForm A u (fun z => γ • φ z) (d.obstruction.act γ e) = d.pulledForm A u φ e := by
  funext z v
  have hsm := movingIdentification_smul d A u φ hφ γ
  by_cases hc : φ (A.curve.ν z) ∈ d.family.regular
  · have hc' : γ • φ (A.curve.ν z) ∈ d.family.regular := d.family.act_regular γ _ hc
    rw [pulledForm_of_regular_of_moving (φ := fun x => γ • φ x) hsm _ _ _ hc',
      pulledForm_of_regular_of_moving hφ _ _ _ hc]
    have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r))
          (fun z : A.curve.surface.carrier => γ • φ (A.curve.ν z)) z =
        (mfderiv 𝓘(ℝ, TotalModel g (n + d.r)) 𝓘(ℝ, TotalModel g (n + d.r))
          (fun c : d.C => γ • c) (φ (A.curve.ν z))).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r))
          (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) z) :=
      mfderiv_comp z ((d.family.actC γ).mdifferentiableAt (by simp))
        ((movingIdentification_contMDiff_comp hφ).mdifferentiableAt (by simp))
    have hv : (⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r))
          (fun z : A.curve.surface.carrier => γ • φ (A.curve.ν z)) z v,
          movingIdentification_deriv_mem_vertical hsm z v⟩ :
            d.family.vertical (γ • φ (A.curve.ν z))) =
        d.family.actVertical γ (φ (A.curve.ν z))
          ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r))
            (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) z v,
            movingIdentification_deriv_mem_vertical hφ z v⟩ := by
      apply Subtype.ext
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r))
          (fun z : A.curve.surface.carrier => γ • φ (A.curve.ν z)) z) v = _
      rw [hchain]
      rfl
    rw [hv]
    exact d.perturbation.equivariant γ e _ hc _ _
  · have hc' : γ • φ (A.curve.ν z) ∉ d.family.regular :=
      fun h' => hc ((ThickeningDatum.smul_mem_regular_iff γ _).1 h')
    rw [ThickeningDatum.pulledForm_of_not_regular (φ := fun x => γ • φ x) _ _ _ hc',
      ThickeningDatum.pulledForm_of_not_regular (φ := φ) _ _ _ hc]

end MovingPullback

section RegularAct

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Linear automorphism of `Coeff α` induced by `γ : ThickenedMap.Gamma α`. -/
def actCoeff (γ : ThickenedMap.Gamma α) : Coeff α ≃ₗ[ℝ] Coeff α where
  toFun e i := (α i).obstruction.act (γ i) (e i)
  map_add' _ _ := funext fun i => ((α i).obstruction.actLin (γ i)).map_add _ _
  map_smul' c _ := funext fun i => ((α i).obstruction.actLin (γ i)).map_smul c _
  invFun e i := (α i).obstruction.act (γ i)⁻¹ (e i)
  left_inv e := funext fun i => by
    show (α i).obstruction.act (γ i)⁻¹ ((α i).obstruction.act (γ i) (e i)) = e i
    rw [← ObstructionModule.act_mul, inv_mul_cancel, ObstructionModule.act_one]
  right_inv e := funext fun i => by
    show (α i).obstruction.act (γ i) ((α i).obstruction.act (γ i)⁻¹ (e i)) = e i
    rw [← ObstructionModule.act_mul, mul_inv_cancel, ObstructionModule.act_one]

theorem thickAut_act (γ : ThickenedMap.Gamma α) (a : ThickenedMap J β α) :
    thickAut (a.act γ) = thickAut a := by
  ext τ
  simp only [thickAut, Set.mem_setOf_eq]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, h3, fun i z => ?_⟩
  · exact MulAction.injective (γ i) (h4 i z)
  · exact congrArg (fun c => γ i • c) (h4 i z)

theorem regular_act (γ : ThickenedMap.Gamma α) {a : ThickenedMap J β α}
    (ha : Vertical.Regular a) : Vertical.Regular (a.act γ) := by
  obtain ⟨k, p, M, b, hreg⟩ := ha
  let H' : Vertical.Cover (a.act γ) :=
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
  let M' : Vertical.Model (a.act γ) k p :=
    { order := M.order
      H := H'
      U := M.U
      E := M.E
      coeff := M.coeff.trans (actCoeff γ)
      Y := M.Y
      ξ := M.ξ
      η := M.η
      source := M.source
      target := M.target
      snorm := M.snorm
      tnorm := M.tnorm }
  let c' : Vertical.Coordinates M' :=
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
  let φ' : M'.U → Vertical.Lifts (a.act γ) := fun t i z => γ i • b.φ t i z
  have hext : Vertical.Extends c' φ' := by
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · funext i z
      change γ i • b.φ 0 i z = γ i • a.φ i z
      rw [b.extendsMap.1]
    · exact ((α i).family.actC (γ i)).continuous.comp_continuousOn (b.extendsMap.2 i).1
    · intro t ht
      exact movingIdentification_smul (α i) a.domain (Vertical.vary b.toCoordinates t) (b.φ t i)
        ((b.extendsMap.2 i).2 t ht) (γ i)
  have heq : ∀ q : M'.U × M'.E, q.1 ∈ c'.radius → M'.η (b.F q) = Vertical.raw c' φ' q := by
    intro q hq
    refine (b.equation q hq).trans ?_
    funext z v
    unfold Vertical.raw
    dsimp only
    congr 1
    have hres : residual
        (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (Vertical.vary b.toCoordinates q.1))
        (fun i => (α i).pulled a.domain (Vertical.vary b.toCoordinates q.1) (b.φ q.1 i))
        (M.coeff q.2) =
      residual
        (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (Vertical.vary b.toCoordinates q.1))
        (fun i => (α i).pulled a.domain (Vertical.vary b.toCoordinates q.1) (φ' q.1 i))
        (M'.coeff q.2) := by
      refine (residual_congr _ _ _ _ _ (fun i => ?_)).symm
      exact pulledForm_smul_of_moving ((b.extendsMap.2 i).2 q.1 hq) (γ i) (M.coeff q.2 i)
    exact congrFun (congrFun hres z) v
  let b' : Vertical.Chart M' :=
    { toCoordinates := c'
      φ := φ'
      extendsMap := hext
      F := b.F
      equation := heq
      differentiable := b.differentiable }
  have hcenter : b'.center = b.center := by
    refine Prod.ext rfl ?_
    change (M.coeff.trans (actCoeff γ)).symm (actCoeff γ a.param) = M.coeff.symm a.param
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
  refine ⟨k, p, M', b', ?_⟩
  change verticalRegular b.F b'.center (thickAut (a.act γ))
  rw [hcenter, thickAut_act]
  exact hreg

theorem reg_act {Idx : Type} [DecidableEq Idx]
    {data : Idx → ThickeningDatum g n atlas J}
    {hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I)}
    (I : Finset Idx) (γ : GA.Gamma (gwLabels data) I)
    (y : ChartSpace data β hs I) (hy : y ∈ chartReg data β hs I) :
    chartAct data β hs I γ y ∈ chartReg data β hs I := by
  obtain ⟨a, ha, hreg⟩ := hy
  change chartPt data β hs I (chartAct data β hs I γ y) ∈
    Vertical.locus J β (FinFam data I)
  unfold chartAct
  rw [Equiv.apply_symm_apply]
  refine ⟨StableThickened.act γ a, ?_, regular_act γ hreg⟩
  rw [← ha]
  rfl

end RegularAct

end ImplicitAtlas.Impl.Full.GW.ChartEquivariance
