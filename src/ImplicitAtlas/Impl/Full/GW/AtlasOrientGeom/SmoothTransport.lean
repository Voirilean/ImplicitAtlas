import ImplicitAtlas.Specs.Full.GW.SmoothOrientIndexFrame
import ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Topology
import ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Regular
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientAssemble.Main

/-!
# Step 1: `Γ_I`-Transport of Witness Charts (`SmoothAt e z → SmoothAt e_γ (T z)`)

Constructs the homeomorphism `actHomeo` on `↥(Vertical.locus J β (FinFam data I))` induced by
`γ : ThickenedMap.Gamma (FinFam data I)` and proves `smoothAt_act`: transporting a witness chart
`e` to `e_γ := T.symm.toPartialHomeomorph.trans e` preserves `SmoothAt` by replacing each
representative `r` with `StableThickened.act γ r` and `κ` with `(actCoeff γ) ∘ κ`, while keeping
the holomorphic curve family `(ℓ, P, Div, O, b)` and map family `U` unchanged.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom

section LocusTransport

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- The regular locus is preserved by `ThickenedMap.Gamma α`. -/
theorem act_mem_locus (γ : ThickenedMap.Gamma α) {x : ThickenedMapSpace J β α}
    (hx : x ∈ Vertical.locus J β α) : γ • x ∈ Vertical.locus J β α := by
  obtain ⟨a, rfl, hreg⟩ := hx
  exact ⟨StableThickened.act γ a, rfl, ChartEquivariance.regular_act γ hreg⟩

/-- The smooth stratum `Vertical.smoothPart` is preserved by `γ • ·`. -/
theorem act_mem_smoothPart (γ : ThickenedMap.Gamma α)
    {y : ↥(Vertical.locus J β α)} (hy : y ∈ Vertical.smoothPart J β α) :
    (⟨γ • y.val, act_mem_locus γ y.2⟩ : ↥(Vertical.locus J β α)) ∈
      Vertical.smoothPart J β α := by
  obtain ⟨a, ha, hnodes⟩ := hy
  refine ⟨StableThickened.act γ a, ?_, hnodes⟩
  change γ • a.classOf = γ • y.val
  rw [ha]

/-- Continuity of `x ↦ γ • x` on `GWSpace data β I` with respect to `τ I`. -/
theorem act_continuous_gwSpace
    {D : GraphMetrics X} {Idx : Type} [DecidableEq Idx]
    {data : Idx → ThickeningDatum g n atlas J}
    {τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)}
    (hτ : ∀ I, Vertical.TopologyFor D (τ I))
    (I : Finset Idx) (γ : ThickenedMap.Gamma (FinFam data I)) :
    @Continuous _ _ (τ I) (τ I) (fun x : GWSpace data β I => γ • x) := by
  let hs : ∀ K : Finset Idx, Small.{0} (GWSpace data β K) :=
    fun _ => AtlasRegularity.SmoothOrientAssemble.Main.small_thickened
  letI : TopologicalSpace (GWSpace data β I) := τ I
  letI : TopologicalSpace (ChartSpace data β hs I) := chartTop data β hs τ I
  have hact : Continuous (chartAct data β hs I γ) :=
    ChartEquivariance.act_continuous (hs := hs) hτ I γ
  let e : ChartSpace data β hs I ≃ₜ GWSpace data β I :=
    { toEquiv := chartPt data β hs I
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        rw [continuous_induced_rng]
        change Continuous (chartPt data β hs I ∘ (chartPt data β hs I).symm)
        simpa using continuous_id }
  have hfun : (fun x : GWSpace data β I => γ • x) = e ∘ chartAct data β hs I γ ∘ e.symm := by
    funext x
    change γ • x =
      chartPt data β hs I ((chartPt data β hs I).symm
        (γ • chartPt data β hs I ((chartPt data β hs I).symm x)))
    simp only [Equiv.apply_symm_apply]
  rw [hfun]
  exact e.continuous.comp (hact.comp e.symm.continuous)

/-- Homeomorphism `y ↦ γ • y` on the regular locus `↥(Vertical.locus J β (FinFam data I))`. -/
def actHomeo
    {D : GraphMetrics X} {Idx : Type} [DecidableEq Idx]
    {data : Idx → ThickeningDatum g n atlas J}
    {τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)}
    (hτ : ∀ I, Vertical.TopologyFor D (τ I))
    (I : Finset Idx) (γ : ThickenedMap.Gamma (FinFam data I)) :
    letI := τ I
    ↥(Vertical.locus J β (FinFam data I)) ≃ₜ ↥(Vertical.locus J β (FinFam data I)) :=
  letI := τ I
  { toFun := fun y => ⟨γ • y.val, act_mem_locus γ y.2⟩
    invFun := fun y => ⟨γ⁻¹ • y.val, act_mem_locus γ⁻¹ y.2⟩
    left_inv := fun y => Subtype.ext (inv_smul_smul γ y.val)
    right_inv := fun y => Subtype.ext (smul_inv_smul γ y.val)
    continuous_toFun :=
      ((act_continuous_gwSpace hτ I γ).comp continuous_subtype_val).subtype_mk
        (fun y => act_mem_locus γ y.2)
    continuous_invFun :=
      ((act_continuous_gwSpace hτ I γ⁻¹).comp continuous_subtype_val).subtype_mk
        (fun y => act_mem_locus γ⁻¹ y.2) }

theorem actHomeo_val
    {D : GraphMetrics X} {Idx : Type} [DecidableEq Idx]
    {data : Idx → ThickeningDatum g n atlas J}
    {τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)}
    (hτ : ∀ I, Vertical.TopologyFor D (τ I))
    (I : Finset Idx) (γ : ThickenedMap.Gamma (FinFam data I))
    (y : ↥(Vertical.locus J β (FinFam data I))) :
    (actHomeo hτ I γ y).val = γ • y.val :=
  rfl

end LocusTransport

section SmoothAtTransport

variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(Vertical.locus J β α)]

/-- Group transport of witness regularity: if `e` is a witness chart at `z` (`SmoothAt e z`),
then `e_γ := T.symm.toPartialHomeomorph.trans e` is a witness chart at `T z`.
Keeps `(ℓ, P, Div, O, b, U)` unchanged, replaces representatives `r` by `StableThickened.act γ r`,
and replaces `κ` by `(ChartEquivariance.actCoeff γ) ∘ κ`. -/
theorem smoothAt_act (γ : ThickenedMap.Gamma α)
    (T : ↥(Vertical.locus J β α) ≃ₜ ↥(Vertical.locus J β α))
    (hT : ∀ y, (T y).val = γ • y.val)
    {e : ChartOf J β α m} {z : ↥(Vertical.locus J β α)}
    (hz : SmoothOrient.SmoothAt e z) :
    SmoothOrient.SmoothAt (T.symm.toPartialHomeomorph.trans e) (T z) := by
  let e' : ChartOf J β α m := T.symm.toPartialHomeomorph.trans e
  have he'_apply : e' (T z) = e z := by
    change e (T.symm (T z)) = e z
    rw [T.symm_apply_apply]
  have hsrc : T z ∈ e'.source := by
    refine ⟨trivial, ?_⟩
    change T.symm (T z) ∈ e.source
    rw [T.symm_apply_apply]
    exact hz.1
  refine ⟨hsrc, ?_⟩
  obtain ⟨ℓ, P, Div, O, b, κ, U, hhol, hO, hezO, hOsub, hb, hκ, hrep, hdiv, hext, hinj⟩ := hz.2
  let κ' : Par m → Coeff α := fun v => ChartEquivariance.actCoeff γ (κ v)
  refine ⟨ℓ, P, Div, O, b, κ', U, hhol, hO, ?_, ?_, hb, ?_, ?_, hdiv, ?_, ?_⟩
  · rwa [he'_apply]
  · intro v hv
    exact ⟨hOsub hv, trivial⟩
  · intro φ
    exact hκ (φ.comp (ChartEquivariance.actCoeff γ).toLinearMap)
  · intro v hv
    obtain ⟨r, h, hcl, hnodes, htr, hparam, hu⟩ := hrep v hv
    refine ⟨StableThickened.act γ r, h, ?_, hnodes, htr, ?_, hu⟩
    · change γ • r.classOf = (T (e.symm v)).val
      rw [hcl, hT]
    · change ChartEquivariance.actCoeff γ r.val.param = ChartEquivariance.actCoeff γ (κ v)
      rw [hparam]
  · rwa [he'_apply]
  · rw [he'_apply]
    intro δ hδb hδκ hδG
    refine hinj δ hδb (fun φ => ?_) hδG
    have h1 := hδκ (φ.comp (ChartEquivariance.actCoeff γ).symm.toLinearMap)
    have hfun : (fun v => (φ.comp (ChartEquivariance.actCoeff γ).symm.toLinearMap) (κ' v)) =
        (fun v => φ (κ v)) := by
      funext v
      change φ ((ChartEquivariance.actCoeff γ).symm (ChartEquivariance.actCoeff γ (κ v))) =
        φ (κ v)
      rw [LinearEquiv.symm_apply_apply]
    rwa [hfun] at h1

/-- Transporting both charts by the same homeomorphism `T` preserves `HasFDerivAt` transitions. -/
theorem hasFDerivAt_trans_act
    (T : ↥(Vertical.locus J β α) ≃ₜ ↥(Vertical.locus J β α))
    {e f : ChartOf J β α m} {z : ↥(Vertical.locus J β α)} {L : Par m →L[ℝ] Par m}
    (hL : HasFDerivAt (fun t => f (e.symm t)) L (e z)) :
    HasFDerivAt
      (fun t => (T.symm.toPartialHomeomorph.trans f)
        ((T.symm.toPartialHomeomorph.trans e).symm t))
      L ((T.symm.toPartialHomeomorph.trans e) (T z)) := by
  have hfun : (fun t => (T.symm.toPartialHomeomorph.trans f)
      ((T.symm.toPartialHomeomorph.trans e).symm t)) = fun t => f (e.symm t) := by
    funext t
    change f (T.symm (T (e.symm t))) = f (e.symm t)
    rw [T.symm_apply_apply]
  have hpt : (T.symm.toPartialHomeomorph.trans e) (T z) = e z := by
    change e (T.symm (T z)) = e z
    rw [T.symm_apply_apply]
  rw [hfun, hpt]
  exact hL

end SmoothAtTransport

end ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom
end
