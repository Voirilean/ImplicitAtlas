import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Basic
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation

/-!
# The Gromov–Witten implicit atlas (card GW07)

Pardon, arXiv:1309.2370v6, Definitions 9.2.3–9.2.5 and Theorem 9.2.10. The labels, chart
spaces, actions, coordinate projections, footprints, regular loci and footprint maps of the
GA atlas are built from the actual objects of GW04–GW06. Every property which is not proved
here is a field of a `Prop` valued record which appears on the conclusion side of
`ImplicitAtlasStatement`; no atlas is taken as input.

The spaces `M_I` live in a higher universe, so the charts are their small models `Shrink`;
smallness is itself one of the conclusions.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW
open DM

/-! ### The obstruction representations in coordinates -/

namespace ObstructionModule
variable {Γ : Type} [Group Γ] [Finite Γ] (B : ObstructionModule Γ)

theorem finite_real : Module.Finite ℝ B.E := by
  haveI := B.finite
  haveI : Module.Finite ℝ (MonoidAlgebra ℝ Γ) := inferInstanceAs (Module.Finite ℝ (Γ →₀ ℝ))
  exact Module.Finite.trans (MonoidAlgebra ℝ Γ) B.E

/-- Real coordinates on the obstruction space. -/
def coords : B.E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ B.E)) :=
  haveI := B.finite_real
  (Module.finBasis ℝ B.E).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm

def actLin (γ : Γ) : B.E →ₗ[ℝ] B.E where
  toFun := B.act γ
  map_add' _ _ := smul_add _ _ _
  map_smul' c e := by
    simp only [ObstructionModule.act, RingHom.id_apply]
    exact smul_comm _ _ _

/-- The representation of the covering group in coordinates. -/
def rho : Γ →* (EuclideanSpace ℝ (Fin (Module.finrank ℝ B.E)) →L[ℝ]
    EuclideanSpace ℝ (Fin (Module.finrank ℝ B.E))) where
  toFun γ := LinearMap.toContinuousLinearMap
    (B.coords.toLinearMap ∘ₗ B.actLin γ ∘ₗ B.coords.symm.toLinearMap)
  map_one' := by
    refine ContinuousLinearMap.ext fun v => ?_
    change B.coords (B.act 1 (B.coords.symm v)) = v
    rw [act_one, LinearEquiv.apply_symm_apply]
  map_mul' γ δ := by
    refine ContinuousLinearMap.ext fun v => ?_
    change B.coords (B.act (γ * δ) (B.coords.symm v)) =
      B.coords (B.act γ (B.coords.symm (B.coords (B.act δ (B.coords.symm v)))))
    rw [act_mul, LinearEquiv.symm_apply_apply]

theorem rho_coords (γ : Γ) (e : B.E) : B.rho γ (B.coords e) = B.coords (B.act γ e) := by
  change B.coords (B.act γ (B.coords.symm (B.coords e))) = _
  rw [LinearEquiv.symm_apply_apply]

end ObstructionModule

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}
variable {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J) (β : H₂ X)

/-- `M^β_{g,n}(X)_I`. -/
abbrev GWSpace (I : Finset Idx) := ThickenedMapSpace J β (FinFam data I)

/-- Definition 3.1.1 (i)–(ii) for the thickening data. -/
def gwLabels : GA.Labels.{0,0} Idx where
  Γ a := (data a).family.Γ
  group a := (data a).family.grp
  finiteGroup _ := Fintype.ofFinite _
  E a := EuclideanSpace ℝ (Fin (Module.finrank ℝ (data a).obstruction.E))
  ρ a := (data a).obstruction.rho

/-! ### Chart data -/

section Charts
variable (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))

/-- A small model of `M_I`. -/
def ChartSpace (I : Finset Idx) : Type :=
  letI := hs I
  Shrink.{0} (GWSpace data β I)

def chartPt (I : Finset Idx) : ChartSpace data β hs I ≃ GWSpace data β I :=
  letI := hs I
  (equivShrink (GWSpace data β I)).symm

variable (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I))

def chartTop (I : Finset Idx) : TopologicalSpace (ChartSpace data β hs I) :=
  TopologicalSpace.induced (chartPt data β hs I) (τ I)

def chartAct (I : Finset Idx) (γ : GA.Gamma (gwLabels data) I)
    (y : ChartSpace data β hs I) : ChartSpace data β hs I :=
  (chartPt data β hs I).symm
    (@HSMul.hSMul (ThickenedMap.Gamma (FinFam data I)) (GWSpace data β I) (GWSpace data β I)
      _ γ (chartPt data β hs I y))

def chartCoord (I : Finset Idx) (a : ↥I) (y : ChartSpace data β hs I) :
    (gwLabels data).E a.val :=
  (data a.val).obstruction.coords
    (sParam (α := FinFam data I) a (chartPt data β hs I y))

def chartFoot (I K : Finset Idx) : Set (ChartSpace data β hs I) :=
  chartPt data β hs I ⁻¹' footprint data β I K

def chartReg (I : Finset Idx) : Set (ChartSpace data β hs I) :=
  chartPt data β hs I ⁻¹' Vertical.locus J β (FinFam data I)

/-- The properties of the actual chart data still to be proved. -/
structure ChartLaws : Prop where
  t2 : ∀ I : Finset Idx, @T2Space _ (chartTop data β hs τ I)
  act_continuous : ∀ (I : Finset Idx) (γ : GA.Gamma (gwLabels data) I), @Continuous _ _ (chartTop data β hs τ I) (chartTop data β hs τ I)
    (chartAct data β hs I γ)
  coord_continuous : ∀ (I : Finset Idx) (a : ↥I), @Continuous _ _ (chartTop data β hs τ I)
    (inferInstanceAs (TopologicalSpace
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ (data a.val).obstruction.E)))))
    (chartCoord data β hs I a)
  foot_open : ∀ I K : Finset Idx, I ⊆ K → @IsOpen _ (chartTop data β hs τ I) (chartFoot data β hs I K)
  reg_act : ∀ (I : Finset Idx) (γ : GA.Gamma (gwLabels data) I)
    (y : ChartSpace data β hs I), y ∈ chartReg data β hs I → chartAct data β hs I γ y ∈ chartReg data β hs I

omit [DecidableEq Idx] in
theorem footprint_smul (I K : Finset Idx) (γ : ThickenedMap.Gamma (FinFam data I))
    {x : GWSpace data β I} (hx : x ∈ footprint data β I K) :
    γ • x ∈ footprint data β I K := by
  obtain ⟨a, rfl, ha⟩ := hx
  exact ⟨StableThickened.act γ a, rfl, ha⟩

variable {τ}

/-- The GA chart system of the thickening data. -/
def gwCharts (h : ChartLaws data β hs τ) : GA.Charts.{0,0,0} (gwLabels data) where
  space := ChartSpace data β hs
  topology := chartTop data β hs τ
  hausdorff := h.t2
  act := chartAct data β hs
  act_continuous := h.act_continuous
  act_one I y := by
    unfold chartAct
    refine (congrArg (chartPt data β hs I).symm (one_smul (ThickenedMap.Gamma (FinFam data I))
      (chartPt data β hs I y))).trans ?_
    exact (chartPt data β hs I).symm_apply_apply y
  act_mul I γ δ y := by
    unfold chartAct
    rw [Equiv.apply_symm_apply]
    exact congrArg (chartPt data β hs I).symm
      (mul_smul (α := ThickenedMap.Gamma (FinFam data I)) γ δ (chartPt data β hs I y))
  coord := chartCoord data β hs
  continuous_coord := h.coord_continuous
  coord_act I a γ y := by
    have hp := sParam_smul (α := FinFam data I) γ a (chartPt data β hs I y)
    unfold chartCoord chartAct
    rw [Equiv.apply_symm_apply]
    refine (congrArg (data a.val).obstruction.coords hp).trans ?_
    exact ((data a.val).obstruction.rho_coords _ _).symm
  foot := chartFoot data β hs
  foot_open := h.foot_open
  foot_act I K _ γ y hy := by
    change chartPt data β hs I (chartAct data β hs I γ y) ∈ footprint data β I K
    unfold chartAct
    rw [Equiv.apply_symm_apply]
    exact footprint_smul data β I K γ hy
  reg := chartReg data β hs
  reg_act := h.reg_act
  bd _ := ∅
  bd_closed _ := @isClosed_empty _ (chartTop data β hs τ _)
  bd_act _ _ _ h := h

/-! ### Footprint maps -/

omit [DecidableEq Idx] in
theorem mem_extraZero_gw (h : ChartLaws data β hs τ) (I K : Finset Idx)
    (y : ChartSpace data β hs K) :
    y ∈ GA.extraZero (gwCharts data β hs h) I K ↔
      chartPt data β hs K y ∈ zeroLocus data β I K := by
  constructor
  · intro hy k hk
    exact (data k.val).obstruction.coords.map_eq_zero_iff.1 (hy k hk)
  · intro hy k hk
    change (data k.val).obstruction.coords (sParam k (chartPt data β hs K y)) = 0
    rw [hy k hk, map_zero]

omit [DecidableEq Idx] in
theorem forget_congr {I K : Finset Idx} {hIK : I ⊆ K} (hst : ForgetStable (data := data) β I K hIK)
    {x y : GWSpace data β K} (e : x = y) (hx : x ∈ zeroLocus data β I K)
    (hy : y ∈ zeroLocus data β I K) : forget hst x hx = forget hst y hy := by
  subst e
  rfl

/-- `ψ_{IK}` on the small models. -/
def chartPsi (h : ChartLaws data β hs τ) (hst : ForgetStableStatement data β)
    (hb : ForgetBijection hst) (I K : Finset Idx) (hIK : I ⊆ K)
    (y : ↥(GA.extraZero (gwCharts data β hs h) I K)) :
    ↥((gwCharts data β hs h).foot I K) :=
  ⟨(chartPt data β hs I).symm
      (forget (hst I K hIK) (chartPt data β hs K y.val)
        ((mem_extraZero_gw data β hs h I K y.val).1 y.property)), by
    change chartPt data β hs I ((chartPt data β hs I).symm _) ∈ footprint data β I K
    rw [Equiv.apply_symm_apply]
    exact (hb I K hIK).2.1 _ _⟩

/-- The footprint maps are continuous and open (part of the homeomorphism axiom). -/
def FootLaws (h : ChartLaws data β hs τ) (hst : ForgetStableStatement data β)
    (hb : ForgetBijection hst) : Prop :=
  ∀ (I K : Finset Idx) (hIK : I ⊆ K),
    Continuous (chartPsi data β hs h hst hb I K hIK) ∧
      IsOpenMap (chartPsi data β hs h hst hb I K hIK)

/-- The GA footprint system of the thickening data. -/
def gwFootprints (h : ChartLaws data β hs τ) (hst : ForgetStableStatement data β)
    (hb : ForgetBijection hst) (hf : FootLaws data β hs h hst hb) :
    GA.Footprints (gwCharts data β hs h) where
  psi := chartPsi data β hs h hst hb
  cont I K hIK := (hf I K hIK).1
  opn I K hIK := (hf I K hIK).2
  surj I K hIK := by
    rintro ⟨x, hx⟩
    obtain ⟨z, hz, he⟩ := (hb I K hIK).2.2.2 (chartPt data β hs I x) hx
    have hz' : (chartPt data β hs K) ((chartPt data β hs K).symm z) ∈ zeroLocus data β I K := by
      rwa [Equiv.apply_symm_apply]
    refine ⟨⟨(chartPt data β hs K).symm z, (mem_extraZero_gw data β hs h I K _).2 hz'⟩, ?_⟩
    apply Subtype.ext
    apply (chartPt data β hs I).injective
    change chartPt data β hs I ((chartPt data β hs I).symm _) = _
    rw [Equiv.apply_symm_apply]
    exact (forget_congr data β (hst I K hIK) (Equiv.apply_symm_apply _ _) _ hz).trans he
  orbit I K hIK y z := by
    have hy := (mem_extraZero_gw data β hs h I K y.val).1 y.property
    have hz := (mem_extraZero_gw data β hs h I K z.val).1 z.property
    have key := (hb I K hIK).2.2.1 _ hy _ hz
    constructor
    · intro he
      have he' := congrArg Subtype.val he
      have he'' := (chartPt data β hs I).symm.injective he'
      obtain ⟨γ, hγ, hmove⟩ := key.1 he''
      refine ⟨γ, funext fun a => hγ ⟨a.val, hIK a.property⟩ a.property, ?_⟩
      change (chartPt data β hs K).symm (γ • chartPt data β hs K y.val) = z.val
      rw [hmove, Equiv.symm_apply_apply]
    · rintro ⟨γ, hγ, hmove⟩
      apply Subtype.ext
      refine congrArg (chartPt data β hs I).symm (key.2 ⟨γ, ?_, ?_⟩)
      · intro k hk
        exact congrFun hγ ⟨k.val, hk⟩
      · have := congrArg (chartPt data β hs K) hmove
        change chartPt data β hs K ((chartPt data β hs K).symm
          (@HSMul.hSMul (ThickenedMap.Gamma (FinFam data K)) (GWSpace data β K)
            (GWSpace data β K) _ γ (chartPt data β hs K y.val))) = _ at this
        rwa [Equiv.apply_symm_apply] at this
  equivariant I K hIK γ y := by
    have hy := (mem_extraZero_gw data β hs h I K y.val).1 y.property
    apply (chartPt data β hs I).injective
    change chartPt data β hs I ((chartPt data β hs I).symm
        (forget (hst I K hIK) (chartPt data β hs K ((chartPt data β hs K).symm
          (@HSMul.hSMul (ThickenedMap.Gamma (FinFam data K)) (GWSpace data β K)
            (GWSpace data β K) _ γ (chartPt data β hs K y.val)))) _)) =
      chartPt data β hs I ((chartPt data β hs I).symm
        (@HSMul.hSMul (ThickenedMap.Gamma (FinFam data I)) (GWSpace data β I)
          (GWSpace data β I) _ (gammaRestrict (data := data) hIK γ)
          (chartPt data β hs I ((chartPt data β hs I).symm
            (forget (hst I K hIK) (chartPt data β hs K y.val) hy)))))
    simp only [Equiv.apply_symm_apply]
    exact forget_smul (hst I K hIK) γ _ hy

/-! ### Atlas axioms and the covering axiom -/

/-- The compatibility and transversality axioms still to be proved. -/
structure AtlasLaws (h : ChartLaws data β hs τ) (P : GA.Footprints (gwCharts data β hs h))
    (d : ℤ) : Prop where
  compatible : GA.Compatible P
  reg_open : ∀ I, IsOpen ((gwCharts data β hs h).reg I)
  lifts : ∀ (I K : Finset Idx) (hIK : I ⊆ K) y x, GA.Foot P I K y x →
    x ∈ (gwCharts data β hs h).reg I →
    y ∈ (gwCharts data β hs h).reg K ∧
      GA.LocalProjection (gwCharts data β hs h) d I K y ∧
      ∀ γ : GA.Gamma (gwLabels data) K,
        GA.gammaRes (gwLabels data) hIK γ = GA.gammaOne (gwLabels data) I →
          (gwCharts data β hs h).act K γ y = y → γ = GA.gammaOne (gwLabels data) K

/-- **(9.2.6).** The regular zeros of all finite thickenings, including the empty one, cover
the moduli space. -/
def Covering (hst : ForgetStableStatement data β) : Prop :=
  regularImage (A := Idx) (Z := fun I : Finset Idx => ↥(zeroLocus data β ∅ I))
    (fun I y => forget (hst ∅ I (Finset.empty_subset I)) y.val y.property)
    (fun I => {y | y.val ∈ Vertical.locus J β (FinFam data I)}) = Set.univ

omit [DecidableEq Idx] in
theorem covering_of (h : ChartLaws data β hs τ) (hst : ForgetStableStatement data β)
    (hb : ForgetBijection hst) (hf : FootLaws data β hs h hst hb)
    (hc : Covering data β hst) (x : ChartSpace data β hs ∅) :
    ∃ (I : Finset Idx) (y : (gwCharts data β hs h).space I),
      y ∈ (gwCharts data β hs h).reg I ∧
        GA.Foot (gwFootprints data β hs h hst hb hf) ∅ I y x := by
  have hx : chartPt data β hs ∅ x ∈ (Set.univ : Set (GWSpace data β ∅)) := Set.mem_univ _
  rw [← hc] at hx
  unfold regularImage at hx
  obtain ⟨I, hI⟩ := Set.mem_iUnion.1 hx
  obtain ⟨z, hz, he⟩ := hI
  have hz' : (chartPt data β hs I) ((chartPt data β hs I).symm z.val) ∈
      zeroLocus data β ∅ I := by
    rw [Equiv.apply_symm_apply]
    exact z.property
  refine ⟨I, (chartPt data β hs I).symm z.val, ?_, Finset.empty_subset I,
    (mem_extraZero_gw data β hs h ∅ I _).2 hz', ?_⟩
  · change chartPt data β hs I ((chartPt data β hs I).symm z.val) ∈ Vertical.locus J β _
    rw [Equiv.apply_symm_apply]
    exact hz
  · apply (chartPt data β hs ∅).injective
    change chartPt data β hs ∅ ((chartPt data β hs ∅).symm _) = _
    rw [Equiv.apply_symm_apply]
    exact (forget_congr data β (hst ∅ I _) (Equiv.apply_symm_apply _ _) _ z.property).trans he

/-- The assembled GA atlas on the small model of `M_∅`, with identity base map. -/
def gwAtlas (h : ChartLaws data β hs τ) (hst : ForgetStableStatement data β)
    (hb : ForgetBijection hst) (hf : FootLaws data β hs h hst hb) (d : ℤ)
    (hA : AtlasLaws data β hs h (gwFootprints data β hs h hst hb hf) d)
    (hc : Covering data β hst)
    (hcompact : @CompactSpace _ (chartTop data β hs τ ∅)) :
    @GA.Atlas (ChartSpace data β hs ∅) (chartTop data β hs τ ∅) hcompact (h.t2 ∅) Idx _ d :=
  letI := chartTop data β hs τ ∅
  haveI := hcompact
  haveI := h.t2 ∅
  { lab := gwLabels data
    charts := gwCharts data β hs h
    transitions := gwFootprints data β hs h hst hb hf
    base := Homeomorph.refl _
    compatible := hA.compatible
    reg_open := hA.reg_open
    lifts := hA.lifts
    covering := fun x => covering_of data β hs h hst hb hf hc x }

end Charts

/-! ### The statements of §9.2 -/

/-- **Theorem 9.2.10** for one family of thickening data: the data of GW04–06 satisfy every
axiom of an implicit atlas of the virtual dimension (9.2.4); once the family covers, the
assembled atlas is locally orientable and has a virtual orientation sheaf. -/
def AtlasAxioms (D : GraphMetrics X) : Prop :=
  ∀ c, FirstChernNumber J β c →
  ∀ τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I),
    (∀ I, Vertical.TopologyFor D (τ I)) →
  Vertical.RegularityPackage data β D ∧
  ∃ (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I)) (h : ChartLaws data β hs τ)
    (hst : ForgetStableStatement data β) (hb : ForgetBijection hst)
    (hf : FootLaws data β hs h hst hb)
    (hA : AtlasLaws data β hs h (gwFootprints data β hs h hst hb hf)
      (virtualDimension g n (Module.finrank ℝ V) c))
    (hcompact : @CompactSpace _ (chartTop data β hs τ ∅)),
    ∀ hc : Covering data β hst,
      letI := chartTop data β hs τ ∅
      haveI := hcompact
      haveI := h.t2 ∅
      GA.LocallyOrientable (gwAtlas data β hs h hst hb hf _ hA hc hcompact) ∧
      ∀ (R : Type) [CommRing R],
        GA.OrientationExists (gwAtlas data β hs h hst hb hf _ hA hc hcompact) R

end ImplicitAtlas.Full.GW
end
