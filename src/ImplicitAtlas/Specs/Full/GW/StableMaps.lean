import ImplicitAtlas.Impl.Full.GW.StableMaps.Basic

/-! Pardon, Def. 9.1.3, p. 95. Centres are rigid. Nearby representatives
only need stable marked domains after extra markings. Forgetting makes no
contraction of a component carrying a nonconstant map. -/
noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW

variable {g n ℓ : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {J : TameJ M} {β : H₂ X}

/-- The actual map into the coarse universal curve, before forming the graph.
At nonrigid fibres this can identify points in the same automorphism orbit. -/
def intoUniversal (A : DM.StableMarked g n) (z : A.val.curve.C) : DM.PointedClasses g n :=
  Quotient.mk (DM.UniversalCurve.setoid (DM.markedRelation g n)) ⟨A,z⟩

def graphMetricTopology {Y : Type*} (d : MetricSpace Y) : TopologicalSpace Y :=
  letI := d
  inferInstance

/-- Choose a compatible metric on the product for every number of markings.
Using product metrics as data avoids changing the given topology of X. -/
structure GraphMetrics (X : Type) [t : TopologicalSpace X] where
  curves : DM.CurveMetrics
  product : ∀ g k, MetricSpace (X × DM.PointedClasses g k)
  compatible : ∀ g k,
    letI := curves.points g k
    let T : TopologicalSpace (X × DM.PointedClasses g k) := inferInstance
    graphMetricTopology (product g k) = T

def ContinuousFibres (D : DM.CurveMetrics) : Prop :=
  ∀ g k (A : DM.StableMarked g k),
    letI := D.points g k
    Continuous (intoUniversal A)

/-- A curve patch is holomorphic when the normalizing surfaces of its fibres map
holomorphically into the total space, so that the fibre complex structures are those of
the total space. Same condition as `ThickeningAtlas.Holomorphic` and `WT.HolomorphicPatch`. -/
def CurvePatchHolomorphic {g k : ℕ} (P : DM.CurvePatch g k) : Prop :=
  ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, DM.TotalModel g k) ω (fun z => ((P.geom.norm b).ν z).val)

/-- The metrics of `D` induce the Deligne–Mumford topologies: some family of holomorphic
patches satisfies the comparisons for `D.curves`, and curves map continuously into the
universal curve. `GraphMetrics` alone only ties the product metric to `D.curves.points`,
so without this condition the Gromov balls of `D` need not give the moduli topology. -/
def GraphMetrics.DMCompatible {X : Type} [TopologicalSpace X] (D : GraphMetrics X) : Prop :=
  (∃ A : DM.CurveCharts, ∀ g k (h : DM.stableRange g k),
      (∀ x, CurvePatchHolomorphic (A g k h x)) ∧
      DM.atlasComparison D.curves (A g k h) ∧
      DM.lastSectionComparison D.curves g k ∧
      DM.rigidCurveComparison D.curves g k) ∧
    ContinuousFibres D.curves

/-- Parametrize exactly the forgotten image. The original map already has
class β, is holomorphic and stable with the original marks. -/
structure ExtraMarks (a : StableMap J β g n) (ℓ : ℕ) where
  y : Fin ℓ → a.domain.curve.C
  legal : legalMarks a.domain.curve.ν (Sum.elim a.domain.mark y ∘ finSumFinEquiv.symm)
  stable : DM.IsStable (DM.markedRelation g (n+ℓ)) (DM.addMarks a.domain ℓ y legal)

variable {a b : StableMap J β g n}

def ExtraMarks.curve (L : ExtraMarks a ℓ) : DM.StableMarked g (n+ℓ) :=
  ⟨DM.addMarks a.domain ℓ L.y L.legal, L.stable⟩

def rigidCentre (a : StableMap J β g n) (ρ : DM.Rigidification a.domain) : ExtraMarks a ρ.ℓ :=
  ⟨ρ.y,ρ.hy,ρ.stable⟩

theorem rigidCentre_injective (ρ : DM.Rigidification a.domain) :
    Function.Injective (intoUniversal (rigidCentre a ρ).curve) := by
  intro x y h
  obtain ⟨e,he,hm,hxy⟩ := Quotient.exact h
  let σ : DM.automorphismGroup (DM.markedRelation g (n+ρ.ℓ)) (rigidCentre a ρ).curve.val :=
    ⟨e,he,hm⟩
  have hσ : σ = 1 := ρ.rigid.elim _ _
  have hx := congrArg (fun f => (f : DM.automorphismGroup
    (DM.markedRelation g (n+ρ.ℓ)) (rigidCentre a ρ).curve.val).val x) hσ
  exact (show e x = x from hx).symm.trans hxy

def ExtraMarks.image (L : ExtraMarks a ℓ) : Set (X × DM.PointedClasses g (n+ℓ)) :=
  graph a.u (intoUniversal L.curve)

/-- Reparametrizing the marked domain and carrying u along gives literally
the same subset of the product before taking any metric neighborhoods. -/
theorem ExtraMarks.image_eq (K : ExtraMarks a ℓ) (L : ExtraMarks b ℓ)
    (e : MarkedCurve.Iso K.curve.val L.curve.val)
    (h : ∀ x, a.u x = b.u (e.hom x)) : K.image = L.image := by
  have he (x : a.domain.curve.C) :
      (a.u x, intoUniversal K.curve x) = (b.u (e.hom x), intoUniversal L.curve (e.hom x)) := by
    refine Prod.ext (h x) ?_
    exact Quotient.sound (s := DM.UniversalCurve.setoid (DM.markedRelation g (n+ℓ)))
      (a := ⟨K.curve,x⟩) (b := ⟨L.curve,e.hom x⟩) ⟨e.hom,⟨e,rfl⟩,e.hom_mark,rfl⟩
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨e.hom x,(he x).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := e.hom.surjective y
    exact ⟨x,he x⟩

theorem ExtraMarks.image_nonempty (L : ExtraMarks a ℓ) : L.image.Nonempty := by
  letI := a.domain.curve.connected
  exact Set.range_nonempty _

theorem ExtraMarks.image_compact (D : GraphMetrics X) (hc : ContinuousFibres D.curves)
    (L : ExtraMarks a ℓ) :
    letI := D.product g (n+ℓ)
    IsCompact L.image := by
  letI := D.curves.points g (n+ℓ)
  letI := a.domain.curve.compactSpace_C
  refine Eq.mpr (congrArg (fun t => @IsCompact _ t L.image) (D.compatible g (n+ℓ))) ?_
  exact isCompact_range (a.continuous.prod_mk (hc _ _ L.curve))

def ExtraMarks.close (D : GraphMetrics X) (K : ExtraMarks a ℓ) (L : ExtraMarks b ℓ)
    (ε : ℝ) : Prop :=
  letI := D.product g (n+ℓ)
  graphClose K.image L.image ε

theorem ExtraMarks.close_iff (D : GraphMetrics X) (hc : ContinuousFibres D.curves)
    (K : ExtraMarks a ℓ) (L : ExtraMarks b ℓ) (ε : ℝ) :
    letI := D.product g (n+ℓ)
    close D K L ε ↔ Metric.hausdorffDist K.image L.image < ε := by
  letI := D.product g (n+ℓ)
  exact graphClose_iff (K.image_compact D hc) (L.image_compact D hc)
    K.image_nonempty L.image_nonempty

/-- Forget only the auxiliary labels after comparing in the same universal
curve. In particular no lift or choice of marks is fixed on nearby classes. -/
def forgottenBall (D : GraphMetrics X) (a : StableMap J β g n) (ρ : DM.Rigidification a.domain)
    (ε : ℝ) : Set (StableMapSpace J β g n) :=
  {x | ∃ b : StableMap J β g n, b.classOf = x ∧
    ∃ L : ExtraMarks b ρ.ℓ, ExtraMarks.close D L (rigidCentre a ρ) ε}

theorem forgottenBall_centre (D : GraphMetrics X) (ρ : DM.Rigidification a.domain)
    {ε : ℝ} (h : 0 < ε) : a.classOf ∈ forgottenBall D a ρ ε := by
  letI := D.product g (n+ρ.ℓ)
  exact ⟨a,rfl,rigidCentre a ρ,fun x hx => ⟨x,hx,by simpa using h⟩,
    fun x hx => ⟨x,hx,by simpa using h⟩⟩

theorem forgottenBall_mono (D : GraphMetrics X) (ρ : DM.Rigidification a.domain)
    {ε δ : ℝ} (h : ε ≤ δ) : forgottenBall D a ρ ε ⊆ forgottenBall D a ρ δ := by
  rintro x ⟨b,hb,L,hl,hr⟩
  refine ⟨b,hb,L,fun x hx => ?_,fun y hy => ?_⟩
  · obtain ⟨y,hy,hxy⟩ := hl x hx
    exact ⟨y,hy,lt_of_lt_of_le hxy h⟩
  · obtain ⟨x,hx,hyx⟩ := hr y hy
    exact ⟨x,hx,lt_of_lt_of_le hyx h⟩

def gromovBasis (D : GraphMetrics X) (x : StableMapSpace J β g n) :
    Set (Set (StableMapSpace J β g n)) :=
  {U | ∃ a : StableMap J β g n, a.classOf = x ∧ ∃ ρ : DM.Rigidification a.domain,
    ∃ ε : ℝ, 0 < ε ∧ U = forgottenBall D a ρ ε}

/-- One direction suffices since the two representatives and both choices
are universally quantified. The two numbers of extra labels may differ. -/
def ChoiceIndependent (D : GraphMetrics X) (J : TameJ M) (β : H₂ X) (g n : ℕ) : Prop :=
  ∀ a b : StableMap J β g n, a.classOf = b.classOf →
    ∀ (ρ : DM.Rigidification a.domain) (σ : DM.Rigidification b.domain),
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ forgottenBall D b σ δ ⊆ forgottenBall D a ρ ε

theorem gromovBasis_laws (D : GraphMetrics X)
    (hr : ∀ a : StableMap J β g n, Nonempty (DM.Rigidification a.domain))
    (hi : ChoiceIndependent D J β g n)
    (hn : DM.nearRefines (gromovBasis (J := J) (β := β) (g := g) (n := n) D)) :
    DM.BasisLaws (gromovBasis (J := J) (β := β) (g := g) (n := n) D) := by
  refine ⟨?_,?_,?_,hn⟩
  · intro x
    obtain ⟨a,ha⟩ := Quotient.exists_rep x
    obtain ⟨ρ⟩ := hr a
    exact ⟨_,a,ha,ρ,1,one_pos,rfl⟩
  · rintro x _ ⟨a,rfl,ρ,ε,hε,rfl⟩
    exact forgottenBall_centre D ρ hε
  · rintro x _ ⟨a,rfl,ρ,ε,hε,rfl⟩ _ ⟨b,hb,σ,δ,hδ,rfl⟩
    obtain ⟨η,hη,hsub⟩ := hi b a hb σ ρ δ hδ
    exact ⟨_,⟨a,rfl,ρ,min ε η,lt_min hε hη,rfl⟩,Set.subset_inter
      (forgottenBall_mono D ρ (min_le_left _ _))
      ((forgottenBall_mono D ρ (min_le_right _ _)).trans hsub)⟩

/-- Actual topology once the basis tests have been established. -/
def gromovTopology (D : GraphMetrics X) (J : TameJ M) (β : H₂ X) (g n : ℕ)
    (h : DM.BasisLaws (gromovBasis (J := J) (β := β) (g := g) (n := n) D)) :
    TopologicalSpace (StableMapSpace J β g n) :=
  DM.basisTopology _ h

/-- This is the geometric part of the theorem, still to prove. The locality
condition at nearby points is separate from filteredness at a fixed point. -/
def GromovTests (D : GraphMetrics X) (J : TameJ M) (β : H₂ X) (g n : ℕ) : Prop :=
  let N := gromovBasis (J := J) (β := β) (g := g) (n := n) D
  (∀ a : StableMap J β g n, Nonempty (DM.Rigidification a.domain)) ∧
    ChoiceIndependent D J β g n ∧ DM.nearRefines N ∧ DM.basisCompact N ∧ DM.basisSeparated N

/-- Every choice, not just the union of all the choices, gives the same
neighborhood filter. The uniqueness statement below compares all
topologies, without a compactness or separation hypothesis. -/
def PresentsGromov (D : GraphMetrics X) (J : TameJ M) (β : H₂ X) (g n : ℕ)
    (t : TopologicalSpace (StableMapSpace J β g n)) : Prop :=
  letI := t
  ∀ a : StableMap J β g n, ∀ ρ : DM.Rigidification a.domain,
    ∀ U : Set (StableMapSpace J β g n), a.classOf ∈ interior U ↔
      ∃ ε : ℝ, 0 < ε ∧ forgottenBall D a ρ ε ⊆ U

theorem GromovTests.realise {D : GraphMetrics X} (h : GromovTests D J β g n) :
    ∃ t : TopologicalSpace (StableMapSpace J β g n),
      PresentsGromov D J β g n t ∧ @CompactSpace _ t ∧ @T2Space _ t ∧
      ∀ t', PresentsGromov D J β g n t' → t' = t := by
  obtain ⟨hr,hi,hn,hc,hs⟩ := h
  obtain ⟨t,hp,hu⟩ := DM.basis_existsUnique.mp (gromovBasis_laws D hr hi hn)
  letI := t
  refine ⟨t,?_,hp.compact_iff.mpr hc,hp.t2_iff.mpr hs,?_⟩
  · intro a ρ U
    rw [hp]
    constructor
    · rintro ⟨V,⟨b,hb,σ,δ,hδ,rfl⟩,hsu⟩
      obtain ⟨ε,hε,he⟩ := hi b a hb σ ρ δ hδ
      exact ⟨ε,hε,he.trans hsu⟩
    · rintro ⟨ε,hε,he⟩
      exact ⟨_,⟨a,rfl,ρ,ε,hε,rfl⟩,he⟩
  · intro t' ht
    apply hu
    intro x U
    constructor
    · intro hx
      obtain ⟨a,rfl⟩ := Quotient.exists_rep x
      obtain ⟨ρ⟩ := hr a
      obtain ⟨ε,hε,he⟩ := (ht a ρ U).mp hx
      exact ⟨_,⟨a,rfl,ρ,ε,hε,rfl⟩,he⟩
    · rintro ⟨V,⟨a,rfl,ρ,ε,hε,rfl⟩,hV⟩
      exact (ht a ρ U).mpr ⟨ε,hε,hV⟩

/-- Def. 9.1.3. Use the DM atlas and forgetful universal curve, not a
freely chosen metric space of graph labels. The geometric and compactness
conclusions occur under the existential quantifier, not as hypotheses.
No bound on 2g+n is imposed on the original type. -/
def StableMapTopologyStatement (M : ClosedSymplectic E X) : Prop :=
  ∃ D : GraphMetrics X, D.DMCompatible ∧
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ), GromovTests D J β g n

end ImplicitAtlas.Full.GW
end
