import ImplicitAtlas.Specs.Full.AN.TargetGeometry

/-! Pardon, Appendix B.1, pp. 136–137. The marked projection and its differential
geometry are separated so that the underlying family is independent of chart models. -/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.AN

/-- The underlying marked projection in (B.1.3). Use with `NodalGeometry`
for the smooth family and the Riemann surfaces normalizing its fibres. -/
structure NodalCurveFamily (Mbar C : Type) [TopologicalSpace Mbar] [TopologicalSpace C]
    (m : ℕ) where
  proj : C → Mbar
  mark : Fin m → Mbar → C
  mark_section : ∀ i s, proj (mark i s) = s
  distinct : ∀ s, Function.Injective (fun i => mark i s)
  proj_continuous : Continuous proj
  mark_continuous : ∀ i, Continuous (mark i)

variable {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C] {m : ℕ}
  (F : NodalCurveFamily Mbar C m)

def NodalCurveFamily.fibre (s : Mbar) : Set C := F.proj ⁻¹' {s}

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type} [TopologicalSpace HM] {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  {HC : Type} [TopologicalSpace HC] (IM : ModelWithCorners ℝ EM HM)
  (IC : ModelWithCorners ℝ EC HC) [ChartedSpace HM Mbar] [ChartedSpace HC C]

def NodalCurveFamily.smoothLocus : Set C :=
  {c | Function.Surjective (mfderiv IC IM F.proj c)}

def NodalCurveFamily.vertical (c : C) : Submodule ℝ (TangentSpace IC c) :=
  LinearMap.ker (mfderiv IC IM F.proj c).toLinearMap

/-- The local plumbing model at an ordinary node. The two coordinates vanish
at the node and the remaining coordinates are passive base parameters. -/
def NodalCurveFamily.HasNodeChart (c : C) : Prop :=
  ∃ (n : ℕ) (a : PartialHomeomorph C (ℂ × ℂ × (Fin n → ℂ)))
      (b : PartialHomeomorph Mbar (ℂ × (Fin n → ℂ))),
    c ∈ a.source ∧ a c = 0 ∧ Set.MapsTo F.proj a.source b.source ∧
    ContMDiffOn IC 𝓘(ℝ, ℂ × ℂ × (Fin n → ℂ)) ∞ a a.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ × (Fin n → ℂ)) IC ∞ a.symm a.target ∧
    ContMDiffOn IM 𝓘(ℝ, ℂ × (Fin n → ℂ)) ∞ b b.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × (Fin n → ℂ)) IM ∞ b.symm b.target ∧
    ∀ y ∈ a.source, b (F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2)

/-- A compact Riemann surface, possibly disconnected. Both regularities
refer to the same complex charts. -/
structure NormalizingSurface where
  carrier : Type
  [top : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [compact : CompactSpace carrier]
  nonempty : Nonempty carrier
  [charts : ChartedSpace ℂ carrier]
  [analytic : IsManifold 𝓘(ℂ, ℂ) ω carrier]
  [smooth : IsManifold 𝓘(ℝ, ℂ) ∞ carrier]

attribute [instance] NormalizingSurface.top NormalizingSurface.hausdorff
  NormalizingSurface.compact NormalizingSurface.charts NormalizingSurface.analytic
  NormalizingSurface.smooth

/-- The real tangent plane of the Riemann surface carries multiplication by i. -/
def NormalizingSurface.j (S : NormalizingSurface) (z : S.carrier)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) : TangentSpace 𝓘(ℝ, ℂ) z := by
  change ℂ at v ⊢
  exact Complex.I * v

/-- The two branches over a node are separated on the normalization.
The vertical derivative is an isomorphism away from nodes. -/
structure FibreNormalization (s : Mbar) where
  surface : NormalizingSurface
  ν : surface.carrier → F.fibre s
  continuous : Continuous ν
  onto : Function.Surjective ν
  unique_lift : ∀ z w, (ν z).val ∈ F.smoothLocus IM IC → ν z = ν w → z = w
  two_lifts : ∀ p : F.fibre s, p.val ∉ F.smoothLocus IM IC →
    ∃ z w, z ≠ w ∧ ∀ q, ν q = p ↔ q = z ∨ q = w
  smooth : ContMDiff 𝓘(ℝ, ℂ) IC ∞ (fun z => (ν z).val)
  vertical : ∀ z v, mfderiv 𝓘(ℝ, ℂ) IC (fun q => (ν q).val) z v ∈ F.vertical IM IC (ν z).val
  immersion : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) IC (fun q => (ν q).val) z)
  spans : ∀ z, (ν z).val ∈ F.smoothLocus IM IC →
    ∀ v ∈ F.vertical IM IC (ν z).val,
      ∃ w, mfderiv 𝓘(ℝ, ℂ) IC (fun q => (ν q).val) z w = v

variable {F IM IC} {s : Mbar}

/-- The derivative of the normalization viewed as a vertical vector. -/
def FibreNormalization.dν (N : FibreNormalization F IM IC s)
    (z : N.surface.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    F.vertical IM IC (N.ν z).val :=
  ⟨mfderiv 𝓘(ℝ, ℂ) IC (fun q => (N.ν q).val) z v, N.vertical z v⟩

variable {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
  {X : Type} [TopologicalSpace X] [ChartedSpace HX X]

/-- Pardon, p. 137, smoothness on a nodal fibre. -/
def FibreNormalization.IsSmooth (N : FibreNormalization F IM IC s) (u : F.fibre s → X) :
    Prop := ContMDiff 𝓘(ℝ, ℂ) IX ∞ (u ∘ N.ν)

variable (F IM IC)

/-- Smooth evaluation on the total vertical bundle, with no condition
on the values of the representing map outside that bundle. -/
def NodalCurveFamily.SmoothVerticalComplex [IsManifold IC ∞ C]
    (j : ∀ c, c ∈ F.smoothLocus IM IC → F.vertical IM IC c →ₗ[ℝ] F.vertical IM IC c) :
    Prop :=
  ∃ g : TangentBundle IC C → TangentBundle IC C,
    ContMDiffOn IC.tangent IC.tangent ∞ g
      {p | p.proj ∈ F.smoothLocus IM IC ∧ p.snd ∈ F.vertical IM IC p.proj} ∧
    ∀ c h (v : F.vertical IM IC c), g ⟨c, v.val⟩ = ⟨c, (j c h v).val⟩

/-- Differential data of the pullback in (B.1.3). The moduli stack and
the étale chart producing this family are separate input to the pullback construction. -/
structure NodalGeometry where
  base : IsManifold IM ∞ Mbar
  total : IsManifold IC ∞ C
  base_finite : FiniteDimensional ℝ EM
  total_finite : FiniteDimensional ℝ EC
  base_hausdorff : T2Space Mbar
  total_hausdorff : T2Space C
  projection : ContMDiff IC IM ∞ F.proj
  sections : ∀ i, ContMDiff IM IC ∞ (F.mark i)
  marked_smooth : ∀ i s, F.mark i s ∈ F.smoothLocus IM IC
  open_smooth : IsOpen (F.smoothLocus IM IC)
  nodes : ∀ c, c ∉ F.smoothLocus IM IC → F.HasNodeChart IM IC c
  norm : ∀ s, FibreNormalization F IM IC s
  j : ∀ c, c ∈ F.smoothLocus IM IC → F.vertical IM IC c →ₗ[ℝ] F.vertical IM IC c
  sq : ∀ c h v, j c h (j c h v) = -v
  smooth_j : letI := total; F.SmoothVerticalComplex IM IC j
  compatible : ∀ s z h v,
    j ((norm s).ν z).val h ((norm s).dν z v) =
      (norm s).dν z ((norm s).surface.j z v)

/-- The first r smooth points share the fibre of the last smooth point. -/
def NodalCurveFamily.InFibreProduct {r : ℕ} (t : Fin r → C) (c : C) : Prop :=
  c ∈ F.smoothLocus IM IC ∧ ∀ i, t i ∈ F.smoothLocus IM IC ∧ F.proj (t i) = F.proj c

/-- Pointwise vertical covectors before imposing the (0,1) condition. -/
abbrev VerticalForms (r : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace HX X] :=
  ∀ p : {p : (Fin r → C) × C // F.InFibreProduct IM IC p.1 p.2},
    ∀ x : X, F.vertical IM IC p.val.2 →ₗ[ℝ] TangentSpace IX x

variable {F IM IC IX} {r : ℕ}

/-- Smoothness in all slots of (B.1.4), tested by evaluation on the
vertical tangent bundle of the last factor. Only the restriction of
the evaluation map to the indicated embedded subset matters. -/
def IsSmoothVerticalForm [IsManifold IC ∞ C] [IsManifold IX ∞ X]
    (L : VerticalForms F IM IC IX r X) : Prop :=
  ∃ g : (Fin r → C) × TangentBundle IC C × X → TangentBundle IX X,
    ContMDiffOn ((ModelWithCorners.pi (fun _ : Fin r => IC)).prod (IC.tangent.prod IX))
      IX.tangent ∞ g
      {p | F.InFibreProduct IM IC p.1 p.2.1.proj ∧
        p.2.1.snd ∈ F.vertical IM IC p.2.1.proj} ∧
    ∀ t c (h : F.InFibreProduct IM IC t c) x (v : F.vertical IM IC c),
      g (t, ⟨c, v.val⟩, x) = ⟨x, L ⟨(t, c), h⟩ x v⟩

/-- The linear perturbation of (B.1.4). The antilinearity equation is
written pointwise with the intrinsic vertical j and the given target J. -/
structure NodalPerturbation (G : NodalGeometry F IM IC) (J : AlmostComplexStructure IX X)
    (r : ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] where
  finite : FiniteDimensional ℝ E
  value : E →ₗ[ℝ] VerticalForms F IM IC IX r X
  antilinear : ∀ e p x v,
    value e p x (G.j p.val.2 p.property.1 v) = -J.endo x (value e p x v)
  smooth : ∀ e, letI := G.total; letI := J.manifold; IsSmoothVerticalForm (value e)
  zero_near_nodes : ∃ U : Set C, IsOpen U ∧ (F.smoothLocus IM IC)ᶜ ⊆ U ∧
    ∀ e (p : {p : (Fin r → C) × C // F.InFibreProduct IM IC p.1 p.2}), p.val.2 ∈ U → ∀ x, value e p x = 0

/-- Pull back the last covector along the normalization, extending by
zero on the two branches over a node. The other r points are smooth. -/
def NodalPerturbation.pullback {G : NodalGeometry F IM IC} {J : AlmostComplexStructure IX X}
    {E : Type} [AddCommGroup E] [Module ℝ E] (L : NodalPerturbation G J r E)
    (e : E) (s : Mbar) (t : Fin r → C)
    (ht : ∀ i, t i ∈ F.smoothLocus IM IC ∧ F.proj (t i) = s)
    (z : (G.norm s).surface.carrier) (x : X)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) : TangentSpace IX x := by
  classical
  let N := G.norm s
  exact if hc : (N.ν z).val ∈ F.smoothLocus IM IC then
    L.value e ⟨(t, (N.ν z).val),
      ⟨hc, fun i => ⟨(ht i).1, (ht i).2.trans (show F.proj (N.ν z).val = s from
        (N.ν z).property).symm⟩⟩⟩ x (N.dν z v)
  else 0

/-- The form used on the normalization in (B.1.5) is still of type (0,1). -/
theorem NodalPerturbation.pullback_antilinear {G : NodalGeometry F IM IC}
    {J : AlmostComplexStructure IX X} {E : Type} [AddCommGroup E] [Module ℝ E]
    (L : NodalPerturbation G J r E) (e : E) (s : Mbar) (t : Fin r → C)
    (ht : ∀ i, t i ∈ F.smoothLocus IM IC ∧ F.proj (t i) = s)
    (z : (G.norm s).surface.carrier) (x : X) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    L.pullback e s t ht z x ((G.norm s).surface.j z v) =
      -J.endo x (L.pullback e s t ht z x v) := by
  unfold pullback
  dsimp only
  split
  · rename_i h
    rw [← G.compatible s z h v]
    exact L.antilinear e _ x _
  · simp

end ImplicitAtlas.Full.AN
end
