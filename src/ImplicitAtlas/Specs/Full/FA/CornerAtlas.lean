import Mathlib
import ImplicitAtlas.Specs.Full.VA.CellStrata
import ImplicitAtlas.Impl.Full.FA.CornerAtlas.Slots

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.2,
(7.2.1) and Definition 7.2.4 (pp. 55–56): implicit atlases on a flow category diagram `X/Z•`.

* `cornerIndex` : the index sets `A(σ,p,q)_{≥ s}` of (7.2.1), a coproduct over factor *positions*
  (footnote 21).
* `CornerAtlas` : for every `(σ,p,q)` and `s ∈ S_X(σ,p,q)` an implicit atlas with boundary and
  cell-like stratification (Definition 6.1.6) on `X(σ,p,q)_{≤ s}`, stratified by
  `S_X(σ,p,q)_{≤ s}`, of virtual dimension `gr q − gr p + dim σ − 1 − codim s`.
* `CornerIdentification` : the compatible identifications (i)–(iii) with subatlases.
* `CornerAtlas.BooleanIntervalStatement`, `LocalModelStatement`, `OrientationDataStatement` :
  the local model `ℝ_{≥0}^{G} × ℝ^N` and the orientation data `o_ℝ^{⊗ G(s₀,s)}`.
* `CornerAtlas.PullbackStatement` and `EquivariantCornerAtlas`.

Card FA03B (SPEC). Definitions and statements only; no existence claim is assumed.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

open CategoryTheory MonoidalCategory

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}

/-! ### The spaces `X(σ,p,q)_{≤ s}` and the posets `S_X(σ,p,q)_{≤ s}` -/

section Spaces

variable (D : FlowCategoryDiagram Z P)

/-- The closed stratum `X(σ,p,q)_{≤ s}`. -/
abbrev CornerSpace (t : FlowTriple P) (s : D.X.Strata t) : Type :=
  ↥(VA.closedStratum (D.stratification t) s)

instance instCompactSpaceCornerSpace (t : FlowTriple P) (s : D.X.Strata t) :
    CompactSpace (CornerSpace D t s) := by
  haveI := D.compactSpace t
  exact isCompact_iff_compactSpace.mp (VA.isClosed_closedStratum (D.stratification t) s).isCompact

instance instT2SpaceCornerSpace (t : FlowTriple P) (s : D.X.Strata t) :
    T2Space (CornerSpace D t s) := by
  haveI := D.t2Space t
  infer_instance

/-- The poset `S_X(σ,p,q)_{≤ s}` stratifying `X(σ,p,q)_{≤ s}`. -/
abbrev CornerStrata (t : FlowTriple P) (s : D.X.Strata t) : Type :=
  {u : D.X.Strata t // u ≤ s}

instance instFintypeCornerStrata (t : FlowTriple P) (s : D.X.Strata t) :
    Fintype (CornerStrata D t s) := by
  haveI := D.strataFinite t
  exact Fintype.ofFinite _

/-- The virtual dimension `gr q − gr p + dim σ − 1 − codim s` (Definition 7.2.4). -/
def cornerDim (t : FlowTriple P) (s : D.X.Strata t) : ℤ := t.vdim - (s.codim : ℤ)

/-! ### (7.2.1): the index sets -/

/-- **(7.2.1)**: `A(σ,p,q)_{≥ s} = ∐ Ā(σ|[i₀…i_m], p', q')`, the coproduct over all factor
positions `([i₀…i_m], p', q')` which appear as a factor in some `u ∈ S_X(σ,p,q)` with `s ≼ u`.
The coproduct is indexed by positions, so one set `Ā` may occur several times (footnote 21). -/
def cornerIndex (Abar : FlowTriple P → Type) (t : FlowTriple P) (s : D.X.Strata t) : Type :=
  Σ x : {x : CornerSlot t // x.OccursAbove D.X s}, Abar x.1.triple

noncomputable instance instDecidableEqCornerIndex (Abar : FlowTriple P → Type) (t : FlowTriple P)
    (s : D.X.Strata t) : DecidableEq (cornerIndex D Abar t s) :=
  Classical.decEq _

end Spaces

/-! ### The tautological inclusions of index sets (Definition 7.2.4 (i)–(iii)) -/

section Inclusions

variable {D : FlowCategoryDiagram Z P} (Abar : FlowTriple P → Type)

/-- (i): `A(σ,p,q)_{≥ s'} ⊆ A(σ,p,q)_{≥ s}` for `s ≼ s'`. -/
def restrIdx {t : FlowTriple P} {s s' : D.X.Strata t} (h : s ≤ s')
    (a : cornerIndex D Abar t s') : cornerIndex D Abar t s :=
  ⟨⟨a.1.1, a.1.2.anti h⟩, a.2⟩

/-- (ii): `A(σ|[0…k̂…n],p,q)_{≥ s} ⊆ A(σ,p,q)_{≥ s}`. -/
def faceIdx {T X : FlowTriple P} (d : FaceDatum T X) (s : D.X.Strata X)
    (a : cornerIndex D Abar X s) : cornerIndex D Abar T (faceStratum D.X d s) :=
  ⟨⟨a.1.1.ofFace d, a.1.2.ofFace d⟩, cast (congrArg Abar (a.1.1.triple_ofFace d).symm) a.2⟩

/-- (iii): the two inclusions `A(σ|[0…k],p,q)_{≥ s₁} ⊔ A(σ|[k…n],q,r)_{≥ s₂} ⊆
A(σ,p,r)_{≥ s₁ × s₂}`. -/
def prodIdx {T A B : FlowTriple P} (d : ProdDatum T A B) (sA : D.X.Strata A)
    (sB : D.X.Strata B) :
    cornerIndex D Abar A sA ⊕ cornerIndex D Abar B sB →
      cornerIndex D Abar T (prodStratum D.X d sA sB) :=
  Sum.elim
    (fun a => ⟨⟨a.1.1.ofLeft d, a.1.2.ofLeft d sB⟩,
      cast (congrArg Abar (a.1.1.triple_ofLeft d).symm) a.2⟩)
    (fun b => ⟨⟨b.1.1.ofRight d, b.1.2.ofRight d sA⟩,
      cast (congrArg Abar (b.1.1.triple_ofRight d).symm) b.2⟩)

end Inclusions

/-! ### Definition 7.2.4: the atlases -/

/-- **Definition 7.2.4** (the data): the index sets `Ā(σ,p,q)` and, for all `(σ,p,q)` and
`s ∈ S_X(σ,p,q)`, an implicit atlas with boundary and cell-like stratification
`A(σ,p,q)_{≥ s}` on `X(σ,p,q)_{≤ s}`, stratified by `S_X(σ,p,q)_{≤ s}`, of virtual dimension
`gr q − gr p + dim σ − 1 − codim s`. The identifications (i)–(iii) are `CornerIdentification`. -/
structure CornerAtlas (D : FlowCategoryDiagram Z P) where
  /-- `Ā(σ,p,q)`. -/
  index : FlowTriple P → Type
  /-- `A(σ,p,q)_{≥ s}`. -/
  atlas : ∀ (t : FlowTriple P) (s : D.X.Strata t),
    VA.StratifiedAtlas (CornerSpace D t s) (CornerStrata D t s) (cornerIndex D index t s)
      (cornerDim D t s)
  /-- The base is stratified by the stratification of the flow category diagram. -/
  baseStrata_eq : ∀ (t : FlowTriple P) (s : D.X.Strata t),
    (atlas t s).baseStrata = (D.stratification t).restrictClosed s

/-! ### Identifications with subatlases -/

/-- The covering group, obstruction space and representation attached to one index. -/
structure IndexLabel where
  Γ : Type
  [group : Group Γ]
  [finiteGroup : Fintype Γ]
  E : Type
  [normed : NormedAddCommGroup E]
  [normedSpace : NormedSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  ρ : Γ →* (E →L[ℝ] E)

/-- The label `(Γ_a, E_a, ρ_a)` of the index `a`. -/
def labelAt {ι : Type} (L : GA.Labels.{0, 0} ι) (a : ι) : IndexLabel :=
  ⟨L.Γ a, L.E a, L.ρ a⟩

section Restriction

variable {X Y X₁ X₂ : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X₁]
  [TopologicalSpace X₂] {ι κ ι₁ ι₂ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ι₁]
  [DecidableEq ι₂]

/-- `P` is identified, through the chart homeomorphisms `h`, with the subatlas of `Q` indexed by
the image of the inclusion of index sets `f`. The relation `r` says which points of the two base
spaces correspond. An index `a` and its image `f a` carry the same `(Γ, E, ρ)`; groups actions,
coordinates, footprints, footprint maps, regular loci, boundaries and base maps agree. -/
def IsRestriction {labP : GA.Labels.{0, 0} ι} {labQ : GA.Labels.{0, 0} κ}
    (P : GA.PreAtlas X labP) (Q : GA.PreAtlas Y labQ) (f : ι → κ) (r : X → Y → Prop)
    (h : ∀ I : Finset ι, P.charts.space I ≃ₜ Q.charts.space (I.image f)) : Prop :=
  Function.Injective f ∧
  (∀ a, labelAt labQ (f a) = labelAt labP a) ∧
  (∀ (I : Finset ι) (g : GA.Gamma labP I) (g' : GA.Gamma labQ (I.image f)),
    (∀ a : ↥I, HEq (g' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (g a)) →
      ∀ y, h I (P.charts.act I g y) = Q.charts.act (I.image f) g' (h I y)) ∧
  (∀ (I : Finset ι) (a : ↥I) (y : P.charts.space I),
    HEq (Q.charts.coord (I.image f) ⟨f a.1, Finset.mem_image_of_mem f a.2⟩ (h I y))
      (P.charts.coord I a y)) ∧
  (∀ (I J : Finset ι), I ⊆ J → ∀ (y : P.charts.space I),
    y ∈ P.charts.foot I J ↔ h I y ∈ Q.charts.foot (I.image f) (J.image f)) ∧
  (∀ (I : Finset ι) (y : P.charts.space I), y ∈ P.charts.reg I ↔ h I y ∈ Q.charts.reg (I.image f)) ∧
  (∀ (I : Finset ι) (y : P.charts.space I), y ∈ P.charts.bd I ↔ h I y ∈ Q.charts.bd (I.image f)) ∧
  (∀ (I J : Finset ι) (y : P.charts.space J) (x : P.charts.space I),
    GA.Foot P.transitions I J y x ↔
      GA.Foot Q.transitions (I.image f) (J.image f) (h J y) (h I x)) ∧
  (∀ x, ∃ y, r x y) ∧ (∀ y, ∃ x, r x y) ∧
  (∀ x y, r x y → HEq (h ∅ (P.base x)) (Q.base y))

/-- The product atlas of `P₁` and `P₂` (Definition 6.3.1: index set `ι₁ ⊔ ι₂`, thickenings
`(X₁)_I × (X₂)_J`) is identified, through `h`, with the subatlas of `Q` indexed by the image of
`f : ι₁ ⊕ ι₂ → κ`. -/
def IsRestrictionOfProd {lab₁ : GA.Labels.{0, 0} ι₁} {lab₂ : GA.Labels.{0, 0} ι₂}
    {labQ : GA.Labels.{0, 0} κ} (P₁ : GA.PreAtlas X₁ lab₁) (P₂ : GA.PreAtlas X₂ lab₂)
    (Q : GA.PreAtlas Y labQ) (f : ι₁ ⊕ ι₂ → κ) (r : X₁ × X₂ → Y → Prop)
    (h : ∀ (I : Finset ι₁) (J : Finset ι₂),
      P₁.charts.space I × P₂.charts.space J ≃ₜ Q.charts.space ((I.disjSum J).image f)) : Prop :=
  Function.Injective f ∧
  (∀ a, labelAt labQ (f (Sum.inl a)) = labelAt lab₁ a) ∧
  (∀ b, labelAt labQ (f (Sum.inr b)) = labelAt lab₂ b) ∧
  (∀ (I : Finset ι₁) (J : Finset ι₂) (g₁ : GA.Gamma lab₁ I) (g₂ : GA.Gamma lab₂ J)
      (g' : GA.Gamma labQ ((I.disjSum J).image f)),
    (∀ a : ↥I, HEq (g' ⟨f (Sum.inl a.1),
      Finset.mem_image_of_mem f (Finset.inl_mem_disjSum.mpr a.2)⟩) (g₁ a)) →
    (∀ b : ↥J, HEq (g' ⟨f (Sum.inr b.1),
      Finset.mem_image_of_mem f (Finset.inr_mem_disjSum.mpr b.2)⟩) (g₂ b)) →
    ∀ (y₁ : P₁.charts.space I) (y₂ : P₂.charts.space J),
      h I J (P₁.charts.act I g₁ y₁, P₂.charts.act J g₂ y₂) =
        Q.charts.act ((I.disjSum J).image f) g' (h I J (y₁, y₂))) ∧
  (∀ (I : Finset ι₁) (J : Finset ι₂) (a : ↥I) (y : P₁.charts.space I × P₂.charts.space J),
    HEq (Q.charts.coord ((I.disjSum J).image f) ⟨f (Sum.inl a.1),
        Finset.mem_image_of_mem f (Finset.inl_mem_disjSum.mpr a.2)⟩ (h I J y))
      (P₁.charts.coord I a y.1)) ∧
  (∀ (I : Finset ι₁) (J : Finset ι₂) (b : ↥J) (y : P₁.charts.space I × P₂.charts.space J),
    HEq (Q.charts.coord ((I.disjSum J).image f) ⟨f (Sum.inr b.1),
        Finset.mem_image_of_mem f (Finset.inr_mem_disjSum.mpr b.2)⟩ (h I J y))
      (P₂.charts.coord J b y.2)) ∧
  (∀ (I I' : Finset ι₁) (J J' : Finset ι₂), I ⊆ I' → J ⊆ J' →
    ∀ (y : P₁.charts.space I × P₂.charts.space J),
    (y.1 ∈ P₁.charts.foot I I' ∧ y.2 ∈ P₂.charts.foot J J') ↔
      h I J y ∈ Q.charts.foot ((I.disjSum J).image f) ((I'.disjSum J').image f)) ∧
  (∀ (I : Finset ι₁) (J : Finset ι₂) (y : P₁.charts.space I × P₂.charts.space J),
    (y.1 ∈ P₁.charts.reg I ∧ y.2 ∈ P₂.charts.reg J) ↔
      h I J y ∈ Q.charts.reg ((I.disjSum J).image f)) ∧
  (∀ (I : Finset ι₁) (J : Finset ι₂) (y : P₁.charts.space I × P₂.charts.space J),
    (y.1 ∈ P₁.charts.bd I ∨ y.2 ∈ P₂.charts.bd J) ↔
      h I J y ∈ Q.charts.bd ((I.disjSum J).image f)) ∧
  (∀ (I I' : Finset ι₁) (J J' : Finset ι₂) (y : P₁.charts.space I' × P₂.charts.space J')
      (x : P₁.charts.space I × P₂.charts.space J),
    (GA.Foot P₁.transitions I I' y.1 x.1 ∧ GA.Foot P₂.transitions J J' y.2 x.2) ↔
      GA.Foot Q.transitions ((I.disjSum J).image f) ((I'.disjSum J').image f)
        (h I' J' y) (h I J x)) ∧
  (∀ x, ∃ y, r x y) ∧ (∀ y, ∃ x, r x y) ∧
  (∀ x y, r x y → HEq (h ∅ ∅ (P₁.base x.1, P₂.base x.2)) (Q.base y))

end Restriction

/-- **Definition 7.2.4 (i)–(iii)** with their compatibility: the identifications of
(i) the restriction of `A_{≥ t}` to `X_{≤ s}` (`s ≼ t`), (ii) the atlas of the face
`σ|[0…k̂…n]`, and (iii) the product atlas, with subatlases of the atlases of `σ`. They preserve
the stratifications, and they are compatible with each other: they commute in the same way as the
face and product maps of an F-module (Definition 7.1.4) and with the restrictions (i). -/
structure CornerIdentification {D : FlowCategoryDiagram Z P} (A : CornerAtlas D) where
  /-- (i). -/
  restr : ∀ (t : FlowTriple P) (s s' : D.X.Strata t) (h : s ≤ s')
      (I : Finset (cornerIndex D A.index t s')),
    {y : (A.atlas t s').atlas.charts.space I // (A.atlas t s').chartLevel I y ≤ ⟨s, h⟩} ≃ₜ
      (A.atlas t s).atlas.charts.space (I.image (restrIdx A.index h))
  /-- (ii). -/
  face : ∀ {T X : FlowTriple P} (d : FaceDatum T X) (s : D.X.Strata X)
      (I : Finset (cornerIndex D A.index X s)),
    (A.atlas X s).atlas.charts.space I ≃ₜ
      (A.atlas T (faceStratum D.X d s)).atlas.charts.space (I.image (faceIdx A.index d s))
  /-- (iii). -/
  prod : ∀ {T A' B : FlowTriple P} (d : ProdDatum T A' B) (sA : D.X.Strata A')
      (sB : D.X.Strata B) (I : Finset (cornerIndex D A.index A' sA))
      (J : Finset (cornerIndex D A.index B sB)),
    (A.atlas A' sA).atlas.charts.space I × (A.atlas B sB).atlas.charts.space J ≃ₜ
      (A.atlas T (prodStratum D.X d sA sB)).atlas.charts.space
        ((I.disjSum J).image (prodIdx A.index d sA sB))
  restr_isRestriction : ∀ (t : FlowTriple P) (s s' : D.X.Strata t) (h : s ≤ s'),
    IsRestriction ((A.atlas t s').closedStratumPre ⟨s, h⟩) (A.atlas t s).atlas.toPre
      (restrIdx A.index h) (fun x y => y.1 = x.1.1) (restr t s s' h)
  restr_level : ∀ (t : FlowTriple P) (s s' : D.X.Strata t) (h : s ≤ s')
      (I : Finset (cornerIndex D A.index t s')) y,
    ((A.atlas t s).chartLevel _ (restr t s s' h I y)).1 = ((A.atlas t s').chartLevel I y.1).1
  face_isRestriction : ∀ {T X : FlowTriple P} (d : FaceDatum T X) (s : D.X.Strata X),
    IsRestriction (A.atlas X s).atlas.toPre (A.atlas T (faceStratum D.X d s)).atlas.toPre
      (faceIdx A.index d s) (fun x y => y.1 = D.X.toFModuleData.faceMap d x.1) (face d s)
  face_level : ∀ {T X : FlowTriple P} (d : FaceDatum T X) (s : D.X.Strata X)
      (I : Finset (cornerIndex D A.index X s)) y,
    ((A.atlas T (faceStratum D.X d s)).chartLevel _ (face d s I y)).1 =
      faceStratum D.X d ((A.atlas X s).chartLevel I y).1
  prod_isRestrictionOfProd : ∀ {T A' B : FlowTriple P} (d : ProdDatum T A' B)
      (sA : D.X.Strata A') (sB : D.X.Strata B),
    IsRestrictionOfProd (A.atlas A' sA).atlas.toPre (A.atlas B sB).atlas.toPre
      (A.atlas T (prodStratum D.X d sA sB)).atlas.toPre (prodIdx A.index d sA sB)
      (fun x y => y.1 = D.X.toFModuleData.prodMap d
        ((TopCat.tensorHomeo (D.X.obj A') (D.X.obj B)).symm (x.1.1, x.2.1)))
      (prod d sA sB)
  prod_level : ∀ {T A' B : FlowTriple P} (d : ProdDatum T A' B) (sA : D.X.Strata A')
      (sB : D.X.Strata B) (I : Finset (cornerIndex D A.index A' sA))
      (J : Finset (cornerIndex D A.index B sB)) y,
    ((A.atlas T (prodStratum D.X d sA sB)).chartLevel _ (prod d sA sB I J y)).1 =
      prodStratum D.X d ((A.atlas A' sA).chartLevel I y.1).1 ((A.atlas B sB).chartLevel J y.2).1
  /-- Compatibility (i)–(i). -/
  restr_trans : ∀ (t : FlowTriple P) (s s' s'' : D.X.Strata t) (h : s ≤ s') (h' : s' ≤ s'')
      (I : Finset (cornerIndex D A.index t s'')) (y : (A.atlas t s'').atlas.charts.space I)
      (hy : (A.atlas t s'').chartLevel I y ≤ ⟨s, le_trans h h'⟩)
      (hy' : (A.atlas t s'').chartLevel I y ≤ ⟨s', h'⟩)
      (hz : (A.atlas t s').chartLevel _ (restr t s' s'' h' I ⟨y, hy'⟩) ≤ ⟨s, h⟩),
    HEq (restr t s s'' (le_trans h h') I ⟨y, hy⟩)
      (restr t s s' h _ ⟨restr t s' s'' h' I ⟨y, hy'⟩, hz⟩)
  /-- Compatibility (i)–(ii). -/
  face_restr : ∀ {T X : FlowTriple P} (d : FaceDatum T X) (s s' : D.X.Strata X) (h : s ≤ s')
      (I : Finset (cornerIndex D A.index X s')) (y : (A.atlas X s').atlas.charts.space I)
      (hy : (A.atlas X s').chartLevel I y ≤ ⟨s, h⟩)
      (hz : (A.atlas T (faceStratum D.X d s')).chartLevel _ (face d s' I y) ≤
        ⟨faceStratum D.X d s, faceStratum_mono D.X d h⟩),
    HEq (face d s _ (restr X s s' h I ⟨y, hy⟩))
      (restr T (faceStratum D.X d s) (faceStratum D.X d s') (faceStratum_mono D.X d h) _
        ⟨face d s' I y, hz⟩)
  /-- Compatibility (i)–(iii). -/
  prod_restr : ∀ {T A' B : FlowTriple P} (d : ProdDatum T A' B) (sA sA' : D.X.Strata A')
      (sB sB' : D.X.Strata B) (hA : sA ≤ sA') (hB : sB ≤ sB')
      (I : Finset (cornerIndex D A.index A' sA')) (J : Finset (cornerIndex D A.index B sB'))
      (y : (A.atlas A' sA').atlas.charts.space I × (A.atlas B sB').atlas.charts.space J)
      (h₁ : (A.atlas A' sA').chartLevel I y.1 ≤ ⟨sA, hA⟩)
      (h₂ : (A.atlas B sB').chartLevel J y.2 ≤ ⟨sB, hB⟩)
      (hz : (A.atlas T (prodStratum D.X d sA' sB')).chartLevel _ (prod d sA' sB' I J y) ≤
        ⟨prodStratum D.X d sA sB, prodStratum_mono D.X d hA hB⟩),
    HEq (prod d sA sB _ _
        (restr A' sA sA' hA I ⟨y.1, h₁⟩, restr B sB sB' hB J ⟨y.2, h₂⟩))
      (restr T (prodStratum D.X d sA sB) (prodStratum D.X d sA' sB')
        (prodStratum_mono D.X d hA hB) _ ⟨prod d sA' sB' I J y, hz⟩)
  /-- Compatibility (ii)–(ii): two face maps commute (Definition 7.1.4). -/
  face_face : ∀ {T X Y V : FlowTriple P} (a : FaceDatum T X) (b : FaceDatum T Y)
      (c : FaceDatum X V) (e : FaceDatum Y V),
    a.k.val < b.k.val → c.k.val = b.k.val - 1 → e.k.val = a.k.val →
    ∀ (s : D.X.Strata V) (I : Finset (cornerIndex D A.index V s))
      (y : (A.atlas V s).atlas.charts.space I),
      HEq (face a _ _ (face c s I y)) (face b _ _ (face e s I y))
  /-- Compatibility (ii)–(iii), face in the left factor. -/
  prod_face_left : ∀ {T A₁ B A₁' T' : FlowTriple P} (d : ProdDatum T A₁ B)
      (e : FaceDatum A₁ A₁') (d' : ProdDatum T' A₁' B) (e' : FaceDatum T T'),
    e'.k.val = e.k.val → d'.k.val + 1 = d.k.val →
    ∀ (sA : D.X.Strata A₁') (sB : D.X.Strata B) (I : Finset (cornerIndex D A.index A₁' sA))
      (J : Finset (cornerIndex D A.index B sB))
      (y : (A.atlas A₁' sA).atlas.charts.space I × (A.atlas B sB).atlas.charts.space J),
      HEq (prod d _ sB _ J (face e sA I y.1, y.2)) (face e' _ _ (prod d' sA sB I J y))
  /-- Compatibility (ii)–(iii), face in the right factor. -/
  prod_face_right : ∀ {T A₁ B B' T' : FlowTriple P} (d : ProdDatum T A₁ B)
      (e : FaceDatum B B') (d' : ProdDatum T' A₁ B') (e' : FaceDatum T T'),
    d'.k.val = d.k.val → e'.k.val = d.k.val + e.k.val →
    ∀ (sA : D.X.Strata A₁) (sB : D.X.Strata B') (I : Finset (cornerIndex D A.index A₁ sA))
      (J : Finset (cornerIndex D A.index B' sB))
      (y : (A.atlas A₁ sA).atlas.charts.space I × (A.atlas B' sB).atlas.charts.space J),
      HEq (prod d sA _ I _ (y.1, face e sB J y.2)) (face e' _ _ (prod d' sA sB I J y))
  /-- Compatibility (iii)–(iii): associativity of the products (Definition 7.1.4). -/
  prod_assoc : ∀ {T T₁ T₂ A₁ B C : FlowTriple P} (d₁ : ProdDatum T₁ A₁ B)
      (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂)
      (sA : D.X.Strata A₁) (sB : D.X.Strata B) (sC : D.X.Strata C)
      (I : Finset (cornerIndex D A.index A₁ sA)) (J : Finset (cornerIndex D A.index B sB))
      (K : Finset (cornerIndex D A.index C sC)) (x : (A.atlas A₁ sA).atlas.charts.space I)
      (y : (A.atlas B sB).atlas.charts.space J) (z : (A.atlas C sC).atlas.charts.space K),
    HEq (prod d₂ _ sC _ K (prod d₁ sA sB I J (x, y), z))
      (prod d₄ sA _ I _ (x, prod d₃ sB sC J K (y, z)))

/-- **Definition 7.2.4** (i)–(iii): the atlases admit compatible identifications. -/
def CornerAtlas.SeedIdentificationStatement {D : FlowCategoryDiagram Z P} (A : CornerAtlas D) :
    Prop :=
  Nonempty (CornerIdentification A)

/-! ### The local model and the orientation data -/

section LocalModel

variable (D : FlowCategoryDiagram Z P)

/-- `v` is obtained from `u` by one product or face operation. -/
def IsElementaryStep {t : FlowTriple P} (u v : D.X.Strata t) : Prop :=
  ∃ c : FlowFactors.Coarsens u.1 v.1, c.IsProd ∨ c.IsFace

/-- `G(s₀,s)`: the product/face operations applicable to `s₀` whose result is still `≼ s`,
each operation being recorded by its result. -/
def cornerOps {t : FlowTriple P} (s₀ s : D.X.Strata t) : Type :=
  {c : D.X.Strata t // IsElementaryStep D s₀ c ∧ c ≤ s}

/-- Definition 7.2.4: the tautological isomorphism of posets `2^{G(s₀,s)} ≅ S_X^{s₀ ≤ · ≤ s}`,
sending a set of operations to the result of applying them to `s₀`. -/
def CornerAtlas.BooleanIntervalStatement : Prop :=
  ∀ (t : FlowTriple P) (s₀ s : D.X.Strata t), s₀ ≤ s →
    ∃ φ : Set (cornerOps D s₀ s) ≃o Set.Icc s₀ s,
      (φ ∅).1 = s₀ ∧ ∀ g : cornerOps D s₀ s, (φ {g}).1 = g.1

end LocalModel

/-- Definition 7.2.4: near a regular point of type `s₀`, the thickening `X_I` of
`X(σ,p,q)_{≤ s}` is modelled on `ℝ_{≥0}^{G(s₀,s)} × ℝ^N`, stratified by
`S_X^{s₀ ≤ · ≤ s}` in the obvious way (a point lies in the stratum obtained from `s₀` by the
operations whose coordinate is positive). -/
def CornerAtlas.LocalModelStatement {D : FlowCategoryDiagram Z P} (A : CornerAtlas D) : Prop :=
  ∀ (t : FlowTriple P) (s : D.X.Strata t) (I : Finset (cornerIndex D A.index t s))
    (y : (A.atlas t s).atlas.charts.space I), y ∈ (A.atlas t s).atlas.charts.reg I →
    ∀ s₀ : D.X.Strata t, s₀ = ((A.atlas t s).chartLevel I y).1 →
    ∃ φ : Set (cornerOps D s₀ s) ≃o Set.Icc s₀ s,
      (φ ∅).1 = s₀ ∧ (∀ g : cornerOps D s₀ s, (φ {g}).1 = g.1) ∧
      ∃ N : ℕ, (Nat.card (cornerOps D s₀ s) : ℤ) + N =
          cornerDim D t s + GA.dimE (A.atlas t s).atlas.lab I ∧
        ∃ e : PartialHomeomorph ((A.atlas t s).atlas.charts.space I)
            ((cornerOps D s₀ s → Set.Ici (0 : ℝ)) × VFC.Rn N),
          y ∈ e.source ∧ (∀ g, ((e y).1 g).1 = 0) ∧
          e.source ⊆ (A.atlas t s).atlas.charts.reg I ∧
          ∀ z ∈ e.source,
            ((A.atlas t s).chartLevel I z).1 = (φ {g | 0 < ((e z).1 g).1}).1

/-- Definition 7.2.4: the orientation data are those of the normal bundles of the strata,
`o_{s₀} = o_ℝ^{⊗ G(s₀,s)}`. The line `o_{s₀}` has one generator `b(ord)` for every ordering `ord`
of `G(s₀,s)`, with `b(ord ∘ π) = sign π • b(ord)` and parity `#G(s₀,s)`; for a codimension one
incidence `s₀ ≼ s₁` the coboundary `o_{s₀} → o_{s₁}` removes the first factor, the operation
producing `s₁`. -/
def CornerAtlas.OrientationDataStatement {D : FlowCategoryDiagram Z P} (A : CornerAtlas D) :
    Prop :=
  ∀ (t : FlowTriple P) (s : D.X.Strata t),
    ∃ b : ∀ (s₀ : CornerStrata D t s) (n : ℕ), (Fin n ≃ cornerOps D s₀.1 s) →
        ((A.atlas t s).orientData.line s₀).carrier,
      (∀ (s₀ : CornerStrata D t s) (n : ℕ) (ord : Fin n ≃ cornerOps D s₀.1 s)
        (π : Equiv.Perm (Fin n)),
        b s₀ n (π.trans ord) = (Equiv.Perm.sign π : ℤ) • b s₀ n ord) ∧
      (∀ (s₀ : CornerStrata D t s) (n : ℕ) (ord : Fin n ≃ cornerOps D s₀.1 s),
        ∃ ε : ((A.atlas t s).orientData.line s₀).carrier ≃ₗ[ℤ] ℤ, ε (b s₀ n ord) = 1) ∧
      (∀ (s₀ : CornerStrata D t s) (n : ℕ), (Fin n ≃ cornerOps D s₀.1 s) →
        ((A.atlas t s).orientData.line s₀).parity = (n : ZMod 2)) ∧
      ∀ (s₀ s₁ : CornerStrata D t s) (h : s₀ ≤ s₁)
        (hd : (A.atlas t s).baseStrata.dim s₁ = (A.atlas t s).baseStrata.dim s₀ + 1)
        (n : ℕ) (ord : Fin (n + 1) ≃ cornerOps D s₀.1 s) (ord' : Fin n ≃ cornerOps D s₁.1 s),
        (ord 0).1 = s₁.1 → (∀ i : Fin n, (ord i.succ).1 ≤ (ord' i).1) →
          (A.atlas t s).orientData.coboundary h hd (b s₀ (n + 1) ord) = b s₁ n ord'

/-! ### Pullback -/

/-- The factor position `x'` over `Z` is the image of the position `x` over `Y`. -/
def IsPullbackSlot {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)
    {t : FlowTriple (Generators.pullback f P)} (x : CornerSlot t) (x' : CornerSlot (t.along f)) :
    Prop :=
  x'.pos.m = x.pos.m ∧
    (∀ (k : Fin (x'.pos.m + 1)) (l : Fin (x.pos.m + 1)), k.val = l.val →
      (x'.pos.emb k).val = (x.pos.emb l).val) ∧
    x'.p = Generators.pullbackTotal f x.p ∧ x'.q = Generators.pullbackTotal f x.q

/-- The decomposition `u'` of `(f σ, p, q)` is the image of the decomposition `u` of `(σ,p,q)`. -/
def IsPullbackStratum {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)
    {t : FlowTriple (Generators.pullback f P)} (u : FlowFactors t) (u' : FlowFactors (t.along f)) :
    Prop :=
  u'.m = u.m ∧ u'.ell = u.ell ∧
    ∀ (i : Fin u.m) (j : Fin u'.m), i.val = j.val → IsPullbackSlot f (u.slot i) (u'.slot j)

/-- Definition 7.2.4, last paragraph: for `f : Y• → Z•` and the pullback diagram `E = f^* X`
there is a pullback implicit atlas `f^* A`, with `Ā_{f^*}(σ,p,q) = Ā(fσ,p,q)` and atlases those
of `A` at `(fσ,p,q)`; identifications, local model and orientation data pull back with it. -/
def CornerAtlas.PullbackStatement {D : FlowCategoryDiagram Z P} (A : CornerAtlas D) : Prop :=
  ∀ (Y : SemiBase.{0}) (f : SemiBase.Hom Y Z) (E : FlowCategoryDiagram Y (Generators.pullback f P)),
    E.X = D.X.pullback f →
    ∀ κ : (∀ t : FlowTriple (Generators.pullback f P), E.X.Strata t ≃o D.X.Strata (t.along f)),
      (∀ t (s : E.X.Strata t), IsPullbackStratum f s.1 (κ t s).1) →
      (∀ t (x : E.X.obj t) (x' : D.X.obj (t.along f)), HEq x x' →
        (D.stratification (t.along f)).level x' = κ t ((E.stratification t).level x)) →
      ∃ B : CornerAtlas E,
        (∀ t, B.index t = A.index (t.along f)) ∧
        (∀ (t : FlowTriple (Generators.pullback f P)) (s : E.X.Strata t),
          ∃ r : cornerIndex E B.index t s → cornerIndex D A.index (t.along f) (κ t s),
            Function.Bijective r ∧
            (∀ a, IsPullbackSlot f a.1.1 (r a).1.1 ∧ HEq (r a).2 a.2) ∧
            ∃ h : ∀ I : Finset (cornerIndex E B.index t s), (B.atlas t s).atlas.charts.space I ≃ₜ
                (A.atlas (t.along f) (κ t s)).atlas.charts.space (I.image r),
              IsRestriction (B.atlas t s).atlas.toPre (A.atlas (t.along f) (κ t s)).atlas.toPre r
                (fun x y => HEq x.1 y.1) h ∧
              ∀ I y, ((A.atlas (t.along f) (κ t s)).chartLevel _ (h I y)).1 =
                κ t ((B.atlas t s).chartLevel I y).1) ∧
        (A.SeedIdentificationStatement → B.SeedIdentificationStatement) ∧
        (A.LocalModelStatement → B.LocalModelStatement) ∧
        (A.OrientationDataStatement → B.OrientationDataStatement)

/-! ### `H`-equivariant implicit atlases -/

section Equivariant

variable {H : Type} [Group H]

/-- The factor position `x'` of `(σ,gp,gq)` is the translate by `g` of the position `x`. -/
def IsTranslateSlot (ρ : GeneratorAction Z P H) (g : H) {t : FlowTriple P} (x : CornerSlot t)
    (x' : CornerSlot (ρ.triple g t)) : Prop :=
  x'.pos.m = x.pos.m ∧
    (∀ (k : Fin (x'.pos.m + 1)) (l : Fin (x.pos.m + 1)), k.val = l.val →
      (x'.pos.emb k).val = (x.pos.emb l).val) ∧
    x'.p = ⟨x.p.1, ρ.act x.p.1 g x.p.2⟩ ∧ x'.q = ⟨x.q.1, ρ.act x.q.1 g x.q.2⟩

/-- The decomposition `u'` of `(σ,gp,gq)` is the translate by `g` of the decomposition `u`. -/
def IsTranslateStratum (ρ : GeneratorAction Z P H) (g : H) {t : FlowTriple P}
    (u : FlowFactors t) (u' : FlowFactors (ρ.triple g t)) : Prop :=
  u'.m = u.m ∧ u'.ell = u.ell ∧
    ∀ (i : Fin u.m) (j : Fin u'.m), i.val = j.val → IsTranslateSlot ρ g (u.slot i) (u'.slot j)

/-- **Definition 7.2.4**, `H`-equivariant case: an implicit atlas with its identifications
together with a lift of the action of `H` to the atlas structure: an action on the index sets
`Ā`, hence on `A_{≥ s}`, and compatible actions on the thickenings. Since `H` acts freely on the
generators, the labels of `a` and `ga` may be taken to be equal. -/
structure EquivariantCornerAtlas (E : EquivariantFlowCategoryDiagram Z P H)
    extends CornerAtlas E.toFlowCategoryDiagram where
  identification : CornerIdentification toCornerAtlas
  /-- The action on the index sets `Ā`. -/
  barAct : (g : H) → (t : FlowTriple P) → index t → index (E.gen.triple g t)
  barAct_one : ∀ (t : FlowTriple P) (a : index t), HEq (barAct 1 t a) a
  barAct_mul : ∀ (g h : H) (t : FlowTriple P) (a : index t),
    HEq (barAct (g * h) t a) (barAct g _ (barAct h t a))
  /-- The action on the strata posets is the translation of decompositions. -/
  strataAct_translate : ∀ (g : H) (t : FlowTriple P) (s : E.X.Strata t),
    IsTranslateStratum E.gen g s.1 (E.strataAct g s).1
  /-- The induced action `A(σ,p,q)_{≥ s} → A(σ,gp,gq)_{≥ gs}`. -/
  lift : (g : H) → (t : FlowTriple P) → (s : E.X.Strata t) →
    cornerIndex E.toFlowCategoryDiagram index t s →
      cornerIndex E.toFlowCategoryDiagram index (E.gen.triple g t) (E.strataAct g s)
  lift_spec : ∀ (g : H) (t : FlowTriple P) (s : E.X.Strata t)
      (a : cornerIndex E.toFlowCategoryDiagram index t s),
    IsTranslateSlot E.gen g a.1.1 (lift g t s a).1.1 ∧
      HEq (lift g t s a).2 (barAct g a.1.1.triple a.2)
  /-- The action on the thickenings. -/
  chartAct : (g : H) → (t : FlowTriple P) → (s : E.X.Strata t) →
    (I : Finset (cornerIndex E.toFlowCategoryDiagram index t s)) →
    (atlas t s).atlas.charts.space I ≃ₜ
      (atlas (E.gen.triple g t) (E.strataAct g s)).atlas.charts.space (I.image (lift g t s))
  chartAct_isRestriction : ∀ (g : H) (t : FlowTriple P) (s : E.X.Strata t),
    IsRestriction (atlas t s).atlas.toPre
      (atlas (E.gen.triple g t) (E.strataAct g s)).atlas.toPre (lift g t s)
      (fun x y => y.1 = E.act g t x.1) (chartAct g t s)
  chartAct_level : ∀ (g : H) (t : FlowTriple P) (s : E.X.Strata t)
      (I : Finset (cornerIndex E.toFlowCategoryDiagram index t s)) y,
    ((atlas (E.gen.triple g t) (E.strataAct g s)).chartLevel _ (chartAct g t s I y)).1 =
      E.strataAct g ((atlas t s).chartLevel I y).1
  chartAct_one : ∀ (t : FlowTriple P) (s : E.X.Strata t)
      (I : Finset (cornerIndex E.toFlowCategoryDiagram index t s)) y,
    HEq (chartAct 1 t s I y) y
  chartAct_mul : ∀ (g h : H) (t : FlowTriple P) (s : E.X.Strata t)
      (I : Finset (cornerIndex E.toFlowCategoryDiagram index t s)) y,
    HEq (chartAct (g * h) t s I y) (chartAct g _ _ _ (chartAct h t s I y))
  /-- Equivariance of the identifications (i). -/
  chartAct_restr : ∀ (g : H) (t : FlowTriple P) (s s' : E.X.Strata t) (h : s ≤ s')
      (I : Finset (cornerIndex E.toFlowCategoryDiagram index t s'))
      (y : (atlas t s').atlas.charts.space I)
      (hy : (atlas t s').chartLevel I y ≤ ⟨s, h⟩)
      (hz : (atlas (E.gen.triple g t) (E.strataAct g s')).chartLevel _ (chartAct g t s' I y) ≤
        ⟨E.strataAct g s, E.strataAct_mono g h⟩),
    HEq (chartAct g t s _ (identification.restr t s s' h I ⟨y, hy⟩))
      (identification.restr (E.gen.triple g t) (E.strataAct g s) (E.strataAct g s')
        (E.strataAct_mono g h) _ ⟨chartAct g t s' I y, hz⟩)
  /-- Equivariance of the identifications (ii). -/
  chartAct_face : ∀ (g : H) (T X : FlowTriple P) (d : FaceDatum T X)
      (d' : FaceDatum (E.gen.triple g T) (E.gen.triple g X)), d'.k.val = d.k.val →
    ∀ (s : E.X.Strata X) (I : Finset (cornerIndex E.toFlowCategoryDiagram index X s))
      (y : (atlas X s).atlas.charts.space I),
      HEq (chartAct g T _ _ (identification.face d s I y))
        (identification.face d' _ _ (chartAct g X s I y))
  /-- Equivariance of the identifications (iii). -/
  chartAct_prod : ∀ (g : H) (T A' B : FlowTriple P) (d : ProdDatum T A' B)
      (d' : ProdDatum (E.gen.triple g T) (E.gen.triple g A') (E.gen.triple g B)),
    d'.k.val = d.k.val → HEq d'.q (E.gen.act _ g d.q) →
    ∀ (sA : E.X.Strata A') (sB : E.X.Strata B)
      (I : Finset (cornerIndex E.toFlowCategoryDiagram index A' sA))
      (J : Finset (cornerIndex E.toFlowCategoryDiagram index B sB))
      (y : (atlas A' sA).atlas.charts.space I × (atlas B sB).atlas.charts.space J),
      HEq (chartAct g T _ _ (identification.prod d sA sB I J y))
        (identification.prod d' _ _ _ _ (chartAct g A' sA I y.1, chartAct g B sB J y.2))

end Equivariant

end ImplicitAtlas.Full.FA
end
