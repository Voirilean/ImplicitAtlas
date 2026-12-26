import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowAtlas
import ImplicitAtlas.Specs.Full.FA.BoundaryLifting

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.5,
Definition 7.5.3 (i)–(ii) (pp. 62–63): the first two pieces of data of an `n`-simplex of the
resolution `Z̃• → Z•`, namely a map `f : Δⁿ → Z•` and an `H`-invariant subatlas `B ⊆ f*A` with
each `B̄(σ,p,q)` finite.  Card FA06-A2a (SPEC): definitions only.

The structure carries the pulled-back triple `(f*X, f*A, f*ω)` over `Δⁿ` as data.  The
underlying F-module of `f*X` is the canonical pullback (`pullback_fmodule`), and
`pullback_pinned` asks that strata, corner atlas, charts, orientations and the `H`-action be
identified with those of `(X, A, ω)` at `(fσ,p,q)` (Rem. 7.5.4); see
`PullbackIdentification`.  Items (iii)–(vi) of Definition 7.5.3 are added by the next card.
-/

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.FA

variable {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]

/-! ### Transport of the orientation lines along an identification of charts -/

/-- The map of obstruction lines `o_E` induced by a map of obstruction spaces which keeps the
origin's complement. -/
def obsLineMap {ι κ : Type} {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ} {I : Finset ι}
    {J : Finset κ} (φ : C(GA.E L I, GA.E M J)) (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hd : GA.dimE L I = GA.dimE M J) : GA.ObsLine L I ℤ ⟶ GA.ObsLine M J ℤ :=
  HomologicalComplex.homologyMap
      (HA.pairMap ℤ ({0}ᶜ : Set (GA.E L I)) ({0}ᶜ : Set (GA.E M J)) φ hφ) (GA.dimE L I) ≫
    eqToHom (by unfold GA.ObsLine; rw [hd])

section ChartLines

variable {X X' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  (𝔄 : GA.Atlas X ι d) (𝔅 : GA.Atlas X' κ d') {I : Finset ι} {J : Finset κ}
  {y : 𝔄.Regular I} {y' : 𝔅.Regular J}

/-- The map of chart orientation lines at interior regular points induced by a map of regular
loci. -/
def interiorLineMap (χ : C(𝔄.Regular I, 𝔅.Regular J)) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
    (hb : y.val ∉ 𝔄.charts.bd I) (hb' : y'.val ∉ 𝔅.charts.bd J)
    (hn : GA.regDim 𝔄 I = GA.regDim 𝔅 J) : GA.chartLine 𝔄 I y ℤ ⟶ GA.chartLine 𝔅 J y' ℤ :=
  eqToHom (GA.chartLine_of_not_bd 𝔄 I y hb ℤ) ≫
    HomologicalComplex.homologyMap
      (HA.pairMap ℤ ({y}ᶜ : Set (𝔄.Regular I)) ({y'}ᶜ : Set (𝔅.Regular J)) χ hχ)
      (GA.regDim 𝔄 I) ≫
    eqToHom (show (HA.singularPair ℤ ({y'}ᶜ : Set (𝔅.Regular J))).homology (GA.regDim 𝔄 I) =
      GA.interiorLine 𝔅 J y' ℤ by unfold GA.interiorLine; rw [hn]) ≫
    eqToHom (GA.chartLine_of_not_bd 𝔅 J y' hb' ℤ).symm

/-- The map of chart orientation lines at boundary regular points induced by a map of the
boundaries of the regular loci. -/
def boundaryLineMap (χ : C(GA.BoundaryRegular 𝔄 I, GA.BoundaryRegular 𝔅 J))
    (hb : y.val ∈ 𝔄.charts.bd I) (hb' : y'.val ∈ 𝔅.charts.bd J)
    (hχ : Set.MapsTo χ {(⟨y, hb⟩ : GA.BoundaryRegular 𝔄 I)}ᶜ
      {(⟨y', hb'⟩ : GA.BoundaryRegular 𝔅 J)}ᶜ)
    (hn : GA.regDim 𝔄 I = GA.regDim 𝔅 J) : GA.chartLine 𝔄 I y ℤ ⟶ GA.chartLine 𝔅 J y' ℤ :=
  eqToHom (GA.chartLine_of_bd 𝔄 I y hb ℤ) ≫
    HomologicalComplex.homologyMap
      (HA.pairMap ℤ ({(⟨y, hb⟩ : GA.BoundaryRegular 𝔄 I)}ᶜ : Set (GA.BoundaryRegular 𝔄 I))
        ({(⟨y', hb'⟩ : GA.BoundaryRegular 𝔅 J)}ᶜ : Set (GA.BoundaryRegular 𝔅 J)) χ hχ)
      (GA.regDim 𝔄 I - 1) ≫
    eqToHom (show (HA.singularPair ℤ ({(⟨y', hb'⟩ : GA.BoundaryRegular 𝔅 J)}ᶜ :
        Set (GA.BoundaryRegular 𝔅 J))).homology (GA.regDim 𝔄 I - 1) =
      GA.boundaryLine 𝔅 J y' hb' ℤ by unfold GA.boundaryLine; rw [hn]) ≫
    eqToHom (GA.chartLine_of_bd 𝔅 J y' hb' ℤ).symm

end ChartLines

/-! ### Rem. 7.5.4: the pulled-back triple -/

/-- **Rem. 7.5.4 / Def. 7.2.4, 7.2.6 (pullback).**  An identification of the triple
`(F, B, c)` over `Y` with the pullback of `(E, A, ω)` along `f : Y → Z`: an isomorphism of strata
posets, a bijection of the index sets, homeomorphisms of all thickenings, compatibility with the
`H`-actions, and isomorphisms of the orientation sheaves which are compatible with the
identifications of both sides with the chart lines and carry `c.ω` to `ω`. -/
structure PullbackIdentification {E : EquivariantFlowCategoryDiagram Z P H}
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)
    {F : EquivariantFlowCategoryDiagram Y (Generators.pullback f P) H}
    (B : EquivariantCornerAtlas F) (c : CornerAtlas.EquivariantCoherentOrientation F B) where
  /-- The strata of `(σ,p,q)` are those of `(fσ,p,q)`. -/
  κ : ∀ t : FlowTriple (Generators.pullback f P), F.X.Strata t ≃o E.X.Strata (t.along f)
  κ_stratum : ∀ (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t),
    IsPullbackStratum f s.1 (κ t s).1
  κ_level : ∀ (t : FlowTriple (Generators.pullback f P)) (x : F.X.obj t) (x' : E.X.obj (t.along f)),
    HEq x x' → (E.stratification (t.along f)).level x' = κ t ((F.stratification t).level x)
  /-- The closed strata are identified. -/
  e : ∀ (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t),
    CornerSpace F.toFlowCategoryDiagram t s ≃ₜ
      CornerSpace E.toFlowCategoryDiagram (t.along f) (κ t s)
  e_point : ∀ (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t)
    (x : CornerSpace F.toFlowCategoryDiagram t s), HEq x.val (e t s x).val
  index_eq : ∀ t : FlowTriple (Generators.pullback f P), B.index t = A.index (t.along f)
  r : ∀ (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t),
    cornerIndex F.toFlowCategoryDiagram B.index t s →
      cornerIndex E.toFlowCategoryDiagram A.index (t.along f) (κ t s)
  r_bijective : ∀ (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t),
    Function.Bijective (r t s)
  r_spec : ∀ (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t)
    (a : cornerIndex F.toFlowCategoryDiagram B.index t s),
    IsPullbackSlot f a.1.1 (r t s a).1.1 ∧ HEq (r t s a).2 a.2
  /-- The thickenings are identified. -/
  h : ∀ (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram B.index t s)),
    (B.atlas t s).atlas.charts.space I ≃ₜ
      (A.atlas (t.along f) (κ t s)).atlas.charts.space (I.image (r t s))
  h_restriction : ∀ (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t),
    IsRestriction (B.atlas t s).atlas.toPre (A.atlas (t.along f) (κ t s)).atlas.toPre (r t s)
      (fun x y => HEq x.1 y.1) (h t s)
  h_level : ∀ (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram B.index t s))
    (y : (B.atlas t s).atlas.charts.space I),
    ((A.atlas (t.along f) (κ t s)).chartLevel _ (h t s I y)).1 =
      κ t ((B.atlas t s).chartLevel I y).1
  gen_act : ∀ (z : Y.cell 0) (g : H) (p : (Generators.pullback f P).gen z),
    F.gen.act z g p = E.gen.act (f.app z) g p
  gen_gr : F.gen.gr = E.gen.gr
  gen_a : F.gen.a = E.gen.a
  act_eq : ∀ (g : H) (t : FlowTriple (Generators.pullback f P)) (x : F.X.obj t)
    (x' : E.X.obj (t.along f)), HEq x x' → HEq (F.act g t x) (E.act g (t.along f) x')
  strataAct_eq : ∀ (g : H) (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t),
    HEq (κ _ (F.strataAct g s)) (E.strataAct g (κ t s))
  barAct_eq : ∀ (g : H) (t : FlowTriple (Generators.pullback f P)) (a : B.index t)
    (a' : A.index (t.along f)), HEq a a' →
    HEq (B.barAct g t a) (A.barAct g (t.along f) a')
  chartAct_eq : ∀ (g : H) (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram B.index t s))
    (y : (B.atlas t s).atlas.charts.space I),
    HEq (h _ (F.strataAct g s) _ (B.chartAct g t s I y))
      (A.chartAct g (t.along f) (κ t s) (I.image (r t s)) (h t s I y))
  /-- The orientation sheaves are identified. -/
  θ : ∀ (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t)
    (x : CornerSpace F.toFlowCategoryDiagram t s),
    ↥((c.O t s).fiber x) ≃ₗ[ℤ] ↥((ω.O (t.along f) (κ t s)).fiber (e t s x))
  /-- `f*ω` is carried to `ω`. -/
  θ_ω : ∀ (t : FlowTriple (Generators.pullback f P)) (hF : F.X.Supp t)
    (hE : E.X.Supp (t.along f))
    (x : CornerSpace F.toFlowCategoryDiagram t (FModule.Strata.top F.X t hF))
    (x' : CornerSpace E.toFlowCategoryDiagram (t.along f)
      (FModule.Strata.top E.X (t.along f) hE)),
    HEq x.val x'.val → HEq (θ t _ x (c.ω t hF x)) (ω.ω (t.along f) hE x')
  θ_act : ∀ (g : H) (t : FlowTriple (Generators.pullback f P)) (hF : F.X.Supp t)
    (hE : E.X.Supp (t.along f))
    (x : CornerSpace F.toFlowCategoryDiagram t (FModule.Strata.top F.X t hF))
    (x' : CornerSpace E.toFlowCategoryDiagram (t.along f)
      (FModule.Strata.top E.X (t.along f) hE))
    (v : ↥((c.O t (FModule.Strata.top F.X t hF)).fiber x))
    (v' : ↥((ω.O (t.along f) (FModule.Strata.top E.X (t.along f) hE)).fiber x'))
    (z : CornerSpace F.toFlowCategoryDiagram (F.gen.triple g t)
      (FModule.Strata.top F.X _ (F.suppAct g t hF)))
    (w : ↥((c.O (F.gen.triple g t) (FModule.Strata.top F.X _ (F.suppAct g t hF))).fiber z)),
    HEq x.val x'.val → HEq (θ t _ x v) v' → z.val = F.act g t x.val →
      HEq w (c.θ g t hF x v) → HEq (θ _ _ z w) (ω.θ g (t.along f) hE x' v')
  /-- The two identifications with the chart lines agree at interior regular points. -/
  θ_interior : ∀ (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram B.index t s))
    (x : CornerSpace F.toFlowCategoryDiagram t s) (y : (B.atlas t s).atlas.Regular I)
    (hf : GA.Foot (B.atlas t s).atlas.transitions ∅ I y.val ((B.atlas t s).atlas.base x))
    (y' : (A.atlas (t.along f) (κ t s)).atlas.Regular (I.image (r t s)))
    (hf' : GA.Foot (A.atlas (t.along f) (κ t s)).atlas.transitions ∅ (I.image (r t s)) y'.val
      ((A.atlas (t.along f) (κ t s)).atlas.base (e t s x)))
    (_ : y'.val = h t s I y.val)
    (hb : y.val ∉ (B.atlas t s).atlas.charts.bd I)
    (hb' : y'.val ∉ (A.atlas (t.along f) (κ t s)).atlas.charts.bd (I.image (r t s)))
    (φ : C(GA.E (B.atlas t s).atlas.lab I,
      GA.E (A.atlas (t.along f) (κ t s)).atlas.lab (I.image (r t s))))
    (_ : ∀ w (a : ↥I), HEq (φ w ⟨r t s a.1, Finset.mem_image_of_mem _ a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (χ : C((B.atlas t s).atlas.Regular I,
      (A.atlas (t.along f) (κ t s)).atlas.Regular (I.image (r t s))))
    (_ : ∀ z, (χ z).val = h t s I z.val) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
    (hd : GA.dimE (B.atlas t s).atlas.lab I =
      GA.dimE (A.atlas (t.along f) (κ t s)).atlas.lab (I.image (r t s)))
    (hn : GA.regDim (B.atlas t s).atlas I =
      GA.regDim (A.atlas (t.along f) (κ t s)).atlas (I.image (r t s)))
    (v : ↥((c.O t s).fiber x)) (ℓ : GA.ObsLine (B.atlas t s).atlas.lab I ℤ),
    (ω.isOrientation (t.along f) (κ t s) (I.image (r t s)) (e t s x) y' hf' (θ t s x v))
        ((obsLineMap φ hφ hd).hom ℓ) =
      (interiorLineMap _ _ χ hχ hb hb' hn).hom
        ((c.isOrientation t s I x y hf v) ℓ)
  /-- The two identifications with the chart lines agree at boundary regular points. -/
  θ_boundary : ∀ (t : FlowTriple (Generators.pullback f P)) (s : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram B.index t s))
    (x : CornerSpace F.toFlowCategoryDiagram t s) (y : (B.atlas t s).atlas.Regular I)
    (hf : GA.Foot (B.atlas t s).atlas.transitions ∅ I y.val ((B.atlas t s).atlas.base x))
    (y' : (A.atlas (t.along f) (κ t s)).atlas.Regular (I.image (r t s)))
    (hf' : GA.Foot (A.atlas (t.along f) (κ t s)).atlas.transitions ∅ (I.image (r t s)) y'.val
      ((A.atlas (t.along f) (κ t s)).atlas.base (e t s x)))
    (_ : y'.val = h t s I y.val)
    (hb : y.val ∈ (B.atlas t s).atlas.charts.bd I)
    (hb' : y'.val ∈ (A.atlas (t.along f) (κ t s)).atlas.charts.bd (I.image (r t s)))
    (φ : C(GA.E (B.atlas t s).atlas.lab I,
      GA.E (A.atlas (t.along f) (κ t s)).atlas.lab (I.image (r t s))))
    (_ : ∀ w (a : ↥I), HEq (φ w ⟨r t s a.1, Finset.mem_image_of_mem _ a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (χ : C(GA.BoundaryRegular (B.atlas t s).atlas I,
      GA.BoundaryRegular (A.atlas (t.along f) (κ t s)).atlas (I.image (r t s))))
    (_ : ∀ z, (χ z).val.val = h t s I z.val.val)
    (hχ : Set.MapsTo χ {(⟨y, hb⟩ : GA.BoundaryRegular (B.atlas t s).atlas I)}ᶜ
      {(⟨y', hb'⟩ : GA.BoundaryRegular (A.atlas (t.along f) (κ t s)).atlas (I.image (r t s)))}ᶜ)
    (hd : GA.dimE (B.atlas t s).atlas.lab I =
      GA.dimE (A.atlas (t.along f) (κ t s)).atlas.lab (I.image (r t s)))
    (hn : GA.regDim (B.atlas t s).atlas I =
      GA.regDim (A.atlas (t.along f) (κ t s)).atlas (I.image (r t s)))
    (v : ↥((c.O t s).fiber x)) (ℓ : GA.ObsLine (B.atlas t s).atlas.lab I ℤ),
    (ω.isOrientation (t.along f) (κ t s) (I.image (r t s)) (e t s x) y' hf' (θ t s x v))
        ((obsLineMap φ hφ hd).hom ℓ) =
      (boundaryLineMap _ _ χ hb hb' hχ hn).hom
        ((c.isOrientation t s I x y hf v) ℓ)

/-- Definition 7.5.3 (i)–(ii): the map `f : Δⁿ → Z•`, a pulled-back triple `(f*X, f*A, f*ω)` over
`Δⁿ`, and an `H`-invariant subatlas `B ⊆ f*A` with each `B̄(σ,p,q)` finite. -/
structure ResolutionAtlasData (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A) (n : ℕ) where
  /-- (i) the map `f : Δⁿ → Z•`. -/
  toSemiMap : SemiMap (SemiBase.stdSimplex n) Z
  /-- `f*X`: an `H`-equivariant flow category diagram over `Δⁿ`. -/
  pullbackDiagram : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex n)
    (Generators.pullback toSemiMap.toHom P) H
  /-- `f*A`: an `H`-equivariant implicit atlas on `f*X`. -/
  pullbackAtlas : EquivariantCornerAtlas pullbackDiagram
  /-- `f*ω`: `H`-equivariant coherent orientations for `f*A`. -/
  pullbackOrientation : CornerAtlas.EquivariantCoherentOrientation pullbackDiagram pullbackAtlas
  /-- The underlying F-module of `f*X` is the pullback of that of `X`. -/
  pullback_fmodule : pullbackDiagram.toFlowCategoryDiagram.X =
    E.toFlowCategoryDiagram.X.pullback toSemiMap.toHom
  /-- (ii) the index sets `B̄(σ,p,q) ⊆ Ā(f(σ),p,q)`. -/
  B : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P), Set (pullbackAtlas.index t)
  /-- (ii) each `B̄(σ,p,q)` is finite. -/
  B_finite : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P), (B t).Finite
  /-- (ii) `B` is `H`-invariant. -/
  B_invariant : ∀ (g : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    pullbackAtlas.barAct g t '' B t = B (pullbackDiagram.gen.triple g t)
  /-- Rem. 7.5.4: `(f*X, f*A, f*ω)` is identified with the pullback of `(X, A, ω)`. -/
  pullback_pinned : Nonempty (PullbackIdentification A ω toSemiMap.toHom pullbackAtlas
    pullbackOrientation)

end ImplicitAtlas.Full.FA
end
