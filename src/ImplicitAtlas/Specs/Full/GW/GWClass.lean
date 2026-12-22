import ImplicitAtlas.Specs.CechCohomology
import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.StableMaps
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional

/-!
# GW08A · Definition 9.3.1: Gromov–Witten classes as pushforwards of the virtual class

Pardon, *Implicit atlas with boundary*, §9.3 (pp. 98–100).  For a closed symplectic manifold
`X`, a smooth ω-tame `J`, `g, n ≥ 0` with `2g + n > 2` and `β ∈ H₂(X; ℤ)`, the implicit atlas
of §9.2 (Theorem 9.2.10, via the parameter families of GW07 and the oriented virtual class
functional of VA) gives a virtual class on `M̄^β_{g,n}(X)` of degree (9.2.4).  The tautological
map `τ : M̄^β_{g,n}(X) → M̄_{g,n} × Xⁿ`, `[C, u] ↦ ([C], (u (lᵢ))ᵢ)`, is continuous for the
Gromov topology (Def. 9.1.3); pushing the virtual class forward along `τ` produces the class
`GW^β_{g,n}(X) ∈ H_•(M̄_{g,n} × Xⁿ)` of (9.3.1).  Here a rational homology class is represented
by its linear functional on rational Čech cohomology, as in VA (the virtual class `vfc` and the
pushforward `pushedFunctional`).  This file fixes the data of Def. 9.3.1 relative to one
implicit atlas; the statement that every atlas of §9.2 carries it is `GWClassStatement`.
-/

namespace ImplicitAtlas.Full.GW

open CategoryTheory

noncomputable section

/-- **Definition 9.3.1** (pp. 98–99).  The tautological map on representatives: the stable map
`u : C → X` on the marked curve `(C, l)` representing `st ∈ M̄_{g,n}` is sent to
`(st, (u (l 0), …, u (l (n-1)))) ∈ M̄_{g,n} × Xⁿ`. -/
def tautological {C X D : Type} {n : ℕ} (st : D) (l : Fin n → C) (u : C → X) : D × (Fin n → X) :=
  (st, fun i => u (l i))

/-- The degree (9.2.4) of the Gromov–Witten class: the virtual dimension of `M̄^β_{g,n}(X)` for a
class of first Chern number `c`, in terms of the real dimension of `X`. -/
def gwDegree (g n realDimX : ℕ) (c : ℤ) : ℤ := virtualDimension g n realDimX c

/-- **Definition 9.3.1**: pushforward of the virtual class functional `vfc` along the linear map
`pull` induced on Čech cohomology by the tautological map.  The virtual class lives in the rational
Čech cohomology `CechH F q` of a compact Hausdorff space (the virtual cohomology of an implicit
atlas of virtual dimension `q`, as in VA), and `pushedFunctional` is the functional on `CechH G q`
representing the class `GW^β_{g,n}(X)` of (9.3.1). -/
def pushedFunctional {M Y : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {q : ℤ} (F : KPresheaf M) (G : KPresheaf Y)
    (pull : CechH G q →ₗ[ℚ] CechH F q) (vfc : CechH F q →ₗ[ℚ] ℚ) (η : CechH G q) : ℚ :=
  vfc (pull η)

/-- The class (9.3.1) as a linear functional on the rational Čech cohomology `CechH G q` of the
target: the virtual class `vfc` is carried by a rational vector space `W` (e.g. the virtual Čech
cohomology `HA.compactCechH (VA.orientationComplex O A.boundary) d` of an implicit atlas) and pulled
along `pull : CechH G q →ₗ[ℚ] W`. -/
def gwClass {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {q : ℤ} {W : Type}
    [AddCommGroup W] [Module ℚ W] (G : KPresheaf Y) (pull : CechH G q →ₗ[ℚ] W) (vfc : W →ₗ[ℚ] ℚ) :
    CechH G q →ₗ[ℚ] ℚ :=
  LinearMap.comp vfc pull

theorem gwClass_apply {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {q : ℤ} {W : Type}
    [AddCommGroup W] [Module ℚ W] (G : KPresheaf Y) (pull : CechH G q →ₗ[ℚ] W) (vfc : W →ₗ[ℚ] ℚ)
    (η : CechH G q) : gwClass G pull vfc η = vfc (pull η) := rfl

/-- `pushedFunctional` is the class (9.3.1) computed by `gwClass`. -/
theorem pushedFunctional_eq_gwClass {M Y : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {q : ℤ} (F : KPresheaf M) (G : KPresheaf Y)
    (pull : CechH G q →ₗ[ℚ] CechH F q) (vfc : CechH F q →ₗ[ℚ] ℚ) (η : CechH G q) :
    pushedFunctional (q := q) F G pull vfc η = gwClass G pull vfc η := rfl

section Laws
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {q : ℤ} {W : Type}
  [AddCommGroup W] [Module ℚ W] (G : KPresheaf Y) (pull : CechH G q →ₗ[ℚ] W) (vfc : W →ₗ[ℚ] ℚ)

@[simp] theorem gwClass_add (a b : CechH G q) :
    gwClass G pull vfc (a + b) = gwClass G pull vfc a + gwClass G pull vfc b := map_add _ _ _

@[simp] theorem gwClass_smul (r : ℚ) (a : CechH G q) :
    gwClass G pull vfc (r • a) = r • gwClass G pull vfc a := map_smul _ _ _

@[simp] theorem gwClass_zero : gwClass G pull vfc 0 = 0 := map_zero _

/-- Scaling the virtual class scales the Gromov–Witten class (linearity of `τ₊`). -/
theorem gwClass_smul_vfc (r : ℚ) : gwClass G pull (r • vfc) = r • gwClass G pull vfc :=
  LinearMap.smul_comp _ _ _

/-- Functoriality of the pushforward along a composite of linear maps. -/
theorem gwClass_comp {W' : Type} [AddCommGroup W'] [Module ℚ W'] (pull' : W →ₗ[ℚ] W')
    (vfc' : W' →ₗ[ℚ] ℚ) :
    gwClass G pull (LinearMap.comp vfc' pull') = gwClass G (LinearMap.comp pull' pull) vfc' :=
  LinearMap.comp_assoc _ _ _

/-- The zero functional pushes forward to the zero class. -/
@[simp] theorem gwClass_zero_vfc : gwClass G pull (0 : W →ₗ[ℚ] ℚ) = 0 := by simp [gwClass]

/-- Pushing forward along the zero map gives the zero class. -/
@[simp] theorem gwClass_zero_pull : gwClass G (0 : CechH G q →ₗ[ℚ] W) vfc = 0 := by simp [gwClass]

end Laws

/-- The constant rational K-presheaf on a space `Y`: the complex with `ℚ` in degree zero and
identity restrictions.  Its Čech cohomology `CechH (constKPresheaf Y) q` is the rational Čech
cohomology `Ȟ^q(Y; ℚ)`, the home of the cohomology classes paired with the homology classes
`GW^β_{g,n}(X)` of (9.3.1). -/
def constKPresheaf (Y : Type) [TopologicalSpace Y] : KPresheaf Y where
  obj _ := (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℚ ℚ : ModuleCat.{0} ℚ)
  res _ _ _ := 𝟙 _
  res_id _ := rfl
  res_comp _ _ _ _ _ := by simp

section Moduli
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  {M : ClosedSymplectic E X}

/-- The tautological map on classes: the coarse point of the stabilised domain and the evaluations
of the stable map at the markings (Def. 9.3.1).  `coarse` assigns to a class its image in the
coarse curve space `Dm` (e.g. `M̄_{g,n}`), reached through `pt : StableMarked g n → Dm`. -/
def tautologicalMap {J : TameJ M} {β : H₂ X} {g n : ℕ} {Dm : Type}
    (coarse : StableMapSpace J β g n → Dm) (x : StableMapSpace J β g n) : Dm × (Fin n → X) :=
  (coarse x, fun i => stableEvaluation i x)

/-- On a representative `(C, l, u)` the tautological map is `tautological [C] l u`. -/
theorem tautologicalMap_classOf {J : TameJ M} {β : H₂ X} {g n : ℕ} {Dm : Type}
    (coarse : StableMapSpace J β g n → Dm) (a : StableMap J β g n) :
    tautologicalMap coarse a.classOf = tautological (coarse a.classOf) a.domain.mark a.u := rfl

/-- **Definition 9.3.1** (tautological map).  For the Gromov topology `t` (Def. 9.1.3) on
`M̄^β_{g,n}(X)` there is a map `coarse` to the coarse curve space `Dm` of `M̄_{g,n}` which on a
class is the stabilisation of its domain followed by `pt`, and the tautological map
`x ↦ (coarse x, (uₓ (lᵢ))ᵢ)` is continuous. -/
def TautologicalMapStatement (J : TameJ M) (β : H₂ X) (g n : ℕ)
    (t : TopologicalSpace (StableMapSpace J β g n)) (Dm : Type) [TopologicalSpace Dm]
    (pt : DM.StableMarked g n → Dm) : Prop :=
  ∃ coarse : StableMapSpace J β g n → Dm,
    (∀ a : StableMap J β g n, ∃ s : DM.Stabilization (g := g) (n := n) (r := 0) a.domain,
      coarse a.classOf = pt s.target) ∧
    @Continuous _ _ t _ (tautologicalMap coarse)

set_option maxHeartbeats 2000000 in
/-- **Definition 9.3.1** for one implicit atlas `A` of virtual dimension `d`: an orientation system
compatible with `A` (Prop. 9.2.6), the virtual class `v` of the atlas
(Theorem 9.2.10 through VA), and the constant rational presheaf `G` of the target `Y` of the
tautological map, whose Čech cohomology `CechH G d` is `Ȟ^d(Y; ℚ)`. -/
structure GWClassData {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type}
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] where
  /-- The unit labels of `A` over `ℚ`. -/
  hO : GA.UnitsAt A.lab ℚ
  /-- A rational orientation system (Prop. 9.2.6). -/
  O : GA.OrientationSystem X ℚ
  /-- Chart identifications compatible with the orientation (Theorem 9.2.9). -/
  e : GA.ChartIdentification A ℚ O
  he : GA.CompatibleIdentification A ℚ O e
  /-- The orientation exists (Prop. 9.2.6). -/
  orient : GA.IsOrientation A ℚ O
  /-- The virtual class of the atlas (Theorem 9.2.10, VA). -/
  v : HA.compactCechH (VA.orientationComplex O A.boundary) d →ₗ[ℚ] ℚ
  vfc : VA.IsVFCWith A ℚ hO O e v
  /-- The constant rational presheaf of the target `Y = M̄_{g,n} × Xⁿ`. -/
  G : KPresheaf Y
  hG : G = constKPresheaf Y
  /-- The pullback on rational Čech cohomology induced by the tautological map (Appendix A.5.4):
  the linear map through which the virtual class is pushed forward to a class on `Y`. -/
  pull : CechH G d →ₗ[ℚ] HA.compactCechH (VA.orientationComplex O A.boundary) d

/-- `GWClassData` for the implicit atlas `gwAtlas` assembled from a family of thickening data (GW07),
with the instances on the chart space supplied locally. -/
def GWClassDataAt (atlas : ThickeningAtlas) (J : TameJ M) (β : H₂ X) (g n : ℕ)
    (c : ℤ) {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
    {τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)}
    (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I)) (h : ChartLaws data β hs τ)
    (hst : ForgetStableStatement data β) (hb : ForgetBijection hst) (hf : FootLaws data β hs h hst hb)
    (hA : AtlasLaws data β hs h (gwFootprints data β hs h hst hb hf) (gwDegree g n (Module.finrank ℝ E) c))
    (hcompact : @CompactSpace _ (chartTop data β hs τ ∅)) (hc : Covering data β hst)
    (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] : Type 1 :=
  letI := (chartTop data β hs τ ∅ : TopologicalSpace (ChartSpace data β hs ∅))
  letI := hcompact
  letI := h.t2 ∅
  GWClassData (gwAtlas data β hs h hst hb hf _ hA hc hcompact) Y

/-- **Definition 9.3.1** for the implicit atlases of §9.2: for every family of thickening data whose
assembled implicit atlas is defined by the hypotheses of GW07's `AtlasAxioms` (the virtual dimension
is the degree (9.2.4)), the atlas carries the data of Def. 9.3.1 — the orientation data of Prop.
9.2.6, the virtual class of Thm. 9.2.10 and the pullback along the tautological map — and the
tautological map is defined and continuous for the Gromov topology `t`.  The Gromov–Witten class of
(9.3.1) is `gwClass φ.G φ.pull φ.v : CechH φ.G (gwDegree …) →ₗ[ℚ] ℚ`, the pushforward of the virtual
class to a rational homology class of `M̄_{g,n} × Xⁿ` of degree (9.2.4). -/
def GWClassStatement (atlas : ThickeningAtlas) (J : TameJ M) (β : H₂ X) (g n : ℕ) (D : GraphMetrics X)
    (c : ℤ) (Dm : Type) [TopologicalSpace Dm] [CompactSpace Dm] [T2Space Dm] [CompactSpace X] [T2Space X]
    (pt : DM.StableMarked g n → Dm) (t : TopologicalSpace (StableMapSpace J β g n)) : Prop :=
  ∀ (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J),
    ∀ τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I),
      (∀ I, Vertical.TopologyFor D (τ I)) →
    Vertical.RegularityPackage data β D →
    ∀ (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I)) (h : ChartLaws data β hs τ)
      (hst : ForgetStableStatement data β) (hb : ForgetBijection hst)
      (hf : FootLaws data β hs h hst hb)
      (hA : AtlasLaws data β hs h (gwFootprints data β hs h hst hb hf)
        (gwDegree g n (Module.finrank ℝ E) c))
      (hcompact : @CompactSpace _ (chartTop data β hs τ ∅)) (hc : Covering data β hst),
      ∃ φ : GWClassDataAt atlas J β g n c data (τ := τ) hs h hst hb hf hA hcompact hc
          (Dm × (Fin n → X)),
        TautologicalMapStatement J β g n t Dm pt

end Moduli

end

end ImplicitAtlas.Full.GW
