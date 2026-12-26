import ImplicitAtlas.Impl.Full.SA.DerivedVirtualClass.Comparison
import ImplicitAtlas.Specs.Full.SA.RelativeSteenrodCone
import ImplicitAtlas.Specs.Full.DR.RelativePairing
import ImplicitAtlas.Specs.Full.DR.DerivedHom
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional

/-!
# Derived duality and the relative Steenrod virtual class

Pardon, arXiv:1309.2370v6, Lemma A.9.12 (pp. 133–135, (A.9.11)–(A.9.17)) and Definition 5.4.2
(pp. 45–46, (5.4.1)–(5.4.2)).

The complexes (A.9.13)–(A.9.17), the comparison maps `α`, `β`, `γ` and the restriction along
closed inclusions are constructed in `Impl`.  Everything asserted about them — quasi-isomorphisms,
K-projectivity, the duality `C_•(X; Hom(F,M)) ≅ Hom(A917, M)`, its compatibility with closed
pairs, the existence of the virtual class and the lifts of §5.2 — is a `Prop` here; none of it is
assumed anywhere.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum TensorProduct

noncomputable section
namespace ImplicitAtlas.Full.SA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-- (5.4.1): `u` is a cocycle representative of the functional `φ` on degree `d` cohomology. -/
def RepresentsDualClass (C : CochainComplex (ModuleCat.{0} R) ℤ) (d : ℤ)
    (u : C.X d →ₗ[R] R) (φ : C.homology d →ₗ[R] R) : Prop :=
  (∀ b : C.X (d-1), u (C.d (d-1) d b) = 0) ∧
    ∀ z : C.cycles d, φ (C.homologyπ d z) = u (C.iCycles d z)

/-! ## The dual coefficient system `Hom(F, M)` -/

section Dual
variable {X : Type} [TopologicalSpace X] (F : HA.CompactModule R X) (M : ModuleCat.{0} R)

/-- The germ identification of the stalk of `Hom(F,M)` with the dual of the stalk: it evaluates
germs of local homomorphisms on germs of sections. -/
def IsStalkEvaluation (x : X)
    (e : HA.compactStalk (DR.localDual F M) x ≃ₗ[R] (HA.compactStalk F x →ₗ[R] M)) : Prop :=
  ∀ (U : Opens X) (h : (DR.pointK x).1 ⊆ U.1)
    (φ : (DR.dualOpenM F M).obj U) (s : (HA.alphaToOpen F).obj U),
    HA.aroundι (HA.constantOpen M) U (DR.pointK x) h
      ((HA.toConstantOpen M).app (op U)
        (e (HA.aroundι (DR.dualOpenM F M) U (DR.pointK x) h φ)
          (HA.insideπ F U (DR.pointK x) h s))) =
    HA.aroundι (HA.constantOpen M) U (DR.pointK x) h
      (HA.evalHomSections (HA.alphaToOpen F) (HA.constantOpen M) U φ s)

/-- A dual germ coordinate, read on the germs of `F`. -/
def germPair (B : AdaptedPartition R X)
    (θ : B.coeff.presheaf.diagram ≅ (DR.dualOpenM F M).diagram)
    (e : ∀ x : X, HA.compactStalk (DR.localDual F M) x ≃ₗ[R] (HA.compactStalk F x →ₗ[R] M))
    (b : ↥B.base.parts) (x : X) (hx : x ∈ closure b.val) :
    ↥(B.model b) →ₗ[R] (HA.compactStalk F x →ₗ[R] M) :=
  (e x).toLinearMap ∘ₗ (HA.aroundStalkMap θ.hom {x}).hom ∘ₗ ((B.chart b).coord x hx).inv.hom

/-- Def. A.9.11 applied to `Hom(F,M)`: a descent datum for the dual sheaf whose local models are
the duals of frames of `F` on the same closed pieces. -/
structure DualSetup where
  B : AdaptedPartition R X
  θ : B.coeff.presheaf.diagram ≅ (DR.dualOpenM F M).diagram
  ev : ∀ x : X, HA.compactStalk (DR.localDual F M) x ≃ₗ[R] (HA.compactStalk F x →ₗ[R] M)
  evaluates : ∀ x, IsStalkEvaluation F M x (ev x)
  frames : DR.Frames F B.base
  descends : frames.descends
  adapted : ∀ (b : ↥B.base.parts) (x y : X) (hx : x ∈ closure b.val) (hy : y ∈ closure b.val)
    (m : ↥(B.model b)) (w : Fin (frames b).rank → R),
    germPair F M B θ ev b x hx m (((frames b).fiber x hx).symm w) =
      germPair F M B θ ev b y hy m (((frames b).fiber y hy).symm w)

/-- Existence of the frames and of the descent datum (compare A.9.11). To be proved. -/
def DualSetupExistsStatement [CompactSpace X] [T2Space X] : Prop :=
  DR.finiteLocalSheaf F → Nonempty (DualSetup F M)

end Dual

/-! ## The duality on generators -/

section Generator
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- The simplex of the partition nerve spanned by a set of nonempty pieces. -/
def nerveFace (P : Pieces X) {p : ℕ}
    (S : {S : Finset (PieceLabel P) // S.card = p + 1}) (x : X) (hx : x ∈ (pieceFace P S.val).1) :
    nerveFaces P p :=
  letI := nerveOrder P
  ⟨S.val.image PieceLabel.vertex, by
    refine ⟨(Finset.card_image_of_injective _ PieceLabel.vertex_injective).trans S.property,
      x, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_pieceFace P S.val x).mp hx w hw⟩

/-- The point of the face lies on the first vertex, where the coefficient lives. -/
theorem mem_nerveFace_min (P : Pieces X) {p : ℕ}
    (S : {S : Finset (PieceLabel P) // S.card = p + 1}) (x : X) (hx : x ∈ (pieceFace P S.val).1) :
    x ∈ closure (transportMin (nerveFace P S x hx)).val := by
  letI := nerveOrder P
  obtain ⟨w, hw, e⟩ := Finset.mem_image.mp (transportMin_mem (nerveFace P S x hx))
  rw [← e]
  exact (mem_pieceFace P S.val x).mp hx w hw

/-- The degree `-p` term of the transport complex is the group of `p`-chains. -/
def transportCoef {P : Pieces X} (F : NerveTransport R P) : (p : ℕ) →
    ↥((transportComplex R F).X (-(p : ℤ))) →ₗ[R] transportGroup R F p
  | 0 => LinearMap.id
  | _ + 1 => LinearMap.id

/-- Evaluation of the degree zero term of `M[0]`. -/
def readZero (M : ModuleCat.{0} R) (n : ℤ) : ↥((DR.coefficientZero M).X (-n + n)) →ₗ[R] M :=
  ((HomologicalComplex.XIsoOfEq (DR.coefficientZero M) (neg_add_cancel n)).hom ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom).hom

/-- The sign of the duality in chain degree `-n`. -/
def chainSign (n : ℤ) : ℤˣ := (-1 : ℤˣ) ^ (n * (n + 1) / 2)

variable {F : HA.CompactModule R X} (B : AdaptedPartition R X) (a : DR.Frames F B.base)

/-- The generator of (A.9.17) given by a chain of refinements, a face of its first term and a
section on that face which is constant in the frames. -/
def gen917 (q p : ℕ) (n : ℤ) (h : (p : ℤ) = q - n) (σ : Fin (q + 1) →o B.Refines)
    (S : {S : Finset (PieceLabel (σ 0).val) // S.card = p + 1})
    (z : ↥(a.sections (pieceFace (σ 0).val S.val))) : ↥((complex917 B a).X (-n)) :=
  Hocolim.tinj (frameSystem B a) (-n) q
    (Hocolim.inj (frameSystem B a) q (-n + q) σ
      (DirectSum.lof R ℕ
        (fun k : ℕ => (faceSys (RigidCech.singleK a.Fpre) (pieceFace (σ 0).val)
          (pieceFace_mono (σ 0).val)).Column k (-n + q - k)) p
        (Pi.single S
          ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
            (a.Fpre.obj (pieceFace (σ 0).val S.val)) (-n + q - p) (by omega)).inv z) :
          (T : {T : Finset (PieceLabel (σ 0).val) // T.card = p + 1}) →
            ↥(((RigidCech.singleK a.Fpre).obj (pieceFace (σ 0).val T.val)).X (-n + q - p)))))

end Generator

section Chain
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {F : HA.CompactModule R X} {M : ModuleCat.{0} R} (S : DualSetup F M)

/-- `Φ` is the duality: on a generator of (A.9.17) it evaluates the dual germ of the coefficient
of the chain on the constant section, at any point of the face, up to the Koszul sign. -/
def IsChainDuality
    (Φ : localSteenrod R S.B ⟶ DR.derivedDual (complex917 S.B S.frames) M) : Prop :=
  ∀ (n : ℤ) (x : (localSteenrod R S.B).X n) (q : ℕ) (σ : Fin (q + 1) →o S.B.Refines)
    (p : ℕ) (h : (p : ℤ) = q - n)
    (S' : {T : Finset (PieceLabel (σ 0).val) // T.card = p + 1})
    (y : X) (hy : y ∈ (pieceFace (σ 0).val S'.val).1)
    (z : ↥(S.frames.sections (pieceFace (σ 0).val S'.val))),
    let T := nerveFace (σ 0).val S' y hy
    readZero M n
        ((show DR.HomFamily (complex917 S.B S.frames) (DR.coefficientZero M) n from Φ.f n x)
          (-n) (gen917 S.B S.frames q p n h σ S' z)) =
      ((chainSign n : ℤˣ) : ℤ) •
        germPair F M S.B S.θ S.ev (S.B.key (σ 0) (transportMin T)) y
          (S.B.incl (σ 0) (transportMin T) (mem_nerveFace_min (σ 0).val S' y hy))
          (transportCoef ((S.B.transport (σ 0))) p
            (((localNerveSystem R S.B).obj (σ 0)).XIsoOfEq
              (show n - (q : ℤ) = -(p : ℤ) by omega) |>.hom
                ((limitCoordinates (localNerveSystem R S.B) n x) q σ)) T)
          (DR.sectionValue F _ y hy z.val)

end Chain

/-! ## Lemma A.9.12: the derived duality -/

section Lemma
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : HA.CompactModule R X} {M : ModuleCat.{0} R} (S : DualSetup F M)

/-- A lift of `γ` through `β`; composed with `α` it compares (A.9.17) with compact Čech
cochains. -/
def IsResolution (lam : complex917 S.B S.frames ⟶ thickColim (RigidCech.singleK F)) : Prop :=
  DR.Homotopic (lam ≫ beta (RigidCech.singleK F)) (gamma S.B S.frames)

/-- Lemma A.9.12 for one descent datum: the comparisons of (A.9.12)–(A.9.17) are
quasi-isomorphisms, (A.9.17) is a K-projective resolution of `Č•(X;F)`, and the Steenrod chains
with coefficients in `Hom(F,M)` are `Hom(A917, M)` by exactly one map with the generator formula.
To be proved. -/
def LemmaA912Statement : Prop :=
  DR.finiteLocalSheaf F →
    HA.isQuasiIso (alpha (RigidCech.singleK F)) ∧
    HA.isQuasiIso (beta (RigidCech.singleK F)) ∧
    HA.isQuasiIso (gamma S.B S.frames) ∧
    DR.isKProjective (complex917 S.B S.frames) ∧
    (∃ lam, IsResolution S lam) ∧
    (∀ lam lam', IsResolution S lam → IsResolution S lam' → DR.Homotopic lam lam') ∧
    (∀ lam, IsResolution S lam → HA.isQuasiIso (lam ≫ alpha (RigidCech.singleK F))) ∧
    ∃ Θ : localSteenrod R S.B ≅ DR.derivedDual (complex917 S.B S.frames) M,
      IsChainDuality S Θ.hom ∧ ∀ Φ, IsChainDuality S Φ → Φ = Θ.hom

end Lemma

/-! ## Closed pairs and the compatibility with exact triangles -/

section Pair
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : HA.CompactModule R X} {M : ModuleCat.{0} R}
  (p : DR.ClosedPair F) [CompactSpace ↥p.Y] (S : DualSetup F M)

/-- Data over the closed subspace and the pushforward of Def. A.9.11 along the inclusion.
`dual` says that the fibre maps are dual to the restriction of germs, and `restricts` that
sections constant in the frames on `X` stay constant in the frames on the subspace (the latter
is not implied by the former when `M` does not separate points). -/
structure PairSetup where
  sub : DualSetup p.source M
  src : S.B.Refines →o sub.B.Refines
  lift : LocalLift R sub.B S.B p.incl src
  germs : DR.traceOnGerms p S.B sub.B src lift
  restricts : ∀ (K : KSet ↥p.Y) (L : KSet X) (h : DR.subspaceMap p.Y K ≤ L) (z : ↥(F.obj L)),
    z ∈ S.frames.sections L → (F.res L (DR.subspaceMap p.Y K) h).hom z ∈ sub.frames.sections K
  dual : ∀ (Q : S.B.Refines) (v : ↥(src Q).val.parts) (y : ↥p.Y) (hy : y ∈ v.val)
    (m : ↥(sub.B.model (sub.B.key (src Q) v))) (ζ : HA.compactStalk F y.val),
    germPair F M S.B S.θ S.ev (S.B.key Q ((lift.arrow Q).vertex v)) y.val
        (S.B.incl Q _ (subset_closure (lift.over Q v hy))) ((lift.push Q).app v m) ζ =
      germPair p.source M sub.B sub.θ sub.ev (sub.B.key (src Q) v) y
        (sub.B.incl (src Q) v (subset_closure hy)) m
        ((F.res (DR.pointK y.val) (DR.subspaceMap p.Y (DR.pointK y))
          (show (Subtype.val '' ({y} : Set ↥p.Y)) ⊆ {y.val} from
            (Set.image_singleton).le)).hom ζ)

/-- Trace frames and the pushforward exist for every descent datum on `X`.  To be proved. -/
def PairSetupExistsStatement : Prop := Nonempty (PairSetup p S)

/-- A.9.11–A.9.12 for a closed pair: the duality turns the pushforward of Steenrod chains into
the dual of a lift of the restriction of cochains, and the cone of the chains is the dual of the
fibre of that lift.  To be proved. -/
def RelativeDualityStatement (T : PairSetup p S) : Prop :=
  ∀ (Θ : localSteenrod R S.B ≅ DR.derivedDual (complex917 S.B S.frames) M)
    (ΘY : localSteenrod R T.sub.B ≅ DR.derivedDual (complex917 T.sub.B T.sub.frames) M)
    (lam : complex917 S.B S.frames ⟶ thickColim (RigidCech.singleK F))
    (lamY : complex917 T.sub.B T.sub.frames ⟶ thickColim (RigidCech.singleK p.source)),
    IsChainDuality S Θ.hom → IsChainDuality T.sub ΘY.hom →
    IsResolution S lam → IsResolution T.sub lamY →
    ∃ res : complex917 S.B S.frames ⟶ complex917 T.sub.B T.sub.frames,
      DR.Homotopic (res ≫ lamY ≫ alpha (RigidCech.singleK p.source))
        ((lam ≫ alpha (RigidCech.singleK F)) ≫ DR.closedRestriction p) ∧
      T.lift.pushforward R ≫ Θ.hom = ΘY.hom ≫ DR.dualArrow res M ∧
      DR.isKProjective (DR.relativeFiber res) ∧
      ∃ φ : DR.relativeFiber res ⟶ DR.relativeFiber (DR.closedRestriction p),
        HA.isQuasiIso φ ∧
        DR.Homotopic (φ ≫ DR.fiberProj (DR.closedRestriction p))
          (DR.fiberProj res ≫ lam ≫ alpha (RigidCech.singleK F)) ∧
        DR.Homotopic (DR.fiberConnecting res ≫ φ)
          (HA.shiftMap (lamY ≫ alpha (RigidCech.singleK p.source)) (-1) ≫
            DR.fiberConnecting (DR.closedRestriction p))

end Pair

/-- The map into the fibre of `ρ` given by cochains on which `ρ` vanishes. -/
def toFiber {C D E : DR.Cochains R} (ρ : C ⟶ D) (ι : E ⟶ C) (h : ι ≫ ρ = 0) :
    E ⟶ DR.relativeFiber ρ where
  f i := ModuleCat.ofHom ((ι.f i).hom.prod 0)
  comm' := by
    intro i j e
    rw [ComplexShape.up_Rel] at e
    subst e
    rw [DR.relativeFiber_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h1 : C.d i (i + 1) (ι.f i x) = ι.f (i + 1) (E.d i (i + 1) x) :=
      congrArg (fun g : E.X i ⟶ C.X (i + 1) => g x) (ι.comm i (i + 1))
    have h2 : ρ.f i (ι.f i x) = 0 :=
      congrArg (fun g : E ⟶ D => g.f i x) h
    change (C.d i (i + 1) (ι.f i x), DR.HomProduct.move D (by omega : i = i + 1 - 1)
        (ρ.f i (ι.f i x) - D.d (i - 1) i 0)) = (ι.f (i + 1) (E.d i (i + 1) x), 0)
    rw [h1, h2, map_zero, sub_zero, map_zero]

/-! ## Definition 5.4.2: the relative Steenrod virtual class -/

section Virtual
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)

/-- The choices of VA05 and VA04: oriented frames, the identification of `H⁰_vir(- rel ∂)` with
`o_{X rel ∂}` and the normalization `[E] ↦ 1`. -/
structure VirtualInput where
  u : GA.NormalProductLaws A R
  e : GA.OrientationIdentification A R O
  compatible : GA.CompatibleIdentification A R O e
  j : HA.KArrow (HA.degreeZero (VA.virtualRel A R h)) (VA.orientationComplex O A.boundary)
  identifies : VA.IsRelativeOrientationIdentification A R h O u e j
  τ : (VA.vectorMinus R A.lab Finset.univ).homology 0 →ₗ[R] R
  trace : VA.IsObstructionTrace R A.lab τ
  closed : IsClosed A.boundary
  sheaf : DR.finiteLocalSheaf (VA.orientationSections O ∅)

/-- The pair `(X, ∂X)` with coefficients in `o_X`. -/
abbrev VirtualInput.pair {A : GA.Atlas X ι d} {R : Type} [CommRing R] {h : GA.UnitsAt A.lab R}
    {O : GA.OrientationSystem X R} (I : VirtualInput A R h O) :
    DR.ClosedPair (VA.orientationSections O ∅) := ⟨A.boundary, I.closed, I.sheaf⟩

/-- For every compatible choice of frames the other data exist.  To be proved. -/
def VirtualInputStatement : Prop :=
  GA.LocallyOrientable A →
    ∀ e : GA.OrientationIdentification A R O, GA.CompatibleIdentification A R O e →
      ∃ I : VirtualInput A R h O, I.e = e

/-- `f` is `s_* ∘ μ`: the pushforward (4.2.12) of `μ` is homotopic to a cycle valued map, and `f`
reads the class of that cycle through `[E] ↦ 1`.  This is the composite in the derived category
through `τ_{≤0}`; no splitting of cycles is chosen. -/
def ReadsVirtual (τ : (VA.vectorMinus R A.lab Finset.univ).homology 0 →ₗ[R] R)
    {P : DR.Cochains R} (μ : P ⟶ (VA.virtualRel A R h).obj (VA.fullSupport X))
    (f : P ⟶ DR.placed (ModuleCat.of R R) d) : Prop :=
  ∃ g : VA.Offset.translate d P ⟶ VA.vectorMinus R A.lab Finset.univ,
    DR.Homotopic g (VA.Offset.translateMap d μ ≫ VA.virtualPush A R h) ∧
    ∀ z : P.X d, ∃ c : (VA.vectorMinus R A.lab Finset.univ).cycles 0,
      (VA.vectorMinus R A.lab Finset.univ).iCycles 0 c =
          g.f 0 ((P.XIsoOfEq (add_zero d).symm).hom z) ∧
        DR.readForm f z = τ ((VA.vectorMinus R A.lab Finset.univ).homologyπ 0 c)

variable {A R h O}
variable [CompactSpace ↥A.boundary]

/-- All the comparisons entering (5.4.1)–(5.4.2): the duality of Lemma A.9.12 on `(X, ∂X)`, the
K-projective model `fiber(res)` of relative Čech cochains, the lift `μ` of the model to virtual
cochains through (A.5.3), and the canonical representative `y = s_* ∘ μ`. -/
structure VirtualResolution (I : VirtualInput A R h O) where
  S : DualSetup (VA.orientationSections O ∅) (ModuleCat.of R R)
  T : PairSetup I.pair S
  Θ : localSteenrod R S.B ≅ DR.derivedDual (complex917 S.B S.frames) (ModuleCat.of R R)
  ΘY : localSteenrod R T.sub.B ≅
    DR.derivedDual (complex917 T.sub.B T.sub.frames) (ModuleCat.of R R)
  isDual : IsChainDuality S Θ.hom
  isDualY : IsChainDuality T.sub ΘY.hom
  lam : complex917 S.B S.frames ⟶ thickColim (RigidCech.singleK (VA.orientationSections O ∅))
  lamY : complex917 T.sub.B T.sub.frames ⟶ thickColim (RigidCech.singleK I.pair.source)
  isLam : IsResolution S lam
  isLamY : IsResolution T.sub lamY
  res : complex917 S.B S.frames ⟶ complex917 T.sub.B T.sub.frames
  commute : DR.Homotopic (res ≫ lamY ≫ alpha (RigidCech.singleK I.pair.source))
    ((lam ≫ alpha (RigidCech.singleK (VA.orientationSections O ∅))) ≫
      DR.closedRestriction I.pair)
  pushes : T.lift.pushforward R ≫ Θ.hom = ΘY.hom ≫ DR.dualArrow res (ModuleCat.of R R)
  t : CochainComplex.mappingCone (DR.dualArrow res (ModuleCat.of R R)) ≅
    DR.dualCone res (ModuleCat.of R R)
  e : DR.dualCone res (ModuleCat.of R R) ≅
    DR.derivedDual (DR.relativeFiber res) (ModuleCat.of R R)
  identifiesCone : DR.identifiesCone res (ModuleCat.of R R) t
  coneComparison : DR.coneComparison res (ModuleCat.of R R) e
  projective : DR.isKProjective (DR.relativeFiber res)
  φ : DR.relativeFiber res ⟶ DR.relativeFiber (DR.closedRestriction I.pair)
  quasi : HA.isQuasiIso φ
  φ_proj : DR.Homotopic (φ ≫ DR.fiberProj (DR.closedRestriction I.pair))
    (DR.fiberProj res ≫ lam ≫ alpha (RigidCech.singleK (VA.orientationSections O ∅)))
  φ_conn : DR.Homotopic (DR.fiberConnecting res ≫ φ)
    (HA.shiftMap (lamY ≫ alpha (RigidCech.singleK I.pair.source)) (-1) ≫
      DR.fiberConnecting (DR.closedRestriction I.pair))
  vanishes : kMap (singleMap (HA.alphaToCompactMap
      (VA.coeffInclusion O (Set.empty_subset A.boundary)))) ≫ DR.closedRestriction I.pair = 0
  μ : DR.relativeFiber res ⟶ (VA.virtualRel A R h).obj (VA.fullSupport X)
  μ₀ : DR.relativeFiber res ⟶ RigidCech.kCech (HA.degreeZero (VA.virtualRel A R h))
  augments : DR.Homotopic (μ₀ ≫ kMap (HA.CompactCech.zeroArrow (VA.virtualRel A R h)))
    (μ ≫ kAug (VA.virtualRel A R h) ≫
      kMap (HA.CompactCech.truncArrow (VA.virtualRel A R h)))
  lifts : DR.Homotopic φ (μ₀ ≫ kMap I.j ≫
    toFiber (DR.closedRestriction I.pair) (kMap (singleMap (HA.alphaToCompactMap
      (VA.coeffInclusion O (Set.empty_subset A.boundary))))) vanishes)
  y : DR.relativeFiber res ⟶ DR.placed (ModuleCat.of R R) d
  reads : ReadsVirtual A R h I.τ μ y

variable {I : VirtualInput A R h O}

/-- The relative Čech cochains with their model `fiber(res)`. -/
def VirtualResolution.model (W : VirtualResolution I) :
    DR.Model (DR.relativeFiber (DR.closedRestriction I.pair)) :=
  ⟨DR.relativeFiber W.res, W.projective, W.φ, W.quasi⟩

/-- **Definition 5.4.2.** `[X]^vir ∈ H_d(X, ∂X; o^∨)` is the class corresponding to `s_*`. -/
def IsVirtualClass (W : VirtualResolution I)
    (z : ↥(relativeSteenrodH R (W.T.lift.pushforward R) d)) : Prop :=
  HomologicalComplex.homologyMap (W.t.hom ≫ W.e.hom) (-d)
      (relativeSteenrodMap R (W.T.lift.pushforward R)
        (DR.dualArrow W.res (ModuleCat.of R R)) W.ΘY.hom W.Θ.hom W.pushes d z) =
    DR.HomProduct.shiftEquiv (DR.relativeFiber W.res)
      (DR.coefficientZero (ModuleCat.of R R)) (-d) (DR.KHom.mk W.y)

/-- Existence of the comparisons and uniqueness of the class for each of them.  To be proved. -/
def VirtualClassStatement (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary] : Prop :=
  GA.LocallyOrientable A → ∀ I : VirtualInput A R h O,
    Nonempty (VirtualResolution I) ∧
      ∀ W : VirtualResolution I, ∃! z, IsVirtualClass W z

/-- The projection of `[X]^vir` to a functional is (5.1.1): on a class of the model it is
`τ ∘ (4.2.12)` of its virtual lift.  Over a general ring nothing more is asserted.
To be proved. -/
def ProjectionStatement (W : VirtualResolution I) : Prop :=
  ∀ a : (DR.relativeFiber W.res).cycles d,
    DR.projectDerivedDual W.model (ModuleCat.of R R) d
        (DR.HomProduct.shiftEquiv (DR.relativeFiber W.res)
          (DR.coefficientZero (ModuleCat.of R R)) (-d) (DR.KHom.mk W.y))
        (HomologicalComplex.homologyMap W.φ d ((DR.relativeFiber W.res).homologyπ d a)) =
      I.τ (VA.virtualPushClass A R h
        (HomologicalComplex.homologyMap W.μ d ((DR.relativeFiber W.res).homologyπ d a)))

/-- Remark 5.4.1: over a field the projection is bijective; this is not claimed for rings. -/
abbrev Remark541Statement : Prop := DR.fieldDuality

end Virtual

/-! ## §5.2 on the lifted class

Every statement below is an obligation.  The geometric input of each lemma is a map of virtual
cochains compatible with (4.2.12); the passage to `[X]^vir ∈ H_d(X,∂X;o^∨)` is a statement about
the canonical representatives `y = s_* ∘ μ`. -/

section Invariance
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
  {R : Type} [CommRing R] {h : GA.UnitsAt A.lab R} {O : GA.OrientationSystem X R}
  [CompactSpace ↥A.boundary] {I : VirtualInput A R h O}

/-- Two representatives over the same pair give the same class under the identification of the
models of relative Čech cochains. -/
def SameClass {ι' : Type} [DecidableEq ι'] [Fintype ι'] {A' : GA.Atlas X ι' d}
    {h' : GA.UnitsAt A'.lab R} [CompactSpace ↥A'.boundary] {I' : VirtualInput A' R h' O}
    (W : VirtualResolution I) (W' : VirtualResolution I') (hp : I'.pair = I.pair) : Prop :=
  (∃ a : DR.relativeFiber W'.res ⟶ DR.relativeFiber W.res, HA.isQuasiIso a ∧
    DR.Homotopic (a ≫ W.φ) (W'.φ ≫ eqToHom (congrArg DR.relativeCech hp))) ∧
  ∀ a : DR.relativeFiber W'.res ⟶ DR.relativeFiber W.res,
    DR.Homotopic (a ≫ W.φ) (W'.φ ≫ eqToHom (congrArg DR.relativeCech hp)) →
      DR.KHom.mk W'.y = DR.KHom.mk (a ≫ W.y)

/-- (5.4): the class is independent of the trivializations, resolutions and lifts.
To be proved. -/
def IndependenceStatement (I : VirtualInput A R h O) : Prop :=
  ∀ W W' : VirtualResolution I, SameClass W W' rfl

/-- The geometric input of Lemma 5.2.1: enlarging a covering subatlas is a quasi-isomorphism of
virtual cochains commuting with (4.2.12) and `[E] ↦ 1`.  To be proved. -/
def SubatlasVirtualMapStatement (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) : Prop :=
  ∀ (S : Set ι) [Fintype ↥S] (hv : GA.RestrictionValid A S),
    ∃ r : (VA.virtualRel (A.restrict S hv) R (VA.unitsAt_restrict A S hv R h)).obj
          (VA.fullSupport X) ⟶ (VA.virtualRel A R h).obj (VA.fullSupport X),
      HA.isQuasiIso r ∧
      ∃ m : VA.vectorMinus R (A.restrict S hv).lab Finset.univ ⟶
          VA.vectorMinus R A.lab Finset.univ,
        DR.Homotopic (VA.Offset.translateMap d r ≫ VA.virtualPush A R h)
          (VA.virtualPush (A.restrict S hv) R (VA.unitsAt_restrict A S hv R h) ≫ m) ∧
        ∀ τ τS, VA.IsObstructionTrace R A.lab τ →
          VA.IsObstructionTrace R (A.restrict S hv).lab τS →
          ∀ x, τ (HomologicalComplex.homologyMap m 0 x) = τS x

/-- **Lemma 5.2.1, lifted** (with `S = ∅` this contains Lemma 5.2.6).  To be proved. -/
def LiftedSubatlasStatement (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary] : Prop :=
  ∀ (S : Set ι) [Fintype ↥S] (hv : GA.RestrictionValid A S)
    [CompactSpace ↥(A.restrict S hv).boundary] (I : VirtualInput A R h O)
    (I' : VirtualInput (A.restrict S hv) R (VA.unitsAt_restrict A S hv R h) O),
    I'.e = VA.restrictFrames A S hv R O I.e →
    ∀ (W : VirtualResolution I) (W' : VirtualResolution I'), SameClass W W' rfl

/-- **Lemma 5.2.2, lifted.**  To be proved. -/
def LiftedShrinkStatement (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary] : Prop :=
  ∀ (Sh : GA.Shrinking A) (hv : GA.ShrinkValid Sh)
    [CompactSpace ↥(A.shrink Sh hv).boundary] (I : VirtualInput A R h O)
    (I' : VirtualInput (A.shrink Sh hv) R h O),
    VA.FramesShrink A R O Sh hv I.e I'.e →
    ∃ hp : I'.pair = I.pair,
      ∀ (W : VirtualResolution I) (W' : VirtualResolution I'), SameClass W W' hp

end Invariance

section Functoriality
variable {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
  {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι'] {d : ℤ}
  {A : GA.Atlas X ι d} {A' : GA.Atlas X' ι' d} {R : Type} [CommRing R]
  {h : GA.UnitsAt A.lab R} {h' : GA.UnitsAt A'.lab R}
  {O : GA.OrientationSystem X R} {O' : GA.OrientationSystem X' R}
  [CompactSpace ↥A.boundary] [CompactSpace ↥A'.boundary]
  {I : VirtualInput A R h O} {I' : VirtualInput A' R h' O'}

/-- A map of virtual cochains compatible with (4.2.12) and the normalizations carries the
representative `s_*` to `s'_*`.  To be proved. -/
def ClassNaturalityStatement (W : VirtualResolution I) (W' : VirtualResolution I') : Prop :=
  ∀ (r : (VA.virtualRel A' R h').obj (VA.fullSupport X') ⟶
        (VA.virtualRel A R h).obj (VA.fullSupport X))
    (m : VA.vectorMinus R A'.lab Finset.univ ⟶ VA.vectorMinus R A.lab Finset.univ)
    (a : DR.relativeFiber W'.res ⟶ DR.relativeFiber W.res),
    DR.Homotopic (VA.Offset.translateMap d r ≫ VA.virtualPush A R h)
      (VA.virtualPush A' R h' ≫ m) →
    (∀ x, I.τ (HomologicalComplex.homologyMap m 0 x) = I'.τ x) →
    DR.Homotopic (a ≫ W.μ) (W'.μ ≫ r) →
    DR.KHom.mk W'.y = DR.KHom.mk (a ≫ W.y)

variable {X'' : Type} [TopologicalSpace X''] [CompactSpace X''] [T2Space X'']
  {ι'' : Type} [DecidableEq ι''] [Fintype ι''] {A'' : GA.Atlas X'' ι'' d}
  {h'' : GA.UnitsAt A''.lab R} {O'' : GA.OrientationSystem X'' R}
  [CompactSpace ↥A''.boundary] {I'' : VirtualInput A'' R h'' O''}

/-- **Lemma 5.2.3, lifted**: if (4.2.12) of `W` is the sum of the two pieces, so is its class.
To be proved. -/
def ClassAdditivityStatement (W : VirtualResolution I) (W' : VirtualResolution I')
    (W'' : VirtualResolution I'') : Prop :=
  ∀ (r' : (VA.virtualRel A R h).obj (VA.fullSupport X) ⟶
        (VA.virtualRel A' R h').obj (VA.fullSupport X'))
    (r'' : (VA.virtualRel A R h).obj (VA.fullSupport X) ⟶
        (VA.virtualRel A'' R h'').obj (VA.fullSupport X''))
    (m' : VA.vectorMinus R A'.lab Finset.univ ⟶ VA.vectorMinus R A.lab Finset.univ)
    (m'' : VA.vectorMinus R A''.lab Finset.univ ⟶ VA.vectorMinus R A.lab Finset.univ)
    (a' : DR.relativeFiber W.res ⟶ DR.relativeFiber W'.res)
    (a'' : DR.relativeFiber W.res ⟶ DR.relativeFiber W''.res),
    DR.Homotopic (VA.virtualPush A R h)
      (VA.Offset.translateMap d r' ≫ VA.virtualPush A' R h' ≫ m' +
        VA.Offset.translateMap d r'' ≫ VA.virtualPush A'' R h'' ≫ m'') →
    (∀ x, I.τ (HomologicalComplex.homologyMap m' 0 x) = I'.τ x) →
    (∀ x, I.τ (HomologicalComplex.homologyMap m'' 0 x) = I''.τ x) →
    DR.Homotopic (a' ≫ W'.μ) (W.μ ≫ r') →
    DR.Homotopic (a'' ≫ W''.μ) (W.μ ≫ r'') →
    DR.KHom.mk W.y = DR.KHom.mk (a' ≫ W'.y + a'' ≫ W''.y)

end Functoriality

/-- The geometric input of Lemma 5.2.3: virtual cochains of a disjoint union are the product,
and (4.2.12) is the sum.  To be proved. -/
def DisjointUnionVirtualStatement (R : Type) [CommRing R] : Prop :=
  ∀ (ι : Type) [DecidableEq ι] [Fintype ι] (d : ℤ) (lab : GA.Labels.{0,0} ι)
    (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (P : GA.PreAtlas X lab) (Q : GA.PreAtlas Y lab) (hP : P.Valid d) (hQ : Q.Valid d)
    (hU : (P.union Q).Valid d) (h : GA.UnitsAt lab R),
    let A := GA.Atlas.ofPre P hP
    let B := GA.Atlas.ofPre Q hQ
    let C := GA.Atlas.ofPre (P.union Q) hU
    ∃ (rA : (VA.virtualRel C R h).obj (VA.fullSupport (X ⊕ Y)) ⟶
          (VA.virtualRel A R h).obj (VA.fullSupport X))
      (rB : (VA.virtualRel C R h).obj (VA.fullSupport (X ⊕ Y)) ⟶
          (VA.virtualRel B R h).obj (VA.fullSupport Y)),
      DR.Homotopic (D := VA.vectorMinus R lab Finset.univ) (VA.virtualPush C R h)
        ((show VA.Offset.translate d
              ((VA.virtualRel C R h).obj (VA.fullSupport (X ⊕ Y))) ⟶
              VA.vectorMinus R lab Finset.univ from
            VA.Offset.translateMap d rA ≫ VA.virtualPush A R h) +
          (show VA.Offset.translate d
              ((VA.virtualRel C R h).obj (VA.fullSupport (X ⊕ Y))) ⟶
              VA.vectorMinus R lab Finset.univ from
            VA.Offset.translateMap d rB ≫ VA.virtualPush B R h)) ∧
      ∀ q : ℤ, Function.Bijective fun x =>
        (HomologicalComplex.homologyMap rA q x, HomologicalComplex.homologyMap rB q x)

/-! ### The boundary (Lemmas 5.2.4, 5.2.5, Remark 5.2.7) -/

section Boundary
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
  (hb : GA.BoundaryRestrictionValid A) (Obd : GA.OrientationSystem ↥A.boundary R)
  (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e)
  (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)

/-- The restriction `o_X|∂X → o_{∂X}` of (4.4.2), on compact subsets of `∂X`. -/
def IsBoundaryArrow
    (θ : (DR.onSubspace (VA.orientationSections O ∅) A.boundary).Hom
      (VA.orientationSections Obd ∅)) : Prop :=
  ∀ K : KSet ↥A.boundary,
    θ.app (op K) ≫ HA.aroundStalkMap (VA.vanishingIncl Obd ∅) K.1 =
      (HA.alphaToCompactMap (VA.vanishingIncl O ∅ ≫
          GA.boundaryRestriction A hb O Obd e he eb heb)).app
          (op (DR.subspaceMap A.boundary K)) ≫
        VA.aroundPreimage (GA.boundaryInclusion A) Obd.openModule
          (DR.subspaceMap A.boundary K).1 ≫
        (HA.alphaToCompact Obd.openModule).res
          (inverseCompact (GA.boundaryInclusion A) (DR.subspaceMap A.boundary K)) K
          (fun x hx => ⟨x, hx, rfl⟩)

variable [CompactSpace ↥A.boundary] [CompactSpace ↥(GA.boundaryAtlas A hb).boundary]

/-- **Lemma 5.2.4, lifted**: `δ [X]^vir = [∂X]^vir`.  On representatives, `s_*` of `∂X`,
pulled back along any lift of the restriction of cochains, is `(-1)^d` times `s_*` of `X` on
the connecting cochains `v ↦ (0, v)`.

The sign comes from the conventions of this library (virtual chain differential `∂`, Čech
total differential `D = δ + (-1)^p d`, pair sequence `∂b = -ι a`): for them
`∫_X δf = (-1)^(d-1) ∫_{∂X} θ f`, the same factor as in `VA.BoundaryClassStatement`, and the
Čech connecting map is `-fiberConnecting`.  To be proved. -/
def LiftedBoundaryStatement : Prop :=
  (GA.boundaryAtlas A hb).boundary = ∅ ∧
  ∃ θ, IsBoundaryArrow A R O hb Obd e he eb heb θ ∧
    ∀ (I : VirtualInput A R h O) (J : VirtualInput (GA.boundaryAtlas A hb) R h Obd),
      I.e = e → J.e = eb → (∀ x, J.τ x = I.τ x) →
      ∀ (W : VirtualResolution I) (Z : VirtualResolution J)
        (b : complex917 W.T.sub.B W.T.sub.frames ⟶ DR.relativeFiber Z.res),
        DR.Homotopic (b ≫ Z.φ ≫ DR.fiberProj (DR.closedRestriction J.pair))
          ((W.lamY ≫ alpha (RigidCech.singleK I.pair.source)) ≫ kMap (singleMap θ)) →
        ∃ w : complex917 W.T.sub.B W.T.sub.frames ⟶ DR.placed (ModuleCat.of R R) (d - 1),
          (∀ v : (complex917 W.T.sub.B W.T.sub.frames).X (d - 1),
            DR.readForm w v =
              HA.shiftSign R d •
                DR.readForm W.y ((0 : (complex917 W.S.B W.S.frames).X d), v)) ∧
          DR.Homotopic (b ≫ Z.y) w

end Boundary

/-- **Lemma 5.2.5, lifted.**  Given 5.2.4, which identifies `[∂X]^vir` with the connecting
image of `[X]^vir`, its pushforward vanishes by the exact sequence of the pair. -/
theorem push_connecting_virtual {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d} {R : Type} [CommRing R]
    {h : GA.UnitsAt A.lab R} {O : GA.OrientationSystem X R} [CompactSpace ↥A.boundary]
    {I : VirtualInput A R h O} (W : VirtualResolution I)
    (z : ↥(relativeSteenrodH R (W.T.lift.pushforward R) d)) :
    HomologicalComplex.homologyMap (W.T.lift.pushforward R) (-(d - 1))
      (steenrodConnecting R (W.T.lift.pushforward R) d z) = 0 := by
  obtain ⟨e, _⟩ := steenrod_exact_subspace R (W.T.lift.pushforward R) d
  exact congrArg (fun f => f z) e

/-- **Change of coefficients** `R → R'`: virtual cochains and `s_*` commute with extension of
scalars.  To be proved. -/
def CoefficientChangeStatement {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (R' : Type) [CommRing R'] [Algebra R R'] : Prop :=
  ∀ (h' : GA.UnitsAt A.lab R')
    (τ : (VA.vectorMinus R A.lab Finset.univ).homology 0 →ₗ[R] R)
    (τ' : (VA.vectorMinus R' A.lab Finset.univ).homology 0 →ₗ[R'] R'),
    VA.IsObstructionTrace R A.lab τ → VA.IsObstructionTrace R' A.lab τ' →
    ∃ m : DR.extendComplex R' ((VA.virtualRel A R h).obj (VA.fullSupport X)) ⟶
        (VA.virtualRel A R' h').obj (VA.fullSupport X),
      HA.isQuasiIso m ∧
      ∀ (z : ((VA.virtualRel A R h).obj (VA.fullSupport X)).cycles d)
        (z' : ((VA.virtualRel A R' h').obj (VA.fullSupport X)).cycles d),
        ((VA.virtualRel A R' h').obj (VA.fullSupport X)).iCycles d z' =
          m.f d ((1 : R') ⊗ₜ[R] ((VA.virtualRel A R h).obj (VA.fullSupport X)).iCycles d z) →
        τ' (VA.virtualPushClass A R' h'
            (((VA.virtualRel A R' h').obj (VA.fullSupport X)).homologyπ d z')) =
          algebraMap R R' (τ (VA.virtualPushClass A R h
            (((VA.virtualRel A R h).obj (VA.fullSupport X)).homologyπ d z)))

end ImplicitAtlas.Full.SA
end
