import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Specs.Full.HA.SheafComparison
import ImplicitAtlas.Specs.Full.HA.LocalCoefficientOperations
import ImplicitAtlas.Specs.Full.SA.PartitionNerve

/-! Pardon, Definition A.9.11 and Lemma A.9.12, pp. 133–135.
Compact restrictions, frames on closed pieces and the coefficient part of (A.9.17). -/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace ImplicitAtlas.Full

/-- The compact module diagram of HA02, with its existing restriction laws. -/
abbrev HA.OnCompacts (R X : Type) [CommRing R] [TopologicalSpace X] := HA.CompactModule R X

namespace DR
variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- Local coordinates commute with *all* compact restrictions inside the open.
The rank may change from one trivializing neighborhood to another. -/
def finiteLocal (F : HA.OnCompacts R X) : Prop :=
    ∀ x : X, ∃ (U : Set X) (n : ℕ), IsOpen U ∧ x ∈ U ∧
      ∃ e : ∀ K : KSet X, K.1 ⊆ U →
          (F.obj K ≃ₗ[R] LocallyConstant ↥K.1 (Fin n → R)),
        ∀ (K L : KSet X) (h : L.1 ⊆ K.1) (g : K.1 ⊆ U) (z : F.obj K) (y : ↥L.1),
          e L (h.trans g) (F.res K L h z) y = e K g z ⟨y.val, h y.property⟩

/-- The sheaf hypothesis is separate from the local coordinate condition. -/
def finiteLocalSheaf (F : HA.OnCompacts R X) : Prop :=
  HA.CompactSheafCondition F ∧ finiteLocal F

def pointK (x : X) : KSet X := ⟨{x}, isCompact_singleton⟩

def pointEval (x : X) (n : ℕ) :
    LocallyConstant ↥(pointK x).1 (Fin n → R) ≃ₗ[R] (Fin n → R) where
  toFun f := f ⟨x,rfl⟩
  invFun z := LocallyConstant.const _ z
  left_inv f := by
    apply LocallyConstant.ext
    intro y
    have e : (⟨x,rfl⟩ : ↥(pointK x).1) = y := Subtype.ext (show y.val = x from y.property).symm
    exact congrArg f e
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A frame can be defined on a closed piece without requiring the piece to be open. -/
structure Frame (F : HA.OnCompacts R X) (S : Set X) where
  rank : ℕ
  coord : ∀ K : KSet X, K.1 ⊆ S → (F.obj K ≃ₗ[R] LocallyConstant ↥K.1 (Fin rank → R))
  natural : ∀ (K L : KSet X) (h : L.1 ⊆ K.1) (g : K.1 ⊆ S) (z : F.obj K) (y : ↥L.1),
    coord L (h.trans g) (F.res K L h z) y = coord K g z ⟨y.val, h y.property⟩

variable {F : HA.OnCompacts R X} {S T : Set X}

def Frame.restrict (a : Frame F S) (h : T ⊆ S) : Frame F T where
  rank := a.rank
  coord K g := a.coord K (g.trans h)
  natural K L k g := a.natural K L k (g.trans h)

def Frame.fiber (a : Frame F S) (x : X) (hx : x ∈ S) :
    HA.compactStalk F x ≃ₗ[R] (Fin a.rank → R) :=
  (a.coord (pointK x) (Set.singleton_subset_iff.mpr hx)).trans (pointEval x _)

def Frame.change (a : Frame F S) (b : Frame F T) (x : X) (hx : x ∈ S) (hy : x ∈ T) :
    (Fin a.rank → R) ≃ₗ[R] (Fin b.rank → R) :=
  (a.fiber x hx).symm.trans (b.fiber x hy)

def sectionValue (F : HA.OnCompacts R X) (K : KSet X) (x : X) (hx : x ∈ K.1) :
    F.obj K →ₗ[R] HA.compactStalk F x :=
  (F.res K (pointK x) (Set.singleton_subset_iff.mpr hx)).hom

abbrev Frames (F : HA.OnCompacts R X) (P : SA.Pieces X) :=
  ∀ v : ↥P.parts, Frame F (closure v.val)

namespace Frames
variable {P Q : SA.Pieces X} (a : Frames F P)

def refine (h : P ≤ Q) : Frames F Q := fun v =>
  (a (SA.Pieces.coarseOf h v)).restrict (closure_mono (SA.Pieces.subset_coarseOf h v))

/-- Constancy on each K ∩ closure E, tested on pairs of points, including
points in different connected components. Empty intersections impose no condition. -/
def sections (K : KSet X) : Submodule R (F.obj K) where
  carrier := {z | ∀ (v : ↥P.parts) (x y : X) (hx : x ∈ K.1) (hy : y ∈ K.1)
      (u : x ∈ closure v.val) (w : y ∈ closure v.val),
    (a v).fiber x u (sectionValue F K x hx z) =
    (a v).fiber y w (sectionValue F K y hy z)}
  zero_mem' := by intro v x y hx hy u w; simp
  add_mem' := by
    intro z t hz ht v x y hx hy u w
    simp only [map_add, hz v x y hx hy u w, ht v x y hx hy u w]
  smul_mem' := by
    intro r z hz v x y hx hy u w
    simp only [map_smul, hz v x y hx hy u w]

theorem sectionValue_res (K L : KSet X) (h : L ≤ K) (z : F.obj K) (x : X) (hx : x ∈ L.1) :
    sectionValue F L x hx (F.res K L h z) = sectionValue F K x (h hx) z :=
  ConcreteCategory.congr_hom (F.res_comp K L (pointK x) h (Set.singleton_subset_iff.mpr hx)) z

def res (K L : KSet X) (h : L ≤ K) : a.sections K →ₗ[R] a.sections L :=
  (F.res K L h).hom.restrict (by
    intro z hz v x y hx hy u w
    change (a v).fiber x u (sectionValue F L x hx (F.res K L h z)) =
      (a v).fiber y w (sectionValue F L y hy (F.res K L h z))
    rw [sectionValue_res, sectionValue_res]
    exact hz v x y (h hx) (h hy) u w)

/-- The sub-K-presheaf on p. 135. -/
def Fpre : HA.OnCompacts R X where
  obj K := ModuleCat.of R (a.sections K)
  res K L h := ModuleCat.ofHom (a.res K L h)
  res_id K := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Subtype.ext (ConcreteCategory.congr_hom (F.res_id K) z.val)
  res_comp K L T h k := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Subtype.ext (ConcreteCategory.congr_hom (F.res_comp K L T h k) z.val)

def inclusion : a.Fpre.Hom F where
  app K := ModuleCat.ofHom (a.sections K.unop).subtype
  naturality _ _ _ := rfl

/-- Common refinements of *framed* partitions must make the constant sections agree. -/
def agree (b : Frames F Q) : Prop :=
  ∃ (D : SA.Pieces X) (h : P ≤ D) (k : Q ≤ D),
    ∀ K : KSet X, (a.refine h).sections K = (b.refine k).sections K

/-- When using a single transition for an edge of the nerve, check that
the coordinate change is independent of the point in the whole overlap. -/
def descends : Prop :=
  ∀ (v w : ↥P.parts) (x y : X) (hx : x ∈ closure v.val) (hy : y ∈ closure v.val)
    (kx : x ∈ closure w.val) (ky : y ∈ closure w.val),
    (a v).change (a w) x hx kx = (a v).change (a w) y hy ky

end Frames

def frameExistence [CompactSpace X] [T2Space X] (F : HA.OnCompacts R X) : Prop :=
  finiteLocalSheaf F → ∃ (P : SA.Pieces X) (a : Frames F P), a.descends

def frameComparison [CompactSpace X] [T2Space X] (F : HA.OnCompacts R X) : Prop :=
  finiteLocalSheaf F → ∀ {P Q : SA.Pieces X} (a : Frames F P) (b : Frames F Q), a.agree b

/-- On the dual one precomposes by the inverse change of coordinates. -/
def dualTransport {A B M : ModuleCat.{0} R} (t : A ≃ₗ[R] B) :
    (A →ₗ[R] M) ≃ₗ[R] (B →ₗ[R] M) := t.arrowCongr (LinearEquiv.refl R M)

def evalSquare {A B : ModuleCat.{0} R} (M : ModuleCat.{0} R) (t : A ≃ₗ[R] B) : Prop :=
  ∀ (φ : A →ₗ[R] M) (z : A), dualTransport t φ (t z) = φ z

def dualOpenM (F : HA.OnCompacts R X) (M : ModuleCat.{0} R) : HA.OpenModule R X :=
  HA.internalHomOpen (HA.alphaToOpen F) (HA.constantOpen M)

def localDual (F : HA.OnCompacts R X) (M : ModuleCat.{0} R) : HA.OnCompacts R X :=
  HA.alphaToCompact (dualOpenM F M)

def evaluate (F : HA.OnCompacts R X) (M : ModuleCat.{0} R) :
    (HA.rawTensorOpen (dualOpenM F M) (HA.alphaToOpen F)).Hom (HA.constantOpen M) where
  app U := ModuleCat.ofHom (TensorProduct.lift (HA.evalHomSections (HA.alphaToOpen F)
    (HA.constantOpen M) U.unop))
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro φ s
    exact φ.2 ⟨U.unop, le_rfl⟩ ⟨V.unop, leOfHom i.unop⟩ (leOfHom i.unop) s

/-- Inverse image on compact sets for the closed inclusion Y ↪ X. -/
def subspaceMap (Y : Set X) : KSet Y →o KSet X where
  toFun K := ⟨Subtype.val '' K.1, K.2.image continuous_subtype_val⟩
  monotone' _ _ h := Set.image_mono h

def onSubspace (F : HA.OnCompacts R X) (Y : Set X) : HA.OnCompacts R Y :=
  F.along (subspaceMap Y)

/-- Coefficients of the restriction arrow for cochains and the inclusion arrow
for chains. Their cones are taken at the complex level, not on stalks. -/
structure ClosedPair (F : HA.OnCompacts R X) where
  Y : Set X
  closed : IsClosed Y
  coeff : finiteLocalSheaf F

def ClosedPair.source (p : ClosedPair F) := onSubspace F p.Y
def ClosedPair.dualSource (p : ClosedPair F) (M : ModuleCat.{0} R) :=
  onSubspace (localDual F M) p.Y

def ClosedPair.restrict (p : ClosedPair F) (K : KSet X) (L : KSet p.Y)
    (h : subspaceMap p.Y L ≤ K) : F.obj K ⟶ p.source.obj L := F.res K _ h

/-- Compatibility of dualization and closed restriction, a comparison to prove. -/
def closedDualComparison [CompactSpace X] [T2Space X] (p : ClosedPair F)
    (M : ModuleCat.{0} R) : Prop :=
  finiteLocalSheaf p.source ∧
    Nonempty ((p.dualSource M).diagram ≅ (localDual p.source M).diagram)

/-- Evaluation on germs must identify the dual stalk with the dual of the stalk.
The comparison is specified on all sections around x, including the map
from M to germs of the constant sheaf. No finiteness of M is required. -/
def dualStalkStatement [CompactSpace X] [T2Space X] (F : HA.OnCompacts R X)
    (M : ModuleCat.{0} R) : Prop :=
  finiteLocalSheaf F →
    HA.LocallyConstantModule (dualOpenM F M) ∧
    ∀ x : X, ∃ e : HA.compactStalk (localDual F M) x ≃ₗ[R]
        (HA.compactStalk F x →ₗ[R] M),
      ∀ (U : Opens X) (h : (pointK x).1 ⊆ U.1)
        (φ : (dualOpenM F M).obj U) (s : (HA.alphaToOpen F).obj U),
        HA.aroundι (HA.constantOpen M) U (pointK x) h
          ((HA.toConstantOpen M).app (op U)
            (e (HA.aroundι (dualOpenM F M) U (pointK x) h φ)
              (HA.insideπ F U (pointK x) h s))) =
        HA.aroundι (HA.constantOpen M) U (pointK x) h
          (HA.evalHomSections (HA.alphaToOpen F) (HA.constantOpen M) U φ s)

abbrev Frame.model (a : Frame F S) : ModuleCat.{0} R := ModuleCat.of R (Fin a.rank → R)

def Frame.dualChange (a : Frame F S) (b : Frame F T) (M : ModuleCat.{0} R)
    (x : X) (hx : x ∈ S) (hy : x ∈ T) :
    (a.model →ₗ[R] M) ≃ₗ[R] (b.model →ₗ[R] M) :=
  dualTransport (A := a.model) (B := b.model) (a.change b x hx hy)

def Frame.evalCompat (a : Frame F S) (b : Frame F T) (M : ModuleCat.{0} R) : Prop :=
  ∀ (x : X) (hx : x ∈ S) (hy : x ∈ T) (φ : a.model →ₗ[R] M) (z : HA.compactStalk F x),
    a.dualChange b M x hx hy φ (b.fiber x hy z) = φ (a.fiber x hx z)

end DR
end ImplicitAtlas.Full
end
