import Mathlib
import ImplicitAtlas.Specs.Full.DR.ExtensionOfScalars
import ImplicitAtlas.Specs.Full.VA.VirtualExtension
import ImplicitAtlas.Specs.Full.VA.GlobalObstructionPush
import ImplicitAtlas.Impl.Full.VA.VirtualScalars.ChainCoeff

/-!
Pardon, arXiv:1309.2370v6, end of Definition 4.2.7 (pp. 34–37): all the relevant cochain
complexes are degreewise free and are compatible with any change of coefficient ring.

This is a SPEC file. Freeness and the existence of the comparisons are *statements*.
The comparisons are pinned down by formulas with the actual coefficient change on
representatives and on the dual of the obstruction orientation line.
-/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## The dual obstruction orientation line under change of coefficients -/

section Orientation
variable {ι : Type} (L : GA.Labels.{0,0} ι) (I : Finset ι)
  (R : Type) [CommRing R] (T : Type) [CommRing T] [Algebra R T]

/-- Coefficient change on the orientation line `o_E` and on its dual. `obs` is the map
induced on homology by the coefficient change of relative chains, and `dual` sends a
functional to its scalar extension. -/
structure OrientationCoeff where
  obs : GA.ObsLine L I R →+ GA.ObsLine L I T
  obs_smul : ∀ (r : R) v, obs (r • v) = algebraMap R T r • obs v
  obs_class : ∀ (z : (HA.singularPair R ({0}ᶜ : Set (GA.E L I))).cycles (GA.dimE L I))
    (w : (HA.singularPair T ({0}ᶜ : Set (GA.E L I))).cycles (GA.dimE L I)),
    ((HA.singularPair T ({0}ᶜ : Set (GA.E L I))).iCycles (GA.dimE L I)).hom w =
      relCoeff R T ({0}ᶜ : Set (GA.E L I)) (GA.dimE L I)
        (((HA.singularPair R ({0}ᶜ : Set (GA.E L I))).iCycles (GA.dimE L I)).hom z) →
    obs (((HA.singularPair R ({0}ᶜ : Set (GA.E L I))).homologyπ (GA.dimE L I)).hom z) =
      ((HA.singularPair T ({0}ᶜ : Set (GA.E L I))).homologyπ (GA.dimE L I)).hom w
  dual : Module.Dual R (GA.ObsLine L I R) →+ Module.Dual T (GA.ObsLine L I T)
  dual_smul : ∀ (r : R) φ, dual (r • φ) = algebraMap R T r • dual φ
  dual_obs : ∀ φ v, dual φ (obs v) = algebraMap R T (φ v)

variable {L I R T} {Y : Type} [TopologicalSpace Y] (S : Set Y)

/-- A map of twisted fixed chains is the coefficient change when, on the ambient tensor
`chains ⊗ o_E^∨`, it is the tensor of the two actual coefficient changes. -/
def IsTwistedCoeff (o : OrientationCoeff L I R T)
    (ρ : GA.Gamma L I → (HA.singularPair R S ⟶ HA.singularPair R S))
    (ρ' : GA.Gamma L I → (HA.singularPair T S ⟶ HA.singularPair T S)) (n : ℕ)
    (z : (fixedChains R L I (HA.singularPair R S) ρ).X n)
    (w : (fixedChains T L I (HA.singularPair T S) ρ').X n) : Prop :=
  fixedVal T L I (HA.singularPair T S) ρ' n w =
    tensorCoeff R T (relCoeff R T S n) (relCoeff_smul R T S n) o.dual o.dual_smul
      (fixedVal R L I (HA.singularPair R S) ρ n z)

end Orientation

/-- The value of a comparison on `1 ⊗ x`. -/
def scalarImage {R : Type} [CommRing R] {T : Type} [CommRing T] [Algebra R T]
    {C : HA.ComplexOf R} {D : HA.ComplexOf T} (e : DR.extendComplex T C ⟶ D) (q : ℤ)
    (x : C.X q) : D.X q :=
  (e.f q).hom (DR.coefficientMap T C q x)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

/-! ## Degreewise freeness -/

section Freeness
variable (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- The two total virtual cochain complexes are degreewise free (end of 4.2.7). -/
def VirtualFree : Prop :=
  ∀ (K : KSet X) (q : ℤ),
    Module.Free R ↥(((virtualRel A R h).obj K).X q) ∧
    Module.Free R ↥(((virtualAbs A R h).obj K).X q)

theorem virtualFree_iff : VirtualFree A R h ↔
    (∀ K : KSet X, ∀ q : ℤ,
      Module.Free R ↥(((virtualRel A R h).obj K).X q) ∧
      Module.Free R ↥(((virtualAbs A R h).obj K).X q)) := Iff.rfl

/-- The partial virtual cochains (4.2.4) and (4.2.5) are degreewise free. -/
def PartialVirtualFree : Prop :=
  ∀ I J : Finset ι, I ⊆ J → ∀ (K : KSet X) (q : ℤ),
    Module.Free R ↥(((partialRel A R I J).obj K).X q) ∧
    Module.Free R ↥(((partialAbs A R I J).obj K).X q)

/-- The boundary complexes of (4.2.5) are degreewise free. -/
def BoundaryVirtualFree : Prop :=
  ∀ I J : Finset ι, I ⊆ J → ∀ (K : KSet X) (q : ℤ),
    Module.Free R ↥(((boundaryK A R I J).obj K).X q)

/-- The twisted chains of the obstruction spaces (4.2.3) are degreewise free. -/
def ObstructionFree : Prop :=
  ∀ (I : Finset ι) (q : ℤ), Module.Free R ↥((vectorMinus R A.lab I).X q)

/-- The whole freeness claim at the end of Definition 4.2.7. -/
def VirtualFreeStatement : Prop :=
  ∀ u : GA.UnitsAt A.lab R,
    VirtualFree A R u ∧ PartialVirtualFree A R ∧ BoundaryVirtualFree A R ∧
      ObstructionFree A R

theorem virtualFree_of_statement (s : VirtualFreeStatement A R) : VirtualFree A R h :=
  (s h).1

end Freeness

/-! ## Base change -/

/-- Chain-level comparisons of all the complexes of Definition 4.2.7 with their versions
over `T`. Each comparison is determined by its formula on representatives, and the
squares with all structure maps of the fixed atlas are required. -/
structure VirtualComparison (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (T : Type) [CommRing T] [Algebra R T] where
  orient : ∀ I : Finset ι, OrientationCoeff A.lab I R T
  /-- The obstruction complexes (4.2.3). -/
  obsIso : ∀ I : Finset ι,
    DR.extendComplex T (vectorMinus R A.lab I) ≅ vectorMinus T A.lab I
  obsIso_formula : ∀ (I : Finset ι) (n : ℕ) (z : (vectorChains R A.lab I).X n),
    IsTwistedCoeff ({0}ᶜ : Set (GA.E A.lab I)) (orient I)
      (vectorAction R A.lab I) (vectorAction T A.lab I) n z
      ((vectorMinusIso T A.lab I n).hom
        (scalarImage (obsIso I).hom _ ((vectorMinusIso R A.lab I n).inv z)))
  /-- The relative partial cochains (4.2.4). -/
  rel : ∀ (I J : Finset ι) (K : KSet X),
    DR.extendComplex T ((partialRel A R I J).obj K) ≅ (partialRel A T I J).obj K
  rel_formula : ∀ (I J : Finset ι) (K : KSet X) (n : ℕ) (z : (twistedChains A R I J K).X n),
    IsTwistedCoeff (supp A I J K)ᶜ (orient Finset.univ)
      (deformChainAct A R I J K) (deformChainAct A T I J K) n z
      ((partialRelIso A T I J K n).hom
        (scalarImage (rel I J K).hom _ ((partialRelIso A R I J K n).inv z)))
  /-- The boundary cochains of (4.2.5). -/
  bd : ∀ (I J : Finset ι) (K : KSet X),
    DR.extendComplex T ((boundaryK A R I J).obj K) ≅ (boundaryK A T I J).obj K
  bd_formula : ∀ (I J : Finset ι) (K : KSet X) (n : ℕ) (z : (boundaryChains A R I J K).X n),
    IsTwistedCoeff (boundarySupport A I J K)ᶜ (orient Finset.univ)
      (boundaryChainAct A R I J K) (boundaryChainAct A T I J K) n z
      ((boundaryKIso A T I J K n).hom
        (scalarImage (bd I J K).hom _ ((boundaryKIso A R I J K n).inv z)))
  /-- The absolute partial cochains, the cone (4.2.5). -/
  abs : ∀ (I J : Finset ι) (K : KSet X),
    DR.extendComplex T ((partialAbs A R I J).obj K) ≅ (partialAbs A T I J).obj K
  abs_formula : ∀ (I J : Finset ι) (K : KSet X) (q : ℤ)
    (x : ((boundaryK A R I J).obj K).X (q+1)) (y : ((partialRel A R I J).obj K).X q),
    (scalarImage (abs I J K).hom q
        (((x, y) : ↥(((boundaryK A R I J).obj K).X (q+1)) ×
          ↥(((partialRel A R I J).obj K).X q))) : ((partialAbs A T I J).obj K).X q) =
      ((scalarImage (bd I J K).hom (q+1) x, scalarImage (rel I J K).hom q y) :
        ↥(((boundaryK A T I J).obj K).X (q+1)) × ↥(((partialRel A T I J).obj K).X q))
  /-- The relative virtual cochains (4.2.10), with the new group-order units. -/
  virtRel : ∀ K : KSet X,
    DR.extendComplex T ((virtualRel A R h).obj K) ≅
      (virtualRel A T (unitsAt_map R T A.lab h)).obj K
  virtRel_formula : ∀ (K : KSet X) (q : ℤ) (p : ℕ) (σ : HA.BarFlag (Finset ι) p)
    (x : (HA.flagValue (relDiagram A R h K) σ).X (q + (p : ℤ))),
    scalarImage (virtRel K).hom q
        (HA.flagSumIn (relDiagram A R h K) p q
          (HA.flagIn (relDiagram A R h K) p (q + (p : ℤ)) σ x)) =
      HA.flagSumIn (relDiagram A T (unitsAt_map R T A.lab h) K) p q
        (HA.flagIn (relDiagram A T (unitsAt_map R T A.lab h) K) p (q + (p : ℤ)) σ
          (scalarImage (rel (σ 0) (σ (Fin.last p)) K).hom (q + (p : ℤ)) x))
  /-- The absolute virtual cochains (4.2.9). -/
  virtAbs : ∀ K : KSet X,
    DR.extendComplex T ((virtualAbs A R h).obj K) ≅
      (virtualAbs A T (unitsAt_map R T A.lab h)).obj K
  virtAbs_formula : ∀ (K : KSet X) (q : ℤ) (p : ℕ) (σ : HA.BarFlag (Finset ι) p)
    (x : (HA.flagValue (absDiagram A R h K) σ).X (q + (p : ℤ))),
    scalarImage (virtAbs K).hom q
        (HA.flagSumIn (absDiagram A R h K) p q
          (HA.flagIn (absDiagram A R h K) p (q + (p : ℤ)) σ x)) =
      HA.flagSumIn (absDiagram A T (unitsAt_map R T A.lab h) K) p q
        (HA.flagIn (absDiagram A T (unitsAt_map R T A.lab h) K) p (q + (p : ℤ)) σ
          (scalarImage (abs (σ 0) (σ (Fin.last p)) K).hom (q + (p : ℤ)) x))
  -- Restriction of the compact support.
  rel_res : ∀ (I J : Finset ι) (K L : KSet X) (k : L.1 ⊆ K.1),
    DR.extendMap T ((partialRel A R I J).res K L k) ≫ (rel I J L).hom =
      (rel I J K).hom ≫ (partialRel A T I J).res K L k
  bd_res : ∀ (I J : Finset ι) (K L : KSet X) (k : L.1 ⊆ K.1),
    DR.extendMap T ((boundaryK A R I J).res K L k) ≫ (bd I J L).hom =
      (bd I J K).hom ≫ (boundaryK A T I J).res K L k
  abs_res : ∀ (I J : Finset ι) (K L : KSet X) (k : L.1 ⊆ K.1),
    DR.extendMap T ((partialAbs A R I J).res K L k) ≫ (abs I J L).hom =
      (abs I J K).hom ≫ (partialAbs A T I J).res K L k
  virtRel_res : ∀ (K L : KSet X) (k : L.1 ⊆ K.1),
    DR.extendMap T ((virtualRel A R h).res K L k) ≫ (virtRel L).hom =
      (virtRel K).hom ≫ (virtualRel A T (unitsAt_map R T A.lab h)).res K L k
  virtAbs_res : ∀ (K L : KSet X) (k : L.1 ⊆ K.1),
    DR.extendMap T ((virtualAbs A R h).res K L k) ≫ (virtAbs L).hom =
      (virtAbs K).hom ≫ (virtualAbs A T (unitsAt_map R T A.lab h)).res K L k
  -- The two transfers (4.2.8), and the boundary transfer inside the cone.
  rel_transfer : ∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet X),
    DR.extendMap T ((relTransfer A R I J a b c).app K) ≫ (rel I' J' K).hom =
      (rel I J K).hom ≫ (relTransfer A T I J a b c).app K
  abs_transfer : ∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet X),
    DR.extendMap T ((absTransfer A R I J a b c).app K) ≫ (abs I' J' K).hom =
      (abs I J K).hom ≫ (absTransfer A T I J a b c).app K
  bd_transfer : ∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet X),
    DR.extendMap T ((boundaryTransfer A R I J a b c).app K) ≫ (bd I' J' K).hom =
      (bd I J K).hom ≫ (boundaryTransfer A T I J a b c).app K
  -- Boundary maps and the inclusions of relative into absolute cochains.
  boundary_arrow : ∀ (I J : Finset ι) (K : KSet X),
    DR.extendMap T ((boundaryArrow A R I J).app K) ≫ (rel I J K).hom =
      (bd I J K).hom ≫ (boundaryArrow A T I J).app K
  partial_incl : ∀ (I J : Finset ι) (K : KSet X),
    DR.extendMap T ((partialIncl A R I J).app K) ≫ (abs I J K).hom =
      (rel I J K).hom ≫ (partialIncl A T I J).app K
  virtual_incl : ∀ K : KSet X,
    DR.extendMap T ((virtualIncl A R h).app K) ≫ (virtAbs K).hom =
      (virtRel K).hom ≫ (virtualIncl A T (unitsAt_map R T A.lab h)).app K
  -- Relative pushforward on the whole space, (4.2.7) and (4.2.12).
  partial_push : ∀ (I J : Finset ι) (q : ℤ)
    (x : ((partialRel A R I J).obj (fullSupport X)).X (d + q)),
    scalarImage (obsIso Finset.univ).hom q (((partialPush A R I J).f q).hom x) =
      ((partialPush A T I J).f q).hom
        (scalarImage (rel I J (fullSupport X)).hom (d + q) x)
  virtual_push : ∀ (q : ℤ) (x : ((virtualRel A R h).obj (fullSupport X)).X (d + q)),
    scalarImage (obsIso Finset.univ).hom q (((virtualPush A R h).f q).hom x) =
      ((virtualPush A T (unitsAt_map R T A.lab h)).f q).hom
        (scalarImage (virtRel (fullSupport X)).hom (d + q) x)

/-- Compatibility of the comparisons of an atlas and of a sub-atlas with the enlargement
maps (4.2.13) and (4.2.14). -/
structure VirtualEnlargementCompatible (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (T : Type) [CommRing T] [Algebra R T]
    (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
    (u : GA.UnitsAt (A.restrict S g).lab R)
    (b : VirtualComparison A R h T) (b' : VirtualComparison (A.restrict S g) R u T) :
    Prop where
  rel : ∀ (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) (n i j : ℤ) (hij : i + j = n)
    (x : ((partialRel (A.restrict S g) R I J).obj K).X i)
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j),
    scalarImage (b.rel (GA.upSet S I) (GA.upSet S J) K).hom n
        (((adjoinRel A R S g I J e K).f n).hom
          (HA.tensorIn ((partialRel (A.restrict S g) R I J).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (x ⊗ₜ[R] z))) =
      ((adjoinRel A T S g I J e K).f n).hom
        (HA.tensorIn ((partialRel (A.restrict S g) T I J).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij
          (scalarImage (b'.rel I J K).hom i x ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z))
  abs : ∀ (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) (n i j : ℤ) (hij : i + j = n)
    (x : ((partialAbs (A.restrict S g) R I J).obj K).X i)
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j),
    scalarImage (b.abs (GA.upSet S I) (GA.upSet S J) K).hom n
        (((adjoinAbs A R S g I J e K).f n).hom
          (HA.tensorIn ((partialAbs (A.restrict S g) R I J).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (x ⊗ₜ[R] z))) =
      ((adjoinAbs A T S g I J e K).f n).hom
        (HA.tensorIn ((partialAbs (A.restrict S g) T I J).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij
          (scalarImage (b'.abs I J K).hom i x ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z))
  virtRel : ∀ (K : KSet X) (n i j : ℤ) (hij : i + j = n)
    (x : ((virtualRel (A.restrict S g) R u).obj K).X i)
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j),
    scalarImage (b.virtRel K).hom n
        (((extendVirtualRel A R h S g u K).f n).hom
          (HA.tensorIn ((virtualRel (A.restrict S g) R u).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (x ⊗ₜ[R] z))) =
      ((extendVirtualRel A T (unitsAt_map R T A.lab h) S g
          (unitsAt_map R T (A.restrict S g).lab u) K).f n).hom
        (HA.tensorIn
          ((virtualRel (A.restrict S g) T (unitsAt_map R T (A.restrict S g).lab u)).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij
          (scalarImage (b'.virtRel K).hom i x ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z))
  virtAbs : ∀ (K : KSet X) (n i j : ℤ) (hij : i + j = n)
    (x : ((virtualAbs (A.restrict S g) R u).obj K).X i)
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j),
    scalarImage (b.virtAbs K).hom n
        (((extendVirtualAbs A R h S g u K).f n).hom
          (HA.tensorIn ((virtualAbs (A.restrict S g) R u).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (x ⊗ₜ[R] z))) =
      ((extendVirtualAbs A T (unitsAt_map R T A.lab h) S g
          (unitsAt_map R T (A.restrict S g).lab u) K).f n).hom
        (HA.tensorIn
          ((virtualAbs (A.restrict S g) T (unitsAt_map R T (A.restrict S g).lab u)).obj K)
          (vectorMinus T A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          n i j hij
          (scalarImage (b'.virtAbs K).hom i x ⊗ₜ[T]
            scalarImage (b.obsIso (Finset.univ \ GA.upSet S Finset.univ)).hom j z))

/-- Base change along `R → T` for one atlas, including all its sub-atlas enlargements. -/
structure VirtualBaseChange (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (T : Type) [CommRing T] [Algebra R T] where
  comparison : VirtualComparison A R h T
  enlarge : ∀ (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
    (u : GA.UnitsAt (A.restrict S g).lab R),
    ∃ b' : VirtualComparison (A.restrict S g) R u T,
      VirtualEnlargementCompatible A R h T S g u comparison b'

/-- The base change claim at the end of Definition 4.2.7, for every ring homomorphism. -/
def VirtualBaseChangeStatement (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra R T], Nonempty (VirtualBaseChange A R h T)

/-- The two total complexes over `T` are the scalar extensions of those over `R`. -/
theorem virtualBaseChange_iso (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (T : Type) [CommRing T] [Algebra R T]
    (b : VirtualBaseChange A R h T) (K : KSet X) :
    ∃ u : GA.UnitsAt A.lab T,
      Nonempty (DR.extendComplex T ((virtualRel A R h).obj K) ≅ (virtualRel A T u).obj K) ∧
      Nonempty (DR.extendComplex T ((virtualAbs A R h).obj K) ≅ (virtualAbs A T u).obj K) :=
  ⟨unitsAt_map R T A.lab h, ⟨b.comparison.virtRel K⟩, ⟨b.comparison.virtAbs K⟩⟩

theorem virtualBaseChange_iso_of_statement (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (s : VirtualBaseChangeStatement A R h)
    (T : Type) [CommRing T] [Algebra R T] (K : KSet X) :
    ∃ u : GA.UnitsAt A.lab T,
      Nonempty (DR.extendComplex T ((virtualRel A R h).obj K) ≅ (virtualRel A T u).obj K) ∧
      Nonempty (DR.extendComplex T ((virtualAbs A R h).obj K) ≅ (virtualAbs A T u).obj K) :=
  (s T).elim fun b => virtualBaseChange_iso A R h T b K

end ImplicitAtlas.Full.VA
end
