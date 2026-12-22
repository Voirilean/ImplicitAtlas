/-
FA04: augmented virtual cochain complexes.

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*, arXiv:1309.2370v6, §7.3, pp. 57–59, (7.3.3)–(7.3.10);
Appendix A.7 (homotopy colimits); Definition 6.3.2 (exterior product); (4.2.12), (4.2.14).

The constructions are in `ImplicitAtlas.Impl.Full.FA.AugmentedFlow`:

* `relDiag`, `augRel` — (7.3.3), the term `(s,u)` being `C^{• - codim s}_vir(X_{≤ s} rel ∂; A_{≥ u})`;
* `bdDiag`, `augBd` — (7.3.4), with the boundary cochains at `s = u = s_top`, and `augArrow`,
  `relTop`, `bdTop` — the maps of (7.3.5);
* `faceMap`, `facePush`, `prodMap`, `prodPush` — (7.3.7) and (7.3.6), through `augBd`;
* `obsDiag`, `augObs`, `obsFace`, `obsProd` — Definition 7.3.3;
* `sStar` — (7.3.10).

The inputs are `AugmentationData` (the atlas identifications, the validity of closed strata and
subatlases, the cycles of the added obstruction spaces and the orientation signs of the face maps)
and, for products, `ProductInput` (the product atlases and their exterior products).  The diagrams
and maps are built from proofs of the following laws, which the paper derives from the choice of
the cycles as products of fixed cycles `[E_α]`: `Coherent`, `ObsCoherent` (functoriality in `u`),
`PushCoherent`, `FaceCoherent`, `ObsFaceCoherent`, `ProductCoherent`, `ObsProdCoherent`
(naturality), and, for the tensor products, the Eilenberg–Zilber compatibility `HA.EZCommutes`.
They are not proved here.

This file states what is left to prove: (7.3.5) consists of quasi-isomorphisms
(`AugmentedQuasiIsoStatement`), and there is a choice of data satisfying the laws for which `s_*`
is a map of F-modules (`SStarFModuleStatement`).  The commutativity of (7.3.5) and the support
condition are proved.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

namespace ImplicitAtlas.Full.FA

/-! ### The degrees of (7.3.3) and (7.3.4) -/

section Degrees

variable {S : Type} [PartialOrder S] {M : Type*}

/-- The term `(s,t)` of (7.3.3) in degree `q`: the relative cochains of `X_{≤ s}` for `A_{≥ t}`
in degree `q - codim s`. -/
def augmentedRelative (codim : S → ℕ) (rel : ∀ s t : S, s ≤ t → ℤ → M) (s t : S) (h : s ≤ t)
    (q : ℤ) : M :=
  rel s t h (q - (codim s : ℤ))

/-- The term `(s,t)` of (7.3.4) in degree `q`: the boundary cochains in degree `q - 1` if
`s = t = s_top`, and the term of (7.3.3) otherwise. -/
def augmentedBoundary [OrderTop S] [DecidableEq S] (codim : S → ℕ)
    (rel : ∀ s t : S, s ≤ t → ℤ → M) (bdry : ℤ → M) (s t : S) (h : s ≤ t) (q : ℤ) : M :=
  if s = ⊤ ∧ t = ⊤ then bdry (q - 1) else augmentedRelative codim rel s t h q

end Degrees

namespace AugmentedFlow

open ImplicitAtlas.Full.VA
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]

/-! ### The terms of the complexes -/

/-- `s_top` is the largest stratum of a triple in the support. -/
abbrev strataOrderTop (t : FlowTriple P) (ht : D.X.Supp t) : OrderTop (D.X.Strata t) where
  top := FModule.Strata.top D.X t ht
  le_top := FModule.Strata.le_top D.X t ht

theorem relTerm_X (data : AugmentationData A R) (t : FlowTriple P) {s u : D.X.Strata t}
    (h : s ≤ u) (q : ℤ) :
    (relTerm data t h).X q =
      augmentedRelative (fun s : D.X.Strata t => s.codim)
        (fun _ _ h m => (relV data t h).X m) s u h q :=
  rfl

theorem bdTerm_X (data : AugmentationData A R) (t : FlowTriple P) (ht : D.X.Supp t)
    {s u : D.X.Strata t} (h : s ≤ u) (q : ℤ) :
    letI := strataOrderTop (D := D) t ht
    (bdTerm data t h).X q =
      augmentedBoundary (fun s : D.X.Strata t => s.codim)
        (fun _ _ h m => (relV data t h).X m)
        (fun m => ((virtualBoundary (closedA data t (le_refl (⊤ : D.X.Strata t))) R
          (data.units t ⊤)).obj (fullSupport _)).X m) s u h q := by
  letI := strataOrderTop (D := D) t ht
  have key : ∀ s : D.X.Strata t, s.codim = 0 ↔ s = ⊤ := fun s =>
    FModule.Strata.codim_eq_zero_iff D.X t ht s
  unfold augmentedBoundary
  by_cases htop : s = ⊤ ∧ u = ⊤
  · rw [if_pos htop]
    obtain ⟨rfl, rfl⟩ := htop
    rw [bdTerm_top data t h ⟨(key ⊤).2 rfl, (key ⊤).2 rfl⟩]
    change (bdV data t h).X q = (bdV data t h).X (q - 1 + 1)
    rw [sub_add_cancel]
  · rw [if_neg htop, bdTerm_of_not data t h fun c => htop ⟨(key s).1 c.1, (key u).1 c.2⟩]
    rfl

/-! ### Support -/

theorem isZero_totalDiagram_of_isEmpty {S : Type} [PartialOrder S] [Fintype S] [IsEmpty S]
    (F : HA.Diagram R S) : IsZero (HA.totalDiagram F) := by
  have h : ∀ q, Subsingleton (HA.flagSum F q) := fun q => by
    have h' : ∀ p : ℕ, Subsingleton (HA.flagColumn F p (q + (p : ℤ))) := fun p => by
      have : IsEmpty (HA.BarFlag S p) := ⟨fun σ => IsEmpty.false (σ 0)⟩
      exact ⟨fun a b => DFinsupp.ext fun σ => isEmptyElim σ⟩
    exact ⟨fun a b => DFinsupp.ext fun p => Subsingleton.elim _ _⟩
  refine (IsZero.iff_id_eq_zero _).2 ?_
  ext q x
  exact (h q).elim _ _

theorem isEmpty_strata_of_not_supp {t : FlowTriple P} (ht : ¬ D.X.Supp t) :
    IsEmpty (D.X.Strata t) :=
  ⟨fun s => ht ((FModule.Strata.nonempty_iff D.X t).1 ⟨s⟩)⟩

/-- "By definition, the support of `C^•_vir(X rel ∂; A)^+`, of `C^•_vir(∂X; A)^+` and of
`C_•(E;A)^+` is contained in the support of `X`." -/
theorem augmented_isZero_of_not_supp {data : AugmentationData A R} {t : FlowTriple P}
    (ht : ¬ D.X.Supp t) (coh : Coherent data t) (oc : ObsCoherent data t) :
    IsZero (augRel coh) ∧ IsZero (augBd coh) ∧ IsZero (augObs oc) :=
  haveI := isEmpty_strata_of_not_supp (D := D) ht
  ⟨isZero_totalDiagram_of_isEmpty _, isZero_totalDiagram_of_isEmpty _,
    isZero_totalDiagram_of_isEmpty _⟩

/-! ### The square (7.3.5) -/

theorem vertexIncl_totalMap {S : Type} [PartialOrder S] [Fintype S] {F G : HA.Diagram R S}
    (u : HA.DiagramHom F G) (s : S) :
    HA.vertexIncl F s ≫ HA.totalMap u = u.app s s le_rfl ≫ HA.vertexIncl G s := by
  ext q : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have key : ∀ (n : ℤ) (e : q = n) (x : (F.obj s s le_rfl).X q),
      (u.app s s le_rfl).f n (HA.castX (F.obj s s le_rfl) e x) =
        HA.castX (G.obj s s le_rfl) e ((u.app s s le_rfl).f q x) := by
    intro n e x
    subst e
    rfl
  change HA.flagSumMap u q (HA.vertexInclAux F s q x) =
    HA.vertexInclAux G s q ((u.app s s le_rfl).f q x)
  unfold HA.vertexInclAux
  simp only [LinearMap.comp_apply]
  rw [HA.flagSumMap_in, HA.flagColumnMap_in]
  exact congrArg (fun z => HA.flagSumIn G 0 q (HA.flagIn G 0 (q + ((0 : ℕ) : ℤ))
    (HA.vertexFlag s) z)) (key _ _ x)

/-- The square (7.3.5) commutes. -/
theorem augmented_square {data : AugmentationData A R} {t : FlowTriple P} (coh : Coherent data t)
    (s : D.X.Strata t) (hs : s.codim = 0) :
    bdTop coh s hs ≫ augArrow coh =
      (virtualBoundaryArrow (closedA data t (le_refl s)) R (data.units t s)).app
          (fullSupport _) ≫ relTop coh s hs := by
  unfold bdTop augArrow relTop
  rw [Category.assoc, vertexIncl_totalMap]
  change eqToHom _ ≫ bdArrowApp data t (le_refl s) ≫ HA.vertexIncl (relDiag coh) s = _
  rw [bdArrowApp, dif_pos ⟨hs, hs⟩]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **(7.3.5), to be proved**: the inclusions of the terms `s = u = s_top` are
quasi-isomorphisms. -/
def AugmentedQuasiIsoStatement {data : AugmentationData A R} {t : FlowTriple P}
    (coh : Coherent data t) : Prop :=
  ∀ (s : D.X.Strata t) (hs : s.codim = 0),
    HA.isQuasiIso (relTop coh s hs) ∧ HA.isQuasiIso (bdTop coh s hs)

/-! ### `s_*` is a map of F-modules -/

/-- **To be proved**: the cycles of the added obstruction spaces, the orientation signs and the
product data can be chosen so that all the diagrams and maps of §7.3 are defined (including the
Eilenberg–Zilber maps (A.7.2) entering the products) and `s_*` of (7.3.10) respects the face and
product maps.

The statement is existential in this choice.  It cannot be asked for every choice: the defining
properties of an exterior product do not determine it (the zero maps satisfy them), and the orientation signs of
the two sides have to match. -/
def SStarFModuleStatement (A : CornerAtlas D) [∀ t, Finite (A.index t)] (R : Type)
    [CommRing R] : Prop :=
  ∀ data₀ : AugmentationData A R, ∃ data : AugmentationData A R, data.ident = data₀.ident ∧
    ∃ (coh : ∀ t, Coherent data t) (oc : ∀ t, ObsCoherent data t)
      (pc : ∀ t, PushCoherent data t),
    (∀ (T X : FlowTriple P) (d : FaceDatum T X),
      ∃ (fc : FaceCoherent data d) (ofc : ObsFaceCoherent data d),
        SStarFace ofc (oc X) (oc T) (cohX := coh X) (cohT := coh T) fc (pc X) (pc T)) ∧
    (∀ (T X Y : FlowTriple P) (d : ProdDatum T X Y),
      ∃ (pin : ProductInput data d) (hp : ProductCoherent pin) (op : ObsProdCoherent data pin),
        ∃ (hez : HA.EZCommutes (relDiag (coh X)) (relDiag (coh Y)))
          (hez' : HA.EZCommutes (obsDiag (oc X)) (obsDiag (oc Y))),
          SStarProd op (oc X) (oc Y) (oc T) (cohX := coh X) (cohY := coh Y) (cohT := coh T)
            hp (pc X) (pc Y) (pc T) hez hez')

end AugmentedFlow

end ImplicitAtlas.Full.FA
end
