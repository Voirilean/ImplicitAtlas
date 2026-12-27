/-
XT3_FLOER_AUG_BDRY_ALG: the pure algebra behind XT3_FLOER_AUG_SIGNED_BDRY_CLASS
(Pardon arXiv:1309.2370v6, (6.2.3)-(6.2.6), (7.3.3)-(7.3.5), Appendix A.7).
No atlas appears here: finite posets, diagrams of complexes, Boolean intervals and signs.
The `Statement` propositions are proved by XT3_FLOER_AUG_BDRY_PSI and XT3_FLOER_AUG_BDRY_RES.
-/
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

open CategoryTheory
open scoped DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

open ImplicitAtlas.Full.HA

variable {R : Type} [CommRing R]

noncomputable local instance barFlagFintype {S : Type} [PartialOrder S] [Fintype S] (p : ℕ) :
    Fintype (BarFlag S p) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun σ : BarFlag S p => (σ : Fin (p + 1) → S))
    DFunLike.coe_injective)

/-! ## A. The cellular model of a diagram depending on the first vertex only -/

section Cellular

variable {S : Type} [PartialOrder S] [Fintype S]

/-- The poset of boundary strata.  `rank a = codim a - 1`; the strata above `a` form the Boolean
lattice of rank `rank a + 1` without its top; `ε` are the incidence signs and `εTop` the incidence
signs into the (removed) top stratum. -/
structure BoolStrata (S : Type) [PartialOrder S] [Fintype S] where
  rank : S → ℕ
  boolean : ∀ a : S, ∃ e : Set.Ici a ≃o {T : Finset (Fin (rank a + 1)) // T ≠ Finset.univ},
    ∀ c : Set.Ici a, rank c.1 + (e c).1.card = rank a
  ε : S → S → ℤˣ
  εTop : S → ℤˣ
  diamond : ∀ a b : S, a < b → rank a = rank b + 2 →
    (∑ m : S, if a < m ∧ m < b then ((ε a m * ε m b : ℤˣ) : ℤ) else 0) = 0
  diamondTop : ∀ a : S, rank a = 1 →
    (∑ m : S, if a < m then ((ε a m * εTop m : ℤˣ) : ℤ) else 0) = 0

/-- The homotopy diagram `A_{a,b} = G a`. -/
def firstDiagram (G : S ⥤ ComplexOf R) : Diagram R S where
  obj a _ _ := G.obj a
  map _ _ l _ := G.map (homOfLE l)
  map_id _ := G.map_id _
  map_comp _ _ _ l _ l' _ := by
    rw [← G.map_comp]
    rfl

variable (B : BoolStrata S) (G : S ⥤ ComplexOf R)

/-- Degree `n` of the cellular complex. -/
abbrev CellTerm (n : ℤ) : Type := ⨁ a : S, ↥((G.obj a).X (n + B.rank a))

/-- The cellular differential on the summand of `a`. -/
def cellDAt (n : ℤ) (a : S) : ↥((G.obj a).X (n + B.rank a)) →ₗ[R] CellTerm B G (n + 1) :=
  ((-1 : R) ^ B.rank a) •
      (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + 1 + B.rank a))) a).comp
        ((G.obj a).d (n + B.rank a) (n + 1 + B.rank a)).hom +
    ∑ c : S, if h : a < c ∧ B.rank a = B.rank c + 1 then
      ((B.ε a c : ℤ)) •
        (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + 1 + B.rank a))) c).comp
          (((G.map (homOfLE h.1.le)).f (n + B.rank a) ≫
            ((G.obj c).XIsoOfEq
              (show n + (B.rank a : ℤ) = n + 1 + B.rank c by
                have := h.2
                omega)).hom).hom)
    else 0

def cellD (n : ℤ) : CellTerm B G n →ₗ[R] CellTerm B G (n + 1) :=
  DirectSum.toModule R S _ fun a => cellDAt B G n a

def cellComplex (h : ∀ (n : ℤ) (x : CellTerm B G n), cellD B G (n + 1) (cellD B G n x) = 0) :
    ComplexOf R :=
  CochainComplex.of (fun n => ModuleCat.of R (CellTerm B G n))
    (fun n => ModuleCat.ofHom (cellD B G n))
    (fun n => by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => h n x)

/-- The sign of a maximal chain. -/
def chainSign {p : ℕ} (σ : BarFlag S p) : ℤˣ :=
  (∏ i : Fin p, B.ε (σ i.castSucc) (σ i.succ)) * B.εTop (σ (Fin.last p))

/-- The signed sum of `x` over the maximal chains starting at `a`. -/
def psiValue (n : ℤ) (a : S) (x : (G.obj a).X (n + B.rank a)) : flagSum (firstDiagram G) n :=
  ∑ σ : BarFlag S (B.rank a),
    if h : σ 0 = a then
      ((chainSign B σ : ℤˣ) : ℤ) •
        flagSumIn (firstDiagram G) (B.rank a) n
          (flagIn (firstDiagram G) (B.rank a) (n + (B.rank a : ℤ)) σ
            ((eqToHom (congrArg G.obj h.symm)).f (n + (B.rank a : ℤ)) x))
    else 0

/-- **Statement A.**  The cellular complex is a complex, and the sum over maximal chains is a
quasi-isomorphism onto the homotopy colimit. -/
def CellPsiStatement (R : Type) [CommRing R] (S : Type) [PartialOrder S] [Fintype S] : Prop :=
  ∀ (B : BoolStrata S) (G : S ⥤ ComplexOf R),
    ∃ h : ∀ (n : ℤ) (x : CellTerm B G n), cellD B G (n + 1) (cellD B G n x) = 0,
    ∃ Psi : cellComplex B G h ⟶ totalDiagram (firstDiagram G),
      (∀ (n : ℤ) (a : S) (x : (G.obj a).X (n + B.rank a)),
        (Psi.f n).hom (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) a x) =
          psiValue B G n a x) ∧
      isQuasiIso Psi

end Cellular

/-! ## B1. Restriction to a subposet -/

section Restrict

variable {V T : Type} [PartialOrder V] [Fintype V] [PartialOrder T] [Fintype T]
  (F : Diagram R V)

def restrictDiagram (e : T ↪o V) : Diagram R T where
  obj a b h := F.obj (e a) (e b) (e.monotone h)
  map h i l r := F.map (e.monotone h) (e.monotone i) (e.monotone l) (e.monotone r)
  map_id _ := F.map_id _
  map_comp h i j l r l' r' := F.map_comp (e.monotone h) (e.monotone i) (e.monotone j)
    (e.monotone l) (e.monotone r) (e.monotone l') (e.monotone r')

/-- Flags of the subposet regarded as flags of the poset. -/
def inclSum (e : T ↪o V) (q : ℤ) : flagSum (restrictDiagram F e) q →ₗ[R] flagSum F q :=
  DirectSum.toModule R ℕ _ fun p =>
    (flagSumIn F p q).comp
      (DirectSum.toModule R (BarFlag T p) (flagColumn F p (q + (p : ℤ))) fun σ =>
        flagIn F p (q + (p : ℤ)) (σ.trans e))

end Restrict

/-! ## B2. The residue onto a down-closed set -/

section Residue

variable {V : Type} [PartialOrder V] [Fintype V] (F : Diagram R V) (P : V → Prop)
  (hP : ∀ ⦃a b : V⦄, a ≤ b → P b → P a)

/-- The elements of `P` lying under some element outside `P`. -/
def Frontier (a : V) : Prop := P a ∧ ∃ v, ¬ P v ∧ a < v

def inP : {a // P a} ↪o V := OrderEmbedding.subtype _

def frontierInP : {a // Frontier P a} ↪o {a // P a} where
  toFun a := ⟨a.1, a.2.1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun b : {a // P a} => b.1) h)
  map_rel_iff' := Iff.rfl

def inFrontier : {a // Frontier P a} ↪o V := (frontierInP P).trans (inP P)

/-- Flags entirely inside `P`. -/
def resInr (q : ℤ) : flagSum F q →ₗ[R] flagSum (restrictDiagram F (inP P)) q :=
  DirectSum.toModule R ℕ _ fun p =>
    DirectSum.toModule R (BarFlag V p) (flagSum (restrictDiagram F (inP P)) q) fun σ =>
      if h : P (σ (Fin.last p)) then
        (flagSumIn (restrictDiagram F (inP P)) p q).comp
          (flagIn (restrictDiagram F (inP P)) p (q + (p : ℤ))
            (OrderEmbedding.ofStrictMono
              (fun i => (⟨σ i, hP (σ.monotone (Fin.le_last i)) h⟩ : {a // P a}))
              (fun _ _ hij => σ.strictMono hij)))
      else 0

/-- Flags with exactly their last vertex outside `P`: delete that vertex. -/
def resInl (q : ℤ) : flagSum F q →ₗ[R] flagSum (restrictDiagram F (inFrontier P)) (q + 1) :=
  DirectSum.toModule R ℕ _ fun p =>
    match p with
    | 0 => 0
    | p + 1 =>
      DirectSum.toModule R (BarFlag V (p + 1))
          (flagSum (restrictDiagram F (inFrontier P)) (q + 1)) fun σ =>
        if h : ¬ P (σ (Fin.last (p + 1))) ∧ P (σ (Fin.last p).castSucc) then
          ((-1 : R) ^ (p + 1)) •
            (flagSumIn (restrictDiagram F (inFrontier P)) p (q + 1)).comp
              ((flagIn (restrictDiagram F (inFrontier P)) p (q + 1 + (p : ℤ))
                  (OrderEmbedding.ofStrictMono
                    (fun i => (⟨σ i.castSucc,
                      hP (σ.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))) h.2,
                      σ (Fin.last (p + 1)), h.1,
                      σ.strictMono (Fin.castSucc_lt_last i)⟩ : {a // Frontier P a}))
                    (fun _ _ hij => σ.strictMono (Fin.castSucc_lt_castSucc_iff.2 hij)))).comp
                ((F.map (σ.monotone (Fin.zero_le (Fin.last (p + 1))))
                    (σ.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.zero_le (Fin.last p))))
                    (σ.monotone (Fin.zero_le (Fin.castSucc 0)))
                    (σ.monotone (Fin.le_last (Fin.last p).castSucc))).f
                      (q + ((p + 1 : ℕ) : ℤ)) ≫
                  ((F.obj _ _ _).XIsoOfEq (flag_succ_eq q p)).hom).hom)
        else 0

/-- **Statement B2.**  `(resInl, resInr)` is a cochain map into the cone of
`frontier ⊆ P` (`d (a, b) = (-d a, a + d b)`). -/
def ResidueStatement (R : Type) [CommRing R] (V : Type) [PartialOrder V] [Fintype V] : Prop :=
  ∀ (F : Diagram R V) (P : V → Prop) (hP : ∀ ⦃a b : V⦄, a ≤ b → P b → P a) (q : ℤ)
    (z : flagSum F q),
    resInl F P hP (q + 1) (flagD F q z) =
        -(flagD (restrictDiagram F (inFrontier P)) (q + 1) (resInl F P hP q z)) ∧
    resInr F P hP (q + 1) (flagD F q z) =
        inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1) (resInl F P hP q z) +
          flagD (restrictDiagram F (inP P)) q (resInr F P hP q z)

/-- **Statement B3.**  The residue class of a cocycle `z = m + m'`, where `m` lives on `P` and the
part of `m'` inside `P` lives on the frontier, is the cone class `(-d m, m)`. -/
def ResidueClassStatement (R : Type) [CommRing R] (V : Type) [PartialOrder V] [Fintype V] :
    Prop :=
  ∀ (F : Diagram R V) (P : V → Prop) (hP : ∀ ⦃a b : V⦄, a ≤ b → P b → P a) (q : ℤ)
    (z : flagSum F q), flagD F q z = 0 →
    ∀ (m : flagSum (restrictDiagram F (inP P)) q) (m' : flagSum F q)
      (c : flagSum (restrictDiagram F (inFrontier P)) q),
      z = inclSum F (inP P) q m + m' →
      resInr F P hP q m' = inclSum (restrictDiagram F (inP P)) (frontierInP P) q c →
      ∃ e : flagSum (restrictDiagram F (inFrontier P)) (q + 1),
        flagD (restrictDiagram F (inP P)) q m =
            inclSum (restrictDiagram F (inP P)) (frontierInP P) (q + 1) e ∧
        resInl F P hP q z = -e - flagD (restrictDiagram F (inFrontier P)) q c ∧
        resInr F P hP q z = m + inclSum (restrictDiagram F (inP P)) (frontierInP P) q c

end Residue

/-! ## B4. The cone on the top vertex -/

section Top

variable {S : Type} [PartialOrder S] [Fintype S] (D : Diagram R S) (t : S) (ht : ∀ a : S, a ≤ t)

def belowTop : {a : S // a ≠ t} ↪o S := OrderEmbedding.subtype _

/-- `a ↦ A_{a,t}`. -/
def topFunctor : {a : S // a ≠ t} ⥤ ComplexOf R where
  obj a := D.obj a.1 t (ht _)
  map f := D.map (ht _) (ht _) (leOfHom f) le_rfl
  map_id _ := D.map_id _
  map_comp f g := (D.map_comp (ht _) (ht _) (ht _) (leOfHom f) le_rfl (leOfHom g) le_rfl).symm

/-- The maps `A_{a,t} → A_{a,b}`. -/
def extHom : DiagramHom (firstDiagram (topFunctor D t ht)) (restrictDiagram D (belowTop t)) where
  app _ _ h := D.map (ht _) ((belowTop t).monotone h) le_rfl (ht _)
  naturality h i l r := by
    change D.map (ht _) (ht _) l le_rfl ≫ D.map (ht _) ((belowTop t).monotone i) le_rfl (ht _) =
      D.map (ht _) ((belowTop t).monotone h) le_rfl (ht _) ≫
        D.map ((belowTop t).monotone h) ((belowTop t).monotone i) l r
    rw [D.map_comp, D.map_comp]

/-- The augmentation to the top vertex: the maps `A_{a,t} → A_{t,t}` on the 0-flags. -/
def augTop (q : ℤ) :
    flagSum (firstDiagram (topFunctor D t ht)) q →ₗ[R] (D.obj t t le_rfl).X q :=
  DirectSum.toModule R ℕ _ fun p =>
    match p with
    | 0 =>
      DirectSum.toModule R (BarFlag {a : S // a ≠ t} 0) ((D.obj t t le_rfl).X q) fun σ =>
        ((D.map (ht _) le_rfl (ht _) le_rfl).f (q + ((0 : ℕ) : ℤ)) ≫
          ((D.obj t t le_rfl).XIsoOfEq (by simp)).hom).hom
    | _ + 1 => 0

/-- **Statement B4.**  For a cocycle `y` of the homotopy colimit of `a ↦ A_{a,t}`, its image at the
top vertex and its image below the top vertex are cohomologous. -/
def TopConeStatement (R : Type) [CommRing R] (S : Type) [PartialOrder S] [Fintype S] : Prop :=
  ∀ (D : Diagram R S) (t : S) (ht : ∀ a : S, a ≤ t) (q : ℤ)
    (y : flagSum (firstDiagram (topFunctor D t ht)) (q + 1)),
    flagD (firstDiagram (topFunctor D t ht)) (q + 1) y = 0 →
    ∃ c : flagSum D q,
      flagD D q c =
        vertexInclAux D t (q + 1) (augTop D t ht (q + 1) y) -
          inclSum D (belowTop t) (q + 1) (flagSumMap (extHom D t ht) (q + 1) y)

end Top

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
end
