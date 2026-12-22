import Mathlib

/-!
# Homotopy diagrams over a poset and the strict-flag faces

Pardon, Appendix A.7, Definition A.7.1 (homotopy diagram) and the shape of
Definition A.7.2, equation (A.7.1), p. 128.

A homotopy diagram over a finite poset `S` is a family of complexes `A_{s,t}` for `s ≼ t` together
with maps `A_{s,t} → A_{s',t'}` whenever `s ≼ s' ≼ t' ≼ t`, such that the maps are
compatible in the sense that a composite of two such maps equals the map for the composite
interval.  Only the identity and composition laws are required; no map is asked to be a
quasi-isomorphism (that hypothesis appears only in Lemma A.7.3).  The complexes are
rational cochain complexes graded by the integers, as for `KPresheaf`.

The summands of the homotopy colimit (A.7.1) are indexed by chains `s₀ ≼ ⋯ ≼ s_p`; we use
strictly increasing chains (non-degenerate simplices of the nerve, see footnote 45), modelled
by order embeddings `Fin (p+1) ↪o S`.  Deleting one entry gives a face, and the structure
map of the contracted interval `[s_{0'}, s_{p'}] ⊆ [s₀, s_{p+1}]` provides the
corresponding map of the summands.  The homotopy colimit itself is not defined here.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas

/-- A homotopy diagram over a finite poset `S` (Pardon, Definition A.7.1): complexes `obj a b h`
for `a ≤ b` and compatible maps for contracting the interval `[a, b]` to `[c, d]`. -/
structure HomDiagram (S : Type) [PartialOrder S] [Fintype S] where
  obj (a b : S) (h : a ≤ b) : CochainComplex (ModuleCat.{0} ℚ) ℤ
  map {a b c d : S} (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) :
    obj a b h ⟶ obj c d i
  map_id {a b : S} (h : a ≤ b) : map h h le_rfl le_rfl = 𝟙 (obj a b h)
  map_comp {a b c d e f : S} (h : a ≤ b) (i : c ≤ d) (j : e ≤ f)
      (l : a ≤ c) (r : d ≤ b) (l' : c ≤ e) (r' : f ≤ d) :
    map h i l r ≫ map i j l' r' = map h j (l.trans l') (r'.trans r)

section Diagram

variable {S : Type} [PartialOrder S] [Fintype S]

/-- A constant complex with identity structure maps is a homotopy diagram. -/
def HomDiagram.const (C : CochainComplex (ModuleCat.{0} ℚ) ℤ) : HomDiagram S where
  obj _ _ _ := C
  map _ _ _ _ := 𝟙 C
  map_id _ := rfl
  map_comp _ _ _ _ _ _ _ := Category.id_comp _

end Diagram

/-- A strict chain `s₀ < ⋯ < s_p` in `S`, i.e. a non-degenerate `p`-simplex of the nerve. -/
abbrev BarFlag (S : Type) [PartialOrder S] (p : ℕ) := Fin (p + 1) ↪o S

/-- Deleting the `i`-th entry of a strict chain. -/
def barFace {S : Type} [PartialOrder S] {p : ℕ} (σ : BarFlag S (p + 1)) (i : Fin (p + 2)) :
    BarFlag S p :=
  (Fin.succAboveOrderEmb i).trans σ

section Terms

variable {S : Type} [PartialOrder S] [Fintype S] (F : HomDiagram S) {p : ℕ}

/-- The summand of (A.7.1) indexed by the strict chain `σ`: the complex of its first and
last entries. -/
def barTerm (σ : BarFlag S p) : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  F.obj (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))

/-- The map of summands induced by deleting the `i`-th entry of the chain: the structure
map of the contracted interval. -/
def barFaceMap (σ : BarFlag S (p + 1)) (i : Fin (p + 2)) :
    barTerm F σ ⟶ barTerm F (barFace σ i) :=
  F.map (σ.monotone (Fin.zero_le (Fin.last (p + 1))))
    ((barFace σ i).monotone (Fin.zero_le (Fin.last p)))
    (σ.monotone (Fin.zero_le (i.succAbove 0)))
    (σ.monotone (Fin.le_last (i.succAbove (Fin.last p))))

end Terms

end ImplicitAtlas
end
