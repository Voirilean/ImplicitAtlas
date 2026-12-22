import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.FlowFactorsConcat
import ImplicitAtlas.Specs.Full.FA.FlowFactorsFaceLift
import ImplicitAtlas.Impl.Full.FA.FlowFactorsConcat.Witness
import ImplicitAtlas.Impl.Full.FA.ProductStepFactors
import ImplicitAtlas.Impl.Full.FA.FaceStepFactors

/-!
# Support and strata of an F-module (Pardon, Definitions 7.1.6 and 7.1.7)

Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6), §7.1,
p. 54.

* **Definition 7.1.6.**  `FModule.Supp W` is the *smallest* collection of triples containing those
  with `W(σ,p,q) ≠ 0` (read as `¬ IsInitialObj`) which is closed under the product maps (7.1.1) and
  the face maps (7.1.2): the inductive predicate with the three rules `nonzero`, `prod`, `face`
  (the least fixed point; `Supp.minimal` records the minimality).  The paper's "equivalently":
  `FModule.supp_iff_exists` — `(σ,p,q)` is in the support iff some choice (7.1.3)–(7.1.5)
  (`FlowFactors t`, with `p₀ = p`, `p_m = q` built into the type) has every factor on the left of
  (7.1.6) nonzero.
* **Definition 7.1.7.**  `FModule.Strata W t` is the set `S_W(σ,p,q)` of choices all of whose
  factors lie in the support, with the order induced from `FlowFactors t` ("formally applying
  product/face maps", `FlowFactors.Le`), `codim s = (m−1) + (n−ℓ)` (`Strata.codim`, order
  reversing) and the unique maximal element `s_top` (`Strata.top`, only for triples in the
  support, `Strata.nonempty_iff`).

The decomposition `s : Strata W t` strictly precedes `t` factorwise when `m ≥ 2`
(`Impl/Full/FA/FModuleStrata/Precedence.lean`).  No hypothesis on `W` beyond its being an
F-module in a category with the notion "`X = 0`" (`IsInitialObj`) is used.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory Limits

universe v u

variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Definition 7.1.6** (support of an F-module): the smallest collection of triples containing
all `(σ,p,q)` with `W(σ,p,q) ≠ 0` and closed under the product maps (7.1.1) and the face maps
(7.1.2): if the triples on the left side of (7.1.1) or (7.1.2) are in the set, so is the triple on
the right. -/
inductive FModule.Supp (W : FModule C P) : FlowTriple P → Prop
  | nonzero (t : FlowTriple P) : ¬ IsInitialObj (W.obj t) → Supp W t
  | prod (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
      (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
      (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) :
      Supp W (t.left k q hl) → Supp W (t.right k q hr) → Supp W t
  | face (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) :
      Supp W (t.omit k h0 hn) → Supp W t

namespace FModule
variable (W : FModule C P)

/-- **Minimality of the support**: every collection `S` which contains the nonzero triples and is
closed under (7.1.1) and (7.1.2) contains `supp W`. -/
theorem Supp.minimal (S : FlowTriple P → Prop)
    (h0 : ∀ t, ¬ IsInitialObj (W.obj t) → S t)
    (hp : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
      (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
      (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
      S (t.left k q hl) → S (t.right k q hr) → S t)
    (hf : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
      S (t.omit k h0 hn) → S t) :
    ∀ t, W.Supp t → S t := by
  intro t h
  induction h with
  | nonzero t h => exact h0 t h
  | prod t k q hl hr _ _ iha ihb => exact hp t k q hl hr iha ihb
  | face t k h0' hn _ ih => exact hf t k h0' hn ih

/-- The support is closed under a product decomposition `T = A ⊗ B` (in the form of the data
`ProdDatum` of the F-module axioms). -/
theorem Supp.of_prodDatum {T A B : FlowTriple P} (d : ProdDatum T A B)
    (hA : W.Supp A) (hB : W.Supp B) : W.Supp T := by
  refine Supp.prod T d.k d.q d.hl d.hr ?_ ?_
  · rw [d.left_eq]; exact hA
  · rw [d.right_eq]; exact hB

/-- The support is closed under a face decomposition `X ↦ T`. -/
theorem Supp.of_faceDatum {T X : FlowTriple P} (d : FaceDatum T X) (hX : W.Supp X) :
    W.Supp T := by
  refine Supp.face T d.k d.h0 d.hn ?_
  rw [d.omit_eq]; exact hX

/-- If all the factors of one choice (7.1.3)–(7.1.5) are in the support then so is the triple:
the elementary coarsenings (one product map or one face map at a time, `Coarsens.IsProd`,
`Coarsens.IsFace`) lead from the choice to `s_top`, and each of them merges two factors in the
support by (7.1.1) or inserts a vertex into a factor in the support by (7.1.2). -/
theorem Supp.of_factors : ∀ (n : ℕ) {t : FlowTriple P} (u : FlowFactors t), u.codim = n →
    (∀ i : Fin u.m, W.Supp (u.factor i)) → W.Supp t := by
  intro n
  induction n with
  | zero =>
    intro t u hc hu
    have e : u = FlowFactors.top t := (FlowFactors.codim_eq_zero_iff u).mp hc
    subst e
    have := hu ⟨0, Nat.one_pos⟩
    rwa [FlowFactors.top_factor] at this
  | succ n ih =>
    intro t u hc hu
    obtain ⟨u', c, hcl⟩ := FlowFactors.exists_elementary u (by omega)
    have hcod : u'.codim = n := by
      have := c.codim_elementary hcl
      omega
    refine ih u' hcod fun i => ?_
    rcases hcl with hpr | hfa
    · rcases c.prod_factor hpr i with ⟨j, e⟩ | ⟨j, l, _, ⟨d⟩⟩
      · rw [e]; exact hu j
      · exact Supp.of_prodDatum W d (hu j) (hu l)
    · obtain ⟨j, _, e | hd⟩ := c.face_factor hfa i
      · rw [e]; exact hu j
      · obtain ⟨d⟩ := hd
        exact Supp.of_faceDatum W d (hu j)

/-- **Definition 7.1.6, "equivalently"**: `(σ,p,q) ∈ supp W` iff there is a choice (7.1.3)–(7.1.5)
with `p₀ = p`, `p_m = q` (the type `FlowFactors t`) such that every factor on the left hand side of
(7.1.6) is `≠ 0`. -/
theorem supp_iff_exists (t : FlowTriple P) :
    W.Supp t ↔ ∃ u : FlowFactors t, ∀ i : Fin u.m, ¬ IsInitialObj (W.obj (u.factor i)) := by
  constructor
  · intro h
    induction h with
    | nonzero t h =>
      exact ⟨FlowFactors.top t, fun i => by rw [FlowFactors.top_factor]; exact h⟩
    | prod t k q hl hr _ _ iha ihb =>
      exact FlowFactors.product_witness t k q hl hr (fun s => ¬ IsInitialObj (W.obj s)) iha ihb
    | face t k h0 hn _ ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨FlowFactors.insertVertex t k h0 hn u,
        FlowFactors.insertVertex_all t k h0 hn u (fun s => ¬ IsInitialObj (W.obj s)) hu⟩
  · rintro ⟨u, hu⟩
    exact Supp.of_factors W _ u rfl fun i => Supp.nonzero _ (hu i)

/-- **Definition 7.1.7**: the set `S_W(σ,p,q)` of choices (7.1.3)–(7.1.5) (with `p₀ = p`,
`p_m = q`) for which every factor on the left hand side of (7.1.6) is in the support. -/
def Strata (W : FModule C P) (t : FlowTriple P) : Type _ :=
  {u : FlowFactors t // ∀ i : Fin u.m, W.Supp (u.factor i)}

namespace Strata
variable {W} {t : FlowTriple P}

/-- `S_W(σ,p,q)` carries the partial order induced from `FlowFactors t`: `s ≤ s'` iff `s'` is
obtained from `s` by formally applying product/face maps. -/
instance instPartialOrder (W : FModule C P) (t : FlowTriple P) : PartialOrder (Strata W t) :=
  inferInstanceAs (PartialOrder {u : FlowFactors t // ∀ i : Fin u.m, W.Supp (u.factor i)})

theorem le_iff (W : FModule C P) {t : FlowTriple P} (s s' : Strata W t) :
    s ≤ s' ↔ FlowFactors.Le s.1 s'.1 := Iff.rfl

/-- The order-reversing map `codim s = (m − 1) + (n − ℓ)`. -/
def codim (s : Strata W t) : ℕ := s.1.codim

theorem codim_antitone {s s' : Strata W t} (h : s ≤ s') : s'.codim ≤ s.codim :=
  FlowFactors.codim_antitone h

theorem codim_strictAnti {s s' : Strata W t} (h : s < s') : s'.codim < s.codim :=
  FlowFactors.codim_strictAnti h

/-- The maximal element `s_top` (`ℓ = n`, `m = 1`), which exists for the triples in the support. -/
def top (W : FModule C P) (t : FlowTriple P) (h : W.Supp t) : Strata W t :=
  ⟨FlowFactors.top t, fun i => by rw [FlowFactors.top_factor]; exact h⟩

theorem top_val (W : FModule C P) (t : FlowTriple P) (h : W.Supp t) :
    (top W t h).1 = FlowFactors.top t := rfl

theorem le_top (W : FModule C P) (t : FlowTriple P) (h : W.Supp t) (s : Strata W t) :
    s ≤ top W t h := FlowFactors.le_top s.1

/-- `s_top` is the only element with `codim s = 0`. -/
theorem codim_eq_zero_iff (W : FModule C P) (t : FlowTriple P) (h : W.Supp t) (s : Strata W t) :
    s.codim = 0 ↔ s = top W t h := by
  constructor
  · intro hs
    exact Subtype.ext ((FlowFactors.codim_eq_zero_iff s.1).mp hs)
  · intro e
    subst e
    exact FlowFactors.codim_top t

/-- `S_W(σ,p,q)` is nonempty exactly for the triples in the support ("`s_top` exists only for
triples in the support"). -/
theorem nonempty_iff (W : FModule C P) (t : FlowTriple P) :
    Nonempty (Strata W t) ↔ W.Supp t := by
  constructor
  · rintro ⟨s⟩
    exact Supp.of_factors W _ s.1 rfl s.2
  · intro h
    exact ⟨top W t h⟩

end Strata
end FModule

end ImplicitAtlas.Full.FA
end
