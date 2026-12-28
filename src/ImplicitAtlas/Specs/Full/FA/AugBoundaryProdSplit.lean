/-
Contracts for the product-stratum residue decomposition of `XT3_FLOER_AUG_BDRY_PROD`
(Pardon arXiv:1309.2370v6, (7.2.4), (6.3.2), Def. 7.5.1).

Two statements:

* `ProdClosedStatement` (E-D0): closedness modulo the strata below the product stratum
  `s = prodStratum (top A) (top B)` for the cochain `κ₀ - eps • f`.
* `ProdPointStatement` (E-D2): the pointwise vanishing premise of residue detection at `s`.
`ProdResidueStatement` (the locked target) is obtained from these two statements and the
stratum residue detection theorem `residuePoint` (XT3_FLOER_AUG_BDRY_STRATUM).
-/
import ImplicitAtlas.Specs.Full.FA.AugBoundaryInputs

noncomputable section

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000


set_option allowUnsafeReducibility true in
attribute [irreducible] ImplicitAtlas.Full.FA.AugmentedFlow.prodMap
set_option allowUnsafeReducibility true in
attribute [irreducible] ImplicitAtlas.Full.VA.virtualRel
set_option allowUnsafeReducibility true in
attribute [irreducible] ImplicitAtlas.Full.FA.AugmentedFlow.extendMap

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

/-- A proper stratum does not form a top pair with anything. -/
theorem not_isTopPair_proper (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (a b : c.F.X.Strata t) (ha : a ≠ c.top t h) : ¬ IsTopPair a b :=
  fun h0 => ha ((FModule.Strata.codim_eq_zero_iff _ t h _).mp h0.1)

/-- The component of a degree one cochain below the top stratum on the flag `σ`, as a relative
cochain of the closed stratum `σ 0`. -/
def compVal (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t) {p : ℕ}
    (σ : BarFlag {a : c.F.X.Strata t // a ≠ c.top t h} p) :
    flagSum (c.below t h) (0 + 1) →ₗ[c.R]
      (relV c.data t (show (σ 0).1 ≤ (σ (Fin.last p)).1 from
        σ.monotone (Fin.zero_le _))).X (0 + 1 + (p : ℤ) - ((σ 0).1.codim : ℤ)) :=
  ((eqToHom (bdTerm_of_not c.data t
        (show (σ 0).1 ≤ (σ (Fin.last p)).1 from σ.monotone (Fin.zero_le _))
        (not_isTopPair_proper c t h _ _ (σ 0).2))).f (0 + 1 + (p : ℤ))).hom.comp
    ((DirectSum.component c.R (BarFlag {a : c.F.X.Strata t // a ≠ c.top t h} p)
        (fun τ => (flagValue (c.below t h) τ).X (0 + 1 + (p : ℤ))) σ).comp
      (DirectSum.component c.R ℕ
        (fun k => flagColumn (c.below t h) k (0 + 1 + (k : ℤ))) p))

/-- The degree `0` component of `κ` on a saturated flag. -/
def compVal0 (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t) {p : ℕ}
    (σ : BarFlag {a : c.F.X.Strata t // a ≠ c.top t h} p) (hc : (σ 0).1.codim = p + 1)
    (κ : flagSum (c.below t h) (0 + 1)) :
    (relV c.data t (show (σ 0).1 ≤ (σ (Fin.last p)).1 from σ.monotone (Fin.zero_le _))).X 0 :=
  ((relV c.data t (show (σ 0).1 ≤ (σ (Fin.last p)).1 from
      σ.monotone (Fin.zero_le _))).XIsoOfEq
    (show (0 : ℤ) + 1 + (p : ℤ) - ((σ 0).1.codim : ℤ) = 0 by omega)).hom.hom
    (compVal c t h σ κ)

/-- **E-D0.**  With the hypotheses of `ProdResidueStatement`, the differential of
`κ₀ - eps • f` is closed modulo the strata below the product stratum `s`. -/
noncomputable def ProdClosedStatement : Prop :=
  ∀ (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B) (hT : c.F.X.Supp T)
    (hA : c.F.X.Supp A) (hB : c.F.X.Supp B)
    (μ₀ : (augBd (c.coh T)).X 1) (x₀ : (augRel (c.coh T)).X 0),
    c.IsBasicClass T hT μ₀ x₀ →
    ∀ (μA : (augBd (c.coh A)).X 1) (xA : (augRel (c.coh A)).X 0),
    c.IsBasicClass A hA μA xA →
    ∀ (μB : (augBd (c.coh B)).X 1) (xB : (augRel (c.coh B)).X 0),
    c.IsBasicClass B hB μB xB →
    ∀ (νA : flagSum (c.below A hA) (0 + 1)), c.incl A hA (0 + 1) νA = μA →
    ∀ (νB : flagSum (c.below B hB) (0 + 1)), c.incl B hB (0 + 1) νB = μB →
    ∀ (κ₀ : flagSum (c.below T hT) (0 + 1)), flagD (c.below T hT) (0 + 1) κ₀ = 0 →
    ∀ (w : flagSum (bdDiag (c.coh T)) 0),
      (μ₀ : flagSum (bdDiag (c.coh T)) (0 + 1)) =
        c.incl T hT (0 + 1) κ₀ + flagD (bdDiag (c.coh T)) 0 w →
    ∀ (f : flagSum (c.below T hT) (0 + 1)),
      c.incl T hT (0 + 1) f =
        ((prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh T) (c.prods d).ez).f 0).hom
          (HA.tensorIn (augRel (c.coh A)) (augRel (c.coh B)) 0 0 0 (add_zero 0)
            (xA ⊗ₜ[c.R] xB)) →
    ∀ hs : prodStratum c.F.X d (c.top A hA) (c.top B hB) ≠ c.top T hT,
      let s : {a : c.F.X.Strata T // a ≠ c.top T hT} :=
        ⟨prodStratum c.F.X d (c.top A hA) (c.top B hB), hs⟩
      ∃ e, resInr (c.below T hT) (fun x => x ≤ s)
            (fun _ _ h h' => h.trans h') (0 + 1 + 1)
            (flagD (c.below T hT) (0 + 1) (κ₀ - SystemLift.eps T d.k.val • f)) =
          inclSum (restrictDiagram (c.below T hT) (inP (fun x => x ≤ s)))
            (frontierInP (fun x => x ≤ s)) (0 + 1 + 1) e

/-- **E-D2.**  With the hypotheses of `ProdResidueStatement`, at every point of the open stratum
`σ 0` of every saturated flag `σ` ending at the product stratum `s`, the component of
`κ₀ - eps • f` on `σ`, enlarged to the atlas of `σ 0`, is a coboundary. -/
noncomputable def ProdPointStatement : Prop :=
  ∀ (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B) (hT : c.F.X.Supp T)
    (hA : c.F.X.Supp A) (hB : c.F.X.Supp B)
    (μ₀ : (augBd (c.coh T)).X 1) (x₀ : (augRel (c.coh T)).X 0),
    c.IsBasicClass T hT μ₀ x₀ →
    ∀ (μA : (augBd (c.coh A)).X 1) (xA : (augRel (c.coh A)).X 0),
    c.IsBasicClass A hA μA xA →
    ∀ (μB : (augBd (c.coh B)).X 1) (xB : (augRel (c.coh B)).X 0),
    c.IsBasicClass B hB μB xB →
    ∀ (νA : flagSum (c.below A hA) (0 + 1)), c.incl A hA (0 + 1) νA = μA →
    ∀ (νB : flagSum (c.below B hB) (0 + 1)), c.incl B hB (0 + 1) νB = μB →
    ∀ (κ₀ : flagSum (c.below T hT) (0 + 1)), flagD (c.below T hT) (0 + 1) κ₀ = 0 →
    ∀ (w : flagSum (bdDiag (c.coh T)) 0),
      (μ₀ : flagSum (bdDiag (c.coh T)) (0 + 1)) =
        c.incl T hT (0 + 1) κ₀ + flagD (bdDiag (c.coh T)) 0 w →
    ∀ (f : flagSum (c.below T hT) (0 + 1)),
      c.incl T hT (0 + 1) f =
        ((prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh T) (c.prods d).ez).f 0).hom
          (HA.tensorIn (augRel (c.coh A)) (augRel (c.coh B)) 0 0 0 (add_zero 0)
            (xA ⊗ₜ[c.R] xB)) →
    ∀ hs : prodStratum c.F.X d (c.top A hA) (c.top B hB) ≠ c.top T hT,
      let s : {a : c.F.X.Strata T // a ≠ c.top T hT} :=
        ⟨prodStratum c.F.X d (c.top A hA) (c.top B hB), hs⟩
      ∀ (p : ℕ) (σ : BarFlag {a : c.F.X.Strata T // a ≠ c.top T hT} p),
        σ (Fin.last p) = s → ∀ hc : (σ 0).1.codim = p + 1,
        ∀ x : ↥(closedStratum (c.subB.atlas T (σ 0).1).baseStrata ⟨(σ 0).1, le_refl _⟩),
          (c.subB.atlas T (σ 0).1).baseStrata.level x.val = ⟨(σ 0).1, le_refl _⟩ →
          ∃ y : ((virtualRel (closedA c.data T (le_refl (σ 0).1)) c.R
              (c.data.units T (σ 0).1)).obj (pointK x)).X (-1),
            (((virtualRel (closedA c.data T (le_refl (σ 0).1)) c.R
                (c.data.units T (σ 0).1)).res (fullSupport _) (pointK x)
                (Set.subset_univ _)).f 0).hom
              (((extendMap c.data T (le_refl (σ 0).1)
                  (show (σ 0).1 ≤ (σ (Fin.last p)).1 from σ.monotone (Fin.zero_le _))).f 0).hom
                (compVal0 c T hT σ hc (κ₀ - SystemLift.eps T d.k.val • f))) =
            (((virtualRel (closedA c.data T (le_refl (σ 0).1)) c.R
                (c.data.units T (σ 0).1)).obj (pointK x)).d (-1) 0).hom y

end ImplicitAtlas.Full.FA.AugBoundaryProd

end
