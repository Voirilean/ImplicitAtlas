import ImplicitAtlas.Specs.Full.FA.AugBoundaryInputs

/-!
# XT3_FLOER_AUG_BDRY_STRATUM: statements used by the face and product cards (session stubs)
-/

noncomputable section

open CategoryTheory
open scoped DirectSum Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

/-- A proper stratum does not form a top pair with anything. -/
theorem not_isTopPair_proper (a b : c.F.X.Strata t) (ha : a ≠ c.top t h) : ¬ IsTopPair a b :=
  fun h0 => ha ((FModule.Strata.codim_eq_zero_iff _ t h _).mp h0.1)

/-- The component of a degree one cochain below the top stratum on the flag `σ`, as a relative
cochain of the closed stratum `σ 0`. -/
def compVal {p : ℕ} (σ : BarFlag {a : c.F.X.Strata t // a ≠ c.top t h} p) :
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

/-- (E1) Every degree one cocycle of the boundary comes from the strata below the top one. -/
def InclSurjectiveStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t) (μ : (augBd (c.coh t)).X 1),
    ((augBd (c.coh t)).d 1 2).hom μ = 0 →
    ∃ (κ : flagSum (c.below t h) (0 + 1)) (w : flagSum (bdDiag (c.coh t)) 0),
      flagD (c.below t h) (0 + 1) κ = 0 ∧
        (μ : flagSum (bdDiag (c.coh t)) (0 + 1)) =
          c.incl t h (0 + 1) κ + flagD (bdDiag (c.coh t)) 0 w

/-- (E2) A cocycle below the top stratum that is a coboundary in the boundary is one below. -/
def InclInjectiveStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (κ : flagSum (c.below t h) (0 + 1)), flagD (c.below t h) (0 + 1) κ = 0 →
    ∀ w : flagSum (bdDiag (c.coh t)) 0, c.incl t h (0 + 1) κ = flagD (bdDiag (c.coh t)) 0 w →
    ∃ w' : flagSum (c.below t h) 0, κ = flagD (c.below t h) 0 w'

/-- The degree `0` component of `κ` on a saturated flag. -/
def compVal0 (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t) {p : ℕ}
    (σ : BarFlag {a : c.F.X.Strata t // a ≠ c.top t h} p) (hc : (σ 0).1.codim = p + 1)
    (κ : flagSum (c.below t h) (0 + 1)) :
    (relV c.data t (show (σ 0).1 ≤ (σ (Fin.last p)).1 from σ.monotone (Fin.zero_le _))).X 0 :=
  ((relV c.data t (show (σ 0).1 ≤ (σ (Fin.last p)).1 from
      σ.monotone (Fin.zero_le _))).XIsoOfEq
    (show (0 : ℤ) + 1 + (p : ℤ) - ((σ 0).1.codim : ℤ) = 0 by omega)).hom.hom
    (compVal c t h σ κ)

/-- (E3) Residue detection: for `κ` closed on `≤ s` modulo the strata below `s`, the residue on
the closed codimension one stratum `s` vanishes if,
for every saturated flag `σ` ending at `s` and every point `x` of the open stratum `σ 0`, the
component of `κ` on `σ`, enlarged to the atlas of `σ 0`, is a coboundary at `x`. -/
def ResiduePointStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (s : {a : c.F.X.Strata t // a ≠ c.top t h}), s.1.codim = 1 →
    ∀ (κ : flagSum (c.below t h) (0 + 1)),
    (∃ e, resInr (c.below t h) (fun x => x ≤ s) (fun _ _ h h' => h.trans h') (0 + 1 + 1)
        (flagD (c.below t h) (0 + 1) κ) =
      inclSum (restrictDiagram (c.below t h) (inP (fun x => x ≤ s)))
        (frontierInP (fun x => x ≤ s)) (0 + 1 + 1) e) →
    (∀ (p : ℕ) (σ : BarFlag {a : c.F.X.Strata t // a ≠ c.top t h} p),
      σ (Fin.last p) = s → ∀ hc : (σ 0).1.codim = p + 1,
      ∀ x : ↥(closedStratum (c.subB.atlas t (σ 0).1).baseStrata ⟨(σ 0).1, le_refl _⟩),
        (c.subB.atlas t (σ 0).1).baseStrata.level x.val = ⟨(σ 0).1, le_refl _⟩ →
        ∃ y : ((virtualRel (closedA c.data t (le_refl (σ 0).1)) c.R
            (c.data.units t (σ 0).1)).obj (pointK x)).X (-1),
          (((virtualRel (closedA c.data t (le_refl (σ 0).1)) c.R
              (c.data.units t (σ 0).1)).res (fullSupport _) (pointK x)
              (Set.subset_univ _)).f 0).hom
            (((extendMap c.data t (le_refl (σ 0).1)
                (show (σ 0).1 ≤ (σ (Fin.last p)).1 from σ.monotone (Fin.zero_le _))).f 0).hom
              (compVal0 c t h σ hc κ)) =
          (((virtualRel (closedA c.data t (le_refl (σ 0).1)) c.R
              (c.data.units t (σ 0).1)).obj (pointK x)).d (-1) 0).hom y) →
    ResidueZero (c.below t h) s κ

/-- (E3') As (E3), but for every stratum `a ≤ s` one saturated flag from `a` to `s` suffices:
the other saturated flags have the same value up to sign. -/
def ResiduePointOneFlagStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (s : {a : c.F.X.Strata t // a ≠ c.top t h}), s.1.codim = 1 →
    ∀ (κ : flagSum (c.below t h) (0 + 1)),
    (∃ e, resInr (c.below t h) (fun x => x ≤ s) (fun _ _ h h' => h.trans h') (0 + 1 + 1)
        (flagD (c.below t h) (0 + 1) κ) =
      inclSum (restrictDiagram (c.below t h) (inP (fun x => x ≤ s)))
        (frontierInP (fun x => x ≤ s)) (0 + 1 + 1) e) →
    (∀ (p : ℕ) (a : {a : c.F.X.Strata t // a ≠ c.top t h}), a ≤ s → a.1.codim = p + 1 →
      ∃ σ : BarFlag {a : c.F.X.Strata t // a ≠ c.top t h} p, σ 0 = a ∧ σ (Fin.last p) = s ∧
      ∀ hc : (σ 0).1.codim = p + 1,
      ∀ x : ↥(closedStratum (c.subB.atlas t (σ 0).1).baseStrata ⟨(σ 0).1, le_refl _⟩),
        (c.subB.atlas t (σ 0).1).baseStrata.level x.val = ⟨(σ 0).1, le_refl _⟩ →
        ∃ y : ((virtualRel (closedA c.data t (le_refl (σ 0).1)) c.R
            (c.data.units t (σ 0).1)).obj (pointK x)).X (-1),
          (((virtualRel (closedA c.data t (le_refl (σ 0).1)) c.R
              (c.data.units t (σ 0).1)).res (fullSupport _) (pointK x)
              (Set.subset_univ _)).f 0).hom
            (((extendMap c.data t (le_refl (σ 0).1)
                (show (σ 0).1 ≤ (σ (Fin.last p)).1 from σ.monotone (Fin.zero_le _))).f 0).hom
              (compVal0 c t h σ hc κ)) =
          (((virtualRel (closedA c.data t (le_refl (σ 0).1)) c.R
              (c.data.units t (σ 0).1)).obj (pointK x)).d (-1) 0).hom y) →
    ResidueZero (c.below t h) s κ

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
