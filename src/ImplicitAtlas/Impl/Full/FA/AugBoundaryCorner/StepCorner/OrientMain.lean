import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.OrientGerm

/-!
# Reference-map orientation descent for `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER`

Constructs the canonical reference map `mu0` from `closedA hs0` to `(c.Atl.atlas t s0).atlas`,
transports `c.ω.pinned.boundary_value` (`GermBoundary`) via `germ_transfer_Z` in `OrientGerm`,
builds integral relief cycles `(a0_Z, b0_Z)` and `(a1_Z, b1_Z)`, base-changes them to `c.R` and
scales by `r`, and applies `prodCornerRel_relief_neg` to deduce the negated cross-product class
on `closedA hs0`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open scoped TensorProduct Classical

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.Orient

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Full.GA.UniversalIdent
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal
  (face_obs image_cornerRefIdx_restr image_cornerRefIdx_inc regDim_cornerRefIdx dimE_cornerRefIdx
   obsIncl_injective cornerRefIdx_injective cornerRefIdx_labelAt)
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction
  (obsIncl obsIncl_heq obsIncl_apply inclEquiv bdPart_boundaryLineMap)

private def spaceCastHomeo {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e : I = J) : C.space I ≃ₜ C.space J := by
  subst e
  exact Homeomorph.refl _

private theorem spaceCastHomeo_heq {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e : I = J) (y : C.space I) :
    HEq (spaceCastHomeo C e y) y := by
  subst e
  exact HEq.rfl

/-! ### Main orientation descent theorem -/

def orientCross {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : GA.Atlas X ι d) {L : GA.Labels.{0, 0} ι} (hL : L = A.lab)
    (R : Type) [CommRing R] (u : GA.NormalProductLaws A R) (I : Finset ι)
    (y : GA.BoundaryRegular A I)
    (c : GA.boundaryLine A I y.val y.property R)
    (v : GA.ObsLine L (Finset.univ \ I) R) :
    (boundarySlicePair A R I y).homology
      (GA.regDim A I - 1 + GA.dimE L (Finset.univ \ I)) := by
  subst hL
  exact HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
    (GA.regDim A I - 1) (GA.dimE A.lab (Finset.univ \ I)) (c ⊗ₜ[R] v)

private def clBd {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (I : Finset ι)
    (y : GA.BoundaryRegular A I)
    (a : singularChain R ↥(bdSet A I) (GA.regDim A I - 1)) :
    GA.boundaryLine A I y.val y.property R :=
  cl R ({(⟨y.val, y.property⟩ : GA.BoundaryRegular A I)}ᶜ : Set _) (GA.regDim A I - 1) a

private theorem clBd_smul {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (I : Finset ι)
    (y : GA.BoundaryRegular A I) (r : R)
    (a : singularChain R ↥(bdSet A I) (GA.regDim A I - 1))
    (hrel : RelC R ({y}ᶜ : Set _) (GA.regDim A I - 1) a) :
    clBd A R I y (r • a) = r • clBd A R I y a := by
  rcases y with ⟨yv, yp⟩
  exact cl_smul r hrel

private theorem absCoeff_isCoeffClass_bd {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (I : Finset ι)
    (y : GA.BoundaryRegular A I)
    (aZ : singularChain ℤ ↥(bdSet A I) (GA.regDim A I - 1))
    (hrel : RelC ℤ ({y}ᶜ : Set _) (GA.regDim A I - 1) aZ) :
    GA.IsCoeffClass R ({(⟨y.val, y.property⟩ : GA.BoundaryRegular A I)}ᶜ : Set _)
      (GA.regDim A I - 1) (clBd A ℤ I y aZ) (clBd A R I y (VA.absCoeff ℤ R (GA.regDim A I - 1) aZ)) := by
  rcases y with ⟨yv, yp⟩
  exact absCoeff_isCoeffClass R ({(⟨yv, yp⟩ : GA.BoundaryRegular A I)}ᶜ : Set _)
    (GA.regDim A I - 1) aZ hrel

private theorem orientCross_clBd_closed {X S ι : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
    [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (s : S)
    (u : GA.NormalProductLaws (closedAtlas SA hv s) R) (I : Finset ι)
    (y : GA.BoundaryRegular (closedAtlas SA hv s) I)
    (a : singularChain R ↥(bdSet (closedAtlas SA hv s) I) (GA.regDim (closedAtlas SA hv s) I - 1))
    (v : GA.ObsLine SA.atlas.lab (Finset.univ \ I) R) :
    orientCross (closedAtlas SA hv s) rfl R u I y (clBd (closedAtlas SA hv s) R I y a) v =
      HA.pointCross R u.leibniz y (0 : GA.E SA.atlas.lab (Finset.univ \ I))
        (GA.regDim (closedAtlas SA hv s) I - 1) (GA.dimE SA.atlas.lab (Finset.univ \ I))
        (cl R ({y}ᶜ : Set _) (GA.regDim (closedAtlas SA hv s) I - 1) a ⊗ₜ[R] v) := by
  rcases y with ⟨yv, yp⟩; rfl

private theorem clBd_surj {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (I : Finset ι)
    (y : GA.BoundaryRegular A I)
    (D : Datum ℤ (bdSet A I) (GA.regDim A I) ⊤ y)
    (cz : GA.chartLine A I y.val ℤ) :
    ∃ k : ℤ, clBd A ℤ I y (k • D.a) = bdPart y.val y.property cz := by
  rcases y with ⟨yv, yp⟩
  obtain ⟨k, hk⟩ := (D.genB ⟨yv, yp⟩ D.hzW).surjective (bdPart yv yp cz)
  dsimp only at hk
  refine ⟨k, ?_⟩
  change cl ℤ ({(⟨yv, yp⟩ : GA.BoundaryRegular A I)}ᶜ : Set _) (GA.regDim A I - 1) (k • D.a) =
    bdPart yv yp cz
  rw [cl_smul k (data_relB D.data ⟨yv, yp⟩ (D.hKNg (D.hWK D.hzW)))]
  exact hk

private theorem chg_unique_bd {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (I : Finset ι)
    (y : GA.BoundaryRegular A I)
    (cz : GA.boundaryLine A I y.val y.property ℤ)
    (c1 c2 : GA.boundaryLine A I y.val y.property R)
    (h1 : GA.IsCoeffClass R ({(⟨y.val, y.property⟩ : GA.BoundaryRegular A I)}ᶜ : Set _)
      (GA.regDim A I - 1) cz c1)
    (h2 : GA.IsCoeffClass R ({(⟨y.val, y.property⟩ : GA.BoundaryRegular A I)}ᶜ : Set _)
      (GA.regDim A I - 1) cz c2) :
    c1 = c2 := by
  rcases y with ⟨yv, yp⟩
  exact GA.Impl.ScalarOrient.chg_unique ℤ R
    ({(⟨yv, yp⟩ : GA.BoundaryRegular A I)}ᶜ : Set _) (GA.regDim A I - 1) cz c1 c2 h1 h2

private theorem exists_datum_bd {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (I : Finset ι) (y : GA.BoundaryRegular A I) :
    Nonempty (Datum ℤ (bdSet A I) (GA.regDim A I) ⊤ y) := by
  have hB : IsClosed (bdSet A I) := (A.charts.bd_closed I).preimage continuous_subtype_val
  obtain ⟨m_d, hm_d, χ_h, hyχ, hχ_h⟩ := half_chart A I y.val y.property
  rw [hm_d]
  exact exists_datum ℤ hB m_d χ_h hχ_h y hyχ ⊤ trivial

private theorem proved_step_R
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
    [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (R : Type) [CommRing R]
    (t s : S) (hlt : t < s)
    (hcov : ∀ r : S, t < r → r < s → False)
    (hk1 : SA.baseStrata.dim s = SA.baseStrata.dim t + 1)
    (u1 : GA.NormalProductLaws (closedAtlas SA hv s) R)
    (u0 : GA.NormalProductLaws (closedAtlas SA hv t) R)
    (σ r : R) (hσ : σ * σ = 1)
    (I : Finset ι)
    (y0 : GA.BoundaryRegular (closedAtlas SA hv t) I)
    (c0 cR0 : GA.boundaryLine (closedAtlas SA hv t) I y0.val y0.property R)
    (hcc0 : c0 = r • cR0)
    (cR1 : GA.boundaryLine (closedAtlas SA hv s) I
      (inclBd SA hv t s hlt I y0).val (inclBd SA hv t s hlt I y0).property R)
    (cz0 : GA.chartLine (closedAtlas SA hv t) I y0.val ℤ)
    (hcR0 : GA.IsCoeffClass R ({(⟨y0.val, y0.property⟩ : GA.BoundaryRegular (closedAtlas SA hv t) I)}ᶜ : Set _)
      (GA.regDim (closedAtlas SA hv t) I - 1)
      (bdPart y0.val y0.property cz0) cR0)
    (hdeg : GA.regDim (closedAtlas SA hv t) I = GA.regDim (closedAtlas SA hv s) I - 1)
    (U : Opens ((closedAtlas SA hv t).Regular I)) (hy0U : y0.val ∈ U)
    (a0_Z : singularChain ℤ ↥(bdSet (closedAtlas SA hv t) I) (GA.regDim (closedAtlas SA hv t) I - 1))
    (b0_Z : singularChain ℤ ((closedAtlas SA hv t).Regular I) (GA.regDim (closedAtlas SA hv t) I))
    (hdata0_Z : Data (GA.regDim (closedAtlas SA hv t) I) (U : Set _) a0_Z b0_Z)
    (ha0_Z_y0 : clBd (closedAtlas SA hv t) ℤ I y0 a0_Z = bdPart y0.val y0.property cz0)
    (a1_Z : singularChain ℤ ↥(bdSet (closedAtlas SA hv s) I) (GA.regDim (closedAtlas SA hv s) I - 1))
    (ha1_Z_y1_rel : RelC ℤ ({inclBd SA hv t s hlt I y0}ᶜ :
      Set (GA.BoundaryRegular (closedAtlas SA hv s) I))
      (GA.regDim (closedAtlas SA hv s) I - 1) a1_Z)
    (hcR1_eq : cR1 = clBd (closedAtlas SA hv s) R I
      (inclBd SA hv t s hlt I y0)
      (VA.absCoeff ℤ R (GA.regDim (closedAtlas SA hv s) I - 1) a1_Z))
    (hgerm_Z' : ∀ y' ∈ (U : Set _), y' ∉ bdSet (closedAtlas SA hv t) I →
      RelC ℤ ({faceIncl SA hv t s hlt I y'}ᶜ :
        Set (GA.BoundaryRegular (closedAtlas SA hv s) I))
        (GA.regDim (closedAtlas SA hv s) I - 1) a1_Z ∧
      ∀ (hm : Set.MapsTo (faceIncl SA hv t s hlt I)
          ({y'}ᶜ : Set _) ({faceIncl SA hv t s hlt I y'}ᶜ : Set _)),
        castL (R := ℤ) (faceIncl SA hv t s hlt I y') hdeg
          (pm (R := ℤ) ({y'}ᶜ : Set _) ({faceIncl SA hv t s hlt I y'}ᶜ : Set _)
            (faceIncl SA hv t s hlt I) hm
            (GA.regDim (closedAtlas SA hv t) I)
            (cl ℤ ({y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) b0_Z)) =
        cl ℤ ({faceIncl SA hv t s hlt I y'}ᶜ :
          Set (GA.BoundaryRegular (closedAtlas SA hv s) I))
          (GA.regDim (closedAtlas SA hv s) I - 1) a1_Z)
    (v : GA.ObsLine SA.atlas.lab (Finset.univ \ I) R)
    (α0 : (boundarySlicePair (closedAtlas SA hv t) R I y0).homology
      (GA.regDim (closedAtlas SA hv t) I - 1 +
        GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (hrel : CornerReliefMatch SA hv R t s hlt I y0
      (orientCross (closedAtlas SA hv s) rfl R u1 I
        (inclBd SA hv t s hlt I y0) (σ • ((σ * r) • cR1)) v)
      α0) :
    α0 = orientCross (closedAtlas SA hv t) rfl R u0 I y0 c0 v := by
  let y1 := inclBd SA hv t s hlt I y0
  let f0_face := faceIncl SA hv t s hlt I
  have hcR0_eq : cR0 = clBd (closedAtlas SA hv t) R I y0
      (VA.absCoeff ℤ R (GA.regDim (closedAtlas SA hv t) I - 1) a0_Z) := by
    have h1 := absCoeff_isCoeffClass_bd (closedAtlas SA hv t) R I y0 a0_Z
      (data_relB hdata0_Z y0 hy0U)
    rw [ha0_Z_y0] at h1
    exact chg_unique_bd (closedAtlas SA hv t) R I y0 _ cR0 _ hcR0 h1
  let a0_R : singularChain R ↥(bdSet (closedAtlas SA hv t) I)
      (GA.regDim (closedAtlas SA hv t) I - 1) :=
    r • VA.absCoeff ℤ R (GA.regDim (closedAtlas SA hv t) I - 1) a0_Z
  let b0_R := r • VA.absCoeff ℤ R (GA.regDim (closedAtlas SA hv t) I) b0_Z
  let a1_R : singularChain R (GA.BoundaryRegular (closedAtlas SA hv s) I)
      (GA.regDim (closedAtlas SA hv s) I - 1) :=
    r • VA.absCoeff ℤ R (GA.regDim (closedAtlas SA hv s) I - 1) a1_Z
  have hdata0_R0 : Data (GA.regDim (closedAtlas SA hv t) I) U.1
      (VA.absCoeff ℤ R (GA.regDim (closedAtlas SA hv t) I - 1) a0_Z)
      (VA.absCoeff ℤ R (GA.regDim (closedAtlas SA hv t) I) b0_Z) :=
    absCoeff_data R (GA.regDim (closedAtlas SA hv t) I) U.1 a0_Z b0_Z hdata0_Z
  have hdata0_R : Data (GA.regDim (closedAtlas SA hv t) I) U.1 a0_R b0_R :=
    data_smul r hdata0_R0
  have hc0_eq : c0 = clBd (closedAtlas SA hv t) R I y0 a0_R :=
    hcc0.trans ((congrArg (r • ·) hcR0_eq).trans
      (clBd_smul (closedAtlas SA hv t) R I y0 r _
        (absCoeff_rel R ({y0}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv t) I))
          _ a0_Z (data_relB hdata0_Z y0 hy0U))).symm)
  have hσc1_eq : σ • ((σ * r) • cR1) = clBd (closedAtlas SA hv s) R I y1 a1_R := by
    have h1 : σ • ((σ * r) • cR1) = r • cR1 := by
      rw [smul_smul, ← mul_assoc, hσ, one_mul]
    rw [h1, hcR1_eq]
    exact (clBd_smul (closedAtlas SA hv s) R I y1 r _
      (absCoeff_rel R ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I))
        _ a1_Z ha1_Z_y1_rel)).symm
  have ha1_R_y1 : RelC R ({y1}ᶜ : Set _) (GA.regDim (closedAtlas SA hv s) I - 1) a1_R :=
    rel_smul r (absCoeff_rel R ({y1}ᶜ : Set _) _ a1_Z ha1_Z_y1_rel)
  rw [hσc1_eq, orientCross_clBd_closed] at hrel
  rw [hc0_eq, orientCross_clBd_closed]
  have hcast_cl : ∀ (n0 n1 : ℕ) (hn : n0 = n1)
      (z : GA.BoundaryRegular (closedAtlas SA hv s) I)
      (a : singularChain R (GA.BoundaryRegular (closedAtlas SA hv s) I) n1),
      (eqToHom (congrArg (fun k => (HA.singularPair R ({z}ᶜ : Set _)).homology k) hn)).hom
        (cl R ({z}ᶜ : Set _) n0 (hn.symm ▸ a)) =
      cl R ({z}ᶜ : Set _) n1 a := by
    intro n0 n1 hn z a; subst hn; rfl
  have hcast_rel : ∀ (n0 n1 : ℕ) (hn : n0 = n1)
      (z : GA.BoundaryRegular (closedAtlas SA hv s) I)
      (a : singularChain R (GA.BoundaryRegular (closedAtlas SA hv s) I) n1),
      RelC R ({z}ᶜ : Set _) n1 a → RelC R ({z}ᶜ : Set _) n0 (hn.symm ▸ a) := by
    intro n0 n1 hn z a ha; subst hn; exact ha
  have hcast_germ : ∀ (n0 n1 : ℕ) (hn : n0 = n1)
      (y' : (closedAtlas SA hv t).Regular I)
      (hm : Set.MapsTo f0_face ({y'}ᶜ : Set _) ({f0_face y'}ᶜ : Set _))
      (b : singularChain R ((closedAtlas SA hv t).Regular I) n0)
      (a : singularChain R (GA.BoundaryRegular (closedAtlas SA hv s) I) n1),
      castL (R := R) (f0_face y') hn
        (pm (R := R) ({y'}ᶜ : Set _) ({f0_face y'}ᶜ : Set _) f0_face hm n0
          (cl R ({y'}ᶜ : Set _) n0 b)) =
        cl R ({f0_face y'}ᶜ : Set _) n1 a →
      pm (R := R) ({y'}ᶜ : Set _) ({f0_face y'}ᶜ : Set _) f0_face hm n0
        (cl R ({y'}ᶜ : Set _) n0 b) =
      cl R ({f0_face y'}ᶜ : Set _) n0 (hn.symm ▸ a) := by
    intro n0 n1 hn y' hm b a h; subst hn; exact h
  rw [← hcast_cl _ _ hdeg y1 a1_R] at hrel
  exact prodCornerRelief_eq SA hv R u0.leibniz
    t s hlt hcov hk1 I y0 U hy0U a0_R b0_R hdata0_R
    (hdeg.symm ▸ a1_R) (hcast_rel _ _ hdeg y1 a1_R ha1_R_y1)
    (fun y' hy' hy'B => by
      obtain ⟨hr1Z, hg1Z⟩ := hgerm_Z' y' hy' hy'B
      have hr1R : RelC R ({f0_face y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv s) I - 1) a1_R :=
        rel_smul r (absCoeff_rel R ({f0_face y'}ᶜ : Set _) _ a1_Z hr1Z)
      refine ⟨hcast_rel _ _ hdeg (f0_face y') a1_R hr1R, fun hm => ?_⟩
      have hb0_relZ : RelC ℤ ({y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) b0_Z :=
        data_relI hdata0_Z y' hy' hy'B
      have hpmR : castL (R := R) (f0_face y') hdeg
          (pm (R := R) ({y'}ᶜ : Set _) ({f0_face y'}ᶜ : Set _) f0_face hm
            (GA.regDim (closedAtlas SA hv t) I)
            (cl R ({y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I)
              (VA.absCoeff ℤ R (GA.regDim (closedAtlas SA hv t) I) b0_Z))) =
        cl R ({f0_face y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv s) I - 1)
          (VA.absCoeff ℤ R (GA.regDim (closedAtlas SA hv s) I - 1) a1_Z) := by
        have aux_pm : ∀ (n0 n1 : ℕ) (hn : n0 = n1)
            (bZ : singularChain ℤ ((closedAtlas SA hv t).Regular I) n0)
            (hbZ : RelC ℤ ({y'}ᶜ : Set _) n0 bZ)
            (aZ : singularChain ℤ (GA.BoundaryRegular (closedAtlas SA hv s) I) n1)
            (haZ : RelC ℤ ({f0_face y'}ᶜ : Set _) n1 aZ),
            castL (R := ℤ) (f0_face y') hn
              (pm (R := ℤ) ({y'}ᶜ : Set _) ({f0_face y'}ᶜ : Set _) f0_face hm n0
                (cl ℤ ({y'}ᶜ : Set _) n0 bZ)) =
              cl ℤ ({f0_face y'}ᶜ : Set _) n1 aZ →
            castL (R := R) (f0_face y') hn
              (pm (R := R) ({y'}ᶜ : Set _) ({f0_face y'}ᶜ : Set _) f0_face hm n0
                (cl R ({y'}ᶜ : Set _) n0 (VA.absCoeff ℤ R n0 bZ))) =
              cl R ({f0_face y'}ᶜ : Set _) n1 (VA.absCoeff ℤ R n1 aZ) := by
          intro n0 n1 hn bZ hbZ aZ haZ hZ
          subst hn
          exact absCoeff_pm R y' (f0_face y') f0_face hm n0 bZ hbZ aZ haZ hZ
        exact aux_pm _ _ hdeg b0_Z hb0_relZ a1_Z hr1Z (hg1Z hm)
      refine hcast_germ _ _ hdeg y' hm b0_R a1_R ?_
      have hL : castL (R := R) (f0_face y') hdeg
          (pm (R := R) ({y'}ᶜ : Set _) ({f0_face y'}ᶜ : Set _) f0_face hm
            (GA.regDim (closedAtlas SA hv t) I)
            (cl R ({y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) b0_R)) =
          r • cl R ({f0_face y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv s) I - 1)
            (VA.absCoeff ℤ R (GA.regDim (closedAtlas SA hv s) I - 1) a1_Z) := by
        rw [show b0_R = r • VA.absCoeff ℤ R _ b0_Z from rfl,
          cl_smul r (absCoeff_rel R ({y'}ᶜ : Set _) _ b0_Z hb0_relZ), map_smul,
          show castL (R := R) (f0_face y') hdeg (r • _) = r • castL (R := R) (f0_face y') hdeg _ from
            map_smul _ r _,
          hpmR]
      exact hL.trans (cl_smul r (absCoeff_rel R ({f0_face y'}ᶜ : Set _) _ a1_Z hr1Z)).symm)
    v α0 hdeg hrel

private theorem hv0_of_clBd
    {X1 Y1 ι1 κ1 : Type} [TopologicalSpace X1] [CompactSpace X1] [T2Space X1]
    [TopologicalSpace Y1] [CompactSpace Y1] [T2Space Y1] [DecidableEq ι1] [DecidableEq κ1]
    {d1 e1 : ℤ} (A1 : GA.Atlas X1 ι1 d1) (B1 : GA.Atlas Y1 κ1 e1)
    (I1 : Finset ι1) (K1 : Finset κ1)
    (y : GA.BoundaryRegular A1 I1) (wz : GA.BoundaryRegular B1 K1)
    (f : C(GA.BoundaryRegular A1 I1, GA.BoundaryRegular B1 K1))
    (hm : Set.MapsTo f ({y}ᶜ : Set _) ({wz}ᶜ : Set _))
    (hn : GA.regDim A1 I1 = GA.regDim B1 K1)
    (cz : GA.chartLine A1 I1 y.val ℤ) (v0 : GA.chartLine B1 K1 wz.val ℤ)
    (heq : (boundaryLineMap A1 B1 f y.property wz.property hm hn).hom cz = v0)
    (a : singularChain ℤ ↥(bdSet A1 I1) (GA.regDim A1 I1 - 1))
    (ha : clBd A1 ℤ I1 y a = bdPart y.val y.property cz) :
    (eqToHom (GA.chartLine_of_bd B1 K1 wz.val wz.property ℤ)).hom v0 =
      castL (R := ℤ) wz (congrArg (· - 1) hn)
        (HA.pointMap ℤ y wz (GA.regDim A1 I1 - 1) f hm
          (cl ℤ ({y}ᶜ : Set ↥(bdSet A1 I1)) (GA.regDim A1 I1 - 1) a)) := by
  rcases y with ⟨yv, yp⟩
  rcases wz with ⟨wzv, wzp⟩
  change bdPart wzv wzp v0 = _
  rw [← heq, bdPart_boundaryLineMap, ← ha]
  rfl

private theorem pull_bd_line
    {X1 Y1 ι1 κ1 : Type} [TopologicalSpace X1] [CompactSpace X1] [T2Space X1]
    [TopologicalSpace Y1] [CompactSpace Y1] [T2Space Y1] [DecidableEq ι1] [DecidableEq κ1]
    {d1 e1 : ℤ} (A1 : GA.Atlas X1 ι1 d1) (B1 : GA.Atlas Y1 κ1 e1)
    (I1 : Finset ι1) (K1 : Finset κ1)
    (e1_bd : GA.BoundaryRegular A1 I1 ≃ₜ GA.BoundaryRegular B1 K1)
    (y1 : GA.BoundaryRegular A1 I1) (wz : GA.BoundaryRegular B1 K1)
    (hy1_eq : e1_bd y1 = wz)
    (hn1 : GA.regDim A1 I1 = GA.regDim B1 K1)
    (v1 : GA.chartLine B1 K1 wz.val ℤ) :
    ∃ (c1_bd : GA.boundaryLine A1 I1 y1.val y1.property ℤ)
      (cz1 : GA.chartLine A1 I1 y1.val ℤ),
      (∀ (a : singularChain ℤ ↥(bdSet A1 I1) (GA.regDim A1 I1 - 1)),
        clBd A1 ℤ I1 y1 a = c1_bd →
        ∀ (hm : Set.MapsTo (⟨e1_bd, e1_bd.continuous⟩ : C(_, _)) ({y1}ᶜ : Set _) ({wz}ᶜ : Set _)),
          castL (R := ℤ) wz (congrArg (· - 1) hn1)
            (HA.pointMap ℤ y1 wz (GA.regDim A1 I1 - 1) ⟨e1_bd, e1_bd.continuous⟩ hm
              (cl ℤ ({y1}ᶜ : Set ↥(bdSet A1 I1)) (GA.regDim A1 I1 - 1) a)) =
            bdPart wz.val wz.property v1) ∧
      bdPart y1.val y1.property cz1 = c1_bd ∧
      ∀ (hm : Set.MapsTo (⟨e1_bd, e1_bd.continuous⟩ : C(_, _)) ({y1}ᶜ : Set _) ({wz}ᶜ : Set _)),
        (boundaryLineMap A1 B1 ⟨e1_bd, e1_bd.continuous⟩ y1.property wz.property hm hn1).hom cz1 = v1 := by
  rcases y1 with ⟨y1v, y1p⟩
  rcases wz with ⟨wzv, wzp⟩
  have he1_bd_m : Set.MapsTo (⟨e1_bd, e1_bd.continuous⟩ : C(_, _))
      ({(⟨y1v, y1p⟩ : GA.BoundaryRegular A1 I1)}ᶜ : Set _)
      ({(⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1)}ᶜ : Set _) :=
    fun _ hz he => hz (e1_bd.injective (he.trans hy1_eq.symm))
  have hbij1 := pointMap_homeo_bij e1_bd ⟨y1v, y1p⟩ ⟨wzv, wzp⟩ hy1_eq (GA.regDim A1 I1 - 1) he1_bd_m
  let target := castL (R := ℤ) (⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1) (congrArg (· - 1) hn1).symm
    (bdPart wzv wzp v1)
  obtain ⟨c1_bd, hc1_bd⟩ := hbij1.surjective target
  have hc1_eq : castL (R := ℤ) (⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1) (congrArg (· - 1) hn1)
      (HA.pointMap ℤ ⟨y1v, y1p⟩ ⟨wzv, wzp⟩ (GA.regDim A1 I1 - 1)
        ⟨e1_bd, e1_bd.continuous⟩ he1_bd_m c1_bd) =
      bdPart wzv wzp v1 := by
    rw [hc1_bd]
    have aux_cast : ∀ (n m : ℕ) (h : n = m) (x : HA.pointH ℤ (⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1) m),
        castL (R := ℤ) (⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1) h
          (castL (R := ℤ) (⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1) h.symm x) = x := by
      intro n m h x; subst h; rfl
    exact aux_cast _ _ (congrArg (· - 1) hn1) _
  let cz1 : GA.chartLine A1 I1 y1v ℤ :=
    (eqToHom (GA.chartLine_of_bd A1 I1 y1v y1p ℤ).symm).hom c1_bd
  have hcz1_bd : bdPart y1v y1p cz1 = c1_bd :=
    ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction.eqToHom_cancel'
      (GA.chartLine_of_bd A1 I1 y1v y1p ℤ) c1_bd
  have hcz1_map : (boundaryLineMap A1 B1 ⟨e1_bd, e1_bd.continuous⟩ y1p wzp he1_bd_m hn1).hom cz1 = v1 := by
    have hinj := (ModuleCat.mono_iff_injective
      (eqToHom (GA.chartLine_of_bd B1 K1 wzv wzp ℤ))).mp inferInstance
    apply hinj
    change bdPart wzv wzp _ = bdPart wzv wzp _
    rw [bdPart_boundaryLineMap, hcz1_bd]
    exact hc1_eq
  exact ⟨c1_bd, cz1, fun a ha _ => by dsimp only [clBd] at ha; rw [ha]; exact hc1_eq,
    hcz1_bd, fun _ => hcz1_map⟩

theorem proved
    (c : GeomContext) (t : FlowTriple c.P) (s0 s1 u : c.F.X.Strata t)
    (hlt : s0 < s1) (hcodim : s0.codim = s1.codim + 1) (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (p : c.F.X.obj t)
    (hx_lt : (c.F.toFlowCategoryDiagram.stratification t).level p < s0)
    (u1 : GA.NormalProductLaws (closedA c.data t hs1) c.R)
    (u0 : GA.NormalProductLaws (closedA c.data t hs0) c.R)
    (r1 : c.R) (sec1 : ∀ z : CornerSpace c.F.toFlowCategoryDiagram t s1, ↥((c.ω.O t s1).fiber z))
    (σ : c.R) (hσ : σ * σ = 1)
    (mu1 : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
      C((closedA c.data t hs1).charts.space I,
        (c.Atl.atlas t s1).atlas.charts.space (I.image (cornerRefIdx c t hs1))))
    (hmu1 : IsCornerRefMap c t hs1 mu1) :
    ∃ mu0 : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
        C((closedA c.data t hs0).charts.space I,
          (c.Atl.atlas t s0).atlas.charts.space (I.image (cornerRefIdx c t hs0))),
      IsCornerRefMap c t hs0 mu0 ∧
      ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
        (y0 : GA.BoundaryRegular (closedA c.data t hs0) I)
        (hf0 : GA.Foot (closedA c.data t hs0).transitions ∅ I y0.val.val
          ((closedA c.data t hs0).base (closedPt c t hs0 p hx_lt.le)))
        (w : GA.ObsLine (closedA c.data t hs0).lab I c.R)
        (c0 : GA.boundaryLine (closedA c.data t hs0) I y0.val y0.property c.R),
        RefBdValue (closedA c.data t hs0) c.R (c.Atl.atlas t s0).atlas
          (c.ω.O t s0) (c.ω.isOrientation t s0) (cornerRefIdx c t hs0) mu0
          ⟨p, hx_lt.le⟩ ((σ * r1) ⊗ₜ[ℤ] c.ω.d t s1 sec1 s0 hlt.le p hx_lt.le) I y0 w c0 →
        ∃ c1 : GA.boundaryLine (closedA c.data t hs1) I
            (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0).val
            (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0).property
            c.R,
          RefBdValue (closedA c.data t hs1) c.R (c.Atl.atlas t s1).atlas
            (c.ω.O t s1) (c.ω.isOrientation t s1) (cornerRefIdx c t hs1) mu1
            ⟨p, hx_lt.le.trans hlt.le⟩ (r1 ⊗ₜ[ℤ] sec1 ⟨p, hx_lt.le.trans hlt.le⟩)
            I (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0) w c1 ∧
          ∀ (v : GA.ObsLine (c.subB.atlas t u).atlas.lab (Finset.univ \ I) c.R)
            (α0 : (boundarySlicePair (closedA c.data t hs0) c.R I y0).homology
              (GA.regDim (closedA c.data t hs0) I - 1 +
                GA.dimE (c.subB.atlas t u).atlas.lab (Finset.univ \ I))),
            CornerReliefMatch (c.subB.atlas t u) (c.data.valid t u) c.R
              ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0
              (orientCross (closedA c.data t hs1) rfl c.R u1 I
                (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0)
                (σ • c1) v)
              α0 →
            α0 = orientCross (closedA c.data t hs0) rfl c.R u0 I y0 c0 v := by
  have hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t s0 s1 :=
    ⟨hlt.le,
      ImplicitAtlas.Full.FA.AugBoundaryCorner.CoherenceFace.elementary_of_codim hlt.le hcodim,
      hcodim⟩
  let m0 : ∀ J : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t s0),
      C((closedA c.data t (le_refl s0)).charts.space J,
        (c.Atl.atlas t s0).atlas.charts.space (J.image (Resolution.incIdx c.e t s0))) :=
    fun J => ⟨fun y => c.hc t s0 J y.val, (c.hc t s0 J).continuous.comp continuous_subtype_val⟩
  have eI0 : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
      (I.image (restrIdx c.subB.index hs0)).image (Resolution.incIdx c.e t s0) =
        I.image (cornerRefIdx c t hs0) := by
    intro I; ext b; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨restrIdx c.subB.index hs0 a, ⟨a, ha, rfl⟩, rfl⟩
  let mu0 : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
      C((closedA c.data t hs0).charts.space I,
        (c.Atl.atlas t s0).atlas.charts.space (I.image (cornerRefIdx c t hs0))) :=
    fun I =>
      ⟨fun y => spaceCastHomeo (c.Atl.atlas t s0).atlas.charts (eI0 I)
        (c.hc t s0 (I.image (restrIdx c.subB.index hs0))
          (c.data.ident.restr t s0 u hs0 I y)),
       (spaceCastHomeo (c.Atl.atlas t s0).atlas.charts (eI0 I)).continuous.comp
         ((c.hc t s0 (I.image (restrIdx c.subB.index hs0))).continuous.comp
           (c.data.ident.restr t s0 u hs0 I).continuous)⟩
  have hmu0_ext : ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
      (y : (closedA c.data t hs0).charts.space I),
      HEq (mu0 I y) (m0 (I.image (restrIdx c.subB.index hs0))
        ⟨c.data.ident.restr t s0 u hs0 I ⟨y.val, y.property⟩,
          ((c.subB.atlas t s0).chartLevel _ _).property⟩) :=
    fun I y => spaceCastHomeo_heq (c.Atl.atlas t s0).atlas.charts (eI0 I) _
  have hmu0_ref : IsCornerRefMap c t hs0 mu0 := fun I y hl =>
    (hmu0_ext I y).trans (c.hc_restr t s0 u hs0 I y.val y.property hl)
  have hcov : ∀ v : CornerStrata c.F.toFlowCategoryDiagram t u,
      (⟨s0, hs0⟩ : CornerStrata c.F.toFlowCategoryDiagram t u) ≤ v →
      v < ⟨s1, hs1⟩ → v = ⟨s0, hs0⟩ := by
    intro v hv0 hv1
    apply Subtype.ext
    by_contra hne
    have hc1 := FModule.Strata.codim_strictAnti (lt_of_le_of_ne hv0 (Ne.symm hne))
    have hc2 := FModule.Strata.codim_strictAnti hv1
    dsimp only at hc1 hc2
    omega
  have hk1 : (c.subB.atlas t u).baseStrata.dim ⟨s1, hs1⟩ =
      (c.subB.atlas t u).baseStrata.dim ⟨s0, hs0⟩ + 1 := by
    have := codim_dim (A := c.subB) t hlt.le hs1
    omega
  refine ⟨mu0, hmu0_ref, ?_⟩
  intro I y0 hf0 w c0 hRef0
  rw [c.ω.boundaryReadout t s1 s0 hfi sec1 p hx_lt.le] at hRef0
  obtain ⟨g0, r, hsr, y0', hy0'_val, foot0, hy0', φ0, hφ0c, hφ0m, hd0, χ0, hχ0v, hχ0m, hn0,
    wz0, cz0, cR0, heq0, hw, hcR0, hcc0⟩ := hRef0
  let y1 : GA.BoundaryRegular (closedA c.data t hs1) I :=
    inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0
  let g1' : ↥((c.ω.O t s1).fiber ⟨p, hx_lt.le.trans hlt.le⟩) :=
    (c.ω.boundaryIso t s1 s0 hfi p hx_lt.le).symm g0
  have hg1' : c.ω.boundaryIso t s1 s0 hfi p hx_lt.le g1' = g0 :=
    (c.ω.boundaryIso t s1 s0 hfi p hx_lt.le).apply_symm_apply g0
  have hsr1 : (r1 ⊗ₜ[ℤ] sec1 ⟨p, hx_lt.le.trans hlt.le⟩ :
      c.R ⊗[ℤ] ↥((c.ω.O t s1).fiber ⟨p, hx_lt.le.trans hlt.le⟩)) =
      (σ * r) ⊗ₜ[ℤ] g1' := by
    have hmap := congrArg (LinearMap.lTensor c.R (c.ω.boundaryIso t s1 s0 hfi p hx_lt.le).symm.toLinearMap) hsr
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hmap
    have hsm := congrArg (fun z => σ • z) hmap
    simp only [TensorProduct.smul_tmul', smul_eq_mul, ← mul_assoc, hσ, one_mul] at hsm
    exact hsm
  -- Homeomorphisms `e0_reg, e0_bd` on `s0` and `e1_reg, e1_bd` on `s1`
  obtain ⟨e0_reg, e0_bd, he0_val, he0_bd, he0_bd_iff⟩ := cornerRefHomeo c t hs0 mu0 hmu0_ref I
  obtain ⟨e1_reg, e1_bd, he1_val, he1_bd, he1_bd_iff⟩ := cornerRefHomeo c t hs1 mu1 hmu1 I
  have hn1 : GA.regDim (closedA c.data t hs1) I =
      GA.regDim (c.Atl.atlas t s1).atlas (I.image (cornerRefIdx c t hs1)) :=
    regDim_cornerRefIdx c t hs1 I
  have hdeg : GA.regDim (closedA c.data t hs0) I = GA.regDim (closedA c.data t hs1) I - 1 := by
    have h0 := (closedA c.data t hs0).regular_dimension I y0.val.val y0.val.property
    have h1 := (closedA c.data t hs1).regular_dimension I y1.val.val y1.val.property
    unfold GA.regDim
    change Int.toNat ((c.subB.atlas t u).baseStrata.dim ⟨s0, hs0⟩ +
        (GA.dimE (c.subB.atlas t u).atlas.lab I : ℤ)) =
      Int.toNat ((c.subB.atlas t u).baseStrata.dim ⟨s1, hs1⟩ +
        (GA.dimE (c.subB.atlas t u).atlas.lab I : ℤ)) - 1
    rw [hk1]
    have h0' : 0 ≤ (c.subB.atlas t u).baseStrata.dim ⟨s0, hs0⟩ +
        (GA.dimE (c.subB.atlas t u).atlas.lab I : ℤ) := h0.1
    omega
  -- Obstruction map `φ1` on `s1`
  let φ1 : C(GA.E (closedA c.data t hs1).lab I,
      GA.E (c.Atl.atlas t s1).atlas.lab (I.image (cornerRefIdx c t hs1))) :=
    obsIncl (closedA c.data t hs1).lab (c.Atl.atlas t s1).atlas.lab (cornerRefIdx c t hs1)
      (cornerRefIdx_injective c t hs1) (cornerRefIdx_labelAt c t hs1) I
  have hφ1c : ∀ v (a : ↥I),
      HEq (φ1 v ⟨cornerRefIdx c t hs1 a.1, Finset.mem_image_of_mem _ a.2⟩) (v a) :=
    fun v a => obsIncl_heq _ _ _ _ _ _ v a _
  have hφ1m : Set.MapsTo φ1 {0}ᶜ {0}ᶜ := by
    intro v hv h0
    apply hv
    apply obsIncl_injective _ _ _ (cornerRefIdx_injective c t hs1)
      (cornerRefIdx_labelAt c t hs1) I
    refine h0.trans ?_
    funext b
    obtain ⟨a, rfl⟩ := (inclEquiv (cornerRefIdx c t hs1)
      (cornerRefIdx_injective c t hs1) I).surjective b
    rw [obsIncl_apply]
    exact (map_zero _).symm
  have hd1 : GA.dimE (closedA c.data t hs1).lab I =
      GA.dimE (c.Atl.atlas t s1).atlas.lab (I.image (cornerRefIdx c t hs1)) :=
    dimE_cornerRefIdx c t hs1 I
  -- Abstract `K = I.image (cornerRefIdx c t hs0)` so `subst hK` identifies it with
  -- `(I.image (cornerRefIdx c t hs1)).image (restrIdx c.Atl.index hfi.1)`
  have hK_eq : I.image (cornerRefIdx c t hs0) =
      (I.image (cornerRefIdx c t hs1)).image (restrIdx c.Atl.index hfi.1) :=
    image_cornerRefIdx_restr c t hfi.1 hs1 hs0 I
  have haux : ∀ (K : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t s0))
      (hK : K = (I.image (cornerRefIdx c t hs1)).image (restrIdx c.Atl.index hfi.1))
      (mu0' : C((closedA c.data t hs0).charts.space I, (c.Atl.atlas t s0).atlas.charts.space K))
      (hmu0' : ∀ (y : (closedA c.data t hs0).charts.space I)
        (hl : (c.Atl.atlas t u).chartLevel (I.image (Resolution.incIdx c.e t u))
          (c.hc t u I y.val) ≤ ⟨s0, hs0⟩),
        HEq (mu0' y) (c.Atl.identification.restr t s0 u hs0
          (I.image (Resolution.incIdx c.e t u)) ⟨c.hc t u I y.val, hl⟩))
      (e0_reg' : (closedA c.data t hs0).Regular I ≃ₜ (c.Atl.atlas t s0).atlas.Regular K)
      (e0_bd' : GA.BoundaryRegular (closedA c.data t hs0) I ≃ₜ
        GA.BoundaryRegular (c.Atl.atlas t s0).atlas K)
      (he0_val' : ∀ z, (e0_reg' z).val = mu0' z.val)
      (he0_bd' : ∀ z, (e0_bd' z).val = e0_reg' z.val)
      (he0_bd_iff' : ∀ z : (closedA c.data t hs0).Regular I,
        z.val ∈ (closedA c.data t hs0).charts.bd I ↔ (e0_reg' z).val ∈ (c.Atl.atlas t s0).atlas.charts.bd K)
      (y0'' : (c.Atl.atlas t s0).atlas.Regular K)
      (hy0''_val : y0''.val = mu0' y0.val.val)
      (foot0' : GA.Foot (c.Atl.atlas t s0).atlas.transitions ∅ K y0''.val
        ((c.Atl.atlas t s0).atlas.base ⟨p, hx_lt.le⟩))
      (hy0'' : y0''.val ∈ (c.Atl.atlas t s0).atlas.charts.bd K)
      (φ0' : C(GA.E (closedA c.data t hs0).lab I, GA.E (c.Atl.atlas t s0).atlas.lab K))
      (hφ0c' : ∀ v (a : ↥I) (hm : restrIdx c.Atl.index hfi.1 (cornerRefIdx c t hs1 a.1) ∈ K),
        HEq (φ0' v ⟨_, hm⟩) (v a))
      (hφ0m' : Set.MapsTo φ0' {0}ᶜ {0}ᶜ)
      (hd0' : GA.dimE (closedA c.data t hs0).lab I = GA.dimE (c.Atl.atlas t s0).atlas.lab K)
      (χ0' : C(GA.BoundaryRegular (closedA c.data t hs0) I, GA.BoundaryRegular (c.Atl.atlas t s0).atlas K))
      (hχ0v' : ∀ z, (χ0' z).val.val = mu0' z.val.val)
      (hχ0m' : Set.MapsTo χ0' {y0}ᶜ {(⟨y0'', hy0''⟩ : GA.BoundaryRegular (c.Atl.atlas t s0).atlas K)}ᶜ)
      (hn0' : GA.regDim (closedA c.data t hs0) I = GA.regDim (c.Atl.atlas t s0).atlas K)
      (heq' : (boundaryLineMap _ _ χ0' y0.property hy0'' hχ0m' hn0').hom cz0 =
        c.ω.isOrientation t s0 K ⟨p, hx_lt.le⟩ y0'' foot0' g0 ((obsLineMap φ0' hφ0m' hd0').hom wz0)),
      ∃ c1 : GA.boundaryLine (closedA c.data t hs1) I y1.val y1.property c.R,
        RefBdValue (closedA c.data t hs1) c.R (c.Atl.atlas t s1).atlas
          (c.ω.O t s1) (c.ω.isOrientation t s1) (cornerRefIdx c t hs1) mu1
          ⟨p, hx_lt.le.trans hlt.le⟩ (r1 ⊗ₜ[ℤ] sec1 ⟨p, hx_lt.le.trans hlt.le⟩)
          I y1 w c1 ∧
        ∀ (v : GA.ObsLine (c.subB.atlas t u).atlas.lab (Finset.univ \ I) c.R)
          (α0 : (boundarySlicePair (closedA c.data t hs0) c.R I y0).homology
            (GA.regDim (closedA c.data t hs0) I - 1 +
              GA.dimE (c.subB.atlas t u).atlas.lab (Finset.univ \ I))),
          CornerReliefMatch (c.subB.atlas t u) (c.data.valid t u) c.R
            ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0
            (orientCross (closedA c.data t hs1) rfl c.R u1 I y1 (σ • c1) v)
            α0 →
          α0 = orientCross (closedA c.data t hs0) rfl c.R u0 I y0 c0 v := by
    intro K hK mu0' hmu0' e0_reg' e0_bd' he0_val' he0_bd' he0_bd_iff'
      y0'' hy0''_val foot0' hy0'' φ0' hφ0c' hφ0m' hd0' χ0' hχ0v' hχ0m' hn0' heq'
    subst hK
    let I' := I.image (cornerRefIdx c t hs1)
    let K0 := I'.image (restrIdx c.Atl.index hfi.1)
    let SA1 := c.Atl.atlas t s1
    let SA0 := c.Atl.atlas t s0
    let er := c.Atl.identification.restr t s0 s1 hfi.1 I'
    have hr := c.Atl.identification.restr_isRestriction t s0 s1 hfi.1
    -- Construct `j : SA0.atlas.Regular K0 → BoundaryRegular SA1.atlas I'`
    have hj_reg : ∀ z : SA0.atlas.Regular K0, (er.symm z.val).val ∈ SA1.atlas.charts.reg I' := fun z =>
      (hr.2.2.2.2.2.1 I' (er.symm z.val)).2 (show er (er.symm z.val) ∈ SA0.atlas.charts.reg K0 by
        rw [er.apply_symm_apply]; exact z.property)
    have hj_bd : ∀ z : SA0.atlas.Regular K0, (er.symm z.val).val ∈ SA1.atlas.charts.bd I' := by
      intro z
      rw [← SA1.chart_bd I']
      show SA1.chartLevel I' (er.symm z.val).val ∈ SA1.baseStrata.boundary
      rw [show SA1.baseStrata.boundary = {v | v.val < s1} by rw [c.Atl.baseStrata_eq t s1]; rfl]
      exact lt_of_le_of_lt (show (SA1.chartLevel I' (er.symm z.val).val).val ≤ s0 from
        (er.symm z.val).property) hlt
    let j : C(SA0.atlas.Regular K0, GA.BoundaryRegular SA1.atlas I') :=
      ⟨fun z => ⟨⟨(er.symm z.val).val, hj_reg z⟩, hj_bd z⟩,
        Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
          (er.symm.continuous.comp continuous_subtype_val)) _) _⟩
    have hjinj : Function.Injective j := by
      intro a b h
      have h1 : (er.symm a.val).val = (er.symm b.val).val :=
        congrArg (fun z : GA.BoundaryRegular SA1.atlas I' => z.val.val) h
      exact Subtype.ext (er.symm.injective (Subtype.ext h1))
    -- Construct `foot1` at `(j y0'').val.val`
    have hxc : (c.F.toFlowCategoryDiagram.stratification t).level p ≤ s1 := hx_lt.le.trans hfi.1
    have hclosed : SA1.baseStrata.level ⟨p, hxc⟩ ≤ ⟨s0, hfi.1⟩ := by
      have h : SA1.baseStrata = (c.F.toFlowCategoryDiagram.stratification t).restrictClosed s1 :=
        c.Atl.baseStrata_eq t s1
      rw [h]; exact hx_lt.le
    let xc : ↥(VA.closedStratum SA1.baseStrata ⟨s0, hfi.1⟩) := ⟨⟨p, hxc⟩, hclosed⟩
    have foot1 : GA.Foot SA1.atlas.transitions ∅ I' (j y0'').val.val (SA1.atlas.base ⟨p, hxc⟩) := by
      have hbase := hr.2.2.2.2.2.2.2.2.2.2 xc ⟨p, hx_lt.le⟩ rfl
      have transport : ∀ (K1 : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t s0))
          (_ : K1 = ∅) (a : SA0.atlas.charts.space K1) (b : SA0.atlas.charts.space ∅),
          HEq a b → GA.Foot SA0.atlas.transitions ∅ K0 y0''.val b →
            GA.Foot SA0.atlas.transitions K1 K0 y0''.val a := by
        intro K1 hK1 a b hab hf; subst hK1; rw [eq_of_heq hab]; exact hf
      have f0 := transport (Finset.image (restrIdx c.Atl.index hfi.1) ∅) (Finset.image_empty _)
        _ _ hbase foot0'
      have f1 : GA.Foot (SA1.closedStratumPre ⟨s0, hfi.1⟩).transitions ∅ I' (er.symm y0''.val)
          ((SA1.closedStratumPre ⟨s0, hfi.1⟩).base xc) := by
        refine (hr.2.2.2.2.2.2.2.1 ∅ I' (er.symm y0''.val) _).2 ?_
        erw [er.apply_symm_apply]; exact f0
      obtain ⟨h, z, hz⟩ := f1
      exact ⟨h, z, congrArg Subtype.val hz⟩
    -- Commutative square `j (e0_reg' z) = e1_bd (faceIncl ... z)` on all of `(closedA hs0).Regular I`
    let f0_face := faceIncl (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I
    have hsq : ∀ z : (closedA c.data t hs0).Regular I, j (e0_reg' z) = e1_bd (f0_face z) := by
      intro z
      refine Subtype.ext (Subtype.ext ?_)
      rw [he1_bd]
      change (er.symm (e0_reg' z).val).val = (e1_reg (f0_face z).val).val
      rw [he1_val]
      have hl0 : (c.Atl.atlas t u).chartLevel (I.image (Resolution.incIdx c.e t u))
          (c.hc t u I z.val.val) ≤ ⟨s0, hs0⟩ := by
        change ((c.Atl.atlas t u).chartLevel _ (c.hc t u I z.val.val)).1 ≤ s0
        rw [← c.level t u I z.val.val]; exact z.val.property
      have hl1 : (c.Atl.atlas t u).chartLevel (I.image (Resolution.incIdx c.e t u))
          (c.hc t u I z.val.val) ≤ ⟨s1, hs1⟩ := le_trans hl0 hfi.1
      have hlev_r1 : (c.Atl.atlas t s1).chartLevel
          ((I.image (Resolution.incIdx c.e t u)).image (restrIdx c.Atl.index hs1))
          (c.Atl.identification.restr t s1 u hs1 (I.image (Resolution.incIdx c.e t u))
            ⟨c.hc t u I z.val.val, hl1⟩) ≤ ⟨s0, hfi.1⟩ := by
        change ((c.Atl.atlas t s1).chartLevel _ _).1 ≤ s0
        rw [c.Atl.identification.restr_level t s1 u hs1]; exact hl0
      have htrans := c.Atl.identification.restr_trans t s0 s1 u hfi.1 hs1
        (I.image (Resolution.incIdx c.e t u)) (c.hc t u I z.val.val) hl0 hl1 hlev_r1
      have h0 := hmu0' z.val hl0
      have h1 := hmu1 I (f0_face z).val.val hl1
      have eI1 := image_cornerRefIdx_inc c t hs1 I
      have hmu1_cast : ∀ (J1 J2 : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t s1))
          (eJ : J1 = J2) (a : SA1.atlas.charts.space J1) (b : SA1.atlas.charts.space J2)
          (hab : HEq a b) (hb : SA1.chartLevel J2 b ≤ ⟨s0, hfi.1⟩)
          (w0 : SA0.atlas.charts.space (J1.image (restrIdx c.Atl.index hfi.1)))
          (hw0 : HEq w0 (c.Atl.identification.restr t s0 s1 hfi.1 J2 ⟨b, hb⟩)),
          ((c.Atl.identification.restr t s0 s1 hfi.1 J1).symm w0).val = a := by
        intro J1 J2 eJ a b hab hb w0 hw0
        subst eJ
        obtain rfl := eq_of_heq hab
        have hw0' : w0 = c.Atl.identification.restr t s0 s1 hfi.1 J1 ⟨a, hb⟩ := eq_of_heq hw0
        rw [hw0', Homeomorph.symm_apply_apply]
      exact hmu1_cast I' ((I.image (Resolution.incIdx c.e t u)).image (restrIdx c.Atl.index hs1))
        eI1 (mu1 I (f0_face z).val.val)
        (c.Atl.identification.restr t s1 u hs1 (I.image (Resolution.incIdx c.e t u))
          ⟨c.hc t u I z.val.val, hl1⟩)
        h1 hlev_r1 (e0_reg' z).val ((heq_of_eq (he0_val' z)).trans (h0.trans htrans))
    -- Note `e0_reg' y0.val = y0''` and `e1_bd y1 = j y0''`
    have hy0_eq : e0_reg' y0.val = y0'' := Subtype.ext ((he0_val' y0.val).trans hy0''_val.symm)
    have hy0_bd_eq : e0_bd' y0 = ⟨y0'', hy0''⟩ := Subtype.ext ((he0_bd' y0).trans hy0_eq)
    have hχ0_eq_e0 : χ0' = ⟨e0_bd', e0_bd'.continuous⟩ :=
      ContinuousMap.ext fun z => Subtype.ext (Subtype.ext ((hχ0v' z).trans ((he0_val' z.val).symm.trans (congrArg Subtype.val (he0_bd' z).symm))))
    have hy1_f0 : y1 = f0_face y0.val := Subtype.ext (Subtype.ext rfl)
    have hy1_eq : e1_bd y1 = j y0'' := by rw [hy1_f0, ← hsq y0.val, hy0_eq]
    -- Apply `c.ω.pinned.boundary_value`
    obtain ⟨φ10, hobs, hpush⟩ := face_obs (closedA c.data t hs0).lab
      SA1.atlas.lab SA0.atlas.lab (cornerRefIdx c t hs1) (restrIdx c.Atl.index hfi.1)
      hr.1 hr.2.1 I φ1 hφ1c φ0' hφ0c' hφ1m hφ0m' hd1 hd0' wz0
    let v0 : GA.chartLine SA0.atlas K0 y0'' ℤ :=
      c.ω.isOrientation t s0 K0 ⟨p, hx_lt.le⟩ y0'' foot0' g0 ((obsLineMap φ0' hφ0m' hd0').hom wz0)
    let v1 : GA.chartLine SA1.atlas I' (j y0'').val ℤ :=
      c.ω.isOrientation t s1 I' ⟨p, hxc⟩ (j y0'').val foot1 g1' ((obsLineMap φ1 hφ1m hd1).hom wz0)
    have HG : GermBoundary j y0'' v0 v1 := by
      have hpin := c.ω.pinned.boundary_value t s1 s0 hfi p hx_lt.le I' y0'' foot0'
        j hjinj (fun _ => by rw [c.ω.identification_eq]; rfl) foot1 φ10 hobs g1'
        ((obsLineMap φ1 hφ1m hd1).hom wz0) ((obsLineMap φ0' hφ0m' hd0').hom wz0) hpush
      rwa [hg1'] at hpin
    -- Integral relief datum `D0` at `y0` on `closedA hs0`
    obtain ⟨D0⟩ := exists_datum_bd (closedA c.data t hs0) I y0
    obtain ⟨k0, ha0_Z_y0⟩ := clBd_surj (closedA c.data t hs0) I y0 D0 cz0
    let a0_Z : singularChain ℤ ↥(bdSet (closedA c.data t hs0) I) (GA.regDim (closedA c.data t hs0) I - 1) :=
      k0 • D0.a
    let b0_Z : singularChain ℤ ((closedA c.data t hs0).Regular I) (GA.regDim (closedA c.data t hs0) I) :=
      k0 • D0.b
    have hdata0_Z : Data (GA.regDim (closedA c.data t hs0) I) (D0.W : Set _) a0_Z b0_Z :=
      data_mono (fun x hx => D0.hKNg (D0.hWK hx)) (data_smul k0 D0.data)
    -- Integral relief datum `D1` at `y1` on `closedA hs1` and pullback `cz1` of `v1`
    obtain ⟨D1⟩ := exists_datum_bd (closedA c.data t hs1) I y1
    have he1_bd_m : Set.MapsTo (⟨e1_bd, e1_bd.continuous⟩ : C(_, _)) ({y1}ᶜ : Set _) ({j y0''}ᶜ : Set _) :=
      fun _ hz he => hz (e1_bd.injective (he.trans hy1_eq.symm))
    obtain ⟨c1_bd, cz1, hc1_bd, hcz1_bd, hcz1_map⟩ :=
      pull_bd_line (closedA c.data t hs1) SA1.atlas I I' e1_bd y1 (j y0'') hy1_eq hn1 v1
    obtain ⟨k1, ha1_Z_y1'⟩ := clBd_surj (closedA c.data t hs1) I y1 D1 cz1
    have ha1_Z_y1 : clBd (closedA c.data t hs1) ℤ I y1 (k1 • D1.a) = c1_bd :=
      ha1_Z_y1'.trans hcz1_bd
    let a1_Z : singularChain ℤ ↥(bdSet (closedA c.data t hs1) I) (GA.regDim (closedA c.data t hs1) I - 1) :=
      k1 • D1.a
    let b1_Z : singularChain ℤ ((closedA c.data t hs1).Regular I) (GA.regDim (closedA c.data t hs1) I) :=
      k1 • D1.b
    have hdata1_Z : Data (GA.regDim (closedA c.data t hs1) I) (D1.W : Set _) a1_Z b1_Z :=
      data_mono (fun x hx => D1.hKNg (D1.hWK hx)) (data_smul k1 D1.data)
    have hdata0_K : Data (GA.regDim (closedA c.data t hs0) I) D0.K a0_Z b0_Z :=
      data_mono D0.hKNg (data_smul k0 D0.data)
    have hdata1_K : Data (GA.regDim (closedA c.data t hs1) I) D1.K a1_Z b1_Z :=
      data_mono D1.hKNg (data_smul k1 D1.data)
    have hv0_eq : (eqToHom (GA.chartLine_of_bd SA0.atlas K0 y0'' hy0'' ℤ)).hom v0 =
        castL (R := ℤ) (⟨y0'', hy0''⟩ : ↥(bdSet SA0.atlas K0)) (congrArg (· - 1) hn0')
          (HA.pointMap ℤ (y0 : ↥(bdSet (closedA c.data t hs0) I))
            (⟨y0'', hy0''⟩ : ↥(bdSet SA0.atlas K0))
            (GA.regDim (closedA c.data t hs0) I - 1)
            (bdMap e0_bd')
            (fun _ hz h => hz (e0_bd'.injective (h.trans (Subtype.ext ((he0_bd' y0).trans hy0_eq)).symm)))
            (cl ℤ ({(y0 : ↥(bdSet (closedA c.data t hs0) I))}ᶜ : Set ↥(bdSet (closedA c.data t hs0) I))
              (GA.regDim (closedA c.data t hs0) I - 1) a0_Z)) := by
      have heq'' : (boundaryLineMap (closedA c.data t hs0) SA0.atlas (bdMap e0_bd') y0.property hy0''
          (fun _ hz h => hz (e0_bd'.injective (h.trans (Subtype.ext ((he0_bd' y0).trans hy0_eq)).symm)))
          hn0').hom cz0 = v0 := by
        subst hχ0_eq_e0; exact heq'
      exact hv0_of_clBd (closedA c.data t hs0) SA0.atlas I K0 y0 ⟨y0'', hy0''⟩ (bdMap e0_bd')
        (fun _ hz h => hz (e0_bd'.injective (h.trans (Subtype.ext ((he0_bd' y0).trans hy0_eq)).symm)))
        hn0' cz0 v0 heq'' a0_Z ha0_Z_y0
    have hv1_eq : (eqToHom (GA.chartLine_of_bd SA1.atlas I' (j y0'').val (j y0'').property ℤ)).hom v1 =
        castL (R := ℤ) (j y0'' : ↥(bdSet SA1.atlas I')) (congrArg (· - 1) hn1)
          (HA.pointMap ℤ (y1 : ↥(bdSet (closedA c.data t hs1) I))
            (j y0'' : ↥(bdSet SA1.atlas I')) (GA.regDim (closedA c.data t hs1) I - 1)
            (bdMap e1_bd) he1_bd_m
            (cl ℤ ({(y1 : ↥(bdSet (closedA c.data t hs1) I))}ᶜ : Set ↥(bdSet (closedA c.data t hs1) I))
              (GA.regDim (closedA c.data t hs1) I - 1) a1_Z)) :=
      (hc1_bd a1_Z ha1_Z_y1 he1_bd_m).symm
    have hgerm_Z := germ_transfer_Z (closedA c.data t hs0) (closedA c.data t hs1)
      SA0.atlas SA1.atlas I I K0 I'
      e0_reg' e0_bd' he0_bd' he0_bd_iff' e1_reg e1_bd he1_bd
      f0_face j hjinj hsq hn0' hn1 hdeg y0 y1 y0'' hy0'' hy0_eq hy1_eq v0 v1 HG
      D0.W D0.K D0.hK D0.hWK D0.hzW a0_Z b0_Z hdata0_K hv0_eq
      D1.W D1.K D1.hK D1.hWK D1.hzW a1_Z b1_Z hdata1_K hv1_eq
    -- Base-change to `c.R` and scale by `r`
    obtain ⟨U, hy0U, hUW, hgerm_Z'⟩ := hgerm_Z
    let cR1 : GA.boundaryLine (closedA c.data t hs1) I y1.val y1.property c.R :=
      clBd (closedA c.data t hs1) c.R I y1
        (VA.absCoeff ℤ c.R (GA.regDim (closedA c.data t hs1) I - 1) a1_Z)
    have hcR1 : GA.IsCoeffClass c.R
        ({(⟨y1.val, y1.property⟩ : GA.BoundaryRegular (closedA c.data t hs1) I)}ᶜ : Set _)
        (GA.regDim (closedA c.data t hs1) I - 1)
        ((eqToHom (GA.chartLine_of_bd (closedA c.data t hs1) I y1.val y1.property ℤ)).hom cz1) cR1 := by
      have h := absCoeff_isCoeffClass_bd (closedA c.data t hs1) c.R I y1 a1_Z
        (data_relB hdata1_Z y1 D1.hzW)
      rwa [ha1_Z_y1, ← hcz1_bd] at h
    let c1 : GA.boundaryLine (closedA c.data t hs1) I y1.val y1.property c.R := (σ * r) • cR1
    have hbase1 : (j y0'').val.val = mu1 I y1.val.val := by
      rw [← hy1_eq, he1_bd, he1_val]
    have hRef1 : RefBdValue (closedA c.data t hs1) c.R SA1.atlas (c.ω.O t s1)
        (c.ω.isOrientation t s1) (cornerRefIdx c t hs1) mu1 ⟨p, hxc⟩
        (r1 ⊗ₜ[ℤ] sec1 ⟨p, hxc⟩) I y1 w c1 :=
      ⟨g1', σ * r, hsr1, (j y0'').val, hbase1, foot1, (j y0'').property,
        φ1, hφ1c, hφ1m, hd1, ⟨e1_bd, e1_bd.continuous⟩, fun z => (he1_bd z).symm ▸ he1_val z.val,
        he1_bd_m, hn1, wz0, cz1, cR1, hcz1_map he1_bd_m, hw, hcR1, rfl⟩
    refine ⟨c1, hRef1, fun v α0 hrel => ?_⟩
    exact proved_step_R (c.subB.atlas t u) (c.data.valid t u) c.R
      ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt (fun r h1 h2 => h1.ne' (hcov r h1.le h2)) hk1 u1 u0 σ r hσ I y0 c0 cR0 hcc0
      cR1 cz0 hcR0 hdeg U hy0U a0_Z b0_Z (data_mono hUW hdata0_Z) ha0_Z_y0
      a1_Z (data_relB hdata1_Z y1 D1.hzW) rfl hgerm_Z' v α0 hrel
  exact haux (I.image (cornerRefIdx c t hs0)) hK_eq (mu0 I) (hmu0_ref I)
    e0_reg e0_bd he0_val he0_bd he0_bd_iff y0' hy0'_val foot0 hy0'
    φ0 (fun v a _ => hφ0c v a) hφ0m hd0 χ0 hχ0v hχ0m hn0 heq0

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.Orient

end
