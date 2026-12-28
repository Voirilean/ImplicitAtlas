import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.AugChase
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Global
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Export
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Main

/-!
# The class of a first order cycle of the augmented boundary chains

A degree one cycle of the augmented boundary cochains is, up to a coboundary, supported below the
top stratum, and a cycle below the top stratum with zero residues on all codimension one strata is
a coboundary.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 600000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

section Inclusion

variable {R : Type} [CommRing R] {V T : Type} [PartialOrder V] [Fintype V] [PartialOrder T]
  [Fintype T] (F : Diagram R V) (e : T ↪o V)

private theorem inclSum_gen' (q : ℤ) (p : ℕ) (σ : BarFlag T p)
    (x : (flagValue (restrictDiagram F e) σ).X (q + (p : ℤ))) :
    inclSum F e q (flagSumIn (restrictDiagram F e) p q
        (flagIn (restrictDiagram F e) p (q + (p : ℤ)) σ x)) =
      flagSumIn F p q (flagIn F p (q + (p : ℤ)) (σ.trans e) x) := by
  simp only [inclSum, flagSumIn, flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

private theorem inclSum_flagD' (q : ℤ) (x : flagSum (restrictDiagram F e) q) :
    flagD F q (inclSum F e q x) = inclSum F e (q + 1) (flagD (restrictDiagram F e) q x) := by
  have key : (flagD F q).comp (inclSum F e q) =
      (inclSum F e (q + 1)).comp (flagD (restrictDiagram F e) q) := by
    refine DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ =>
      LinearMap.ext fun y => ?_
    show flagD F q (inclSum F e q (flagSumIn _ p q (flagIn _ p _ σ y))) =
      inclSum F e (q + 1) (flagD _ q (flagSumIn _ p q (flagIn _ p _ σ y)))
    cases p with
    | zero =>
      rw [inclSum_gen', flagD_zero_in, flagD_zero_in, flagInternal_in, flagInternal_in,
        inclSum_gen']
      rfl
    | succ p =>
      rw [inclSum_gen', flagD_succ_in, flagD_succ_in, map_add, map_smul,
        flagInternal_in, flagInternal_in, inclSum_gen',
        flagHStep_in F p (flag_succ_eq q p), flagHStep_in (restrictDiagram F e) p (flag_succ_eq q p),
        map_sum, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, map_smul, inclSum_gen']
      rfl
  exact LinearMap.congr_fun key x

end Inclusion

private theorem add_sub_cancel_identity {M : Type} [AddCommGroup M] (m i a b : M) :
    m = i + (m + a + b - i - a - b) := by
  abel

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

theorem exists_incl (μ : flagSum (bdDiag (c.coh t)) 1)
    (hμ : (HA.totalDiagram (bdDiag (c.coh t))).d 1 2 μ = 0) :
    ∃ (κ : flagSum (c.below t h) (0 + 1)) (w : flagSum (bdDiag (c.coh t)) 0),
      flagD (c.below t h) (0 + 1) κ = 0 ∧
        (μ : flagSum (bdDiag (c.coh t)) (0 + 1)) =
          c.incl t h (0 + 1) κ + flagD (bdDiag (c.coh t)) 0 w := by
  have hs := c.codim_top t h
  have hq := (ImplicitAtlas.Full.FA.AugmentedCoherence.quasiIso c.data t (c.coh t)
    (c.oc t)).1 (c.top t h) hs
  obtain ⟨m, hm, v, hv⟩ := ImplicitAtlas.Full.HA.PureGluingProof.surj_of_bijective
    (bdTop (c.coh t) (c.top t h) hs) 1 (hq.2 1) μ hμ
  obtain ⟨x, hx, w, hw⟩ := exists_augTop c t h m hm
  obtain ⟨c0, hc0⟩ := ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Residue.topCone_proved
    (R := c.R) (S := c.F.X.Strata t) (bdDiag (c.coh t)) (c.top t h) (le_topS c t h) 0 x hx
  have hbd : (bdTerm c.data t (le_refl (c.top t h))) = bdV c.data t (le_refl (c.top t h)) :=
    bdTerm_top c.data t (le_refl (c.top t h)) ⟨hs, hs⟩
  set E : bdV c.data t (le_refl (c.top t h)) ⟶
      (bdDiag (c.coh t)).obj (c.top t h) (c.top t h) le_rfl := eqToHom hbd.symm with hE
  have hv' : vertexInclAux (bdDiag (c.coh t)) (c.top t h) 1 (E.f 1 m) =
      μ + (show flagSum (bdDiag (c.coh t)) 1 from flagD (bdDiag (c.coh t)) 0 v) := by
    refine Eq.trans ?_ (hv.trans (congrArg (fun z : flagSum (bdDiag (c.coh t)) 1 => μ + z)
      (tot_d c (bdDiag (c.coh t)) 0 v)))
    rfl
  have h1 : augTop (bdDiag (c.coh t)) (c.top t h) (le_topS c t h) 1 x =
      E.f 1 m + ((bdDiag (c.coh t)).obj (c.top t h) (c.top t h) le_rfl).d 0 1 (E.f 0 w) := by
    have e1 := congrArg (fun z => E.f 1 z) hw
    have e2 := ConcreteCategory.congr_hom (E.comm 0 1) w
    refine (eqToHom_cancel_f c hbd 1 _).symm.trans (e1.trans ?_)
    change E.f 1 (m + (bdV c.data t (le_refl (c.top t h))).d 0 1 w) = _
    rw [map_add]
    exact congrArg (E.f 1 m + ·) e2.symm
  have h2 : vertexInclAux (bdDiag (c.coh t)) (c.top t h) 1
        (((bdDiag (c.coh t)).obj (c.top t h) (c.top t h) le_rfl).d 0 1 (E.f 0 w)) =
      flagD (bdDiag (c.coh t)) 0 (vertexInclAux (bdDiag (c.coh t)) (c.top t h) 0 (E.f 0 w)) := by
    have e3 := ConcreteCategory.congr_hom
      ((HA.vertexIncl (bdDiag (c.coh t)) (c.top t h)).comm 0 1) (E.f 0 w)
    exact e3.symm.trans (tot_d c (bdDiag (c.coh t)) 0 _)
  refine ⟨flagSumMap (extHom (bdDiag (c.coh t)) (c.top t h) (le_topS c t h)) 1 x,
    c0 - (show flagSum (bdDiag (c.coh t)) 0 from v) -
      vertexInclAux (bdDiag (c.coh t)) (c.top t h) 0 (E.f 0 w), ?_, ?_⟩
  · have e4 := ConcreteCategory.congr_hom ((HA.totalMap (extHom (bdDiag (c.coh t)) (c.top t h)
      (le_topS c t h))).comm 1 2) x
    change (HA.totalDiagram (c.below t h)).d 1 (1+1)
        (flagSumMap (extHom (bdDiag (c.coh t)) (c.top t h) (le_topS c t h)) 1 x) =
      flagSumMap (extHom (bdDiag (c.coh t)) (c.top t h) (le_topS c t h)) 2
        ((HA.totalDiagram (firstDiagram (topG c t h))).d 1 (1+1) x) at e4
    rw [tot_d, tot_d, hx, map_zero] at e4
    exact e4
  · change μ = inclSum (bdDiag (c.coh t)) (belowTop (c.top t h)) 1
        (flagSumMap (extHom (bdDiag (c.coh t)) (c.top t h) (le_topS c t h)) 1 x) +
      (show flagSum (bdDiag (c.coh t)) 1 from flagD (bdDiag (c.coh t)) 0
        (c0 - (show flagSum (bdDiag (c.coh t)) 0 from v) -
          vertexInclAux (bdDiag (c.coh t)) (c.top t h) 0 (E.f 0 w)))
    have hc1 : flagD (bdDiag (c.coh t)) 0 c0 =
        vertexInclAux (bdDiag (c.coh t)) (c.top t h) 1
          (augTop (bdDiag (c.coh t)) (c.top t h) (le_topS c t h) 1 x) -
        inclSum (bdDiag (c.coh t)) (belowTop (c.top t h)) 1
          (flagSumMap (extHom (bdDiag (c.coh t)) (c.top t h) (le_topS c t h)) 1 x) := hc0
    rw [h1, map_add, hv', h2] at hc1
    rw [map_sub, map_sub, hc1]
    exact add_sub_cancel_identity _ _ _ _

/-- The export (E1): every degree one cocycle of the boundary comes from below the top stratum. -/
theorem inclSurjective : InclSurjectiveStatement :=
  fun c t h μ hμ => exists_incl c t h μ hμ

/-- The class of a first order cycle of the augmented boundary chains comes from below the top
stratum, and is jointly determined by its residues on the codimension one strata. -/
theorem proved : StratumClassStatement :=
  fun c t h => ⟨fun μ hμ => exists_incl c t h μ hμ,
    fun κ hκ hres => exists_flagD_of_residueZero c t h κ hκ hres⟩

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
