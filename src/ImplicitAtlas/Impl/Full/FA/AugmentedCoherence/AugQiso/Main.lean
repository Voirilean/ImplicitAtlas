import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Enlarge
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Diagrams
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Reduce.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.Filtration.Proof

/-!
# Pardon (7.3.5): the top terms of the augmented diagrams

The inclusions of the top terms into the augmented homotopy colimits are quasi-isomorphisms.
Every structure map decreasing the upper stratum is a quasi-isomorphism: for the virtual cochain
diagrams this is `AugQiso.extendMap_quasiIso`, for the obstruction diagram `obsMap_quasiIso`.
-/

noncomputable section

open CategoryTheory

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.HocolimFiltration

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

section Algebra

variable {R : Type} [CommRing R]

theorem isQuasiIso_comp' {K L M : HA.ComplexOf R} {f : K ⟶ L} {g : L ⟶ M}
    (hf : HA.isQuasiIso f) (hg : HA.isQuasiIso g) : HA.isQuasiIso (f ≫ g) := by
  intro q
  have e := HomologicalComplex.homologyMap_comp f g q
  rw [e]
  exact (hg q).comp (hf q)

theorem isQuasiIso_id' (K : HA.ComplexOf R) : HA.isQuasiIso (𝟙 K) := fun q => by
  rw [HomologicalComplex.homologyMap_id]
  exact Function.bijective_id

theorem isQuasiIso_of_isIso' {K L : HA.ComplexOf R} (f : K ⟶ L) [IsIso f] :
    HA.isQuasiIso f := fun q =>
  ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap f q)

theorem isQuasiIso_eqToHom' {K L : HA.ComplexOf R} (e : K = L) :
    HA.isQuasiIso (eqToHom e) :=
  isQuasiIso_of_isIso' _

theorem isQuasiIso_toShift (k : ℤ) (hk : k = 0) (C : HA.ComplexOf R) :
    HA.isQuasiIso (toShift k hk C) := by
  have : ∀ q, IsIso ((toShift k hk C).f q) := fun q => by
    change IsIso (C.XIsoOfEq (show q = q - k by omega)).hom
    infer_instance
  have : IsIso (toShift k hk C) := HomologicalComplex.Hom.isIso_of_components _
  exact isQuasiIso_of_isIso' _

theorem isQuasiIso_shiftMap {C D : HA.ComplexOf R} (f : C ⟶ D) (k : ℤ)
    (hf : HA.isQuasiIso f) : HA.isQuasiIso (shiftMap f k) := by
  apply quasiIso_of_coneExact
  intro p q r s hp hq hr a b ha hab
  exact coneExact_of_quasiIso f hf (p - k) (q - k) (r - k) (s - k) (by omega) (by omega)
    (by omega) a b ha hab

end Algebra

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]

theorem relMap_shrink_quasiIso (data : AugmentationData A R) (t : FlowTriple P)
    {a b b' : D.X.Strata t} (h : a ≤ b) (h' : a ≤ b') (r : b' ≤ b) :
    HA.isQuasiIso (relMap data t h h' le_rfl r) := by
  unfold relMap
  refine isQuasiIso_comp' (isQuasiIso_shiftMap _ _
    (AugQiso.extendMap_quasiIso data t (le_rfl.trans h') r)) ?_
  rw [pushMap_self]
  exact isQuasiIso_id' _

theorem quasiIso (data : AugmentationData A R) (t : FlowTriple P) (coh : Coherent data t)
    (oc : ObsCoherent data t) :
    AugmentedQuasiIsoStatement coh ∧
      ∀ (s : D.X.Strata t), s.codim = 0 → HA.isQuasiIso (HA.vertexIncl (obsDiag oc) s) := by
  have htop : ∀ s : D.X.Strata t, s.codim = 0 → ∀ a, a ≤ s := fun s hs a => by
    have ht : D.X.Supp t := (FModule.Strata.nonempty_iff D.X t).1 ⟨s⟩
    rw [(FModule.Strata.codim_eq_zero_iff D.X t ht s).1 hs]
    exact FModule.Strata.le_top D.X t ht a
  have hrel : HA.RightShrinkQuasiIso (relDiag coh) := fun h h' r =>
    relMap_shrink_quasiIso data t h h' r
  have hbd : HA.RightShrinkQuasiIso (bdDiag coh) := by
    intro a b b' h h' r
    change HA.isQuasiIso (bdMap data t h h' le_rfl r)
    by_cases hcd : IsTopPair a b'
    · have hab : IsTopPair a b := by
        refine ⟨hcd.1, ?_⟩
        have h1 := FModule.Strata.codim_antitone r
        have := hcd.2
        omega
      rw [bdMap, dif_pos hcd, dif_pos hab]
      exact isQuasiIso_eqToHom' _
    · rw [bdMap, dif_neg hcd]
      exact isQuasiIso_comp' (isQuasiIso_eqToHom' _)
        (isQuasiIso_comp' (relMap_shrink_quasiIso data t h h' r) (isQuasiIso_eqToHom' _))
  refine ⟨fun s hs => ⟨?_, ?_⟩, fun s hs => ?_⟩
  · exact isQuasiIso_comp' (isQuasiIso_toShift _ _ _)
      (vertexIncl_quasiIso (relDiag coh) s (htop s hs) hrel)
  · exact isQuasiIso_comp' (isQuasiIso_eqToHom' _)
      (vertexIncl_quasiIso (bdDiag coh) s (htop s hs) hbd)
  · exact vertexIncl_quasiIso (obsDiag oc) s (htop s hs)
      (fun h h' r => RegularMatrixCoefficient.obsMap_quasiIso data t r)

end ImplicitAtlas.Full.FA.AugmentedCoherence
