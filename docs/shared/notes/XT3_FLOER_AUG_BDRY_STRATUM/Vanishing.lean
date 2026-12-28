import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Orient
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Compare.Basic

/-!
# Vanishing of the negative virtual cohomology of the closed strata

The compact Čech comparison (4.3.17)–(4.3.18) identifies `H^q` with `Ȟ^q(X; H⁰)`, which is
zero for `q < 0`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Classical DirectSum

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

theorem subsingleton_of_isZero' {R : Type} [CommRing R] {M : ModuleCat.{0} R} (h : IsZero M) :
    Subsingleton M := by
  have e : (𝟙 M) = 0 := h.eq_of_src _ _
  refine ⟨fun a b => ?_⟩
  have ha := congrArg (fun f : M ⟶ M => f.hom a) e
  have hb := congrArg (fun f : M ⟶ M => f.hom b) e
  simp only [ModuleCat.hom_id, LinearMap.id_coe, id_eq, ModuleCat.hom_zero, LinearMap.zero_apply]
    at ha hb
  rw [ha, hb]

section Comparison

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem compactCechH_zero_subsingleton (F : HA.KComplex R X) (q : ℤ) (hq : q < 0) :
    Subsingleton (HA.compactCechH (HA.CompactCech.zeroKComplex F) q) := by
  have hS : Subsingleton (HA.sumCovers (HA.CompactCech.zeroKComplex F) q) := by
    refine ⟨fun a b => DFinsupp.ext fun U => ?_⟩
    have : Subsingleton ((HA.compactTotal U.2 (HA.CompactCech.zeroKComplex F)).homology q) := by
      have hX : IsZero ((HA.compactTotal U.2 (HA.CompactCech.zeroKComplex F)).X q) := by
        have : Subsingleton (HA.CompactCech.CechGraded U.2 (HA.CompactCech.zeroKComplex F) q) := by
          refine ⟨fun x y => funext fun p => funext fun S => ?_⟩
          have h0 : IsZero (((HA.CompactCech.zeroKComplex F).obj (U.2.overlap S.val)).X (q - (p : ℤ))) :=
            HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
          exact (subsingleton_of_isZero' h0).elim _ _
        exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (HA.CompactCech.CechGraded U.2 (HA.CompactCech.zeroKComplex F) q))
      exact subsingleton_of_isZero'
        (ShortComplex.isZero_homology_of_isZero_X₂ _ hX)
    exact Subsingleton.elim _ _
  exact (Submodule.mkQ_surjective _).subsingleton

/-- A complex of `K`-presheaves satisfying the comparison has no negative global cohomology. -/
theorem subsingleton_homology_of_comparison (F : HA.KComplex R X) (hF : HA.comparison F)
    (q : ℤ) (hq : q < 0) :
    Subsingleton ((F.obj ⟨Set.univ, isCompact_univ⟩).homology q) := by
  have h0 := compactCechH_zero_subsingleton F q hq
  obtain ⟨ha, ht, hz⟩ := hF q
  have h1 : Subsingleton (HA.compactCechH (HA.CompactCech.truncKComplex F) q) := hz.surjective.subsingleton
  have h2 : Subsingleton (HA.compactCechH F q) := ht.injective.subsingleton
  exact ha.injective.subsingleton

end Comparison

/-- `H^q_vir(X_{≤ s} rel ∂; A_{≥ u}) = 0` for `q < 0`. -/
theorem relV_subsingleton (c : GeomContext) (t : FlowTriple c.P) {s u : c.F.X.Strata t}
    (h : s ≤ u) (q : ℤ) (hq : q < 0) : Subsingleton ((relV c.data t h).homology q) := by
  have H := (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Compare.proved
    (closedA c.data t h) c.R (c.data.units t u)).1 (locallyOrientable_closedA c t h)
  exact subsingleton_homology_of_comparison _ H.2.2.2 q hq

/-- Cycles of negative degree in `C_vir(X_{≤ s} rel ∂; A_{≥ u})` are boundaries. -/
theorem relV_exact (c : GeomContext) (t : FlowTriple c.P) {s u : c.F.X.Strata t}
    (h : s ≤ u) (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (hj : j < 0)
    (z : (relV c.data t h).X j) (hz : ((relV c.data t h).d j k).hom z = 0) :
    ∃ y : (relV c.data t h).X i, ((relV c.data t h).d i j).hom y = z := by
  have hs := relV_subsingleton c t h j hj
  have hz0 : IsZero ((relV c.data t h).homology j) :=
    ModuleCat.isZero_of_subsingleton _
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ i j k (by simp; omega) (by simp; omega),
    ShortComplex.moduleCat_exact_iff] at hz0
  exact hz0 z hz

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
