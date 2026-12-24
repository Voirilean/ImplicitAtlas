import Mathlib

/-!
# Element-level criteria for cohomology of complexes of modules

Cycles, cohomology classes and boundaries of a cochain complex of `R`-modules, and the two-way
translation between bijectivity of the map on cohomology and the usual element conditions.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.SelfProof

variable {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat.{0} R) ℤ}

private theorem next_of (j k : ℤ) (h : j + 1 = k) : (ComplexShape.up ℤ).next j = k :=
  (ComplexShape.up ℤ).next_eq' h

private theorem prev_of (i j : ℤ) (h : i + 1 = j) : (ComplexShape.up ℤ).prev j = i :=
  (ComplexShape.up ℤ).prev_eq' h

theorem iCycles_inj (j : ℤ) : Function.Injective (K.iCycles j).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem homologyπ_surj (j : ℤ) : Function.Surjective (K.homologyπ j).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem d_iCycles (j k : ℤ) (c : K.cycles j) : K.d j k ((K.iCycles j).hom c) = 0 :=
  congrArg (fun f : K.cycles j ⟶ K.X k => f.hom c) (K.iCycles_d j k)

/-- The cycle defined by a cocycle. -/
def mkCyc (j k : ℤ) (h : j + 1 = k) (z : K.X j) (hz : K.d j k z = 0) : K.cycles j :=
  (K.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X j) z)) k (next_of j k h)
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change K.d j k ((1 : R) • z) = 0
      rw [one_smul]
      exact hz)).hom (1 : R)

theorem iCycles_mkCyc (j k : ℤ) (h : j + 1 = k) (z : K.X j) (hz : K.d j k z = 0) :
    (K.iCycles j).hom (mkCyc j k h z hz) = z := by
  have := congrArg (fun f : ModuleCat.of R R ⟶ K.X j => f.hom (1 : R))
    (K.liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X j) z)) k (next_of j k h)
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        change K.d j k ((1 : R) • z) = 0
        rw [one_smul]
        exact hz))
  refine this.trans ?_
  change (1 : R) • z = z
  exact one_smul _ _

theorem homologyπ_eq_zero_iff (i j : ℤ) (h : i + 1 = j) (c : K.cycles j) :
    (K.homologyπ j).hom c = 0 ↔ ∃ x : K.X i, (K.iCycles j).hom c = K.d i j x := by
  have hi := prev_of i j h
  have ex : (ShortComplex.mk (K.toCycles i j) (K.homologyπ j)
      (K.toCycles_comp_homologyπ i j)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel i j hi)
  have hc : ∀ x : K.X i, (K.iCycles j).hom ((K.toCycles i j).hom x) = K.d i j x := fun x =>
    congrArg (fun f : K.X i ⟶ K.X j => f.hom x) (K.toCycles_i i j)
  constructor
  · intro h0
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex c h0
    refine ⟨x, ?_⟩
    rw [← hc x]
    exact congrArg (K.iCycles j).hom hx.symm
  · rintro ⟨x, hx⟩
    have : c = (K.toCycles i j).hom x := iCycles_inj j (by rw [hc]; exact hx)
    rw [this]
    exact congrArg (fun f : K.X i ⟶ K.homology j => f.hom x) (K.toCycles_comp_homologyπ i j)

theorem exists_mkCyc (j k : ℤ) (h : j + 1 = k) (s : K.homology j) :
    ∃ (z : K.X j) (hz : K.d j k z = 0), s = (K.homologyπ j).hom (mkCyc j k h z hz) := by
  obtain ⟨c, rfl⟩ := homologyπ_surj j s
  refine ⟨(K.iCycles j).hom c, d_iCycles j k c, ?_⟩
  congr 1
  exact iCycles_inj j (iCycles_mkCyc _ _ _ _ _).symm

theorem map_cocycle (f : K ⟶ L) (j k : ℤ) (z : K.X j) (hz : K.d j k z = 0) :
    L.d j k (f.f j z) = 0 := by
  have := congrArg (fun g : K.X j ⟶ L.X k => g.hom z) (f.comm j k)
  change L.d j k (f.f j z) = f.f k (K.d j k z) at this
  rw [this, hz, map_zero]

theorem homologyMap_mkCyc (f : K ⟶ L) (j k : ℤ) (h : j + 1 = k) (z : K.X j)
    (hz : K.d j k z = 0) :
    (HomologicalComplex.homologyMap f j).hom ((K.homologyπ j).hom (mkCyc j k h z hz)) =
      (L.homologyπ j).hom (mkCyc j k h (f.f j z) (map_cocycle f j k z hz)) := by
  have h1 := congrArg (fun g : K.cycles j ⟶ L.homology j => g.hom (mkCyc j k h z hz))
    (HomologicalComplex.homologyπ_naturality f j)
  refine h1.trans ?_
  change (L.homologyπ j).hom ((HomologicalComplex.cyclesMap f j).hom (mkCyc j k h z hz)) = _
  congr 1
  apply iCycles_inj j
  rw [iCycles_mkCyc]
  have h2 := congrArg (fun g : K.cycles j ⟶ L.X j => g.hom (mkCyc j k h z hz))
    (HomologicalComplex.cyclesMap_i f j)
  refine h2.trans ?_
  change f.f j ((K.iCycles j).hom (mkCyc j k h z hz)) = _
  rw [iCycles_mkCyc]

/-- Bijectivity on cohomology from the two element conditions. -/
theorem homologyMap_bijective_of_elements (f : K ⟶ L) (i j k : ℤ) (hij : i + 1 = j)
    (hjk : j + 1 = k)
    (hinj : ∀ z : K.X j, K.d j k z = 0 → (∃ x : L.X i, L.d i j x = f.f j z) →
      ∃ y : K.X i, K.d i j y = z)
    (hsurj : ∀ x : L.X j, L.d j k x = 0 →
      ∃ (y : K.X j) (x' : L.X i), K.d j k y = 0 ∧ L.d i j x' + f.f j y = x) :
    Function.Bijective (HomologicalComplex.homologyMap f j).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    obtain ⟨z, hz, rfl⟩ := exists_mkCyc j k hjk s
    rw [homologyMap_mkCyc, homologyπ_eq_zero_iff i j hij] at hs
    obtain ⟨x, hx⟩ := hs
    rw [iCycles_mkCyc] at hx
    obtain ⟨y, hy⟩ := hinj z hz ⟨x, hx.symm⟩
    rw [homologyπ_eq_zero_iff i j hij]
    exact ⟨y, by rw [iCycles_mkCyc, hy]⟩
  · intro t
    obtain ⟨x, hx, rfl⟩ := exists_mkCyc j k hjk t
    obtain ⟨y, x', hy, h⟩ := hsurj x hx
    refine ⟨(K.homologyπ j).hom (mkCyc j k hjk y hy), ?_⟩
    rw [homologyMap_mkCyc]
    have : mkCyc j k hjk x hx = mkCyc j k hjk (f.f j y) (map_cocycle f j k y hy)
        + (L.toCycles i j).hom x' := by
      apply iCycles_inj j
      rw [map_add, iCycles_mkCyc, iCycles_mkCyc]
      have hc : (L.iCycles j).hom ((L.toCycles i j).hom x') = L.d i j x' :=
        congrArg (fun g : L.X i ⟶ L.X j => g.hom x') (L.toCycles_i i j)
      rw [hc, add_comm]
      exact h.symm
    rw [this, map_add]
    have h0 : (L.homologyπ j).hom ((L.toCycles i j).hom x') = 0 :=
      congrArg (fun g : L.X i ⟶ L.homology j => g.hom x') (L.toCycles_comp_homologyπ i j)
    rw [h0, add_zero]

/-- A boundary in the target comes from a boundary when the map is injective on cohomology. -/
theorem boundary_of_bijective (f : K ⟶ L) (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k)
    (hb : Function.Bijective (HomologicalComplex.homologyMap f j).hom) (z : K.X j)
    (hz : K.d j k z = 0) (x : L.X i) (hx : L.d i j x = f.f j z) : ∃ y : K.X i, K.d i j y = z := by
  have h0 : (HomologicalComplex.homologyMap f j).hom
      ((K.homologyπ j).hom (mkCyc j k hjk z hz)) = 0 := by
    rw [homologyMap_mkCyc, homologyπ_eq_zero_iff i j hij]
    exact ⟨x, by rw [iCycles_mkCyc, hx]⟩
  rw [← map_zero (HomologicalComplex.homologyMap f j).hom] at h0
  have := (homologyπ_eq_zero_iff i j hij _).1 (hb.1 h0)
  obtain ⟨y, hy⟩ := this
  rw [iCycles_mkCyc] at hy
  exact ⟨y, hy.symm⟩

/-- Every cocycle in the target is a boundary plus the image of a cocycle. -/
theorem cocycle_lift_of_bijective (f : K ⟶ L) (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k)
    (hb : Function.Bijective (HomologicalComplex.homologyMap f j).hom) (x : L.X j)
    (hx : L.d j k x = 0) :
    ∃ (y : K.X j) (x' : L.X i), K.d j k y = 0 ∧ L.d i j x' + f.f j y = x := by
  obtain ⟨s, hs⟩ := hb.2 ((L.homologyπ j).hom (mkCyc j k hjk x hx))
  obtain ⟨y, hy, rfl⟩ := exists_mkCyc j k hjk s
  rw [homologyMap_mkCyc] at hs
  have h0 : (L.homologyπ j).hom
      (mkCyc j k hjk x hx - mkCyc j k hjk (f.f j y) (map_cocycle f j k y hy)) = 0 := by
    rw [map_sub, hs, sub_self]
  obtain ⟨x', hx'⟩ := (homologyπ_eq_zero_iff i j hij _).1 h0
  rw [map_sub, iCycles_mkCyc, iCycles_mkCyc] at hx'
  refine ⟨y, x', hy, ?_⟩
  rw [← hx', sub_add_cancel]

end ImplicitAtlas.Full.HA.CompactCech.SelfProof
