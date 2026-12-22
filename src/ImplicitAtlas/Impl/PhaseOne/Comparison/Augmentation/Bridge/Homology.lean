import Mathlib

/-!
# Homological bridge lemmas over `ℚ`

Pardon, arXiv:1309.2370, Proposition A.4.14 (pp. 121–122), the homological algebra used to show
that the augmentation `F(X) → Č(X; F; K₁, …, K_n)` induces a bijection on cohomology.

For a map `f : K ⟶ L` of cochain complexes of `ℚ`-modules, bijectivity of `homologyMap f q` follows
from two element conditions in degree `q`, `hinj` and `hsurj` of `homologyMap_bijective_of_cycle_bounds`:
every cycle of `K` whose image under `f` is a boundary of `L` is already a boundary of `K`, and every
cycle of `L` is a boundary plus the image of a cycle of `K`.  Also, if all `f.f n` are bijective then
`homologyMap f q` is bijective, in particular if `f` is an isomorphism.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace ImplicitAtlas.PhaseOne

section ShortComplexLevel

variable (S : ShortComplex (ModuleCat.{0} ℚ))

theorem iCycles_injective : Function.Injective S.iCycles :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem homologyπ_surjective : Function.Surjective S.homologyπ :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem toCycles_iCycles_apply (x : S.X₁) : S.iCycles (S.toCycles x) = S.f x := by
  rw [← ModuleCat.comp_apply, S.toCycles_i]

theorem iCycles_g_apply (c : S.cycles) : S.g (S.iCycles c) = 0 := by
  rw [← ModuleCat.comp_apply, S.iCycles_g]
  rfl

theorem toCycles_homologyπ_apply (x : S.X₁) : S.homologyπ (S.toCycles x) = 0 := by
  rw [← ModuleCat.comp_apply, S.toCycles_comp_homologyπ]
  rfl

theorem exists_cycle_of_g_eq_zero (y : S.X₂) (hy : S.g y = 0) :
    ∃ c : S.cycles, S.iCycles c = y := by
  have hy' : y ∈ LinearMap.ker S.g.hom := LinearMap.mem_ker.2 hy
  refine ⟨S.moduleCatCyclesIso.inv ⟨y, hy'⟩, ?_⟩
  have := S.moduleCatCyclesIso_inv_iCycles_apply (⟨y, hy'⟩ : LinearMap.ker S.g.hom)
  exact this

theorem exists_toCycles_of_homologyπ_eq_zero (c : S.cycles) (h : S.homologyπ c = 0) :
    ∃ x : S.X₁, S.toCycles x = c := by
  have h1 := S.π_moduleCatCyclesIso_hom_apply c
  rw [h] at h1
  have h2 : (Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles)
      (S.moduleCatCyclesIso.hom c)) = 0 := by
    rw [← h1]
    exact map_zero _
  have h3 : S.moduleCatCyclesIso.hom c ∈ LinearMap.range S.moduleCatToCycles :=
    (Submodule.Quotient.mk_eq_zero _).1 h2
  obtain ⟨x, hx⟩ := h3
  refine ⟨x, ?_⟩
  have hinj : Function.Injective S.moduleCatCyclesIso.hom :=
    (Iso.toLinearEquiv S.moduleCatCyclesIso).injective
  apply hinj
  rw [← hx]
  exact S.toCycles_moduleCatCyclesIso_hom_apply x

/-- The bridge lemma for short complexes of `ℚ`-modules: if every cycle `z` of `S` whose image
under `φ` is a boundary of `T` is already a boundary of `S`, and every cycle of `T` is a boundary
plus the image of a cycle of `S`, then `φ` induces a bijection on homology. -/
theorem homologyMap_bijective_of_cycle_bounds_sc {S T : ShortComplex (ModuleCat.{0} ℚ)}
    (φ : S ⟶ T)
    (hinj : ∀ z : S.X₂, S.g z = 0 → (∃ x : T.X₁, T.f x = φ.τ₂ z) → ∃ y : S.X₁, S.f y = z)
    (hsurj : ∀ x : T.X₂, T.g x = 0 →
      ∃ (y : S.X₂) (x' : T.X₁), S.g y = 0 ∧ T.f x' + φ.τ₂ y = x) :
    Function.Bijective (ShortComplex.homologyMap φ).hom := by
  have key : ∀ c : S.cycles, (ShortComplex.homologyMap φ).hom (S.homologyπ c) =
      T.homologyπ (ShortComplex.cyclesMap φ c) := fun c => by
    have := ShortComplex.homologyπ_naturality φ
    rw [← ModuleCat.comp_apply, this, ModuleCat.comp_apply]
  have keyi : ∀ c : S.cycles, T.iCycles (ShortComplex.cyclesMap φ c) = φ.τ₂ (S.iCycles c) :=
    fun c => by
      rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro s hs
    obtain ⟨c, rfl⟩ := homologyπ_surjective S s
    have hs' : T.homologyπ (ShortComplex.cyclesMap φ c) = 0 := by rw [← key]; exact hs
    obtain ⟨x, hx⟩ := exists_toCycles_of_homologyπ_eq_zero T _ hs'
    have hxx : T.f x = φ.τ₂ (S.iCycles c) := by
      rw [← keyi, ← hx, toCycles_iCycles_apply]
    obtain ⟨y, hy⟩ := hinj (S.iCycles c) (iCycles_g_apply S c) ⟨x, hxx⟩
    have hc : S.toCycles y = c := iCycles_injective S (by rw [toCycles_iCycles_apply, hy])
    rw [← hc]
    exact toCycles_homologyπ_apply S y
  · intro t
    obtain ⟨c', rfl⟩ := homologyπ_surjective T t
    obtain ⟨y, x', hy, hx'⟩ := hsurj (T.iCycles c') (iCycles_g_apply T c')
    obtain ⟨c, hc⟩ := exists_cycle_of_g_eq_zero S y hy
    refine ⟨S.homologyπ c, ?_⟩
    rw [key]
    have h1 : T.toCycles x' + ShortComplex.cyclesMap φ c = c' := by
      apply iCycles_injective T
      rw [map_add, toCycles_iCycles_apply, keyi, hc]
      exact hx'
    rw [← h1, map_add, toCycles_homologyπ_apply, zero_add]

end ShortComplexLevel

section ComplexLevel

/-- Transfer of bijectivity along the isomorphisms `K.homologyIsoSc'`, which identify the homology
of the cochain complex `K` in degree `q` with the homology of `K^{q-1} → K^q → K^{q+1}`. -/
theorem homologyMap_bijective_of_cycle_bounds {K L : CochainComplex (ModuleCat.{0} ℚ) ℤ}
    (f : K ⟶ L) (q : ℤ)
    (hinj : ∀ z : K.X q, K.d q (q+1) z = 0 →
      (∃ x : L.X (q-1), L.d (q-1) q x = f.f q z) →
      ∃ y : K.X (q-1), K.d (q-1) q y = z)
    (hsurj : ∀ x : L.X q, L.d q (q+1) x = 0 →
      ∃ (y : K.X q) (x' : L.X (q-1)), K.d q (q+1) y = 0 ∧ L.d (q-1) q x' + f.f q y = x) :
    Function.Bijective ((HomologicalComplex.homologyMap f q).hom) := by
  have hi : (ComplexShape.up ℤ).prev q = q - 1 := CochainComplex.prev ℤ q
  have hk : (ComplexShape.up ℤ).next q = q + 1 := CochainComplex.next ℤ q
  let φ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    (q-1) q (q+1)).map f
  have hB : Function.Bijective (ShortComplex.homologyMap φ).hom :=
    homologyMap_bijective_of_cycle_bounds_sc φ hinj hsurj
  have hnat : HomologicalComplex.homologyMap f q ≫
      (L.homologyIsoSc' (q-1) q (q+1) hi hk).hom =
      (K.homologyIsoSc' (q-1) q (q+1) hi hk).hom ≫ ShortComplex.homologyMap φ := by
    simp only [HomologicalComplex.homologyIsoSc', ShortComplex.homologyMapIso_hom,
      HomologicalComplex.homologyMap]
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    exact (HomologicalComplex.natIsoSc' (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
      (q-1) q (q+1) hi hk).hom.naturality f
  have hβK : Function.Bijective (K.homologyIsoSc' (q-1) q (q+1) hi hk).hom.hom :=
    (Iso.toLinearEquiv (K.homologyIsoSc' (q-1) q (q+1) hi hk)).bijective
  have hβL : Function.Bijective (L.homologyIsoSc' (q-1) q (q+1) hi hk).hom.hom :=
    (Iso.toLinearEquiv (L.homologyIsoSc' (q-1) q (q+1) hi hk)).bijective
  have hfun : (L.homologyIsoSc' (q-1) q (q+1) hi hk).hom.hom ∘
      (HomologicalComplex.homologyMap f q).hom =
      (ShortComplex.homologyMap φ).hom ∘ (K.homologyIsoSc' (q-1) q (q+1) hi hk).hom.hom := by
    funext x
    have := congrArg (fun g => g.hom x) hnat
    simpa using this
  have h2 : Function.Bijective ((L.homologyIsoSc' (q-1) q (q+1) hi hk).hom.hom ∘
      (HomologicalComplex.homologyMap f q).hom) := by
    rw [hfun]
    exact hB.comp hβK
  exact (Function.Bijective.of_comp_iff' hβL _).1 h2

/-- A cochain map that is bijective in every degree induces a bijection on cohomology. -/
theorem homologyMap_bijective_of_components {K L : CochainComplex (ModuleCat.{0} ℚ) ℤ}
    (f : K ⟶ L) (hf : ∀ n, Function.Bijective (f.f n).hom) (q : ℤ) :
    Function.Bijective ((HomologicalComplex.homologyMap f q).hom) := by
  have hcomm : ∀ (i j : ℤ) (y : K.X i), f.f j (K.d i j y) = L.d i j (f.f i y) := fun i j y => by
    rw [← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply]
  apply homologyMap_bijective_of_cycle_bounds f q
  · rintro z - ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := (hf (q-1)).2 x
    refine ⟨y, (hf q).1 ?_⟩
    rw [hcomm]
    exact hx
  · intro x hx
    obtain ⟨y, rfl⟩ := (hf q).2 x
    refine ⟨y, 0, (hf (q+1)).1 ?_, ?_⟩
    · rw [hcomm, hx]
      exact (map_zero (f.f (q+1)).hom).symm
    · rw [map_zero, zero_add]

/-- An isomorphism of cochain complexes induces bijections on cohomology. -/
theorem homologyMap_bijective_of_iso {K L : CochainComplex (ModuleCat.{0} ℚ) ℤ}
    (f : K ⟶ L) [IsIso f] (q : ℤ) :
    Function.Bijective ((HomologicalComplex.homologyMap f q).hom) :=
  homologyMap_bijective_of_components f (fun n =>
    haveI : IsIso (f.f n) := (HomologicalComplex.eval _ _ n).map_isIso f
    (Iso.toLinearEquiv (asIso (f.f n))).bijective) q

end ComplexLevel

end ImplicitAtlas.PhaseOne
end
