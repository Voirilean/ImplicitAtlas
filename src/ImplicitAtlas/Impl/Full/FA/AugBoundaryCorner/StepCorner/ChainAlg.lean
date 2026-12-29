import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains

/-!
# Algebraic descent and stratified slice quasi-isomorphism for `StepCorner`

1. `square_descent_cochain` and `square_descent_chain`: 4-step commutative-square diagram chases
   descending a relative cycle along a pair of quasi-isomorphisms with injective horizontal maps.
2. `strataSliceChains`, `strataSliceIncl`, `strataSliceChainMap`, `strataSliceChainMap_quasiIso`:
   the `D`-restricted boundary slice complex on `closedAtlas SA hv s1`, its injective inclusion
   into `boundarySliceChains`, and its quasi-isomorphism onto `strataChains D I I`.
3. `compact_supp_of_mem_supp`: extracts a closed compact carrier `K ⊆ U` for any singular chain
   in `supp R U k` in a Hausdorff space.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.PartialPurity ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces
open scoped Classical TensorProduct

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainAlg

/-! ## Section 1: Commutative-square diagram chases -/

section SquareDescent

variable {R : Type} [CommRing R]

lemma lift_cocycle (C : CochainComplex (ModuleCat.{0} R) ℤ) (q : ℤ) (x : C.X q)
    (hx : (C.d q (q + 1)).hom x = 0) : ∃ z : C.cycles q, (C.iCycles q).hom z = x := by
  have hnext : (ComplexShape.up ℤ).next q = q + 1 :=
    ComplexShape.next_eq' (ComplexShape.up ℤ) (show q + 1 = q + 1 from rfl)
  have hg : ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X q) x) ≫
      C.d q ((ComplexShape.up ℤ).next q) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    rw [hnext]
    change (C.d q (q + 1)).hom (r • x) = 0
    rw [map_smul, hx, smul_zero]
  refine ⟨(C.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X q) x))
    ((ComplexShape.up ℤ).next q) rfl hg).hom 1, ?_⟩
  refine (congrArg (fun m => m.hom (1 : R)) (C.liftCycles_i
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X q) x))
    ((ComplexShape.up ℤ).next q) rfl hg)).trans ?_
  show (1 : R) • x = x
  exact one_smul R x

lemma cocycle_homologyπ_eq_zero (C : CochainComplex (ModuleCat.{0} R) ℤ) (q : ℤ)
    (z : C.cycles q) :
    (C.homologyπ q).hom z = 0 ↔ ∃ w : C.X (q - 1), (C.d (q - 1) q).hom w = (C.iCycles q).hom z := by
  have hprev : (ComplexShape.up ℤ).prev q = q - 1 :=
    ComplexShape.prev_eq' (ComplexShape.up ℤ) (show (q - 1) + 1 = q by omega)
  have hS : (ShortComplex.mk (C.toCycles (q - 1) q) (C.homologyπ q)
      (C.toCycles_comp_homologyπ (q - 1) q)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (q - 1) q hprev)
  have hto : ∀ w : C.X (q - 1), (C.iCycles q).hom ((C.toCycles (q - 1) q).hom w) =
      (C.d (q - 1) q).hom w := fun w =>
    congrArg (fun m => m.hom w) (C.toCycles_i (q - 1) q)
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp hS z hz
    exact ⟨w, (hto w).symm.trans (congrArg (C.iCycles q).hom hw)⟩
  · rintro ⟨w, hw⟩
    have h1 : (C.toCycles (q - 1) q).hom w = z :=
      (ModuleCat.mono_iff_injective (C.iCycles q)).mp inferInstance ((hto w).trans hw)
    rw [← h1]
    exact congrArg (fun m => m.hom w) (C.toCycles_comp_homologyπ (q - 1) q)

lemma lift_cycle_nat (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (x : C.X n)
    (hx : (C.d n ((ComplexShape.down ℕ).next n)).hom x = 0) :
    ∃ z : C.cycles n, (C.iCycles n).hom z = x := by
  have hg : ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X n) x) ≫
      C.d n ((ComplexShape.down ℕ).next n) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (C.d n ((ComplexShape.down ℕ).next n)).hom (r • x) = 0
    rw [map_smul, hx, smul_zero]
  refine ⟨(C.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X n) x))
    ((ComplexShape.down ℕ).next n) rfl hg).hom 1, ?_⟩
  refine (congrArg (fun m => m.hom (1 : R)) (C.liftCycles_i
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X n) x))
    ((ComplexShape.down ℕ).next n) rfl hg)).trans ?_
  show (1 : R) • x = x
  exact one_smul R x

lemma cycle_homologyπ_eq_zero_nat (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (z : C.cycles n) :
    (C.homologyπ n).hom z = 0 ↔ ∃ w : C.X (n + 1), (C.d (n + 1) n).hom w = (C.iCycles n).hom z := by
  have hprev : (ComplexShape.down ℕ).prev n = n + 1 :=
    ComplexShape.prev_eq' (ComplexShape.down ℕ) (show n + 1 = n + 1 from rfl)
  have hS : (ShortComplex.mk (C.toCycles (n + 1) n) (C.homologyπ n)
      (C.toCycles_comp_homologyπ (n + 1) n)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (n + 1) n hprev)
  have hto : ∀ w : C.X (n + 1), (C.iCycles n).hom ((C.toCycles (n + 1) n).hom w) =
      (C.d (n + 1) n).hom w := fun w =>
    congrArg (fun m => m.hom w) (C.toCycles_i (n + 1) n)
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp hS z hz
    exact ⟨w, (hto w).symm.trans (congrArg (C.iCycles n).hom hw)⟩
  · rintro ⟨w, hw⟩
    have h1 : (C.toCycles (n + 1) n).hom w = z :=
      (ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance ((hto w).trans hw)
    rw [← h1]
    exact congrArg (fun m => m.hom w) (C.toCycles_comp_homologyπ (n + 1) n)

/-- Relative-cycle descent along a commutative square of `CochainComplex (ModuleCat R) ℤ` whose
vertical maps `f, g` are quasi-isomorphisms and horizontal maps `i, j` are injective. -/
theorem square_descent_cochain
    {A B C D : CochainComplex (ModuleCat.{0} R) ℤ}
    (i : A ⟶ B) (j : C ⟶ D) (f : A ⟶ C) (g : B ⟶ D)
    (hsq : f ≫ j = i ≫ g)
    (hf : HA.isQuasiIso f) (hg : HA.isQuasiIso g)
    (hi : ∀ k, Function.Injective (i.f k).hom)
    (hj : ∀ k, Function.Injective (j.f k).hom)
    {q : ℤ} (x : B.X q) (y : C.X q) (Ξ : D.X (q - 1))
    (heq : (g.f q).hom x = (j.f q).hom y + (D.d (q - 1) q).hom Ξ)
    (u : A.X (q + 1)) (hdx : (B.d q (q + 1)).hom x = (i.f (q + 1)).hom u) :
    ∃ (r : A.X q) (ξ : B.X (q - 1)),
      x = (i.f q).hom r + (B.d (q - 1) q).hom ξ := by
  have hsq_k : ∀ k (a : A.X k), (j.f k).hom ((f.f k).hom a) = (g.f k).hom ((i.f k).hom a) :=
    fun k a => congrArg (fun φ : A ⟶ D => (φ.f k).hom a) hsq
  have hcomm_i : ∀ a b (w : A.X a), (i.f b).hom ((A.d a b).hom w) = (B.d a b).hom ((i.f a).hom w) :=
    fun a b w => (congrArg (fun φ => φ.hom w) (i.comm a b)).symm
  have hcomm_j : ∀ a b (w : C.X a), (j.f b).hom ((C.d a b).hom w) = (D.d a b).hom ((j.f a).hom w) :=
    fun a b w => (congrArg (fun φ => φ.hom w) (j.comm a b)).symm
  have hcomm_f : ∀ a b (w : A.X a), (f.f b).hom ((A.d a b).hom w) = (C.d a b).hom ((f.f a).hom w) :=
    fun a b w => (congrArg (fun φ => φ.hom w) (f.comm a b)).symm
  have hcomm_g : ∀ a b (w : B.X a), (g.f b).hom ((B.d a b).hom w) = (D.d a b).hom ((g.f a).hom w) :=
    fun a b w => (congrArg (fun φ => φ.hom w) (g.comm a b)).symm
  have hdu : (A.d (q + 1) (q + 1 + 1)).hom u = 0 := by
    apply hi (q + 1 + 1)
    rw [map_zero, hcomm_i, ← hdx]
    exact congrArg (fun φ => φ.hom x) (B.d_comp_d q (q + 1) (q + 1 + 1))
  have hdy : (C.d q (q + 1)).hom y = (f.f (q + 1)).hom u := by
    apply hj (q + 1)
    rw [hsq_k, ← hdx, hcomm_j, hcomm_g, heq, map_add]
    have hd2 : (D.d q (q + 1)).hom ((D.d (q - 1) q).hom Ξ) = 0 :=
      congrArg (fun φ => φ.hom Ξ) (D.d_comp_d (q - 1) q (q + 1))
    rw [hd2, add_zero]
  obtain ⟨zu, hzu⟩ := lift_cocycle A (q + 1) u hdu
  have hfu0 : (HomologicalComplex.homologyMap f (q + 1)).hom ((A.homologyπ (q + 1)).hom zu) = 0 := by
    have hnat : (HomologicalComplex.homologyMap f (q + 1)).hom ((A.homologyπ (q + 1)).hom zu) =
        (C.homologyπ (q + 1)).hom ((HomologicalComplex.cyclesMap f (q + 1)).hom zu) :=
      congrArg (fun φ => φ.hom zu) (HomologicalComplex.homologyπ_naturality f (q + 1))
    rw [hnat, cocycle_homologyπ_eq_zero]
    refine ⟨(eqToHom (congrArg C.X (show q = q + 1 - 1 by omega))).hom y, ?_⟩
    have hc : (C.iCycles (q + 1)).hom ((HomologicalComplex.cyclesMap f (q + 1)).hom zu) =
        (f.f (q + 1)).hom u := by
      rw [← hzu]
      exact congrArg (fun φ => φ.hom zu) (HomologicalComplex.cyclesMap_i f (q + 1))
    rw [hc, ← hdy]
    have hprev : ∀ (k : ℤ) (hk : q = k) (w : C.X q),
        (C.d k (q + 1)).hom ((eqToHom (congrArg C.X hk)).hom w) = (C.d q (q + 1)).hom w := by
      intro k hk w; subst hk; rfl
    exact hprev (q + 1 - 1) (by omega) y
  have hu0 : (A.homologyπ (q + 1)).hom zu = 0 :=
    (hf (q + 1)).1 (hfu0.trans (map_zero _).symm)
  rw [cocycle_homologyπ_eq_zero] at hu0
  obtain ⟨v0, hv0⟩ := hu0
  let v : A.X q := (eqToHom (congrArg A.X (show q + 1 - 1 = q by omega))).hom v0
  have hdv : (A.d q (q + 1)).hom v = u := by
    have hprev : ∀ (k : ℤ) (hk : k = q) (w : A.X k),
        (A.d q (q + 1)).hom ((eqToHom (congrArg A.X hk)).hom w) = (A.d k (q + 1)).hom w := by
      intro k hk w; subst hk; rfl
    exact (hprev (q + 1 - 1) (by omega) v0).trans (hv0.trans hzu)
  let x' : B.X q := x - (i.f q).hom v
  let y' : C.X q := y - (f.f q).hom v
  have hdx' : (B.d q (q + 1)).hom x' = 0 := by
    dsimp [x']; rw [map_sub, hdx, ← hcomm_i, hdv, sub_self]
  have hdy' : (C.d q (q + 1)).hom y' = 0 := by
    dsimp [y']; rw [map_sub, hdy, ← hcomm_f, hdv, sub_self]
  obtain ⟨zy', hzy'⟩ := lift_cocycle C q y' hdy'
  obtain ⟨ha_cls, hfa⟩ := (hf q).2 ((C.homologyπ q).hom zy')
  obtain ⟨zv', hzv'⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ q)).mp inferInstance ha_cls
  have hnat_v : (HomologicalComplex.homologyMap f q).hom ((A.homologyπ q).hom zv') =
      (C.homologyπ q).hom ((HomologicalComplex.cyclesMap f q).hom zv') :=
    congrArg (fun φ => φ.hom zv') (HomologicalComplex.homologyπ_naturality f q)
  have hfa' : (C.homologyπ q).hom ((HomologicalComplex.cyclesMap f q).hom zv') =
      (C.homologyπ q).hom zy' := hnat_v.symm.trans (by rw [hzv']; exact hfa)
  have hdiff_c : (C.homologyπ q).hom (zy' - (HomologicalComplex.cyclesMap f q).hom zv') = 0 := by
    rw [map_sub, hfa', sub_self]
  rw [cocycle_homologyπ_eq_zero] at hdiff_c
  obtain ⟨ηC, hηC⟩ := hdiff_c
  let v' : A.X q := (A.iCycles q).hom zv'
  have hdv' : (A.d q (q + 1)).hom v' = 0 :=
    congrArg (fun φ => φ.hom zv') (A.iCycles_d q (q + 1))
  have hy'_eq : y' = (f.f q).hom v' + (C.d (q - 1) q).hom ηC := by
    have hci : (C.iCycles q).hom ((HomologicalComplex.cyclesMap f q).hom zv') = (f.f q).hom v' :=
      congrArg (fun φ => φ.hom zv') (HomologicalComplex.cyclesMap_i f q)
    rw [map_sub, hzy', hci] at hηC
    exact eq_add_of_sub_eq' hηC.symm
  let x'' : B.X q := x' - (i.f q).hom v'
  have hdx'' : (B.d q (q + 1)).hom x'' = 0 := by
    dsimp [x'']; rw [map_sub, hdx', ← hcomm_i, hdv', map_zero, sub_self]
  obtain ⟨zx'', hzx''⟩ := lift_cocycle B q x'' hdx''
  have hgx''0 : (HomologicalComplex.homologyMap g q).hom ((B.homologyπ q).hom zx'') = 0 := by
    have hnat_g : (HomologicalComplex.homologyMap g q).hom ((B.homologyπ q).hom zx'') =
        (D.homologyπ q).hom ((HomologicalComplex.cyclesMap g q).hom zx'') :=
      congrArg (fun φ => φ.hom zx'') (HomologicalComplex.homologyπ_naturality g q)
    rw [hnat_g, cocycle_homologyπ_eq_zero]
    refine ⟨(j.f (q - 1)).hom ηC + Ξ, ?_⟩
    have hci : (D.iCycles q).hom ((HomologicalComplex.cyclesMap g q).hom zx'') = (g.f q).hom x'' := by
      rw [← hzx'']
      exact congrArg (fun φ => φ.hom zx'') (HomologicalComplex.cyclesMap_i g q)
    rw [hci, map_add, ← hcomm_j]
    dsimp [x'', x']
    rw [map_sub, map_sub, heq, ← hsq_k, ← hsq_k]
    have hy'2 : (j.f q).hom y - (j.f q).hom ((f.f q).hom v) - (j.f q).hom ((f.f q).hom v') =
        (j.f q).hom ((C.d (q - 1) q).hom ηC) := by
      rw [← map_sub, ← map_sub]
      change (j.f q).hom (y' - (f.f q).hom v') = _
      rw [hy'_eq, add_sub_cancel_left]
    calc (j.f q).hom ((C.d (q - 1) q).hom ηC) + (D.d (q - 1) q).hom Ξ
        = ((j.f q).hom y - (j.f q).hom ((f.f q).hom v) - (j.f q).hom ((f.f q).hom v')) +
            (D.d (q - 1) q).hom Ξ := by rw [hy'2]
      _ = (j.f q).hom y + (D.d (q - 1) q).hom Ξ - (j.f q).hom ((f.f q).hom v) -
            (j.f q).hom ((f.f q).hom v') := by abel
  have hx''0 : (B.homologyπ q).hom zx'' = 0 :=
    (hg q).1 (hgx''0.trans (map_zero _).symm)
  rw [cocycle_homologyπ_eq_zero] at hx''0
  obtain ⟨ξ, hξ⟩ := hx''0
  refine ⟨v + v', ξ, ?_⟩
  rw [map_add, hξ, hzx'']
  dsimp [x'', x']
  abel

/-- Relative-cycle descent along a commutative square of `ChainComplex (ModuleCat R) ℕ` whose
vertical maps `f, g` are quasi-isomorphisms and horizontal maps `i, j` are injective. -/
theorem square_descent_chain
    {A B C D : ChainComplex (ModuleCat.{0} R) ℕ}
    (i : A ⟶ B) (j : C ⟶ D) (f : A ⟶ C) (g : B ⟶ D)
    (hsq : f ≫ j = i ≫ g)
    (hf : ∀ n, Function.Bijective (HomologicalComplex.homologyMap f n).hom)
    (hg : ∀ n, Function.Bijective (HomologicalComplex.homologyMap g n).hom)
    (hi : ∀ n, Function.Injective (i.f n).hom)
    (hj : ∀ n, Function.Injective (j.f n).hom)
    {n : ℕ} (x : B.X (n + 1)) (y : C.X (n + 1)) (Ξ : D.X (n + 2))
    (heq : (g.f (n + 1)).hom x = (j.f (n + 1)).hom y + (D.d (n + 2) (n + 1)).hom Ξ)
    (u : A.X n) (hdx : (B.d (n + 1) n).hom x = (i.f n).hom u) :
    ∃ (r : A.X (n + 1)) (ξ : B.X (n + 2)),
      x = (i.f (n + 1)).hom r + (B.d (n + 2) (n + 1)).hom ξ := by
  have hsq_k : ∀ k (a : A.X k), (j.f k).hom ((f.f k).hom a) = (g.f k).hom ((i.f k).hom a) :=
    fun k a => congrArg (fun φ : A ⟶ D => (φ.f k).hom a) hsq
  have hcomm_i : ∀ a b (w : A.X a), (i.f b).hom ((A.d a b).hom w) = (B.d a b).hom ((i.f a).hom w) :=
    fun a b w => (congrArg (fun φ => φ.hom w) (i.comm a b)).symm
  have hcomm_j : ∀ a b (w : C.X a), (j.f b).hom ((C.d a b).hom w) = (D.d a b).hom ((j.f a).hom w) :=
    fun a b w => (congrArg (fun φ => φ.hom w) (j.comm a b)).symm
  have hcomm_f : ∀ a b (w : A.X a), (f.f b).hom ((A.d a b).hom w) = (C.d a b).hom ((f.f a).hom w) :=
    fun a b w => (congrArg (fun φ => φ.hom w) (f.comm a b)).symm
  have hcomm_g : ∀ a b (w : B.X a), (g.f b).hom ((B.d a b).hom w) = (D.d a b).hom ((g.f a).hom w) :=
    fun a b w => (congrArg (fun φ => φ.hom w) (g.comm a b)).symm
  have hdu : (A.d n ((ComplexShape.down ℕ).next n)).hom u = 0 := by
    apply hi ((ComplexShape.down ℕ).next n)
    rw [map_zero, hcomm_i, ← hdx]
    exact congrArg (fun φ => φ.hom x) (B.d_comp_d (n + 1) n ((ComplexShape.down ℕ).next n))
  have hdy : (C.d (n + 1) n).hom y = (f.f n).hom u := by
    apply hj n
    rw [hsq_k, ← hdx, hcomm_j, hcomm_g, heq, map_add]
    have hd2 : (D.d (n + 1) n).hom ((D.d (n + 2) (n + 1)).hom Ξ) = 0 :=
      congrArg (fun φ => φ.hom Ξ) (D.d_comp_d (n + 2) (n + 1) n)
    rw [hd2, add_zero]
  obtain ⟨zu, hzu⟩ := lift_cycle_nat A n u hdu
  have hfu0 : (HomologicalComplex.homologyMap f n).hom ((A.homologyπ n).hom zu) = 0 := by
    have hnat : (HomologicalComplex.homologyMap f n).hom ((A.homologyπ n).hom zu) =
        (C.homologyπ n).hom ((HomologicalComplex.cyclesMap f n).hom zu) :=
      congrArg (fun φ => φ.hom zu) (HomologicalComplex.homologyπ_naturality f n)
    rw [hnat, cycle_homologyπ_eq_zero_nat]
    refine ⟨y, ?_⟩
    have hc : (C.iCycles n).hom ((HomologicalComplex.cyclesMap f n).hom zu) = (f.f n).hom u := by
      rw [← hzu]
      exact congrArg (fun φ => φ.hom zu) (HomologicalComplex.cyclesMap_i f n)
    rw [hc, hdy]
  have hu0 : (A.homologyπ n).hom zu = 0 :=
    (hf n).1 (hfu0.trans (map_zero _).symm)
  rw [cycle_homologyπ_eq_zero_nat] at hu0
  obtain ⟨v, hv⟩ := hu0
  have hdv : (A.d (n + 1) n).hom v = u := hv.trans hzu
  let x' : B.X (n + 1) := x - (i.f (n + 1)).hom v
  let y' : C.X (n + 1) := y - (f.f (n + 1)).hom v
  have hnext1 : (ComplexShape.down ℕ).next (n + 1) = n :=
    ComplexShape.next_eq' (ComplexShape.down ℕ) (show n + 1 = n + 1 from rfl)
  have hdx' : (B.d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom x' = 0 := by
    rw [hnext1]
    dsimp [x']; rw [map_sub, hdx, ← hcomm_i, hdv, sub_self]
  have hdy' : (C.d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom y' = 0 := by
    rw [hnext1]
    dsimp [y']; rw [map_sub, hdy, ← hcomm_f, hdv, sub_self]
  obtain ⟨zy', hzy'⟩ := lift_cycle_nat C (n + 1) y' hdy'
  obtain ⟨ha_cls, hfa⟩ := (hf (n + 1)).2 ((C.homologyπ (n + 1)).hom zy')
  obtain ⟨zv', hzv'⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ (n + 1))).mp inferInstance ha_cls
  have hnat_v : (HomologicalComplex.homologyMap f (n + 1)).hom ((A.homologyπ (n + 1)).hom zv') =
      (C.homologyπ (n + 1)).hom ((HomologicalComplex.cyclesMap f (n + 1)).hom zv') :=
    congrArg (fun φ => φ.hom zv') (HomologicalComplex.homologyπ_naturality f (n + 1))
  have hfa' : (C.homologyπ (n + 1)).hom ((HomologicalComplex.cyclesMap f (n + 1)).hom zv') =
      (C.homologyπ (n + 1)).hom zy' := hnat_v.symm.trans (by rw [hzv']; exact hfa)
  have hdiff_c : (C.homologyπ (n + 1)).hom (zy' - (HomologicalComplex.cyclesMap f (n + 1)).hom zv') = 0 := by
    rw [map_sub, hfa', sub_self]
  rw [cycle_homologyπ_eq_zero_nat] at hdiff_c
  obtain ⟨ηC, hηC⟩ := hdiff_c
  let v' : A.X (n + 1) := (A.iCycles (n + 1)).hom zv'
  have hdv' : (A.d (n + 1) n).hom v' = 0 :=
    congrArg (fun φ => φ.hom zv') (A.iCycles_d (n + 1) n)
  have hy'_eq : y' = (f.f (n + 1)).hom v' + (C.d (n + 2) (n + 1)).hom ηC := by
    have hci : (C.iCycles (n + 1)).hom ((HomologicalComplex.cyclesMap f (n + 1)).hom zv') =
        (f.f (n + 1)).hom v' :=
      congrArg (fun φ => φ.hom zv') (HomologicalComplex.cyclesMap_i f (n + 1))
    rw [map_sub, hzy', hci] at hηC
    exact eq_add_of_sub_eq' hηC.symm
  let x'' : B.X (n + 1) := x' - (i.f (n + 1)).hom v'
  have hdx'n : (B.d (n + 1) n).hom x' = 0 := by rw [hnext1] at hdx'; exact hdx'
  have hdx'' : (B.d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom x'' = 0 := by
    rw [hnext1]
    dsimp [x'']; rw [map_sub, hdx'n, ← hcomm_i, hdv', map_zero, sub_self]
  obtain ⟨zx'', hzx''⟩ := lift_cycle_nat B (n + 1) x'' hdx''
  have hgx''0 : (HomologicalComplex.homologyMap g (n + 1)).hom ((B.homologyπ (n + 1)).hom zx'') = 0 := by
    have hnat_g : (HomologicalComplex.homologyMap g (n + 1)).hom ((B.homologyπ (n + 1)).hom zx'') =
        (D.homologyπ (n + 1)).hom ((HomologicalComplex.cyclesMap g (n + 1)).hom zx'') :=
      congrArg (fun φ => φ.hom zx'') (HomologicalComplex.homologyπ_naturality g (n + 1))
    rw [hnat_g, cycle_homologyπ_eq_zero_nat]
    refine ⟨(j.f (n + 2)).hom ηC + Ξ, ?_⟩
    have hci : (D.iCycles (n + 1)).hom ((HomologicalComplex.cyclesMap g (n + 1)).hom zx'') =
        (g.f (n + 1)).hom x'' := by
      rw [← hzx'']
      exact congrArg (fun φ => φ.hom zx'') (HomologicalComplex.cyclesMap_i g (n + 1))
    rw [hci, map_add, ← hcomm_j]
    dsimp [x'', x']
    rw [map_sub, map_sub, heq, ← hsq_k, ← hsq_k]
    have hy'2 : (j.f (n + 1)).hom y - (j.f (n + 1)).hom ((f.f (n + 1)).hom v) -
        (j.f (n + 1)).hom ((f.f (n + 1)).hom v') =
        (j.f (n + 1)).hom ((C.d (n + 2) (n + 1)).hom ηC) := by
      rw [← map_sub, ← map_sub]
      change (j.f (n + 1)).hom (y' - (f.f (n + 1)).hom v') = _
      rw [hy'_eq, add_sub_cancel_left]
    calc (j.f (n + 1)).hom ((C.d (n + 2) (n + 1)).hom ηC) + (D.d (n + 2) (n + 1)).hom Ξ
        = ((j.f (n + 1)).hom y - (j.f (n + 1)).hom ((f.f (n + 1)).hom v) -
            (j.f (n + 1)).hom ((f.f (n + 1)).hom v')) + (D.d (n + 2) (n + 1)).hom Ξ := by rw [hy'2]
      _ = (j.f (n + 1)).hom y + (D.d (n + 2) (n + 1)).hom Ξ -
            (j.f (n + 1)).hom ((f.f (n + 1)).hom v) -
            (j.f (n + 1)).hom ((f.f (n + 1)).hom v') := by abel
  have hx''0 : (B.homologyπ (n + 1)).hom zx'' = 0 :=
    (hg (n + 1)).1 (hgx''0.trans (map_zero _).symm)
  rw [cycle_homologyπ_eq_zero_nat] at hx''0
  obtain ⟨ξ, hξ⟩ := hx''0
  refine ⟨v + v', ξ, ?_⟩
  rw [map_add, hξ, hzx'']
  dsimp [x'', x']
  abel

end SquareDescent

/-! ## Section 2: Stratified boundary slice complex and quasi-isomorphism -/

section StrataSlice

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
  (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (s1 : S)
  (R : Type) [CommRing R]

/-- The `D`-restricted boundary slice space `{z ∈ ∂X_I^reg × E_{A\I} | chartLevel I z.1 ∈ D}`. -/
def strataSliceSpace (D : Set S) (I : Finset ι) :
    Set (VA.BoundarySliceSpace (closedAtlas SA hv s1) I) :=
  {z | SA.chartLevel I z.1.val.val.val ∈ D}

def strataSliceSupport (D : Set S) (I : Finset ι)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    Set ↥(strataSliceSpace SA hv s1 D I) :=
  Subtype.val ⁻¹' VA.boundarySliceSupport (closedAtlas SA hv s1) I K

private theorem strataSliceAct_mem (D : Set S) (I : Finset ι)
    (g : GA.Gamma (closedAtlas SA hv s1).lab Finset.univ)
    (z : VA.BoundarySliceSpace (closedAtlas SA hv s1) I)
    (hz : z ∈ strataSliceSpace SA hv s1 D I) :
    VA.boundarySliceAct (closedAtlas SA hv s1) I g z ∈ strataSliceSpace SA hv s1 D I := by
  change SA.chartLevel I (SA.atlas.charts.act I
    (GA.gammaRes SA.atlas.lab (Finset.subset_univ I) g) z.1.val.val.val) ∈ D
  rw [SA.chart_inv]
  exact hz

def strataSliceAct (D : Set S) (I : Finset ι)
    (g : GA.Gamma (closedAtlas SA hv s1).lab Finset.univ) :
    C(↥(strataSliceSpace SA hv s1 D I), ↥(strataSliceSpace SA hv s1 D I)) where
  toFun z := ⟨VA.boundarySliceAct (closedAtlas SA hv s1) I g z.val,
    strataSliceAct_mem SA hv s1 D I g z.val z.property⟩
  continuous_toFun :=
    ((VA.boundarySliceAct (closedAtlas SA hv s1) I g).continuous.comp continuous_subtype_val).subtype_mk _

def strataSliceChainAct (D : Set S) (I : Finset ι)
    (K : KSet ↥(closedStratum SA.baseStrata s1))
    (g : GA.Gamma (closedAtlas SA hv s1).lab Finset.univ) :
    HA.singularPair R (strataSliceSupport SA hv s1 D I K)ᶜ ⟶
      HA.singularPair R (strataSliceSupport SA hv s1 D I K)ᶜ :=
  HA.pairMap R _ _ (strataSliceAct SA hv s1 D I g) (fun z hz h => hz (by
    have h' : VA.sliceMap (closedAtlas SA hv s1) I
        (VA.sliceAct (closedAtlas SA hv s1) I g (VA.boundarySliceIncl (closedAtlas SA hv s1) I z.val)) ∈
        VA.supp (closedAtlas SA hv s1) I I K := h
    rw [VA.sliceMap_equivariant] at h'
    exact (VA.deformAct_mem_supp_iff (closedAtlas SA hv s1) I I g K _).mp h'))

theorem strataSliceChainAct_mul (D : Set S) (I : Finset ι)
    (K : KSet ↥(closedStratum SA.baseStrata s1))
    (g h : GA.Gamma (closedAtlas SA hv s1).lab Finset.univ) :
    strataSliceChainAct SA hv s1 R D I K (g * h) =
      strataSliceChainAct SA hv s1 R D I K h ≫ strataSliceChainAct SA hv s1 R D I K g := by
  unfold strataSliceChainAct
  rw [HA.pairMap_comp]
  refine RelativePartial.pairCongr fun z => Subtype.ext ?_
  have hsm : VA.sliceMap (closedAtlas SA hv s1) I
      (VA.boundarySliceIncl (closedAtlas SA hv s1) I (strataSliceAct SA hv s1 D I (g * h) z).val) =
      VA.sliceMap (closedAtlas SA hv s1) I
        (VA.boundarySliceIncl (closedAtlas SA hv s1) I
          (strataSliceAct SA hv s1 D I g (strataSliceAct SA hv s1 D I h z)).val) := by
    change VA.sliceMap (closedAtlas SA hv s1) I
      (VA.sliceAct (closedAtlas SA hv s1) I (g * h)
        (VA.boundarySliceIncl (closedAtlas SA hv s1) I z.val)) =
      VA.sliceMap (closedAtlas SA hv s1) I
        (VA.sliceAct (closedAtlas SA hv s1) I g
          (VA.sliceAct (closedAtlas SA hv s1) I h
            (VA.boundarySliceIncl (closedAtlas SA hv s1) I z.val)))
    rw [VA.sliceMap_equivariant, VA.sliceMap_equivariant, VA.sliceMap_equivariant,
      VA.deformAct_mul]
  refine Prod.ext ?_ ?_
  · exact Subtype.ext (Subtype.ext (congrArg (fun p => p.val.2.2) hsm))
  · funext a
    have ha : a.val ∉ I := (Finset.mem_sdiff.mp a.property).2
    have hvec := congrArg (fun p => p.val.1 ⟨a.val, Finset.mem_univ _⟩) hsm
    change VA.sliceVec (closedAtlas SA hv s1) I _ _ ⟨a.val, Finset.mem_univ _⟩ =
      VA.sliceVec (closedAtlas SA hv s1) I _ _ ⟨a.val, Finset.mem_univ _⟩ at hvec
    unfold VA.sliceVec at hvec
    rwa [dif_neg ha, dif_neg ha] at hvec

def strataSliceChains (D : Set S) (I : Finset ι)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) : ChainComplex (ModuleCat.{0} R) ℕ :=
  VA.fixedChains R (closedAtlas SA hv s1).lab Finset.univ
    (HA.singularPair R (strataSliceSupport SA hv s1 D I K)ᶜ)
    (strataSliceChainAct SA hv s1 R D I K)

/-- Subtype inclusion `strataSliceSpace D I ↪ BoundarySliceSpace A1 I`. -/
def strataSliceSpaceIncl (D : Set S) (I : Finset ι) :
    C(↥(strataSliceSpace SA hv s1 D I), VA.BoundarySliceSpace (closedAtlas SA hv s1) I) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def strataSliceRawIncl (D : Set S) (I : Finset ι)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    HA.singularPair R (strataSliceSupport SA hv s1 D I K)ᶜ ⟶
      HA.singularPair R (VA.boundarySliceSupport (closedAtlas SA hv s1) I K)ᶜ :=
  HA.pairMap R _ _ (strataSliceSpaceIncl SA hv s1 D I) (fun _ h => h)

def strataSliceIncl (D : Set S) (I : Finset ι)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    strataSliceChains SA hv s1 R D I K ⟶
      VA.boundarySliceChains (closedAtlas SA hv s1) R I K :=
  VA.fixedMap R (closedAtlas SA hv s1).lab Finset.univ _
    (strataSliceChainAct SA hv s1 R D I K) _
    (VA.boundarySliceChainAct (closedAtlas SA hv s1) R I K)
    (strataSliceRawIncl SA hv s1 R D I K)
    (fun g => by
      unfold strataSliceChainAct strataSliceRawIncl VA.boundarySliceChainAct
      rw [HA.pairMap_comp, HA.pairMap_comp]
      rfl)

theorem strataSliceRawIncl_injective (D : Set S) (I : Finset ι)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) (m : ℕ) :
    Function.Injective ((strataSliceRawIncl SA hv s1 R D I K).f m).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨c, rfl⟩ := proj_surjective R (strataSliceSupport SA hv s1 D I K)ᶜ m x
  rw [strataSliceRawIncl, pairMap_proj_apply, proj_eq_zero] at hx
  rw [proj_eq_zero]
  have hle : Impl.LocalExcision.supp R (VA.boundarySliceSupport (closedAtlas SA hv s1) I K)ᶜ m ≤
      Finsupp.supported R R {σ : C(Pt m, VA.BoundarySliceSpace (closedAtlas SA hv s1) I) |
        Set.range (σ : Pt m → VA.BoundarySliceSpace (closedAtlas SA hv s1) I) ⊆
          (VA.boundarySliceSupport (closedAtlas SA hv s1) I K)ᶜ} :=
    supp_le_of_single R _ fun σ hσ => (Finsupp.mem_supported R _).mpr fun τ hτ => by
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hτ
      have hτ' : τ = σ := by
        by_contra hne
        exact hτ (Finsupp.single_eq_of_ne (Ne.symm hne))
      subst hτ'
      exact hσ
  have hc : ∀ σ ∈ c.support,
      Set.range (DFunLike.coe (F := C(Pt m, ↥(strataSliceSpace SA hv s1 D I))) σ) ⊆
        (strataSliceSupport SA hv s1 D I K)ᶜ := by
    intro σ hσ
    let σ' : C(Pt m, ↥(strataSliceSpace SA hv s1 D I)) := σ
    let c' : Finsupp (C(Pt m, ↥(strataSliceSpace SA hv s1 D I))) R := c
    have hcomp_inj : Function.Injective
        (fun τ : C(Pt m, ↥(strataSliceSpace SA hv s1 D I)) =>
          (strataSliceSpaceIncl SA hv s1 D I).comp τ) := fun τ₁ τ₂ h =>
      ContinuousMap.ext fun t => Subtype.val_injective (ContinuousMap.congr_fun h t)
    have hmem : (strataSliceSpaceIncl SA hv s1 D I).comp σ' ∈
        (SmallChains.push R m (strataSliceSpaceIncl SA hv s1 D I) c).support := by
      rw [Finsupp.mem_support_iff] at hσ ⊢
      let p : Finsupp (C(Pt m, VA.BoundarySliceSpace (closedAtlas SA hv s1) I)) R :=
        SmallChains.push R m (strataSliceSpaceIncl SA hv s1 D I) c
      have heval : p ((strataSliceSpaceIncl SA hv s1 D I).comp σ') = c' σ' := by
        change Finsupp.mapDomain _ c' _ = c' σ'
        exact Finsupp.mapDomain_apply hcomp_inj c' σ'
      change p ((strataSliceSpaceIncl SA hv s1 D I).comp σ') ≠ 0
      rwa [heval]
    have hrange := ((Finsupp.mem_supported R _).mp (hle hx)) hmem
    rintro _ ⟨t, rfl⟩
    exact hrange ⟨t, rfl⟩
  let c' : Finsupp (C(Pt m, ↥(strataSliceSpace SA hv s1 D I))) R := c
  change c' ∈ Impl.LocalExcision.supp R _ m
  rw [← Finsupp.sum_single c']
  exact Submodule.sum_mem _ fun σ hσ => single_mem_supp R (hc σ hσ) (c' σ)

theorem strataSliceIncl_injective (D : Set S) (I : Finset ι)
    (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) (m : ℕ) :
    Function.Injective ((strataSliceIncl SA hv s1 R D I K).f m).hom := by
  obtain ⟨e⟩ := obsLine_free (closedAtlas SA hv s1).lab Finset.univ R
  let θ : Module.Dual R (GA.ObsLine (closedAtlas SA hv s1).lab Finset.univ R) ≃ₗ[R] R :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have hu := unit_card (closedAtlas SA hv s1) R hU
  let inD := fixedIncl R (closedAtlas SA hv s1).lab Finset.univ _
    (strataSliceChainAct SA hv s1 R D I K) θ
  let inB := fixedIncl R (closedAtlas SA hv s1).lab Finset.univ _
    (VA.boundarySliceChainAct (closedAtlas SA hv s1) R I K) θ
  let avD := fixedAvg R (closedAtlas SA hv s1).lab Finset.univ _
    (strataSliceChainAct SA hv s1 R D I K) θ (strataSliceChainAct_mul SA hv s1 R D I K) hu
  have hnat : strataSliceIncl SA hv s1 R D I K ≫ inB =
      inD ≫ strataSliceRawIncl SA hv s1 R D I K :=
    fixedIncl_naturality R _ _ _ _ _ _ (strataSliceRawIncl SA hv s1 R D I K) θ _
  have hia : inD ≫ avD = 𝟙 _ := fixedIncl_avg R _ _ _ _ θ _ hu
  intro x y hxy
  have h1 : ((strataSliceRawIncl SA hv s1 R D I K).f m).hom ((inD.f m).hom x) =
      ((strataSliceRawIncl SA hv s1 R D I K).f m).hom ((inD.f m).hom y) := by
    have hx := congrArg (fun φ => (φ.f m).hom x) hnat
    have hy := congrArg (fun φ => (φ.f m).hom y) hnat
    exact hx.symm.trans ((congrArg (inB.f m).hom hxy).trans hy)
  have h2 := strataSliceRawIncl_injective SA hv s1 R D I K m h1
  have hx := congrArg (fun φ => (φ.f m).hom x) hia
  have hy := congrArg (fun φ => (φ.f m).hom y) hia
  exact hx.symm.trans ((congrArg (avD.f m).hom h2).trans hy)

/-- Homeomorphism between `strataSliceSpace D I` and `strataSlice D I I` (for `D ⊆ {r | r < s1}`). -/
def strataSliceHomeo (D : Set S) (hD : D ⊆ {r : S | r < s1}) (I : Finset ι) :
    ↥(strataSliceSpace SA hv s1 D I) ≃ₜ ↥(strataSlice SA hv s1 D I I) where
  toFun z := ⟨⟨VA.sliceMap (closedAtlas SA hv s1) I (VA.boundarySliceIncl (closedAtlas SA hv s1) I z.val),
    z.property⟩, fun a ha => if_pos ha⟩
  invFun w :=
    let y : GA.BoundaryRegular (closedAtlas SA hv s1) I :=
      ⟨⟨w.val.val.val.2.2, VA.deform_reg (closedAtlas SA hv s1) I I w.val.val⟩, hD w.val.property⟩
    ⟨(y, fun a => w.val.val.val.1 ⟨a.val, Finset.mem_univ _⟩), w.val.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext a
      have ha : a.val ∉ I := (Finset.mem_sdiff.mp a.property).2
      change VA.sliceVec (closedAtlas SA hv s1) I z.val.1.val z.val.2 ⟨a.val, Finset.mem_univ _⟩ = z.val.2 a
      unfold VA.sliceVec
      rw [dif_neg ha]
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext a
      change VA.sliceVec (closedAtlas SA hv s1) I
        ⟨w.val.val.val.2.2, VA.deform_reg (closedAtlas SA hv s1) I I w.val.val⟩
        (fun b => w.val.val.val.1 ⟨b.val, Finset.mem_univ _⟩) a = w.val.val.val.1 a
      unfold VA.sliceVec
      by_cases ha : a.val ∈ I
      · rw [dif_pos ha]
        have hcoord := w.val.val.property.2.2.2.2.1 ⟨a.val, ha⟩
        have ht : w.val.val.val.2.1 a.val = 1 := w.property a.val ha
        rw [hcoord, ht, one_smul]
      · rw [dif_neg ha]
    · funext a
      change VA.sliceTime I a = w.val.val.val.2.1 a
      unfold VA.sliceTime
      by_cases ha : a ∈ I
      · rw [if_pos ha, w.property a ha]
      · rw [if_neg ha, w.val.val.property.2.2.2.1 a ha]
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk
        ((VA.sliceMap (closedAtlas SA hv s1) I).continuous.comp
          ((VA.boundarySliceIncl (closedAtlas SA hv s1) I).continuous.comp continuous_subtype_val)) _) _
  continuous_invFun :=
    Continuous.subtype_mk
      (Continuous.prod_mk
        (Continuous.subtype_mk
          (Continuous.subtype_mk
            (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_subtype_val)))) _) _)
        (continuous_pi fun a =>
          (continuous_apply (⟨a.val, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset ι))).comp
            (continuous_fst.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_subtype_val))))) _

/-- The map `strataSliceSpace D I → strataDeform D I I` matching `VA.boundarySliceMap`. -/
def strataSliceDeformMap (D : Set S) (I : Finset ι) :
    C(↥(strataSliceSpace SA hv s1 D I), ↥(strataDeform SA hv s1 D I I)) :=
  ContinuousMap.mk
    (fun z => (⟨VA.sliceMap (closedAtlas SA hv s1) I
      (VA.boundarySliceIncl (closedAtlas SA hv s1) I z.val), z.property⟩ :
      ↥(strataDeform SA hv s1 D I I)))
    (((VA.sliceMap (closedAtlas SA hv s1) I).continuous.comp
      ((VA.boundarySliceIncl (closedAtlas SA hv s1) I).continuous.comp continuous_subtype_val)).subtype_mk _)

def strataSliceRawMap (D : Set S) (I : Finset ι)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    HA.singularPair R (strataSliceSupport SA hv s1 D I K)ᶜ ⟶
      HA.singularPair R (strataSupport SA hv s1 D I I K)ᶜ :=
  HA.pairMap R _ _ (strataSliceDeformMap SA hv s1 D I) (fun _ h => h)

def strataSliceChainMap (D : Set S) (I : Finset ι)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    strataSliceChains SA hv s1 R D I K ⟶ strataChains SA hv s1 R D I I K :=
  VA.fixedMap R (closedAtlas SA hv s1).lab Finset.univ _
    (strataSliceChainAct SA hv s1 R D I K) _
    (strataChainAct SA hv s1 R D I I K)
    (strataSliceRawMap SA hv s1 R D I K)
    (fun g => by
      unfold strataSliceChainAct strataSliceRawMap strataChainAct
      rw [HA.pairMap_comp, HA.pairMap_comp]
      exact RelativePartial.pairCongr fun z => Subtype.ext
        (VA.sliceMap_equivariant (closedAtlas SA hv s1) I g
          (VA.boundarySliceIncl (closedAtlas SA hv s1) I z.val)))

/-- For any `D ⊆ {r | r < s1}`, `strataSliceChainMap D I (ptK x1)` is a quasi-isomorphism in all
degrees `n : ℕ`. -/
theorem strataSliceChainMap_quasiIso (D : Set S) (hD : D ⊆ {r : S | r < s1})
    (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R) (I : Finset ι)
    (x1 : ↥(closedStratum SA.baseStrata s1)) (n : ℕ) :
    Function.Bijective
      (HomologicalComplex.homologyMap (strataSliceChainMap SA hv s1 R D I (ptK x1)) n).hom := by
  let A1 := closedAtlas SA hv s1
  obtain ⟨e⟩ := obsLine_free A1.lab Finset.univ R
  let θ : Module.Dual R (GA.ObsLine A1.lab Finset.univ R) ≃ₗ[R] R :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have hu := unit_card A1 R hU
  let h := strataSliceHomeo SA hv s1 D hD I
  let hC : C(↥(strataSliceSpace SA hv s1 D I), ↥(strataSlice SA hv s1 D I I)) :=
    ⟨h, h.continuous⟩
  let hC_inv : C(↥(strataSlice SA hv s1 D I I), ↥(strataSliceSpace SA hv s1 D I)) :=
    ⟨h.symm, h.symm.continuous⟩
  have hraw_bij : Function.Bijective
      (HomologicalComplex.homologyMap (strataSliceRawMap SA hv s1 R D I (ptK x1)) n).hom := by
    have hm1 : Set.MapsTo hC (strataSliceSupport SA hv s1 D I (ptK x1))ᶜ
        (iotaStrata SA hv s1 D I I ⁻¹' strataSupport SA hv s1 D I I (ptK x1))ᶜ := by
      intro z hz hmem
      exact hz (by
        change VA.sliceMap (closedAtlas SA hv s1) I
          (VA.boundarySliceIncl (closedAtlas SA hv s1) I z.val) ∈
          VA.supp (closedAtlas SA hv s1) I I (ptK x1)
        exact hmem)
    have hm1_inv : Set.MapsTo hC_inv
        (iotaStrata SA hv s1 D I I ⁻¹' strataSupport SA hv s1 D I I (ptK x1))ᶜ
        (strataSliceSupport SA hv s1 D I (ptK x1))ᶜ := by
      intro w hw hmem
      have h1 : h (h.symm w) = w := h.apply_symm_apply w
      exact hw (by
        change (iotaStrata SA hv s1 D I I w).val ∈ VA.supp (closedAtlas SA hv s1) I I (ptK x1)
        rw [← h1]
        exact hmem)
    have hcomp1 : HA.pairMap R _ _ hC hm1 ≫ HA.pairMap R _ _ hC_inv hm1_inv = 𝟙 _ := by
      rw [HA.pairMap_comp]
      refine Eq.trans ?_ (HA.pairMap_id R _ (fun _ hx => hx))
      exact RelativePartial.pairCongr fun z => h.symm_apply_apply z
    have hcomp2 : HA.pairMap R _ _ hC_inv hm1_inv ≫ HA.pairMap R _ _ hC hm1 = 𝟙 _ := by
      rw [HA.pairMap_comp]
      refine Eq.trans ?_ (HA.pairMap_id R _ (fun _ hx => hx))
      exact RelativePartial.pairCongr fun w => h.apply_symm_apply w
    have hb1 : Function.Bijective
        (HomologicalComplex.homologyMap (HA.pairMap R _ _ hC hm1) n).hom := by
      refine ⟨fun a b hab => ?_, fun b => ⟨(HomologicalComplex.homologyMap
          (HA.pairMap R _ _ hC_inv hm1_inv) n).hom b, ?_⟩⟩
      · have h1 := congrArg (HomologicalComplex.homologyMap
            (HA.pairMap R _ _ hC_inv hm1_inv) n).hom hab
        have hid : HomologicalComplex.homologyMap (HA.pairMap R _ _ hC hm1) n ≫
            HomologicalComplex.homologyMap (HA.pairMap R _ _ hC_inv hm1_inv) n = 𝟙 _ := by
          rw [← HomologicalComplex.homologyMap_comp, hcomp1, HomologicalComplex.homologyMap_id]
        exact (congrArg (fun φ => φ.hom a) hid).symm.trans (h1.trans (congrArg (fun φ => φ.hom b) hid))
      · have hid : HomologicalComplex.homologyMap (HA.pairMap R _ _ hC_inv hm1_inv) n ≫
            HomologicalComplex.homologyMap (HA.pairMap R _ _ hC hm1) n = 𝟙 _ := by
          rw [← HomologicalComplex.homologyMap_comp, hcomp2, HomologicalComplex.homologyMap_id]
        exact congrArg (fun φ => φ.hom b) hid
    have hm2 : Set.MapsTo (iotaStrata SA hv s1 D I I)
        (iotaStrata SA hv s1 D I I ⁻¹' strataSupport SA hv s1 D I I (ptK x1))ᶜ
        (strataSupport SA hv s1 D I I (ptK x1))ᶜ := fun _ hx => hx
    have hb2 := iota_bij_strata SA hv s1 R D I I (Finset.Subset.refl I) x1 n hm2
    have hfac : strataSliceRawMap SA hv s1 R D I (ptK x1) =
        HA.pairMap R _ _ hC hm1 ≫ HA.pairMap R _ _ (iotaStrata SA hv s1 D I I) hm2 := by
      unfold strataSliceRawMap
      rw [HA.pairMap_comp]
      exact RelativePartial.pairCongr fun z => Subtype.ext rfl
    rw [hfac, HomologicalComplex.homologyMap_comp]
    exact hb2.comp hb1
  let raw := strataSliceRawMap SA hv s1 R D I (ptK x1)
  let tw := strataSliceChainMap SA hv s1 R D I (ptK x1)
  let inS := fixedIncl R A1.lab Finset.univ _ (strataSliceChainAct SA hv s1 R D I (ptK x1)) θ
  let inD := fixedIncl R A1.lab Finset.univ _ (strataChainAct SA hv s1 R D I I (ptK x1)) θ
  let avS := fixedAvg R A1.lab Finset.univ _ (strataSliceChainAct SA hv s1 R D I (ptK x1)) θ
    (strataSliceChainAct_mul SA hv s1 R D I (ptK x1)) hu
  let avD := fixedAvg R A1.lab Finset.univ _ (strataChainAct SA hv s1 R D I I (ptK x1)) θ
    (strataChainAct_mul SA hv s1 R D I I (ptK x1)) hu
  have hn1 : tw ≫ inD = inS ≫ raw :=
    fixedIncl_naturality R A1.lab Finset.univ _ _ _ _ raw θ _
  have hn2 : avS ≫ tw = raw ≫ avD :=
    fixedAvg_naturality R A1.lab Finset.univ _ _ _ _ raw θ
      (strataSliceChainAct_mul SA hv s1 R D I (ptK x1)) hu _
      (strataChainAct_mul SA hv s1 R D I I (ptK x1))
  have hiaS : inS ≫ avS = 𝟙 _ := fixedIncl_avg R A1.lab Finset.univ _ _ θ _ hu
  have hiaD : inD ≫ avD = 𝟙 _ := fixedIncl_avg R A1.lab Finset.univ _ _ θ _ hu
  have hH1 : HomologicalComplex.homologyMap tw n ≫ HomologicalComplex.homologyMap inD n =
      HomologicalComplex.homologyMap inS n ≫ HomologicalComplex.homologyMap raw n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hn1]
  have hH2 : HomologicalComplex.homologyMap avS n ≫ HomologicalComplex.homologyMap tw n =
      HomologicalComplex.homologyMap raw n ≫ HomologicalComplex.homologyMap avD n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hn2]
  have hHS : HomologicalComplex.homologyMap inS n ≫ HomologicalComplex.homologyMap avS n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, hiaS, HomologicalComplex.homologyMap_id]
  have hHD : HomologicalComplex.homologyMap inD n ≫ HomologicalComplex.homologyMap avD n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, hiaD, HomologicalComplex.homologyMap_id]
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · have h1 : (HomologicalComplex.homologyMap raw n).hom ((HomologicalComplex.homologyMap inS n).hom a) =
        (HomologicalComplex.homologyMap raw n).hom ((HomologicalComplex.homologyMap inS n).hom b) := by
      have ha := congrArg (fun φ => φ.hom a) hH1
      have hb := congrArg (fun φ => φ.hom b) hH1
      exact ha.symm.trans ((congrArg (HomologicalComplex.homologyMap inD n).hom hab).trans hb)
    have h2 := hraw_bij.1 h1
    exact (congrArg (fun φ => φ.hom a) hHS).symm.trans
      ((congrArg (HomologicalComplex.homologyMap avS n).hom h2).trans (congrArg (fun φ => φ.hom b) hHS))
  · obtain ⟨w, hw⟩ := hraw_bij.2 ((HomologicalComplex.homologyMap inD n).hom z)
    refine ⟨(HomologicalComplex.homologyMap avS n).hom w, ?_⟩
    have h1 : (HomologicalComplex.homologyMap tw n).hom ((HomologicalComplex.homologyMap avS n).hom w) =
        (HomologicalComplex.homologyMap avD n).hom ((HomologicalComplex.homologyMap raw n).hom w) :=
      congrArg (fun φ => φ.hom w) hH2
    refine h1.trans ?_
    change (HomologicalComplex.homologyMap avD n).hom
      ((HomologicalComplex.homologyMap (strataSliceRawMap SA hv s1 R D I (ptK x1)) n).hom w) = z
    rw [hw]
    exact congrArg (fun φ => φ.hom z) hHD

end StrataSlice

/-! ## Section 3: Compact closed support of a singular chain -/

section CompactSupp

variable {R : Type} [CommRing R] {M : Type} [TopologicalSpace M] [T2Space M]

/-- Any singular chain `e ∈ supp R U k` is supported on a compact (hence closed) subset `K ⊆ U`. -/
theorem compact_supp_of_mem_supp {U : Set M} {k : ℕ} {e : singularChain R M k}
    (he : e ∈ Impl.LocalExcision.supp R U k) :
    ∃ K : Set M, IsCompact K ∧ IsClosed K ∧ K ⊆ U ∧ e ∈ Impl.LocalExcision.supp R K k := by
  let e' : Finsupp (C(Pt k, M)) R := e
  let K : Set M := ⋃ σ ∈ e'.support, Set.range (σ : Pt k → M)
  have hKcpt : IsCompact K :=
    e'.support.isCompact_biUnion fun σ _ => isCompact_range σ.continuous
  have hKcl : IsClosed K := hKcpt.isClosed
  have hle : Impl.LocalExcision.supp R U k ≤
      Finsupp.supported R R {σ : C(Pt k, M) | Set.range (σ : Pt k → M) ⊆ U} :=
    supp_le_of_single R _ fun σ hσ => (Finsupp.mem_supported R _).mpr fun τ hτ => by
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hτ
      have hτ' : τ = σ := by
        by_contra hne
        exact hτ (Finsupp.single_eq_of_ne (Ne.symm hne))
      subst hτ'
      exact hσ
  have hKU : K ⊆ U := by
    rintro x ⟨_, ⟨σ, rfl⟩, ⟨_, ⟨hσ, rfl⟩, hx⟩⟩
    exact ((Finsupp.mem_supported R _).mp (hle he) hσ) hx
  have heK : e ∈ Impl.LocalExcision.supp R K k := by
    change e' ∈ Impl.LocalExcision.supp R K k
    rw [← Finsupp.sum_single e']
    refine Submodule.sum_mem _ fun σ hσ => single_mem_supp R ?_ (e' σ)
    intro x hx
    exact Set.mem_biUnion hσ hx
  exact ⟨K, hKcpt, hKcl, hKU, heK⟩

end CompactSupp

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainAlg

end
