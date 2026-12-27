import ImplicitAtlas.Impl.Full.FA.CycleProduct.Top

/-!
Naturality of the product of top twisted chains under linear identifications, the unit on a
zero-dimensional space, and the property `IsTop` (a fundamental chain tensored with the dual
functional taking the value one on its class), which is preserved by all of them.
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.HA.SmallChains (push)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy (castChain)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ (shuffleChain_push)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

section ChainFacts
variable {K L : ChainComplex (ModuleCat.{0} R) ℕ}

theorem iCycles_cyclesMap (f : K ⟶ L) (n : ℕ) (z : K.cycles n) :
    (L.iCycles n).hom ((HomologicalComplex.cyclesMap f n).hom z) =
      (f.f n).hom' ((K.iCycles n).hom z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f n) z

theorem homologyMap_class (f : K ⟶ L) (n : ℕ) (z : K.cycles n) :
    (HomologicalComplex.homologyMap f n).hom ((K.homologyπ n).hom z) =
      (L.homologyπ n).hom ((HomologicalComplex.cyclesMap f n).hom z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f n) z

theorem iCycles_injective (n : ℕ) : Function.Injective (K.iCycles n).hom :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

end ChainFacts

/-! ### Transport -/

variable {E F G E' F' G' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']

/-- A linear identification as a continuous map. -/
def toC (α : E ≃L[ℝ] E') : C(E, E') := ⟨α, α.continuous⟩

theorem toC_mapsTo (α : E ≃L[ℝ] E') :
    Set.MapsTo (toC α) ({0}ᶜ : Set E) ({0}ᶜ : Set E') :=
  fun _ hv h0 => hv (α.map_eq_zero_iff.mp h0)

/-- The induced map of pairs `(E, E ∖ 0) → (E', E' ∖ 0)` on singular chains. -/
abbrev pm (α : E ≃L[ℝ] E') : singularPair R ({0}ᶜ : Set E) ⟶ singularPair R ({0}ᶜ : Set E') :=
  pairMap R _ _ (toC α) (toC_mapsTo α)

theorem pm_comp (α : E ≃L[ℝ] F) (β : F ≃L[ℝ] G) : pm R α ≫ pm R β = pm R (α.trans β) := by
  unfold pm
  rw [pairMap_comp]
  exact pairMap_congr R _ _ (ContinuousMap.ext fun _ => rfl) _ _

theorem pm_refl (α : E ≃L[ℝ] E) (h : ∀ e, α e = e) : pm R α = 𝟙 _ := by
  unfold pm
  rw [← pairMap_id R ({0}ᶜ : Set E) (fun _ h => h)]
  exact pairMap_congr R _ _ (ContinuousMap.ext h) _ _

/-- The transport of the dual line. -/
def dualTr (α : E ≃L[ℝ] E') (p : ℕ) :
    Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p) →ₗ[R]
      Module.Dual R ((singularPair R ({0}ᶜ : Set E')).homology p) :=
  (HomologicalComplex.homologyMap (pm R α.symm) p).hom.dualMap

/-- The transport of top twisted chains. -/
def tr (α : E ≃L[ℝ] E') (p : ℕ) : Top R E p →ₗ[R] Top R E' p :=
  TensorProduct.map ((pm R α).f p).hom' (dualTr R α p)

theorem tr_tmul (α : E ≃L[ℝ] E') (p : ℕ) (a : (singularPair R ({0}ᶜ : Set E)).X p)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p)) :
    tr R α p (a ⊗ₜ[R] u) = ((pm R α).f p).hom' a ⊗ₜ[R] dualTr R α p u := rfl

theorem tr_trans (α : E ≃L[ℝ] F) (β : F ≃L[ℝ] G) (p : ℕ) (x : Top R E p) :
    tr R β p (tr R α p x) = tr R (α.trans β) p x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a u =>
    rw [tr_tmul, tr_tmul, tr_tmul]
    congr 1
    · have h := congrArg (fun k : singularPair R ({0}ᶜ : Set E) ⟶ singularPair R ({0}ᶜ : Set G) =>
        (k.f p).hom' a) (pm_comp R α β)
      exact h
    · have h : pm R β.symm ≫ pm R α.symm = pm R (α.trans β).symm := pm_comp R β.symm α.symm
      have h' := congrArg (fun k : singularPair R ({0}ᶜ : Set G) ⟶ singularPair R ({0}ᶜ : Set E) =>
        HomologicalComplex.homologyMap k p) h
      simp only [HomologicalComplex.homologyMap_comp] at h'
      apply LinearMap.ext
      intro t
      exact congrArg u (ConcreteCategory.congr_hom h' t)

theorem tr_refl (α : E ≃L[ℝ] E) (h : ∀ e, α e = e) (p : ℕ) (x : Top R E p) :
    tr R α p x = x := by
  have h' : ∀ e, α.symm e = e := fun e => by
    apply α.injective
    rw [α.apply_symm_apply, h]
  have e₁ : ((pm R α).f p).hom' = LinearMap.id := by
    rw [pm_refl R α h]
    rfl
  have e₂ : dualTr R α p = LinearMap.id := by
    unfold dualTr
    rw [pm_refl R α.symm h', HomologicalComplex.homologyMap_id]
    rfl
  unfold tr
  rw [e₁, e₂, TensorProduct.map_id]
  rfl

/-! ### Naturality of the product -/

section Natural
variable (Φ : (E × F) ≃L[ℝ] G) (Φ' : (E' × F') ≃L[ℝ] G') (α : E ≃L[ℝ] E') (β : F ≃L[ℝ] F')
  (γ : G ≃L[ℝ] G') (hγ : ∀ e f, γ (Φ (e, f)) = Φ' (α e, β f))
  (p q n : ℕ) (h : p + q = n)

include hγ in
theorem prodChain_tr (a : (singularPair R ({0}ᶜ : Set E)).X p)
    (b : (singularPair R ({0}ᶜ : Set F)).X q) :
    ((pm R γ).f n).hom' (prodChain R Φ p q n h a b) =
      prodChain R Φ' p q n h (((pm R α).f p).hom' a) (((pm R β).f q).hom' b) := by
  subst h
  obtain ⟨a', rfl⟩ := singularPairProj_surjective R ({0}ᶜ : Set E) p a
  obtain ⟨b', rfl⟩ := singularPairProj_surjective R ({0}ᶜ : Set F) q b
  unfold pm
  rw [prodChain_proj R Φ, pairMap_apply_proj, pairMap_apply_proj, prodChain_proj R Φ', map_smul,
    pairMap_apply_proj]
  change (-1 : R) ^ (p * q) • ((singularPairProj R ({0}ᶜ : Set G')).f (p + q)).hom'
      (push R (p + q) (toC γ) (push R (p + q) (prodMapC Φ) (shuffleChain R p q a' b'))) =
    (-1 : R) ^ (p * q) • ((singularPairProj R ({0}ᶜ : Set G')).f (p + q)).hom'
      (push R (p + q) (prodMapC Φ')
        (shuffleChain R p q (push R p (toC α) a') (push R q (toC β) b')))
  have hmap : (toC γ).comp (prodMapC Φ) = (prodMapC Φ').comp ((toC α).prodMap (toC β)) :=
    ContinuousMap.ext fun w => hγ w.1 w.2
  rw [← shuffleChain_push, ← ImplicitAtlas.Full.HA.SmallChains.push_comp,
    ← ImplicitAtlas.Full.HA.SmallChains.push_comp, hmap]

include hγ in
theorem prodCycle_tr (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (singularPair R ({0}ᶜ : Set F)).cycles q) :
    (HomologicalComplex.cyclesMap (pm R γ) n).hom (prodCycle R Φ p q n h x y) =
      prodCycle R Φ' p q n h ((HomologicalComplex.cyclesMap (pm R α) p).hom x)
        ((HomologicalComplex.cyclesMap (pm R β) q).hom y) := by
  apply iCycles_injective R n
  rw [iCycles_cyclesMap, prodCycle_rep, prodCycle_rep, iCycles_cyclesMap, iCycles_cyclesMap,
    prodChain_tr R Φ Φ' α β γ hγ p q n h]

include hγ in
theorem prodDual_tr (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q)
    (hp' : Module.finrank ℝ E' = p) (hq' : Module.finrank ℝ F' = q)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p))
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology q)) :
    prodDual R Φ' p q n h hp' hq' (dualTr R α p u) (dualTr R β q v) =
      dualTr R γ n (prodDual R Φ p q n h hp hq u v) := by
  symm
  apply prodDual_unique R Φ' p q n h hp' hq'
  intro x y
  have hγ' : ∀ e f, γ.symm (Φ' (e, f)) = Φ (α.symm e, β.symm f) := fun e f => by
    apply γ.injective
    rw [γ.apply_symm_apply, hγ, α.apply_symm_apply, β.apply_symm_apply]
  change prodDual R Φ p q n h hp hq u v ((HomologicalComplex.homologyMap (pm R γ.symm) n).hom
      (prodClass R Φ' p q n h x y)) =
    u ((HomologicalComplex.homologyMap (pm R α.symm) p).hom
        (((singularPair R ({0}ᶜ : Set E')).homologyπ p).hom x)) *
      v ((HomologicalComplex.homologyMap (pm R β.symm) q).hom
        (((singularPair R ({0}ᶜ : Set F')).homologyπ q).hom y))
  rw [prodClass_apply, homologyMap_class,
    prodCycle_tr R Φ' Φ α.symm β.symm γ.symm hγ' p q n h, ← prodClass_apply, prodDual_apply,
    homologyMap_class, homologyMap_class]

include hγ in
theorem mul_tr (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q)
    (hp' : Module.finrank ℝ E' = p) (hq' : Module.finrank ℝ F' = q)
    (x : Top R E p) (y : Top R F q) :
    mul R Φ' p q n h hp' hq' (tr R α p x) (tr R β q y) =
      tr R γ n (mul R Φ p q n h hp hq x y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul b v =>
      rw [tr_tmul, tr_tmul, mul_tmul, mul_tmul, tr_tmul,
        prodChain_tr R Φ Φ' α β γ hγ p q n h, prodDual_tr R Φ Φ' α β γ hγ p q n h hp hq hp' hq']

end Natural

/-! ### The unit -/

section Unit
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

/-- The point of the zero-simplex. -/
def point0 : HA.stdSimplex 0 :=
  ⟨fun _ => 1, by
    change (∑ _i : Fin 1, (1 : NNReal)) = 1
    simp⟩

theorem exists_ptZ (h0 : Module.finrank ℝ U = 0) :
    ∃ z : (singularPair R ({0}ᶜ : Set U)).cycles 0,
      (singularPair R ({0}ᶜ : Set U)).iCycles 0 z =
        ((singularPairProj R ({0}ᶜ : Set U)).f 0).hom'
          (Finsupp.single (ContinuousMap.const (HA.stdSimplex 0) (0 : U)) (1 : R)) ∧
      Function.Bijective (fun r : R => r • (singularPair R ({0}ᶜ : Set U)).homologyπ 0 z) := by
  haveI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  exact affineSimplex_generates R U 0 h0 (fun _ => 0) (affineIndependent_of_subsingleton ℝ _)
    (ContinuousMap.const (HA.stdSimplex 0) (0 : U)) (fun u => by simp) point0
    (fun _ => one_ne_zero) rfl

/-- The point cycle of a zero-dimensional space. -/
def ptZ (h0 : Module.finrank ℝ U = 0) : (singularPair R ({0}ᶜ : Set U)).cycles 0 :=
  (exists_ptZ R h0).choose

theorem ptZ_rep (h0 : Module.finrank ℝ U = 0) :
    ((singularPair R ({0}ᶜ : Set U)).iCycles 0).hom (ptZ R h0) =
      ((singularPairProj R ({0}ᶜ : Set U)).f 0).hom'
        (Finsupp.single (ContinuousMap.const (HA.stdSimplex 0) (0 : U)) (1 : R)) :=
  (exists_ptZ R h0).choose_spec.1

theorem ptZ_bij (h0 : Module.finrank ℝ U = 0) :
    Function.Bijective (fun r : R =>
      r • ((singularPair R ({0}ᶜ : Set U)).homologyπ 0).hom (ptZ R h0)) :=
  (exists_ptZ R h0).choose_spec.2

/-- The unit of the product. -/
def unitTop (h0 : Module.finrank ℝ U = 0) : Top R U 0 :=
  ((singularPair R ({0}ᶜ : Set U)).iCycles 0).hom (ptZ R h0) ⊗ₜ[R]
    coord R _ (ptZ_bij R h0)

theorem path_zero_snd {q : ℕ} (π : LatticePath 0 q) (k : Fin (0 + q + 1)) :
    (π.pos k).2.val = k.val := by
  induction k using Fin.induction with
  | zero => rw [π.start]; rfl
  | succ k ih =>
    rcases π.step k with ⟨h1, _⟩ | ⟨_, h2⟩
    · have := (π.pos k.succ).1.isLt
      omega
    · rw [h2, ih]
      simp

theorem path_zero_unique {q : ℕ} (π π' : LatticePath 0 q) : π = π' :=
  ImplicitAtlas.Full.HA.GenericShuffle.latticePath_ext fun k =>
    Prod.ext (Fin.ext (by
      have h1 := (π.pos k).1.isLt
      have h2 := (π'.pos k).1.isLt
      omega)) (Fin.ext (by rw [path_zero_snd, path_zero_snd]))

theorem invCount_zero {q : ℕ} (π : LatticePath 0 q) : π.invCount = 0 := by
  unfold LatticePath.invCount
  refine Finset.sum_eq_zero fun k _ => ?_
  have := (π.pos k.castSucc).1.isLt
  split_ifs <;> omega

theorem pathSimplex_zero_snd {q : ℕ} (π : LatticePath 0 q) (h : 0 + q = q)
    (u : HA.stdSimplex (0 + q)) :
    (pathSimplex π u).2 = cast (congrArg HA.stdSimplex h) u := by
  refine Subtype.ext (funext fun i => ?_)
  let i' : Fin (q + 1) := i
  have hlen : q + 1 = 0 + q + 1 := by omega
  change pathBary π (fun k => (π.pos k).2) i' u = (cast (congrArg HA.stdSimplex h) u).val i'
  rw [stdSimplex_cast_val h]
  unfold pathBary
  rw [Finset.sum_eq_single (Fin.cast hlen i')]
  · have e : (π.pos (Fin.cast hlen i')).2 = i' :=
      Fin.ext (by rw [path_zero_snd]; rfl)
    rw [if_pos e, mul_one]
  · intro k _ hk
    rw [if_neg, mul_zero]
    intro e
    apply hk
    apply Fin.ext
    have := congrArg Fin.val e
    rw [path_zero_snd] at this
    exact this
  · exact fun h => absurd (Finset.mem_univ _) h

variable {F₀ G₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [FiniteDimensional ℝ G₀]
  (h0 : Module.finrank ℝ U = 0) (Φ : (U × F₀) ≃L[ℝ] G₀) (ψ : F₀ ≃L[ℝ] G₀)
  (hψ : ∀ f, Φ (0, f) = ψ f) (q : ℕ)

include hψ in
theorem prodChain_unit (b : (singularPair R ({0}ᶜ : Set F₀)).X q) :
    prodChain R Φ 0 q q (Nat.zero_add q)
        (((singularPair R ({0}ᶜ : Set U)).iCycles 0).hom (ptZ R h0)) b =
      ((pm R ψ).f q).hom' b := by
  rw [ptZ_rep]
  refine ImplicitAtlas.Full.VA.ExteriorDual.chain_induction R ({0}ᶜ : Set F₀) q
    (P := fun b => prodChain R Φ 0 q q (Nat.zero_add q)
        (((singularPairProj R ({0}ᶜ : Set U)).f 0).hom'
          (Finsupp.single (ContinuousMap.const (HA.stdSimplex 0) (0 : U)) (1 : R))) b =
      ((pm R ψ).f q).hom' b) b ?_ ?_ ?_
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  intro τ s
  rw [prodChain_cast,
    relativeShuffle_apply_single,
    Fintype.sum_eq_single (ImplicitAtlas.Full.HA.GenericShuffle.upRightPath 0 q)
      (fun π hπ => absurd (path_zero_unique π _) hπ),
    ImplicitAtlas.Full.VA.ExteriorDual.map_generator,
    ImplicitAtlas.Full.VA.ExteriorDual.map_generator]
  rw [relCast_proj_single R _ (Nat.zero_add q) _ ((toC ψ).comp τ)]
  · rw [invCount_zero]
    simp
  · intro u
    change Φ ((0 : U), τ (pathSimplex (ImplicitAtlas.Full.HA.GenericShuffle.upRightPath 0 q) u).2)
      = ψ (τ (cast (congrArg HA.stdSimplex (Nat.zero_add q)) u))
    rw [hψ, pathSimplex_zero_snd _ (Nat.zero_add q)]

include hψ in
theorem mul_unit_left (hq : Module.finrank ℝ F₀ = q) (y : Top R F₀ q) :
    mul R Φ 0 q q (Nat.zero_add q) h0 hq (unitTop R h0) y = tr R ψ q y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul b v =>
    unfold unitTop
    rw [mul_tmul, tr_tmul, prodChain_unit R h0 Φ ψ hψ q]
    congr 1
    symm
    apply prodDual_unique R Φ 0 q q (Nat.zero_add q) h0 hq
    intro x y
    have hx : prodClass R Φ 0 q q (Nat.zero_add q) x y =
        coord R _ (ptZ_bij R h0) (((singularPair R ({0}ᶜ : Set U)).homologyπ 0).hom x) •
          prodClass R Φ 0 q q (Nat.zero_add q) (ptZ R h0) y := by
      have hz := prodClass_left_zero R Φ 0 q q (Nat.zero_add q)
        (x - coord R _ (ptZ_bij R h0) (((singularPair R ({0}ᶜ : Set U)).homologyπ 0).hom x) •
          ptZ R h0) y (by rw [map_sub, map_smul, coord_smul, sub_self])
      rwa [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at hz
    have hc : prodCycle R Φ 0 q q (Nat.zero_add q) (ptZ R h0) y =
        (HomologicalComplex.cyclesMap (pm R ψ) q).hom y := by
      apply iCycles_injective R q
      rw [prodCycle_rep, iCycles_cyclesMap, prodChain_unit R h0 Φ ψ hψ q]
    have hi : pm R ψ ≫ pm R ψ.symm = 𝟙 _ := by
      rw [pm_comp]
      exact pm_refl R _ fun e => ψ.symm_apply_apply e
    have hh : (HomologicalComplex.homologyMap (pm R ψ.symm) q).hom
        (((singularPair R ({0}ᶜ : Set G₀)).homologyπ q).hom
          ((HomologicalComplex.cyclesMap (pm R ψ) q).hom y)) =
        ((singularPair R ({0}ᶜ : Set F₀)).homologyπ q).hom y := by
      rw [← homologyMap_class]
      have h' := congrArg (fun k : singularPair R ({0}ᶜ : Set F₀) ⟶ singularPair R ({0}ᶜ : Set F₀)
        => HomologicalComplex.homologyMap k q) hi
      simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h'
      exact ConcreteCategory.congr_hom h'
        (((singularPair R ({0}ᶜ : Set F₀)).homologyπ q).hom y)
    rw [hx, map_smul, prodClass_apply, hc, smul_eq_mul]
    congr 1
    exact congrArg v hh

end Unit

/-! ### Fundamental elements -/

/-- A chain representing a class, tensored with a functional taking the value one on it. -/
def IsTop {p : ℕ} (x : Top R E p) : Prop :=
  ∃ (z : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (φ : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p)),
    x = ((singularPair R ({0}ᶜ : Set E)).iCycles p).hom z ⊗ₜ[R] φ ∧
      φ (((singularPair R ({0}ᶜ : Set E)).homologyπ p).hom z) = 1

theorem IsTop.mul (Φ : (E × F) ≃L[ℝ] G) {p q n : ℕ} (h : p + q = n)
    (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q) {x : Top R E p} {y : Top R F q}
    (hx : IsTop R x) (hy : IsTop R y) : IsTop R (mul R Φ p q n h hp hq x y) := by
  obtain ⟨z, φ, rfl, hz⟩ := hx
  obtain ⟨w, ψ, rfl, hw⟩ := hy
  refine ⟨prodCycle R Φ p q n h z w, prodDual R Φ p q n h hp hq φ ψ, ?_, ?_⟩
  · rw [mul_tmul, prodCycle_rep]
  · rw [← prodClass_apply, prodDual_apply, hz, hw, mul_one]

theorem IsTop.tr (α : E ≃L[ℝ] E') {p : ℕ} {x : Top R E p} (hx : IsTop R x) :
    IsTop R (tr R α p x) := by
  obtain ⟨z, φ, rfl, hz⟩ := hx
  refine ⟨(HomologicalComplex.cyclesMap (pm R α) p).hom z, dualTr R α p φ, ?_, ?_⟩
  · rw [tr_tmul, iCycles_cyclesMap]
  · change φ ((HomologicalComplex.homologyMap (pm R α.symm) p).hom
      (((singularPair R ({0}ᶜ : Set E')).homologyπ p).hom
        ((HomologicalComplex.cyclesMap (pm R α) p).hom z))) = 1
    have hi : pm R α ≫ pm R α.symm = 𝟙 _ := by
      rw [pm_comp]
      exact pm_refl R _ fun e => α.symm_apply_apply e
    have h' := congrArg (fun k : singularPair R ({0}ᶜ : Set E) ⟶ singularPair R ({0}ᶜ : Set E) =>
      HomologicalComplex.homologyMap k p) hi
    simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h'
    rw [← homologyMap_class]
    exact (congrArg φ (ConcreteCategory.congr_hom h'
      (((singularPair R ({0}ᶜ : Set E)).homologyπ p).hom z))).trans hz

theorem isTop_unit {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (h0 : Module.finrank ℝ U = 0) : IsTop R (unitTop R h0) :=
  ⟨ptZ R h0, _, rfl, coord_self R _ _⟩

/-- The unit is transported to the unit. -/
theorem tr_unit {U U' : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup U'] [NormedSpace ℝ U'] [FiniteDimensional ℝ U'] (α : U ≃L[ℝ] U')
    (h0 : Module.finrank ℝ U = 0) (h0' : Module.finrank ℝ U' = 0) :
    tr R α 0 (unitTop R h0) = unitTop R h0' := by
  have hc : (HomologicalComplex.cyclesMap (pm R α) 0).hom (ptZ R h0) = ptZ R h0' := by
    apply iCycles_injective R 0
    rw [iCycles_cyclesMap, ptZ_rep, ptZ_rep]
    unfold pm
    rw [ImplicitAtlas.Full.VA.ExteriorDual.map_generator]
    have e : (toC α).comp (ContinuousMap.const (HA.stdSimplex 0) (0 : U)) =
        ContinuousMap.const (HA.stdSimplex 0) (0 : U') :=
      ContinuousMap.ext fun _ => map_zero α
    rw [e]
  unfold unitTop
  rw [tr_tmul]
  congr 1
  · rw [← hc, iCycles_cyclesMap]
  · apply LinearMap.ext
    intro t
    have hi : pm R α ≫ pm R α.symm = 𝟙 _ := by
      rw [pm_comp]
      exact pm_refl R _ fun e => α.symm_apply_apply e
    have hb : (HomologicalComplex.homologyMap (pm R α.symm) 0).hom
        (((singularPair R ({0}ᶜ : Set U')).homologyπ 0).hom (ptZ R h0')) =
        ((singularPair R ({0}ᶜ : Set U)).homologyπ 0).hom (ptZ R h0) := by
      rw [← hc, ← homologyMap_class]
      have h' := congrArg (fun k : singularPair R ({0}ᶜ : Set U) ⟶ singularPair R ({0}ᶜ : Set U)
        => HomologicalComplex.homologyMap k 0) hi
      simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h'
      exact ConcreteCategory.congr_hom h'
        (((singularPair R ({0}ᶜ : Set U)).homologyπ 0).hom (ptZ R h0))
    change coord R _ (ptZ_bij R h0)
      ((HomologicalComplex.homologyMap (pm R α.symm) 0).hom t) = coord R _ (ptZ_bij R h0') t
    have ht := coord_smul R _ (ptZ_bij R h0') t
    conv_lhs => rw [← ht]
    rw [map_smul, map_smul, hb, coord_self, smul_eq_mul, mul_one]

end ImplicitAtlas.Full.FA.CycleProduct
end
