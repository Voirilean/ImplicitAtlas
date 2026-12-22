import ImplicitAtlas.Specs.Full.HA.RelativeShuffle

/-! # Barycentric subdivision of singular chains over a commutative ring

Hatcher, *Algebraic Topology*, Proposition 2.21.  The natural subdivision chain map `S`
and a natural chain homotopy `T` with `∂T + T∂ = S - id`, over an arbitrary commutative
ring.  Everything is computed on the free module on vertex tuples of the standard simplex
by coning, then pushed forward along singular simplices.  (The construction of `S` follows
the rational version in the upstream project `virtual-fundamental-class`.)
-/
open CategoryTheory TopCat AlgebraicTopology
open scoped NNReal
noncomputable section
namespace ImplicitAtlas.Full.HA.SmallChains
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-- Points of the standard simplex. -/
abbrev Pt (n : ℕ) : Type := ↥(SimplexCategory.toTop.obj (SimplexCategory.mk n))

variable (R : Type) [CommRing R]
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ## Elementary operations on singular chains -/

def single {q : ℕ} (σ : C(Pt q, X)) (a : R) : singularChain R X q :=
  Finsupp.single σ a

def bd (q : ℕ) : singularChain R X (q+1) →ₗ[R] singularChain R X q :=
  (((singularFunctor R).obj (TopCat.of X)).d (q+1) q).hom'

def push (q : ℕ) (f : C(X,Y)) : singularChain R X q →ₗ[R] singularChain R Y q :=
  (((singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of Y) f).f q).hom'

theorem free_map_single {S T : Type} (g : S → T) (s : S) (a : R) :
    ConcreteCategory.hom ((ModuleCat.free R).map g) (Finsupp.single s a) =
      Finsupp.single (g s) a := by
  show Finsupp.lmapDomain R R g (Finsupp.single s a) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem push_single (q : ℕ) (f : C(X,Y)) (σ : C(Pt q, X)) (a : R) :
    push R q f (single R σ a) = single R (f.comp σ) a := by
  unfold push single singularFunctor
  try simp only [AlternatingFaceMapComplex.map_f]
  show Finsupp.lmapDomain R R _ (Finsupp.single σ a) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

theorem chain_induction (q : ℕ) {P : singularChain R X q → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsingle : ∀ (σ : C(Pt q, X)) (a : R), P (single R σ a)) (z : singularChain R X q) :
    P z := by
  have : ∀ z : C(Pt q, X) →₀ R, P z := fun z =>
    Finsupp.induction_linear (p := fun z => P z) z h0 hadd hsingle
  exact this z

theorem single_eq_smul {q : ℕ} (σ : C(Pt q, X)) (a : R) :
    single R σ a = a • single R σ 1 := by
  show Finsupp.single σ a = a • Finsupp.single σ (1 : R)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem push_comp (q : ℕ) (f : C(X,Y)) (g : C(Y,Z)) (z : singularChain R X q) :
    push R q (g.comp f) z = push R q g (push R q f z) := by
  refine chain_induction R q (P := fun z => push R q (g.comp f) z = push R q g (push R q f z))
    ?_ ?_ ?_ z
  · simp only [map_zero]
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro σ a; rw [push_single, push_single, push_single, ContinuousMap.comp_assoc]

theorem push_bd (q : ℕ) (f : C(X,Y)) (z : singularChain R X (q+1)) :
    bd R q (push R (q+1) f z) = push R q f (bd R q z) :=
  ConcreteCategory.congr_hom
    (((singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of Y) f).comm (q+1) q) z

theorem bd_bd (q : ℕ) (z : singularChain R X (q+2)) : bd R q (bd R (q+1) z) = 0 :=
  ConcreteCategory.congr_hom
    (((singularFunctor R).obj (TopCat.of X)).d_comp_d (q+2) (q+1) q) z

def coface (q : ℕ) (i : Fin (q+2)) : C(Pt q, Pt (q+1)) :=
  SimplexCategory.toTop.map (SimplexCategory.δ i)

private theorem hom'_sum_apply {R : Type} [CommRing R] {M N : ModuleCat.{0} R} {ι : Type}
    (t : Finset ι) (f : ι → (M ⟶ N)) (x : M) :
    (∑ i ∈ t, f i).hom' x = ∑ i ∈ t, (f i).hom' x := by
  classical
  induction t using Finset.induction with
  | empty => rfl
  | @insert a t h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]
    rfl

theorem bd_single (q : ℕ) (σ : C(Pt (q+1), X)) :
    bd R q (single R σ 1) =
      ∑ i : Fin (q+2), ((-1 : R)^(i : ℕ)) • single R (σ.comp (coface q i)) 1 := by
  have h := AlternatingFaceMapComplex.obj_d_eq
    (((SimplicialObject.whiskering (Type) (ModuleCat.{0} R)).obj (ModuleCat.free R)).obj
      (TopCat.toSSet.obj (TopCat.of X))) q
  have h' := congrArg (fun f => ModuleCat.Hom.hom f (single R σ 1)) h
  refine Eq.trans h' ?_
  refine (hom'_sum_apply _ _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  show (-1 : ℤ)^(i : ℕ) • (ModuleCat.Hom.hom ((((SimplicialObject.whiskering (Type)
      (ModuleCat.{0} R)).obj (ModuleCat.free R)).obj
      (TopCat.toSSet.obj (TopCat.of X))).δ i) (single R σ 1)) = _
  rw [← Int.cast_smul_eq_zsmul R]
  push_cast
  congr 1
  exact free_map_single R _ _ _

theorem bd_single' (q : ℕ) (σ : C(Pt (q+1), X)) (a : R) :
    bd R q (single R σ a) =
      ∑ i : Fin (q+2), ((-1 : R)^(i : ℕ) * a) • single R (σ.comp (coface q i)) 1 := by
  rw [single_eq_smul, map_smul, bd_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_comm]

/-! ## Affine simplices -/

theorem coface_val (q : ℕ) (i : Fin (q+2)) (u : Pt q) (j : Fin (q+2)) :
    (coface q i u).val j = ∑ l : Fin (q+1), if i.succAbove l = j then u.val l else 0 := by
  classical
  unfold coface
  change (SimplexCategory.toTopMap (SimplexCategory.δ i) u) j = _
  rw [SimplexCategory.coe_toTopMap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact if_congr Iff.rfl rfl rfl

/-- Affine simplex with the given vertices. -/
def affSimp {n k : ℕ} (v : Fin (k+1) → Pt n) : C(Pt k, Pt n) where
  toFun u := ⟨fun i => ∑ j : Fin (k+1), u.val j * (v j).val i, by
    have h1 : ∀ j, ∑ i : Fin (n+1), (v j).val i = 1 := fun j => (v j).property
    have h2 : ∑ j : Fin (k+1), u.val j = 1 := u.property
    change ∑ i : Fin (n+1), ∑ j : Fin (k+1), u.val j * (v j).val i = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h1, mul_one]
    exact h2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact continuous_finset_sum _ fun j _ =>
      (((continuous_apply j).comp continuous_subtype_val).mul continuous_const)

theorem affSimp_val {n k : ℕ} (v : Fin (k+1) → Pt n) (u : Pt k) (i : Fin (n+1)) :
    (affSimp v u).val i = ∑ j : Fin (k+1), u.val j * (v j).val i := rfl

theorem affSimp_comp_coface {n q : ℕ} (v : Fin (q+2) → Pt n) (i : Fin (q+2)) :
    (affSimp v).comp (coface q i) = affSimp (fun j => v (i.succAbove j)) := by
  refine ContinuousMap.ext fun u => Subtype.ext (funext fun (m : Fin (n+1)) => ?_)
  show (affSimp v (coface q i u)).val m = (affSimp (fun j => v (i.succAbove j)) u).val m
  simp only [affSimp_val, coface_val, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp

theorem coface_comp_affSimp {q k : ℕ} (v : Fin (k+1) → Pt q) (i : Fin (q+2)) :
    (coface q i).comp (affSimp v) = affSimp (fun a => coface q i (v a)) := by
  refine ContinuousMap.ext fun u => Subtype.ext (funext fun (m : Fin (q+2)) => ?_)
  show (coface q i (affSimp v u)).val m = (affSimp (fun a => coface q i (v a)) u).val m
  simp only [affSimp_val, coface_val, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : i.succAbove l = m <;> simp [h]

def vertexPt {n : ℕ} (j : Fin (n+1)) : Pt n :=
  ⟨fun i : Fin (n+1) => if i = j then 1 else 0, by
    change ∑ i : Fin (n+1), (if i = j then (1 : ℝ≥0) else 0) = 1
    simp⟩

theorem affSimp_vertexPt {n k : ℕ} (v : Fin (k+1) → Pt n) (j : Fin (k+1)) :
    affSimp v (vertexPt j) = v j := by
  refine Subtype.ext (funext fun m => ?_)
  rw [affSimp_val]
  show ∑ a : Fin (k+1), (if a = j then (1:ℝ≥0) else 0) * (v a).val m = (v j).val m
  simp [ite_mul]

theorem affSimp_injective {n k : ℕ} :
    Function.Injective (affSimp : (Fin (k+1) → Pt n) → C(Pt k, Pt n)) := by
  intro v w h
  funext j
  rw [← affSimp_vertexPt v j, ← affSimp_vertexPt w j, h]

theorem affSimp_vertices (n : ℕ) :
    affSimp (fun j : Fin (n+1) => vertexPt j) = ContinuousMap.id (Pt n) := by
  refine ContinuousMap.ext fun u => Subtype.ext (funext fun (m : Fin (n+1)) => ?_)
  show (affSimp (fun j : Fin (n+1) => vertexPt j) u).val m = u.val m
  rw [affSimp_val]
  show ∑ a : Fin (n+1), u.val a * (if (m : Fin (n+1)) = a then (1:ℝ≥0) else 0) = u.val m
  simp [mul_ite]

/-! ## The free module on vertex tuples -/

abbrev AM (n k : ℕ) := (Fin (k+1) → Pt n) →₀ R

def aff {n k : ℕ} : AM R n k →ₗ[R] singularChain R (Pt n) k :=
  Finsupp.linearCombination R (fun v => single R (affSimp v) 1)

theorem aff_single {n k : ℕ} (v : Fin (k+1) → Pt n) (c : R) :
    aff R (Finsupp.single v c) = single R (affSimp v) c := by
  unfold aff
  rw [Finsupp.linearCombination_single, ← single_eq_smul]

def bdA {n k : ℕ} : AM R n (k+1) →ₗ[R] AM R n k :=
  Finsupp.linearCombination R (fun v => ∑ i : Fin (k+2),
    Finsupp.single (fun j => v (i.succAbove j)) ((-1 : R)^(i : ℕ)))

theorem bdA_single {n k : ℕ} (v : Fin (k+2) → Pt n) (c : R) :
    bdA R (Finsupp.single v c) = ∑ i : Fin (k+2),
      Finsupp.single (fun j => v (i.succAbove j)) ((-1 : R)^(i : ℕ) * c) := by
  unfold bdA
  rw [Finsupp.linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_comm]

theorem bd_aff {n k : ℕ} (s : AM R n (k+1)) :
    bd R k (aff R s) = aff R (bdA R s) := by
  induction s using Finsupp.induction_linear with
  | h0 => simp
  | hadd s t hs ht => simp only [map_add, hs, ht]
  | hsingle v c =>
    rw [aff_single, bd_single', bdA_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aff_single, affSimp_comp_coface, single_eq_smul R _ ((-1 : R)^(i : ℕ) * c)]

theorem aff_injective {n k : ℕ} (s t : AM R n k) (h : aff R s = aff R t) : s = t := by
  have key : ∀ s : AM R n k,
      @Eq (C(Pt k, Pt n) →₀ R) (aff R s) (Finsupp.mapDomain affSimp s) := by
    intro s
    induction s using Finsupp.induction_linear with
    | h0 => rw [map_zero, Finsupp.mapDomain_zero]
    | hadd s t hs ht =>
      rw [Finsupp.mapDomain_add]
      exact (map_add (aff R) s t).trans (congrArg₂ (· + ·) hs ht)
    | hsingle v c =>
      rw [Finsupp.mapDomain_single]
      exact aff_single R v c
  apply Finsupp.mapDomain_injective affSimp_injective
  rw [← key, ← key]
  exact h

def pushA {n m k : ℕ} (g : Pt n → Pt m) : AM R n k →ₗ[R] AM R m k :=
  Finsupp.lmapDomain R R (fun v j => g (v j))

theorem pushA_single {n m k : ℕ} (g : Pt n → Pt m) (v : Fin (k+1) → Pt n) (c : R) :
    pushA R g (Finsupp.single v c) = Finsupp.single (fun j => g (v j)) c := by
  unfold pushA
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem aff_pushA {q k : ℕ} (i : Fin (q+2)) (s : AM R q k) :
    aff R (pushA R (coface q i) s) = push R k (coface q i) (aff R s) := by
  induction s using Finsupp.induction_linear with
  | h0 => simp
  | hadd s t hs ht => simp only [map_add, hs, ht]
  | hsingle v c =>
    rw [pushA_single, aff_single, aff_single, push_single, coface_comp_affSimp]

def coneA {n k : ℕ} (b : Pt n) : AM R n k →ₗ[R] AM R n (k+1) :=
  Finsupp.lmapDomain R R (fun v => (Fin.cons b v : Fin (k+2) → Pt n))

theorem coneA_single {n k : ℕ} (b : Pt n) (v : Fin (k+1) → Pt n) (c : R) :
    coneA R b (Finsupp.single v c) = Finsupp.single (Fin.cons b v : Fin (k+2) → Pt n) c := by
  unfold coneA
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem bdA_coneA {n k : ℕ} (b : Pt n) (s : AM R n (k+1)) :
    bdA R (coneA R b s) = s - coneA R b (bdA R s) := by
  induction s using Finsupp.induction_linear with
  | h0 => simp
  | hadd s t hs ht => simp only [map_add, hs, ht]; abel
  | hsingle v c =>
    rw [coneA_single, bdA_single, bdA_single, map_sum, Fin.sum_univ_succ]
    simp only [coneA_single]
    have h0 : (fun j : Fin (k+2) => (Fin.cons b v : Fin (k+3) → Pt n)
        ((0 : Fin (k+3)).succAbove j)) = v := by
      funext j; simp [Fin.succAbove_zero]
    have h1 : ∀ i : Fin (k+2), (fun j : Fin (k+2) => (Fin.cons b v : Fin (k+3) → Pt n)
        (i.succ.succAbove j)) = (Fin.cons b (fun j => v (i.succAbove j)) : Fin (k+2) → Pt n) := by
      intro i; funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp [Fin.succ_succAbove_succ]
    simp only [h0, h1, pow_zero, one_mul, Fin.val_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finsupp.single_neg, Fin.val_succ, pow_succ]
    congr 1
    ring

def augA {n : ℕ} : AM R n 0 →ₗ[R] R := Finsupp.linearCombination R (fun _ => (1:R))

theorem augA_single {n : ℕ} (v : Fin 1 → Pt n) (c : R) : augA R (Finsupp.single v c) = c := by
  unfold augA
  rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem bdA_coneA_zero {n : ℕ} (b : Pt n) (s : AM R n 0) :
    bdA R (coneA R b s) = s - augA R s • Finsupp.single (fun _ => b) 1 := by
  induction s using Finsupp.induction_linear with
  | h0 => simp
  | hadd s t hs ht => simp only [map_add, hs, ht, add_smul]; abel
  | hsingle v c =>
    rw [coneA_single, bdA_single, Fin.sum_univ_two, augA_single, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    have h0 : (fun j : Fin 1 => (Fin.cons b v : Fin 2 → Pt n) ((0 : Fin 2).succAbove j)) = v := by
      funext j; simp [Fin.succAbove_zero]
    have h1 : (fun j : Fin 1 => (Fin.cons b v : Fin 2 → Pt n) ((1 : Fin 2).succAbove j)) =
        fun _ => b := by
      funext j; rw [Fin.fin_one_eq_zero j]; rfl
    simp only [h0, h1, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_mul,
      Finsupp.single_neg, sub_eq_add_neg]

/-! ## The subdivision operator -/

def baryF {n : ℕ} (F : Finset (Fin (n+1))) (hF : F.Nonempty) : Pt n :=
  ⟨fun i : Fin (n+1) => if i ∈ F then ((F.card : ℕ) : ℝ≥0)⁻¹ else 0, by
    change ∑ i : Fin (n+1), (if i ∈ F then ((F.card : ℕ) : ℝ≥0)⁻¹ else 0) = 1
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hF.card_pos.ne')⟩

def baryPt (n : ℕ) : Pt n := baryF Finset.univ Finset.univ_nonempty

def sdA : ∀ q : ℕ, AM R q q
  | 0 => Finsupp.single (fun _ => baryPt 0) 1
  | q+1 => coneA R (baryPt (q+1))
      (∑ i : Fin (q+2), ((-1 : R)^(i : ℕ)) • pushA R (coface q i) (sdA q))

def Bq (q : ℕ) : AM R (q+1) q :=
  ∑ i : Fin (q+2), ((-1 : R)^(i : ℕ)) • pushA R (coface q i) (sdA R q)

theorem sdA_succ (q : ℕ) : sdA R (q+1) = coneA R (baryPt (q+1)) (Bq R q) := rfl

def Sop (X : Type) [TopologicalSpace X] (q : ℕ) :
    singularChain R X q →ₗ[R] singularChain R X q :=
  Finsupp.linearCombination R (fun σ : C(Pt q, X) => push R q σ (aff R (sdA R q)))

theorem Sop_single (q : ℕ) (σ : C(Pt q, X)) (a : R) :
    Sop R X q (single R σ a) = a • push R q σ (aff R (sdA R q)) :=
  Finsupp.linearCombination_single (v := fun σ : C(Pt q, X) => push R q σ (aff R (sdA R q))) R a σ

/-- The universal simplex. -/
def univ (q : ℕ) : singularChain R (Pt q) q := single R (ContinuousMap.id (Pt q)) 1

theorem push_univ (q : ℕ) (σ : C(Pt q, X)) : push R q σ (univ R q) = single R σ 1 := by
  rw [univ, push_single, ContinuousMap.comp_id]

/-- A natural operator given on simplices satisfies `F (f_* z) = f_* (F z)`. -/
theorem Sop_natural (q : ℕ) (f : C(X,Y)) (z : singularChain R X q) :
    Sop R Y q (push R q f z) = push R q f (Sop R X q z) := by
  refine chain_induction R q
    (P := fun z => Sop R Y q (push R q f z) = push R q f (Sop R X q z)) ?_ ?_ ?_ z
  · simp only [map_zero]
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro σ a
    rw [push_single, Sop_single, Sop_single, map_smul, push_comp]

/-- The face sum of an operator given on the universal simplex is its value on `∂ univ`. -/
theorem aff_Bq (q : ℕ) : aff R (Bq R q) = Sop R (Pt (q+1)) q (bd R q (univ R (q+1))) := by
  unfold Bq univ
  rw [bd_single, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, aff_pushA, Sop_single, one_smul, ContinuousMap.id_comp]

theorem Sop_comm_of (q : ℕ) (hG : bd R q (aff R (sdA R (q+1))) = aff R (Bq R q))
    (z : singularChain R X (q+1)) :
    bd R q (Sop R X (q+1) z) = Sop R X q (bd R q z) := by
  refine chain_induction R (q+1)
    (P := fun z => bd R q (Sop R X (q+1) z) = Sop R X q (bd R q z)) ?_ ?_ ?_ z
  · simp only [map_zero]
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro σ a
    rw [Sop_single, map_smul, push_bd, hG, aff_Bq, ← Sop_natural, ← push_bd, push_univ,
      single_eq_smul R σ a, map_smul, map_smul]

theorem G_zero : bd R 0 (aff R (sdA R 1)) = aff R (Bq R 0) := by
  have hB : augA R (Bq R 0) = 0 := by
    unfold Bq
    rw [map_sum, Fin.sum_univ_two]
    have h : ∀ i : Fin 2, augA R (pushA R (coface 0 i) (sdA R 0)) = 1 := by
      intro i
      show augA R (pushA R (coface 0 i) (Finsupp.single (fun _ => baryPt 0) 1)) = 1
      rw [pushA_single, augA_single]
    simp only [map_smul, h]
    simp
  rw [sdA_succ, bd_aff, bdA_coneA_zero, hB, zero_smul, sub_zero]

theorem G_succ (q : ℕ) (ih : bd R q (aff R (sdA R (q+1))) = aff R (Bq R q)) :
    bd R (q+1) (aff R (sdA R (q+2))) = aff R (Bq R (q+1)) := by
  have hz : bdA R (Bq R (q+1)) = 0 := by
    apply aff_injective R
    rw [← bd_aff, map_zero, aff_Bq, Sop_comm_of R q ih, bd_bd, map_zero]
  rw [sdA_succ, bd_aff, bdA_coneA, hz, map_zero, sub_zero]

theorem G_all : ∀ q, bd R q (aff R (sdA R (q+1))) = aff R (Bq R q)
  | 0 => G_zero R
  | q+1 => G_succ R q (G_all q)

/-- Subdivision is a chain map. -/
theorem Sop_comm (q : ℕ) (z : singularChain R X (q+1)) :
    bd R q (Sop R X (q+1) z) = Sop R X q (bd R q z) :=
  Sop_comm_of R q (G_all R q) z

theorem pt0_ext (x y : Pt 0) : x = y := by
  have hx : x.val (0 : Fin 1) = 1 := by
    have h : ∑ i : Fin 1, x.val i = 1 := x.property
    simpa using h
  have hy : y.val (0 : Fin 1) = 1 := by
    have h : ∑ i : Fin 1, y.val i = 1 := y.property
    simpa using h
  refine Subtype.ext (funext fun i : Fin 1 => ?_)
  rw [Fin.fin_one_eq_zero i, hx, hy]

theorem aff_sdA_zero : aff R (sdA R 0) = univ R 0 := by
  show aff R (Finsupp.single (fun _ : Fin 1 => baryPt 0) 1) = _
  rw [aff_single]
  have : affSimp (fun _ : Fin 1 => baryPt 0) = ContinuousMap.id (Pt 0) :=
    ContinuousMap.ext fun u => pt0_ext _ _
  rw [this]
  rfl

theorem Sop_zero (z : singularChain R X 0) : Sop R X 0 z = z := by
  refine chain_induction R 0 (P := fun z => Sop R X 0 z = z) ?_ ?_ ?_ z
  · exact map_zero _
  · intro x y hx hy; rw [map_add, hx, hy]
  · intro σ a
    rw [Sop_single, aff_sdA_zero, push_univ, ← single_eq_smul]

/-! ## The chain homotopy -/

def idA (q : ℕ) : AM R q q := Finsupp.single (fun j => vertexPt j) 1

theorem aff_idA (q : ℕ) : aff R (idA R q) = univ R q := by
  rw [idA, aff_single, affSimp_vertices]
  rfl

def tA : ∀ q : ℕ, AM R q (q+1)
  | 0 => 0
  | q+1 => coneA R (baryPt (q+1))
      (sdA R (q+1) - idA R (q+1) -
        ∑ i : Fin (q+2), ((-1 : R)^(i : ℕ)) • pushA R (coface q i) (tA q))

def Top (X : Type) [TopologicalSpace X] (q : ℕ) :
    singularChain R X q →ₗ[R] singularChain R X (q+1) :=
  Finsupp.linearCombination R (fun σ : C(Pt q, X) => push R (q+1) σ (aff R (tA R q)))

theorem Top_single (q : ℕ) (σ : C(Pt q, X)) (a : R) :
    Top R X q (single R σ a) = a • push R (q+1) σ (aff R (tA R q)) :=
  Finsupp.linearCombination_single (v := fun σ : C(Pt q, X) => push R (q+1) σ (aff R (tA R q))) R a σ

theorem Top_natural (q : ℕ) (f : C(X,Y)) (z : singularChain R X q) :
    Top R Y q (push R q f z) = push R (q+1) f (Top R X q z) := by
  refine chain_induction R q
    (P := fun z => Top R Y q (push R q f z) = push R (q+1) f (Top R X q z)) ?_ ?_ ?_ z
  · simp only [map_zero]
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro σ a
    rw [push_single, Top_single, Top_single, map_smul, push_comp]

theorem Top_zero (z : singularChain R X 0) : Top R X 0 z = 0 := by
  refine chain_induction R 0 (P := fun z => Top R X 0 z = 0) ?_ ?_ ?_ z
  · exact map_zero _
  · intro x y hx hy; rw [map_add, hx, hy, add_zero]
  · intro σ a
    have : tA R 0 = 0 := rfl
    rw [Top_single, this, map_zero, map_zero, smul_zero]

theorem aff_faces_tA (q : ℕ) :
    aff R (∑ i : Fin (q+2), ((-1 : R)^(i : ℕ)) • pushA R (coface q i) (tA R q)) =
      Top R (Pt (q+1)) q (bd R q (univ R (q+1))) := by
  unfold univ
  rw [bd_single, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, aff_pushA, Top_single, one_smul, ContinuousMap.id_comp]

/-- The homotopy identity in degree `q + 1`, given it on the boundary of the universal simplex. -/
theorem homotopy_of (q : ℕ)
    (hC : bd R q (Top R (Pt (q+1)) q (bd R q (univ R (q+1)))) =
      Sop R (Pt (q+1)) q (bd R q (univ R (q+1))) - bd R q (univ R (q+1)))
    (z : singularChain R X (q+1)) :
    bd R (q+1) (Top R X (q+1) z) + Top R X q (bd R q z) = Sop R X (q+1) z - z := by
  set W : AM R (q+1) (q+1) := sdA R (q+1) - idA R (q+1) -
    ∑ i : Fin (q+2), ((-1 : R)^(i : ℕ)) • pushA R (coface q i) (tA R q) with hW
  have haW : aff R W = aff R (sdA R (q+1)) - univ R (q+1) -
      Top R (Pt (q+1)) q (bd R q (univ R (q+1))) := by
    rw [hW, map_sub, map_sub, aff_idA, aff_faces_tA]
  have hbW : bdA R W = 0 := by
    apply aff_injective R
    rw [← bd_aff, map_zero, haW, map_sub, map_sub, G_all, aff_Bq, hC, sub_self]
  have huniv : bd R (q+1) (aff R (tA R (q+1))) = aff R W := by
    have : tA R (q+1) = coneA R (baryPt (q+1)) W := rfl
    rw [this, bd_aff, bdA_coneA, hbW, map_zero, sub_zero]
  refine chain_induction R (q+1)
    (P := fun z => bd R (q+1) (Top R X (q+1) z) + Top R X q (bd R q z) =
      Sop R X (q+1) z - z) ?_ ?_ ?_ z
  · simp only [map_zero, add_zero, sub_zero]
  · intro x y hx hy
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
    abel
  · intro σ a
    have key : bd R (q+1) (Top R X (q+1) (single R σ 1)) + Top R X q (bd R q (single R σ 1)) =
        Sop R X (q+1) (single R σ 1) - single R σ 1 := by
      rw [Top_single, Sop_single, one_smul, one_smul, push_bd, huniv, haW, ← push_univ R (q+1) σ,
        push_bd, Top_natural, map_sub, map_sub]
      abel
    rw [single_eq_smul R σ a]
    simp only [map_smul]
    rw [← smul_add, key, smul_sub]

theorem homotopy : ∀ (q : ℕ) (X : Type) [TopologicalSpace X] (z : singularChain R X (q+1)),
    bd R (q+1) (Top R X (q+1) z) + Top R X q (bd R q z) = Sop R X (q+1) z - z
  | 0, X, _, z => by
    refine homotopy_of R 0 ?_ z
    rw [Top_zero, map_zero, Sop_zero, sub_self]
  | q+1, X, _, z => by
    refine homotopy_of R (q+1) ?_ z
    have h := homotopy q (Pt (q+2)) (bd R (q+1) (univ R (q+2)))
    rw [bd_bd, map_zero, add_zero] at h
    exact h

end ImplicitAtlas.Full.HA.SmallChains
end
