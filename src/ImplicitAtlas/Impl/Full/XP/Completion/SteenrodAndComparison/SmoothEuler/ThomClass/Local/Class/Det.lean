import ImplicitAtlas.Specs.Full.SA.ThomLocal
import ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.Prism
import ImplicitAtlas.Impl.Full.HA.PointHomology.Cone
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main

/-!
# The action of a linear isomorphism on the local orientation of `ℝ^r`

A linear isomorphism `L` of `ℝ^r` acts on `H_r(ℝ^r, ℝ^r ∖ 0; R)` by the sign of `det L`.
The action is invariant under paths of injective linear maps, and the transposition of two
vertices of the standard simplex acts by `-1` because of the boundary of one degenerate
simplex.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

unseal ImplicitAtlas.Full.SA.vectorOrientation

variable (R : Type) [CommRing R] (r : ℕ)

/-- The sign of a real number as a unit of `R`. -/
def sgn (d : ℝ) : R := if 0 < d then 1 else -1

theorem sgn_mul {d e : ℝ} (hd : d ≠ 0) (he : e ≠ 0) : sgn R (d * e) = sgn R d * sgn R e := by
  unfold sgn
  rcases lt_or_gt_of_ne hd with h | h <;> rcases lt_or_gt_of_ne he with h' | h'
  · rw [if_pos (mul_pos_of_neg_of_neg h h'), if_neg (not_lt.2 h.le), if_neg (not_lt.2 h'.le),
      neg_mul_neg, one_mul]
  · rw [if_neg (not_lt.2 (mul_neg_of_neg_of_pos h h').le), if_neg (not_lt.2 h.le), if_pos h',
      mul_one]
  · rw [if_neg (not_lt.2 (mul_neg_of_pos_of_neg h h').le), if_pos h, if_neg (not_lt.2 h'.le),
      one_mul]
  · rw [if_pos (mul_pos h h'), if_pos h, if_pos h', one_mul]

section Functorial
variable {V W Z : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]

theorem orientationMap_refl :
    orientationMap R r (ContinuousLinearEquiv.refl ℝ V) = 𝟙 _ := by
  unfold orientationMap
  refine (congrArg (fun m => HomologicalComplex.homologyMap m r) ?_).trans
    (HomologicalComplex.homologyMap_id _ _)
  exact pairMap_id R ({0}ᶜ : Set V) _

theorem orientationMap_trans (L : V ≃L[ℝ] W) (M : W ≃L[ℝ] Z) :
    orientationMap R r L ≫ orientationMap R r M = orientationMap R r (L.trans M) := by
  unfold orientationMap
  refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    (congrArg (fun m => HomologicalComplex.homologyMap m r) ?_)
  rw [pairMap_comp]
  rfl

theorem orientationMap_cancel (L : V ≃L[ℝ] W) (x : vectorOrientation R r V) :
    (orientationMap R r L.symm).hom ((orientationMap R r L).hom x) = x := by
  have h := orientationMap_trans R r L L.symm
  have e : L.trans L.symm = ContinuousLinearEquiv.refl ℝ V := by
    ext x
    exact L.symm_apply_apply x
  rw [e, orientationMap_refl] at h
  exact ConcreteCategory.congr_hom h x

theorem orientationMap_cancel' (L : V ≃L[ℝ] W) (x : vectorOrientation R r W) :
    (orientationMap R r L).hom ((orientationMap R r L.symm).hom x) = x :=
  orientationMap_cancel R r L.symm x

end Functorial

/-! ## The scalar by which a linear map acts -/

/-- The continuous linear equivalence given by an injective endomorphism. -/
def toEquiv (f : VFC.Rn r →L[ℝ] VFC.Rn r) (hf : Function.Injective f) :
    VFC.Rn r ≃L[ℝ] VFC.Rn r :=
  (LinearEquiv.ofInjectiveEndo (f : VFC.Rn r →ₗ[ℝ] VFC.Rn r) hf).toContinuousLinearEquiv

theorem toEquiv_apply (f : VFC.Rn r →L[ℝ] VFC.Rn r) (hf : Function.Injective f) (x : VFC.Rn r) :
    toEquiv r f hf x = f x := rfl

open Classical in
/-- The scalar by which an injective endomorphism acts on `o_{ℝ^r}`. -/
def scalar (f : VFC.Rn r →L[ℝ] VFC.Rn r) : R :=
  if h : Function.Injective f then
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (standardGenerator R r))
      (standardGenerator_bijective R r)).symm
        ((orientationMap R r (toEquiv r f h)).hom (standardGenerator R r))
  else 0

theorem scalar_generator (f : VFC.Rn r →L[ℝ] VFC.Rn r) (hf : Function.Injective f) :
    scalar R r f • standardGenerator R r =
      (orientationMap R r (toEquiv r f hf)).hom (standardGenerator R r) := by
  unfold scalar
  rw [dif_pos hf]
  exact (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (standardGenerator R r))
    (standardGenerator_bijective R r)).apply_symm_apply _

theorem act_scalar (f : VFC.Rn r →L[ℝ] VFC.Rn r) (hf : Function.Injective f)
    (x : modelOrientation R r) :
    (orientationMap R r (toEquiv r f hf)).hom x = scalar R r f • x := by
  obtain ⟨c, rfl⟩ := (standardGenerator_bijective R r).2 x
  change (orientationMap R r (toEquiv r f hf)).hom (c • standardGenerator R r) =
    scalar R r f • c • standardGenerator R r
  rw [map_smul, ← scalar_generator R r f hf, smul_comm]

theorem scalar_eq (f : VFC.Rn r →L[ℝ] VFC.Rn r) (hf : Function.Injective f) (a : R)
    (h : (orientationMap R r (toEquiv r f hf)).hom (standardGenerator R r) =
      a • standardGenerator R r) : scalar R r f = a :=
  (standardGenerator_bijective R r).1 ((scalar_generator R r f hf).trans h)

theorem scalar_id : scalar R r (ContinuousLinearMap.id ℝ _) = 1 := by
  refine scalar_eq R r _ Function.injective_id _ ?_
  have e : toEquiv r (ContinuousLinearMap.id ℝ (VFC.Rn r)) Function.injective_id =
      ContinuousLinearEquiv.refl ℝ _ := by
    ext x
    rfl
  rw [e, orientationMap_refl, one_smul]
  rfl

theorem scalar_comp (f g : VFC.Rn r →L[ℝ] VFC.Rn r) (hf : Function.Injective f)
    (hg : Function.Injective g) : scalar R r (f.comp g) = scalar R r f * scalar R r g := by
  have hfg : Function.Injective (f.comp g) := hf.comp hg
  refine scalar_eq R r _ hfg _ ?_
  have e : toEquiv r (f.comp g) hfg = (toEquiv r g hg).trans (toEquiv r f hf) := by
    ext x
    rfl
  rw [e, ← orientationMap_trans]
  change (orientationMap R r (toEquiv r f hf)).hom
    ((orientationMap R r (toEquiv r g hg)).hom (standardGenerator R r)) = _
  rw [act_scalar, act_scalar, smul_smul]

theorem scalar_path (γ : ℝ → VFC.Rn r →L[ℝ] VFC.Rn r) (hγ : Continuous γ)
    (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (γ t)) :
    scalar R r (γ 0) = scalar R r (γ 1) := by
  have h0 := hi 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hi 1 ⟨zero_le_one, le_rfl⟩
  have e : orientationMap R r (toEquiv r (γ 0) h0) = orientationMap R r (toEquiv r (γ 1) h1) := by
    unfold orientationMap
    have hH : ∀ z ∈ ({0} : Set (VFC.Rn r))ᶜ, ∀ t : unitInterval,
        γ t.1 z ∈ ({0} : Set (VFC.Rn r))ᶜ :=
      fun z hz t h => hz ((hi t.1 t.2) (h.trans (map_zero (γ t.1)).symm))
    exact ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.pairMap_homotopy R _ _ r
      ⟨fun z : VFC.Rn r × unitInterval => γ z.2.1 z.1,
        (hγ.comp (continuous_subtype_val.comp continuous_snd)).clm_apply continuous_fst⟩
      _ _ (fun _ => rfl) (fun _ => rfl) hH _ _
  refine scalar_eq R r _ h0 _ ?_
  rw [e]
  exact (scalar_generator R r _ h1).symm

/-! ## The transposition of two vertices -/

theorem zero_not_mem_facet (p : Fin (r + 1) → VFC.Rn r) (m : Fin (r + 1))
    (hp : ∀ j, ∃ l, l ≠ m ∧ p j = standardVertices r l) :
    Set.range (affE p) ⊆ ({0}ᶜ : Set (VFC.Rn r)) := by
  classical
  rintro x ⟨u, rfl⟩ h0
  choose l hl hpl using hp
  set c : Fin (r + 1) → ℝ := fun j => ((u.val j : NNReal) : ℝ) with hc
  have hc1 : ∑ j, c j = 1 := by
    have h : ∑ j : Fin (r + 1), u.val j = 1 := u.property
    rw [hc]
    simp only
    rw [← NNReal.coe_sum, h, NNReal.coe_one]
  set d : Fin (r + 1) → ℝ := fun k => ∑ j, if l j = k then c j else 0 with hd
  have hd1 : ∑ k, d k = 1 := by
    rw [hd]
    simp only
    rw [Finset.sum_comm, ← hc1]
    exact Finset.sum_congr rfl fun j _ => by simp
  have hdv : ∑ k, d k • standardVertices r k = 0 := by
    have e : ∑ k, d k • standardVertices r k = ∑ j, c j • p j := by
      simp only [hd, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by simp [hpl]
    rw [e]
    exact h0
  have hn : ((r : ℝ) + 1) ≠ 0 := by positivity
  set w : Fin (r + 1) → ℝ := fun k => d k - ((r : ℝ) + 1)⁻¹ with hw
  have hw0 : ∑ k, w k = 0 := by
    rw [hw]
    simp only
    rw [Finset.sum_sub_distrib, hd1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [mul_inv_cancel₀ hn, sub_self]
  have hwv : Finset.univ.weightedVSub (standardVertices r) w = (0 : VFC.Rn r) := by
    rw [Finset.univ.weightedVSub_eq_linear_combination hw0]
    simp only [hw, sub_smul]
    rw [Finset.sum_sub_distrib, hdv, ← Finset.smul_sum, sum_standardVertices, smul_zero, sub_zero]
  have hind := standardVertices_affineIndependent r
  rw [affineIndependent_iff_of_fintype] at hind
  have hm := hind w hw0 hwv m
  have hdm : d m = 0 := by
    rw [hd]
    exact Finset.sum_eq_zero fun j _ => if_neg (hl j)
  rw [hw] at hm
  simp only [hdm, zero_sub, neg_eq_zero, inv_eq_zero] at hm
  exact hn hm

/-- The transposition of the first two vertices of the standard simplex. -/
def swapMap (k : ℕ) : VFC.Rn (k + 1) →L[ℝ] VFC.Rn (k + 1) :=
  ContinuousLinearMap.id ℝ _ + (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).smulRight
    (standardVertices (k + 1) 0 - standardVertices (k + 1) 1)

theorem swapMap_apply (k : ℕ) (x : VFC.Rn (k + 1)) :
    swapMap k x = x + x 0 • (standardVertices (k + 1) 0 - standardVertices (k + 1) 1) := rfl

theorem vertex_zero (k : ℕ) : standardVertices (k + 1) 0 (0 : Fin (k + 1)) = -1 := by
  change (-∑ i : Fin (k + 1), EuclideanSpace.single i (1 : ℝ)) 0 = -1
  have h : (∑ i : Fin (k + 1), EuclideanSpace.single i (1 : ℝ)) (0 : Fin (k + 1)) = 1 := by
    change EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))
      (∑ i : Fin (k + 1), EuclideanSpace.single i (1 : ℝ)) = 1
    rw [map_sum]
    simp [EuclideanSpace.single_apply]
  change -((∑ i : Fin (k + 1), EuclideanSpace.single i (1 : ℝ)) (0 : Fin (k + 1))) = -1
  rw [h]

theorem vertex_succ (k : ℕ) (m : Fin (k + 1)) :
    standardVertices (k + 1) m.succ (0 : Fin (k + 1)) = if m = 0 then 1 else 0 := by
  change (EuclideanSpace.single m (1 : ℝ)) (0 : Fin (k + 1)) = _
  rw [EuclideanSpace.single_apply]
  simp only [eq_comm]

theorem swapMap_vertex (k : ℕ) (j : Fin (k + 2)) :
    swapMap k (standardVertices (k + 1) j) = standardVertices (k + 1) (Equiv.swap 0 1 j) := by
  rw [swapMap_apply]
  refine Fin.cases ?_ (fun m => ?_) j
  · rw [Equiv.swap_apply_left, vertex_zero]
    module
  · by_cases hm : m = 0
    · subst hm
      rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right]
      have h1 : standardVertices (k + 1) 1 (0 : Fin (k + 1)) = 1 := by
        rw [← Fin.succ_zero_eq_one, vertex_succ, if_pos rfl]
      rw [h1]
      module
    · have h1 : m.succ ≠ 1 := fun h => hm (Fin.succ_injective _
        (h.trans Fin.succ_zero_eq_one.symm))
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero m) h1, vertex_succ, if_neg hm,
        zero_smul, add_zero]

theorem swapMap_swapMap (k : ℕ) (x : VFC.Rn (k + 1)) : swapMap k (swapMap k x) = x := by
  have h0 : (swapMap k x) 0 = -(x 0) := by
    rw [swapMap_apply]
    have h1 : standardVertices (k + 1) 1 (0 : Fin (k + 1)) = 1 := by
      rw [← Fin.succ_zero_eq_one, vertex_succ, if_pos rfl]
    change x 0 + x 0 * (standardVertices (k + 1) 0 (0 : Fin (k + 1)) -
      standardVertices (k + 1) 1 (0 : Fin (k + 1))) = -(x 0)
    rw [vertex_zero, h1]
    ring
  rw [swapMap_apply k (swapMap k x), h0, swapMap_apply]
  module

theorem swapMap_injective (k : ℕ) : Function.Injective (swapMap k) :=
  Function.LeftInverse.injective (g := swapMap k) (swapMap_swapMap k)

theorem swap_generator (k : ℕ) :
    (orientationMap R (k + 1) (toEquiv (k + 1) (swapMap k) (swapMap_injective k))).hom
      (standardGenerator R (k + 1)) = -standardGenerator R (k + 1) := by
  set Y : Set (VFC.Rn (k + 1)) := ({0} : Set (VFC.Rn (k + 1)))ᶜ with hY
  set v := standardVertices (k + 1) with hv
  set K := singularPair R Y with hK
  set z := Classical.choose (exists_standardCycle R (k + 1)) with hz
  have hzc : (K.iCycles (k + 1)).hom z =
      ((singularPairProj R Y).f (k + 1)).hom (single R (affE v) 1) :=
    (Classical.choose_spec (exists_standardCycle R (k + 1))).1
  have hg : standardGenerator R (k + 1) = (K.homologyπ (k + 1)).hom z := rfl
  set κv : Fin (k + 3) → VFC.Rn (k + 1) := Fin.cons (v 1) v with hκ
  have hdeg : ∀ m : Fin (k + 2), m ≠ 1 →
      single R (affE (fun j => κv (m.succ.succAbove j))) (1 : R) ∈ InSet R Y (k + 1) := by
    intro m hm
    refine single_mem R _ (zero_not_mem_facet (k + 1) _ m fun j => ?_) _
    have hne : m.succ.succAbove j ≠ m.succ := Fin.succAbove_ne _ _
    revert hne
    generalize m.succ.succAbove j = n
    refine Fin.cases (motive := fun n => n ≠ m.succ →
      ∃ l, l ≠ m ∧ κv n = standardVertices (k + 1) l) ?_ (fun l => ?_) n
    · exact fun _ => ⟨1, Ne.symm hm, rfl⟩
    · exact fun h => ⟨l, fun e => h (by rw [e]), rfl⟩
  have h0 : (fun j => κv ((0 : Fin (k + 3)).succAbove j)) = v := by
    funext j
    rw [Fin.succAbove_zero]
    rfl
  have h2 : (fun j => κv (((0 : Fin (k + 1)).succ.succ).succAbove j)) =
      fun j => v (Equiv.swap 0 1 j) := by
    funext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · rw [Fin.succ_succAbove_zero, Equiv.swap_apply_left]
      rfl
    · rw [Fin.succ_succAbove_succ]
      refine Fin.cases ?_ (fun j'' => ?_) j'
      · rw [Fin.succ_succAbove_zero]
        show κv (Fin.succ 0) = v (Equiv.swap 0 1 (1 : Fin (k + 2)))
        rw [Equiv.swap_apply_right]
        rfl
      · have h1 : j''.succ.succ ≠ (1 : Fin (k + 2)) := fun h =>
          Fin.succ_ne_zero j'' (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
        rw [Fin.succ_succAbove_succ, Fin.succAbove_zero,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1]
        rfl
  have hbd : bd R (k + 1) (single R (affE κv) 1) -
      (single R (affE (fun j => v (Equiv.swap 0 1 j))) 1 + single R (affE v) 1) ∈
      InSet R Y (k + 1) := by
    rw [bd_single, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [affE_comp_coface]
    rw [h0, Fin.val_zero, pow_zero, one_smul]
    have e1 : ((-1 : R) ^ ((0 : Fin (k + 1)).succ.succ : ℕ)) = 1 := by
      simp
    rw [h2, e1, one_smul]
    set t1 := ((-1 : R) ^ ((0 : Fin (k + 2)).succ : ℕ)) •
      single R (affE (fun j => κv (((0 : Fin (k + 2)).succ).succAbove j))) (1 : R) with ht1
    set t3 := ∑ i : Fin k, ((-1 : R) ^ (i.succ.succ.succ : ℕ)) •
      single R (affE (fun j => κv ((i.succ.succ.succ).succAbove j))) (1 : R) with ht3
    have e2 : single R (affE v) (1 : R) +
        (t1 + (single R (affE (fun j => v (Equiv.swap 0 1 j))) 1 + t3)) -
        (single R (affE (fun j => v (Equiv.swap 0 1 j))) 1 + single R (affE v) 1) = t1 + t3 := by
      abel
    rw [e2]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hdeg 0 zero_ne_one))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hdeg i.succ.succ fun h => ?_))
    exact Fin.succ_ne_zero i (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
  set φ := pairMap R Y Y ⟨swapMap k, (swapMap k).continuous⟩
    (fun x hx h => hx ((swapMap_injective k) (h.trans (map_zero (swapMap k)).symm))) with hφ
  have hact : (orientationMap R (k + 1) (toEquiv (k + 1) (swapMap k) (swapMap_injective k))).hom
      (standardGenerator R (k + 1)) =
      (K.homologyπ (k + 1)).hom ((HomologicalComplex.cyclesMap φ (k + 1)).hom z) := by
    rw [hg]
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality φ (k + 1)) z
  have hpush : (φ.f (k + 1)).hom (((singularPairProj R Y).f (k + 1)).hom (single R (affE v) 1)) =
      ((singularPairProj R Y).f (k + 1)).hom
        (single R (affE (fun j => v (Equiv.swap 0 1 j))) 1) := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (pairMap_proj R Y Y ⟨swapMap k, (swapMap k).continuous⟩
        (fun x hx h => hx ((swapMap_injective k) (h.trans (map_zero (swapMap k)).symm))))
      (k + 1)) (single R (affE v) 1)
    refine h.trans (congrArg (((singularPairProj R Y).f (k + 1)).hom) ?_)
    change push R (k + 1) ⟨swapMap k, (swapMap k).continuous⟩ (single R (affE v) 1) = _
    rw [push_single]
    congr 1
    refine ContinuousMap.ext fun u => ?_
    change swapMap k (affE v u) = affE (fun j => v (Equiv.swap 0 1 j)) u
    rw [affE_apply, affE_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hv, swapMap_vertex]
  have hsum : (HomologicalComplex.cyclesMap φ (k + 1)).hom z + z =
      (K.toCycles (k + 2) (k + 1)).hom
        (((singularPairProj R Y).f (k + 2)).hom (single R (affE κv) 1)) := by
    apply (ModuleCat.mono_iff_injective (K.iCycles (k + 1))).1 inferInstance
    have a : (K.iCycles (k + 1)).hom ((HomologicalComplex.cyclesMap φ (k + 1)).hom z) =
        (φ.f (k + 1)).hom ((K.iCycles (k + 1)).hom z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ (k + 1)) z
    have b : (K.iCycles (k + 1)).hom ((K.toCycles (k + 2) (k + 1)).hom
          (((singularPairProj R Y).f (k + 2)).hom (single R (affE κv) 1))) =
        (K.d (k + 2) (k + 1)).hom
          (((singularPairProj R Y).f (k + 2)).hom (single R (affE κv) 1)) :=
      ConcreteCategory.congr_hom (K.toCycles_i (k + 2) (k + 1)) _
    have c : (K.d (k + 2) (k + 1)).hom
          (((singularPairProj R Y).f (k + 2)).hom (single R (affE κv) 1)) =
        ((singularPairProj R Y).f (k + 1)).hom (bd R (k + 1) (single R (affE κv) 1)) :=
      ConcreteCategory.congr_hom ((singularPairProj R Y).comm (k + 2) (k + 1)) _
    rw [map_add, a, b, c, hzc, hpush, ← map_add]
    refine (sub_eq_zero.1 ?_).symm
    rw [← map_sub]
    exact (proj_eq_zero_iff R Y (k + 1) _).2 hbd
  have hz0 : (K.homologyπ (k + 1)).hom ((HomologicalComplex.cyclesMap φ (k + 1)).hom z + z) = 0 := by
    rw [hsum]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (k + 2) (k + 1)) _
  rw [map_add, ← hact, ← hg] at hz0
  exact eq_neg_of_add_eq_zero_left hz0

theorem scalar_swap (k : ℕ) : scalar R (k + 1) (swapMap k) = -1 :=
  scalar_eq R (k + 1) _ (swapMap_injective k) _ (by rw [neg_one_smul]; exact swap_generator R k)

/-! ## Matrices -/

/-- The endomorphism of `ℝ^r` given by a matrix. -/
def matMap (M : Matrix (Fin r) (Fin r) ℝ) : VFC.Rn r →L[ℝ] VFC.Rn r :=
  Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) M

theorem matMap_apply (M : Matrix (Fin r) (Fin r) ℝ) (x : VFC.Rn r) (i : Fin r) :
    matMap r M x i = ∑ j, M i j * x j := rfl

theorem matMap_mul (A B : Matrix (Fin r) (Fin r) ℝ) :
    matMap r (A * B) = (matMap r A).comp (matMap r B) := by
  unfold matMap
  rw [map_mul]
  rfl

theorem matMap_one : matMap r 1 = ContinuousLinearMap.id ℝ _ := by
  unfold matMap
  rw [map_one]
  rfl

theorem matMap_injective (M : Matrix (Fin r) (Fin r) ℝ) (h : M.det ≠ 0) :
    Function.Injective (matMap r M) := by
  refine Function.LeftInverse.injective (g := matMap r M⁻¹) fun x => ?_
  have e := congrArg (fun f => f x) (matMap_mul r M⁻¹ M)
  rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 h), matMap_one] at e
  exact e.symm

theorem continuous_matMap : Continuous (matMap r) := by
  let Φ : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] (VFC.Rn r →L[ℝ] VFC.Rn r) :=
    { toFun := matMap r
      map_add' := fun A B => by
        unfold matMap
        rw [map_add]
      map_smul' := fun c A =>
        map_smul (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)) c A }
  exact Φ.continuous_of_finiteDimensional

theorem scalar_diag_pos (a : Fin r) (c : ℝ) (hc : 0 < c) :
    scalar R r (matMap r (Matrix.diagonal (Function.update 1 a c))) = 1 := by
  set γ : ℝ → VFC.Rn r →L[ℝ] VFC.Rn r :=
    fun t => matMap r (Matrix.diagonal (Function.update 1 a ((1 - t) * c + t))) with hγ
  have hcont : Continuous γ := by
    refine (continuous_matMap r).comp ?_
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    by_cases h : i = a
    · subst h
      simp only [Function.update_same]
      fun_prop
    · simp only [Function.update_of_ne h]
      exact continuous_const
  have hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (γ t) := by
    intro t ht
    refine matMap_injective r _ ?_
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    by_cases h : i = a
    · subst h
      rw [Function.update_same]
      refine ne_of_gt ?_
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hc
      · have := mul_nonneg (sub_nonneg.2 ht.2) hc.le
        linarith
    · rw [Function.update_of_ne h]
      exact one_ne_zero
  have h := scalar_path R r γ hcont hi
  have e0 : γ 0 = matMap r (Matrix.diagonal (Function.update 1 a c)) := by
    simp [hγ]
  have e1 : γ 1 = ContinuousLinearMap.id ℝ _ := by
    have : Function.update (1 : Fin r → ℝ) a ((1 - 1) * c + 1) = 1 := by
      rw [sub_self, zero_mul, zero_add]
      exact Function.update_eq_self a (1 : Fin r → ℝ)
    simp only [hγ]
    rw [this, show Matrix.diagonal (1 : Fin r → ℝ) = 1 from Matrix.diagonal_one, matMap_one]
  rw [e0, e1, scalar_id] at h
  exact h

theorem scalar_diag_neg (a : Fin r) (c : ℝ) (hc : c < 0) :
    scalar R r (matMap r (Matrix.diagonal (Function.update 1 a c))) =
      scalar R r (matMap r (Matrix.diagonal (Function.update 1 a (-1)))) := by
  set γ : ℝ → VFC.Rn r →L[ℝ] VFC.Rn r :=
    fun t => matMap r (Matrix.diagonal (Function.update 1 a ((1 - t) * c - t))) with hγ
  have hcont : Continuous γ := by
    refine (continuous_matMap r).comp ?_
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    by_cases h : i = a
    · subst h
      simp only [Function.update_same]
      fun_prop
    · simp only [Function.update_of_ne h]
      exact continuous_const
  have hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (γ t) := by
    intro t ht
    refine matMap_injective r _ ?_
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    by_cases h : i = a
    · subst h
      rw [Function.update_same]
      refine ne_of_lt ?_
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hc
      · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) hc.le
        linarith
    · rw [Function.update_of_ne h]
      exact one_ne_zero
  have h := scalar_path R r γ hcont hi
  have e0 : γ 0 = matMap r (Matrix.diagonal (Function.update 1 a c)) := by
    simp [hγ]
  have e1 : γ 1 = matMap r (Matrix.diagonal (Function.update 1 a (-1))) := by
    simp [hγ]
  rwa [e0, e1] at h

/-- The permutation of coordinates. -/
def coordPerm (σ : Equiv.Perm (Fin r)) : VFC.Rn r →L[ℝ] VFC.Rn r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (Fin r → ℝ)).symm fun j => x (σ j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem coordPerm_apply (σ : Equiv.Perm (Fin r)) (x : VFC.Rn r) (j : Fin r) :
    coordPerm r σ x j = x (σ j) := rfl

theorem matMap_diag_apply (D : Fin r → ℝ) (x : VFC.Rn r) (i : Fin r) :
    matMap r (Matrix.diagonal D) x i = D i * x i := by
  rw [matMap_apply, Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne _ hj.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem scalar_refl (a : Fin r) :
    scalar R r (matMap r (Matrix.diagonal (Function.update 1 a (-1)))) = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by have := a.isLt; omega⟩
  set F : Fin (k + 1) → VFC.Rn (k + 1) →L[ℝ] VFC.Rn (k + 1) :=
    fun a => matMap (k + 1) (Matrix.diagonal (Function.update 1 a (-1))) with hF
  have hFi : ∀ a, Function.Injective (F a) := by
    intro a
    refine matMap_injective (k + 1) _ ?_
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    by_cases h : i = a
    · subst h
      rw [Function.update_same]
      norm_num
    · rw [Function.update_of_ne h]
      exact one_ne_zero
  have hFap : ∀ a (x : VFC.Rn (k + 1)) i, F a x i = if i = a then -(x i) else x i := by
    intro a x i
    rw [hF]
    rw [matMap_diag_apply]
    by_cases h : i = a
    · rw [if_pos h, h, Function.update_same, neg_one_mul]
    · rw [if_neg h, Function.update_of_ne h, Pi.one_apply, one_mul]
  have h0 : scalar R (k + 1) (F 0) = -1 := by
    set u : VFC.Rn (k + 1) :=
      (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (fun j => if j = 0 then 0 else 1) with hu
    set U : ℝ → VFC.Rn (k + 1) →L[ℝ] VFC.Rn (k + 1) := fun t =>
      ContinuousLinearMap.id ℝ _ +
        t • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).smulRight u with hU
    have hUap : ∀ t (x : VFC.Rn (k + 1)) i, U t x i = x i + t * (x 0 * if i = 0 then 0 else 1) :=
      fun t x i => rfl
    have hUc : Continuous U := by
      refine continuous_const.add (continuous_id.smul continuous_const)
    have hUi : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (U t) := by
      intro t _
      refine (injective_iff_map_eq_zero (U t)).2 fun x hx => ?_
      have e : ∀ i, x i + t * (x 0 * if i = 0 then 0 else 1) = 0 := fun i => by
        rw [← hUap, hx]
        rfl
      have e0 : x 0 = 0 := by simpa using e 0
      refine PiLp.ext fun i => ?_
      have := e i
      rw [e0, zero_mul, mul_zero, add_zero] at this
      exact this
    have hU1 : scalar R (k + 1) (U 1) = 1 := by
      have h := scalar_path R (k + 1) U hUc hUi
      have e : U 0 = ContinuousLinearMap.id ℝ _ := by
        refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
        change x i + 0 * (x 0 * if i = 0 then 0 else 1) = x i
        rw [zero_mul, add_zero]
      rw [e, scalar_id] at h
      exact h.symm
    have hS : swapMap k = (U 1).comp (F 0) := by
      refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
      change _ = U 1 (F 0 x) i
      rw [hUap, hFap, hFap, if_pos rfl, one_mul]
      have h1 : standardVertices (k + 1) 1 = EuclideanSpace.single (0 : Fin (k + 1)) 1 := by
        rw [← Fin.succ_zero_eq_one]
        rfl
      have h2 : standardVertices (k + 1) 0 i = -1 := by
        change -((∑ j : Fin (k + 1), EuclideanSpace.single j (1 : ℝ)) i) = -1
        have h : (∑ j : Fin (k + 1), EuclideanSpace.single j (1 : ℝ)) i = 1 := by
          change EuclideanSpace.proj (𝕜 := ℝ) i
            (∑ j : Fin (k + 1), EuclideanSpace.single j (1 : ℝ)) = 1
          rw [map_sum]
          simp [EuclideanSpace.single_apply]
        rw [h]
      change x i + x 0 * (standardVertices (k + 1) 0 i - standardVertices (k + 1) 1 i) = _
      rw [h1, h2, EuclideanSpace.single_apply]
      by_cases h : i = 0
      · subst h
        rw [if_pos rfl, if_pos rfl, if_pos rfl]
        ring
      · rw [if_neg h, if_neg h, if_neg h]
        ring
    have h := scalar_swap R k
    rw [hS, scalar_comp R (k + 1) _ _ (hUi 1 ⟨zero_le_one, le_rfl⟩) (hFi 0), hU1, one_mul] at h
    exact h
  have hP : Function.Injective (coordPerm (k + 1) (Equiv.swap a 0)) := by
    intro x y h
    refine PiLp.ext fun j => ?_
    have := congrArg (fun z : VFC.Rn (k + 1) => z (Equiv.swap a 0 j)) h
    change x (Equiv.swap a 0 (Equiv.swap a 0 j)) = y (Equiv.swap a 0 (Equiv.swap a 0 j)) at this
    rwa [Equiv.swap_apply_self] at this
  have hPP : (coordPerm (k + 1) (Equiv.swap a 0)).comp (coordPerm (k + 1) (Equiv.swap a 0)) =
      ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun j => ?_
    change x (Equiv.swap a 0 (Equiv.swap a 0 j)) = x j
    rw [Equiv.swap_apply_self]
  have hconj : F a = (coordPerm (k + 1) (Equiv.swap a 0)).comp
      ((F 0).comp (coordPerm (k + 1) (Equiv.swap a 0))) := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun j => ?_
    change F a x j = F 0 (coordPerm (k + 1) (Equiv.swap a 0) x) (Equiv.swap a 0 j)
    rw [hFap, hFap, coordPerm_apply, Equiv.swap_apply_self]
    have h : (Equiv.swap a 0 j = 0) ↔ j = a := by
      rw [Equiv.apply_eq_iff_eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
    simp only [h]
  change scalar R (k + 1) (F a) = -1
  rw [hconj, scalar_comp R (k + 1) (coordPerm (k + 1) (Equiv.swap a 0)) _ hP
      (by rw [ContinuousLinearMap.coe_comp']; exact (hFi 0).comp hP),
    scalar_comp R (k + 1) _ _ (hFi 0) hP, h0, mul_left_comm, ← scalar_comp R (k + 1) _ _ hP hP,
    hPP, scalar_id, mul_one]

theorem scalar_diagonal (D : Fin r → ℝ) (hD : ∀ i, D i ≠ 0) :
    scalar R r (matMap r (Matrix.diagonal D)) = sgn R (∏ i, D i) := by
  classical
  have key : ∀ s : Finset (Fin r),
      scalar R r (matMap r (Matrix.diagonal fun j => if j ∈ s then D j else 1)) =
        sgn R (∏ i ∈ s, D i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (Matrix.diagonal fun j : Fin r => if j ∈ (∅ : Finset (Fin r)) then D j else 1) =
          1 := by
        simp
      rw [e, matMap_one, scalar_id, Finset.prod_empty, sgn, if_pos one_pos]
    | @insert a s ha ih =>
      have e : (Matrix.diagonal fun j => if j ∈ insert a s then D j else 1) =
          Matrix.diagonal (Function.update 1 a (D a)) *
            Matrix.diagonal (fun j => if j ∈ s then D j else 1) := by
        rw [Matrix.diagonal_mul_diagonal]
        refine congrArg Matrix.diagonal (funext fun j => ?_)
        by_cases h : j = a
        · subst h
          rw [if_pos (Finset.mem_insert_self _ _), Function.update_same, if_neg ha, mul_one]
        · rw [Function.update_of_ne h, Pi.one_apply, one_mul]
          exact if_congr (by rw [Finset.mem_insert, or_iff_right h]) rfl rfl
      have h1 : Function.Injective (matMap r (Matrix.diagonal (Function.update 1 a (D a)))) := by
        refine matMap_injective r _ ?_
        rw [Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
        by_cases h : i = a
        · subst h
          rw [Function.update_same]
          exact hD _
        · rw [Function.update_of_ne h]
          exact one_ne_zero
      have h2 : Function.Injective
          (matMap r (Matrix.diagonal fun j => if j ∈ s then D j else 1)) := by
        refine matMap_injective r _ ?_
        rw [Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
        split
        · exact hD _
        · exact one_ne_zero
      rw [e, matMap_mul, scalar_comp R r _ _ h1 h2, ih, Finset.prod_insert ha,
        sgn_mul R (hD a) (Finset.prod_ne_zero_iff.2 fun i _ => hD i)]
      congr 1
      rcases lt_or_gt_of_ne (hD a) with h | h
      · rw [scalar_diag_neg R r a _ h, scalar_refl, sgn, if_neg (not_lt.2 h.le)]
      · rw [scalar_diag_pos R r a _ h, sgn, if_pos h]
  have h := key Finset.univ
  simpa using h

theorem scalar_transvection (t : Matrix.TransvectionStruct (Fin r) ℝ) :
    scalar R r (matMap r t.toMatrix) = 1 := by
  set γ : ℝ → VFC.Rn r →L[ℝ] VFC.Rn r :=
    fun s => matMap r (Matrix.transvection t.i t.j (s * t.c)) with hγ
  have hcont : Continuous γ := by
    refine (continuous_matMap r).comp ?_
    have e : (fun s : ℝ => Matrix.transvection t.i t.j (s * t.c)) =
        fun s : ℝ => 1 + s • Matrix.stdBasisMatrix t.i t.j t.c := by
      funext s
      rw [Matrix.transvection, Matrix.smul_stdBasisMatrix, smul_eq_mul]
    rw [e]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hi : ∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (γ s) := by
    intro s _
    refine matMap_injective r _ ?_
    rw [Matrix.det_transvection_of_ne _ _ t.hij]
    exact one_ne_zero
  have h := scalar_path R r γ hcont hi
  have e0 : γ 0 = ContinuousLinearMap.id ℝ _ := by
    simp only [hγ]
    rw [zero_mul, Matrix.transvection_zero, matMap_one]
  have e1 : γ 1 = matMap r t.toMatrix := by
    simp only [hγ]
    rw [one_mul]
    rfl
  rw [e0, e1, scalar_id] at h
  exact h.symm

theorem scalar_matMap (M : Matrix (Fin r) (Fin r) ℝ) (hM : M.det ≠ 0) :
    scalar R r (matMap r M) = sgn R M.det := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => scalar R r (matMap r M) = sgn R M.det) M hM (fun D hD => ?_) (fun t => ?_)
    (fun A B hA hB iA iB => ?_)
  · show scalar R r (matMap r (Matrix.diagonal D)) = sgn R (Matrix.diagonal D).det
    rw [Matrix.det_diagonal] at hD ⊢
    exact scalar_diagonal R r D fun i => Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ _)
  · show scalar R r (matMap r t.toMatrix) = sgn R t.toMatrix.det
    rw [scalar_transvection, t.det, sgn, if_pos one_pos]
  · show scalar R r (matMap r (A * B)) = sgn R (A * B).det
    rw [matMap_mul, scalar_comp R r _ _ (matMap_injective r A hA) (matMap_injective r B hB),
      iA, iB, Matrix.det_mul, sgn_mul R hA hB]

/-- A linear isomorphism of `ℝ^r` acts on `o_{ℝ^r}` by the sign of its determinant. -/
theorem orientationMap_det (L : VFC.Rn r ≃L[ℝ] VFC.Rn r) (x : modelOrientation R r) :
    (orientationMap R r L).hom x =
      sgn R (LinearMap.det (L : VFC.Rn r →ₗ[ℝ] VFC.Rn r)) • x := by
  set f : VFC.Rn r →L[ℝ] VFC.Rn r := (L : VFC.Rn r →L[ℝ] VFC.Rn r) with hf
  set M : Matrix (Fin r) (Fin r) ℝ := (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).symm f with hM
  have hfM : matMap r M = f := (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).apply_symm_apply f
  have hdet : LinearMap.det (L : VFC.Rn r →ₗ[ℝ] VFC.Rn r) = M.det := by
    have e : (L : VFC.Rn r →ₗ[ℝ] VFC.Rn r) = Matrix.toEuclideanLin M := by
      refine LinearMap.ext fun x => ?_
      change f x = _
      rw [← hfM]
      rfl
    rw [e, Matrix.toEuclideanLin_eq_toLin, LinearMap.det_toLin]
  have hM0 : M.det ≠ 0 := by
    rw [← hdet]
    exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hinj : Function.Injective f := L.injective
  have e : toEquiv r f hinj = L := by
    ext x
    rfl
  have h := act_scalar R r f hinj x
  rw [e] at h
  rw [h, ← hfM, scalar_matMap R r M hM0, hfM]
  exact congrArg (fun d : ℝ => sgn R d • x) hdet.symm

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class
end
