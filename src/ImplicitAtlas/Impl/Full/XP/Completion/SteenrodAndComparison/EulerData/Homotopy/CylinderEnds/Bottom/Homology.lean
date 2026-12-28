import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic
import ImplicitAtlas.Impl.Full.HA.StandardShuffleRegression
import ImplicitAtlas.Specs.Full.HA.LocalHomologyProduct

/-!
# The product of a relative chain with the interval

`prism R p a = (-1)^p (a × γ)`, `γ` the identity `1`-simplex of `[0,1]`, as an absolute chain.
It computes the relative shuffle product of `a` and `γ` for every pair of subsets, its boundary is
`(-1)^p (a × 1 - a × 0)` up to chains over the support of `∂a`, and at an interior point of the
interval its local class is the cross product of the class of `a` with the class of `γ`.
-/

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.StandardShuffleRegression
open scoped TensorProduct
noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Shuffles of absolute chains -/

/-- The signed lattice path product of absolute chains computes the relative product. -/
theorem pr_shuffle (A : Set X) (B : Set Y) (p q : ℕ) (a : singularChain R X p)
    (b : singularChain R Y q) :
    pr R (relativeShuffleSet A B) (p+q) ((-1 : R)^(p*q) • shuffleChain R p q a b) =
      relativeShuffle R A B p q (pr R A p a) (pr R B q b) := by
  refine chain_induction R p (P := fun a => ∀ b : singularChain R Y q,
    pr R (relativeShuffleSet A B) (p+q) ((-1 : R)^(p*q) • shuffleChain R p q a b) =
      relativeShuffle R A B p q (pr R A p a) (pr R B q b)) ?_ ?_ ?_ a b
  · intro b
    simp only [map_zero, LinearMap.zero_apply, smul_zero]
  · intro x y hx hy b
    simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]
  · intro σ r b
    refine chain_induction R q (P := fun b =>
      pr R (relativeShuffleSet A B) (p+q) ((-1 : R)^(p*q) • shuffleChain R p q (single R σ r) b) =
        relativeShuffle R A B p q (pr R A p (single R σ r)) (pr R B q b)) ?_ ?_ ?_ b
    · simp only [map_zero, smul_zero]
    · intro x y hx hy
      simp only [map_add, smul_add, hx, hy]
    · intro τ s
      have e := relativeShuffle_apply_single R A B p q σ τ r s
      have h1 : shuffleChain R p q (single R σ r) (single R τ s) =
          ∑ π : LatticePath p q,
            Finsupp.single (shuffleSimplex π σ τ) (r * s * (-1) ^ π.invCount) :=
        shuffleChain_apply_single R p q σ τ r s
      rw [h1, Finset.smul_sum]
      refine (map_sum (pr R (relativeShuffleSet A B) (p+q)) _ _).trans (Eq.trans ?_ e.symm)
      refine Finset.sum_congr rfl fun π _ => ?_
      refine congrArg (pr R (relativeShuffleSet A B) (p+q)) ?_
      rw [Finsupp.smul_single, smul_eq_mul, pow_add]
      congr 1
      ring

/-! ### The interval -/

private theorem intervalMap_le (u : Pt 1) : ((u.val (1 : Fin 2) : NNReal) : ℝ) ≤ 1 := by
  have h : ((u.val (0 : Fin 2) : NNReal) : ℝ) + ((u.val (1 : Fin 2) : NNReal) : ℝ) = 1 := by
    have h' : ∑ k : Fin 2, u.val k = 1 := u.2
    rw [Fin.sum_univ_two] at h'
    exact_mod_cast h'
  exact (le_add_of_nonneg_left (NNReal.coe_nonneg _)).trans (by rw [h])

/-- The identity parametrisation of the unit interval. -/
def intervalMap : C(Pt 1, unitInterval) :=
  ⟨fun u => ⟨((u.val (1 : Fin 2) : NNReal) : ℝ), NNReal.coe_nonneg _, intervalMap_le u⟩,
    Continuous.subtype_mk (NNReal.continuous_coe.comp
      ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)) _⟩

/-- The `1`-chain of the interval. -/
def gamma : singularChain R unitInterval 1 := single R intervalMap 1

private def constPt (t : unitInterval) : C(Pt 0, unitInterval) := ContinuousMap.const _ t

private theorem face (i : Fin 2) : intervalMap.comp (coface 0 i) =
    constPt (if i = 0 then 1 else 0) := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  have h := face_point i p
  show (((coface 0 i p).val (1 : Fin 2) : NNReal) : ℝ) = ((if i = 0 then 1 else 0 : unitInterval) : ℝ)
  have h' : coface 0 i p = vtx 1 (i.succAbove 0) := h
  rw [h']
  fin_cases i
  · have e : ((0 : Fin 2).succAbove 0 : Fin 2) = 1 := by decide
    show (((vtx 1 ((0 : Fin 2).succAbove 0)).val (1 : Fin 2) : NNReal) : ℝ) = _
    rw [e]
    simp [vtx]
  · have e : ((1 : Fin 2).succAbove 0 : Fin 2) = 0 := by decide
    show (((vtx 1 ((1 : Fin 2).succAbove 0)).val (1 : Fin 2) : NNReal) : ℝ) = _
    rw [e]
    simp [vtx]

theorem bd_gamma : bd R 0 (gamma R) =
    single R (constPt 1) 1 - single R (constPt 0) 1 := by
  unfold gamma
  rw [bd_single, Fin.sum_univ_two, face, face]
  simp [sub_eq_add_neg]

/-! ### Shuffles with a point -/

private theorem rank {p q : ℕ} (π : LatticePath p q) (k : Fin (p + q + 1)) :
    (π.pos k).1.val + (π.pos k).2.val = k.val := by
  induction k using Fin.induction with
  | zero => simp [π.start]
  | succ k ih =>
    rw [Fin.val_succ]
    change _ + _ = k.val at ih
    rcases π.step k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega

private def horizontal (n : ℕ) : LatticePath n 0 where
  pos k := (k, 0)
  start := rfl
  stop := rfl
  step _ := Or.inl ⟨rfl, rfl⟩

private theorem path_ext {p q : ℕ} {π ρ : LatticePath p q} (h : ∀ k, π.pos k = ρ.pos k) :
    π = ρ := by
  cases π
  cases ρ
  congr
  exact funext h

private instance uniqueH (n : ℕ) : Unique (LatticePath n 0) where
  default := horizontal n
  uniq π := by
    apply path_ext
    intro k
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show (π.pos k).1.val = k.val
      have h := rank π k
      have h' := (π.pos k).2.isLt
      omega
    · show (π.pos k).2.val = 0
      have h' := (π.pos k).2.isLt
      omega

/-- The insertion `x ↦ (x, t)`. -/
def ins (t : unitInterval) : C(X, X × unitInterval) :=
  ⟨fun x => (x, t), continuous_prod_mk.mpr ⟨continuous_id, continuous_const⟩⟩

private theorem point0 (x : Pt 0) : x = vtx 0 0 := by
  apply Subtype.ext
  funext (i : Fin 1)
  have h : (∑ j : Fin 1, x.val j) = 1 := x.2
  rw [Fin.sum_univ_one] at h
  rw [Subsingleton.elim i 0, h]
  simp [vtx]

private theorem shuffle_point (n : ℕ) (σ : C(Pt n, X)) (t : unitInterval) :
    shuffleSimplex (horizontal n) σ (constPt t) = (ins t).comp σ := by
  refine ContinuousMap.ext fun u => Prod.ext (congrArg σ (Subtype.ext (funext fun i => ?_))) rfl
  show (∑ k : Fin (n+1), u.val k * (if k = i then 1 else 0)) = u.val i
  simp

theorem shuffleChain_point (n : ℕ) (t : unitInterval) (a : singularChain R X n) :
    shuffleChain R n 0 a (single R (constPt t) 1) = push R n (ins t) a := by
  refine chain_induction R n (P := fun a => shuffleChain R n 0 a (single R (constPt t) 1) =
    push R n (ins t) a) ?_ ?_ ?_ a
  · simp only [map_zero, LinearMap.zero_apply]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, hx, hy]
  · intro σ r
    have h1 : shuffleChain R n 0 (single R σ r) (single R (constPt t) 1) =
        ∑ π : LatticePath n 0,
          Finsupp.single (shuffleSimplex π σ (constPt t)) (r * 1 * (-1) ^ π.invCount) :=
      shuffleChain_apply_single R n 0 σ (constPt t) r 1
    rw [h1, Fintype.sum_unique, push_single]
    have e : (default : LatticePath n 0) = horizontal n := rfl
    have inv : (horizontal n).invCount = 0 := by simp [LatticePath.invCount, horizontal]
    rw [e, inv, pow_zero, mul_one, mul_one, shuffle_point]
    rfl

/-! ### The prism -/

/-- `(-1)^p (a × γ)`. -/
def prism (p : ℕ) (a : singularChain R X p) : singularChain R (X × unitInterval) (p+1) :=
  (-1 : R)^(p*1) • shuffleChain R p 1 a (gamma R)

theorem pr_prism (A : Set X) (B : Set unitInterval) (p : ℕ) (a : singularChain R X p) :
    pr R (relativeShuffleSet A B) (p+1) (prism R p a) =
      relativeShuffle R A B p 1 (pr R A p a) (pr R B 1 (gamma R)) :=
  pr_shuffle R A B p 1 a (gamma R)

/-- The boundary of the prism, up to chains over the support of `∂a`. -/
theorem bd_prism (C : Set X) (p : ℕ) (a : singularChain R X p) (ha : Rel R C p a) :
    bd R p (prism R p a) - (-1 : R)^p • (push R p (ins 1) a - push R p (ins 0) a) ∈
      supp R (relativeShuffleSet C (∅ : Set unitInterval)) p := by
  rw [← pr_eq_zero, map_sub, sub_eq_zero]
  have l : RelativeShuffleLeibniz R := HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R
  have hd : pr R (relativeShuffleSet C (∅ : Set unitInterval)) p (bd R p (prism R p a)) =
      (singularPair R (relativeShuffleSet C (∅ : Set unitInterval))).d (p+1) p
        (relativeShuffle R C ∅ p 1 (pr R C p a) (pr R ∅ 1 (gamma R))) := by
    rw [← pr_prism]
    exact (proj_d R _ p _).symm
  have hγ : (singularPair R (∅ : Set unitInterval)).d 1 0 (pr R ∅ 1 (gamma R)) =
      pr R ∅ 0 (single R (constPt 1) 1) - pr R ∅ 0 (single R (constPt 0) 1) := by
    rw [← map_sub, ← bd_gamma]
    exact proj_d R _ 0 _
  have hpt : ∀ t : unitInterval, relativeShuffle R C (∅ : Set unitInterval) p 0 (pr R C p a)
      (pr R ∅ 0 (single R (constPt t) 1)) =
      pr R (relativeShuffleSet C (∅ : Set unitInterval)) p (push R p (ins t) a) := by
    intro t
    refine (pr_shuffle R C ∅ p 0 a (single R (constPt t) 1)).symm.trans ?_
    rw [Nat.mul_zero, pow_zero, one_smul, shuffleChain_point]
    rfl
  rw [hd, map_smul, map_sub, ← hpt, ← hpt]
  have hcyc : ∀ m, (singularPair R C).d p m (pr R C p a) = 0 := by
    intro m
    by_cases h : (ComplexShape.down ℕ).Rel p m
    · have hm : (ComplexShape.down ℕ).next p = m := (ComplexShape.down ℕ).next_eq' h
      subst hm
      exact ha
    · rw [(singularPair R C).shape _ _ h]
      rfl
  have hγ' : ((singularPair R (∅ : Set unitInterval)).d (0+1) 0).hom' (pr R ∅ 1 (gamma R)) =
      pr R ∅ 0 (single R (constPt 1) 1) - pr R ∅ 0 (single R (constPt 0) 1) := hγ
  cases p with
  | zero =>
    have h := (l C (∅ : Set unitInterval)).2.1 0 (pr R C 0 a) (pr R ∅ 1 (gamma R))
    rw [hγ', map_sub] at h
    refine (show _ = _ from h).trans ?_
    rw [pow_zero, one_smul]
  | succ p =>
    have h := (l C (∅ : Set unitInterval)).1 p 0 (pr R C (p+1) a) (pr R ∅ 1 (gamma R))
    have h0 : ((singularPair R C).d (p+1) p).hom' (pr R C (p+1) a) = 0 := hcyc p
    rw [h0, hγ'] at h
    simp only [map_zero, LinearMap.zero_apply, zero_add, map_sub] at h
    exact h

/-! ### Classes of pushforwards -/

theorem cl_push {A : Set X} {B : Set Y} (f : C(X,Y)) (hf : Set.MapsTo f A B) (k : ℕ)
    (c : singularChain R X k) (h : Rel R A k c) :
    Rel R B k (push R k f c) ∧
      cl R B k (push R k f c) =
        HomologicalComplex.homologyMap (pairMap R A B f hf) k (cl R A k c) := by
  have e := pairMap_pr R A B f hf k c
  have h' : Rel R B k (push R k f c) := by
    unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
    rw [← e]
    refine (congrArg (fun g => g (pr R A k c))
      ((pairMap R A B f hf).comm k ((ComplexShape.down ℕ).next k))).trans ?_
    show (pairMap R A B f hf).f _ ((singularPair R A).d k _ (pr R A k c)) = 0
    rw [h, map_zero]
  refine ⟨h', ?_⟩
  rw [cl_of h, cl_of h', chainClass_map _ _ _ _ _ (by rw [e]; exact h')]
  congr 1
  exact e.symm

/-! ### The local class of the prism -/

theorem mem_supp_const {Z : Type} [TopologicalSpace Z] (S : Set Z) (t : Z) (ht : t ∈ S) (r : R) :
    single R (ContinuousMap.const (Pt 0) t) r ∈ supp R S 0 :=
  single_mem_supp R (by rintro _ ⟨u, rfl⟩; exact ht) r

theorem rel_gamma (μ : unitInterval) (h0 : μ ≠ 0) (h1 : μ ≠ 1) :
    Rel R ({μ}ᶜ : Set unitInterval) 1 (gamma R) := by
  rw [rel_succ, bd_gamma]
  exact Submodule.sub_mem _ (mem_supp_const R ({μ}ᶜ : Set unitInterval) 1 (fun h => h1 h.symm) 1)
    (mem_supp_const R ({μ}ᶜ : Set unitInterval) 0 (fun h => h0 h.symm) 1)

/-- At an interior point of the interval the class of the prism is the cross product. -/
theorem cl_prism (x : X) (p : ℕ) (a : singularChain R X p) (ha : Rel R ({x}ᶜ : Set X) p a)
    (μ : unitInterval) (h0 : μ ≠ 0) (h1 : μ ≠ 1) :
    Rel R ({(x,μ)}ᶜ : Set (X × unitInterval)) (p+1) (prism R p a) ∧
      cl R ({(x,μ)}ᶜ : Set (X × unitInterval)) (p+1) (prism R p a) =
        HA.pointCross R (HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R) x μ p 1
          (cl R ({x}ᶜ : Set X) p a ⊗ₜ[R] cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R)) := by
  have hγ := rel_gamma R μ h0 h1
  obtain ⟨za, hza⟩ := lift_cycle (singularPair R ({x}ᶜ : Set X)) p (pr R _ p a) ha
  obtain ⟨zb, hzb⟩ := lift_cycle (singularPair R ({μ}ᶜ : Set unitInterval)) 1 (pr R _ 1 (gamma R)) hγ
  have ea : cl R ({x}ᶜ : Set X) p a = (singularPair R ({x}ᶜ : Set X)).homologyπ p za := by
    rw [cl_of ha, chainClass_eq _ _ _ _ za hza]
  have eb : cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R) =
      (singularPair R ({μ}ᶜ : Set unitInterval)).homologyπ 1 zb := by
    rw [cl_of hγ, chainClass_eq _ _ _ _ zb hzb]
  have hset : relativeShuffleSet ({x}ᶜ : Set X) ({μ}ᶜ : Set unitInterval) = {(x,μ)}ᶜ :=
    HA.pointShuffleSet x μ
  set z := HA.LocalProduct.shuffleCycle R ({x}ᶜ : Set X) ({μ}ᶜ : Set unitInterval) p 1
    (HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R) za zb with hz
  have hiz : (singularPair R (relativeShuffleSet ({x}ᶜ : Set X) ({μ}ᶜ : Set unitInterval))).iCycles
      (p+1) z = pr R _ (p+1) (prism R p a) := by
    rw [pr_prism]
    have h := HA.LocalProduct.shuffleCycle_rep R ({x}ᶜ : Set X) ({μ}ᶜ : Set unitInterval) p 1
      (HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R) za zb
    rw [hza, hzb] at h
    exact h
  have hr : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R
      (relativeShuffleSet ({x}ᶜ : Set X) ({μ}ᶜ : Set unitInterval)) (p+1) (prism R p a) := by
    unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
    rw [← hiz]
    exact HA.LocalProduct.cycle_d _ _ _ z
  have hc : cl R (relativeShuffleSet ({x}ᶜ : Set X) ({μ}ᶜ : Set unitInterval)) (p+1)
      (prism R p a) = (singularPair R _).homologyπ (p+1) z := by
    rw [cl_of hr, chainClass_eq _ _ _ _ z hiz]
  have hT : ∀ (S : Set (X × unitInterval))
      (hS : relativeShuffleSet ({x}ᶜ : Set X) ({μ}ᶜ : Set unitInterval) = S),
      ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R S (p+1) (prism R p a) ∧
      cl R S (p+1) (prism R p a) =
        HA.relCast R (congrArg (fun S => (singularPair R S).homology (p+1)) hS)
          (cl R (relativeShuffleSet ({x}ᶜ : Set X) ({μ}ᶜ : Set unitInterval)) (p+1)
            (prism R p a)) := by
    rintro S rfl
    exact ⟨hr, rfl⟩
  obtain ⟨hr', hc'⟩ := hT _ hset
  refine ⟨hr', hc'.trans ?_⟩
  rw [hc]
  rw [ea, eb, HA.pointCross_rep]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom
end
