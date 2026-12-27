import ImplicitAtlas.Specs.Full.AN.GWModuli

/-!
Homotopy invariance of the second integral singular homology `AN.SingHom.Homology 2`
(Hatcher, *Algebraic Topology*, Theorem 2.10): the prism operators in degrees one and two.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.AN.SingHom

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Barycentric coordinates of the image of an affine map given on vertices. -/
def spaceCoord {m n : ℕ} (v : Fin (m + 1) → Fin (n + 1) × Bool)
    (x : stdSimplex ℝ (Fin (m + 1))) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun k => ∑ j, if (v j).1 = k then x.1 j else 0, by
    refine ⟨fun k => Finset.sum_nonneg fun j _ => ?_, ?_⟩
    · split_ifs
      exacts [x.2.1 j, le_rfl]
    · rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact x.2.2⟩

/-- The time coordinate of the affine map given on vertices (`true` is the end `1`). -/
def timeCoord {m n : ℕ} (v : Fin (m + 1) → Fin (n + 1) × Bool)
    (x : stdSimplex ℝ (Fin (m + 1))) : unitInterval :=
  ⟨∑ j, if (v j).2 then x.1 j else 0, by
    refine ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩
    · split_ifs
      exacts [x.2.1 j, le_rfl]
    · refine le_trans (Finset.sum_le_sum (g := fun j => x.1 j) fun j _ => ?_) x.2.2.le
      split_ifs
      exacts [le_rfl, x.2.1 j]⟩

/-- The affine map of a standard simplex into the prism `Δⁿ × I`. -/
def affineSimplex {m n : ℕ} (v : Fin (m + 1) → Fin (n + 1) × Bool) :
    C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)) × unitInterval) where
  toFun x := (spaceCoord v x, timeCoord v x)
  continuous_toFun := by
    refine Continuous.prod_mk (Continuous.subtype_mk (continuous_pi fun k => ?_) _)
      (Continuous.subtype_mk ?_ _)
    · refine continuous_finset_sum _ fun j _ => ?_
      split_ifs
      exacts [(continuous_apply j).comp continuous_subtype_val, continuous_const]
    · refine continuous_finset_sum _ fun j _ => ?_
      split_ifs
      exacts [(continuous_apply j).comp continuous_subtype_val, continuous_const]

/-- The simplex of `Z` obtained from a homotopy, a simplex and a vertex sequence of the prism. -/
def term {m n : ℕ} (H : C(unitInterval × Y, Z)) (σ : Simplex n Y)
    (v : Fin (m + 1) → Fin (n + 1) × Bool) : Simplex m Z :=
  H.comp (((ContinuousMap.snd).prodMk (σ.comp ContinuousMap.fst)).comp (affineSimplex v))

theorem term_apply {m n : ℕ} (H : C(unitInterval × Y, Z)) (σ : Simplex n Y)
    (v : Fin (m + 1) → Fin (n + 1) × Bool) (x : stdSimplex ℝ (Fin (m + 1))) :
    term H σ v x = H (timeCoord v x, σ (spaceCoord v x)) := rfl

theorem faceMap_val (m : ℕ) (i : Fin (m + 2)) (x : stdSimplex ℝ (Fin (m + 1))) :
    (faceMap m i x).1 = Fin.insertNth (α := fun _ => ℝ) i 0 x.1 := rfl

/-- A face of the prism term is the term of the restricted vertex sequence. -/
theorem term_face {m n : ℕ} (H : C(unitInterval × Y, Z)) (σ : Simplex n Y)
    (v : Fin (m + 2) → Fin (n + 1) × Bool) (i : Fin (m + 2)) :
    (term H σ v).comp (faceMap m i) = term H σ (v ∘ i.succAbove) := by
  refine ContinuousMap.ext fun x => ?_
  have hs : spaceCoord v (faceMap m i x) = spaceCoord (v ∘ i.succAbove) x := by
    refine Subtype.ext (funext fun k => ?_)
    change (∑ j, if (v j).1 = k then (faceMap m i x).1 j else 0) =
      ∑ j, if (v (i.succAbove j)).1 = k then x.1 j else 0
    rw [faceMap_val, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ite_self, zero_add]
  have ht : timeCoord v (faceMap m i x) = timeCoord (v ∘ i.succAbove) x := by
    refine Subtype.ext ?_
    change (∑ j, if (v j).2 then (faceMap m i x).1 j else 0) =
      ∑ j, if (v (i.succAbove j)).2 then x.1 j else 0
    rw [faceMap_val, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ite_self, zero_add]
  change term H σ v (faceMap m i x) = term H σ (v ∘ i.succAbove) x
  rw [term_apply, term_apply, hs, ht]

/-- The prism term of a face of a simplex. -/
theorem term_faceBase {m n : ℕ} (H : C(unitInterval × Y, Z)) (σ : Simplex (n + 1) Y)
    (j : Fin (n + 2)) (v : Fin (m + 1) → Fin (n + 1) × Bool) :
    term H (σ.comp (faceMap n j)) v = term H σ (Prod.map j.succAbove id ∘ v) := by
  refine ContinuousMap.ext fun x => ?_
  have hs : faceMap n j (spaceCoord v x) = spaceCoord (Prod.map j.succAbove id ∘ v) x := by
    refine Subtype.ext (funext fun k => ?_)
    change (faceMap n j (spaceCoord v x)).1 k =
      ∑ l, if j.succAbove (v l).1 = k then x.1 l else 0
    rw [faceMap_val]
    induction k using Fin.succAboveCases j with
    | x =>
      rw [Fin.insertNth_apply_same]
      exact (Finset.sum_eq_zero fun l _ => if_neg (Fin.succAbove_ne j _)).symm
    | p k =>
      rw [Fin.insertNth_apply_succAbove]
      simp only [Fin.succAbove_right_inj]
      rfl
  change H (timeCoord v x, σ (faceMap n j (spaceCoord v x))) =
    H (timeCoord (Prod.map j.succAbove id ∘ v) x,
      σ (spaceCoord (Prod.map j.succAbove id ∘ v) x))
  rw [hs]
  rfl

/-- The two ends of the prism. -/
theorem term_end {n : ℕ} (H : C(unitInterval × Y, Z)) (σ : Simplex n Y) (b : Bool)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    term H σ (fun j => (j, b)) x = H (if b then 1 else 0, σ x) := by
  have hs : spaceCoord (fun j => (j, b)) x = x := by
    refine Subtype.ext (funext fun k => ?_)
    change (∑ j, if j = k then x.1 j else 0) = x.1 k
    rw [Finset.sum_ite_eq' Finset.univ k]
    simp
  have ht : timeCoord (fun j => (j, b)) x = if b then 1 else 0 := by
    refine Subtype.ext ?_
    change (∑ j, if b then x.1 j else 0) = ((if b then 1 else 0 : unitInterval) : ℝ)
    cases b
    · simp
    · simpa using x.2.2
  rw [term_apply, hs, ht]

/-- The boundary formula of the prism on vertex sequences. -/
theorem prism_identity {M : Type} [AddCommGroup M] (F : (Fin 3 → Fin 3 × Bool) → M) :
    (∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ)) •
          F (![(0, false), (0, true), (1, true), (2, true)] ∘ i.succAbove)) -
        (∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ)) •
          F (![(0, false), (1, false), (1, true), (2, true)] ∘ i.succAbove)) +
        (∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ)) •
          F (![(0, false), (1, false), (2, false), (2, true)] ∘ i.succAbove)) +
        (∑ j : Fin 3, ((-1 : ℤ) ^ (j : ℕ)) •
          (F (Prod.map j.succAbove id ∘ ![(0, false), (0, true), (1, true)]) -
            F (Prod.map j.succAbove id ∘ ![(0, false), (1, false), (1, true)]))) =
      F (fun j => (j, true)) - F (fun j => (j, false)) := by
  have a0 : (![(0, false), (0, true), (1, true), (2, true)] : Fin 4 → Fin 3 × Bool) ∘
      (0 : Fin 4).succAbove = fun j => (j, true) := by decide
  have a1 : (![(0, false), (0, true), (1, true), (2, true)] : Fin 4 → Fin 3 × Bool) ∘
      (1 : Fin 4).succAbove = ![(0, false), (1, true), (2, true)] := by decide
  have a2 : (![(0, false), (0, true), (1, true), (2, true)] : Fin 4 → Fin 3 × Bool) ∘
      (2 : Fin 4).succAbove = ![(0, false), (0, true), (2, true)] := by decide
  have a3 : (![(0, false), (0, true), (1, true), (2, true)] : Fin 4 → Fin 3 × Bool) ∘
      (3 : Fin 4).succAbove = ![(0, false), (0, true), (1, true)] := by decide
  have b0 : (![(0, false), (1, false), (1, true), (2, true)] : Fin 4 → Fin 3 × Bool) ∘
      (0 : Fin 4).succAbove = ![(1, false), (1, true), (2, true)] := by decide
  have b1 : (![(0, false), (1, false), (1, true), (2, true)] : Fin 4 → Fin 3 × Bool) ∘
      (1 : Fin 4).succAbove = ![(0, false), (1, true), (2, true)] := by decide
  have b2 : (![(0, false), (1, false), (1, true), (2, true)] : Fin 4 → Fin 3 × Bool) ∘
      (2 : Fin 4).succAbove = ![(0, false), (1, false), (2, true)] := by decide
  have b3 : (![(0, false), (1, false), (1, true), (2, true)] : Fin 4 → Fin 3 × Bool) ∘
      (3 : Fin 4).succAbove = ![(0, false), (1, false), (1, true)] := by decide
  have c0 : (![(0, false), (1, false), (2, false), (2, true)] : Fin 4 → Fin 3 × Bool) ∘
      (0 : Fin 4).succAbove = ![(1, false), (2, false), (2, true)] := by decide
  have c1 : (![(0, false), (1, false), (2, false), (2, true)] : Fin 4 → Fin 3 × Bool) ∘
      (1 : Fin 4).succAbove = ![(0, false), (2, false), (2, true)] := by decide
  have c2 : (![(0, false), (1, false), (2, false), (2, true)] : Fin 4 → Fin 3 × Bool) ∘
      (2 : Fin 4).succAbove = ![(0, false), (1, false), (2, true)] := by decide
  have c3 : (![(0, false), (1, false), (2, false), (2, true)] : Fin 4 → Fin 3 × Bool) ∘
      (3 : Fin 4).succAbove = fun j => (j, false) := by decide
  have d0 : Prod.map (0 : Fin 3).succAbove id ∘
      (![(0, false), (0, true), (1, true)] : Fin 3 → Fin 2 × Bool) =
        ![(1, false), (1, true), (2, true)] := by decide
  have d1 : Prod.map (1 : Fin 3).succAbove id ∘
      (![(0, false), (0, true), (1, true)] : Fin 3 → Fin 2 × Bool) =
        ![(0, false), (0, true), (2, true)] := by decide
  have d2 : Prod.map (2 : Fin 3).succAbove id ∘
      (![(0, false), (0, true), (1, true)] : Fin 3 → Fin 2 × Bool) =
        ![(0, false), (0, true), (1, true)] := by decide
  have f0 : Prod.map (0 : Fin 3).succAbove id ∘
      (![(0, false), (1, false), (1, true)] : Fin 3 → Fin 2 × Bool) =
        ![(1, false), (2, false), (2, true)] := by decide
  have f1 : Prod.map (1 : Fin 3).succAbove id ∘
      (![(0, false), (1, false), (1, true)] : Fin 3 → Fin 2 × Bool) =
        ![(0, false), (2, false), (2, true)] := by decide
  have f2 : Prod.map (2 : Fin 3).succAbove id ∘
      (![(0, false), (1, false), (1, true)] : Fin 3 → Fin 2 × Bool) =
        ![(0, false), (1, false), (1, true)] := by decide
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_three,
    a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, f0, f1, f2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    pow_zero, pow_one, one_smul, neg_smul, show ((-1 : ℤ) ^ 2) = 1 from by norm_num,
    show ((-1 : ℤ) ^ 3) = -1 from by norm_num]
  abel

/-- The prism operator on `1`-chains. -/
def prism1 (H : C(unitInterval × Y, Z)) : Chain 1 Y →ₗ[ℤ] Chain 2 Z :=
  Finsupp.lift (Chain 2 Z) ℤ (Simplex 1 Y) fun σ =>
    Finsupp.single (term H σ ![(0, false), (0, true), (1, true)]) 1 -
      Finsupp.single (term H σ ![(0, false), (1, false), (1, true)]) 1

/-- The prism operator on `2`-chains. -/
def prism2 (H : C(unitInterval × Y, Z)) : Chain 2 Y →ₗ[ℤ] Chain 3 Z :=
  Finsupp.lift (Chain 3 Z) ℤ (Simplex 2 Y) fun σ =>
    Finsupp.single (term H σ ![(0, false), (0, true), (1, true), (2, true)]) 1 -
      Finsupp.single (term H σ ![(0, false), (1, false), (1, true), (2, true)]) 1 +
      Finsupp.single (term H σ ![(0, false), (1, false), (2, false), (2, true)]) 1

theorem lift_single_one {α M : Type} [AddCommGroup M] (F : α → M) (a : α) :
    Finsupp.lift M ℤ α F (Finsupp.single a 1) = F a := by
  rw [Finsupp.lift_apply]
  exact (Finsupp.sum_single_index (zero_smul ℤ (F a))).trans (one_smul ℤ (F a))

theorem single_eq_smul {α : Type} (a : α) (m : ℤ) :
    (Finsupp.single a m : α →₀ ℤ) = m • Finsupp.single a 1 := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem boundary_single_one (n : ℕ) (σ : Simplex (n + 1) Y) :
    boundaryPos n (Finsupp.single σ 1) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (σ.comp (faceMap n i)) 1 := by
  rw [boundaryPos_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_one, single_eq_smul]

/-- `∂P + P∂ = g_* - f_*` in degree two. -/
theorem prism_formula (H : C(unitInterval × Y, Z)) (f g : C(Y, Z))
    (h0 : ∀ y, H (0, y) = f y) (h1 : ∀ y, H (1, y) = g y) :
    (boundaryPos 2).comp (prism2 H) + (prism1 H).comp (boundaryPos 1) =
      pushChain g 2 - pushChain f 2 := by
  refine Finsupp.lhom_ext fun σ a => ?_
  rw [single_eq_smul σ a, map_smul, map_smul]
  refine congrArg (fun t => a • t) ?_
  set F : (Fin 3 → Fin 3 × Bool) → Chain 2 Z := fun u => Finsupp.single (term H σ u) 1 with hF
  have hg : F (fun j => (j, true)) = pushChain g 2 (Finsupp.single σ 1) := by
    rw [pushChain_single]
    refine congrArg (fun s => Finsupp.single s (1 : ℤ)) (ContinuousMap.ext fun x => ?_)
    exact (term_end H σ true x).trans (h1 _)
  have hf : F (fun j => (j, false)) = pushChain f 2 (Finsupp.single σ 1) := by
    rw [pushChain_single]
    refine congrArg (fun s => Finsupp.single s (1 : ℤ)) (ContinuousMap.ext fun x => ?_)
    exact (term_end H σ false x).trans (h0 _)
  have hface : ∀ v : Fin 4 → Fin 3 × Bool,
      boundaryPos 2 (Finsupp.single (term H σ v) 1) =
        ∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ)) • F (v ∘ i.succAbove) := by
    intro v
    rw [boundary_single_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [term_face]
  have h2 : prism2 H (Finsupp.single σ 1) =
      Finsupp.single (term H σ ![(0, false), (0, true), (1, true), (2, true)]) 1 -
        Finsupp.single (term H σ ![(0, false), (1, false), (1, true), (2, true)]) 1 +
        Finsupp.single (term H σ ![(0, false), (1, false), (2, false), (2, true)]) 1 :=
    lift_single_one _ σ
  have hP1 : prism1 H (boundaryPos 1 (Finsupp.single σ 1)) =
      ∑ j : Fin 3, ((-1 : ℤ) ^ (j : ℕ)) •
        (F (Prod.map j.succAbove id ∘ ![(0, false), (0, true), (1, true)]) -
          F (Prod.map j.succAbove id ∘ ![(0, false), (1, false), (1, true)])) := by
    rw [boundary_single_one, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    refine congrArg (fun t => ((-1 : ℤ) ^ (j : ℕ)) • t) ?_
    refine (lift_single_one _ _).trans ?_
    rw [term_faceBase, term_faceBase]
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    h2, hP1, map_add, map_sub, hface, hface, hface, ← hg, ← hf]
  exact prism_identity F

/-- A chain supported on the empty subspace vanishes. -/
theorem relChains_empty (k : ℕ) (c : Chain k Y) (hc : c ∈ relChains (∅ : Set Y) k) : c = 0 := by
  have h : {σ : Simplex k Y | Set.range σ ⊆ (∅ : Set Y)} = ∅ := by
    refine Set.eq_empty_of_forall_not_mem fun σ hσ => ?_
    exact hσ ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ (0 : Fin (k + 1))⟩, rfl⟩
  unfold relChains at hc
  rw [h, Finsupp.supported_empty] at hc
  exact (Submodule.mem_bot ℤ).1 hc

theorem proved :
    ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
      {f g : C(Y, Z)} (_ : ContinuousMap.Homotopic f g) (c : AN.SingHom.Homology 2 Y),
      AN.SingHom.homologyMap f 2 c = AN.SingHom.homologyMap g 2 c := by
  intro Y Z _ _ f g hfg c
  obtain ⟨H⟩ := hfg
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hz0 : boundaryPos 1 z = 0 := relChains_empty 1 _ hz
  have key := LinearMap.congr_fun
    (prism_formula H.toContinuousMap f g (fun y => H.apply_zero y) (fun y => H.apply_one y)) z
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    hz0, map_zero, add_zero] at key
  refine (Submodule.Quotient.eq _).2 ?_
  refine Submodule.mem_sup_left ⟨-(prism2 H.toContinuousMap z), ?_⟩
  change boundaryPos 2 (-(prism2 H.toContinuousMap z)) = pushChain f 2 z - pushChain g 2 z
  rw [map_neg, key, neg_sub]

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic

end
