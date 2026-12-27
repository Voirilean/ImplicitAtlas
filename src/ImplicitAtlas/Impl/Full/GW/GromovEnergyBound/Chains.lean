import VirtualFundamentalClass.Impl.Homology.SubdivisionChainMap
import VirtualFundamentalClass.Impl.Homology.SubdivisionChainHomotopy
import VirtualFundamentalClass.Impl.Homology.BarycentricMesh
import ImplicitAtlas.Specs.Full.AN.GWModuli

/-! Integral singular chains viewed as rational chains, evaluation of simplex functions on them,
and iterated barycentric subdivision. -/

set_option maxSynthPendingDepth 3

noncomputable section
open scoped Topology NNReal
open Set Filter VFC

namespace ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains

open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.AN.SingHom

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-! ### Comparison of the two models of the simplex -/

def co {n : ℕ} (u : DeltaQ n) (i : Fin (n + 1)) : ℝ≥0 := u.val i

theorem co_sum {n : ℕ} (u : DeltaQ n) : ∑ i, co u i = 1 := u.property

theorem co_sum_real {n : ℕ} (u : DeltaQ n) : ∑ i, (co u i : ℝ) = 1 := by
  rw [← NNReal.coe_sum, co_sum, NNReal.coe_one]

theorem co_continuous {n : ℕ} (i : Fin (n + 1)) : Continuous fun u : DeltaQ n => co u i := by
  have h : Continuous fun v : Fin (n + 1) → ℝ≥0 => v i := continuous_apply i
  exact h.comp (continuous_subtype_val (p := fun v : Fin (n + 1) → ℝ≥0 => ∑ j, v j = 1))

def toStd (n : ℕ) : C(DeltaQ n, stdSimplex ℝ (Fin (n + 1))) where
  toFun u := ⟨fun i => (co u i : ℝ), fun _ => NNReal.coe_nonneg _, co_sum_real u⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
    NNReal.continuous_coe.comp (co_continuous i)) _

def vtx (n : ℕ) (i : Fin (n + 1)) : DeltaQ n :=
  (⟨Pi.single i 1, by simp [Finset.sum_pi_single']⟩ :
    {v : Fin (n + 1) → ℝ≥0 // ∑ j, v j = 1})

theorem vtx_co (n : ℕ) (i j : Fin (n + 1)) : co (vtx n i) j = if j = i then 1 else 0 :=
  Pi.single_apply i (1 : ℝ≥0) j

theorem deltaQ_ext {n : ℕ} {u v : DeltaQ n} (h : ∀ i, co u i = co v i) : u = v :=
  Subtype.ext (funext h)

theorem cofaceTop_co (q : ℕ) (i : Fin (q + 2)) (u : DeltaQ q) (j : Fin (q + 2)) :
    co (BarySubdiv.cofaceTop q i u) j =
      ∑ l : Fin (q + 1), if i.succAbove l = j then co u l else 0 :=
  BarySubdiv.cofaceTop_val q i u j

theorem cofaceTop_vtx (q : ℕ) (i : Fin (q + 2)) (l : Fin (q + 1)) :
    BarySubdiv.cofaceTop q i (vtx q l) = vtx (q + 1) (i.succAbove l) := by
  refine deltaQ_ext fun j => ?_
  rw [cofaceTop_co, vtx_co, Finset.sum_eq_single l]
  · rw [vtx_co, if_pos rfl]
    by_cases h : i.succAbove l = j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · intro b _ hb
    rw [vtx_co, if_neg hb, ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem faceMap_toStd (n : ℕ) (i : Fin (n + 2)) :
    (faceMap n i).comp (toStd n) = (toStd (n + 1)).comp (BarySubdiv.cofaceTop n i) := by
  refine ContinuousMap.ext fun u => Subtype.ext (funext fun j => ?_)
  show Fin.insertNth (α := fun _ => ℝ) i 0 (fun k => (co u k : ℝ)) j =
    (co (BarySubdiv.cofaceTop n i u) j : ℝ)
  rw [cofaceTop_co]
  rcases eq_or_ne j i with h | h
  · subst h
    rw [Fin.insertNth_apply_same, Finset.sum_eq_zero, NNReal.coe_zero]
    exact fun l _ => if_neg (Fin.succAbove_ne j l)
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
    rw [Fin.insertNth_apply_succAbove, Finset.sum_eq_single l]
    · rw [if_pos rfl]
    · exact fun b _ hb => if_neg fun h => hb (Fin.succAbove_right_injective h)
    · exact fun h => absurd (Finset.mem_univ _) h

/-! ### Integral chains as rational chains -/

def toQ (n : ℕ) : Chain n Y →ₗ[ℤ] (CQ Y).X n :=
  Finsupp.linearCombination ℤ (fun σ : Simplex n Y => simplexChain (σ.comp (toStd n)) 1)

theorem toQ_single (n : ℕ) (σ : Simplex n Y) (m : ℤ) :
    toQ n (Finsupp.single σ m) = m • simplexChain (σ.comp (toStd n)) 1 :=
  Finsupp.linearCombination_single ℤ m σ

def onL (n : ℕ) (f : C(Y, Z)) : (CQ Y).X n →ₗ[ℚ] (CQ Z).X n := BarySubdiv.onChainsL n f

theorem onL_simplex (n : ℕ) (f : C(Y, Z)) (σ : C(DeltaQ n, Y)) (a : ℚ) :
    onL n f (simplexChain σ a) = simplexChain (f.comp σ) a :=
  BarySubdiv.onChains_single n f σ a

theorem toQ_push (n : ℕ) (f : C(Y, Z)) (c : Chain n Y) :
    toQ n (pushChain f n c) = onL n f (toQ n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m =>
    rw [pushChain_single, toQ_single, toQ_single, map_zsmul, onL_simplex, ContinuousMap.comp_assoc]

def dL (n : ℕ) : (CQ Y).X (n + 1) →ₗ[ℚ] (CQ Y).X n where
  toFun z := (CQ Y).d (n + 1) n z
  map_add' a b := map_add _ a b
  map_smul' r a := map_smul _ r a

theorem dL_simplex (n : ℕ) (σ : C(DeltaQ (n + 1), Y)) :
    dL n (simplexChain σ 1) =
      ∑ i : Fin (n + 2), ((-1 : ℚ) ^ (i : ℕ)) •
        simplexChain (σ.comp (BarySubdiv.cofaceTop n i)) 1 :=
  BarySubdiv.d_simplex n σ

theorem toQ_boundary (n : ℕ) (c : Chain (n + 1) Y) :
    dL n (toQ (n + 1) c) = toQ n (boundary (n + 1) c) := by
  show dL n (toQ (n + 1) c) = toQ n (boundaryPos n c)
  induction c using Finsupp.induction_linear with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m =>
    rw [toQ_single, map_zsmul, dL_simplex, boundaryPos_single, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toQ_single, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, faceMap_toStd, mul_comm,
      mul_smul]
    congr 1
    rw [← Int.cast_smul_eq_zsmul ℚ]
    push_cast
    rfl

/-! ### Evaluation -/

def ev {n : ℕ} (val : C(DeltaQ n, Y) → ℝ) : (CQ Y).X n →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ val

theorem ev_simplex {n : ℕ} (val : C(DeltaQ n, Y) → ℝ) (σ : C(DeltaQ n, Y)) :
    ev val (simplexChain σ 1) = val σ := by
  show Finsupp.linearCombination ℚ val (Finsupp.single σ 1) = val σ
  rw [Finsupp.linearCombination_single, one_smul]

def Gen {n : ℕ} (P : C(DeltaQ n, Y) → Prop) : Set ((CQ Y).X n) :=
  {x | ∃ σ, P σ ∧ x = simplexChain σ 1}

def Carried {n : ℕ} (P : C(DeltaQ n, Y) → Prop) (c : (CQ Y).X n) : Prop :=
  c ∈ Submodule.span ℚ (Gen P)

theorem carried_simplex {n : ℕ} {P : C(DeltaQ n, Y) → Prop} {σ : C(DeltaQ n, Y)} (h : P σ) :
    Carried P (simplexChain σ 1) := Submodule.subset_span ⟨σ, h, rfl⟩

theorem Carried.mono {n : ℕ} {P Q : C(DeltaQ n, Y) → Prop} {c : (CQ Y).X n}
    (h : Carried P c) (hPQ : ∀ σ, P σ → Q σ) : Carried Q c :=
  Submodule.span_mono (fun x (hx : x ∈ Gen P) => by
    obtain ⟨σ, hσ, he⟩ := hx
    exact (⟨σ, hPQ σ hσ, he⟩ : x ∈ Gen Q)) h

theorem carried_any {n : ℕ} (c : (CQ Y).X n) : Carried (fun _ => True) c := by
  have h : ∀ c : C(DeltaQ n, Y) →₀ ℚ, c ∈ Submodule.span ℚ
      ((fun σ => Finsupp.single σ (1 : ℚ)) '' (univ : Set C(DeltaQ n, Y))) := by
    intro c
    rw [← Finsupp.supported_eq_span_single]
    exact (Finsupp.mem_supported ℚ c).2 (subset_univ _)
  refine Submodule.span_mono ?_ (h c)
  rintro _ ⟨σ, _, rfl⟩
  exact ⟨σ, trivial, rfl⟩

/-- Linear maps can be tested on the generating simplices. -/
theorem eq_of_carried {n : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    {P : C(DeltaQ n, Y) → Prop} {c : (CQ Y).X n} (h : Carried P c)
    (L L' : (CQ Y).X n →ₗ[ℚ] M) (he : ∀ σ, P σ → L (simplexChain σ 1) = L' (simplexChain σ 1)) :
    L c = L' c := by
  refine LinearMap.eqOn_span (f := L) (g := L') (s := Gen P) ?_ h
  rintro _ ⟨σ, hσ, rfl⟩
  exact he σ hσ

/-- A linear map sends a carried chain into any submodule containing the images of generators. -/
theorem mem_of_carried {n k : ℕ} {P : C(DeltaQ n, Y) → Prop} {Q : C(DeltaQ k, Z) → Prop}
    {c : (CQ Y).X n} (h : Carried P c) (L : (CQ Y).X n →ₗ[ℚ] (CQ Z).X k)
    (he : ∀ σ, P σ → Carried Q (L (simplexChain σ 1))) : Carried Q (L c) := by
  have : Submodule.span ℚ (Gen P) ≤ (Submodule.span ℚ (Gen Q)).comap L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact he σ hσ
  exact this h

theorem ev_onL {n : ℕ} (val : C(DeltaQ n, Z) → ℝ) (f : C(Y, Z)) (c : (CQ Y).X n) :
    ev val (onL n f c) = ev (fun σ => val (f.comp σ)) c := by
  refine eq_of_carried (carried_any c) (ev val ∘ₗ onL n f) (ev fun σ => val (f.comp σ))
    fun σ _ => ?_
  rw [LinearMap.comp_apply, onL_simplex, ev_simplex, ev_simplex]

theorem carried_onL {n : ℕ} (f : C(Y, Z)) (c : (CQ Y).X n) :
    Carried (fun ρ => range ρ ⊆ range f) (onL n f c) := by
  refine mem_of_carried (carried_any c) (onL n f) fun σ _ => ?_
  rw [onL_simplex]
  exact carried_simplex (by rw [ContinuousMap.coe_comp]; exact range_comp_subset_range _ _)

/-! ### Barycentric subdivision -/

def Sd : SubdivOp := Classical.choose exists_barySubdiv

theorem Sd_spec : isBarySubdiv Sd := Classical.choose_spec exists_barySubdiv

def Td : SubdivHom := Classical.choose (exists_subdivHom Sd Sd_spec)

theorem Td_spec : isSubdivHom Sd Td := Classical.choose_spec (exists_subdivHom Sd Sd_spec)

def Sp (Y : Type) [TopologicalSpace Y] (n m : ℕ) : (CQ Y).X n →ₗ[ℚ] (CQ Y).X n :=
  (Sd Y n : Module.End ℚ ((CQ Y).X n)) ^ m

theorem Sp_zero (n : ℕ) (c : (CQ Y).X n) : Sp Y n 0 c = c := rfl

theorem Sp_succ (n m : ℕ) (c : (CQ Y).X n) : Sp Y n (m + 1) c = Sp Y n m (Sd Y n c) := by
  unfold Sp
  rw [pow_succ]
  rfl

theorem Sp_natural (n m : ℕ) (f : C(Y, Z)) (c : (CQ Y).X n) :
    Sp Z n m (onL n f c) = onL n f (Sp Y n m c) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    have h : Sd Z n (onL n f c) = onL n f (Sd Y n c) := Sd_spec.1 Y Z f n c
    rw [Sp_succ, Sp_succ, h, ih]

theorem Sp_d (n m : ℕ) (c : (CQ Y).X (n + 1)) : dL n (Sp Y (n + 1) m c) = Sp Y n m (dL n c) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    have h : dL n (Sd Y (n + 1) c) = Sd Y n (dL n c) := Sd_spec.2.2.1 Y n c
    rw [Sp_succ, Sp_succ, ih, h]

theorem Sd_homotopy (n : ℕ) (c : (CQ Y).X (n + 1)) :
    Sd Y (n + 1) c - c = dL (n + 1) (Td Y (n + 1) c) + Td Y n (dL n c) :=
  (Td_spec.2.2 Y n c).symm

theorem Sp_step (n m : ℕ) (c : (CQ Y).X (n + 1)) :
    Sp Y (n + 1) (m + 1) c - Sp Y (n + 1) m c =
      dL (n + 1) (Sp Y (n + 2) m (Td Y (n + 1) c)) + Sp Y (n + 1) m (Td Y n (dL n c)) := by
  rw [Sp_succ, ← map_sub, Sd_homotopy, map_add, Sp_d]

theorem Sp_sub (n m : ℕ) (c : (CQ Y).X (n + 1)) :
    Sp Y (n + 1) m c - c =
      dL (n + 1) (∑ i ∈ Finset.range m, Sp Y (n + 2) i (Td Y (n + 1) c)) +
        ∑ i ∈ Finset.range m, Sp Y (n + 1) i (Td Y n (dL n c)) := by
  rw [map_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ => (Sp_step n i c).symm,
    Finset.sum_range_sub (fun i => Sp Y (n + 1) i c), Sp_zero]

theorem Sp_range {n : ℕ} (m : ℕ) {K : Set Y} {c : (CQ Y).X n}
    (hc : Carried (fun σ => range σ ⊆ K) c) : Carried (fun σ => range σ ⊆ K) (Sp Y n m c) := by
  refine mem_of_carried hc _ fun σ hσ => ?_
  have h : simplexChain σ 1 = onL n σ (simplexChain (ContinuousMap.id (DeltaQ n)) 1) := by
    rw [onL_simplex, ContinuousMap.comp_id]
  rw [h, Sp_natural]
  exact (carried_onL _ _).mono fun _ hρ => hρ.trans hσ

theorem Td_range {n : ℕ} {K : Set Y} {c : (CQ Y).X n} (hc : Carried (fun σ => range σ ⊆ K) c) :
    Carried (fun σ => range σ ⊆ K) (Td Y n c) := by
  refine mem_of_carried hc _ fun σ hσ => ?_
  have h : simplexChain σ 1 = onL n σ (simplexChain (ContinuousMap.id (DeltaQ n)) 1) := by
    rw [onL_simplex, ContinuousMap.comp_id]
  have h2 : Td Y n (onL n σ (simplexChain (ContinuousMap.id (DeltaQ n)) 1)) =
      onL (n + 1) σ (Td (DeltaQ n) n (simplexChain (ContinuousMap.id (DeltaQ n)) 1)) :=
    Td_spec.1 (DeltaQ n) Y σ n _
  rw [h, h2]
  exact (carried_onL _ _).mono fun _ hρ => hρ.trans hσ

/-! ### Mesh -/

def Mesh {n : ℕ} (φ : C(DeltaQ n, DeltaQ n)) (r : ℝ) : Prop :=
  ∀ i : Fin (n + 1), ∃ a : Fin (n + 1) → ℝ,
    (∀ u : DeltaQ n, (co (φ u) i : ℝ) = ∑ j, a j * (co u j : ℝ)) ∧ ∀ j k, |a j - a k| ≤ r

theorem mesh_id (n : ℕ) : Mesh (ContinuousMap.id (DeltaQ n)) 1 := by
  intro i
  refine ⟨fun j => if i = j then 1 else 0, fun u => ?_, fun j k => ?_⟩
  · simp [ite_mul, co]
  · show |(if i = j then (1 : ℝ) else 0) - (if i = k then 1 else 0)| ≤ 1
    split_ifs <;> norm_num

theorem mesh_flag {n : ℕ} {φ τ : C(DeltaQ n, DeltaQ n)} {r : ℝ} (hφ : Mesh φ r)
    (hτ : flagPiece τ) (hr : 0 ≤ r) : Mesh (φ.comp τ) ((n : ℝ) / ((n : ℝ) + 1) * r) := by
  intro i
  obtain ⟨a, ha, hd⟩ := hφ i
  obtain ⟨b, hb, hbd⟩ := flagPiece_oscillation τ hτ a r hr hd
  exact ⟨b, fun u => (ha (τ u)).trans (hb u), hbd⟩

theorem Sp_mesh {n : ℕ} (m : ℕ) (φ : C(DeltaQ n, DeltaQ n)) (r : ℝ) (hr : 0 ≤ r)
    (hφ : Mesh φ r) : Carried (fun τ => Mesh τ (((n : ℝ) / ((n : ℝ) + 1)) ^ m * r))
      (Sp (DeltaQ n) n m (simplexChain φ 1)) := by
  induction m generalizing φ r with
  | zero => exact carried_simplex (by rwa [pow_zero, one_mul])
  | succ m ih =>
    rw [Sp_succ]
    have h : Carried (fun ψ => ∃ τ, flagPiece τ ∧ ψ = φ.comp τ)
        (Sd (DeltaQ n) n (simplexChain φ 1)) := by
      refine Submodule.span_mono ?_ (Sd_spec.2.2.2 (DeltaQ n) n φ)
      rintro _ ⟨τ, hτ, rfl⟩
      exact ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    refine mem_of_carried h _ fun ψ hψ => ?_
    obtain ⟨τ, hτ, rfl⟩ := hψ
    have hk : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
    refine (ih (φ.comp τ) _ (mul_nonneg hk hr) (mesh_flag hφ hτ hr)).mono fun ρ hρ => ?_
    rwa [pow_succ, mul_assoc]

abbrev Param (n : ℕ) := {u : Fin (n + 1) → ℝ≥0 // ∑ i, u i = 1}

theorem compact_param (n : ℕ) : CompactSpace (Param n) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_Icc (a := (0 : Fin (n + 1) → ℝ≥0)) (b := 1)).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro u hu
  change ∑ i, u i = 1 at hu
  refine ⟨fun i => zero_le _, fun i => ?_⟩
  show u i ≤ 1
  exact (Finset.single_le_sum (f := u) (fun j _ => zero_le _) (Finset.mem_univ i)).trans_eq hu

theorem mesh_dist {n : ℕ} {τ : C(DeltaQ n, DeltaQ n)} {r δ : ℝ} (hτ : Mesh τ r) (hr : 0 ≤ r)
    (hδ : 0 < δ) (h : 2 * r < δ) (u v : DeltaQ n) :
    dist (α := Param n) (τ u) (τ v) < δ := by
  show dist (α := Fin (n + 1) → ℝ≥0) (co (τ u)) (co (τ v)) < δ
  rw [dist_pi_lt_iff hδ]
  intro i
  obtain ⟨a, ha, hd⟩ := hτ i
  rw [NNReal.dist_eq, ha u, ha v]
  refine lt_of_le_of_lt ?_ h
  have he : ∑ j, a j * (co u j : ℝ) - ∑ j, a j * (co v j : ℝ) =
      ∑ j, (a j - a 0) * ((co u j : ℝ) - (co v j : ℝ)) := by
    have h1 : ∑ j, (a j - a 0) * ((co u j : ℝ) - (co v j : ℝ)) =
        (∑ j, a j * (co u j : ℝ) - ∑ j, a j * (co v j : ℝ)) -
          a 0 * (∑ j, (co u j : ℝ) - ∑ j, (co v j : ℝ)) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, co_sum_real u, co_sum_real v, sub_self, mul_zero, sub_zero]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ j ∈ Finset.univ, |(a j - a 0) * ((co u j : ℝ) - (co v j : ℝ))| ≤
      r * ((co u j : ℝ) + (co v j : ℝ)) := by
    intro j _
    rw [abs_mul]
    refine mul_le_mul (hd j 0) ?_ (abs_nonneg _) hr
    rw [abs_le]
    have h3 := (co u j).coe_nonneg
    have h4 := (co v j).coe_nonneg
    constructor <;> linarith
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, co_sum_real u, co_sum_real v]
  ring

theorem eventually_simplex {n : ℕ} {ι : Type} (U : ι → Set Y) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ y, ∃ i, y ∈ U i) (σ : C(DeltaQ n, Y)) :
    ∀ᶠ m in atTop, Carried (fun ρ => (∃ i, range ρ ⊆ U i) ∧ range ρ ⊆ range σ)
      (Sp Y n m (simplexChain σ 1)) := by
  letI : CompactSpace (Param n) := compact_param n
  set σ' : C(Param n, Y) := σ with hσ'
  have hc : ∀ i, IsOpen (σ' ⁻¹' U i) := fun i => (hU i).preimage σ'.continuous
  have hcover : (univ : Set (Param n)) ⊆ ⋃ i, σ' ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := hcov (σ' x)
    exact mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc hcover
  have hk : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
  have hk' : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
    rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
    linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hk hk'
  filter_upwards [hpow.eventually (gt_mem_nhds (half_pos hδ))] with m hm
  have h1 := Sp_mesh m (ContinuousMap.id (DeltaQ n)) 1 zero_le_one (mesh_id n)
  have h2 : simplexChain σ 1 = onL n σ (simplexChain (ContinuousMap.id (DeltaQ n)) 1) := by
    rw [onL_simplex, ContinuousMap.comp_id]
  rw [h2, Sp_natural]
  refine mem_of_carried h1 _ fun τ hτ => ?_
  rw [onL_simplex]
  refine carried_simplex ⟨?_, by rw [ContinuousMap.coe_comp]; exact range_comp_subset_range _ _⟩
  have hr : (0 : ℝ) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ m * 1 :=
    mul_nonneg (pow_nonneg hk m) zero_le_one
  have h3 : 2 * (((n : ℝ) / ((n : ℝ) + 1)) ^ m * 1) < δ := by
    rw [mul_one]; linarith
  obtain ⟨i, hi⟩ := hball (τ (vtx n 0)) (mem_univ _)
  refine ⟨i, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact hi (Metric.mem_ball.2 (mesh_dist hτ hr hδ h3 u (vtx n 0)))

theorem eventually_small {n : ℕ} {ι : Type} (U : ι → Set Y) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ y, ∃ i, y ∈ U i) {K : Set Y} {c : (CQ Y).X n}
    (hc : Carried (fun σ => range σ ⊆ K) c) :
    ∀ᶠ m in atTop, Carried (fun ρ => (∃ i, range ρ ⊆ U i) ∧ range ρ ⊆ K) (Sp Y n m c) := by
  unfold Carried at hc
  induction hc using Submodule.span_induction with
  | mem x h =>
    obtain ⟨σ, hσ, rfl⟩ := h
    filter_upwards [eventually_simplex U hU hcov σ] with m hm
    exact hm.mono fun ρ hρ => ⟨hρ.1, hρ.2.trans hσ⟩
  | zero =>
    refine Eventually.of_forall fun m => ?_
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with m h1 h2
    rw [map_add]
    exact Submodule.add_mem _ h1 h2
  | smul a x _ hx =>
    filter_upwards [hx] with m h1
    rw [map_smul]
    exact Submodule.smul_mem _ _ h1

/-! ### Cocycles on small simplices -/

section Cocycle

variable {ι : Type} (U : ι → Set Y) (val : C(DeltaQ 2, Y) → ℝ)

theorem ev_d_small (hco : ∀ t : C(DeltaQ 3, Y), (∃ i, range t ⊆ U i) →
      ev val (dL 2 (simplexChain t 1)) = 0) {c : (CQ Y).X 3}
    (hc : Carried (fun ρ => (∃ i, range ρ ⊆ U i) ∧ range ρ ⊆ univ) c) : ev val (dL 2 c) = 0 := by
  have := eq_of_carried hc (ev val ∘ₗ dL 2) 0 fun σ hσ => by
    rw [LinearMap.comp_apply, hco σ hσ.1, LinearMap.zero_apply]
  simpa using this

theorem eventually_boundary (hU : ∀ i, IsOpen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i)
    (hco : ∀ t : C(DeltaQ 3, Y), (∃ i, range t ⊆ U i) → ev val (dL 2 (simplexChain t 1)) = 0)
    (τ : (CQ Y).X 3) : ∀ᶠ m in atTop, ev val (Sp Y 2 m (dL 2 τ)) = 0 := by
  have hτ : Carried (fun σ => range σ ⊆ univ) τ :=
    (carried_any τ).mono fun _ _ => subset_univ _
  filter_upwards [eventually_small U hU hcov hτ] with m hm
  rw [← Sp_d]
  exact ev_d_small U val hco hm

theorem eventually_const (hU : ∀ i, IsOpen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i)
    (hco : ∀ t : C(DeltaQ 3, Y), (∃ i, range t ⊆ U i) → ev val (dL 2 (simplexChain t 1)) = 0)
    (w : (CQ Y).X 2) (hw : dL 1 w = 0) : ∃ C : ℝ, ∀ᶠ m in atTop, ev val (Sp Y 2 m w) = C := by
  have hT : Carried (fun σ => range σ ⊆ univ) (Td Y 2 w) :=
    (carried_any _).mono fun _ _ => subset_univ _
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_small U hU hcov hT)
  refine ⟨ev val (Sp Y 2 M w), eventually_atTop.2 ⟨M, fun m hm => ?_⟩⟩
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih, ← sub_eq_zero, ← map_sub, Sp_step, hw, map_zero, map_zero, add_zero]
    exact ev_d_small U val hco (hM m hm)

end Cocycle

end ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
