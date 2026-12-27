import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Nerve
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Triangulation

/-!
Dual cell partitions of a triangulated space: their closed nerves compute singular homology
(Pardon, arXiv:1309.2370, (5.0.1)–(5.0.2)).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

open CategoryTheory Finset
open scoped NNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

local instance (priority := high) dualOrder {X : Type} [TopologicalSpace X] (Q : Pieces X) :
    LinearOrder ↥Q.parts := nerveOrder Q

local instance (priority := high) dualDecEq {X : Type} [TopologicalSpace X] (Q : Pieces X) :
    DecidableEq ↥Q.parts := (nerveOrder Q).decidableEq

local instance (priority := high) dualPreorder {X : Type} [TopologicalSpace X] (Q : Pieces X) :
    Preorder ↥Q.parts := (nerveOrder Q).toPreorder

/-! ### The universal prism on ordered chains -/

section Prism

theorem omap_omap {W W' W'' : Type} (f : W → W') (g : W' → W'') (d : ℕ) (z : Ord W d) :
    omap g d (omap f d z) = omap (g ∘ f) d z := by
  have h : (omap g d).comp (omap f d) = omap (g ∘ f) d := by
    refine Finsupp.lhom_ext fun w a => ?_
    rw [LinearMap.comp_apply, omap_single, omap_single, omap_single]
    rfl
  exact LinearMap.congr_fun h z

theorem omap_id {W : Type} (d : ℕ) (z : Ord W d) : omap id d z = z := by
  have h : omap (id : W → W) d = LinearMap.id := by
    refine Finsupp.lhom_ext fun w a => ?_
    rw [omap_single, LinearMap.id_apply]
    rfl
  rw [h, LinearMap.id_apply]

def bottomMap (W : Type) (d : ℕ) : Ord W d →ₗ[ℚ] Ord (W × Bool) d := omap (fun w => (w, false)) d

def topMap (W : Type) (d : ℕ) : Ord W d →ₗ[ℚ] Ord (W × Bool) d := omap (fun w => (w, true)) d

def iota (d : ℕ) : Ord (Fin (d+1)) d := Finsupp.single id 1

def Qop (k : ℕ) (R : Ord (Fin (k+1) × Bool) (k+1)) (W : Type) :
    Ord W k →ₗ[ℚ] Ord (W × Bool) (k+1) :=
  Finsupp.linearCombination ℚ fun w : Fin (k+1) → W => omap (Prod.map w id) (k+1) R

def Pr : (d : ℕ) → Ord (Fin (d+1) × Bool) (d+1)
  | 0 => cone (0, false) 0 (topMap _ 0 (iota 0) - bottomMap _ 0 (iota 0))
  | d+1 => cone (0, false) (d+1)
      (topMap _ (d+1) (iota (d+1)) - bottomMap _ (d+1) (iota (d+1)) -
        Qop d (Pr d) _ (ob d (iota (d+1))))

def Qp (d : ℕ) (W : Type) : Ord W d →ₗ[ℚ] Ord (W × Bool) (d+1) := Qop d (Pr d) W

theorem Qp_single {W : Type} (d : ℕ) (w : Fin (d+1) → W) :
    Qp d W (Finsupp.single w 1) = omap (Prod.map w id) (d+1) (Pr d) := by
  rw [Qp, Qop, Finsupp.linearCombination_single, one_smul]

theorem omap_iota {W : Type} (d : ℕ) (w : Fin (d+1) → W) :
    omap w d (iota d) = Finsupp.single w 1 := by
  rw [iota, omap_single]
  rfl

theorem topMap_omap {W W' : Type} (f : W → W') (d : ℕ) (z : Ord W d) :
    topMap W' d (omap f d z) = omap (Prod.map f id) d (topMap W d z) := by
  unfold topMap
  rw [omap_omap, omap_omap]
  rfl

theorem bottomMap_omap {W W' : Type} (f : W → W') (d : ℕ) (z : Ord W d) :
    bottomMap W' d (omap f d z) = omap (Prod.map f id) d (bottomMap W d z) := by
  unfold bottomMap
  rw [omap_omap, omap_omap]
  rfl

theorem Qp_omap {W W' : Type} (f : W → W') (d : ℕ) (z : Ord W d) :
    Qp d W' (omap f d z) = omap (Prod.map f id) (d+1) (Qp d W z) := by
  have h : (Qp d W').comp (omap f d) = (omap (Prod.map f id) (d+1)).comp (Qp d W) := by
    refine Finsupp.lhom_ext fun w a => ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, omap_single, Qp_single, Qp_single, omap_omap]
    rfl
  exact LinearMap.congr_fun h z

theorem ob_Qp_zero (h : ob 0 (Pr 0) = topMap _ 0 (iota 0) - bottomMap _ 0 (iota 0))
    {W : Type} (z : Ord W 0) : ob 0 (Qp 0 W z) = topMap W 0 z - bottomMap W 0 z := by
  have e : (ob 0).comp (Qp 0 W) = topMap W 0 - bottomMap W 0 := by
    refine Finsupp.lhom_ext fun w a => ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.sub_apply, Qp_single, ob_omap, h, map_sub,
      ← topMap_omap, ← bottomMap_omap, omap_iota]
  exact LinearMap.congr_fun e z

theorem ob_Qp_succ (d : ℕ)
    (h : ob (d+1) (Pr (d+1)) = topMap _ (d+1) (iota (d+1)) - bottomMap _ (d+1) (iota (d+1)) -
      Qp d _ (ob d (iota (d+1))))
    {W : Type} (z : Ord W (d+1)) :
    ob (d+1) (Qp (d+1) W z) = topMap W (d+1) z - bottomMap W (d+1) z - Qp d W (ob d z) := by
  have e : (ob (d+1)).comp (Qp (d+1) W) =
      topMap W (d+1) - bottomMap W (d+1) - (Qp d W).comp (ob d) := by
    refine Finsupp.lhom_ext fun w a => ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      Qp_single, ob_omap, h, map_sub, map_sub, ← topMap_omap, ← bottomMap_omap, ← Qp_omap,
      ← ob_omap, omap_iota]
  exact LinearMap.congr_fun e z

theorem eps_top_bottom : eps 0 (topMap _ 0 (iota 0) - bottomMap _ 0 (iota 0)) = 0 := by
  unfold topMap bottomMap iota
  rw [omap_single, omap_single, map_sub, eps_single, eps_single, sub_self]

theorem ob_Pr_zero : ob 0 (Pr 0) = topMap _ 0 (iota 0) - bottomMap _ 0 (iota 0) := by
  rw [Pr, ob_cone_zero, eps_top_bottom, zero_smul, sub_zero]

theorem ob_Pr_succ (d : ℕ) :
    ob (d+1) (Pr (d+1)) = topMap _ (d+1) (iota (d+1)) - bottomMap _ (d+1) (iota (d+1)) -
      Qp d _ (ob d (iota (d+1))) := by
  induction d with
  | zero =>
    have hX : ob 0 (topMap _ 1 (iota 1) - bottomMap _ 1 (iota 1) - Qp 0 _ (ob 0 (iota 1))) = 0 := by
      rw [map_sub, map_sub, ob_Qp_zero ob_Pr_zero]
      unfold topMap bottomMap
      rw [ob_omap, ob_omap, sub_self]
    change ob 1 (cone (0, false) 1 (topMap _ 1 (iota 1) - bottomMap _ 1 (iota 1) -
      Qp 0 _ (ob 0 (iota 1)))) = _
    rw [ob_cone, hX, map_zero, sub_zero]
  | succ d ih =>
    have hX : ob (d+1) (topMap _ (d+2) (iota (d+2)) - bottomMap _ (d+2) (iota (d+2)) -
        Qp (d+1) _ (ob (d+1) (iota (d+2)))) = 0 := by
      rw [map_sub, map_sub, ob_Qp_succ d ih, ob_ob, map_zero, sub_zero]
      unfold topMap bottomMap
      rw [ob_omap, ob_omap, sub_self]
    change ob (d+2) (cone (0, false) (d+2) (topMap _ (d+2) (iota (d+2)) -
      bottomMap _ (d+2) (iota (d+2)) - Qp (d+1) _ (ob (d+1) (iota (d+2))))) = _
    rw [ob_cone, hX, map_zero, sub_zero]

end Prism

/-! ### The dual partition -/

variable {X : Type} [TopologicalSpace X] (T : Tri X)

/-- A vertex with the largest barycentric coordinate. -/
def topV (x : X) : T.V :=
  (exists_max_image univ (lam T x)
    ⟨(lam_supp_nonempty T x).choose, mem_univ _⟩).choose

theorem le_topV (x : X) (v : T.V) : lam T x v ≤ lam T x (topV T x) :=
  (exists_max_image univ (lam T x)
    ⟨(lam_supp_nonempty T x).choose, mem_univ _⟩).choose_spec.2 v (mem_univ v)

theorem card_V_pos (x : X) : (0:ℝ) < Fintype.card T.V :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨topV T x⟩)

theorem inv_card_le_topV (x : X) : (1:ℝ) / Fintype.card T.V ≤ lam T x (topV T x) := by
  rw [div_le_iff₀' (card_V_pos T x), ← lam_sum T x, ← nsmul_eq_mul, ← Finset.card_univ]
  exact sum_le_card_nsmul _ _ _ fun v _ => le_topV T x v

theorem topV_pos (x : X) : 0 < lam T x (topV T x) :=
  lt_of_lt_of_le (div_pos one_pos (card_V_pos T x)) (inv_card_le_topV T x)

def cell (v : T.V) : Set X := {x | topV T x = v}

/-- The partition into dual cells. -/
def dual : Pieces X where
  parts := by
    classical
    exact univ.image (cell T)
  pairwiseDisjoint := by
    classical
    intro E hE F hF hne
    obtain ⟨v, _, rfl⟩ := mem_image.1 hE
    obtain ⟨w, _, rfl⟩ := mem_image.1 hF
    refine Set.disjoint_left.2 fun x hx hy => hne ?_
    have : v = w := hx.symm.trans hy
    rw [this]
  covers x := by
    classical
    exact ⟨cell T (topV T x), mem_image_of_mem _ (mem_univ _), rfl⟩

def pc (v : T.V) : ↥(dual T).parts :=
  ⟨cell T v, by
    classical
    exact mem_image_of_mem _ (mem_univ v)⟩

theorem label_dual (x : X) : Shadow.label (dual T) x = pc T (topV T x) := by
  refine Subtype.ext ?_
  by_contra h
  have h1 := (Shadow.label (dual T) x).2
  have h2 := (pc T (topV T x)).2
  have hx1 : x ∈ (Shadow.label (dual T) x).val := ((dual T).covers x).choose_spec.2
  have hx2 : x ∈ (pc T (topV T x)).val := rfl
  exact Set.disjoint_left.1 ((dual T).pairwiseDisjoint h1 h2 h) hx1 hx2

theorem exists_vt (E : ↥(dual T).parts) : ∃ v, cell T v = E.val := by
  classical
  have h : E.val ∈ univ.image (cell T) := E.2
  obtain ⟨v, _, hv⟩ := mem_image.1 h
  exact ⟨v, hv⟩

def vt (E : ↥(dual T).parts) : T.V := (exists_vt T E).choose

theorem pc_vt (E : ↥(dual T).parts) : pc T (vt T E) = E :=
  Subtype.ext (exists_vt T E).choose_spec

theorem vt_pc_topV (x : X) : vt T (pc T (topV T x)) = topV T x := by
  have h : cell T (vt T (pc T (topV T x))) = cell T (topV T x) :=
    congrArg Subtype.val (pc_vt T (pc T (topV T x)))
  have hx : x ∈ cell T (topV T x) := rfl
  rw [← h] at hx
  exact hx.symm

theorem lam_vt_pos {E : ↥(dual T).parts} {x : X} (h : x ∈ closure E.val) :
    0 < lam T x (vt T E) := by
  have e : E.val = cell T (vt T E) := (exists_vt T E).choose_spec.symm
  rw [e] at h
  have hsub : cell T (vt T E) ⊆ {y | lam T y (topV T x) ≤ lam T y (vt T E)} := by
    intro y hy
    have hy' : topV T y = vt T E := hy
    rw [Set.mem_setOf_eq, ← hy']
    exact le_topV T y _
  have hcl : IsClosed {y | lam T y (topV T x) ≤ lam T y (vt T E)} :=
    isClosed_le ((continuous_apply _).comp (continuous_lam T))
      ((continuous_apply _).comp (continuous_lam T))
  exact lt_of_lt_of_le (topV_pos T x) (closure_minimal hsub hcl h)

/-! ### Points with prescribed coordinates -/

def pt (w : T.V → ℝ) (h : w ∈ realSet T.F) : X := T.e.symm ⟨w, h⟩

theorem lam_pt (w : T.V → ℝ) (h : w ∈ realSet T.F) : lam T (pt T w h) = w := by
  unfold lam pt
  rw [T.e.apply_symm_apply]

theorem pt_lam (x : X) (h : lam T x ∈ realSet T.F) : pt T (lam T x) h = x := by
  unfold pt
  exact T.e.symm_apply_apply x

def bvec (A : Finset T.V) : T.V → ℝ := fun v => if v ∈ A then (A.card : ℝ)⁻¹ else 0

theorem bvec_mem {A : Finset T.V} (hA : A ∈ T.F) (hne : A.Nonempty) : bvec T A ∈ realSet T.F := by
  have hc : (0:ℝ) < A.card := Nat.cast_pos.2 (card_pos.2 hne)
  refine ⟨fun v => ?_, ?_, ?_⟩
  · unfold bvec
    split
    · exact inv_nonneg.2 hc.le
    · exact le_rfl
  · unfold bvec
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  · have : supp (bvec T A) = A := by
      ext v
      rw [mem_supp]
      unfold bvec
      split
      · rename_i h
        simp only [h, iff_true]
        exact inv_ne_zero hc.ne'
      · rename_i h
        simp [h]
    rw [this]
    exact hA

theorem bary_closure {A : Finset T.V} (hA : A ∈ T.F) (hne : A.Nonempty) {v : T.V} (hv : v ∈ A) :
    pt T (bvec T A) (bvec_mem T hA hne) ∈ closure (cell T v) := by
  classical
  have hc : (0:ℝ) < A.card := Nat.cast_pos.2 (card_pos.2 hne)
  set a : ℕ → ℝ := fun n => (1/2)^(n+1) with ha
  have ha0 : ∀ n, 0 < a n := fun n => by positivity
  have ha1 : ∀ n, a n < 1 := fun n => pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
  set w : ℕ → T.V → ℝ := fun n u => (1 - a n) * bvec T A u + a n * (if u = v then 1 else 0)
    with hw
  have hb := bvec_mem T hA hne
  have hmem : ∀ n, w n ∈ realSet T.F := by
    intro n
    have h1 : 0 ≤ 1 - a n := by linarith [ha1 n]
    refine ⟨fun u => add_nonneg (mul_nonneg h1 (hb.1 u))
      (mul_nonneg (ha0 n).le (by split <;> norm_num)), ?_, ?_⟩
    · simp only [hw]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hb.2.1, sum_ite_eq' univ v]
      simp
    · have : supp (w n) ⊆ A := by
        intro u hu
        by_contra h
        apply mem_supp.1 hu
        have huv : u ≠ v := fun e => h (e ▸ hv)
        simp only [hw, bvec, if_neg h, if_neg huv, mul_zero, add_zero]
      exact T.down A hA _ this
  have hcell : ∀ n, pt T (w n) (hmem n) ∈ cell T v := by
    intro n
    set x := pt T (w n) (hmem n) with hx
    have hl : lam T x = w n := lam_pt T _ _
    change topV T x = v
    by_contra h
    have h1 := le_topV T x v
    rw [hl] at h1
    have h2 : w n (topV T x) < w n v := by
      have e1 : w n v = (1 - a n) * (A.card : ℝ)⁻¹ + a n := by
        simp only [hw, bvec, if_pos hv, if_true, mul_one]
      have e2 : w n (topV T x) ≤ (1 - a n) * (A.card : ℝ)⁻¹ := by
        simp only [hw, if_neg h, mul_zero, add_zero]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [ha1 n])
        unfold bvec
        split
        · exact le_rfl
        · exact inv_nonneg.2 hc.le
      rw [e1]
      exact lt_of_le_of_lt e2 (lt_add_of_pos_right _ (ha0 n))
    exact absurd h1 (not_le.2 h2)
  have htend : Filter.Tendsto (fun n => pt T (w n) (hmem n)) Filter.atTop
      (nhds (pt T (bvec T A) hb)) := by
    refine (T.e.symm.continuous.tendsto _).comp ?_
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun u => ?_)
    have hat : Filter.Tendsto a Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)
    have h := ((hat.const_sub 1).mul_const (bvec T A u)).add
      (hat.mul_const (if u = v then (1:ℝ) else 0))
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using h
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hcell)

theorem meet_of_face {A : Finset T.V} (hA : A ∈ T.F) (hne : A.Nonempty) :
    ∃ x : X, ∀ v ∈ A, x ∈ closure (pc T v).val :=
  ⟨_, fun _ hv => bary_closure T hA hne hv⟩

/-- Vertex sets contained in a face. -/
def PhiT (s : Set T.V) : Prop := ∃ A ∈ T.F, s ⊆ (A : Set T.V)

theorem PhiT_mono (s t : Set T.V) (h : s ⊆ t) (ht : PhiT T t) : PhiT T s := by
  obtain ⟨A, hA, hs⟩ := ht
  exact ⟨A, hA, h.trans hs⟩

theorem image_face {d : ℕ} {g : Fin (d+1) → T.V} (h : PhiT T (Set.range g)) :
    univ.image g ∈ T.F := by
  obtain ⟨A, hA, hs⟩ := h
  refine T.down A hA _ fun v hv => ?_
  obtain ⟨i, _, rfl⟩ := mem_image.1 hv
  exact hs (Set.mem_range_self i)

/-! ### Affine singular simplices -/

def coords {d : ℕ} (g : Fin (d+1) → T.V) (t : Pt d) : T.V → ℝ :=
  fun v => ∑ i : Fin (d+1), if g i = v then ((t.val i : ℝ≥0) : ℝ) else 0

theorem coords_nonneg {d : ℕ} (g : Fin (d+1) → T.V) (t : Pt d) (v : T.V) : 0 ≤ coords T g t v :=
  sum_nonneg fun i _ => by
    split
    · exact NNReal.coe_nonneg _
    · exact le_rfl

theorem sum_coords {d : ℕ} (g : Fin (d+1) → T.V) (t : Pt d) : ∑ v, coords T g t v = 1 := by
  unfold coords
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  have h : ∑ i : Fin (d+1), t.val i = 1 := t.property
  exact_mod_cast h

theorem coords_ne_zero {d : ℕ} {g : Fin (d+1) → T.V} {t : Pt d} {v : T.V}
    (h : coords T g t v ≠ 0) : v ∈ univ.image g := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  split at hi
  · rename_i e
    exact mem_image.2 ⟨i, mem_univ i, e⟩
  · exact absurd rfl hi

theorem continuous_coords {d : ℕ} (g : Fin (d+1) → T.V) : Continuous (coords T g) := by
  refine continuous_pi fun v => continuous_finset_sum _ fun i _ => ?_
  split
  · exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)
  · exact continuous_const

theorem coords_mem {d : ℕ} (g : Fin (d+1) → T.V) (hg : univ.image g ∈ T.F) (t : Pt d) :
    coords T g t ∈ realSet T.F :=
  ⟨coords_nonneg T g t, sum_coords T g t,
    T.down _ hg _ fun _ hv => coords_ne_zero T (mem_supp.1 hv)⟩

def affS {d : ℕ} (g : Fin (d+1) → T.V) (hg : univ.image g ∈ T.F) : C(Pt d, X) where
  toFun t := pt T (coords T g t) (coords_mem T g hg t)
  continuous_toFun := by
    refine T.e.symm.continuous.comp (Continuous.subtype_mk (continuous_coords T g) _)

theorem lam_affS {d : ℕ} (g : Fin (d+1) → T.V) (hg : univ.image g ∈ T.F) (t : Pt d) :
    lam T (affS T g hg t) = coords T g t := lam_pt T _ _

theorem coords_coface {d : ℕ} (g : Fin (d+2) → T.V) (i : Fin (d+2)) (t : Pt d) :
    coords T g (coface d i t) = coords T (g ∘ i.succAbove) t := by
  funext v
  unfold coords
  have h : ∀ j : Fin (d+2), (((coface d i t).val j : ℝ≥0) : ℝ) =
      ∑ l : Fin (d+1), if i.succAbove l = j then ((t.val l : ℝ≥0) : ℝ) else 0 := by
    intro j
    rw [coface_val, NNReal.coe_sum]
    refine sum_congr rfl fun l _ => ?_
    split <;> simp
  simp only [h]
  have h2 : ∀ j : Fin (d+2),
      (if g j = v then ∑ l : Fin (d+1), if i.succAbove l = j then ((t.val l : ℝ≥0) : ℝ) else 0
        else 0) =
      ∑ l : Fin (d+1), if i.succAbove l = j then
        (if g j = v then ((t.val l : ℝ≥0) : ℝ) else 0) else 0 := by
    intro j
    by_cases hj : g j = v
    · simp only [if_pos hj]
    · simp only [if_neg hj, ite_self, sum_const_zero]
  rw [sum_congr rfl (fun j _ => h2 j), sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_ite_eq univ (i.succAbove l)]
  simp only [mem_univ, if_true, Function.comp_apply]

theorem coords_vertex {d : ℕ} (g : Fin (d+1) → T.V) (i : Fin (d+1)) :
    coords T g (Shadow.vertex d i) = Pi.single (g i) 1 := by
  funext v
  unfold coords
  have h : ∀ j : Fin (d+1), ((((Shadow.vertex d i).val j : ℝ≥0)) : ℝ) = if j = i then 1 else 0 := by
    intro j
    change ((if j = i then (1:ℝ≥0) else 0 : ℝ≥0) : ℝ) = _
    split <;> simp
  simp only [h]
  rw [sum_eq_single i]
  · rw [Pi.single_apply]
    simp [eq_comm]
  · intro j _ hj
    simp [hj]
  · simp

def affChain (d : ℕ) : Ord T.V d →ₗ[ℚ] singularChain ℚ X d := by
  classical
  exact Finsupp.linearCombination ℚ fun g : Fin (d+1) → T.V =>
    if h : univ.image g ∈ T.F then single ℚ (affS T g h) 1 else 0

theorem affChain_single {d : ℕ} (g : Fin (d+1) → T.V) (h : univ.image g ∈ T.F) :
    affChain T d (Finsupp.single g 1) = single ℚ (affS T g h) 1 := by
  classical
  unfold affChain
  refine (Finsupp.linearCombination_single ℚ 1 g).trans ?_
  rw [one_smul, dif_pos h]

theorem affS_coface {d : ℕ} (g : Fin (d+2) → T.V) (hg : univ.image g ∈ T.F) (i : Fin (d+2))
    (hg' : univ.image (g ∘ i.succAbove) ∈ T.F) :
    (affS T g hg).comp (coface d i) = affS T (g ∘ i.succAbove) hg' := by
  refine ContinuousMap.ext fun t => ?_
  change pt T (coords T g (coface d i t)) _ = pt T (coords T (g ∘ i.succAbove) t) _
  unfold pt
  exact congrArg T.e.symm (Subtype.ext (coords_coface T g i t))

theorem bd_affChain (d : ℕ) {z : Ord T.V (d+1)} (hz : z ∈ InF (PhiT T) (d+1)) :
    bd ℚ d (affChain T (d+1) z) = affChain T d (ob d z) := by
  refine eq_on_InF (f := (bd ℚ d).comp (affChain T (d+1)))
    (g := (affChain T d).comp (ob d)) (fun g hg => ?_) hz
  have h := image_face T hg
  have h' : ∀ i : Fin (d+2), univ.image (g ∘ i.succAbove) ∈ T.F := fun i => by
    refine T.down _ h _ fun v hv => ?_
    obtain ⟨j, _, rfl⟩ := mem_image.1 hv
    exact mem_image_of_mem _ (mem_univ _)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, affChain_single T g h, bd_single, ob_single,
    map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, affChain_single T _ (h' i), affS_coface T g h i (h' i)]

theorem lab_affS {d : ℕ} (g : Fin (d+1) → T.V) (hg : univ.image g ∈ T.F) :
    lab (dual T) d (affS T g hg) = pc T ∘ g := by
  funext i
  change Shadow.label (dual T) (affS T g hg (Shadow.vertex d i)) = pc T (g i)
  rw [label_dual]
  congr 1
  set x := affS T g hg (Shadow.vertex d i) with hx
  have hl : lam T x = Pi.single (g i) 1 := by rw [hx, lam_affS, coords_vertex]
  have h := topV_pos T x
  rw [hl, Pi.single_apply] at h
  split at h
  · rename_i e
    exact e
  · exact absurd h (lt_irrefl _)

theorem nu_affChain (d : ℕ) {z : Ord T.V d} (hz : z ∈ InF (PhiT T) d) :
    nu (dual T) d (affChain T d z) = alt (dual T) d (omap (pc T) d z) := by
  refine eq_on_InF (f := (nu (dual T) d).comp (affChain T d))
    (g := (alt (dual T) d).comp (omap (pc T) d)) (fun g hg => ?_) hz
  have h := image_face T hg
  rw [LinearMap.comp_apply, LinearMap.comp_apply, affChain_single T g h, nu_single,
    simplexImage_alt1, omap_single, alt_single, lab_affS]

theorem affChain_small (d : ℕ) {z : Ord T.V d} (hz : z ∈ InF (PhiT T) d) :
    affChain T d z ∈ Sm ℚ (Vset (dual T)) d := by
  refine InF_le ((Sm ℚ (Vset (dual T)) d).comap (affChain T d)) (fun g hg => ?_) hz
  have h := image_face T hg
  have hne : (univ.image g).Nonempty := ⟨g 0, mem_image_of_mem _ (mem_univ _)⟩
  rw [Submodule.mem_comap, affChain_single T g h]
  refine Submodule.subset_span ⟨affS T g h,
    ⟨pt T (bvec T _) (bvec_mem T h hne), ?_⟩, rfl⟩
  rintro _ ⟨t, rfl⟩
  change _ ∈ closure (Shadow.label (dual T) (affS T g h t)).val
  rw [label_dual]
  have hpos := topV_pos T (affS T g h t)
  have hmem : topV T (affS T g h t) ∈ univ.image g := by
    refine coords_ne_zero T (t := t) ?_
    rw [← lam_affS T g h t]
    exact hpos.ne'
  exact bary_closure T h hne hmem

/-! ### Surjectivity -/

theorem mk_cycle_zero (s : singularChain ℚ X 0) :
    ∃ a : (singularChainComplex ℚ X).cycles 0, (singularChainComplex ℚ X).iCycles 0 a = s := by
  have h : (singularChainComplex ℚ X).d 0 0 = 0 :=
    (singularChainComplex ℚ X).shape 0 0 (by simp)
  obtain ⟨a, ha⟩ : ∃ a : (singularChainComplex ℚ X).cycles 0,
      (singularChainComplex ℚ X).iCycles 0 a = s := by
    refine ⟨(singularChainComplex ℚ X).cyclesMk s 0 (by simp) ?_,
      (singularChainComplex ℚ X).i_cyclesMk _ _ _ _⟩
    rw [h]
    rfl
  exact ⟨a, ha⟩

theorem mk_cycle_succ (k : ℕ) (s : singularChain ℚ X (k+1)) (hs : bd ℚ k s = 0) :
    ∃ a : (singularChainComplex ℚ X).cycles (k+1),
      (singularChainComplex ℚ X).iCycles (k+1) a = s :=
  ⟨(singularChainComplex ℚ X).cyclesMk s k (by simp) hs,
    (singularChainComplex ℚ X).i_cyclesMk _ _ _ _⟩

theorem vt_InF (d : ℕ) {w : Ord ↥(dual T).parts d} (hw : w ∈ InF (Phi (dual T)) d) :
    omap (vt T) d w ∈ InF (PhiT T) d := by
  refine omap_InF (vt T) (fun d g hg => ?_) d hw
  obtain ⟨x, hx⟩ := hg
  refine ⟨supp (lam T x), lam_supp T x, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact mem_supp.2 (lam_vt_pos T (hx _ (Set.mem_range_self i))).ne'

theorem pc_InF (d : ℕ) {z : Ord T.V d} (hz : z ∈ InF (PhiT T) d) :
    omap (pc T) d z ∈ InF (Phi (dual T)) d := by
  refine omap_InF (pc T) (fun d g hg => ?_) d hz
  obtain ⟨A, hA, hs⟩ := hg
  obtain ⟨x, hx⟩ := meet_of_face T hA ⟨g 0, hs (Set.mem_range_self 0)⟩
  refine ⟨x, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hx _ (hs (Set.mem_range_self i))

theorem dual_surj (d : ℕ) (c : NerveGroup ℚ (dual T) d) (hc : c ∈ cyc (dual T) d) :
    ∃ a : (singularChainComplex ℚ X).cycles d,
      Shadow.Small (dual T) d a ∧ Shadow.nerveImage (dual T) d a = c := by
  set z := omap (vt T) d (beta (dual T) d c) with hz
  have hzm : z ∈ InF (PhiT T) d := vt_InF T d (beta_mem (dual T) d c)
  have hex : ∃ a : (singularChainComplex ℚ X).cycles d,
      (singularChainComplex ℚ X).iCycles d a = affChain T d z := by
    cases d with
    | zero => exact mk_cycle_zero _
    | succ k =>
      refine mk_cycle_succ k _ ?_
      rw [bd_affChain T k hzm, hz, ob_omap, ob_beta_cyc (dual T) k hc, map_zero, map_zero]
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ?_, ?_⟩
  · rw [ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.small_iff,
      ha]
    exact affChain_small T d hzm
  · change nu (dual T) d ((singularChainComplex ℚ X).iCycles d a) = c
    rw [ha, nu_affChain T d hzm, hz, omap_omap]
    have e : pc T ∘ vt T = id := funext (pc_vt T)
    rw [e, omap_id, alt_beta]

/-! ### Fine simplices and the prism -/

/-- A singular simplex of small diameter in barycentric coordinates. -/
def Nice {d : ℕ} (σ : C(Pt d, X)) : Prop :=
  ∀ t t' : Pt d, ∀ v, |lam T (σ t) v - lam T (σ t') v| < 1 / Fintype.card T.V

def gs {d : ℕ} (σ : C(Pt d, X)) : Fin (d+1) → T.V := fun i => topV T (σ (Shadow.vertex d i))

theorem nice_pos {d : ℕ} {σ : C(Pt d, X)} (h : Nice T σ) (t t' : Pt d) :
    0 < lam T (σ t') (topV T (σ t)) := by
  have h1 := inv_card_le_topV T (σ t)
  have h2 := (abs_lt.1 (h t t' (topV T (σ t)))).2
  linarith

theorem gs_mem_supp {d : ℕ} {σ : C(Pt d, X)} (h : Nice T σ) (t : Pt d) :
    univ.image (gs T σ) ⊆ supp (lam T (σ t)) := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_image.1 hv
  exact mem_supp.2 (nice_pos T h _ t).ne'

theorem gs_face {d : ℕ} {σ : C(Pt d, X)} (h : Nice T σ) : univ.image (gs T σ) ∈ T.F :=
  T.down _ (lam_supp T (σ (Shadow.vertex d 0))) _ (gs_mem_supp T h _)

theorem nice_coface {d : ℕ} {σ : C(Pt (d+1), X)} (h : Nice T σ) (i : Fin (d+2)) :
    Nice T (σ.comp (coface d i)) := fun t t' v => h (coface d i t) (coface d i t') v

theorem gs_coface {d : ℕ} (σ : C(Pt (d+1), X)) (i : Fin (d+2)) :
    gs T (σ.comp (coface d i)) = gs T σ ∘ i.succAbove := by
  funext j
  change topV T (σ (coface d i (Shadow.vertex d j))) = gs T σ (i.succAbove j)
  rw [coface_vertex]
  rfl

theorem nice_small {d : ℕ} {σ : C(Pt d, X)} (h : Nice T σ) :
    ∃ x : X, ∀ t, x ∈ closure (Shadow.label (dual T) (σ t)).val := by
  set A := supp (lam T (σ (Shadow.vertex d 0))) with hA
  have hAF : A ∈ T.F := lam_supp T _
  have hne : A.Nonempty := lam_supp_nonempty T _
  refine ⟨pt T (bvec T A) (bvec_mem T hAF hne), fun t => ?_⟩
  rw [label_dual]
  exact bary_closure T hAF hne (mem_supp.2 (nice_pos T h t _).ne')

def hvec {d : ℕ} (σ : C(Pt d, X)) (s : Pt d) (τ : ℝ) : T.V → ℝ :=
  (1 - τ) • lam T (σ s) + τ • coords T (gs T σ) s

theorem hvec_mem {d : ℕ} {σ : C(Pt d, X)} (h : Nice T σ) (s : Pt d) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) : hvec T σ s τ ∈ realSet T.F := by
  have h1' : 0 ≤ 1 - τ := by linarith
  refine ⟨fun v => add_nonneg (mul_nonneg h1' (lam_nonneg _ _ _))
    (mul_nonneg h0 (coords_nonneg _ _ _ _)), ?_, ?_⟩
  · simp only [hvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, lam_sum, sum_coords]
    ring
  · refine T.down _ (lam_supp T (σ s)) _ fun v hv => ?_
    by_contra hn
    apply mem_supp.1 hv
    have e1 : lam T (σ s) v = 0 := by
      by_contra e
      exact hn (mem_supp.2 e)
    have e2 : coords T (gs T σ) s v = 0 := by
      by_contra e
      exact hn (gs_mem_supp T h s (coords_ne_zero T e))
    simp only [hvec, Pi.add_apply, Pi.smul_apply, e1, e2, smul_zero, add_zero]

/-- Barycentric position of the base point of a prism simplex. -/
def baseS {d k : ℕ} (u : Fin (k+1) → Fin (d+1) × Bool) : C(Pt k, Pt d) :=
  affSimp (fun m => Shadow.vertex d (u m).1)

/-- Height of a point in a prism simplex. -/
def height {d k : ℕ} (u : Fin (k+1) → Fin (d+1) × Bool) (t : Pt k) : ℝ :=
  ∑ m : Fin (k+1), if (u m).2 then ((t.val m : ℝ≥0) : ℝ) else 0

theorem height_nonneg {d k : ℕ} (u : Fin (k+1) → Fin (d+1) × Bool) (t : Pt k) :
    0 ≤ height u t :=
  sum_nonneg fun m _ => by
    split
    · exact NNReal.coe_nonneg _
    · exact le_rfl

theorem sum_val {k : ℕ} (t : Pt k) : ∑ m : Fin (k+1), ((t.val m : ℝ≥0) : ℝ) = 1 := by
  have h : ∑ i : Fin (k+1), t.val i = 1 := t.property
  exact_mod_cast h

theorem height_le_one {d k : ℕ} (u : Fin (k+1) → Fin (d+1) × Bool) (t : Pt k) :
    height u t ≤ 1 := by
  rw [← sum_val t]
  refine sum_le_sum fun m _ => ?_
  split
  · exact le_rfl
  · exact NNReal.coe_nonneg _

theorem continuous_height {d k : ℕ} (u : Fin (k+1) → Fin (d+1) × Bool) :
    Continuous (height u) := by
  refine continuous_finset_sum _ fun m _ => ?_
  split
  · exact NNReal.continuous_coe.comp ((continuous_apply m).comp continuous_subtype_val)
  · exact continuous_const

def Ks {d k : ℕ} (σ : C(Pt d, X)) (h : Nice T σ) (u : Fin (k+1) → Fin (d+1) × Bool) :
    C(Pt k, X) where
  toFun t := pt T (hvec T σ (baseS u t) (height u t))
    (hvec_mem T h _ (height_nonneg u t) (height_le_one u t))
  continuous_toFun := by
    refine T.e.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    unfold hvec
    refine Continuous.add ?_ ?_
    · exact (continuous_const.sub (continuous_height u)).smul
        ((continuous_lam T).comp (σ.continuous.comp (baseS u).continuous))
    · exact (continuous_height u).smul
        ((continuous_coords T _).comp (baseS u).continuous)

theorem pt_congr {w w' : T.V → ℝ} (e : w = w') (h : w ∈ realSet T.F) (h' : w' ∈ realSet T.F) :
    pt T w h = pt T w' h' := by
  subst e
  rfl

theorem baseS_coface {d k : ℕ} (u : Fin (k+2) → Fin (d+1) × Bool) (i : Fin (k+2)) (t : Pt k) :
    baseS u (coface k i t) = baseS (u ∘ i.succAbove) t :=
  DFunLike.congr_fun (affSimp_comp_coface (fun m => Shadow.vertex d (u m).1) i) t

theorem height_coface {d k : ℕ} (u : Fin (k+2) → Fin (d+1) × Bool) (i : Fin (k+2)) (t : Pt k) :
    height u (coface k i t) = height (u ∘ i.succAbove) t := by
  unfold height
  have h : ∀ j : Fin (k+2), (((coface k i t).val j : ℝ≥0) : ℝ) =
      ∑ l : Fin (k+1), if i.succAbove l = j then ((t.val l : ℝ≥0) : ℝ) else 0 := by
    intro j
    rw [coface_val, NNReal.coe_sum]
    refine sum_congr rfl fun l _ => ?_
    split <;> simp
  have h2 : ∀ j : Fin (k+2), (if (u j).2 then (((coface k i t).val j : ℝ≥0) : ℝ) else 0) =
      ∑ l : Fin (k+1), if i.succAbove l = j then
        (if (u j).2 then ((t.val l : ℝ≥0) : ℝ) else 0) else 0 := by
    intro j
    rw [h]
    by_cases hj : (u j).2 = true
    · simp only [if_pos hj]
    · simp only [if_neg hj, ite_self, sum_const_zero]
  rw [sum_congr rfl (fun j _ => h2 j), sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_ite_eq univ (i.succAbove l)]
  simp only [mem_univ, if_true, Function.comp_apply]

theorem Ks_coface {d k : ℕ} (σ : C(Pt d, X)) (h : Nice T σ)
    (u : Fin (k+2) → Fin (d+1) × Bool) (i : Fin (k+2)) :
    (Ks T σ h u).comp (coface k i) = Ks T σ h (u ∘ i.succAbove) := by
  refine ContinuousMap.ext fun t => ?_
  refine pt_congr T ?_ _ _
  rw [baseS_coface, height_coface]

theorem baseS_map {d k : ℕ} (i : Fin (d+2)) (u : Fin (k+1) → Fin (d+1) × Bool) (t : Pt k) :
    baseS (Prod.map i.succAbove id ∘ u) t = coface d i (baseS u t) := by
  have e : (fun m => Shadow.vertex (d+1) ((Prod.map i.succAbove id ∘ u) m).1) =
      fun m => coface d i (Shadow.vertex d (u m).1) := by
    funext m
    rw [coface_vertex]
    rfl
  unfold baseS
  rw [e]
  exact (DFunLike.congr_fun (coface_comp_affSimp (fun m => Shadow.vertex d (u m).1) i) t).symm

theorem Ks_face {d k : ℕ} (σ : C(Pt (d+1), X)) (h : Nice T σ) (i : Fin (d+2))
    (u : Fin (k+1) → Fin (d+1) × Bool) :
    Ks T (σ.comp (coface d i)) (nice_coface T h i) u = Ks T σ h (Prod.map i.succAbove id ∘ u) := by
  refine ContinuousMap.ext fun t => ?_
  refine pt_congr T ?_ _ _
  have e1 : height (Prod.map i.succAbove id ∘ u) t = height u t := rfl
  rw [e1, baseS_map]
  unfold hvec
  rw [gs_coface, coords_coface]
  rfl

def kpush {d : ℕ} (σ : C(Pt d, X)) (h : Nice T σ) (k : ℕ) :
    Ord (Fin (d+1) × Bool) k →ₗ[ℚ] singularChain ℚ X k :=
  Finsupp.linearCombination ℚ fun u : Fin (k+1) → Fin (d+1) × Bool => single ℚ (Ks T σ h u) 1

theorem kpush_single {d k : ℕ} (σ : C(Pt d, X)) (h : Nice T σ)
    (u : Fin (k+1) → Fin (d+1) × Bool) :
    kpush T σ h k (Finsupp.single u 1) = single ℚ (Ks T σ h u) 1 := by
  unfold kpush
  exact (Finsupp.linearCombination_single ℚ 1 u).trans (one_smul _ _)

theorem bd_kpush {d k : ℕ} (σ : C(Pt d, X)) (h : Nice T σ) (z : Ord (Fin (d+1) × Bool) (k+1)) :
    bd ℚ k (kpush T σ h (k+1) z) = kpush T σ h k (ob k z) := by
  have e : (bd ℚ k).comp (kpush T σ h (k+1)) = (kpush T σ h k).comp (ob k) := by
    refine Finsupp.lhom_ext fun u a => ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, kpush_single, bd_single, ob_single, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, kpush_single, Ks_coface]
  exact LinearMap.congr_fun e z

theorem kpush_face {d k : ℕ} (σ : C(Pt (d+1), X)) (h : Nice T σ) (i : Fin (d+2))
    (z : Ord (Fin (d+1) × Bool) k) :
    kpush T (σ.comp (coface d i)) (nice_coface T h i) k z =
      kpush T σ h k (omap (Prod.map i.succAbove id) k z) := by
  have e : kpush T (σ.comp (coface d i)) (nice_coface T h i) k =
      (kpush T σ h k).comp (omap (Prod.map i.succAbove id) k) := by
    refine Finsupp.lhom_ext fun u a => ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, omap_single, kpush_single, kpush_single, Ks_face]
  exact LinearMap.congr_fun e z

def prism (d : ℕ) : singularChain ℚ X d →ₗ[ℚ] singularChain ℚ X (d+1) := by
  classical
  exact Finsupp.linearCombination ℚ fun σ : C(Pt d, X) =>
    if h : Nice T σ then kpush T σ h (d+1) (Pr d) else 0

theorem prism_single {d : ℕ} (σ : C(Pt d, X)) (h : Nice T σ) :
    prism T d (single ℚ σ 1) = kpush T σ h (d+1) (Pr d) := by
  classical
  unfold prism
  refine (Finsupp.linearCombination_single ℚ 1 σ).trans ?_
  rw [one_smul, dif_pos h]

/-- The ordered chain of top vertices. -/
def tauMap (d : ℕ) : singularChain ℚ X d →ₗ[ℚ] Ord T.V d :=
  Finsupp.lmapDomain ℚ ℚ (fun σ : C(Pt d, X) => gs T σ)

theorem tauMap_single {d : ℕ} (σ : C(Pt d, X)) :
    tauMap T d (single ℚ σ 1) = Finsupp.single (gs T σ) 1 := by
  unfold tauMap
  exact (Finsupp.lmapDomain_apply ℚ ℚ _ _).trans Finsupp.mapDomain_single

theorem Ks_top {d : ℕ} (σ : C(Pt d, X)) (h : Nice T σ) :
    Ks T σ h (fun j => (j, true)) = affS T (gs T σ) (gs_face T h) := by
  refine ContinuousMap.ext fun t => ?_
  refine pt_congr T ?_ _ _
  have e1 : baseS (fun j : Fin (d+1) => (j, true)) t = t :=
    DFunLike.congr_fun (affSimp_vertices d) t
  have e2 : height (fun j : Fin (d+1) => (j, true)) t = 1 := by
    unfold height
    simp only [if_true]
    exact sum_val t
  rw [e1, e2]
  simp only [hvec, sub_self, zero_smul, zero_add, one_smul]

theorem Ks_bottom {d : ℕ} (σ : C(Pt d, X)) (h : Nice T σ) :
    Ks T σ h (fun j => (j, false)) = σ := by
  refine ContinuousMap.ext fun t => ?_
  have e1 : baseS (fun j : Fin (d+1) => (j, false)) t = t :=
    DFunLike.congr_fun (affSimp_vertices d) t
  have e2 : height (fun j : Fin (d+1) => (j, false)) t = 0 := by
    unfold height
    exact sum_eq_zero fun _ _ => rfl
  have e3 : hvec T σ (baseS (fun j : Fin (d+1) => (j, false)) t)
      (height (fun j : Fin (d+1) => (j, false)) t) = lam T (σ t) := by
    rw [e1, e2]
    simp only [hvec, sub_zero, one_smul, zero_smul, add_zero]
  have hm : lam T (σ t) ∈ realSet T.F := (T.e (σ t)).2
  exact (pt_congr T e3 _ hm).trans (pt_lam T _ hm)

theorem kpush_top {d : ℕ} (σ : C(Pt d, X)) (h : Nice T σ) :
    kpush T σ h d (topMap _ d (iota d)) = affChain T d (tauMap T d (single ℚ σ 1)) := by
  unfold topMap iota
  rw [omap_single, kpush_single, tauMap_single, affChain_single T _ (gs_face T h)]
  exact congrArg (fun f => single ℚ f 1) (Ks_top T σ h)

theorem kpush_bottom {d : ℕ} (σ : C(Pt d, X)) (h : Nice T σ) :
    kpush T σ h d (bottomMap _ d (iota d)) = single ℚ σ 1 := by
  unfold bottomMap iota
  rw [omap_single, kpush_single]
  exact congrArg (fun f => single ℚ f 1) (Ks_bottom T σ h)

theorem prism_zero {σ : C(Pt 0, X)} (h : Nice T σ) :
    bd ℚ 0 (prism T 0 (single ℚ σ 1)) =
      affChain T 0 (tauMap T 0 (single ℚ σ 1)) - single ℚ σ 1 := by
  rw [prism_single T σ h, bd_kpush, ob_Pr_zero, map_sub, kpush_top, kpush_bottom]

theorem prism_succ {d : ℕ} {σ : C(Pt (d+1), X)} (h : Nice T σ) :
    bd ℚ (d+1) (prism T (d+1) (single ℚ σ 1)) =
      affChain T (d+1) (tauMap T (d+1) (single ℚ σ 1)) - single ℚ σ 1 -
        prism T d (bd ℚ d (single ℚ σ 1)) := by
  rw [prism_single T σ h, bd_kpush, ob_Pr_succ, map_sub, map_sub, kpush_top, kpush_bottom]
  congr 1
  have hob : ob d (iota (d+1)) =
      ∑ i : Fin (d+2), (-1 : ℚ)^i.val • Finsupp.single (i.succAbove) 1 := by
    rw [iota, ob_single]
    rfl
  rw [hob, bd_single, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, map_smul, Qp_single,
    prism_single T _ (nice_coface T h i), kpush_face]

/-- Chains supported on fine simplices. -/
def NiceChains (d : ℕ) : Submodule ℚ (C(Pt d, X) →₀ ℚ) := Finsupp.supported ℚ ℚ {σ | Nice T σ}

theorem NiceChains_le {d : ℕ} (M : Submodule ℚ (C(Pt d, X) →₀ ℚ))
    (h : ∀ σ : C(Pt d, X), Nice T σ → Finsupp.single σ 1 ∈ M) : NiceChains T d ≤ M := by
  rw [NiceChains, Finsupp.supported_eq_span_single]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact h σ hσ

theorem bd_prism_zero (a : singularChain ℚ X 0) (ha : a ∈ NiceChains T 0) :
    bd ℚ 0 (prism T 0 a) = affChain T 0 (tauMap T 0 a) - a := by
  have h : NiceChains T 0 ≤ LinearMap.eqLocus ((bd ℚ 0).comp (prism T 0))
      ((affChain T 0).comp (tauMap T 0) - LinearMap.id) :=
    NiceChains_le T _ fun σ hσ => prism_zero T hσ
  exact h ha

theorem bd_prism_succ (d : ℕ) (a : singularChain ℚ X (d+1)) (ha : a ∈ NiceChains T (d+1)) :
    bd ℚ (d+1) (prism T (d+1) a) =
      affChain T (d+1) (tauMap T (d+1) a) - a - prism T d (bd ℚ d a) := by
  have h : NiceChains T (d+1) ≤ LinearMap.eqLocus ((bd ℚ (d+1)).comp (prism T (d+1)))
      ((affChain T (d+1)).comp (tauMap T (d+1)) - LinearMap.id - (prism T d).comp (bd ℚ d)) :=
    NiceChains_le T _ fun σ hσ => prism_succ T hσ
  exact h ha

theorem tauMap_bd (d : ℕ) (a : singularChain ℚ X (d+1)) :
    tauMap T d (bd ℚ d a) = ob d (tauMap T (d+1) a) := by
  refine chain_induction ℚ (d+1) (P := fun a => tauMap T d (bd ℚ d a) = ob d (tauMap T (d+1) a))
    (by simp only [map_zero]) (fun x y hx hy => by simp only [map_add, hx, hy]) (fun σ r => ?_) a
  dsimp only
  rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [bd_single, tauMap_single, ob_single, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, tauMap_single, gs_coface]

theorem nu_tau (d : ℕ) (a : singularChain ℚ X d) :
    nu (dual T) d a = alt (dual T) d (omap (pc T) d (tauMap T d a)) := by
  refine chain_induction ℚ d
    (P := fun a => nu (dual T) d a = alt (dual T) d (omap (pc T) d (tauMap T d a)))
    (by simp only [map_zero]) (fun x y hx hy => by simp only [map_add, hx, hy]) (fun σ r => ?_) a
  dsimp only
  rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [nu_single, simplexImage_alt1, tauMap_single, omap_single, alt_single]
  congr 1
  funext i
  exact label_dual T _

theorem tau_InF (d : ℕ) (a : singularChain ℚ X d) (ha : a ∈ NiceChains T d) :
    tauMap T d a ∈ InF (PhiT T) d := by
  have h : NiceChains T d ≤ (InF (PhiT T) d).comap (tauMap T d) :=
    NiceChains_le T _ fun σ hσ => by
      change tauMap T d (single ℚ σ 1) ∈ InF (PhiT T) d
      rw [tauMap_single]
      refine single_mem_InF ?_ _
      refine ⟨univ.image (gs T σ), gs_face T hσ, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact mem_image_of_mem _ (mem_univ i)
  exact h ha

theorem vt_pc_tau (d : ℕ) (a : singularChain ℚ X d) :
    omap (vt T) d (omap (pc T) d (tauMap T d a)) = tauMap T d a := by
  refine chain_induction ℚ d
    (P := fun a => omap (vt T) d (omap (pc T) d (tauMap T d a)) = tauMap T d a)
    (by simp only [map_zero]) (fun x y hx hy => by simp only [map_add, hx, hy]) (fun σ r => ?_) a
  dsimp only
  rw [single_eq_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [tauMap_single, omap_single, omap_single]
  congr 1
  funext i
  exact vt_pc_topV T _

/-- A fine cycle whose nerve image bounds is a boundary. -/
theorem fine_boundary (d : ℕ) (a : singularChain ℚ X d) (ha : a ∈ NiceChains T d)
    (hcyc : ∀ k (b : singularChain ℚ X (k+1)), d = k+1 → HEq a b → bd ℚ k b = 0)
    (e : NerveGroup ℚ (dual T) (d+1))
    (he : nu (dual T) d a = nerveBoundary ℚ (dual T) d e) :
    ∃ b : singularChain ℚ X (d+1), bd ℚ d b = a := by
  set z := tauMap T d a with hz
  set w := omap (pc T) d z with hw
  have hzm : z ∈ InF (PhiT T) d := tau_InF T d a ha
  have hwm : w ∈ InF (Phi (dual T)) d := pc_InF T d hzm
  have halt : alt (dual T) d w = nerveBoundary ℚ (dual T) d e := by
    rw [← he, nu_tau]
  have hsort := sorted_homotopy (dual T) d w hwm (by
    cases d with
    | zero => trivial
    | succ k =>
      change ob k w = 0
      rw [hw, ob_omap, hz, ← tauMap_bd, hcyc k a rfl HEq.rfl, map_zero, map_zero])
  obtain ⟨u1, hu1, hob⟩ := hsort
  set u2 := u1 + beta (dual T) (d+1) e with hu2
  have hu2m : u2 ∈ InF (Phi (dual T)) (d+1) := add_mem hu1 (beta_mem _ _ _)
  have hobu2 : ob d u2 = w := by
    rw [hu2, map_add, hob, halt, ob_beta, sub_add_cancel]
  set u := omap (vt T) (d+1) u2 with hu
  have hum : u ∈ InF (PhiT T) (d+1) := vt_InF T (d+1) hu2m
  have hobu : ob d u = z := by
    rw [hu, ob_omap, hobu2, hw, hz]
    exact vt_pc_tau T d a
  have hbd : bd ℚ d (affChain T (d+1) u) = affChain T d z := by
    rw [bd_affChain T d hum, hobu]
  refine ⟨affChain T (d+1) u - prism T d a, ?_⟩
  rw [map_sub, hbd]
  cases d with
  | zero =>
    rw [bd_prism_zero T a ha, ← hz]
    abel
  | succ k =>
    rw [bd_prism_succ T k a ha, hcyc k a rfl HEq.rfl, map_zero, sub_zero, ← hz]
    abel

/-- Every small cycle is homologous to a fine one. -/
theorem exists_fine_cycle (d : ℕ) (a : (singularChainComplex ℚ X).cycles d) :
    ∃ a' : (singularChainComplex ℚ X).cycles d,
      (singularChainComplex ℚ X).homologyπ d a' = (singularChainComplex ℚ X).homologyπ d a ∧
      (singularChainComplex ℚ X).iCycles d a' ∈ NiceChains T d := by
  cases d with
  | zero =>
    refine ⟨a, rfl, ?_⟩
    refine (Finsupp.mem_supported ℚ _).2 fun σ _ t t' v => ?_
    rw [pt0_ext t t', sub_self, abs_zero]
    exact div_pos one_pos (card_V_pos T (σ t'))
  | succ n =>
    set U : X → Set X := fun x => {y | ∀ v, |lam T y v - lam T x v| < 1 / (2 * Fintype.card T.V)}
      with hU
    have hUo : ∀ x, IsOpen (U x) := fun x => by
      have : U x = ⋂ v, {y | |lam T y v - lam T x v| < 1 / (2 * Fintype.card T.V)} := by
        ext y
        simp [hU]
      rw [this]
      exact isOpen_iInter_of_finite fun v => isOpen_lt
        (((continuous_apply v).comp (continuous_lam T)).sub continuous_const).abs continuous_const
    have hUc : ∀ x : X, ∃ k, x ∈ U k := fun x => ⟨x, fun v => by
      rw [sub_self, abs_zero]
      exact div_pos one_pos (mul_pos two_pos (card_V_pos T x))⟩
    have hc : bd ℚ n ((singularChainComplex ℚ X).iCycles (n+1) a) = 0 :=
      ConcreteCategory.congr_hom ((singularChainComplex ℚ X).iCycles_d (n+1) n) a
    obtain ⟨s, hs, b, hsb⟩ := smallSimplices_boundary ℚ X X U hUo hUc n
      ((singularChainComplex ℚ X).iCycles (n+1) a)
      (show bd ℚ n ((singularChainComplex ℚ X).iCycles (n+1) a) ∈ Sm ℚ U n by
        rw [hc]; exact zero_mem _)
    have h1 : (singularChainComplex ℚ X).iCycles (n+1)
        ((singularChainComplex ℚ X).toCycles (n+2) (n+1) b) = bd ℚ (n+1) b :=
      ConcreteCategory.congr_hom ((singularChainComplex ℚ X).toCycles_i (n+2) (n+1)) b
    have h2 : (singularChainComplex ℚ X).iCycles (n+1)
        (a - (singularChainComplex ℚ X).toCycles (n+2) (n+1) b) = s := by
      rw [map_sub, h1]
      exact sub_eq_of_eq_add hsb
    refine ⟨a - (singularChainComplex ℚ X).toCycles (n+2) (n+1) b, ?_, ?_⟩
    · have h0 : (singularChainComplex ℚ X).homologyπ (n+1)
          ((singularChainComplex ℚ X).toCycles (n+2) (n+1) b) = 0 :=
        ConcreteCategory.congr_hom
          ((singularChainComplex ℚ X).toCycles_comp_homologyπ (n+2) (n+1)) b
      rw [map_sub, h0, sub_zero]
    · rw [h2]
      refine (Finsupp.mem_supported ℚ _).2 fun σ hσ t t' v => ?_
      obtain ⟨x, hx⟩ := (mem_Sm_iff U (n+1) s).1 hs σ hσ
      have h3 := hx (Set.mem_range_self t) v
      have h4 := hx (Set.mem_range_self t') v
      have h5 := abs_sub_le (lam T (σ t) v) (lam T x v) (lam T (σ t') v)
      rw [abs_sub_comm (lam T x v)] at h5
      have h6 : (1:ℝ) / (2 * Fintype.card T.V) + 1 / (2 * Fintype.card T.V) =
          1 / Fintype.card T.V := by
        field_simp
        ring
      linarith

theorem dual_inj (d : ℕ) (a : (singularChainComplex ℚ X).cycles d)
    (ha : Shadow.Small (dual T) d a)
    (h : ∃ e, Shadow.nerveImage (dual T) d a = nerveBoundary ℚ (dual T) d e) :
    (singularChainComplex ℚ X).homologyπ d a = 0 := by
  obtain ⟨a', hcl, hnice⟩ := exists_fine_cycle T d a
  have hsmall : Shadow.Small (dual T) d a' := by
    intro σ hσ
    exact nice_small T ((Finsupp.mem_supported ℚ _).1 hnice hσ)
  obtain ⟨e1, he1⟩ := compare (dual T) d a' a hsmall ha hcl
  obtain ⟨e, he⟩ := h
  have he' : nu (dual T) d ((singularChainComplex ℚ X).iCycles d a') =
      nerveBoundary ℚ (dual T) d (e1 + e) := by
    change Shadow.nerveImage (dual T) d a' = _
    rw [map_add, ← he1, ← he, sub_add_cancel]
  obtain ⟨b, hb⟩ := fine_boundary T d _ hnice (fun k b hk hab => by
    subst hk
    rw [← eq_of_heq hab]
    exact ConcreteCategory.congr_hom ((singularChainComplex ℚ X).iCycles_d (k+1) k) a')
    _ he'
  have h2 : (singularChainComplex ℚ X).toCycles (d+1) d b = a' := by
    apply (ModuleCat.mono_iff_injective ((singularChainComplex ℚ X).iCycles d)).1 inferInstance
    exact (ConcreteCategory.congr_hom ((singularChainComplex ℚ X).toCycles_i (d+1) d) b).trans hb
  rw [← hcl, ← h2]
  exact ConcreteCategory.congr_hom
    ((singularChainComplex ℚ X).toCycles_comp_homologyπ (d+1) d) b

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison
