import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Chain

/-!
# Local computations

* the homology of `(E, E ∖ 0)` vanishes away from the dimension of `E`;
* the gauge of a simplex around the origin and the radial retraction onto its boundary;
* the boundary cycle generates the local homology of the boundary sphere at every point;
* a relative cycle of the complement of finitely many points splits into local pieces.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open scoped NNReal

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells

/-! ## The gauge of a simplex -/

section Gauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {m : ℕ} (p : AffineBasis (Fin (m+1)) ℝ E)

/-- The gauge of the simplex of `p` with respect to the origin. -/
def gauge (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => 1 - p.coord i x / p.coord i 0

theorem gauge_cont : Continuous (gauge p) := by
  refine Continuous.finset_sup'_apply _ fun i _ => ?_
  exact continuous_const.sub ((coord_cont p i).div_const _)

theorem coord_smul (i : Fin (m+1)) (t : ℝ) (x : E) :
    p.coord i (t • x) = p.coord i 0 + t * (p.coord i x - p.coord i 0) := by
  have h := (p.coord i).apply_lineMap 0 x t
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at h
  rw [smul_zero, zero_add] at h
  rw [h, smul_eq_mul, smul_eq_mul]
  ring

variable (h0 : ∀ i, 0 < p.coord i 0)
include h0

theorem gauge_le_iff {x : E} {a : ℝ} :
    gauge p x ≤ a ↔ ∀ i, (1 - a) * p.coord i 0 ≤ p.coord i x := by
  unfold gauge
  rw [Finset.sup'_le_iff]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have := h i (Finset.mem_univ i)
    have h2 : 1 - a ≤ p.coord i x / p.coord i 0 := by linarith
    rwa [le_div_iff₀ (h0 i)] at h2
  · have h2 : 1 - a ≤ p.coord i x / p.coord i 0 := by
      rw [le_div_iff₀ (h0 i)]; exact h i
    linarith

omit h0 in
theorem sum_coord (x : E) : ∑ i, p.coord i x = 1 := p.sum_coord_apply_eq_one x

theorem eq_zero_of_coord_ge {x : E} (h : ∀ i, p.coord i 0 ≤ p.coord i x) : x = 0 := by
  refine p.ext_elem fun i => ?_
  have hs : ∑ j, (p.coord j x - p.coord j 0) = 0 := by
    rw [Finset.sum_sub_distrib, sum_coord, sum_coord, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (h j))).mp hs i
    (Finset.mem_univ i)
  exact sub_eq_zero.mp this

theorem gauge_nonneg (x : E) : 0 ≤ gauge p x := by
  by_contra h
  push_neg at h
  have h1 := (gauge_le_iff p h0).mp (le_refl (gauge p x))
  have h2 : ∀ i, p.coord i 0 ≤ p.coord i x := fun i => by
    refine le_trans ?_ (h1 i)
    have := h0 i
    nlinarith
  have hx := eq_zero_of_coord_ge p h0 h2
  have h3 : gauge p (0 : E) = 0 := by
    unfold gauge
    have : (fun i => 1 - p.coord i 0 / p.coord i 0) = fun _ : Fin (m+1) => (0:ℝ) :=
      funext fun i => by rw [div_self (h0 i).ne', sub_self]
    rw [this, Finset.sup'_const]
  rw [hx, h3] at h
  exact lt_irrefl _ h

theorem gauge_zero : gauge p (0 : E) = 0 := by
  unfold gauge
  have : (fun i => 1 - p.coord i 0 / p.coord i 0) = fun _ : Fin (m+1) => (0:ℝ) :=
    funext fun i => by rw [div_self (h0 i).ne', sub_self]
  rw [this, Finset.sup'_const]

theorem gauge_eq_zero {x : E} (h : gauge p x = 0) : x = 0 := by
  refine eq_zero_of_coord_ge p h0 fun i => ?_
  have := (gauge_le_iff p h0).mp h.le i
  rwa [sub_zero, one_mul] at this

theorem gauge_pos {x : E} (h : x ≠ 0) : 0 < gauge p x :=
  lt_of_le_of_ne (gauge_nonneg p h0 x) fun e => h (gauge_eq_zero p h0 e.symm)

theorem gauge_smul {t : ℝ} (ht : 0 ≤ t) (x : E) : gauge p (t • x) = t * gauge p x := by
  have e : ∀ i, 1 - p.coord i (t • x) / p.coord i 0 = t * (1 - p.coord i x / p.coord i 0) := by
    intro i
    have := (h0 i).ne'
    rw [coord_smul]
    field_simp
    ring
  unfold gauge
  simp only [e]
  rcases eq_or_lt_of_le ht with h | h
  · subst h
    simp only [zero_mul, Finset.sup'_const]
  · exact (Finset.mul₀_sup' h _ _ Finset.univ_nonempty).symm

theorem gauge_le_one_iff {x : E} : gauge p x ≤ 1 ↔ ∀ i, 0 ≤ p.coord i x := by
  rw [gauge_le_iff p h0]
  simp only [sub_self, zero_mul]

theorem gauge_eq_one_of_face {x : E} (hx : ∀ i, 0 ≤ p.coord i x) {i : Fin (m+1)}
    (hi : p.coord i x = 0) : gauge p x = 1 := by
  refine le_antisymm ((gauge_le_one_iff p h0).mpr hx) ?_
  have : 1 - p.coord i x / p.coord i 0 ≤ gauge p x :=
    Finset.le_sup' (fun i => 1 - p.coord i x / p.coord i 0) (Finset.mem_univ i)
  rwa [hi, zero_div, sub_zero] at this

/-- The radial clamp onto the simplex. -/
def clamp (x : E) : E := (max 1 (gauge p x))⁻¹ • x

theorem clamp_cont : Continuous (clamp p) :=
  ((continuous_const.max (gauge_cont p)).inv₀ fun _ =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id

theorem gauge_clamp_le (x : E) : gauge p (clamp p x) ≤ 1 := by
  have hm : (0:ℝ) < max 1 (gauge p x) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [clamp, gauge_smul p h0 (inv_nonneg.mpr hm.le), inv_mul_le_iff₀ hm, mul_one]
  exact le_max_right _ _

omit h0 in
theorem clamp_of_le {x : E} (h : gauge p x ≤ 1) : clamp p x = x := by
  rw [clamp, max_eq_left h, inv_one, one_smul]

theorem eq_of_clamp_eq {x a : E} (ha : gauge p a < 1) (h : clamp p x = a) : x = a := by
  by_cases hx : gauge p x ≤ 1
  · rwa [clamp_of_le p hx] at h
  · push_neg at hx
    have h1 : gauge p (clamp p x) = 1 := by
      have hx0 : (0:ℝ) < gauge p x := lt_trans one_pos hx
      rw [clamp, max_eq_right hx.le, gauge_smul p h0 (inv_nonneg.mpr hx0.le),
        inv_mul_cancel₀ hx0.ne']
    rw [h] at h1
    exact absurd h1 ha.ne

theorem affE_gauge (u : Pt m) : gauge p (affE p u) ≤ 1 :=
  (gauge_le_one_iff p h0).mpr fun i => simplex_coord_nonneg p u i

end Gauge

/-! ## The local homology of `E` at the origin -/

section Vanishing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The half spaces covering the punctured space. -/
def half {m : ℕ} (p : AffineBasis (Fin (m+1)) ℝ E) (i : Fin (m+1)) : Set E :=
  {x | p.coord i x < p.coord i 0}

variable {k : ℕ} (p : AffineBasis (Fin (k+2)) ℝ E) (h0 : ∀ i, 0 < p.coord i 0)

omit h0 in
theorem half_open (i : Fin (k+2)) : IsOpen (half p i) :=
  isOpen_lt (coord_cont p i) continuous_const

omit h0 in
theorem half_convex (i : Fin (k+2)) : Convex ℝ (half p i) :=
  (convex_Iio (p.coord i 0)).affine_preimage (p.coord i)

include h0

theorem half_mem (j i : Fin (k+2)) (h : i ≠ j) : p j ∈ half p i := by
  show p.coord i (p j) < p.coord i 0
  rw [p.coord_apply_ne h]
  exact h0 i

theorem half_inter : ⋂ i, half p i = ∅ := by
  refine Set.eq_empty_of_forall_not_mem fun x hx => ?_
  rw [Set.mem_iInter] at hx
  have : ∑ i, p.coord i x < ∑ i, p.coord i 0 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hx i
  rw [sum_coord, sum_coord] at this
  exact lt_irrefl _ this

theorem half_union : ⋃ i, half p i = ({0}ᶜ : Set E) := by
  ext x
  rw [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi⟩ rfl
    exact lt_irrefl _ (show p.coord i 0 < p.coord i 0 from hi)
  · intro hx
    by_contra h
    push_neg at h
    exact hx (eq_zero_of_coord_ge p h0 fun i => not_lt.mp (h i))

end Vanishing

section Vanishing2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `H_m(E, E ∖ 0) = 0` for `m ≠ dim E`. -/
theorem local_vanish (n : ℕ) (hn : Module.finrank ℝ E = n) (m : ℕ) (hm : m ≠ n)
    (c : singularChain ℤ E m) (hc : Rel ℤ ({0}ᶜ : Set E) m c) :
    cl ℤ ({0}ᶜ : Set E) m c = 0 := by
  rw [cl_eq_zero_iff hc]
  have huniv : StarConvex ℝ (0:E) Set.univ := convex_univ.starConvex (Set.mem_univ _)
  have inU : ∀ (j : ℕ) (d : singularChain ℤ E j), d ∈ InSet ℤ (Set.univ : Set E) j := by
    intro j d
    refine (mem_InSet ℤ d).mpr fun σ _ => Set.subset_univ _
  cases n with
  | zero =>
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn
    have hempty : ({0}ᶜ : Set E) = ∅ := by
      refine Set.eq_empty_of_forall_not_mem fun x hx => hx ?_
      exact Subsingleton.elim x 0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [rel_succ, hempty] at hc
    have h0 : bd ℤ j c = 0 := InSet_empty ℤ hc
    obtain ⟨q, _, hq⟩ := vanish_star ℤ huniv (j+1) c (inU _ _) h0
    exact ⟨q, by rw [hq, sub_self]; exact Submodule.zero_mem _⟩
  | succ k =>
    obtain ⟨p, -, hp⟩ := exists_basis_around hn (0:E) 1 one_pos
    have h0 : ∀ i, 0 < p.coord i 0 := fun i => by
      rw [hp i]; positivity
    cases m with
    | zero =>
      have hz : p 0 ∈ ({0}ᶜ : Set E) := by
        rw [← half_union p h0]
        exact Set.mem_iUnion.mpr ⟨1, half_mem p h0 0 1 (by
          rw [Ne, Fin.ext_iff, Fin.val_one, Fin.val_zero]; omega)⟩
      have hred : IsRed ℤ 0 (c - aug ℤ c • ptChain ℤ (p 0)) := by
        show aug ℤ (c - aug ℤ c • ptChain ℤ (p 0)) = 0
        rw [map_sub, map_smul, aug_ptChain, smul_eq_mul, mul_one, sub_self]
      obtain ⟨q, _, hq⟩ := vanish_star ℤ huniv 0 _ (inU _ _) hred
      refine ⟨q, ?_⟩
      rw [hq, sub_sub_cancel]
      exact Submodule.smul_mem _ _ (ptChain_mem ℤ hz)
    | succ j =>
      rw [rel_succ] at hc
      have hV := vanish_cover ℤ k (half p) p (half_open p) (half_convex p) (half_mem p h0)
        (half_inter p h0) j (by omega)
      rw [half_union p h0] at hV
      obtain ⟨t, ht, htb⟩ := hV _ hc (isRed_bd ℤ j c)
      have h1 : IsRed ℤ (j+1) (c - t) := by
        show bd ℤ j (c - t) = 0
        rw [map_sub, htb, sub_self]
      obtain ⟨q, _, hq⟩ := vanish_star ℤ huniv (j+1) _ (inU _ _) h1
      refine ⟨q, ?_⟩
      rw [hq, sub_sub_cancel]
      exact ht

/-- The simplex of an affine basis containing the origin generates `H_n(E, E ∖ 0)`. -/
theorem local_gen {n : ℕ} (p : AffineBasis (Fin (n+1)) ℝ E) (x : E)
    (hx : ∀ i, 0 < p.coord i x) :
    Rel ℤ ({x}ᶜ : Set E) n (single ℤ (affE p) 1) ∧
      IsGen (cl ℤ ({x}ᶜ : Set E) n (single ℤ (affE p) 1)) := by
  obtain ⟨h1, h2⟩ := simplex_gen_point p ℤ x hx
  refine ⟨h1, ?_⟩
  unfold IsGen
  convert h2 using 1
  funext r
  exact (int_smul_eq_zsmul _ _ _).symm

end Vanishing2

/-! ## The boundary sphere of a simplex -/

section Sphere

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ} (p : AffineBasis (Fin (k+2)) ℝ E) (h0 : ∀ i, 0 < p.coord i 0)

/-- The boundary of the simplex. -/
abbrev Bdry : Type := {x : E // gauge p x = 1}

abbrev bdryIncl : C(Bdry p, E) := ⟨Subtype.val, continuous_subtype_val⟩

include h0

omit h0 in
theorem bd_affE_mem (h0 : ∀ i, 0 < p.coord i 0) :
    bd ℤ k (single ℤ (affE p) 1) ∈ supp ℤ {x : E | gauge p x = 1} k := by
  rw [bd_single]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_mem_supp ℤ ?_ 1)
  rw [affE_comp_coface]
  rintro _ ⟨u, rfl⟩
  refine gauge_eq_one_of_face p h0 (i := i) (fun j => ?_) (face_coord p i u)
  rw [← affE_comp_coface]
  exact simplex_coord_nonneg p (coface k i u) j

/-- The fundamental cycle of the boundary sphere. -/
theorem exists_fund : ∃ z : singularChain ℤ (Bdry p) k,
    push ℤ k (bdryIncl p) z = bd ℤ k (single ℤ (affE p) 1) := by
  have h : bd ℤ k (single ℤ (affE p) 1) ∈ supp ℤ (bdryIncl p '' Set.univ) k := by
    have e : bdryIncl p '' Set.univ = {x : E | gauge p x = 1} := by
      rw [Set.image_univ]
      exact Subtype.range_coe_subtype
    rw [e]
    exact bd_affE_mem p h0
  obtain ⟨c, -, hc⟩ := lift_supp (R := ℤ) (bdryIncl p) Topology.IsEmbedding.subtypeVal
    Set.univ k _ h
  exact ⟨c, hc⟩

/-- The fundamental cycle. -/
def fund : singularChain ℤ (Bdry p) k := Classical.choose (exists_fund p h0)

theorem push_fund : push ℤ k (bdryIncl p) (fund p h0) = bd ℤ k (single ℤ (affE p) 1) :=
  Classical.choose_spec (exists_fund p h0)

theorem ne_zero_of_bdry (y : Bdry p) : (y.val : E) ≠ 0 := by
  intro h
  have := y.property
  rw [h, gauge_zero p h0] at this
  exact zero_ne_one this

/-- The radial retraction of the punctured space onto the boundary sphere. -/
def radial : C({x : E // x ≠ 0}, Bdry p) where
  toFun x := ⟨(gauge p x.val)⁻¹ • x.val, by
    have hx := gauge_pos p h0 x.property
    rw [gauge_smul p h0 (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (((gauge_cont p).comp continuous_subtype_val).inv₀ fun x =>
      (gauge_pos p h0 x.property).ne').smul continuous_subtype_val

def bdryPunct : C(Bdry p, {x : E // x ≠ 0}) :=
  ⟨fun y => ⟨y.val, ne_zero_of_bdry p h0 y⟩, continuous_subtype_val.subtype_mk _⟩

abbrev punctIncl : C({x : E // x ≠ 0}, E) := ⟨Subtype.val, continuous_subtype_val⟩

theorem radial_bdry (y : Bdry p) : radial p h0 (bdryPunct p h0 y) = y := by
  apply Subtype.ext
  show (gauge p y.val)⁻¹ • y.val = y.val
  rw [y.property, inv_one, one_smul]

theorem punct_bdry : (punctIncl).comp (bdryPunct p h0) = bdryIncl p :=
  ContinuousMap.ext fun _ => rfl

theorem push_radial_bdry (j : ℕ) (c : singularChain ℤ (Bdry p) j) :
    push ℤ j (radial p h0) (push ℤ j (bdryPunct p h0) c) = c := by
  have e : (radial p h0).comp (bdryPunct p h0) = ContinuousMap.id _ :=
    ContinuousMap.ext (radial_bdry p h0)
  have := congrArg (fun f : C(Bdry p, Bdry p) => push ℤ j f c) e
  simp only [push_id] at this
  rwa [push_comp] at this

theorem push_punct_bdry (j : ℕ) (c : singularChain ℤ (Bdry p) j) :
    push ℤ j (punctIncl) (push ℤ j (bdryPunct p h0) c) = push ℤ j (bdryIncl p) c := by
  rw [← punct_bdry p h0, push_comp]

theorem lift_punct {V : Set E} (hV : (0:E) ∉ V) (j : ℕ) (t : singularChain ℤ E j)
    (ht : t ∈ InSet ℤ V j) :
    ∃ t' ∈ supp ℤ (punctIncl ⁻¹' V) j, push ℤ j (punctIncl) t' = t := by
  refine lift_supp (R := ℤ) (punctIncl) Topology.IsEmbedding.subtypeVal _ j t ?_
  have e : punctIncl '' (punctIncl ⁻¹' V) = V := by
    refine Set.image_preimage_eq_of_subset fun x hx => ?_
    exact ⟨⟨x, fun h => hV (h ▸ hx)⟩, rfl⟩
  rw [e]
  exact ht

/-- Reducedness of a chain of the sphere. -/
def SRed (j : ℕ) (c : singularChain ℤ (Bdry p) j) : Prop :=
  IsRed ℤ j (push ℤ j (bdryIncl p) c)

theorem gen_punct : Gen ℤ ({0}ᶜ : Set E) k (bd ℤ k (single ℤ (affE p) 1)) := by
  have := gen_cover ℤ k (half p) p (half_open p) (half_convex p) (half_mem p h0) (half_inter p h0)
  rwa [half_union p h0] at this

theorem push_bdry_mem (j : ℕ) (c : singularChain ℤ (Bdry p) j) :
    push ℤ j (bdryIncl p) c ∈ InSet ℤ ({0}ᶜ : Set E) j := by
  have h : c ∈ supp ℤ (Set.univ : Set (Bdry p)) j := by
    refine (Finsupp.mem_supported ℤ _).mpr fun σ _ => Set.subset_univ _
  exact push_supp (bdryIncl p) (A := Set.univ) (B := ({0}ᶜ : Set E))
    (fun y _ => ne_zero_of_bdry p h0 y) h

theorem sphere_surj (c : singularChain ℤ (Bdry p) k) (hc : SRed p k c) :
    ∃ r : ℤ, ∃ t : singularChain ℤ (Bdry p) (k+1), c = r • fund p h0 + bd ℤ k t := by
  obtain ⟨r, t, ht, he⟩ := (gen_punct p h0).2.1 _ (push_bdry_mem p h0 k c) hc
  obtain ⟨t', -, ht'⟩ := lift_punct p h0 (V := {0}ᶜ) (by simp) (k+1) t ht
  refine ⟨r, push ℤ (k+1) (radial p h0) t', ?_⟩
  have h1 : push ℤ k (bdryPunct p h0) c =
      r • push ℤ k (bdryPunct p h0) (fund p h0) + bd ℤ k t' := by
    apply push_inj (punctIncl) Subtype.val_injective k
    rw [map_add, map_smul, push_punct_bdry, push_punct_bdry, ← push_bd, ht', push_fund]
    exact he
  have h2 := congrArg (push ℤ k (radial p h0)) h1
  rwa [map_add, map_smul, push_radial_bdry, push_radial_bdry, ← push_bd] at h2

theorem sphere_inj (r : ℤ) (t : singularChain ℤ (Bdry p) (k+1))
    (h : r • fund p h0 = bd ℤ k t) : r = 0 := by
  refine (gen_punct p h0).2.2 r (push ℤ (k+1) (bdryIncl p) t) (push_bdry_mem p h0 _ t) ?_
  have := congrArg (push ℤ k (bdryIncl p)) h
  rwa [map_smul, push_fund, ← push_bd] at this

theorem punctured_acyclic (y : Bdry p) (j : ℕ) (c : singularChain ℤ (Bdry p) j)
    (hc : c ∈ supp ℤ ({y}ᶜ : Set (Bdry p)) j) (hred : SRed p j c) :
    ∃ t ∈ supp ℤ ({y}ᶜ : Set (Bdry p)) (j+1), bd ℤ j t = c := by
  let V : Set E := {x | ∀ s : ℝ, 0 ≤ s → x ≠ s • y.val}
  have hy0 := ne_zero_of_bdry p h0 y
  have hV0 : (0:E) ∉ V := fun h => h 0 le_rfl (zero_smul ℝ y.val).symm
  have hstar : StarConvex ℝ (-y.val) V := by
    intro x hx a b ha hb hab s hs h
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · rw [← hb0, add_zero] at hab
      rw [← hb0, zero_smul, add_zero, hab, one_smul] at h
      have : (s + 1) • y.val = 0 := by
        rw [add_smul, one_smul, ← h, neg_add_cancel]
      rcases smul_eq_zero.mp this with h1 | h1
      · linarith
      · exact hy0 h1
    · refine hx ((s + a)/b) (div_nonneg (add_nonneg hs ha) hbpos.le) ?_
      have h1 : b • x = (s + a) • y.val := by
        rw [add_smul, ← h, smul_neg]
        abel
      have h2 := congrArg (fun z => b⁻¹ • z) h1
      simp only [smul_smul, inv_mul_cancel₀ hbpos.ne', one_smul] at h2
      rw [h2, div_eq_inv_mul]
  have hsub : ∀ x : Bdry p, x ≠ y → x.val ∈ V := by
    intro x hx s hs h
    apply hx
    apply Subtype.ext
    have h1 := x.property
    rw [h, gauge_smul p h0 hs, y.property, mul_one] at h1
    rw [h, h1, one_smul]
  have hcV : push ℤ j (bdryIncl p) c ∈ InSet ℤ V j :=
    push_supp (bdryIncl p) (A := ({y}ᶜ : Set (Bdry p))) (B := V) (fun x hx => hsub x hx) hc
  obtain ⟨t, ht, htb⟩ := vanish_star ℤ hstar j _ hcV hred
  obtain ⟨t', ht'V, ht'⟩ := lift_punct p h0 hV0 (j+1) t ht
  refine ⟨push ℤ (j+1) (radial p h0) t', ?_, ?_⟩
  · refine push_supp (radial p h0) (A := punctIncl ⁻¹' V) (fun x hx => ?_) ht'V
    intro h
    rw [Set.mem_singleton_iff] at h
    have h1 : (gauge p x.val)⁻¹ • x.val = y.val := congrArg Subtype.val h
    have hg := gauge_pos p h0 x.property
    refine hx (gauge p x.val) hg.le ?_
    show x.val = _
    rw [← h1, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  · have h1 : bd ℤ j t' = push ℤ j (bdryPunct p h0) c := by
      apply push_inj (punctIncl) Subtype.val_injective j
      rw [← push_bd, ht', push_punct_bdry]
      exact htb
    rw [push_bd, h1, push_radial_bdry]

theorem fund_red : SRed p k (fund p h0) := by
  unfold SRed
  rw [push_fund]
  exact isRed_bd ℤ k _

theorem fund_rel (A : Set (Bdry p)) : Rel ℤ A k (fund p h0) := by
  have key : ∀ (k' : ℕ) (z : singularChain ℤ (Bdry p) k'),
      IsRed ℤ k' (push ℤ k' (bdryIncl p) z) → Rel ℤ A k' z := by
    intro k' z h
    cases k' with
    | zero => exact rel_zero _ _
    | succ j =>
      have h' : bd ℤ j (push ℤ (j+1) (bdryIncl p) z) = 0 := h
      have hz : bd ℤ j z = 0 := by
        apply push_inj (bdryIncl p) Subtype.val_injective j
        rw [← push_bd, h', map_zero]
      rw [rel_succ, hz]
      exact Submodule.zero_mem _
  exact key k _ (fund_red p h0)

/-- The fundamental cycle generates the local homology of the sphere at each of its points. -/
theorem sphere_gen (y : Bdry p) : IsGen (cl ℤ ({y}ᶜ : Set (Bdry p)) k (fund p h0)) := by
  have hrel := fund_rel p h0 ({y}ᶜ : Set (Bdry p))
  have haug_bd : ∀ (t : singularChain ℤ (Bdry p) 1),
      aug ℤ (push ℤ 0 (bdryIncl p) (bd ℤ 0 t)) = 0 := by
    intro t
    rw [← push_bd]
    exact aug_bd ℤ _
  have smul_cl : ∀ r : ℤ, r • cl ℤ ({y}ᶜ : Set (Bdry p)) k (fund p h0) =
      cl ℤ ({y}ᶜ : Set (Bdry p)) k (r • fund p h0) := by
    intro r
    rw [cl_smul r hrel]
    exact (int_smul_eq_zsmul _ _ _).symm
  constructor
  · intro r r' he
    have he' : cl ℤ ({y}ᶜ : Set (Bdry p)) k ((r - r') • fund p h0) = 0 := by
      rw [← smul_cl, sub_smul]
      exact sub_eq_zero.mpr he
    rw [cl_eq_zero_iff (rel_smul _ hrel)] at he'
    obtain ⟨q, hq⟩ := he'
    have hred : SRed p k ((r - r') • fund p h0 - bd ℤ k q) := by
      have key : ∀ (k' : ℕ) (z : singularChain ℤ (Bdry p) k') (q : singularChain ℤ (Bdry p) (k'+1)),
          IsRed ℤ k' (push ℤ k' (bdryIncl p) z) → ∀ s : ℤ,
          IsRed ℤ k' (push ℤ k' (bdryIncl p) (s • z - bd ℤ k' q)) := by
        intro k' z q h s
        cases k' with
        | zero =>
          have h' : aug ℤ (push ℤ 0 (bdryIncl p) z) = 0 := h
          show aug ℤ (push ℤ 0 (bdryIncl p) (s • z - bd ℤ 0 q)) = 0
          rw [map_sub, map_sub, map_smul, map_smul, h', smul_zero, zero_sub, neg_eq_zero]
          exact haug_bd q
        | succ j =>
          have h' : bd ℤ j (push ℤ (j+1) (bdryIncl p) z) = 0 := h
          show bd ℤ j (push ℤ (j+1) (bdryIncl p) (s • z - bd ℤ (j+1) q)) = 0
          rw [map_sub, map_sub, map_smul, map_smul, h', smul_zero, zero_sub, neg_eq_zero,
            push_bd, bd_bd, map_zero]
      exact key k _ q (fund_red p h0) _
    obtain ⟨u, -, hu⟩ := punctured_acyclic p h0 y k _ hq hred
    have := sphere_inj p h0 (r - r') (q + u) (by
      rw [map_add, hu]; abel)
    exact sub_eq_zero.mp this
  · intro v
    obtain ⟨c, hc, rfl⟩ := cl_surj ({y}ᶜ : Set (Bdry p)) k v
    have hstep : ∃ s ∈ supp ℤ ({y}ᶜ : Set (Bdry p)) k, SRed p k (c - s) := by
      have key : ∀ (k' : ℕ) (c : singularChain ℤ (Bdry p) k'), Rel ℤ ({y}ᶜ : Set (Bdry p)) k' c →
          (∀ j, k' = j + 1 → ∀ d : singularChain ℤ (Bdry p) j, d ∈ supp ℤ ({y}ᶜ : Set (Bdry p)) j →
            SRed p j d → ∃ t ∈ supp ℤ ({y}ᶜ : Set (Bdry p)) (j+1), bd ℤ j t = d) →
          ∃ s ∈ supp ℤ ({y}ᶜ : Set (Bdry p)) k', SRed p k' (c - s) := by
        intro k' c hc hac
        cases k' with
        | zero =>
          have hy' : (-y.val) ≠ 0 := neg_ne_zero.mpr (ne_zero_of_bdry p h0 y)
          let y' : Bdry p := radial p h0 ⟨-y.val, hy'⟩
          have hne : y' ≠ y := by
            intro h
            have h1 : (gauge p (-y.val))⁻¹ • (-y.val) = y.val := congrArg Subtype.val h
            have hg := gauge_pos p h0 hy'
            have h2 : ((gauge p (-y.val))⁻¹ + 1) • y.val = 0 := by
              rw [add_smul, one_smul]
              conv_lhs => arg 2; rw [← h1]
              rw [smul_neg, add_neg_cancel]
            rcases smul_eq_zero.mp h2 with h3 | h3
            · have := inv_pos.mpr hg
              linarith
            · exact ne_zero_of_bdry p h0 y h3
          let P : singularChain ℤ (Bdry p) 0 := single ℤ (ContinuousMap.const (Pt 0) y') 1
          have hP : P ∈ supp ℤ ({y}ᶜ : Set (Bdry p)) 0 := by
            refine single_mem_supp ℤ ?_ 1
            rintro _ ⟨u, rfl⟩
            exact hne
          have haP : aug ℤ (push ℤ 0 (bdryIncl p) P) = 1 := by
            show aug ℤ (push ℤ 0 (bdryIncl p) (single ℤ (ContinuousMap.const (Pt 0) y') 1)) = 1
            rw [push_single]
            exact aug_single ℤ _ 1
          refine ⟨aug ℤ (push ℤ 0 (bdryIncl p) c) • P, Submodule.smul_mem _ _ hP, ?_⟩
          show aug ℤ (push ℤ 0 (bdryIncl p) (c - aug ℤ (push ℤ 0 (bdryIncl p) c) • P)) = 0
          rw [map_sub, map_sub, map_smul, map_smul, haP, smul_eq_mul, mul_one, sub_self]
        | succ j =>
          rw [rel_succ] at hc
          have hred : SRed p j (bd ℤ j c) := by
            unfold SRed
            rw [← push_bd]
            exact isRed_bd ℤ j _
          obtain ⟨s, hs, hsb⟩ := hac j rfl _ hc hred
          refine ⟨s, hs, ?_⟩
          show bd ℤ j (push ℤ (j+1) (bdryIncl p) (c - s)) = 0
          rw [push_bd, map_sub, hsb, sub_self, map_zero]
      exact key k c hc fun j _ d hd hr => punctured_acyclic p h0 y j d hd hr
    obtain ⟨s, hs, hred⟩ := hstep
    obtain ⟨r, t, he⟩ := sphere_surj p h0 (c - s) hred
    refine ⟨r, ?_⟩
    show r • cl ℤ ({y}ᶜ : Set (Bdry p)) k (fund p h0) = cl ℤ ({y}ᶜ : Set (Bdry p)) k c
    rw [smul_cl, eq_comm, ← sub_eq_zero]
    have hrr := rel_smul (R := ℤ) r hrel
    have hdiff : Rel ℤ ({y}ᶜ : Set (Bdry p)) k (c - r • fund p h0) := by
      have := rel_add hc (rel_smul (-1 : ℤ) hrr)
      rwa [neg_one_smul, ← sub_eq_add_neg] at this
    have hsum : cl ℤ ({y}ᶜ : Set (Bdry p)) k c - cl ℤ ({y}ᶜ : Set (Bdry p)) k (r • fund p h0) =
        cl ℤ ({y}ᶜ : Set (Bdry p)) k (c - r • fund p h0) := by
      rw [sub_eq_iff_eq_add, ← cl_add hdiff hrr, sub_add_cancel]
    rw [hsum, cl_eq_zero_iff hdiff]
    refine ⟨t, ?_⟩
    have : c - r • fund p h0 - bd ℤ k t = s := by
      rw [sub_eq_iff_eq_add] at he
      rw [he]
      abel
    rw [this]
    exact hs

end Sphere

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end
