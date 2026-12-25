import Mathlib
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains

/-!
# The corner simplex of the half space

A singular simplex with one facet on the boundary hyperplane, and the compact neighbourhood of
the barycentre of that facet on which all barycentric coordinates stay positive.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.PointHomology ImplicitAtlas.Full.GA.Impl.ReliefStalk

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB

abbrev Eu (k : ℕ) := EuclideanSpace ℝ (Fin k)

section Corner

variable {k : ℕ} (w : Eu k) (t : ℝ)

def corner : Fin (k+1) → Eu k :=
  Fin.cons w (fun j => w + t • EuclideanSpace.single j (1:ℝ))

theorem corner_indep (ht : t ≠ 0) : AffineIndependent ℝ (corner w t) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (corner w t) 0]
  have h := (((EuclideanSpace.basisFun (Fin k) ℝ).toBasis.linearIndependent).units_smul
    (fun _ => Units.mk0 t ht)).comp (fun x : {x : Fin (k+1) // x ≠ 0} => x.1.pred x.2)
    (fun a b h => Subtype.ext (Fin.pred_inj.1 h))
  convert h using 1
  funext x
  obtain ⟨i, hi⟩ := x
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
  simp [corner, Units.smul_def, EuclideanSpace.basisFun_apply]

def cornerBasis (ht : t ≠ 0) : AffineBasis (Fin (k+1)) ℝ (Eu k) where
  toFun := corner w t
  ind' := corner_indep w t ht
  tot' := by
    rw [(corner_indep w t ht).affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp

theorem cornerBasis_apply (ht : t ≠ 0) (i : Fin (k+1)) : cornerBasis w t ht i = corner w t i := rfl

theorem corner_coord_succ (ht : t ≠ 0) (z : Eu k) (j : Fin k) :
    (cornerBasis w t ht).coord j.succ z = (z j - w j) / t := by
  let W : Fin (k+1) → ℝ := Fin.cons (1 - ∑ l, (z l - w l)/t) (fun l => (z l - w l)/t)
  have hW : ∑ i, W i = 1 := by
    rw [Fin.sum_univ_succ]
    simp [W]
  have hz : Finset.univ.affineCombination ℝ (cornerBasis w t ht) W = z := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hW, Fin.sum_univ_succ]
    show W 0 • w + ∑ l : Fin k, W l.succ • (w + t • EuclideanSpace.single l (1:ℝ)) = z
    have hs : ∑ l : Fin k, (z l - w l) • EuclideanSpace.single l (1:ℝ) = z - w := by
      have h := (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr (z - w)
      simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, PiLp.sub_apply]
        using h
    have ht' : ∀ l : Fin k, W l.succ • (w + t • EuclideanSpace.single l (1:ℝ)) =
        W l.succ • w + (z l - w l) • EuclideanSpace.single l (1:ℝ) := by
      intro l
      rw [smul_add, smul_smul]
      congr 2
      simp only [W, Fin.cons_succ]
      exact div_mul_cancel₀ _ ht
    rw [Finset.sum_congr rfl (fun l _ => ht' l), Finset.sum_add_distrib, ← Finset.sum_smul, hs]
    have h0 : W 0 + ∑ l : Fin k, W l.succ = 1 := by rwa [Fin.sum_univ_succ] at hW
    rw [← add_assoc, ← add_smul, h0, one_smul, add_sub_cancel]
  conv_lhs => rw [← hz]
  rw [AffineBasis.coord_apply_combination_of_mem _ (Finset.mem_univ _) hW]
  simp [W]

theorem corner_coord_zero (ht : t ≠ 0) (z : Eu k) :
    (cornerBasis w t ht).coord 0 z = 1 - ∑ j : Fin k, (z j - w j) / t := by
  have h := (cornerBasis w t ht).sum_coord_apply_eq_one z
  rw [Fin.sum_univ_succ] at h
  simp only [corner_coord_succ] at h
  linarith

theorem coord_affE_self {ι : ℕ} (b : AffineBasis (Fin (ι+1)) ℝ (Eu k)) (u : Pt ι)
    (i : Fin (ι+1)) : b.coord i (affE b u) = ((u.val i : NNReal) : ℝ) := by
  rw [coord_affE]
  have key : ∀ g : Fin (ι+1) → ℝ, ∑ j, g j * b.coord i (b j) = g i := by
    intro g
    rw [Finset.sum_eq_single i]
    · rw [b.coord_apply_eq, mul_one]
    · intro j _ hj
      rw [b.coord_apply_ne hj.symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  exact key (fun j => ((u.val j : NNReal) : ℝ))

theorem norm_le_sum_abs (x : Eu k) : ‖x‖ ≤ ∑ i, |x i| := by
  have h := (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr x
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h
  conv_lhs => rw [← h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs]

end Corner

/-! ### The model around a boundary point -/

section Model

variable {m : ℕ} (p : Eu (m+1)) (t : ℝ)

/-- The base vertex; the facet opposite to the apex has barycentre `p`. -/
def base : Eu (m+1) :=
  (WithLp.equiv 2 (Fin (m+1) → ℝ)).symm (fun j => p j - if j = 0 then 0 else t / (m+1))

theorem base_apply (j : Fin (m+1)) :
    base p t j = p j - if j = 0 then 0 else t / (m+1) := rfl

abbrev apex (m : ℕ) : Fin (m+2) := (0 : Fin (m+1)).succ

def cut (m : ℕ) : ℝ := 1 / (2 * (m+2))

theorem cut_pos (m : ℕ) : 0 < cut m := by unfold cut; positivity

theorem cut_lt (m : ℕ) : cut m < 1 / ((m:ℝ)+2) := by
  unfold cut
  apply one_div_lt_one_div_of_lt
  · positivity
  · have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith

def lb (m : ℕ) : Fin (m+2) → ℝ := fun i => if i = apex m then 0 else cut m

theorem lb_nonneg (m : ℕ) (i : Fin (m+2)) : 0 ≤ lb m i := by
  unfold lb
  split
  · exact le_rfl
  · exact (cut_pos m).le

variable (ht : 0 < t)

def B : AffineBasis (Fin (m+2)) ℝ (Eu (m+1)) := cornerBasis (base p t) t ht.ne'

theorem coord_apex (hp : p 0 = 0) (z : Eu (m+1)) : (B p t ht).coord (apex m) z = z 0 / t := by
  rw [B, corner_coord_succ, base_apply, if_pos rfl, hp, sub_zero, sub_zero]

theorem coord_centre (hp : p 0 = 0) (i : Fin (m+2)) :
    (B p t ht).coord i p = if i = apex m then 0 else 1 / ((m:ℝ)+1) := by
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hs : ∀ j : Fin (m+1), (B p t ht).coord j.succ p = if j = 0 then 0 else 1 / ((m:ℝ)+1) := by
    intro j
    rw [B, corner_coord_succ, base_apply, sub_sub_cancel]
    split
    · exact zero_div _
    · field_simp
      ring
  refine Fin.cases ?_ (fun j => ?_) i
  · have h0 := (B p t ht).sum_coord_apply_eq_one p
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h0
    simp only [hs] at h0
    rw [if_neg (by rw [apex]; exact (Fin.succ_ne_zero _).symm)]
    simp only [if_true, Fin.succ_ne_zero, if_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, zero_add] at h0
    have : (B p t ht).coord 0 p = 1 - (m:ℝ) * (1 / ((m:ℝ)+1)) := by linarith
    rw [this]
    field_simp
  · rw [hs]
    by_cases hj : j = 0
    · rw [if_pos hj, if_pos (by rw [hj])]
    · rw [if_neg hj, if_neg (fun h => hj (Fin.succ_injective _ h))]

/-- The compact neighbourhood of the centre. -/
def D0 : Set (Eu (m+1)) := {z | ∀ i, lb m i ≤ (B p t ht).coord i z}

theorem D0_compact : IsCompact (D0 p t ht) :=
  shrunk_compact (B p t ht) (lb m) (lb_nonneg m)

theorem centre_mem (hp : p 0 = 0) : p ∈ D0 p t ht := by
  intro i
  rw [coord_centre p t ht hp]
  unfold lb
  split
  · exact le_rfl
  · refine (cut_lt m).le.trans ?_
    apply one_div_le_one_div_of_le
    · positivity
    · linarith

theorem simplex_near (z : Eu (m+1)) (hz : ∀ i, 0 ≤ (B p t ht).coord i z) :
    dist z p ≤ 2 * t := by
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hbase : ‖base p t - p‖ ≤ t := by
    refine (norm_le_sum_abs _).trans ?_
    have hle : ∀ i : Fin (m+1), |(base p t - p) i| ≤ t / (m+1) := by
      intro i
      have e : (base p t - p) i = -(if i = 0 then 0 else t / (m+1)) := by
        rw [PiLp.sub_apply, base_apply]
        ring
      rw [e, abs_neg]
      split
      · rw [abs_zero]
        positivity
      · rw [abs_of_nonneg (by positivity)]
    refine (Finset.sum_le_sum fun i _ => hle i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ hm.ne']
  have hrange : Set.range (B p t ht) ⊆ closedBall p (2*t) := by
    rintro _ ⟨i, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    refine Fin.cases ?_ (fun j => ?_) i
    · show ‖base p t - p‖ ≤ 2*t
      linarith
    · show ‖base p t + t • EuclideanSpace.single j (1:ℝ) - p‖ ≤ 2*t
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        abs_of_pos ht]
      linarith
  have hmem : z ∈ convexHull ℝ (Set.range (B p t ht)) := by
    rw [(B p t ht).convexHull_eq_nonneg_coord]
    exact hz
  exact mem_closedBall.1 (convexHull_min hrange (convex_closedBall _ _) hmem)

theorem simplex_upper (hp : p 0 = 0) (z : Eu (m+1)) (hz : 0 ≤ (B p t ht).coord (apex m) z) :
    0 ≤ z 0 := by
  rw [coord_apex p t ht hp] at hz
  exact (div_nonneg_iff.1 hz).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 ht))

theorem D0_nonneg (z : Eu (m+1)) (hz : z ∈ D0 p t ht) (i : Fin (m+2)) :
    0 ≤ (B p t ht).coord i z := (lb_nonneg m i).trans (hz i)

theorem D0_pos (z : Eu (m+1)) (hz : z ∈ D0 p t ht) (i : Fin (m+2)) (hi : i ≠ apex m) :
    0 < (B p t ht).coord i z := by
  have h := hz i
  rw [lb, if_neg hi] at h
  exact (cut_pos m).trans_le h

theorem D0_interior_pos (hp : p 0 = 0) (z : Eu (m+1)) (hz : z ∈ D0 p t ht) (h0 : 0 < z 0)
    (i : Fin (m+2)) : 0 < (B p t ht).coord i z := by
  by_cases hi : i = apex m
  · rw [hi, coord_apex p t ht hp]
    exact div_pos h0 ht
  · exact D0_pos p t ht z hz i hi

/-- Open set of strict inequalities away from the apex. -/
def W0 : Set (Eu (m+1)) := {z | ∀ i, i ≠ apex m → cut m < (B p t ht).coord i z}

theorem W0_open : IsOpen (W0 p t ht) := by
  have e : W0 p t ht = ⋂ i ∈ (Finset.univ.erase (apex m) : Finset _),
      {z | cut m < (B p t ht).coord i z} := by
    ext z
    simp [W0]
  rw [e]
  exact isOpen_biInter_finset fun i _ =>
    isOpen_lt continuous_const (coord_cont (B p t ht) i)

theorem centre_W0 (hp : p 0 = 0) : p ∈ W0 p t ht := by
  intro i hi
  rw [coord_centre p t ht hp, if_neg hi]
  refine (cut_lt m).trans_le ?_
  apply one_div_le_one_div_of_le
  · positivity
  · linarith

theorem W0_sub (z : Eu (m+1)) (hz : z ∈ W0 p t ht) (h : 0 ≤ (B p t ht).coord (apex m) z) :
    z ∈ D0 p t ht := by
  intro i
  unfold lb
  split
  · rename_i hi
    rw [hi]
    exact h
  · rename_i hi
    exact (hz i hi).le

/-- The convex open part of the neighbourhood lying over the interior. -/
def C0 : Set (Eu (m+1)) := W0 p t ht ∩ {z | 0 < (B p t ht).coord (apex m) z}

theorem C0_convex : Convex ℝ (C0 p t ht) := by
  have h : ∀ (i : Fin (m+2)) (c : ℝ), Convex ℝ {z | c < (B p t ht).coord i z} := fun i c =>
    (convex_Ioi c).affine_preimage ((B p t ht).coord i)
  have e : W0 p t ht = ⋂ i, ⋂ (_ : i ≠ apex m), {z | cut m < (B p t ht).coord i z} := by
    ext z
    simp [W0]
  unfold C0
  rw [e]
  exact (convex_iInter fun i => convex_iInter fun _ => h i _).inter (h _ 0)

theorem C0_nonempty : (C0 p t ht).Nonempty := by
  have hm : (0:ℝ) < (m:ℝ)+2 := by positivity
  let u : Pt (m+1) := ⟨fun _ => (1 / (m+2) : NNReal), by
    change (∑ _ : Fin (m+2), (1 / (m+2) : NNReal)) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp⟩
  have hu : ∀ i, (B p t ht).coord i (affE (B p t ht) u) = 1 / ((m:ℝ)+2) := by
    intro i
    rw [coord_affE_self]
    show (((1 / (m+2) : NNReal)) : ℝ) = 1 / ((m:ℝ)+2)
    push_cast
    rfl
  refine ⟨affE (B p t ht) u, fun i _ => ?_, ?_⟩
  · rw [hu]
    exact cut_lt m
  · show 0 < (B p t ht).coord (apex m) (affE (B p t ht) u)
    rw [hu]
    positivity

/-! ### The facet on the boundary hyperplane -/

def proj (m : ℕ) : Eu (m+1) →L[ℝ] Eu m :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm : (Fin m → ℝ) →L[ℝ] Eu m).comp
    (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (j.succ : Fin (m+1)))

theorem proj_apply (z : Eu (m+1)) (j : Fin m) : proj m z j = z j.succ := rfl

def B' : AffineBasis (Fin (m+1)) ℝ (Eu m) := cornerBasis (proj m (base p t)) t ht.ne'

theorem apex_succAbove_zero : (apex m).succAbove 0 = 0 :=
  Fin.succ_succAbove_zero _

theorem apex_succAbove_succ (k : Fin m) : (apex m).succAbove k.succ = k.succ.succ := by
  rw [apex, Fin.succ_succAbove_succ, Fin.zero_succAbove]

theorem proj_vertex (i : Fin (m+1)) : proj m (B p t ht ((apex m).succAbove i)) = B' p t ht i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [apex_succAbove_zero]
    rfl
  · rw [apex_succAbove_succ]
    show proj m (base p t + t • EuclideanSpace.single k.succ (1:ℝ)) =
      proj m (base p t) + t • EuclideanSpace.single k (1:ℝ)
    rw [map_add, map_smul]
    congr 2
    refine PiLp.ext fun j => ?_
    rw [proj_apply, EuclideanSpace.single_apply, EuclideanSpace.single_apply]
    simp only [Fin.succ_inj]

theorem proj_facet (u : Pt m) :
    proj m (affE (fun j => B p t ht ((apex m).succAbove j)) u) = affE (B' p t ht) u := by
  simp only [affE_apply, map_sum, map_smul, proj_vertex]

theorem facet_coord (z : Eu (m+1)) (h : (B p t ht).coord (apex m) z = 0) (i : Fin (m+1)) :
    (B' p t ht).coord i (proj m z) = (B p t ht).coord ((apex m).succAbove i) z := by
  have hs : ∀ k : Fin m, (B' p t ht).coord k.succ (proj m z) =
      (B p t ht).coord k.succ.succ z := by
    intro k
    rw [B', B, corner_coord_succ, corner_coord_succ, proj_apply, proj_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · have h1 := (B' p t ht).sum_coord_apply_eq_one (proj m z)
    have h2 := (B p t ht).sum_coord_apply_eq_one z
    rw [Fin.sum_univ_succ] at h1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h] at h2
    simp only [hs] at h1
    rw [apex_succAbove_zero]
    linarith
  · rw [hs, apex_succAbove_succ]

end Model

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB
end
