import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Homology
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients

open Bundle TopologicalSpace
open scoped Manifold ContDiff Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 500000

section Compression
open TopologicalSpace
open scoped Topology

def shrinkReal (x : ℝ) := x / (1 + |x|)

theorem shrinkReal_mono : StrictMono shrinkReal := by
  intro x y h
  unfold shrinkReal
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans h.le)]
    nlinarith
  rcases le_total y 0 with hy|hy
  · rw [abs_of_nonpos hx,abs_of_nonpos hy]
    nlinarith
  rw [abs_of_nonpos hx,abs_of_nonneg hy]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy]

theorem shrinkReal_bound (x : ℝ) : ‖shrinkReal x‖ < 1 := by
  rw [shrinkReal,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1 + |x| by positivity),
    div_lt_one (by positivity)]
  linarith

theorem shrinkReal_open : Topology.IsOpenEmbedding shrinkReal := by
  have hc : Continuous shrinkReal := continuous_id.div (continuous_const.add continuous_id.abs)
    (fun x => ne_of_gt (by positivity))
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc
    shrinkReal_mono.injective ?_
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,b,⟨h₁,h₂⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hx)
  refine Filter.mem_of_superset (Ioo_mem_nhds (shrinkReal_mono h₁) (shrinkReal_mono h₂)) ?_
  intro y hy
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc (h₁.trans h₂).le hc.continuousOn
    (show y ∈ Set.Icc (shrinkReal a) (shrinkReal b) from ⟨hy.1.le,hy.2.le⟩)
  rw [← hz] at hy
  exact ⟨z,hsub ⟨shrinkReal_mono.lt_iff_lt.mp hy.1,shrinkReal_mono.lt_iff_lt.mp hy.2⟩,hz⟩

variable (p : ℕ) (c : ℝ)

def squeeze (x : VFC.Rn p) : VFC.Rn p :=
  (EuclideanSpace.equiv (Fin p) ℝ).symm
    (fun i => c * (shrinkReal (x i) - shrinkReal (-1)))

theorem squeeze_coord (hc : 0 < c) (i : Fin p) (x y : VFC.Rn p) :
    squeeze p c x i < squeeze p c y i ↔ x i < y i := by
  change c * (shrinkReal (x i) - shrinkReal (-1)) < c * (shrinkReal (y i) - shrinkReal (-1)) ↔ _
  have hm : StrictMono (fun z : ℝ => c * (shrinkReal z - shrinkReal (-1))) :=
    fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_right (shrinkReal_mono h) _) hc
  exact hm.lt_iff_lt

theorem squeeze_open (hc : 0 < c) : Topology.IsOpenEmbedding (squeeze p c) := by
  let E := (EuclideanSpace.equiv (Fin p) ℝ).toHomeomorph
  let g := fun _ : Fin p => fun z => c * (shrinkReal z - shrinkReal (-1))
  have hg (i : Fin p) : Topology.IsOpenEmbedding (g i) := by
    let e : ℝ ≃ₜ ℝ := (Homeomorph.addRight (-shrinkReal (-1))).trans
      (Homeomorph.smulOfNeZero c hc.ne')
    exact e.isOpenEmbedding.comp shrinkReal_open
  have ho : IsOpenMap (Pi.map g) :=
    IsOpenMap.piMap (fun i => (hg i).isOpenMap) (by
      change Set.Finite _
      exact Set.toFinite _)
  have hi : Function.Injective (Pi.map g) :=
    fun _ _ h => funext fun i => (hg i).injective (congrFun h i)
  have ht : Continuous (Pi.map g) :=
    continuous_pi fun i => (hg i).continuous.comp (continuous_apply i)
  exact E.symm.isOpenEmbedding.comp
    ((Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ht hi ho).comp E.isOpenEmbedding)

theorem squeeze_small {V : Set (VFC.Rn p)} (h : V ∈ 𝓝 (0 : VFC.Rn p)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, squeeze p c x ∈ V := by
  let E := (EuclideanSpace.equiv (Fin p) ℝ).symm
  have he : E ⁻¹' V ∈ 𝓝 0 := E.continuous.continuousAt (by rw [map_zero];exact h)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε/2,half_pos hε,fun x => hball ?_⟩
  change (fun i => ε/2 * (shrinkReal (x i) - shrinkReal (-1))) ∈ Metric.ball (0 : Fin p → ℝ) ε
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hε]
  intro i
  have hlt := lt_of_le_of_lt (norm_sub_le (shrinkReal (x i)) (shrinkReal (-1)))
    (add_lt_add (shrinkReal_bound (x i)) (shrinkReal_bound (-1)))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (half_pos hε)]
  rw [Real.norm_eq_abs] at hlt
  nlinarith

end Compression

section ShrunkOrientation
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
open ImplicitAtlas.Full.HA.Impl.LocalCross

variable (p : ℕ) (c : ℝ)
def centeredSqueeze : C(VFC.Rn p,VFC.Rn p) :=
  ⟨fun x => squeeze p c x - squeeze p c 0,by
    have h : Continuous (squeeze p c) :=
      (EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp
        (continuous_pi fun i => continuous_const.mul
          (((show Continuous shrinkReal from shrinkReal_open.continuous).comp
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).sub continuous_const))
    exact h.sub continuous_const⟩

theorem same_coordinate (hc : 0 < c) (x : VFC.Rn p) (hx : x ≠ 0) :
    ∃ i : Fin p, (0 < x i ∧ 0 < centeredSqueeze p c x i) ∨
      (x i < 0 ∧ centeredSqueeze p c x i < 0) := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (PiLp.ext h)
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  rcases lt_or_gt_of_ne hi with h|h
  · exact Or.inr ⟨h,sub_neg.mpr ((squeeze_coord p c hc i x 0).mpr h)⟩
  exact Or.inl ⟨h,sub_pos.mpr ((squeeze_coord p c hc i 0 x).mpr h)⟩

theorem center_ne (hc : 0 < c) : Set.MapsTo (centeredSqueeze p c) {0}ᶜ {0}ᶜ :=
  fun _ hx hy => hx ((squeeze_open p c hc).injective (sub_eq_zero.mp hy))

theorem centered_action (hc : 0 < c) (R : Type) [CommRing R]
    (a : HA.pointH R (0 : VFC.Rn p) p) :
    HA.pointMap R 0 0 p (centeredSqueeze p c) (center_ne p c hc) a = a := by
  let f := centeredSqueeze p c
  let H : C(VFC.Rn p × unitInterval,VFC.Rn p) :=
    ⟨fun z => (1-z.2.val) • f z.1 + z.2.val • z.1,by fun_prop⟩
  have hi : Set.MapsTo (ContinuousMap.id (VFC.Rn p)) {0}ᶜ {0}ᶜ := fun _ h => h
  refine (pointMap_homotopy R 0 0 p f _ (center_ne p c hc) hi H ?_ ?_ ?_ a).trans
    (pointMap_id R _ _ hi a)
  · intro z
    change f z = (1-(0:ℝ)) • f z + (0:ℝ) • z
    simp
  · intro z
    change z = (1-(1:ℝ)) • f z + (1:ℝ) • z
    simp
  intro z hz t h
  have hp (i : Fin p) : (1-t.val) * f z i + t.val * z i = 0 :=
    congrArg (fun y : VFC.Rn p => y i) h
  obtain ⟨i,hp'|hn'⟩ := same_coordinate p c hc z hz
  · change 0 < z i ∧ 0 < f z i at hp'
    rcases lt_or_eq_of_le t.2.1 with ht|ht
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) hp'.2.le)
        (mul_pos ht hp'.1)).ne' (hp i)
    · have h' := hp i
      rw [← ht,sub_zero,one_mul,zero_mul,add_zero] at h'
      exact hp'.2.ne' h'
  · change z i < 0 ∧ f z i < 0 at hn'
    rcases lt_or_eq_of_le t.2.1 with ht|ht
    · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr t.2.2) hn'.2.le) (mul_neg_of_pos_of_neg ht hn'.1)).ne (hp i)
    · have h' := hp i
      rw [← ht,sub_zero,one_mul,zero_mul,add_zero] at h'
      exact hn'.2.ne h'

end ShrunkOrientation
#print axioms shrinkReal_mono
#print axioms shrinkReal_bound
#print axioms shrinkReal_open
#print axioms squeeze_coord
#print axioms squeeze_open
#print axioms squeeze_small
#print axioms same_coordinate
#print axioms center_ne
#print axioms centered_action
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

