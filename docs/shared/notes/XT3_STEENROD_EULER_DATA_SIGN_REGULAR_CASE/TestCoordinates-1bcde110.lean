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

section ZeroSliceChart
open TopologicalSpace
open scoped Topology
variable {B V N Z : Type} [TopologicalSpace B] [TopologicalSpace V] [TopologicalSpace N]
    [TopologicalSpace Z] [Zero N]
    (X : Set B) (P : PartialHomeomorph B (N × V))
    (hP : ∀ y ∈ P.source, (P y).1 = 0 ↔ y ∈ X)

include hP in
theorem slice_embed (g : C(Z,V)) (hg : Topology.IsOpenEmbedding g)
    (h : ∀ z, (0,g z) ∈ P.target) :
    ∃ f : C(Z,↥X), Topology.IsOpenEmbedding f ∧
      ∀ z, (f z).val ∈ P.source ∧ P (f z).val = (0,g z) := by
  have h0 (z : Z) : P.symm (0,g z) ∈ X :=
    (hP _ (P.map_target (h z))).mp (congrArg Prod.fst (P.right_inv (h z)))
  let f : C(Z,↥X) :=
    ⟨fun z => ⟨P.symm (0,g z),h0 z⟩,
      (P.symm.continuousOn.comp_continuous (continuous_const.prod_mk g.continuous) h).subtype_mk _⟩
  have hf (z : Z) : (f z).val ∈ P.source ∧ P (f z).val = (0,g z) :=
    ⟨P.map_target (h z),P.right_inv (h z)⟩
  refine ⟨f,Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous ?_ ?_,hf⟩
  · intro z w he
    exact hg.injective (congrArg Prod.snd (((hf z).2.symm.trans
      (congrArg (fun u : ↥X => P u.val) he)).trans (hf w).2))
  intro W hW
  have e : f '' W = Subtype.val ⁻¹' (P.symm '' (P.target ∩ Prod.snd ⁻¹' (g '' W))) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(0,g z),⟨h z,z,hz,rfl⟩,rfl⟩
    · rintro ⟨u,⟨hu,z,hz,he⟩,hy⟩
      have h0' := (hP _ (P.map_target hu)).mpr (hy.symm ▸ y.2)
      rw [P.right_inv hu] at h0'
      have heq : (0,g z) = u := Prod.ext h0'.symm he
      exact ⟨z,hz,Subtype.ext ((congrArg P.symm heq).trans hy)⟩
  rw [e]
  exact (P.symm.isOpen_image_of_subset_source
    (P.open_target.inter ((hg.isOpenMap W hW).preimage continuous_snd))
    Set.inter_subset_left).preimage continuous_subtype_val

include hP in
theorem zero_projection (U : Opens B) :
    ∃ (W : Opens B) (_ : W ≤ U) (ρ : C(W,↥X)),
      (∀ z ∈ U, z ∈ P.source → z ∈ X → z ∈ W) ∧
      (∀ z : ↥X, ∀ h : z.val ∈ W, ρ ⟨z.val,h⟩ = z) ∧
      ∀ z : W, z.val ∈ P.source ∧ (ρ z).val ∈ P.source ∧ P (ρ z).val = (0,(P z.val).2) := by
  let W : Opens B := ⟨(U : Set B) ∩ (P.source ∩ {z | (0,(P z).2) ∈ P.target}), by
    apply U.2.inter
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have h : ContinuousAt (fun x => ((0 : N),(P x).2)) z :=
      continuousAt_const.prod ((P.continuousOn.continuousAt
        (P.open_source.mem_nhds hz.1)).snd)
    exact Filter.inter_mem (P.open_source.mem_nhds hz.1) (h (P.open_target.mem_nhds hz.2))⟩
  have ht (z : W) : (0,(P z.val).2) ∈ P.target := z.2.2.2
  have hv (z : W) : P.symm (0,(P z.val).2) ∈ X :=
    (hP _ (P.map_target (ht z))).mp (congrArg Prod.fst (P.right_inv (ht z)))
  have hc : Continuous (fun z : W => P z.val) :=
    P.continuousOn.comp_continuous continuous_subtype_val (fun z => z.2.2.1)
  let ρ : C(W,↥X) := ⟨fun z => ⟨P.symm (0,(P z.val).2),hv z⟩,
    (P.symm.continuousOn.comp_continuous (continuous_const.prod_mk hc.snd) ht).subtype_mk _⟩
  refine ⟨W,fun _ h => h.1,ρ,?_,?_,fun z => ⟨z.2.2.1,P.map_target (ht z),P.right_inv (ht z)⟩⟩
  · intro z hz hz' h
    refine ⟨hz,hz',?_⟩
    change (0,(P z).2) ∈ P.target
    rw [← (hP _ hz').mpr h]
    exact P.map_source hz'
  · intro z hz
    apply Subtype.ext
    change P.symm (0,(P z.val).2) = z.val
    rw [← (hP _ hz.2.1).mpr z.2]
    exact P.left_inv hz.2.1

end ZeroSliceChart
open ImplicitAtlas.Full.HA.PointHomology
theorem vertex_neg (p : ℕ) (j : Fin p) : standardVertices p 0 j = -1 := by
  change EuclideanSpace.proj j (standardVertices p 0) = (-1 : ℝ)
  simp only [standardVertices, Fin.cons_zero, map_neg, map_sum, PiLp.proj_apply,
    EuclideanSpace.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]


section SmallSlice
open TopologicalSpace
open scoped Topology
open ImplicitAtlas.Full.HA.PointHomology

variable {B : Type} [TopologicalSpace B] {p r : ℕ}
    (X : Set B) (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn p))
    (hP : ∀ y ∈ P.source, (P y).1 = 0 ↔ y ∈ X)

theorem squeeze_start (c : ℝ) : squeeze p c (standardVertices p 0) = 0 := by
  apply PiLp.ext
  intro i
  change c * (shrinkReal (standardVertices p 0 i) - shrinkReal (-1)) = 0
  rw [vertex_neg,sub_self,mul_zero]

include hP in
theorem test_coordinates (x : ↥X) (hx : x.val ∈ P.source) (h0 : P x.val = 0)
    (U : Opens B) (hU : x.val ∈ U) :
    ∃ (c : ℝ) (_ : 0 < c) (f : C(VFC.Rn p,↥X)) (_ : Topology.IsOpenEmbedding f)
      (W : Opens B) (_ : W ≤ U) (ρ : C(W,↥X)),
      f (standardVertices p 0) = x ∧
      (∀ v, (f v).val ∈ W ∧ P (f v).val = (0,squeeze p c v)) ∧
      (∀ z : ↥X, ∀ h : z.val ∈ W, ρ ⟨z.val,h⟩ = z) ∧
      ∀ z : W, z.val ∈ P.source ∧ (ρ z).val ∈ P.source ∧
        P (ρ z).val = (0,(P z.val).2) := by
  obtain ⟨W,hWU,ρ,hW,hρ,hproj⟩ := zero_projection X P hP U
  let j : VFC.Rn p → VFC.Rn r × VFC.Rn p := fun z => (0,z)
  have hj : Continuous j := continuous_const.prod_mk continuous_id
  have he : j 0 = P x.val := h0.symm
  have ht : j 0 ∈ P.target := he.symm ▸ P.map_source hx
  have hmem : j ⁻¹' (P.target ∩ P.symm ⁻¹' (U : Set B)) ∈ 𝓝 0 := by
    refine hj.continuousAt (Filter.inter_mem (P.open_target.mem_nhds ht) ?_)
    exact P.symm.continuousOn.continuousAt (P.open_target.mem_nhds ht)
      (U.2.mem_nhds (by rw [he,P.left_inv hx];exact hU))
  obtain ⟨c,hc,h⟩ := squeeze_small p hmem
  obtain ⟨f,hf,hf'⟩ := slice_embed X P hP ⟨squeeze p c,(squeeze_open p c hc).continuous⟩
    (squeeze_open p c hc) (fun z => (h z).1)
  refine ⟨c,hc,f,hf,W,hWU,ρ,?_,?_,hρ,hproj⟩
  · refine Subtype.ext (P.injOn (hf' _).1 hx ?_)
    change P (f (standardVertices p 0)).val = _
    rw [(hf' _).2,h0]
    exact Prod.ext rfl (squeeze_start c)
  · intro v
    have hs : P (f v).val = j (squeeze p c v) := (hf' v).2
    have hu : P.symm (j (squeeze p c v)) ∈ U := (h v).2
    rw [← hs,P.left_inv (hf' _).1] at hu
    exact ⟨hW _ hu (hf' _).1 (f v).2,hs⟩

end SmallSlice
#print axioms shrinkReal_mono
#print axioms shrinkReal_bound
#print axioms shrinkReal_open
#print axioms squeeze_coord
#print axioms squeeze_open
#print axioms squeeze_small
#print axioms slice_embed
#print axioms zero_projection
#print axioms vertex_neg
#print axioms squeeze_start
#print axioms test_coordinates
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

