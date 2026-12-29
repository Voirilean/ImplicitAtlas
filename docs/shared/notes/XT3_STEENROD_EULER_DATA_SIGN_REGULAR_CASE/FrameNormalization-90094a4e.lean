import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Homology
import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main

import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Alg
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Support
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Local
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
import ImplicitAtlas.Specs.Full.SA.SectionEulerSignReduction
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkVanishing.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.Basic

import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000


private theorem basic_product_t2 (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] : T2Space (X × Y) := inferInstance

private theorem metric_t2 (X : Type) [MetricSpace X] : T2Space X := by
  constructor
  intro x y h
  let d := dist x y / 2
  have hd : 0 < d := half_pos (dist_pos.mpr h)
  refine ⟨Metric.ball x d,Metric.ball y d, Metric.isOpen_ball,Metric.isOpen_ball,
    Metric.mem_ball_self hd,Metric.mem_ball_self hd, Set.disjoint_left.mpr ?_⟩
  intro z hx hy
  have h₁ : dist x z < d := by rw [dist_comm]; exact hx
  have h₂ : dist z y < d := hy
  exact (not_lt_of_ge (dist_triangle x z y)) ((add_lt_add h₁ h₂).trans_eq (add_halves _))

private theorem euclidean_t2 (p : ℕ) : T2Space (VFC.Rn p) :=
  metric_t2 (EuclideanSpace ℝ (Fin p))

private theorem blocks_t2 (p q : ℕ) : T2Space (VFC.Rn p × VFC.Rn q) :=
  @basic_product_t2 (VFC.Rn p) (VFC.Rn q) _ _ (euclidean_t2 p) (euclidean_t2 q)

section ExtraGeometry
attribute [local instance] euclidean_t2 blocks_t2
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 500000


section NormalSplitting
variable {n p r : ℕ}

theorem kernel_split (A : VFC.Rn n →L[ℝ] VFC.Rn r) (hs : Function.Surjective A)
    (hd : p + r = n) :
    ∃ P : VFC.Rn n →L[ℝ] VFC.Rn p, Function.Bijective (A.prod P) := by
  let L := A.toLinearMap
  have hk := L.finrank_range_add_finrank_ker
  rw [show LinearMap.range L = ⊤ from LinearMap.range_eq_top.mpr hs,finrank_top] at hk
  have hdim : Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ (VFC.Rn p) := by
    simp [VFC.Rn] at hk ⊢
    omega
  let e : (LinearMap.ker L) ≃ₗ[ℝ] VFC.Rn p := LinearEquiv.ofFinrankEq _ _ hdim
  obtain ⟨P,hP⟩ := LinearMap.exists_extend e.toLinearMap
  have he : Function.Injective (L.prod P) := by
    intro x y h
    have hL : L (x-y) = 0 := (map_sub L x y).trans (sub_eq_zero.mpr (congrArg Prod.fst h))
    have hp : P (x-y) = 0 := (map_sub P x y).trans (sub_eq_zero.mpr (congrArg Prod.snd h))
    let z : LinearMap.ker L := ⟨x-y,hL⟩
    have hz : e z = 0 := (LinearMap.congr_fun hP z).symm.trans hp
    exact sub_eq_zero.mp (congrArg Subtype.val (e.map_eq_zero_iff.mp hz))
  have he' : Module.finrank ℝ (VFC.Rn n) =
      Module.finrank ℝ (VFC.Rn r × VFC.Rn p) := by
    rw [Module.finrank_prod]
    simp [VFC.Rn]
    omega
  exact ⟨P.toContinuousLinearMap,he,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he').mp he⟩

theorem local_split (F : VFC.Rn n → VFC.Rn r) (x : VFC.Rn n)
    (hF : ContDiffAt ℝ ∞ F x) (hx : F x = 0)
    (hs : Function.Surjective (fderiv ℝ F x)) (hd : p+r=n) :
    ∃ (Q : PartialHomeomorph (VFC.Rn n) (VFC.Rn r × VFC.Rn p))
      (L : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p)),
      x ∈ Q.source ∧ Q x = 0 ∧ (∀ z, (Q z).1 = F z) ∧
        HasStrictFDerivAt Q (L : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn p)) x := by
  let A := fderiv ℝ F x
  obtain ⟨P,hP⟩ := kernel_split A hs hd
  let L : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p) :=
    (LinearEquiv.ofBijective (A.prod P).toLinearMap hP).toContinuousLinearEquiv
  let G := fun z => (F z,P z - P x)
  have h : HasStrictFDerivAt G (L : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn p)) x :=
    (hF.hasStrictFDerivAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).prod
      (P.hasStrictFDerivAt.sub_const (P x))
  refine ⟨h.toPartialHomeomorph G,L,h.mem_toPartialHomeomorph_source,?_,fun _ => rfl,h⟩
  exact Prod.ext hx (sub_self _)

end NormalSplitting

section SectionCoordinates
variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) (x : ↥(VFC.zeros s)) {p : ℕ}

def sectionInChart (v : VFC.Rn n) : VFC.Rn r :=
  let y := (chartAt (VFC.Rn n) x.val).symm v
  (trivializationAt (VFC.Rn r) E x.val (TotalSpace.mk' (VFC.Rn r) y (s y))).2

omit [T2Space B] in
theorem regular_coordinates (hs : VFC.regular s) (hd : p+r=n) :
    let c := chartAt (VFC.Rn n) x.val
    let e := trivializationAt (VFC.Rn r) E x.val
    ∃ (Q : PartialHomeomorph (VFC.Rn n) (VFC.Rn r × VFC.Rn p))
      (L : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p))
      (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn p)),
      x.val ∈ P.source ∧ P x.val = 0 ∧
      (∀ y ∈ P.source, y ∈ c.source ∧ y ∈ e.baseSet ∧ P y = Q (c y) ∧
        (P y).1 = (e ((asBundleSection s).toMap r y)).2 ∧
        ((P y).1 = 0 ↔ y ∈ VFC.zeros s)) ∧
      HasStrictFDerivAt Q (L : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn p)) (c x.val) := by
  intro c e
  have hxc : x.val ∈ c.source := mem_chart_source _ _
  have hxe : x.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hx : sectionInChart s x (c x.val) = 0 := by
    change (e (TotalSpace.mk' (VFC.Rn r) (c.symm (c x.val)) (s (c.symm (c x.val))))).2 = 0
    rw [c.left_inv hxc]
    change e.continuousLinearEquivAt ℝ x.val hxe (s x.val) = 0
    rw [show s x.val = 0 from x.2,map_zero]
  have hs' : ContMDiff 𝓘(ℝ,VFC.Rn n) (𝓘(ℝ,VFC.Rn n).prod 𝓘(ℝ,VFC.Rn r)) ∞
      (fun y : B => TotalSpace.mk' (VFC.Rn r) y (s y)) := s.contMDiff_toFun
  have hF : ContDiffAt ℝ ∞ (sectionInChart s x) (c x.val) := by
    have hc : ContMDiffAt 𝓘(ℝ,VFC.Rn n) 𝓘(ℝ,VFC.Rn n) ∞ c.symm (c x.val) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hxc))
    exact PhaseOne.contDiffAt_fibre_comp x.val
      (fun z => TotalSpace.mk' (VFC.Rn r) (c.symm z) (s (c.symm z)))
      ((hs' _).comp _ hc) (show c.symm (c x.val) ∈ e.baseSet by rw [c.left_inv hxc];exact hxe)
  obtain ⟨Q,L,hQ,hQ0,hQf,hQd⟩ :=
    local_split (sectionInChart s x) (c x.val) hF hx (hs x.val x.2) hd
  let P := (c.restrOpen e.baseSet e.open_baseSet).trans Q
  refine ⟨Q,L,P,⟨⟨hxc,hxe⟩,hQ⟩,hQ0,?_,hQd⟩
  intro y hy
  have hc : y ∈ c.source := hy.1.1
  have he : y ∈ e.baseSet := hy.1.2
  have hf : (P y).1 = (e ((asBundleSection s).toMap r y)).2 := by
    refine (hQf (c y)).trans ?_
    change (e (TotalSpace.mk' (VFC.Rn r) (c.symm (c y)) (s (c.symm (c y))))).2 = _
    rw [c.left_inv hc]
    rfl
  refine ⟨hc,he,rfl,hf,?_⟩
  rw [hf]
  exact (e.continuousLinearEquivAt ℝ y he).map_eq_zero_iff

end SectionCoordinates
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

section ModelCross
open ImplicitAtlas.Full.HA
variable (R : Type) [CommRing R]
def modelGamma (p : ℕ) : pointH R (0 : VFC.Rn p) p :=
  relCast R (vectorOrientation_eq R p (VFC.Rn p)) (standardGenerator R p)

def modelCross (l : RelativeShuffleLeibniz R) (p q : ℕ) :
    pointH R ((0 : VFC.Rn p),(0 : VFC.Rn q)) (p+q) :=
  pointCross R l (0 : VFC.Rn p) (0 : VFC.Rn q) p q (modelGamma R p ⊗ₜ[R] modelGamma R q)
end ModelCross


section Joined
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.Impl.LocalCross
variable (R : Type) [CommRing R]
variable (p q : ℕ) (f : C(VFC.Rn (p+q),VFC.Rn p × VFC.Rn q))
    (hf : Topology.IsOpenEmbedding f) (h0 : f 0 = (0,0))

def joinedGamma :
    pointH R ((0 : VFC.Rn p),(0 : VFC.Rn q)) (p+q) :=
  pointMap R 0 (0,0) (p+q) f (mapsTo_punctured f hf.injective _ _ h0) (modelGamma R (p+q))


end Joined

section OrderedBlocks
open ImplicitAtlas.Full.HA

def blocks {p q k : ℕ} (e : Fin p ⊕ Fin q ≃ Fin k) :
    VFC.Rn k ≃ₜ (VFC.Rn p × VFC.Rn q) where
  toFun x := ((EuclideanSpace.equiv (Fin p) ℝ).symm (fun i => x (e (.inl i))),
    (EuclideanSpace.equiv (Fin q) ℝ).symm (fun j => x (e (.inr j))))
  invFun u := (EuclideanSpace.equiv (Fin k) ℝ).symm
    (fun i => Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm i))
  left_inv x := by
    apply PiLp.ext
    intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    change Sum.elim (fun j => x (e (.inl j))) (fun j => x (e (.inr j))) (e.symm (e a)) = x (e a)
    rw [e.symm_apply_apply]
    cases a <;> rfl
  right_inv u := by
    refine Prod.ext (PiLp.ext (fun i => ?_)) (PiLp.ext (fun i => ?_))
    · change Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm (e (.inl i))) = u.1 i
      rw [e.symm_apply_apply]; rfl
    · change Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm (e (.inr i))) = u.2 i
      rw [e.symm_apply_apply]; rfl
  continuous_toFun := ((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp
    (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) (e (.inl i))).continuous)).prod_mk
    ((EuclideanSpace.equiv (Fin q) ℝ).symm.continuous.comp
      (continuous_pi fun j => (EuclideanSpace.proj (𝕜 := ℝ) (e (.inr j))).continuous))
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    cases e.symm i with
    | inl j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst
    | inr j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd

/-- The section frame puts the p normal coordinates first. The cochain model
uses the q test coordinates first. This permutation is fixed before taking
any coefficient ring. -/
def normalBlocks (p q : ℕ) : VFC.Rn (p+q) ≃ₜ (VFC.Rn p × VFC.Rn q) :=
  blocks (((Equiv.sumComm (Fin p) (Fin q)).trans finSumFinEquiv).trans (finCongr (Nat.add_comm q p)))

theorem normalBlocks_zero (p q : ℕ) : normalBlocks p q 0 = (0,0) := rfl


end OrderedBlocks

section ProductParametrization
open TopologicalSpace
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

theorem invert_image (d : C(X,Y)) (hd : Topology.IsOpenEmbedding d) (D : Opens X) :
    ∃ (M : Opens Y) (j : C(M,X)), Topology.IsOpenEmbedding j ∧
      (∀ x ∈ D, d x ∈ M) ∧ ∀ m : M, j m ∈ D ∧ d (j m) = m.val := by
  let M : Opens Y := ⟨d '' (D : Set X),hd.isOpenMap _ D.2⟩
  have h (m : M) : ∃ x ∈ D, d x = m.val := m.2
  choose k hk he using h
  have hc : Continuous k := hd.isInducing.continuous_iff.mpr
    (by rw [show d ∘ k = (Subtype.val : M → Y) from funext he]; exact continuous_subtype_val)
  let j : C(M,X) := ⟨k,hc⟩
  have eq (m : M) : d (j m) = m.val := he m
  refine ⟨M,j,Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc ?_ ?_,
    fun x hx => ⟨x,hx,rfl⟩,fun m => ⟨hk m,he m⟩⟩
  · intro x y hxy
    exact Subtype.ext ((eq x).symm.trans ((congrArg d hxy).trans (eq y)))
  intro V hV
  have e : j '' V = d ⁻¹' (Subtype.val '' V) := by
    ext x
    constructor
    · rintro ⟨m,hm,rfl⟩
      exact ⟨m,hm,(eq m).symm⟩
    · rintro ⟨m,hm,he'⟩
      exact ⟨m,hm,hd.injective ((eq m).trans he')⟩
  rw [e]
  exact (M.2.isOpenMap_subtype_val V hV).preimage d.continuous

theorem inverse_image_chart (P : PartialHomeomorph B Y) (k : C(X,Y))
    (hk : Topology.IsOpenEmbedding k) (ht : ∀ x, k x ∈ P.target) :
    ∃ ψ : C(X,B), Topology.IsOpenEmbedding ψ ∧
      ∀ x, ψ x ∈ P.source ∧ P (ψ x) = k x := by
  let ψ : C(X,B) := ⟨P.symm ∘ k,P.symm.continuousOn.comp_continuous k.continuous ht⟩
  have he (x : X) : P (ψ x) = k x := P.right_inv (ht x)
  refine ⟨ψ,Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ψ.continuous ?_ ?_,
    fun x => ⟨P.map_target (ht x),he x⟩⟩
  · exact fun x y h => hk.injective ((he x).symm.trans ((congrArg P h).trans (he y)))
  intro V hV
  change IsOpen ((P.symm ∘ k) '' V)
  rw [Set.image_comp]
  apply P.symm.isOpen_image_of_subset_source (hk.isOpenMap V hV)
  rintro _ ⟨x,_,rfl⟩
  exact ht x

variable {N V : Type} [TopologicalSpace N] [TopologicalSpace V] [Zero N] [Zero V]

/-- Parametrization of the two product charts by the same open subset.
The inverse coordinate j is itself an open embedding and can therefore
be used for excision of the singular point class. -/
theorem product_coordinates (P : PartialHomeomorph B (N × V))
    (f : C(V,Y)) (hf : Topology.IsOpenEmbedding f)
    (g : C(V,V)) (hg : Topology.IsOpenEmbedding g) (base : Y → B)
    (hf' : ∀ v, base (f v) ∈ P.source ∧ P (base (f v)) = (0,g v))
    (H : Opens B) (hH : base (f 0) ∈ H) :
    ∃ (M : Opens (N × Y)) (_ : ((0 : N),f 0) ∈ M)
      (j : C(M,N × V)) (ψ : C(M,B)),
      Topology.IsOpenEmbedding j ∧ Topology.IsOpenEmbedding ψ ∧
      (∀ m, ContinuousMap.prodMap (ContinuousMap.id N) f (j m) = m.val) ∧
      (∀ m, ψ m ∈ H ∧ ψ m ∈ P.source ∧ P (ψ m) = ((j m).1,g (j m).2)) ∧
      (∀ m, m.val.1 = 0 → ψ m = base m.val.2) := by
  let d := ContinuousMap.prodMap (ContinuousMap.id N) f
  let b := ContinuousMap.prodMap (ContinuousMap.id N) g
  have hid : Topology.IsOpenEmbedding (ContinuousMap.id N) := .id
  have hd : Topology.IsOpenEmbedding d := hid.prodMap hf
  have hb : Topology.IsOpenEmbedding b := hid.prodMap hg
  let T := P.target ∩ P.symm ⁻¹' (H : Set B)
  have hT : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    exact Filter.inter_mem (P.open_target.mem_nhds hu.1)
      (P.symm.continuousOn.continuousAt (P.open_target.mem_nhds hu.1) (H.2.mem_nhds hu.2))
  let D : Opens (N × V) := ⟨b ⁻¹' T, hT.preimage b.continuous⟩
  have h0 : ((0 : N),(0 : V)) ∈ D := by
    change ((0 : N),g 0) ∈ T
    rw [← (hf' 0).2]
    refine ⟨P.map_source (hf' 0).1,?_⟩
    change P.symm (P (base (f 0))) ∈ H
    rw [P.left_inv (hf' 0).1]
    exact hH
  obtain ⟨M,j,hj,hm,hj'⟩ := invert_image d hd D
  have hmem (m : M) : b (j m) ∈ T := (hj' m).1
  obtain ⟨ψ,hψ,hψ'⟩ := inverse_image_chart P (b.comp j) (hb.comp hj)
    (fun m => (hmem m).1)
  refine ⟨M,hm _ h0,j,ψ,hj,hψ,fun m => (hj' m).2,fun m => ⟨?_,hψ' m⟩,?_⟩
  · have h : P.symm (b.comp j m) ∈ H := (hmem m).2
    rw [← (hψ' m).2,P.left_inv (hψ' m).1] at h
    exact h
  intro m hm0
  have h1 : (j m).1 = 0 := (congrArg Prod.fst (hj' m).2).trans hm0
  have h2 : f (j m).2 = m.val.2 := congrArg Prod.snd (hj' m).2
  rw [← h2]
  apply P.injOn (hψ' m).1 (hf' _).1
  rw [(hψ' m).2,(hf' _).2]
  exact Prod.ext h1 rfl

end ProductParametrization

section ProductLift
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.Impl.LocalCross

variable (R : Type) [CommRing R] (l : RelativeShuffleLeibniz R)
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {r p : ℕ}

theorem model_natural (r : ℕ) (y : Y) (f : C(VFC.Rn p,Y))
    (hf : Set.MapsTo f {0}ᶜ {y}ᶜ)
    (h : Set.MapsTo (ContinuousMap.prodMap (ContinuousMap.id (VFC.Rn r)) f)
      {((0 : VFC.Rn r),(0 : VFC.Rn p))}ᶜ {((0 : VFC.Rn r),y)}ᶜ) :
    pointMap R (0,0) (0,y) (r+p) (ContinuousMap.prodMap (ContinuousMap.id (VFC.Rn r)) f) h
      (modelCross R l r p) =
    pointCross R l 0 y r p (modelGamma R r ⊗ₜ[R] pointMap R 0 y p f hf (modelGamma R p)) := by
  have hi : Set.MapsTo (ContinuousMap.id (VFC.Rn r)) {0}ᶜ {0}ᶜ := fun _ h => h
  unfold modelCross
  rw [pointCross_natural R l _ _ _ _ _ _ hi hf h,pointMap_id R _ _ hi]

theorem model_pair_map (r : ℕ) (y : Y) (f : C(VFC.Rn p,Y))
    (hf : Set.MapsTo f {0}ᶜ {y}ᶜ) :
    Set.MapsTo (ContinuousMap.prodMap (ContinuousMap.id (VFC.Rn r)) f)
      {((0 : VFC.Rn r),(0 : VFC.Rn p))}ᶜ {((0 : VFC.Rn r),y)}ᶜ := by
  intro z hz h
  apply hz
  have e : ContinuousMap.prodMap (ContinuousMap.id (VFC.Rn r)) f z = (0,y) := h
  refine Prod.ext (congrArg (fun t : VFC.Rn r × Y => t.1) e) ?_
  exact Classical.byContradiction fun h' => hf h' (congrArg (fun t : VFC.Rn r × Y => t.2) e)

/-- The lifted model on the source of a common parametrization. -/
theorem lift_cross (m : Z) (j : C(Z,VFC.Rn r × VFC.Rn p))
    (hj : Topology.IsOpenEmbedding j) (h0 : j m = (0,0))
    (y : Y) (f : C(VFC.Rn p,Y)) (hf : Set.MapsTo f {0}ᶜ {y}ᶜ)
    (k : C(Z,VFC.Rn r × Y)) (hk : Set.MapsTo k {m}ᶜ {(0,y)}ᶜ)
    (hk' : ∀ z, ContinuousMap.prodMap (ContinuousMap.id (VFC.Rn r)) f (j z) = k z)
    (n d : ℕ) (hd : d = p) (hn : r+p = n) (t : R) (b : pointH R y d)
    (hb : relCast R (congrArg (pointH R y) hd) b =
      t • pointMap R 0 y p f hf (modelGamma R p)) :
    ∃ a : pointH R m n,
      pointMap R m (0,y) n k hk a =
        relCast R (congrArg (pointH R ((0 : VFC.Rn r),y)) ((congrArg (r+·) hd).trans hn))
          (pointCross R l (0 : VFC.Rn r) y r d (modelGamma R r ⊗ₜ[R] b)) ∧
      pointMap R m (0,0) n j (mapsTo_punctured j hj.injective _ _ h0) a =
        relCast R (congrArg (pointH R ((0 : VFC.Rn r),(0 : VFC.Rn p))) hn)
          (t • modelCross R l r p) := by
  subst d
  subst n
  change b = t • _ at hb
  let w := mapsTo_punctured j hj.injective _ _ h0
  obtain ⟨a,ha⟩ := (pointMap_bijective R j hj m (0,0) h0 (r+p) w).2 (t • modelCross R l r p)
  refine ⟨a,?_,ha⟩
  change pointMap R m (0,y) (r+p) k hk a =
    pointCross R l (0 : VFC.Rn r) y r p (modelGamma R r ⊗ₜ[R] b)
  have he : k = (ContinuousMap.prodMap (ContinuousMap.id (VFC.Rn r)) f).comp j :=
    ContinuousMap.ext (fun z => (hk' z).symm)
  subst k
  have h := model_pair_map r y f hf
  rw [pointMap_comp R _ _ _ _ _ _ w h,ha,map_smul,model_natural R l r y f hf h,
    hb,TensorProduct.tmul_smul,map_smul]

theorem squeeze_cross (m : Z) (j : C(Z,VFC.Rn r × VFC.Rn p))
    (hj : Set.MapsTo j {m}ᶜ {(0,0)}ᶜ) (c : ℝ) (hc : 0 < c)
    (g : C(Z,VFC.Rn r × VFC.Rn p)) (hg : Set.MapsTo g {m}ᶜ {(0,0)}ᶜ)
    (hg' : ∀ z, g z = ((j z).1,centeredSqueeze p c (j z).2))
    (n : ℕ) (hn : r+p = n) (t : R) (a : pointH R m n)
    (ha : pointMap R m (0,0) n j hj a =
      relCast R (congrArg (pointH R ((0 : VFC.Rn r),(0 : VFC.Rn p))) hn) (t • modelCross R l r p)) :
    pointMap R m (0,0) n g hg a =
      relCast R (congrArg (pointH R ((0 : VFC.Rn r),(0 : VFC.Rn p))) hn) (t • modelCross R l r p) := by
  subst n
  change pointMap R m (0,0) (r+p) j hj a = t • modelCross R l r p at ha
  have he : g =
      (ContinuousMap.prodMap (ContinuousMap.id (VFC.Rn r)) (centeredSqueeze p c)).comp j :=
    ContinuousMap.ext hg'
  subst g
  have h := model_pair_map r 0 _ (center_ne p c hc)
  rw [pointMap_comp R _ _ _ _ _ _ hj h,ha,map_smul,model_natural R l r _ _ (center_ne p c hc) h,
    centered_action p c hc]
  rfl

end ProductLift

section LinearBlocks
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.Impl.LocalCross
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart

def linearBlocks {n : ℕ} (r p : ℕ) (hd : p+r=n) :
    VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p) :=
  let h := blocks (((Equiv.sumComm (Fin r) (Fin p)).trans finSumFinEquiv).trans (finCongr hd))
  { toLinearEquiv :=
      { toFun := h
        invFun := h.symm
        left_inv := h.symm_apply_apply
        right_inv := h.apply_symm_apply
        map_add' := fun _ _ => Prod.ext (PiLp.ext fun _ => rfl) (PiLp.ext fun _ => rfl)
        map_smul' := fun _ _ => Prod.ext (PiLp.ext fun _ => rfl) (PiLp.ext fun _ => rfl) }
    continuous_toFun := h.continuous
    continuous_invFun := h.symm.continuous }

theorem linearBlocks_first (p r : ℕ) (z : VFC.Rn (p+r)) (i : Fin r) :
    (linearBlocks r p rfl z).1 i = z (Fin.natAdd p i) := rfl

theorem linearBlocks_second (p r : ℕ) (z : VFC.Rn (p+r)) (i : Fin p) :
    (linearBlocks r p rfl z).2 i = z (Fin.castAdd r i) := rfl

theorem split_derivative {p r n : ℕ} (hd : p+r=n)
    (Q : VFC.Rn n → VFC.Rn r × VFC.Rn p)
    (L : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p))
    (v : VFC.Rn n)
    (h : HasStrictFDerivAt Q (L : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn p)) v) :
    HasStrictFDerivAt ((linearBlocks r p hd).symm ∘ Q)
      ((L.trans (linearBlocks r p hd).symm) : VFC.Rn n →L[ℝ] VFC.Rn n) v :=
  (linearBlocks r p hd).symm.toContinuousLinearMap.hasStrictFDerivAt.comp v h

variable (R : Type) [CommRing R] (l : RelativeShuffleLeibniz R)
    {M : Type} [TopologicalSpace M] {r p n : ℕ}

/-- Compare a lifted cross product with the test-first coordinates.
The sign occurs only in the model identity over the coefficient ring. -/
theorem block_value (m : M) (hd : p+r=n)
    (g : C(M,VFC.Rn r × VFC.Rn p)) (hg : Set.MapsTo g {m}ᶜ {(0,0)}ᶜ)
    (k : C(M,VFC.Rn n)) (hk : Set.MapsTo k {m}ᶜ {0}ᶜ)
    (he : ∀ z, linearBlocks r p hd (k z) = g z)
    (t s : R) (a : pointH R m n)
    (h : modelCross R l r p = s • joinedGamma R r p
      (toContinuousMap (normalBlocks r p)) (normalBlocks r p).isOpenEmbedding (normalBlocks_zero r p))
    (ha : pointMap R m (0,0) n g hg a =
      relCast R (congrArg (pointH R ((0 : VFC.Rn r),(0 : VFC.Rn p))) ((Nat.add_comm r p).trans hd))
        (t • modelCross R l r p)) :
    pointMap R m 0 n k hk a = (t*s) • modelGamma R n := by
  have hn := (Nat.add_comm r p).trans hd
  cases hn
  let b := toContinuousMap (normalBlocks r p)
  have hb : Topology.IsOpenEmbedding b := (normalBlocks r p).isOpenEmbedding
  have h0 : b 0 = (0,0) := normalBlocks_zero r p
  let w := mapsTo_punctured b hb.injective _ _ h0
  have e : g = b.comp k := ContinuousMap.ext (fun z => (he z).symm)
  subst g
  change pointMap R m (0,0) (r+p) (b.comp k) _ a = t • modelCross R l r p at ha
  apply (pointMap_bijective R b hb _ _ h0 (r+p) w).1
  rw [← pointMap_comp R _ _ _ _ _ _ hk w,ha,h,smul_smul,map_smul]
  rfl

end LinearBlocks

section PairedLift
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.Impl.LocalCross

variable (R : Type) [CommRing R] (l : RelativeShuffleLeibniz R)
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {r p n : ℕ}

/-- The same local homology class has the prescribed cross-product
value on the regular locus and signed standard value in the split chart. -/
theorem paired_lift (m : Z) (j : C(Z,VFC.Rn r × VFC.Rn p))
    (hj : Topology.IsOpenEmbedding j) (h0 : j m = (0,0))
    (y : Y) (f : C(VFC.Rn p,Y)) (hf : Set.MapsTo f {0}ᶜ {y}ᶜ)
    (k : C(Z,VFC.Rn r × Y)) (hk : Set.MapsTo k {m}ᶜ {(0,y)}ᶜ)
    (hk' : ∀ z, ContinuousMap.prodMap (ContinuousMap.id (VFC.Rn r)) f (j z) = k z)
    (d : ℕ) (hd : d = p) (hn : p+r = n) (t s : R) (b : pointH R y d)
    (hb : relCast R (congrArg (pointH R y) hd) b =
      t • pointMap R 0 y p f hf (modelGamma R p))
    (h : modelCross R l r p = s • joinedGamma R r p
      (toContinuousMap (normalBlocks r p)) (normalBlocks r p).isOpenEmbedding (normalBlocks_zero r p))
    (c : ℝ) (hc : 0 < c) (u : C(Z,VFC.Rn n)) (hu : Set.MapsTo u {m}ᶜ {0}ᶜ)
    (he : ∀ z, linearBlocks r p hn (u z) = ((j z).1,centeredSqueeze p c (j z).2)) :
    ∃ a : pointH R m n,
      pointMap R m (0,y) n k hk a =
        relCast R (congrArg (pointH R ((0 : VFC.Rn r),y))
          ((congrArg (r+·) hd).trans ((Nat.add_comm r p).trans hn)))
          (pointCross R l (0 : VFC.Rn r) y r d (modelGamma R r ⊗ₜ[R] b)) ∧
      pointMap R m 0 n u hu a = (t*s) • modelGamma R n := by
  have hnp := (Nat.add_comm r p).trans hn
  obtain ⟨a,ha,hj'⟩ := lift_cross R l m j hj h0 y f hf k hk hk' n d hd hnp t b hb
  let L := linearBlocks r p hn
  let g : C(Z,VFC.Rn r × VFC.Rn p) := ⟨L ∘ u,L.continuous.comp u.continuous⟩
  have hg : Set.MapsTo g {m}ᶜ {(0,0)}ᶜ := fun z hz hz0 =>
    hu hz (L.injective ((show L (u z) = 0 from hz0).trans (map_zero L).symm))
  exact ⟨a,ha,block_value R l m hn g hg u hu (fun _ => rfl) t s a h
    (squeeze_cross R l m j _ c hc g hg he n hnp t a hj')⟩

end PairedLift
section PointUnit
open HomologicalComplex
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.StandardShuffleRegression
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA.Impl.LocalCross ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def flatPath (n : ℕ) : LatticePath n 0 where
  pos k := (k,0)
  start := rfl
  stop := rfl
  step _ := Or.inl ⟨rfl,rfl⟩

private theorem flat_eq (n : ℕ) (route : LatticePath n 0) : route = flatPath n := by
  have hs (i : Fin (n+1)) : (route.pos i).1.val = i.val := by
    induction i using Fin.induction with
    | zero => rw [route.start]
    | succ i ih =>
      obtain ⟨h,_⟩|⟨_,h⟩ := route.step i
      · rw [h,ih]
        rfl
      · have e (j : Fin (n+1)) : (route.pos j).2 = 0 := Fin.ext (by have := (route.pos j).2.isLt; omega)
        rw [e,e] at h
        simp at h
  have he : route.pos = (flatPath n).pos :=
    funext fun i => Prod.ext (Fin.ext (hs i)) (Fin.ext (by change (route.pos i).2.val = 0; have := (route.pos i).2.isLt; omega))
  cases route
  unfold flatPath at *
  congr

def atom (y : Y) : (singularPair R {y}ᶜ).X 0 :=
  ((singularPairProj R {y}ᶜ).f 0).hom' (Finsupp.single (ContinuousMap.const (stdSimplex 0) y) 1)

theorem atom_cycle (y : Y) :
    ∃ z : (singularPair R {y}ᶜ).cycles 0,
      (singularPair R {y}ᶜ).iCycles 0 z = atom R y := by
  apply ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl.exists_cycle
  rw [(singularPair R {y}ᶜ).shape _ _ (by simp [ComplexShape.down_Rel])]
  rfl

def pointUnit (y : Y) : pointH R y 0 :=
  (singularPair R {y}ᶜ).homologyπ 0 (Classical.choose (atom_cycle R y))

theorem atom_map (x : X) (y : Y) (f : C(X,Y)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ)
    (h : f x = y) : pointMap R x y 0 f hf (pointUnit R x) = pointUnit R y := by
  let u := pairMap R _ _ f hf
  let z := Classical.choose (atom_cycle R x)
  let w := Classical.choose (atom_cycle R y)
  have h1 : (u.f 0).hom' (atom R x) = atom R y := by
    have hv : f.comp (ContinuousMap.const (stdSimplex 0) x) =
        ContinuousMap.const (stdSimplex 0) y := ContinuousMap.ext fun _ => h
    unfold u atom
    rw [adjoin_pairMap_f,adjoin_relativeChainMap_single,hv]
  have h2 : cyclesMap u 0 z = w := by
    apply (ModuleCat.mono_iff_injective ((singularPair R {y}ᶜ).iCycles 0)).mp inferInstance
    have h3 : (singularPair R {x}ᶜ).iCycles 0 z = atom R x := Classical.choose_spec (atom_cycle R x)
    exact (ConcreteCategory.congr_hom (cyclesMap_i u 0) z).trans
      ((congrArg (u.f 0).hom h3).trans (h1.trans (Classical.choose_spec (atom_cycle R y)).symm))
  exact (ConcreteCategory.congr_hom (homologyπ_naturality u 0) z).trans
    (congrArg ((singularPair R {y}ᶜ).homologyπ 0).hom h2)

def insertPoint (y : Y) : C(X,X × Y) :=
  ⟨fun x => (x,y),continuous_id.prod_mk continuous_const⟩

theorem insertPoint_rel (A : Set X) (y : Y) :
    Set.MapsTo (insertPoint y) A (relativeShuffleSet A {y}ᶜ) :=
  fun _ h => Or.inl ⟨h,trivial⟩

theorem insertPoint_punctured (x : X) (y : Y) :
    Set.MapsTo (insertPoint y) {x}ᶜ {(x,y)}ᶜ :=
  fun _ h e => h (congrArg Prod.fst (show (_,y) = (x,y) from e))

theorem shuffle_atom (A : Set X) (n : ℕ) (y : Y) (a : (singularPair R A).X n) :
    relativeShuffle R A {y}ᶜ n 0 a (atom R y) =
      ((pairMap R _ _ _ (insertPoint_rel A y)).f n).hom' a := by
  letI : Unique (LatticePath n 0) := ⟨⟨flatPath n⟩,flat_eq n⟩
  obtain ⟨w,rfl⟩ := singularPairProj_surjective R A n a
  induction w using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | hsingle σ r =>
    change C(stdSimplex n, X) at σ
    have hi : (flatPath n).invCount = 0 := by simp [LatticePath.invCount,flatPath]
    have he : shuffleSimplex (flatPath n) σ (ContinuousMap.const (stdSimplex 0) y) =
        (insertPoint y).comp σ := by
      have h (u : stdSimplex n) (i : Fin (n+1)) :
          (∑ k : Fin (n+1), u.val k * (if k = i then 1 else 0)) = u.val i := by simp
      exact ContinuousMap.ext fun u => Prod.ext (congrArg σ (Subtype.ext (funext (h u)))) rfl
    unfold atom
    rw [relativeShuffle_apply_single,Fintype.sum_unique,adjoin_pairMap_f,
      adjoin_relativeChainMap_single]
    simp only [show (default : LatticePath n 0) = flatPath n from rfl,Nat.zero_mul,
      Nat.mul_zero,zero_add,hi,pow_zero,mul_one,he]
    rfl

theorem pointUnit_right (l : RelativeShuffleLeibniz R) (x : X) (y : Y) (n : ℕ)
    (a : pointH R x n) :
    pointCross R l x y n 0 (a ⊗ₜ[R] pointUnit R y) =
      pointMap R x (x,y) n (insertPoint y) (insertPoint_punctured x y) a := by
  obtain ⟨z,rfl⟩ := LocalProduct.class_surjective (singularPair R {x}ᶜ) n a
  let b := Classical.choose (atom_cycle R y)
  let P := pairMap R _ _ _ (insertPoint_rel {x}ᶜ y)
  let D := singularPair R (relativeShuffleSet {x}ᶜ {y}ᶜ)
  have he : LocalProduct.shuffleCycle R {x}ᶜ {y}ᶜ n 0 l z b = cyclesMap P n z := by
    apply (ModuleCat.mono_iff_injective (D.iCycles n)).mp inferInstance
    have h := LocalProduct.shuffleCycle_rep R {x}ᶜ {y}ᶜ n 0 l z b
    have hb : ((singularPair R {y}ᶜ).iCycles 0).hom b = atom R y := Classical.choose_spec (atom_cycle R y)
    rw [hb,shuffle_atom] at h
    exact h.trans (ConcreteCategory.congr_hom (cyclesMap_i P n) z).symm
  refine (pointCross_rep R l x y n 0 z b).trans ?_
  rw [he]
  have hπ : (D.homologyπ (n+0)).hom (cyclesMap P n z) =
      homologyMap P n ((singularPair R {x}ᶜ).homologyπ n z) :=
    (ConcreteCategory.congr_hom (homologyπ_naturality P n) z).symm
  rw [hπ]
  exact (homologyMap_cast R (rfl : ({x}ᶜ : Set X) = {x}ᶜ)
    (pointShuffleSet x y) (insertPoint y) (insertPoint_rel _ y)
    (insertPoint_punctured x y) n ((singularPair R {x}ᶜ).homologyπ n z)).symm

end PointUnit

section ObsAtom
open ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] [IsEmpty κ] (L : GA.Labels.{0,0} κ)

omit [DecidableEq κ] in
theorem empty_dimE (I : Finset κ) : GA.dimE L I = 0 := by
  simp [GA.dimE, show I = ∅ from Subsingleton.elim _ _]

def atomAt {Y : Type} [TopologicalSpace Y] (y : Y) (m : ℕ) (hm : m = 0) :
    HA.pointH R y m :=
  (eqToHom (congrArg (HA.pointH R y) hm.symm)).hom (pointUnit R y)

def obsAtom (I : Finset κ) : GA.ObsLine L I R :=
  atomAt R (0 : GA.E L I) (GA.dimE L I) (empty_dimE L I)

end ObsAtom


section RestrictAtom
open ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R] {ι : Type} [DecidableEq ι]

def emptyAtom (L : GA.Labels.{0,0} ι) : GA.ObsLine L ∅ R :=
  atomAt R (0 : GA.E L ∅) _ (by simp [GA.dimE])

theorem atomAt_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (f : C(X,Y)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (h : f x = y)
    (m n : ℕ) (he : m = n) (hm : m = 0) :
    HA.relCast R (congrArg (HA.pointH R y) he)
      (HA.pointMap R x y m f hf (atomAt R x m hm)) = atomAt R y n (he.symm.trans hm) := by
  subst n
  subst m
  exact atom_map R x y f hf h

theorem emptyAtom_restrict (L : GA.Labels.{0,0} ι) (S : Set ι) :
    obsReindex L S ∅ R (emptyAtom R (L.restrict S)) = emptyAtom R L :=
  atomAt_map R _ _ (reindexMap L S ∅) (reindexMap_mapsTo L S ∅) rfl
    _ _ (dimE_restrict L S ∅) (by simp [GA.dimE])

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {d : ℤ} (A : GA.Atlas X ι d) (S : Set ι) (hv : GA.RestrictionValid A S)

theorem transport_twice {V W U : ModuleCat.{0} R} (h : V = W) (k : W = U) (m : V = U) (x : V) :
    (eqToHom k).hom ((eqToHom h).hom x) = (eqToHom m).hom x := by
  subst W
  subst U
  rfl

theorem emptyFrame_restrict (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O)
    (x : X) (y : (A.restrict S hv).Regular ∅)
    (p : GA.Foot (A.restrict S hv).transitions ∅ ∅ y.val ((A.restrict S hv).base x))
    (hy : y.val ∉ (A.restrict S hv).charts.bd ∅) (t : O.fiber x) :
    (eqToHom (GA.chartLine_of_not_bd (A.restrict S hv) ∅ y hy R)).hom
      (restrictFrames A S hv R O e ∅ x y p t (emptyAtom R (A.restrict S hv).lab)) =
      (eqToHom (GA.chartLine_of_not_bd A ∅ y hy R)).hom
        (e ∅ x y (restrict_foot A S hv p) t (emptyAtom R A.lab)) := by
  have h := emptyAtom_restrict R A.lab S
  change (eqToHom (GA.chartLine_of_not_bd (A.restrict S hv) ∅ y hy R)).hom
      ((eqToHom (chartLine_restrict A S hv R ∅ y).symm).hom
        (e ∅ x y (restrict_foot A S hv p) t (obsReindex A.lab S ∅ R (emptyAtom R (A.lab.restrict S))))) = _
  rw [h]
  exact transport_twice R _ _ _ _

end RestrictAtom

section SkipObstruction
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.Impl.LocalCross
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem insert_open [Subsingleton Y] (y : Y) :
    Topology.IsOpenEmbedding (insertPoint (X := X) y) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (insertPoint y).continuous (fun _ _ h => congrArg Prod.fst h) ?_
  intro U hU
  have h : (insertPoint y) '' U = Prod.fst ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hz
      exact ⟨z.1,hz,Prod.ext rfl (Subsingleton.elim _ _)⟩
  rw [h]
  exact hU.preimage continuous_fst

theorem skip_obstruction [Subsingleton Y] [T2Space X] [T2Space Y]
    (R : Type) [CommRing R] (l : RelativeShuffleLeibniz R) (z : Z) (x : X) (y : Y)
    (n m : ℕ) (hm : m = 0)
    (f : C(Z,X)) (hf : Set.MapsTo f {z}ᶜ {x}ᶜ)
    (a : pointH R z n) (b : pointH R x n)
    (h : pointMap R z (x,y) n ((insertPoint y).comp f) ((insertPoint_punctured x y).comp hf) a =
      relCast R (congrArg (pointH R (x,y)) (show n+m=n by rw [hm,Nat.add_zero]))
        (pointCross R l x y n m (b ⊗ₜ[R] atomAt R y m hm))) :
    pointMap R z x n f hf a = b := by
  subst m
  change pointMap R z (x,y) n ((insertPoint y).comp f) _ a =
    pointCross R l x y n 0 (b ⊗ₜ[R] pointUnit R y) at h
  rw [pointMap_comp R z x (x,y) n f _ hf (insertPoint_punctured x y),
    pointUnit_right R l x y n b] at h
  exact (pointMap_bijective R (insertPoint y) (insert_open y) x (x,y) rfl n
    (insertPoint_punctured x y)).1 h

end SkipObstruction

section EmptyFrameValue
open Bundle TopologicalSpace
open scoped Manifold ContDiff TensorProduct
variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)


    {ι : Type} [DecidableEq ι] (A : SectionDataAtlas s ι)
    (e : GA.OrientationIdentification A.toGA R O) (l : HA.RelativeShuffleLeibniz R)

theorem frame_at_empty (hcan : IsCanonicalSectionFrame R s A l O θ e)
    (x : ↥(VFC.zeros s)) (y : A.toGA.Regular ∅)
    (p : GA.Foot A.toGA.transitions ∅ ∅ y.val (A.toGA.base x))
    (hy : y.val ∉ A.toGA.charts.bd ∅)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hx : x.val ∈ e₀.baseSet)
    (M : Opens (VFC.Rn r × A.toGA.Regular ∅)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (ψ : C(M,B)) (hψ : Topology.IsOpenEmbedding ψ)
    (h0 : ∀ m : M, m.val.1 = 0 → ψ m = (thickPoint s A ∅ m.val.2).1)
    (hbase : ∀ m : M, ψ m ∈ e₀.baseSet ∧ ψ m ∈ (chartAt (VFC.Rn n) x.val).source)
    (heq : ∀ m : M, (e₀ ((asBundleSection s).toMap r (ψ m))).2 = m.val.1)
    (χ : C(M,VFC.Rn n))
    (hχ : ∀ m : M, χ m = chartAt (VFC.Rn n) x.val (ψ m) - chartAt (VFC.Rn n) x.val x.val)
    (hchart : Set.MapsTo χ {(⟨(0,y),hyM⟩ : M)}ᶜ {0}ᶜ)
    (h1 : r + GA.regDim A.toGA ∅ = n)
    (t : O.fiber x) (ε : vectorOrientation R r (E x.val))
    (hε : orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val hx) ε = standardGenerator R r)
    (a : HA.pointH R (⟨(0,y),hyM⟩ : M) n)
    (ha : HA.pointMap R (⟨(0,y),hyM⟩ : M) ((0 : VFC.Rn r),y) n (openIncl M)
        (fun _ h h' => h (Subtype.ext h')) a =
      HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r),y)) h1)
        (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim A.toGA ∅)
          (modelGamma R r ⊗ₜ[R] (eqToHom (GA.chartLine_of_not_bd A.toGA ∅ y hy R)).hom
            (e ∅ x y p t (emptyAtom R A.toGA.lab))))) :
    HA.pointMap R (⟨(0,y),hyM⟩ : M) 0 n χ hchart a =
      HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
        (orientationMap R n
          ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
            x.val (FiberBundle.mem_baseSet_trivializationAt _ _ _)) (θ x t ε)) := by
  let o := (0 : GA.E A.toGA.lab ∅)
  have hm : GA.dimE A.toGA.lab ∅ = 0 := by simp [GA.dimE]
  have h2 : n + GA.dimE A.toGA.lab ∅ = n := by rw [hm,Nat.add_zero]
  letI : T2Space (GA.E A.toGA.lab ∅) := ⟨fun x y h => (h (Subsingleton.elim x y)).elim⟩
  apply skip_obstruction R l _ _ o n _ hm χ hchart a
  apply hcan ∅ x y p hy e₀ hx M hyM ((insertPoint o).comp ψ) ((insert_open o).comp hψ)
    (fun m h => Prod.ext (h0 m h) (Subsingleton.elim _ _)) hbase ?_ (openIncl M)
    (fun _ => rfl) ((insertPoint o).comp χ) (fun m => Prod.ext (hχ m) rfl)
    (fun _ h h' => h (Subtype.ext h')) ((insertPoint_punctured _ o).comp hchart)
    n h1 h2 t (emptyAtom R A.toGA.lab) ε a
  · rw [hε]
    exact ha
  intro m
  change (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ m)
    (thickEq s (toThickening A.datum) ∅ (ψ m) 0))).2 = m.val.1
  rw [thickEq_zero]
  exact heq m

end EmptyFrameValue

section StrictChart
open TopologicalSpace ImplicitAtlas.Full.SA
open scoped Topology

variable {n : ℕ} (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)

theorem lower_ratio :
    ∃ c : ℝ, 0 < c ∧ ∀ z : VFC.Rn n, z ≠ 0 → c * ‖z‖ < ‖L z‖ := by
  let M := L.symm.toContinuousLinearMap
  have hM : 0 < ‖M‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  refine ⟨(‖M‖ + 1)⁻¹,inv_pos.mpr hM,?_⟩
  intro z hz
  have hp := norm_pos_iff.mpr (show L z ≠ 0 from fun h => hz
    (L.injective (h.trans (map_zero L).symm)))
  rw [inv_mul_lt_iff₀ hM]
  calc
    ‖z‖ = ‖M (L z)‖ := congrArg norm (L.symm_apply_apply z).symm
    _ ≤ ‖M‖ * ‖L z‖ := M.le_opNorm _
    _ < (‖M‖ + 1) * ‖L z‖ := mul_lt_mul_of_pos_right (lt_add_one _) hp

theorem strict_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (a : E) (L : E →L[ℝ] E) (h : HasStrictFDerivAt F L a)
    (c : ℝ) (hc : 0 < c) :
    ∃ W : Opens E, a ∈ W ∧ ∀ x ∈ W, ∀ y ∈ W, ‖F x - F y - L (x-y)‖ ≤ c * ‖x-y‖ := by
  have hb : ∀ᶠ z : E × E in 𝓝 (a,a), ‖F z.1 - F z.2 - L (z.1-z.2)‖ ≤ c * ‖z.1-z.2‖ :=
    h.isLittleO.bound hc
  obtain ⟨W,hW,ho,ha⟩ := mem_nhds_iff.mp hb
  obtain ⟨S,T,hS,hT,haS,haT,hU⟩ := isOpen_prod_iff.mp ho _ _ ha
  exact ⟨⟨S ∩ T,hS.inter hT⟩,⟨haS,haT⟩,fun x hx y hy =>
    hW (hU (show (x,y) ∈ S ×ˢ T from ⟨hx.1,hy.2⟩))⟩

theorem strict_near (F : VFC.Rn n → VFC.Rn n) (a : VFC.Rn n)
    (h : HasStrictFDerivAt F (L : VFC.Rn n →L[ℝ] VFC.Rn n) a) :
    ∃ W : Opens (VFC.Rn n), a ∈ W ∧ ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      ‖F x - F y - L (x-y)‖ < ‖L (x-y)‖ := by
  obtain ⟨c,hc,hc'⟩ := lower_ratio L
  obtain ⟨W,ha,hW⟩ := strict_bound F a _ h c hc
  exact ⟨W,ha,fun x hx y hy hxy =>
    lt_of_le_of_lt (hW x hx y hy) (hc' (x-y) (sub_ne_zero.mpr hxy))⟩

end StrictChart


section NearSingular
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
open ImplicitAtlas.Full.HA.Impl.LocalCross

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {n : ℕ}
    (x : X) (f g : C(X,VFC.Rn n))
    (hf : Set.MapsTo f {x}ᶜ {0}ᶜ) (hg : Set.MapsTo g {x}ᶜ {0}ᶜ)

theorem close_pointMap (h : ∀ z, z ≠ x → ‖g z - f z‖ < ‖f z‖)
    (a : HA.pointH R x n) :
    HA.pointMap R x 0 n f hf a = HA.pointMap R x 0 n g hg a := by
  let H : C(X × unitInterval,VFC.Rn n) :=
    ⟨fun z => f z.1 + z.2.val • (g z.1 - f z.1),by fun_prop⟩
  refine pointMap_homotopy R x 0 n f g hf hg H ?_ ?_ ?_ a
  · intro z
    change f z = f z + (0 : ℝ) • _
    rw [zero_smul,add_zero]
  · intro z
    change g z = f z + (1 : ℝ) • (g z - f z)
    rw [one_smul,add_sub_cancel]
  intro z hz t he
  have eq : t.val • (g z - f z) = -f z := eq_neg_of_add_eq_zero_left
    (show t.val • (g z - f z) + f z = 0 by rw [add_comm]; exact he)
  have hu : ‖t.val‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg t.2.1]; exact t.2.2
  have hv : ‖t.val • (g z - f z)‖ < ‖f z‖ := by
    rw [norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu) (h z hz)
  rw [eq,norm_neg] at hv
  exact (lt_irrefl _) hv

theorem derivative_pointMap (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)
    (h : ∀ z, z ≠ x → ‖g z - L (f z)‖ < ‖L (f z)‖)
    (a : HA.pointH R x n) (b : modelOrientation R n)
    (he : HA.pointMap R x 0 n f hf a = HA.relCast R (vectorOrientation_eq R n (VFC.Rn n)) b) :
    HA.pointMap R x 0 n g hg a =
      HA.relCast R (vectorOrientation_eq R n (VFC.Rn n)) ((orientationMap R n L).hom b) := by
  let k : C(VFC.Rn n,VFC.Rn n) := ⟨L,L.continuous⟩
  have hk : Set.MapsTo k {0}ᶜ {0}ᶜ := mapsTo_punctured k L.injective _ _ (map_zero L)
  rw [← close_pointMap R x (k.comp f) g (hk.comp hf) hg h a,
    HA.Impl.LocalCross.pointMap_comp R x 0 0 n f k hf hk a,he,relCast_orientationMap R n L hk]

end NearSingular


section TangentChange
open scoped Topology Manifold ContDiff

variable {B : Type} [TopologicalSpace B] {n : ℕ} [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ,VFC.Rn n) ∞ B]

def tangentChange (n : ℕ) {B : Type} [TopologicalSpace B] [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ,VFC.Rn n) ∞ B] (x b : B) (h : x ∈ (chartAt (VFC.Rn n) b).source) :
    VFC.Rn n ≃L[ℝ] VFC.Rn n :=
  ((trivializationAt (VFC.Rn n) (TangentFibre n B) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)).symm.trans
      ((trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt ℝ x h)

theorem tangent_derivative (x b : B) (h : x ∈ (chartAt (VFC.Rn n) b).source) :
    let c := chartAt (VFC.Rn n) x
    let d := chartAt (VFC.Rn n) b
    HasStrictFDerivAt (d ∘ c.symm) (tangentChange n x b h : VFC.Rn n →L[ℝ] VFC.Rn n)
      (c x) := by
  intro c d
  have hx : x ∈ c.source := mem_chart_source _ x
  have hc : ContMDiffAt 𝓘(ℝ,VFC.Rn n) 𝓘(ℝ,VFC.Rn n) ∞ c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have hd : ContMDiffAt 𝓘(ℝ,VFC.Rn n) 𝓘(ℝ,VFC.Rn n) ∞ d (c.symm (c x)) :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds (by rw [c.left_inv hx]; exact h))
  have hD : ContDiffAt ℝ ∞ (d ∘ c.symm) (c x) := (hd.comp (c x) hc).contDiffAt
  have he : fderiv ℝ (d ∘ c.symm) (c x) =
      (tangentChange n x b h).toContinuousLinearMap := by
    let e := (trivializationAt (VFC.Rn n) (TangentFibre n B) x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    have hr : Set.range (𝓘(ℝ,VFC.Rn n) : VFC.Rn n → VFC.Rn n) = Set.univ := Set.range_id
    have ee (v : TangentFibre n B x) : e v = (show VFC.Rn n from v) := by
      change fderivWithin ℝ (c ∘ c.symm) (Set.range (𝓘(ℝ,VFC.Rn n) : VFC.Rn n → VFC.Rn n)) (c x) (show VFC.Rn n from v) = _
      have hid : c ∘ c.symm =ᶠ[𝓝 (c x)] id := by
        filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy
        exact c.right_inv hy
      rw [hr,fderivWithin_univ,hid.fderiv_eq,fderiv_id]
      rfl
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w,rfl⟩ := e.surjective v
    change fderiv ℝ (d ∘ c.symm) (c x) (e w) =
      (trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt ℝ x h
        (e.symm (e w))
    rw [e.symm_apply_apply,ee,← fderivWithin_univ,← hr]
    rfl
  rw [← he]
  exact hD.hasStrictFDerivAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

end TangentChange


section ChartComparisons
open TopologicalSpace
open scoped Topology Manifold ContDiff

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {n : ℕ}

def ChartEstimate (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)
    (f g : B → VFC.Rn n) (H : Opens B) : Prop :=
  ∀ z ∈ H, ∀ y ∈ H, z ≠ y → ‖g z - g y - L (f z - f y)‖ < ‖L (f z - f y)‖

theorem estimate_open (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)
    (c : PartialHomeomorph B (VFC.Rn n)) (F : VFC.Rn n → VFC.Rn n)
    (g : B → VFC.Rn n) (x : B) (hx : x ∈ c.source) (U : Opens B) (hu : x ∈ U)
    (h : HasStrictFDerivAt F (L : VFC.Rn n →L[ℝ] VFC.Rn n) (c x))
    (he : ∀ y ∈ U, y ∈ c.source → F (c y) = g y) :
    ∃ H : Opens B, x ∈ H ∧ H ≤ U ∧ (∀ z ∈ H, z ∈ c.source) ∧ ChartEstimate L c g H := by
  obtain ⟨W,hW,hb⟩ := strict_near L F (c x) h
  obtain ⟨H,hH,ho,hxH⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (U.2.mem_nhds hu) (Filter.inter_mem (c.open_source.mem_nhds hx)
      (c.continuousOn.continuousAt (c.open_source.mem_nhds hx) (W.2.mem_nhds hW))))
  refine ⟨⟨H,ho⟩,hxH,fun _ hz => (hH hz).1,fun _ hz => (hH hz).2.1,?_⟩
  intro z hz y hy hzy
  obtain ⟨hzu,hzc,hzw⟩ := hH hz
  obtain ⟨hyu,hyc,hyw⟩ := hH hy
  have h' := hb (c z) hzw (c y) hyw (fun e => hzy (c.injOn hzc hyc e))
  rw [he z hzu hzc,he y hyu hyc] at h'
  exact h'

theorem estimate_on (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)
    (f g : B → VFC.Rn n) (H : Opens B) (h : ChartEstimate L f g H)
    (k : C(X,B)) (hk : Function.Injective k) (hk' : ∀ z, k z ∈ H)
    (m : X) (a b : C(X,VFC.Rn n))
    (ha : ∀ z, a z = f (k z) - f (k m)) (hb : ∀ z, b z = g (k z) - g (k m)) :
    ∀ z, z ≠ m → ‖b z - L (a z)‖ < ‖L (a z)‖ := by
  intro z hz
  rw [ha z,hb z]
  exact h _ (hk' z) _ (hk' m) (fun e => hz (hk e))

theorem chart_map (c : PartialHomeomorph B (VFC.Rn n)) (k : C(X,B)) (hk : Function.Injective k)
    (h : ∀ z, k z ∈ c.source) (m : X) :
    ∃ a : C(X,VFC.Rn n), Set.MapsTo a {m}ᶜ {0}ᶜ ∧ ∀ z, a z = c (k z) - c (k m) := by
  let a : C(X,VFC.Rn n) := ⟨fun z => c (k z) - c (k m),
    (c.continuousOn.comp_continuous k.continuous h).sub continuous_const⟩
  exact ⟨a,fun z hz he => hz (hk (c.injOn (h z) (h m) (sub_eq_zero.mp he))),fun _ => rfl⟩

variable [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ,VFC.Rn n) ∞ B]

theorem tangent_estimate (x b : B) (h : x ∈ (chartAt (VFC.Rn n) b).source)
    (U : Opens B) (hu : x ∈ U) :
    ∃ H : Opens B, x ∈ H ∧ H ≤ U ∧ (∀ z ∈ H, z ∈ (chartAt (VFC.Rn n) x).source) ∧
      ChartEstimate (tangentChange n x b h) (chartAt (VFC.Rn n) x) (chartAt (VFC.Rn n) b) H := by
  refine estimate_open _ _ _ _ _ (mem_chart_source _ x) U hu (tangent_derivative x b h) ?_
  intro y _ hy
  exact congrArg (chartAt (VFC.Rn n) b) ((chartAt (VFC.Rn n) x).left_inv hy)

end ChartComparisons


section TransportOrientation
open Bundle TopologicalSpace
open scoped Manifold ContDiff

variable (R : Type) [CommRing R] {n : ℕ}
    {B : Type} [TopologicalSpace B] [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ,VFC.Rn n) ∞ B]

theorem tangent_change_value (y b : B) (hy : y ∈ (chartAt (VFC.Rn n) b).source)
    (v : vectorOrientation R n (TangentFibre n B y)) :
    (orientationMap R n (tangentChange n y b hy)).hom
      ((orientationMap R n
        ((trivializationAt (VFC.Rn n) (TangentFibre n B) y).continuousLinearEquivAt ℝ y
          (FiberBundle.mem_baseSet_trivializationAt _ _ _))).hom v) =
      (orientationMap R n
        ((trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt ℝ y hy)).hom v := by
  let e := (trivializationAt (VFC.Rn n) (TangentFibre n B) y).continuousLinearEquivAt ℝ y
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  let d := (trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt ℝ y hy
  have he : e.trans (tangentChange n y b hy) = d :=
    ContinuousLinearEquiv.ext (funext fun w => congrArg d (e.symm_apply_apply w))
  exact ConcreteCategory.congr_hom ((Data.orientationMap_comp' R n e _).symm.trans
    (congrArg (orientationMap R n) he)) v

theorem cast_value {V W : ModuleCat.{0} R} (h : V = W) (v w : V) (t : R)
    (he : HA.relCast R h v = t • HA.relCast R h w) : v = t • w := by
  subst W
  exact he

theorem two_changes {Z : Type} [TopologicalSpace Z] (m : Z)
    (f g u : C(Z,VFC.Rn n)) (hf : Set.MapsTo f {m}ᶜ {0}ᶜ)
    (hg : Set.MapsTo g {m}ᶜ {0}ᶜ) (hu : Set.MapsTo u {m}ᶜ {0}ᶜ)
    (y b : B) (hy : y ∈ (chartAt (VFC.Rn n) b).source)
    (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)
    (h : ∀ z, z ≠ m → ‖g z - tangentChange n y b hy (f z)‖ < ‖tangentChange n y b hy (f z)‖)
    (h' : ∀ z, z ≠ m → ‖u z - L (g z)‖ < ‖L (g z)‖)
    (a : HA.pointH R m n) (v : vectorOrientation R n (TangentFibre n B y)) (t : R)
    (he : HA.pointMap R m 0 n f hf a = HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
      ((orientationMap R n
        ((trivializationAt (VFC.Rn n) (TangentFibre n B) y).continuousLinearEquivAt ℝ y
          (FiberBundle.mem_baseSet_trivializationAt _ _ _))).hom v))
    (hu' : HA.pointMap R m 0 n u hu a = t • modelGamma R n) :
    (orientationMap R n L).hom
      ((orientationMap R n
        ((trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt ℝ y hy)).hom v) =
      t • standardGenerator R n := by
  have e := derivative_pointMap R m f g hf hg _ h a _ he
  rw [tangent_change_value] at e
  have e' := derivative_pointMap R m g u hg hu L h' a _ e
  exact cast_value R (vectorOrientation_eq R n (VFC.Rn n)) _ _ _ (e'.symm.trans hu')

end TransportOrientation


section ProductDiagram
open TopologicalSpace Bundle
open scoped Topology Manifold ContDiff

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] {n r p : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ,VFC.Rn n) ∞ B]

theorem product_diagram (hn : p+r=n) (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn p))
    (L : VFC.Rn n ≃L[ℝ] VFC.Rn n) (b x : B) (hb : x ∈ (chartAt (VFC.Rn n) b).source)
    (W : Opens B) (hx : x ∈ W) (hw : ∀ z ∈ W, z ∈ (chartAt (VFC.Rn n) b).source)
    (hL : ChartEstimate L (chartAt (VFC.Rn n) b) ((linearBlocks r p hn).symm ∘ P) W)
    (f : C(VFC.Rn p,Y)) (hf : Topology.IsOpenEmbedding f)
    (c : ℝ) (hc : 0 < c) (base : Y → B) (hf0 : base (f 0) = x)
    (hf' : ∀ v, base (f v) ∈ P.source ∧ P (base (f v)) = (0,squeeze p c v)) :
    ∃ (M : Opens (VFC.Rn r × Y)) (hm : ((0 : VFC.Rn r),f 0) ∈ M)
      (j : C(M,VFC.Rn r × VFC.Rn p)) (ψ : C(M,B)) (a d u : C(M,VFC.Rn n)),
      let m : M := ⟨(0,f 0),hm⟩
      Topology.IsOpenEmbedding j ∧ j m = (0,0) ∧ Topology.IsOpenEmbedding ψ ∧
      (∀ z, ContinuousMap.prodMap (ContinuousMap.id (VFC.Rn r)) f (j z) = z.val) ∧
      (∀ z, ψ z ∈ W ∧ ψ z ∈ (chartAt (VFC.Rn n) x).source ∧ (P (ψ z)).1 = z.val.1) ∧
      (∀ z, z.val.1 = 0 → ψ z = base z.val.2) ∧
      Set.MapsTo a {m}ᶜ {0}ᶜ ∧ Set.MapsTo d {m}ᶜ {0}ᶜ ∧ Set.MapsTo u {m}ᶜ {0}ᶜ ∧
      (∀ z, a z = chartAt (VFC.Rn n) x (ψ z) - chartAt (VFC.Rn n) x x) ∧
      (∀ z, linearBlocks r p hn (u z) = ((j z).1,centeredSqueeze p c (j z).2)) ∧
      (∀ z, z ≠ m → ‖d z - tangentChange n x b hb (a z)‖ < ‖tangentChange n x b hb (a z)‖) ∧
      (∀ z, z ≠ m → ‖u z - L (d z)‖ < ‖L (d z)‖) := by
  obtain ⟨H,hxH,hHW,hs,he⟩ := tangent_estimate x b hb W hx
  let g : C(VFC.Rn p,VFC.Rn p) := ⟨squeeze p c,(squeeze_open p c hc).continuous⟩
  obtain ⟨M,hm,j,ψ,hj,hψ,hk,hP,h0⟩ := product_coordinates P f hf g
    (squeeze_open p c hc) base hf' H (hf0.symm ▸ hxH)
  let m : M := ⟨(0,f 0),hm⟩
  have hm0 : j m = (0,0) := Prod.ext (congrArg (fun t : VFC.Rn r × Y => t.1) (hk m))
    (hf.injective (congrArg (fun t : VFC.Rn r × Y => t.2) (hk m)))
  have hψm : ψ m = x := (h0 m rfl).trans hf0
  obtain ⟨a,ha,ha'⟩ := chart_map (chartAt (VFC.Rn n) x) ψ hψ.injective
    (fun z => hs _ (hP z).1) m
  obtain ⟨d,hd,hd'⟩ := chart_map (chartAt (VFC.Rn n) b) ψ hψ.injective
    (fun z => hw _ (hHW (hP z).1)) m
  let N := linearBlocks r p hn
  have hcont := P.continuousOn.comp_continuous ψ.continuous (fun z => (hP z).2.1)
  let u : C(M,VFC.Rn n) := ⟨fun z => N.symm (P (ψ z)) - N.symm (P (ψ m)),
    (N.symm.continuous.comp hcont).sub continuous_const⟩
  have hu : Set.MapsTo u {m}ᶜ {0}ᶜ := by
    intro z hz h
    have h' : N.symm (P (ψ z)) = N.symm (P (ψ m)) := sub_eq_zero.mp h
    exact hz (hψ.injective (P.injOn (hP z).2.1 (hP m).2.1 (N.symm.injective h')))
  refine ⟨M,hm,j,ψ,a,d,u,hj,hm0,hψ,hk,fun z => ⟨hHW (hP z).1,hs _ (hP z).1,?_⟩,
    h0,ha,hd,hu,?_,?_,estimate_on _ _ _ _ he ψ hψ.injective (fun z => (hP z).1) m a d ha' hd',
    estimate_on _ _ _ _ hL ψ hψ.injective (fun z => hHW (hP z).1) m d u hd' (fun _ => rfl)⟩
  · rw [(hP z).2.2]
    exact congrArg Prod.fst (hk z)
  · intro z
    rw [ha' z,hψm]
  intro z
  change N (N.symm (P (ψ z)) - N.symm (P (ψ m))) = _
  rw [map_sub,N.apply_symm_apply,N.apply_symm_apply,(hP z).2.2,(hP m).2.2,hm0]
  exact Prod.ext (sub_zero _) rfl

end ProductDiagram


section NormalizeEmptyFrame
open Bundle TopologicalSpace
open scoped Manifold ContDiff TensorProduct
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 900000
variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)


    {ι : Type} [DecidableEq ι] (A : SectionDataAtlas s ι)
    (e : GA.OrientationIdentification A.toGA R O) (l : HA.RelativeShuffleLeibniz R)

theorem normalize_empty (hcan : IsCanonicalSectionFrame R s A l O θ e)
    {p : ℕ} (hn : p+r=n) (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn p))
    (L : VFC.Rn n ≃L[ℝ] VFC.Rn n) (b : B) (x : ↥(VFC.zeros s))
    (hb : x.val ∈ (chartAt (VFC.Rn n) b).source)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hx : x.val ∈ e₀.baseSet)
    (W : Opens B) (hxW : x.val ∈ W)
    (hw : ∀ z ∈ W, z ∈ (chartAt (VFC.Rn n) b).source ∧ z ∈ e₀.baseSet ∧
      (P z).1 = (e₀ ((asBundleSection s).toMap r z)).2)
    (hL : ChartEstimate L (chartAt (VFC.Rn n) b) ((linearBlocks r p hn).symm ∘ P) W)
    (f : C(VFC.Rn p,A.toGA.Regular ∅)) (hf : Topology.IsOpenEmbedding f)
    (c : ℝ) (hc : 0 < c) (hf0 : (thickPoint s A ∅ (f 0)).1 = x.val)
    (hf' : ∀ v, (thickPoint s A ∅ (f v)).1 ∈ P.source ∧
      P (thickPoint s A ∅ (f v)).1 = (0,squeeze p c v))
    (foot : GA.Foot A.toGA.transitions ∅ ∅ (f 0).val (A.toGA.base x))
    (hy : (f 0).val ∉ A.toGA.charts.bd ∅)
    (hd : GA.regDim A.toGA ∅ = p)
    (t : O.fiber x) (ε : vectorOrientation R r (E x.val))
    (hε : orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val hx) ε = standardGenerator R r)
    (s₁ s₂ : R)
    (hframe : HA.relCast R (congrArg (HA.pointH R (f 0)) hd)
      ((eqToHom (GA.chartLine_of_not_bd A.toGA ∅ (f 0) hy R)).hom
        (e ∅ x (f 0) foot t (emptyAtom R A.toGA.lab))) =
      s₁ • HA.pointMap R 0 (f 0) p f (fun _ hz h => hz (hf.injective h)) (modelGamma R p))
    (hcross : modelCross R l r p = s₂ • joinedGamma R r p
      (toContinuousMap (normalBlocks r p)) (normalBlocks r p).isOpenEmbedding (normalBlocks_zero r p)) :
    (orientationMap R n L).hom
      ((orientationMap R n
        ((trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt ℝ x.val hb)).hom
          (θ x t ε)) = (s₁*s₂) • standardGenerator R n := by
  obtain ⟨M,hm,j,ψ,a,d,u,hj,hj0,hψ,hk,hP,h0,ha,hd',hu,ha',hu',h,h'⟩ :=
    product_diagram hn P L b x.val hb W hxW (fun z hz => (hw z hz).1)
      hL f hf c hc (fun y => (thickPoint s A ∅ y).1) hf0 hf'
  let m : M := ⟨(0,f 0),hm⟩
  have hi : Set.MapsTo (openIncl M) {m}ᶜ {(0,f 0)}ᶜ := fun _ hz h' => hz (Subtype.ext h')
  obtain ⟨w,hw₁,hw₂⟩ := paired_lift R l m j hj hj0 (f 0) f (fun _ hz he => hz (hf.injective he))
    (openIncl M) hi hk _ hd hn s₁ s₂ _ hframe hcross c hc u hu hu'
  have h1 : r + GA.regDim A.toGA ∅ = n := by omega
  have hv := frame_at_empty R s O θ A e l hcan x (f 0) foot hy e₀ hx M hm ψ hψ h0
    (fun z => ⟨(hw _ (hP z).1).2.1,(hP z).2.1⟩)
    (fun z => (hw _ (hP z).1).2.2.symm.trans (hP z).2.2)
    a ha' ha h1 t ε hε w hw₁
  exact two_changes R m a d u ha hd' hu x.val b hb L h h' w (θ x t ε) _ hv hw₂

end NormalizeEmptyFrame


section UniformFamily
open Bundle TopologicalSpace Data
open scoped Manifold ContDiff Topology
variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
  [MemTrivializationAtlas e]
  (d : Trivialization (VFC.Rn n)
    (TotalSpace.proj : TotalSpace (VFC.Rn n) (TangentFibre n B) → B))
  [MemTrivializationAtlas d]

def inFrames (x : B) (he : x ∈ e.baseSet) (hd : x ∈ d.baseSet)
    (φ : vectorOrientation R r (E x) →ₗ[R] vectorOrientation R n (TangentFibre n B x)) :
    modelOrientation R r →ₗ[R] modelOrientation R n :=
  (orientationEquiv R n (d.continuousLinearEquivAt ℝ x hd)).toLinearMap ∘ₗ φ ∘ₗ
    (orientationEquiv R r (e.continuousLinearEquivAt ℝ x he)).symm.toLinearMap

theorem constant_family (U : Opens B) (V : Opens U)
    (he : ∀ z : V, z.val.val ∈ e.baseSet) (hd : ∀ z : V, z.val.val ∈ d.baseSet)
    (x : V)
    (φ : vectorOrientation R r (E x.val.val) →ₗ[R]
      vectorOrientation R n (TangentFibre n B x.val.val)) :
    ∃ σ : homFamilies R n r (E := E) (openIncl U) V, σ.1 x = φ ∧
      ∀ z : V, inFrames R e d z.val.val (he z) (hd z) (σ.1 z) =
        inFrames R e d x.val.val (he x) (hd x) φ := by
  let f := inFrames R e d x.val.val (he x) (hd x) φ
  let β : ∀ z : V, vectorOrientation R r (E z.val.val) →ₗ[R]
      vectorOrientation R n (TangentFibre n B z.val.val) := fun z =>
    (orientationEquiv R n (d.continuousLinearEquivAt ℝ z.val.val (hd z))).symm.toLinearMap ∘ₗ f ∘ₗ
      (orientationEquiv R r (e.continuousLinearEquivAt ℝ z.val.val (he z))).toLinearMap
  have hβ : IsHomFamily R n r (openIncl U) V β := by
    intro e₂ _ d₂ _ z₀ hz hz'
    obtain ⟨c,hc⟩ := transport_local R r e₂ e hz (he z₀)
    obtain ⟨c',hc'⟩ := transport_local R n d d₂ (hd z₀) hz'
    refine ⟨c' ∘ₗ f ∘ₗ c,?_⟩
    have hv : Continuous (fun z : V => z.val.val) := continuous_subtype_val.comp continuous_subtype_val
    filter_upwards [hv.continuousAt.eventually hc,hv.continuousAt.eventually hc'] with z h₁ h₂ h h' w
    have a₁ := h₁ h (he z) w
    have a₂ := h₂ (hd z) h' (β z w)
    refine a₂.trans ?_
    have a₃ : (fibreTransport R n d z.val.val (hd z)).hom (β z w) =
        f ((fibreTransport R r e z.val.val (he z)).hom w) :=
      (orientationEquiv R n (d.continuousLinearEquivAt ℝ z.val.val (hd z))).apply_symm_apply _
    exact (congrArg c' a₃).trans (congrArg (fun y => c' (f y)) a₁)
  refine ⟨⟨β,hβ⟩,?_,?_⟩
  · refine LinearMap.ext fun w => ?_
    let F := orientationEquiv R r (e.continuousLinearEquivAt ℝ _ (he x))
    let G := orientationEquiv R n (d.continuousLinearEquivAt ℝ _ (hd x))
    change G.symm (G (φ (F.symm (F w)))) = φ w
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  intro z
  refine LinearMap.ext fun w => ?_
  let F := orientationEquiv R r (e.continuousLinearEquivAt ℝ _ (he z))
  let G := orientationEquiv R n (d.continuousLinearEquivAt ℝ _ (hd z))
  change G (G.symm (f (F (F.symm w)))) = f w
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end UniformFamily


section LabelPreparation
open ImplicitAtlas.Full.HA.PointHomology
theorem vertex_neg (p : ℕ) (j : Fin p) : standardVertices p 0 j = -1 := by
  change EuclideanSpace.proj j (standardVertices p 0) = (-1 : ℝ)
  simp only [standardVertices, Fin.cons_zero, map_neg, map_sum, PiLp.proj_apply,
    EuclideanSpace.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]


variable {p : ℕ}
abbrev FaceLabel (n : ℕ) := Option (Fin n × Bool)

def leftLabel (p q : ℕ) : FaceLabel (p+q) → FaceLabel p
  | none => none
  | some (i,b) => if h : i.val < p then some (⟨i.val,h⟩,b) else none

def rightLabel (p q : ℕ) : FaceLabel (p+q) → FaceLabel q
  | none => none
  | some (i,b) => if h : i.val < p then none else some (⟨i.val-p,by omega⟩,b)

theorem squeeze_start (c : ℝ) : squeeze p c (standardVertices p 0) = 0 := by
  apply PiLp.ext
  intro i
  change c * (shrinkReal (standardVertices p 0 i) - shrinkReal (-1)) = 0
  rw [vertex_neg,sub_self,mul_zero]
end LabelPreparation


section CoordinateLabels
open ImplicitAtlas.Full.HA.PointHomology

theorem block_labels (p r : ℕ) (w : VFC.Rn (p+r)) (a : FaceLabel (p+r))
    (h : w ∈ (halfSpaceCover (p+r)).cover.set a) :
    (linearBlocks r p rfl w).2 ∈ (halfSpaceCover p).cover.set (leftLabel p r a) ∧
    (linearBlocks r p rfl w).1 ∈ (halfSpaceCover r).cover.set (rightLabel p r a) := by
  rcases a with _|⟨i,t⟩
  · exact ⟨trivial,trivial⟩
  by_cases hi : i.val < p
  · let j : Fin p := ⟨i.val,hi⟩
    have he : (linearBlocks r p rfl w).2 j = w i :=
      (linearBlocks_second p r w j).trans (congrArg w (Fin.ext rfl))
    rw [leftLabel,rightLabel,dif_pos hi,dif_pos hi]
    refine ⟨?_,trivial⟩
    cases t
    · change (linearBlocks r p rfl w).2 j < 0
      rw [he]
      exact h
    · change 0 < (linearBlocks r p rfl w).2 j
      rw [he]
      exact h
  let j : Fin r := ⟨i.val-p,by omega⟩
  have eq : Fin.natAdd p j = i := Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi))
  have he : (linearBlocks r p rfl w).1 j = w i :=
    (linearBlocks_first p r w j).trans (congrArg w eq)
  rw [leftLabel,rightLabel,dif_neg hi,dif_neg hi]
  refine ⟨trivial,?_⟩
  cases t
  · change (linearBlocks r p rfl w).1 j < 0
    rw [he]
    exact h
  · change 0 < (linearBlocks r p rfl w).1 j
    rw [he]
    exact h

theorem squeeze_sign (p : ℕ) (c : ℝ) (hc : 0 < c) (z : VFC.Rn p) (i : Fin p) :
    (0 < squeeze p c z i ↔ -1 < z i) ∧ (squeeze p c z i < 0 ↔ z i < -1) := by
  have a := squeeze_coord p c hc i (standardVertices p 0) z
  have b := squeeze_coord p c hc i z (standardVertices p 0)
  rw [squeeze_start,vertex_neg] at a b
  exact ⟨a,b⟩

end CoordinateLabels


section EmptyParametrization
open ImplicitAtlas.Full.VA
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {κ : Type} [DecidableEq κ] {d : ℤ}
    (T : GA.Atlas X κ d) (hr : T.charts.reg ∅ = Set.univ)

def emptyChart : X ≃ₜ T.Regular ∅ where
  toFun x := ⟨T.base x, hr.ge (Set.mem_univ _)⟩
  invFun y := T.base.symm y.val
  left_inv := fun x => T.base.symm_apply_apply x
  right_inv := fun y => Subtype.ext (T.base.apply_symm_apply y.val)
  continuous_toFun := T.base.continuous.subtype_mk _
  continuous_invFun := T.base.symm.continuous.comp continuous_subtype_val

theorem emptyChart_foot (x : X) :
    GA.Foot T.transitions ∅ ∅ (emptyChart T hr x).val (T.base x) :=
  (T.compatible.1 ∅ _ _).2 rfl

omit [T2Space X] [CompactSpace X] in
theorem through_support (R : Type) [CommRing R]
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (x : X) (K : Set Y) (z : Z)
    (f : C(X,Y)) (g : C(Y,Z)) (hf : Set.MapsTo f {x}ᶜ Kᶜ) (hg : Set.MapsTo g Kᶜ {z}ᶜ)
    (k : ℕ) (a : HA.pointH R x k) :
    (HomologicalComplex.homologyMap (HA.pairMap R _ _ g hg) k).hom
      ((HomologicalComplex.homologyMap (HA.pairMap R _ _ f hf) k).hom a) =
    HA.pointMap R x z k (g.comp f) (hg.comp hf) a := by
  have h := HomologicalComplex.homologyMap_comp (HA.pairMap R _ _ f hf) (HA.pairMap R _ _ g hg) k
  rw [HA.pairMap_comp] at h
  exact ConcreteCategory.congr_hom h.symm a

end EmptyParametrization


section NormalizeRestriction
open ImplicitAtlas.Full.VA
open Bundle TopologicalSpace
open scoped Manifold ContDiff TensorProduct
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 900000
variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)


    {ι : Type} [DecidableEq ι] (A : SectionDataAtlas s ι)
    (e : GA.OrientationIdentification A.toGA R O) (l : HA.RelativeShuffleLeibniz R)

theorem normalize_restriction (hcan : IsCanonicalSectionFrame R s A l O θ e)
    {p : ℕ} (hn : p+r=n) (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn p))
    (L : VFC.Rn n ≃L[ℝ] VFC.Rn n) (b : B)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀]
    (W : Opens B)
    (hw : ∀ z ∈ W, z ∈ (chartAt (VFC.Rn n) b).source ∧ z ∈ e₀.baseSet ∧
      (P z).1 = (e₀ ((asBundleSection s).toMap r z)).2)
    (hL : ChartEstimate L (chartAt (VFC.Rn n) b) ((linearBlocks r p hn).symm ∘ P) W)
    (f : C(VFC.Rn p,↥(VFC.zeros s))) (hf : Topology.IsOpenEmbedding f)
    (c : ℝ) (hc : 0 < c) (hx : (f 0).val ∈ W)
    (hf' : ∀ v, (f v).val ∈ P.source ∧ P (f v).val = (0,squeeze p c v))
    (t : O.fiber (f 0)) (s₁ s₂ : R)
    (hcross : modelCross R l r p = s₂ • joinedGamma R r p
      (toContinuousMap (normalBlocks r p)) (normalBlocks r p).isOpenEmbedding (normalBlocks_zero r p))
    (S : Set ι) (hv : GA.RestrictionValid A.toGA S)
    (hr : (A.toGA.restrict S hv).charts.reg ∅ = Set.univ)
    (K : Set ↥(VFC.zeros s)) (hfK : Set.MapsTo f {0}ᶜ Kᶜ)
    (hframe :
      let T := A.toGA.restrict S hv
      let j := toContinuousMap (emptyChart T hr)
      let y := j (f 0)
      ∀ (g : GA.Foot T.transitions ∅ ∅ y.val (T.base (f 0)))
        (hy : y.val ∉ T.charts.bd ∅),
      ∃ hj : Set.MapsTo j Kᶜ {y}ᶜ,
        HA.relCast R (congrArg (HA.pointH R y) (show GA.regDim T ∅ = p by
          simp [GA.regDim,GA.dimE]; omega))
          ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
            (restrictFrames A.toGA S hv R O e ∅ (f 0) y g t (emptyAtom R T.lab))) =
        s₁ • (HomologicalComplex.homologyMap (HA.pairMap R _ _ j hj) p).hom
          ((HomologicalComplex.homologyMap (HA.pairMap R _ _ f hfK) p).hom (modelGamma R p))) :
    (orientationMap R n L).hom (inFrames R e₀
      (trivializationAt (VFC.Rn n) (TangentFibre n B) b) (f 0).val (hw _ hx).2.1 (hw _ hx).1
      (θ (f 0) t) (standardGenerator R r)) = (s₁*s₂) • standardGenerator R n := by
  let T := A.toGA.restrict S hv
  let j := toContinuousMap (emptyChart T hr)
  let y := j (f 0)
  have g : GA.Foot T.transitions ∅ ∅ y.val (T.base (f 0)) := emptyChart_foot T hr (f 0)
  have hy : y.val ∉ T.charts.bd ∅ := fun h => h
  have hd : GA.regDim A.toGA ∅ = p := by simp [GA.regDim,GA.dimE]; omega
  have hje : Topology.IsOpenEmbedding j := (emptyChart T hr).isOpenEmbedding
  let F := Data.orientationEquiv R r (e₀.continuousLinearEquivAt ℝ (f 0).val (hw _ hx).2.1)
  refine normalize_empty R s O θ A e l hcan hn P L b (f 0) (hw _ hx).1 e₀ (hw _ hx).2.1
    W hx hw hL (j.comp f) (hje.comp hf) c hc rfl hf' (restrict_foot A.toGA S hv g) hy hd
    t (F.symm (standardGenerator R r)) (F.apply_symm_apply _) s₁ s₂ ?_ hcross
  obtain ⟨hj,ht⟩ := hframe g hy
  rw [emptyFrame_restrict R A.toGA S hv O e (f 0) y g hy t,through_support R 0 K y f j hfK hj p] at ht
  exact ht

end NormalizeRestriction

end ExtraGeometry
#print axioms kernel_split
#print axioms local_split
#print axioms regular_coordinates
#print axioms invert_image
#print axioms inverse_image_chart
#print axioms product_coordinates
#print axioms model_natural
#print axioms model_pair_map
#print axioms lift_cross
#print axioms squeeze_cross
#print axioms linearBlocks_first
#print axioms linearBlocks_second
#print axioms split_derivative
#print axioms block_value
#print axioms paired_lift
#print axioms insert_open
#print axioms skip_obstruction
#print axioms frame_at_empty
#print axioms estimate_open
#print axioms estimate_on
#print axioms chart_map
#print axioms tangent_estimate
#print axioms tangent_change_value
#print axioms cast_value
#print axioms two_changes
#print axioms product_diagram
#print axioms normalize_empty
#print axioms constant_family
#print axioms block_labels
#print axioms squeeze_sign
#print axioms emptyChart_foot
#print axioms through_support
#print axioms normalize_restriction
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

