import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Homology
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

section CupPull

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
  (relPull_relClass)

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
    {F G H : HA.OpenModule R X} {F' G' H' : HA.OpenModule R Y}
    {A : Opens X} {A' : Opens Y} (f : C(X,Y))

/-- Realize a relative pullback on any compatible pair cover, including one
without duplicated marked indices. -/
theorem pull_on_pair (hf : ∀ x ∈ A, f x ∈ A') (φ : F'.Hom (HA.directOpen f F))
    {p : ℕ} {V : PairCover Y A'} {W : PairCover X A}
    (m : PairCoverMap f V W) (c : HA.CechCochains F' V.cover p) (hc : c ∈ relCocycles F' V p) :
    relPull f hf φ p (relClass F' A' p V c hc) =
      relClass F A p W (m.pull φ p c) (m.pull_cocycles φ p c hc) := by
  classical
  let T := PairCover.comap f hf V
  let g : W.cover.ι → T.cover.ι := fun b => if h : b ∈ W.sub then
    Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ else Sum.inl (m.toFun b)
  let k : PairCoverMap (ContinuousMap.id X) T W := {
    toFun := g
    le := by
      intro b x hx
      change x ∈ T.cover.set (g b)
      by_cases h : b ∈ W.sub
      · rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
        exact ⟨m.le b hx, W.sub_le b h hx⟩
      · rw [show g b = Sum.inl (m.toFun b) from dif_neg h]
        exact m.le b hx
    maps_sub := by
      intro b h
      rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
      exact ⟨_, rfl⟩ }
  let k₀ := PairCover.comapMap f hf V
  have he : (fun b => k₀.toFun (k.toFun b)) = m.toFun := by
    funext b
    change k₀.toFun (g b) = _
    by_cases h : b ∈ W.sub
    · rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
      rfl
    · rw [show g b = Sum.inl (m.toFun b) from dif_neg h]
      rfl
  have hle : ∀ b, W.cover.set b ≤ preOpen f (V.cover.set (k₀.toFun (k.toFun b))) :=
    fun b x hx => k₀.le _ (k.le b hx)
  have hc' : k.pull (idCoeff F) p (k₀.pull φ p c) = m.pull φ p c := by
    refine Eq.trans ?_ (LinearMap.congr_fun (pairPull_index_congr f φ V.cover W.cover
      _ _ hle m.le he p) c)
    funext t
    exact F.res_res_apply _ _ _
  rw [relPull_relClass, ← Data.relClass_pull k]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn F A p W) hc'))

/-- For an exact inverse image of the marked open, keep the old ordered
index set; in particular the two faces are pulled back in the same order. -/
def exactCover (V : PairCover Y A') (h : ∀ x, x ∈ A ↔ f x ∈ A') : PairCover X A where
  cover := V.cover.comap f
  sub := V.sub
  sub_le i hi x hx := (h x).mpr (V.sub_le i hi hx)
  sub_covers x hx := V.sub_covers (f x) ((h x).mp hx)

end CupPull

section AlignedMaps
open TopologicalSpace ImplicitAtlas.Full.SA

variable {X : Type} [TopologicalSpace X] {n : ℕ}
    (A : Opens X) (f g : C(X,VFC.Rn n))
    (hf : ∀ x ∈ A, f x ∈ punctured n) (hg : ∀ x ∈ A, g x ∈ punctured n)

def Aligned : Prop :=
  ∀ x ∈ A, ∃ i : Fin n, (0 < f x i ∧ 0 < g x i) ∨ (f x i < 0 ∧ g x i < 0)

variable (ha : Aligned A f g)

def sharedDirections : PairCover X A where
  cover := {
    ι := Option (Fin n × Bool)
    set := fun a => match a with
      | none => ⊤
      | some i => A ⊓ preOpen f ((halfSpaceCover n).cover.set (some i)) ⊓
        preOpen g ((halfSpaceCover n).cover.set (some i))
    covers := fun _ => ⟨none,trivial⟩ }
  sub := Set.range some
  sub_le := by
    rintro _ ⟨i,rfl⟩ _ h
    exact h.1.1
  sub_covers := by
    intro x hx
    obtain ⟨i,⟨hp,hq⟩|⟨hp,hq⟩⟩ := ha x hx
    · exact ⟨some (i,true),⟨_,rfl⟩,⟨hx,hp⟩,hq⟩
    exact ⟨some (i,false),⟨_,rfl⟩,⟨hx,hp⟩,hq⟩

def dirs_left : PairCoverMap f (halfSpaceCover n) (sharedDirections A f g ha) where
  toFun := id
  le := by
    rintro (_|i) _ hx
    · trivial
    exact hx.1.2
  maps_sub := fun _ h => h

def dirs_right : PairCoverMap g (halfSpaceCover n) (sharedDirections A f g ha) where
  toFun := id
  le := by
    rintro (_|i) _ hx
    · trivial
    exact hx.2
  maps_sub := fun _ h => h

include ha in
theorem aligned_pull (R : Type) [CommRing R] (z : modelOrientation R n) :
    relPull f (A := A) (A' := punctured n) hf (locallyConstantPull (modelOrientation R n) f) n
      (halfSpaceClass R n z) =
    relPull g (A := A) (A' := punctured n) hg (locallyConstantPull (modelOrientation R n) g) n
      (halfSpaceClass R n z) := by
  unfold halfSpaceClass
  rw [pull_on_pair _ _ _ (dirs_left A f g ha),pull_on_pair _ _ _ (dirs_right A f g ha)]
  let L := locallyConstantOpen X (modelOrientation R n)
  have e : (dirs_left A f g ha).pull (locallyConstantPull (modelOrientation R n) f) n
        (halfSpaceCochain R n z) =
      (dirs_right A f g ha).pull (locallyConstantPull (modelOrientation R n) g) n
        (halfSpaceCochain R n z) :=
    funext fun _ => Subtype.ext (funext fun _ => rfl)
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (congrArg (relIn L A n (sharedDirections A f g ha)) e))

theorem close_sign (x y : VFC.Rn n) (h : ‖y - x‖ < ‖x‖) :
    ∃ i : Fin n, (0 < x i ∧ 0 < y i) ∨ (x i < 0 ∧ y i < 0) := by
  by_contra! h'
  have he (i : Fin n) : ‖x i‖ ≤ ‖(y-x) i‖ := by
    rw [PiLp.sub_apply,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases lt_trichotomy (x i) 0 with hi|hi|hi
    · rw [abs_of_neg hi]
      exact le_trans (by linarith [(h' i).2 hi] : -(x i) ≤ y i - x i) (le_abs_self _)
    · rw [hi,abs_zero]
      exact abs_nonneg _
    · rw [abs_of_pos hi]
      exact le_trans (by linarith [(h' i).1 hi] : x i ≤ -(y i - x i)) (neg_le_abs _)
  have hl : ‖x‖^2 ≤ ‖y-x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,PiLp.inner_apply,PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (he i) 2
  exact (not_le.mpr (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2:ℕ) ≠ 0))) hl

theorem aligned_of_close (h : ∀ x ∈ A, ‖g x - f x‖ < ‖f x‖) : Aligned A f g :=
  fun x hx => close_sign (f x) (g x) (h x hx)

end AlignedMaps

section LinearDirection
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class
open TopologicalSpace ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ)
    (A : Opens X) (f : C(X,VFC.Rn n))

def rayCochain (V : PairCover X A) (pt : V.cover.ι → VFC.Rn n) (g : modelOrientation R n) :
    HA.CechCochains (locallyConstantOpen X (modelOrientation R n)) V.cover n :=
  fun t => ⟨fun _ => chiZ n (pt ∘ t) • g, IsLocallyConstant.const _⟩

theorem ray_cocycle (V : PairCover X A) (pt : V.cover.ι → VFC.Rn n) (g : modelOrientation R n)
    (hp : ∀ i ∈ V.sub, ∀ x ∈ V.cover.set i, 0 < ∑ k, f x k * pt i k) :
    rayCochain R n A V pt g ∈ relCocycles (locallyConstantOpen X (modelOrientation R n)) V n := by
  refine ⟨⟨⟨fun t ht => ?_, fun σ t => ?_⟩, ?_⟩, fun t ht => ?_⟩
  · refine Subtype.ext (funext fun _ => ?_)
    change chiZ n (pt ∘ t) • g = 0
    rw [chiZ_not_injective n _ (fun h' => ht (Function.Injective.of_comp (f := pt) h')),zero_smul]
  · refine Subtype.ext (funext fun _ => ?_)
    change chiZ n (fun j => pt (t (σ j))) • g =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (chiZ n (pt ∘ t) • g)
    rw [chiZ_perm n (fun j => pt (t j)) σ,mul_smul]
    rfl
  · change HA.cechD _ _ n (rayCochain R n A V pt g) = 0
    funext t
    apply Subtype.ext
    funext y
    have hsum : ∀ (s : Fin (n + 2) → locallyConstantSections (modelOrientation R n)
        (HA.cechPatch V.cover t)), (∑ i, s i).1 y = ∑ i, (s i).1 y :=
      fun s => by rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
    refine (hsum _).trans ?_
    change ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      (chiZ n (fun j => pt (t (i.succAbove j))) • g) = 0
    simp only [smul_smul]
    rw [← Finset.sum_smul,chiZ_gale n (fun j => pt (t j)),zero_smul]
  · refine Subtype.ext (funext fun y => ?_)
    change chiZ n (pt ∘ t) • g = 0
    rw [chiZ_of_pos n (pt ∘ t) (f y.1) (fun i => hp _ (ht i) _ (y.2 i)),zero_smul]

variable (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)

theorem transpose_weight (t : Fin (n+1) → Option (Fin n × Bool)) (ht : NoOpp n t)
    (g : modelOrientation R n) :
    chiZ n (fun j => matMap n (transposeMat n L) (labelPt n (t j))) • g =
      (halfSpaceMatrix n t).det • (orientationMap R n L).hom g := by
  let M := transposeMat n L
  have hm : M.det = LinearMap.det (L : VFC.Rn n →ₗ[ℝ] VFC.Rn n) := det_transposeMat n L
  have hM : M.det ≠ 0 := by rw [hm]; exact L.toLinearEquiv.isUnit_det'.ne_zero
  let e := (toEquiv n (matMap n M) (matMap_injective n _ hM)).toLinearEquiv
  obtain ⟨δ,hδ,hb⟩ := exists_radius n
  have h := chiZ_near n δ hδ hb t ht e (fun j => labelPt n (t j))
    (fun _ => by rw [dist_self]; exact hδ)
  have he : LinearMap.det (e : VFC.Rn n →ₗ[ℝ] VFC.Rn n) = M.det := det_matMap n M
  have hs : ((SignType.sign M.det : ℤ) : R) = sgn R M.det := by
    rcases lt_or_gt_of_ne hM with h|h
    · rw [sign_neg h,sgn,if_neg (not_lt.mpr h.le)]
      simp
    · rw [sign_pos h,sgn,if_pos h]
      simp
  change chiZ n (fun j => e (labelPt n (t j))) • g = _
  rw [h,he,mul_comm,mul_smul,orientationMap_det,← hm,← hs,Int.cast_smul_eq_zsmul R]

theorem linear_pull (hf : ∀ x ∈ A, f x ∈ punctured n) (g : C(X,VFC.Rn n))
    (hg : ∀ x ∈ A, g x ∈ punctured n) (he : ∀ x, g x = L (f x))
    (z : modelOrientation R n) :
    relPull f (A := A) (A' := punctured n) hf (locallyConstantPull (modelOrientation R n) f) n
      (halfSpaceClass R n z) =
    relPull g (A := A) (A' := punctured n) hg (locallyConstantPull (modelOrientation R n) g) n
      (halfSpaceClass R n ((orientationMap R n L).hom z)) := by
  let F := locallyConstantOpen X (modelOrientation R n)
  let U := PairCover.comap f (A := A) (A' := punctured n) hf (halfSpaceCover n)
  let V := PairCover.comap g (A := A) (A' := punctured n) hg (halfSpaceCover n)
  let u := PairCover.comapMap f (A := A) (A' := punctured n) hf (halfSpaceCover n)
  let v := PairCover.comapMap g (A := A) (A' := punctured n) hg (halfSpaceCover n)
  let W : PairCover X A := {
    cover := {
      ι := U.cover.ι ⊕ V.cover.ι
      set := Sum.elim U.cover.set V.cover.set
      covers := fun x => by
        obtain ⟨i,hi⟩ := U.cover.covers x
        exact ⟨Sum.inl i,hi⟩ }
    sub := {i | Sum.elim (fun a => a ∈ U.sub) (fun b => b ∈ V.sub) i}
    sub_le := by
      rintro (i|i) hi
      · exact U.sub_le i hi
      · exact V.sub_le i hi
    sub_covers := fun x hx => by
      obtain ⟨i,hi,hix⟩ := U.sub_covers x hx
      exact ⟨Sum.inl i,hi,hix⟩ }
  let i : PairCoverMap (ContinuousMap.id X) W U :=
    ⟨Sum.inl,fun _ _ h => h,fun _ h => h⟩
  let j : PairCoverMap (ContinuousMap.id X) W V :=
    ⟨Sum.inr,fun _ _ h => h,fun _ h => h⟩
  let pt : W.cover.ι → VFC.Rn n := Sum.elim (fun a => labelPt n (u.toFun a))
    (fun a => matMap n (transposeMat n L) (labelPt n (v.toFun a)))
  let c := rayCochain R n A W pt z
  have hc : c ∈ relCocycles F W n := by
    apply ray_cocycle R n A f W pt z
    rintro (a|a) ha x hx
    · refine pos_of_mem_halfSpace n _ _ (u.le a hx) fun h => ?_
      obtain ⟨w,hw⟩ := u.maps_sub a ha
      exact Option.some_ne_none w (hw.trans h)
    · change 0 < ∑ k, f x k * matMap n (transposeMat n L) (labelPt n (v.toFun a)) k
      rw [pairing_transposeMat]
      change 0 < ∑ k, L (f x) k * labelPt n (v.toFun a) k
      rw [← he]
      refine pos_of_mem_halfSpace n _ _ (v.le a hx) fun h => ?_
      obtain ⟨w,hw⟩ := v.maps_sub a ha
      exact Option.some_ne_none w (hw.trans h)
  have e1 : i.pull (idCoeff F) n c =
      u.pull (locallyConstantPull (modelOrientation R n) f) n (halfSpaceCochain R n z) := by
    funext t
    refine Subtype.ext (funext fun x => ?_)
    change chiZ n (fun k => labelPt n (u.toFun (t k))) • z =
      (halfSpaceMatrix n (fun k => u.toFun (t k))).det • z
    rw [chiZ_labels n _ (noOpp_of_mem n (f x.1) _ fun k => u.le (t k) (x.2 k))]
  have e2 : j.pull (idCoeff F) n c =
      v.pull (locallyConstantPull (modelOrientation R n) g) n
        (halfSpaceCochain R n ((orientationMap R n L).hom z)) := by
    funext t
    refine Subtype.ext (funext fun x => ?_)
    exact transpose_weight R n L (fun k => v.toFun (t k))
      (noOpp_of_mem n (g x.1) _ fun k => v.le (t k) (x.2 k)) z
  unfold halfSpaceClass
  rw [pull_on_pair _ _ _ u,pull_on_pair _ _ _ v]
  exact (relClass_congr U _ _ e1.symm _ _).trans ((relClass_pull_id W U i c hc).trans
    ((relClass_pull_id W V j c hc).symm.trans (relClass_congr V _ _ e2 _ _)))

end LinearDirection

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

section RelativeDerivative
open TopologicalSpace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {n : ℕ}
    (A : Opens X) (f g : C(X,VFC.Rn n))
    (hf : ∀ x ∈ A, f x ∈ punctured n) (hg : ∀ x ∈ A, g x ∈ punctured n)
    (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)

/-- Compare with the model through the derivative. Only a relative
small-error estimate is needed, in the common punctured open. -/
theorem derivative_pull (h : ∀ x ∈ A, ‖g x - L (f x)‖ < ‖L (f x)‖)
    (z : modelOrientation R n) :
    relPull f (A := A) (A' := punctured n) hf (locallyConstantPull (modelOrientation R n) f) n
      (halfSpaceClass R n z) =
    relPull g (A := A) (A' := punctured n) hg (locallyConstantPull (modelOrientation R n) g) n
      (halfSpaceClass R n ((orientationMap R n L).hom z)) := by
  let k : C(X,VFC.Rn n) := ⟨fun x => L (f x), L.continuous.comp f.continuous⟩
  have hk : ∀ x ∈ A, k x ∈ punctured n := fun x hx he =>
    hf x hx (L.injective ((show L (f x) = 0 from he).trans (map_zero L).symm))
  exact (linear_pull R n A f L hf k hk (fun _ => rfl) z).trans
    (aligned_pull A k g hk hg (aligned_of_close A k g h) R _)

theorem chart_pull (F : VFC.Rn n → VFC.Rn n) (a : VFC.Rn n)
    (h : HasStrictFDerivAt F (L : VFC.Rn n →L[ℝ] VFC.Rn n) a) :
    ∃ W : Opens (VFC.Rn n), a ∈ W ∧
      ∀ (y : VFC.Rn n), y ∈ W →
      ∀ (X : Type) [TopologicalSpace X] (A : Opens X) (f g : C(X,VFC.Rn n))
        (hf : ∀ x ∈ A, f x ∈ punctured n) (hg : ∀ x ∈ A, g x ∈ punctured n),
      (∀ x ∈ A, f x + y ∈ W) →
      (∀ x ∈ A, g x = F (f x + y) - F y) →
      ∀ (z : modelOrientation R n),
      relPull f (A := A) (A' := punctured n) hf (locallyConstantPull (modelOrientation R n) f) n
        (halfSpaceClass R n z) =
      relPull g (A := A) (A' := punctured n) hg (locallyConstantPull (modelOrientation R n) g) n
        (halfSpaceClass R n ((orientationMap R n L).hom z)) := by
  obtain ⟨W,ha,hW⟩ := strict_near L F a h
  refine ⟨W,ha,?_⟩
  intro y hy X _ A f g hf hg hw he z
  refine derivative_pull R A f g hf hg L (fun x hx => ?_) z
  have hn : f x + y ≠ y := by simpa using (show f x ≠ 0 from hf x hx)
  have hp := hW _ (hw x hx) y hy hn
  rw [add_sub_cancel_right,← he x hx] at hp
  exact hp

end RelativeDerivative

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
#print axioms aligned_pull
#print axioms close_sign
#print axioms aligned_of_close
#print axioms ray_cocycle
#print axioms transpose_weight
#print axioms linear_pull
#print axioms lower_ratio
#print axioms strict_bound
#print axioms strict_near
#print axioms derivative_pull
#print axioms chart_pull
#print axioms close_pointMap
#print axioms derivative_pointMap
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

