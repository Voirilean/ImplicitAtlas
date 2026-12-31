import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.Linear
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.Pair

/-! Invert the frame comparisons and use the same midpoint in both directions. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Bundle
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {X : Type} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
local notation "𝕀" => 𝓘(ℝ, V)
local notation "TX" => TangentBundle 𝕀 X
local notation "𝕋" => ModelWithCorners.tangent 𝕀
local notation "𝔻" => ModelWithCorners.prod 𝕀 𝕀

variable [FiniteDimensional ℝ V]
local notation "𝕃" => 𝓘(ℝ, V →L[ℝ] V)

def asEquiv (A : V →L[ℝ] V) : V ≃ₗ[ℝ] V := by
  classical
  exact if h : Function.Bijective A then LinearEquiv.ofBijective A.toLinearMap h
    else LinearEquiv.refl ℝ V

omit [FiniteDimensional ℝ V] in
lemma equiv_apply {A : V →L[ℝ] V} (h : Function.Bijective A) (v : V) :
    asEquiv A v = A v := by
  classical
  unfold asEquiv
  rw [dif_pos h]
  rfl

variable {A : X → X → V →L[ℝ] V} {b m x : X}

lemma bijective_rep (hm : m ∈ (chartAt V b).source) (hx : x ∈ (chartAt V b).source)
    (hu : IsUnit (reprOp b A (m,x))) : Function.Bijective (A m x) := by
  obtain ⟨u,hu⟩ := hu
  have he (w : V) : A m x w = back b x (u.val (front b m w)) := by
    rw [hu]
    simp only [reprOp,ContinuousLinearMap.comp_apply,back_front hm,back_front hx]
  have hb₁ : Function.Bijective (front b m) := Function.bijective_iff_has_inverse.mpr
    ⟨back b m,back_front hm,front_back hm⟩
  have hb₂ : Function.Bijective (back b x) := Function.bijective_iff_has_inverse.mpr
    ⟨front b x,front_back hx,back_front hx⟩
  rw [show ⇑(A m x) = back b x ∘ u.val ∘ front b m from funext he]
  exact hb₂.comp ((ContinuousLinearEquiv.ofUnit u).bijective.comp hb₁)

lemma repr_act (hm : m ∈ (chartAt V b).source) (hx : x ∈ (chartAt V b).source)
    (hu : IsUnit (reprOp b A (m,x))) (w : V) :
    front b x (asEquiv (A m x) w) = reprOp b A (m,x) (front b m w) := by
  rw [equiv_apply (bijective_rep hm hx hu)]
  simp only [reprOp,ContinuousLinearMap.comp_apply,back_front hm]

lemma repr_back (hm : m ∈ (chartAt V b).source) (hx : x ∈ (chartAt V b).source)
    (hu : IsUnit (reprOp b A (m,x))) (v : V) :
    front b m ((asEquiv (A m x)).symm v) =
      Ring.inverse (reprOp b A (m,x)) (front b x v) := by
  obtain ⟨w,rfl⟩ := (asEquiv (A m x)).surjective v
  rw [LinearEquiv.symm_apply_apply,repr_act hm hx hu]
  change _ = (Ring.inverse (reprOp b A (m,x)) * reprOp b A (m,x)) (front b m w)
  rw [Ring.inverse_mul_cancel _ hu]
  rfl

/-- Compare the two endpoints through the same midpoint. -/
def ratio (A : X → X → V →L[ℝ] V) (μ : X × X → X) (x y : X) : V ≃ₗ[ℝ] V :=
  ((asEquiv (A (μ (x,y)) x)).symm).trans (asEquiv (A (μ (x,y)) y))

/-- Validity of one fixed local expression for the comparison, including invertibility. -/
def usable (b : X) (A : X → X → V →L[ℝ] V) (q : X × X) : Prop :=
  q.1 ∈ (chartAt V b).source ∧ q.2 ∈ (chartAt V b).source ∧
  ContMDiffAt 𝔻 𝕃 ∞ (reprOp b A) q ∧ IsUnit (reprOp b A q)

lemma usable_near (h : Near 𝔻 𝕃 (reprOp b A) (b,b))
    (hA : ∀ v : V, A b b v = v + v) : ∀ᶠ q in 𝓝 (b,b), usable b A q := by
  have hb := mem_chart_source V b
  have he (w : V) : reprOp b A (b,b) w = w + w := by
    simp only [reprOp,ContinuousLinearMap.comp_apply,front_self,back_self,hA,ContinuousLinearMap.id_apply]
  have hsurj : Function.Surjective (reprOp b A (b,b)) := by
    intro w
    refine ⟨(2:ℝ)⁻¹ • w, ?_⟩
    rw [he,← add_smul]
    norm_num
  have hu := linearUnit _ ⟨(LinearMap.injective_iff_surjective
    (f := (reprOp b A (b,b)).toLinearMap)).mpr hsurj,hsurj⟩
  have ho := (chartAt V b).open_source
  filter_upwards [h,h.atPoint.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hu),
    (ho.prod ho).mem_nhds (show (b,b) ∈ (chartAt V b).source ×ˢ (chartAt V b).source
      from ⟨hb,hb⟩)] with q hq hunit hqq using ⟨hqq.1,hqq.2,hq,hunit⟩

def pairOf (p : TX × X) : X × X := (p.1.1,p.2)
local notation "𝔼" => ModelWithCorners.prod 𝕋 𝕀
omit [FiniteDimensional ℝ V] in
lemma pairAt (p : TX × X) : ContMDiffAt 𝔼 𝔻 ∞ (pairOf (V := V)) p :=
  ((Bundle.contMDiffAt_proj (TangentSpace 𝕀)).comp p contMDiffAt_fst).prod_mk contMDiffAt_snd

def smoothRatio (P : X → X → V ≃ₗ[ℝ] V) (q : X × X) :=
  ∀ p : TX × X, pairOf p = q → ContMDiffAt 𝔼 𝕋 ∞
    (fun r : TX × X => (⟨r.2,P r.1.1 r.2 r.1.2⟩ : TX)) p

lemma ratioAt {μ : X × X → X} {q : X × X} (hs : ContMDiffAt 𝔻 𝕀 ∞ μ q)
    (hu : ∀ᶠ r in 𝓝 q, usable b A (μ r,r.1) ∧ usable b A (μ r,r.2)) :
    smoothRatio (ratio A μ) q := by
  rintro p rfl
  obtain ⟨h₁,h₂⟩ := hu.self_of_nhds
  have hμ := hs.comp p (pairAt p)
  let X₁ := fun r : TX × X => (μ (pairOf r),r.1.1)
  let X₂ := fun r : TX × X => (μ (pairOf r),r.2)
  have hx : ContMDiffAt 𝔼 𝔻 ∞ X₁ p :=
    hμ.prod_mk ((Bundle.contMDiffAt_proj (TangentSpace 𝕀)).comp p contMDiffAt_fst)
  have hy : ContMDiffAt 𝔼 𝔻 ∞ X₂ p := hμ.prod_mk contMDiffAt_snd
  have hxi : ContDiffAt ℝ ∞ Ring.inverse (reprOp b A (X₁ p)) := by
    obtain ⟨u,hu'⟩ := h₁.2.2.2
    change ContDiffAt ℝ ∞ Ring.inverse (reprOp b A (μ (pairOf p),(pairOf p).1))
    rw [← hu']
    exact contDiffAt_ring_inverse ℝ u
  let W := fun r : TX × X => reprOp b A (X₂ r)
    (Ring.inverse (reprOp b A (X₁ r)) (front b r.1.1 r.1.2))
  have hw : ContMDiffAt 𝔼 𝕀 ∞ W p :=
    (h₂.2.2.1.comp p hy).clm_apply
      ((hxi.comp_contMDiffAt (f := fun r : TX × X => reprOp b A (X₁ r)) (x := p) (h₁.2.2.1.comp p hx)).clm_apply
        ((frontAt (z := p.1) h₁.2.1).comp p contMDiffAt_fst))
  have hyw : ContMDiffAt 𝔼 𝕋 ∞ (fun r : TX × X => (r.2,W r)) p :=
    contMDiffAt_snd.prod_mk hw
  refine ((backAt (z := (p.2,W p)) h₂.2.1).comp p hyw).congr_of_eventuallyEq ?_
  filter_upwards [(pairAt p).continuousAt.eventually hu] with r hr
  have he : front b r.2 (ratio A μ r.1.1 r.2 r.1.2) = W r := by
    unfold ratio
    rw [LinearEquiv.trans_apply,repr_act (m := μ (r.1.1,r.2)) (x := r.2) (A := A) hr.2.1 hr.2.2.1 hr.2.2.2.2,
      repr_back (m := μ (r.1.1,r.2)) (x := r.1.1) (A := A) hr.1.1 hr.1.2.1 hr.1.2.2.2]
    rfl
  change (⟨r.2,ratio A μ r.1.1 r.2 r.1.2⟩ : TX) =
    ⟨r.2,back (V := V) b r.2 (W r)⟩
  rw [← he]
  exact congrArg (fun v : V => (⟨r.2,v⟩ : TX)) (back_front (x := r.2) hr.2.2.1 (ratio A μ r.1.1 r.2 r.1.2)).symm

lemma midpoint [T2Space X] [CompactSpace X] {e : X → V → X} (he : Addition e) :
    ∃ μ : X × X → X, ∀ x : X, μ (x,x) = x ∧ Near 𝔻 𝕀 μ (x,x) ∧
      ∀ᶠ q in 𝓝 (x,x), μ q.swap = μ q := by
  obtain ⟨g,hg⟩ := endpoints he (c := -1) (by norm_num)
  refine ⟨fun q => (g q).1,?_⟩
  intro x
  obtain ⟨hg',hl,hr⟩ := hg x
  have hz : g (x,x) = ⟨x,0⟩ := by
    have H := hl.self_of_nhds
    simpa only [ends,smul_zero,he.1] using H
  refine ⟨congrArg Bundle.TotalSpace.proj hz,?_,?_⟩
  · filter_upwards [hg'] with q hq
    exact (Bundle.contMDiffAt_proj (TangentSpace 𝕀)).comp q hq
  · let n := fun t : TX => (⟨t.1,(-1:ℝ) • t.2⟩ : TX)
    have ht : Tendsto (n ∘ g) (𝓝 (x,x)) (𝓝 (⟨x,0⟩ : TX)) := by
      have H := ((scale (r := -1) (g (x,x))).comp (x,x) hg'.atPoint).continuousAt.tendsto
      change Tendsto (n ∘ g) (𝓝 (x,x)) (𝓝 (n (g (x,x)))) at H
      rw [hz] at H
      have hn : n (⟨x,0⟩ : TX) = ⟨x,0⟩ := by simp only [n,smul_zero]
      rw [hn] at H
      exact H
    filter_upwards [hr,ht.eventually hl] with q hq hq'
    have hswap : ends e (-1) (n (g q)) = q.swap := by
      conv_rhs => rw [← hq]
      simp only [ends,n,neg_one_smul,neg_neg,Prod.swap_prod_mk]
    change g (ends e (-1) (n (g q))) = n (g q) at hq'
    rw [hswap] at hq'
    have HH := congrArg (fun z : TX => z.1) hq'
    exact HH

theorem transport [T2Space X] [CompactSpace X] {e : X → V → X} (he : Addition e)
    (J : X → V →L[ℝ] V) (sq : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff 𝕋 𝕋 ∞ (fun t : TX => (⟨t.1,J t.1 t.2⟩ : TX))) :
    ∃ P : X → X → V ≃ₗ[ℝ] V, (∀ x v, P x x v = v) ∧ ∀ x : X,
      ∀ᶠ q in 𝓝 (x,x), smoothRatio P q ∧
        ∀ v, P q.2 q.1 (P q.1 q.2 v) = v ∧ P q.1 q.2 (J q.1 v) = J q.2 (P q.1 q.2 v) := by
  obtain ⟨μ,hμ⟩ := midpoint he
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (chartAt V x).source) (fun x => (chartAt V x).open_source)
    (fun x _ => mem_iUnion.2 ⟨x,mem_chart_source V x⟩)
  let c := fun i : s => (i : X)
  have hcov : (univ : Set X) ⊆ ⋃ i : s, (chartAt V (c i)).source := by
    intro y hy
    obtain ⟨b,hb,hyb⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hyb⟩
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝕀 isClosed_univ
    (fun i : s => (chartAt V (c i)).source) (fun i => (chartAt V (c i)).open_source) hcov
  let ρ := fun i : s => (f i : X → ℝ)
  let A := average J c ρ
  have hsum : ∀ z, ∑ i, ρ i z = 1 := by
    intro z
    have h := f.sum_eq_one (mem_univ z)
    rwa [finsum_eq_sum_of_fintype] at h
  refine ⟨ratio A μ,fun x v => LinearEquiv.apply_symm_apply _ _,?_⟩
  intro x
  obtain ⟨hx,hsm,hsym⟩ := hμ x
  have hu : ∀ᶠ q in 𝓝 (x,x), usable x A q := usable_near
    (averageNear J c ρ hJ (fun i => (f i).contMDiff) hf x)
    (average_self J c ρ sq hf hsum x)
  have hm : Tendsto μ (𝓝 (x,x)) (𝓝 x) := by
    have h := hsm.atPoint.continuousAt.tendsto
    rwa [hx] at h
  have hp : ∀ᶠ q in 𝓝 (x,x), usable x A (μ q,q.1) ∧ usable x A (μ q,q.2) :=
    ((hm.prod_mk_nhds continuousAt_fst).eventually hu).and
      ((hm.prod_mk_nhds continuousAt_snd).eventually hu)
  filter_upwards [hsm,hsym,eventually_eventually_nhds.mpr hp] with q hq hσ hq'
  refine ⟨ratioAt hq hq',fun v => ?_⟩
  obtain ⟨h₁,h₂⟩ := hq'.self_of_nhds
  have hc (y : X) (hy : usable x A (μ q,y)) (w : V) :
      asEquiv (A (μ q) y) (J (μ q) w) = J y (asEquiv (A (μ q) y) w) := by
    have hb := bijective_rep hy.1 hy.2.1 hy.2.2.2
    rw [equiv_apply hb,equiv_apply hb]
    exact average_comm J c ρ sq _ _ _
  have hσ' : μ (q.2,q.1) = μ (q.1,q.2) := hσ
  constructor
  · simp only [ratio,hσ',LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply]
  · obtain ⟨w,rfl⟩ := (asEquiv (A (μ q) q.1)).surjective v
    simp only [ratio,LinearEquiv.trans_apply,← hc q.1 h₁ w,
      LinearEquiv.symm_apply_apply,hc q.2 h₂ w]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube
