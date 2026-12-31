import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core.Relative

/-! Buffered plane disks with inverse coordinates on the total space. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core

set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

theorem Twins.near {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X] [ChartedSpace F Y]
    {f : X → Y} {g : Y → X} {x : X} (h : Twins E F f g x) :
    ∀ᶠ t in 𝓝 x, Twins E F f g t := by
  filter_upwards [h.1.eventually_nhds,h.1.self_of_nhds.1.continuousAt.eventually
    h.2.eventually_nhds] with t h₁ h₂
  exact ⟨h₁,h₂⟩

variable {I : Context} {A : Pointed I} {P : Parameters A} {c : Disks P}
  {r : A.S.P.T → A.S.P.T} {U : Set A.S.P.T}

abbrev Domain (P : Parameters A) := Par P × PlaneCoord

def PatchAt (P : Parameters A) (r : A.S.P.T → A.S.P.T) (U : Set A.S.P.T)
    (f : Domain P → A.S.P.T) (g : A.S.P.T → Domain P) (p : Par P) : Prop :=
  ∀ z ∈ disk 2, Twins (Domain P) (Emod A) f g (p,z) ∧
    f (p,z) ∈ U ∧ f (p,z) ∈ regular A.S ∧ A.S.P.F.proj (f (p,z)) = P.base p ∧
    r (f (p,z)) = f (0,z)

theorem local_patch (hp : ChartOK P) (hn : c.NodeAtlas)
    (hr : Fixes (Emod A) (ZeroSet P) (outside c innerRadius) r)
    (hZ : ∀ x ∈ outside c innerRadius, ∀ᶠ y in 𝓝 x, r y ∈ ZeroSet P)
    (hU : IsOpen U) {x : A.S.P.T} (hu : x ∈ U) (hx : x ∈ outside c innerRadius) :
    ∃ (f : Domain P → A.S.P.T) (g : A.S.P.T → Domain P),
      f (0,0) = x ∧ ∀ᶠ p in 𝓝 (0 : Par P), PatchAt P r U f g p := by
  obtain ⟨v,w,G,ht,hw⟩ := chart_retract hp hn hr hZ hx
  let F := fun y => (param P y,v (r y))
  let z₀ := v (r x)
  have he : F x = (0,z₀) := Prod.ext (param_zero hp hx.1) rfl
  have hg : Twins (Par P × ℂ) (Emod A) G F (0,z₀) := he ▸ ht.symm
  have hg0 : G (0,z₀) = x := by rw [← he]; exact ht.1.self_of_nhds.2
  have hg' := hg.1.self_of_nhds.1.continuousAt
  rw [ContinuousAt,hg0] at hg'
  have hs := reg_outside hp hn radii.1 hx
  have hall : ∀ᶠ q : Par P × ℂ in 𝓝 (0,z₀),
      Twins (Par P × ℂ) (Emod A) G F q ∧ G q ∈ U ∧ G q ∈ regular A.S ∧
      A.S.P.F.proj (G q) = P.base q.1 ∧ r (G q) = w q.2 := by
    filter_upwards [hg.near,hg.1,hg' (hU.mem_nhds hu),
      hg' (A.S.P.geom.open_smooth.mem_nhds hs),hg'.eventually (param_near hp hx.1),
      hg'.eventually hw] with q h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₃,h₄,h₅.2.symm.trans (congrArg P.base (congrArg Prod.fst h₂.2)),
      h₆.symm.trans (congrArg w (congrArg Prod.snd h₂.2))⟩
  obtain ⟨B,hB,Z,hZ',hsub⟩ := mem_nhds_prod_iff.mp (eventually_iff.mp hall)
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hZ'
  let L : PlaneCoord ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let a := ε / 2
  have ha : 0 < a := half_pos hε
  let e := fun z => a • L z + z₀
  let i := fun w : ℂ => L.symm (a⁻¹ • (w-z₀))
  have hei (w) : e (i w) = w := by
    dsimp only [e,i]
    rw [L.apply_symm_apply,smul_inv_smul₀ ha.ne',sub_add_cancel]
  have hie (z) : i (e z) = z := by
    dsimp only [e,i]
    rw [add_sub_cancel_right,inv_smul_smul₀ ha.ne',L.symm_apply_apply]
  let E : Domain P → Par P × ℂ := fun q => (q.1,e q.2)
  let J : Par P × ℂ → Domain P := fun q => (q.1,i q.2)
  have he' : ContDiff ℝ ∞ e :=
    (contDiff_const.smul L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).add contDiff_const
  have hi' : ContDiff ℝ ∞ i :=
    L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hE (t) : Twins (Domain P) (Par P × ℂ) E J t := by
    refine ⟨Eventually.of_forall (fun q => ⟨?_,?_⟩),Eventually.of_forall (fun q => ⟨?_,?_⟩)⟩
    · exact contMDiffAt_iff_contDiffAt.mpr (contDiff_fst.prod (he'.comp contDiff_snd)).contDiffAt
    · exact Prod.ext rfl (hie q.2)
    · exact contMDiffAt_iff_contDiffAt.mpr (contDiff_fst.prod (hi'.comp contDiff_snd)).contDiffAt
    · exact Prod.ext rfl (hei q.2)
  refine ⟨G ∘ E,J ∘ F,by simpa [E,e] using hg0,?_⟩
  filter_upwards [hB] with p hpb
  intro z hz
  have hez : e z ∈ Z := by
    apply hε'
    rw [Metric.mem_ball,dist_eq_norm]
    dsimp only [e]
    rw [add_sub_cancel_right,norm_smul,L.norm_map,Real.norm_of_nonneg ha.le]
    have hz' := mem_ball_zero_iff.mp hz
    exact (mul_lt_mul_of_pos_left hz' ha).trans_eq (by dsimp [a]; ring)
  have h := hsub (show (p,e z) ∈ B ×ˢ Z from ⟨hpb,hez⟩)
  have h₀ := hsub (show ((0:Par P),e z) ∈ B ×ˢ Z from ⟨mem_of_mem_nhds hB,hez⟩)
  have hz₀ : G (0,e z) ∈ ZeroSet P := h₀.2.2.2.1
  exact ⟨h.1.comp (f := E) (x := (p,z)) (hE _),h.2.1,h.2.2.1,h.2.2.2.1,
    h.2.2.2.2.trans (h₀.2.2.2.2.symm.trans (hr.1 _ hz₀))⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

/-! A finite family of buffered disks, and its lifts to the normalizations. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core

set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {I : Context} {A : Pointed I} {P : Parameters A} {c : Disks P}
  {r : A.S.P.T → A.S.P.T} {U : Set A.S.P.T}

/-- The small disks cover not just the compact centre part but a total
neighbourhood of it. Properness then brings the nearby fibres into play. -/
theorem finite_patches (hp : ChartOK P) (hn : c.NodeAtlas)
    (hr : Fixes (Emod A) (ZeroSet P) (outside c innerRadius) r)
    (hZ : ∀ x ∈ outside c innerRadius, ∀ᶠ y in 𝓝 x, r y ∈ ZeroSet P)
    (hU : IsOpen U) (hu : outside c coverRadius ⊆ U) :
    ∃ (m : ℕ) (f : Fin m → Domain P → A.S.P.T) (g : Fin m → A.S.P.T → Domain P),
      ∀ᶠ p in 𝓝 (0 : Par P), (∀ i, PatchAt P r U (f i) (g i) p) ∧
      ∀ q : (presentation P).C p, q ∉ c.middle p coverRadius →
        ∃ i z, z ∈ disk 1 ∧ f i (p,z) = q.val := by
  classical
  let K := outside c coverRadius
  have h₂ := (radii.2.2.1.trans (radii.2.2.2.1.trans radii.2.2.2.2)).le
  have hk : IsCompact K := compact_outside hp hn h₂
  choose f g he hpatch using fun x : K =>
    local_patch hp hn hr hZ hU (hu x.property) (outside_mono radii.2.1.le x.property)
  let B (x : K) := {p | p ∈ P.Ω ∧ PatchAt P r U (f x) (g x) p}
  let O (x : K) := interior (f x '' (B x ×ˢ disk 1))
  have ho (x : K) : x.val ∈ O x := by
    have hb : B x ∈ 𝓝 0 := inter_mem (hp.2.1.mem_nhds hp.2.2.1) (hpatch x)
    have ht := ((hpatch x).self_of_nhds 0 (Metric.mem_ball_self (by norm_num))).1
    apply mem_interior_iff_mem_nhds.mpr
    rw [← he x]
    exact ht.image (prod_mem_nhds hb (Metric.ball_mem_nhds _ (by norm_num)))
  obtain ⟨t,hcov⟩ := hk.elim_finite_subcover O (fun _ => isOpen_interior)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,ho ⟨y,hy⟩⟩)
  let a : Fin t.card → K := fun i => (t.equivFin.symm i).val
  have hnear := move_middle hp hn h₂ (Q := fun y => y ∈ ⋃ i ∈ t, O i)
    (fun x hx => (isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_interior).mem_nhds (hcov hx))
  refine ⟨t.card,fun i => f (a i),fun i => g (a i),?_⟩
  have hfin : ∀ᶠ p in 𝓝 (0 : Par P), ∀ i, PatchAt P r U (f (a i)) (g (a i)) p :=
    eventually_all.mpr (fun i => hpatch (a i))
  filter_upwards [hfin,hnear,hp.2.1.mem_nhds hp.2.2.1] with p h₁ h₂' h₃
  refine ⟨h₁,fun q hq => ?_⟩
  obtain ⟨x,hx,hqx⟩ := mem_iUnion₂.mp (h₂' q hq)
  obtain ⟨⟨u,z⟩,⟨hb,hz⟩,e⟩ := (show q.val ∈ f x '' (B x ×ˢ disk 1) from interior_subset hqx)
  have hz' : z ∈ disk 2 := Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz
  have hbase : P.base u = P.base p := by
    convert ((hb.2 z hz').2.2.2.1).symm.trans ((congrArg A.S.P.F.proj e).trans q.property) using 1
  have heq := hp.2.2.2.2.2.1.injOn hb.1 h₃ hbase
  change u = p at heq
  subst u
  refine ⟨t.equivFin ⟨x,hx⟩,z,hz,?_⟩
  simpa only [a,Equiv.symm_apply_apply] using e

def lifted (P : Parameters A) (f : Domain P → A.S.P.T) (p : Par P) (z : PlaneCoord) :
    (presentation P).Riem p := by
  classical
  let N := (presentation P).norm p
  exact if h : A.S.P.F.proj (f (p,z)) = P.base p then
    (N.onto ⟨f (p,z),h⟩).choose else N.surface.nonempty.some

def readLift (P : Parameters A) (f : Domain P → A.S.P.T) (q : Domain P) :=
  forgetN P q.1 (lifted P f q.1 q.2)

theorem readLift_eq {f : Domain P → A.S.P.T} {p : Par P} {z : PlaneCoord}
    (h : A.S.P.F.proj (f (p,z)) = P.base p) : readLift P f (p,z) = f (p,z) := by
  classical
  unfold readLift lifted
  dsimp only
  rw [dif_pos h]
  exact congrArg Subtype.val (((presentation P).norm p).onto ⟨f (p,z),h⟩).choose_spec

theorem smooth_lifted {f : Domain P → A.S.P.T} {g : A.S.P.T → Domain P} {p : Par P}
    (h : PatchAt P r U f g p) :
    ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (lifted P f p) (disk 2) ∧
      ∀ z ∈ disk 2, readLift P f (p,z) ∈ regular A.S ∧
        Function.Bijective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (lifted P f p) z) := by
  have he (z) (hz : z ∈ disk 2) := readLift_eq (h z hz).2.2.2.1
  have hi (z) (hz : z ∈ disk 2) : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (lifted P f p) z := by
    have ht := (h z hz).1.1.self_of_nhds.1
    have hs : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,Domain P) ∞ (fun w => (p,w)) z :=
      contMDiffAt_const.prod_mk_space contMDiffAt_id
    apply lift_smooth P p
    · refine (ht.comp z hs).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact he w hw
    · change readLift P f (p,z) ∈ _
      rw [he z hz]
      exact (h z hz).2.2.1
  refine ⟨fun z hz => (hi z hz).contMDiffWithinAt,fun z hz => ⟨by rw [he z hz]; exact (h z hz).2.2.1,?_⟩⟩
  let F := lifted P f p
  let H := Prod.snd ∘ g ∘ forgetN P p
  have hv : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) ∞ H (F z) := by
    have h' := (h z hz).1.2.self_of_nhds.1
    rw [← he z hz] at h'
    exact (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd).comp (F z)
      (h'.comp (F z) (((presentation P).norm p).smooth _))
  have he' : H ∘ F =ᶠ[𝓝 z] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact congrArg Prod.snd ((congrArg g (he w hw)).trans (h w hw).1.1.self_of_nhds.2)
  have hd := he'.mfderiv_eq (I := 𝓘(ℝ,PlaneCoord)) (I' := 𝓘(ℝ,PlaneCoord))
  rw [mfderiv_comp z (hv.mdifferentiableAt (by norm_num)) ((hi z hz).mdifferentiableAt
    (by norm_num)),mfderiv_id] at hd
  have hinj : Function.Injective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) F z) := by
    intro a b hab
    exact (DFunLike.congr_fun hd a).symm.trans ((congrArg
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) H (F z)) hab).trans (DFunLike.congr_fun hd b))
  refine ⟨hinj,?_⟩
  change Function.Surjective (show PlaneCoord →L[ℝ] ℂ from
    mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) F z).toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv.finrank_eq).mp hinj

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

/-! Assembly of the buffered atlas and the exact overlap identities. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core

set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {I : Context} {A : Pointed I} {P : Parameters A} {c : Disks P}
  {r : A.S.P.T → A.S.P.T} {U : Set A.S.P.T} {B : Set (Par P)}

theorem total_chart {f : Domain P → A.S.P.T} {g : A.S.P.T → Domain P}
    (ho : IsOpen B) (h : ∀ p ∈ B, PatchAt P r U f g p) :
    let D := B ×ˢ disk 2
    let F := readLift P f
    IsOpen (F '' D) ∧ LeftInvOn g F D ∧
      ContMDiffOn 𝓘(ℝ,Domain P) 𝓘(ℝ,Emod A) ∞ F D ∧
      ContMDiffOn 𝓘(ℝ,Emod A) 𝓘(ℝ,Domain P) ∞ g (F '' D) := by
  let D := B ×ˢ disk 2
  have hD : IsOpen D := ho.prod Metric.isOpen_ball
  have ht (t) (ht : t ∈ D) : Twins (Domain P) (Emod A) (readLift P f) g t := by
    refine (h t.1 ht.1 t.2 ht.2).1.congr ?_ EventuallyEq.rfl
    filter_upwards [hD.mem_nhds ht] with y hy
    exact readLift_eq (P := P) (h y.1 hy.1 y.2 hy.2).2.2.2.1
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun t h' => (ht t h').1.self_of_nhds.2,
    fun t h' => (ht t h').1.self_of_nhds.1.contMDiffWithinAt,?_⟩
  · rintro _ ⟨t,h',rfl⟩
    exact (ht t h').image (hD.mem_nhds h')
  · rintro _ ⟨t,h',rfl⟩
    exact (ht t h').2.self_of_nhds.1.contMDiffWithinAt

theorem marks_outside (hp : ChartOK P) {K : Set A.S.P.T} {W : Central A → Set I.X}
    (hc : Clearance c K W) (l : Mark A) : marked P 0 l ∈ outside c innerRadius := by
  have h₂ := (radii.2.1.trans (radii.2.2.1.trans (radii.2.2.2.1.trans radii.2.2.2.2))).le
  apply outside_mono h₂
  refine ⟨A.S.P.F.mark_section _ _,fun h => (hc.1 0 hp.2.2.1).2 l ?_⟩
  exact ⟨⟨marked P 0 l,A.S.P.F.mark_section _ _⟩,(middle_iff hp hp.2.2.1).mpr h,rfl⟩

theorem end_band (hn : c.NodeAtlas) {p : Par P} (hu : p ∈ P.Ω)
    (j : Fin P.N) (b : Bool) (y : PlaneCoord) (hy : y 1 ∈ Ioo (-(1:ℝ)/4) 1) :
    disc y ∈ band ∧ c.endPt p j b y = c.pair p j (insertArm b (p.1 j) (disc y)) := by
  constructor
  · change innerRadius ≤ ‖disc y‖ ∧ ‖disc y‖ ≤ outerRadius
    rw [disc_norm]
    exact ⟨Real.exp_le_exp.mpr (by linarith [hy.2]),Real.exp_le_exp.mpr (by linarith [hy.1])⟩
  · have hw : y ∈ wide (p.1 j) := by
      refine ⟨hy.1,or_iff_not_imp_left.mpr (fun h => ?_)⟩
      linarith [hy.2,((hn.2 p hu).2.2 j).1 h]
    exact ((((hn.2 p hu).2.2 j).2.2.2 b).2 y hw).1

/-- Membership of the visible charts and their literal identifications
hold simultaneously on some neighbourhood of zero. -/
theorem atlas_on (hp : ChartOK P) (hn : c.NodeAtlas)
    {K : Set A.S.P.T} {W : Central A → Set I.X} (hc : Clearance c K W)
    (hU : IsOpen U) (hu : outside c innerRadius ⊆ U)
    (he : ∀ j b x, x ∈ segment c j b → r =ᶠ[𝓝 x] resetAxis c j b)
    (hm : ∀ l, ∀ᶠ p in 𝓝 (0 : Par P), r (marked P p l) = marked P 0 l) :
    ∀ᶠ p in 𝓝 (0 : Par P),
      (∀ j b (y : PlaneCoord), y 1 ∈ Ioo (-(1:ℝ)/4) 1 →
        (c.endPt p j b y).val ∈ U ∧ r (c.endPt p j b y).val = (c.endPt 0 j b y).val) ∧
      ∀ l, marked P p l ∈ U ∧ r (marked P p l) = marked P 0 l := by
  have he' : ∀ᶠ p in 𝓝 (0 : Par P), ∀ j b, ∀ z ∈ band,
      let q := (c.pair p j (insertArm b (p.1 j) z)).val
      q ∈ U ∧ r q = onAxis c j b z :=
    eventually_all.mpr fun j => eventually_all.mpr fun b => arm_uniform hp hn hU hu he j b
  have hm' (l : Mark A) : ∀ᶠ p in 𝓝 (0 : Par P),
      marked P p l ∈ U ∧ r (marked P p l) = marked P 0 l := by
    have ht : ContinuousAt (fun p => marked P p l) 0 :=
      (A.S.P.F.mark_continuous l).continuousAt.comp
        (base_twins hp hp.2.2.1).1.self_of_nhds.1.continuousAt
    filter_upwards [ht.preimage_mem_nhds (hU.mem_nhds (hu (marks_outside hp hc l))),hm l]
      with p h₁ h₂
    exact ⟨h₁,h₂⟩
  filter_upwards [he',eventually_all.mpr hm',hp.2.1.mem_nhds hp.2.2.1] with p ht hmt hp'
  refine ⟨fun j b y hy => ?_,hmt⟩
  obtain ⟨hb,heq⟩ := end_band hn hp' j b y hy
  rw [heq,(end_band hn hp.2.2.1 j b y hy).2,
    show insertArm b ((0 : Par P).1 j) (disc y) = axis b (disc y) from insertArm_zero _ _]
  exact ht j b _ hb

theorem same_fibre (_hp : ChartOK P) {p : Par P} (_hu : p ∈ P.Ω)
    (hi : InjOn (fun y => (param P y,r y)) U)
    {x y : (presentation P).C p} (hx : x.val ∈ U) (hy : y.val ∈ U) :
    x = y ↔ r x.val = r y.val := by
  refine ⟨fun h => by rw [h],fun h => Subtype.ext (hi hx hy (Prod.ext ?_ h))⟩
  exact congrArg P.inv ((show A.S.P.F.proj x.val = P.base p from x.property).trans
    (show A.S.P.F.proj y.val = P.base p from y.property).symm)

theorem build_core (hp : ChartOK P) (hn : c.NodeAtlas)
    {K : Set A.S.P.T} {W : Central A → Set I.X} (hc : Clearance c K W)
    (hB : B ⊆ P.Ω) (ho : IsOpen B) (h0 : 0 ∈ B)
    (hi : InjOn (fun y => (param P y,r y)) U)
    {V : Set A.S.P.T} (hv : V ⊆ U)
    (hb : ∀ p ∈ B, ∀ q ∈ c.middle p innerRadius, q.val ∉ V)
    (haux : ∀ p ∈ B,
      (∀ j b (y : PlaneCoord), y 1 ∈ Ioo (-(1:ℝ)/4) 1 →
        (c.endPt p j b y).val ∈ U ∧ r (c.endPt p j b y).val = (c.endPt 0 j b y).val) ∧
      ∀ l, marked P p l ∈ U ∧ r (marked P p l) = marked P 0 l)
    {m : ℕ} (f : Fin m → Domain P → A.S.P.T) (g : Fin m → A.S.P.T → Domain P)
    (hpatch : ∀ p ∈ B, (∀ i, PatchAt P r V (f i) (g i) p) ∧
      ∀ q : (presentation P).C p, q ∉ c.middle p coverRadius →
        ∃ i z, z ∈ disk 1 ∧ f i (p,z) = q.val) :
    (replaceDisks c B (fun p i => lifted P (f i) p) g).CoreAtlas := by
  let d := replaceDisks c B (fun p i => lifted P (f i) p) g
  have he (p) (hu : p ∈ B) (i : Fin m) (z) (hz : z ∈ disk 2) :
      (d.pos p i z).val = f i (p,z) :=
    readLift_eq (P := P) (((hpatch p hu).1 i z hz).2.2.2.1)
  have hV (p) (hu : p ∈ B) (i : Fin m) (z) (hz : z ∈ disk 2) :
      (d.pos p i z).val ∈ V := by
    rw [he p hu i z hz]
    exact ((hpatch p hu).1 i z hz).2.1
  have hR (p) (hu : p ∈ B) (i : Fin m) (z) (hz : z ∈ disk 2) :
      r (d.pos p i z).val = (d.pos 0 i z).val := by
    rw [he p hu i z hz,he 0 h0 i z hz]
    exact ((hpatch p hu).1 i z hz).2.2.2.2
  refine ⟨fun i => total_chart (P := P) ho (fun p hp' => (hpatch p hp').1 i),?_⟩
  intro p hu
  have hu' := hB hu
  refine ⟨compact_core hp hn hu',?_,?_,fun i => smooth_lifted ((hpatch p hu).1 i),?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨i,z,hz,heq⟩ := (hpatch p hu).2 q hq
    exact ⟨i,z,hz,Subtype.ext ((he p hu i z (Metric.ball_subset_ball
      (by norm_num : (1:ℝ) ≤ 2) hz)).trans heq)⟩
  · apply Set.disjoint_left.mpr
    rintro q ⟨i,z,hz,rfl⟩ hq
    exact hb p hu _ hq (hV p hu i z hz)
  · intro i z hz l w hw
    change d.pos p i z = d.pos p l w ↔ d.pos 0 i z = d.pos 0 l w
    rw [same_fibre hp hu' hi (hv (hV p hu i z hz)) (hv (hV p hu l w hw)),
      hR p hu i z hz,hR p hu l w hw]
    exact Subtype.val_injective.eq_iff
  · intro i z hz j b y hy
    obtain ⟨ha,ha'⟩ := (haux p hu).1 j b y hy
    change d.pos p i z = c.endPt p j b y ↔ d.pos 0 i z = c.endPt 0 j b y
    rw [same_fibre hp hu' hi (hv (hV p hu i z hz)) ha,hR p hu i z hz,ha']
    exact Subtype.val_injective.eq_iff
  · intro i z hz l
    obtain ⟨ha,ha'⟩ := (haux p hu).2 l
    change (d.pos p i z).val = marked P p l ↔ (d.pos 0 i z).val = marked P 0 l
    let x : (presentation P).C p := ⟨marked P p l,A.S.P.F.mark_section _ _⟩
    have eq := same_fibre hp hu' hi (x := d.pos p i z) (y := x) (hv (hV p hu i z hz)) ha
    rw [hR p hu i z hz,show r x.val = marked P 0 l from ha'] at eq
    exact (show (d.pos p i z).val = x.val ↔ d.pos p i z = x from
      Subtype.val_injective.eq_iff).trans eq
  · intro l h
    obtain ⟨j,z,⟨he',hx,hy⟩,hz⟩ := h
    have h12 : (1:ℝ) < 2 := by norm_num
    exact (hc.1 p hu').2 l ⟨_,⟨j,z,⟨he',hx.trans h12,hy.trans h12⟩,rfl⟩,congrArg Subtype.val hz⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
end

/-! Pardon B.1.7–9 and B.2.1–6. Relative compact core of the given family. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core.Basic

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem proved : CoreProblem := by
  intro I A _ V O B hw P c W hp hn hc
  obtain ⟨r,hr,hZ,he,hm⟩ := relative_reset hp hn hc
  obtain ⟨U,hU,hu,hi⟩ := uniform_inj hp hn hr hZ
  obtain ⟨L,hL,hl,hb⟩ := buffer hp hn
  have haux := atlas_on hp hn hc hU hu he hm
  have hsub : outside c coverRadius ⊆ U ∩ L :=
    subset_inter ((outside_mono radii.2.1.le).trans hu) hl
  obtain ⟨m,f,g,hpatch⟩ := finite_patches hp hn hr hZ (hU.inter hL) hsub
  obtain ⟨S,hs,hs',ho,h0,hv⟩ := shrink hp hw.1 hw.2.1
    (eventually_iff.mp (hb.and (haux.and hpatch)))
  let d := replaceDisks c S (fun p i => lifted P (f i) p) g
  have hret : Retains c S d := ⟨hs',ho,h0,rfl,rfl,rfl,rfl⟩
  refine ⟨S,d,conclude hw hp hn hc hret hv ?_⟩
  exact build_core hp hn hc hs' ho h0 hi (V := U ∩ L) inter_subset_left
    (fun _ h q hq e => (hs h).1 q hq e.2) (fun _ h => (hs h).2.1)
    f g (fun _ h => (hs h).2.2)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core.Basic
end
