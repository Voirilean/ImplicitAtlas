import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.Frame

/-! Averaging tangent frames and taking the complex-linear part. -/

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

theorem operatorAt {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {K : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N]
    {A : N → V →L[ℝ] V} {p : N} (h : ∀ v : V, ContMDiffAt K 𝕀 ∞ (fun z => A z v) p) :
    ContMDiffAt K 𝕃 ∞ A p := by
  classical
  let B := Module.finBasis ℝ V
  let ι := Fin (Module.finrank ℝ V)
  let L (i : ι) : V →L[ℝ] ℝ := (B.coord i).toContinuousLinearMap
  let M (i : ι) : V →ₗ[ℝ] (V →L[ℝ] V) :=
    { toFun := fun w => (L i).smulRight w
      map_add' := by
        intro w v
        ext z
        simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,smul_add]
      map_smul' := by
        intro r w
        ext z
        simp only [RingHom.id_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply]
        exact smul_comm _ _ _ }
  have he : A = fun z => ∑ i : ι, M i (A z (B i)) := by
    funext z
    ext v
    rw [ContinuousLinearMap.sum_apply]
    change A z v = ∑ i : ι, B.repr v i • A z (B i)
    simpa only [map_sum,map_smul] using (congrArg (A z) (B.sum_repr v)).symm
  rw [he]
  refine ContMDiffAt.sum fun i _ => ?_
  exact ContDiffAt.comp_contMDiffAt (M i).toContinuousLinearMap.contDiff.contDiffAt (h (B i))

def reprOp (b : X) (A : X → X → V →L[ℝ] V) (q : X × X) : V →L[ℝ] V :=
  (front b q.2).comp ((A q.1 q.2).comp (back b q.1))

lemma changeAt {b c x : X} (hb : x ∈ (chartAt V b).source) (hc : x ∈ (chartAt V c).source) :
    ContMDiffAt 𝕀 𝕃 ∞ (fun y : X => (front (V := V) b y).comp (back c y)) x := by
  apply operatorAt
  intro v
  have hs : ContMDiffAt 𝕀 𝕋 ∞ (fun y : X => (⟨y,back (V := V) c y v⟩ : TX)) x :=
    (backAt (z := (x,v)) hc).comp x (contMDiffAt_id.prod_mk contMDiffAt_const)
  exact (frontAt (z := ⟨x,back (V := V) c x v⟩) hb).comp x hs

variable (J : X → V →L[ℝ] V)

lemma jAt (hJ : ContMDiff 𝕋 𝕋 ∞ (fun t : TX => (⟨t.1,J t.1 t.2⟩ : TX)))
    {b x : X} (hb : x ∈ (chartAt V b).source) :
    ContMDiffAt 𝕀 𝕃 ∞ (fun y : X => (front b y).comp ((J y).comp (back b y))) x := by
  apply operatorAt
  intro v
  have hs : ContMDiffAt 𝕀 𝕋 ∞ (fun y : X => (⟨y,back (V := V) b y v⟩ : TX)) x :=
    (backAt (z := (x,v)) hb).comp x (contMDiffAt_id.prod_mk contMDiffAt_const)
  have h' := (hJ _).comp x hs
  exact (frontAt (z := ⟨x,J x (back b x v)⟩) hb).comp x h'

variable {ι : Type} [Fintype ι] (c : ι → X) (ρ : ι → X → ℝ)

/-- Average the maps from a common tangent frame using weights at the first point. -/
def raw (x y : X) : V →L[ℝ] V :=
  ∑ i, ρ i x • (back (V := V) (c i) y).comp (front (c i) x)

/-- Twice the complex-linear part, so the value on the diagonal is twice the identity. -/
def average (x y : X) : V →L[ℝ] V :=
  raw c ρ x y - (J y).comp ((raw c ρ x y).comp (J x))

omit [FiniteDimensional ℝ V] in
lemma average_self (sq : ∀ x v, J x (J x v) = -v)
    (hsub : ∀ i, tsupport (ρ i) ⊆ (chartAt V (c i)).source)
    (hsum : ∀ x, ∑ i, ρ i x = 1) (x : X) (v : V) :
    average J c ρ x x v = v + v := by
  have hr (w : V) : raw c ρ x x w = w := by
    unfold raw
    rw [ContinuousLinearMap.sum_apply]
    calc
      _ = ∑ i, ρ i x • w := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : ρ i x = 0
        · simp only [hi,zero_smul,ContinuousLinearMap.zero_apply]
        · simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
            back_front (hsub i (subset_tsupport _ hi))]
      _ = _ := by rw [← Finset.sum_smul, hsum,one_smul]
  simp only [average,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,hr,sq,sub_neg_eq_add]

omit [FiniteDimensional ℝ V] in
lemma average_comm (sq : ∀ x v, J x (J x v) = -v) (x y : X) (v : V) :
    average J c ρ x y (J x v) = J y (average J c ρ x y v) := by
  simp only [average,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,sq,map_neg,
    map_sub,sub_neg_eq_add,add_comm]

lemma rawNear (hr : ∀ i, ContMDiff 𝕀 𝓘(ℝ) ∞ (ρ i))
    (hsub : ∀ i, tsupport (ρ i) ⊆ (chartAt V (c i)).source) (b : X) :
    Near 𝔻 𝕃 (reprOp b (raw (V := V) c ρ)) (b,b) := by
  let B := (chartAt V b).source
  have hb : (b,b) ∈ B ×ˢ B := ⟨mem_chart_source V b,mem_chart_source V b⟩
  have hi : ∀ᶠ q : X × X in 𝓝 (b,b), ∀ i,
      q.1 ∉ tsupport (ρ i) ∨
        (q.1 ∈ (chartAt V (c i)).source ∧ q.2 ∈ (chartAt V (c i)).source) := by
    rw [eventually_all]
    intro i
    by_cases h : b ∈ tsupport (ρ i)
    · have ho := (chartAt V (c i)).open_source
      filter_upwards [(ho.prod ho).mem_nhds (show (b,b) ∈ _ ×ˢ _ from
        ⟨hsub i h,hsub i h⟩)] with q hq using Or.inr hq
    · filter_upwards [(continuousAt_fst (p := (b,b))).preimage_mem_nhds
        ((isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds h)] with q hq using Or.inl hq
  let A := fun i (q : X × X) => ρ i q.1 •
    ((front (V := V) b q.2).comp (back (c i) q.2)).comp
      ((front (c i) q.1).comp (back b q.1))
  have he : reprOp b (raw (V := V) c ρ) = fun q : X × X => ∑ i, A i q := by
    funext q
    ext v
    simp only [reprOp,raw,A,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,map_sum,map_smul]
  rw [he]
  have ho := (chartAt V b).open_source
  filter_upwards [hi,(ho.prod ho).mem_nhds hb] with q hq hqb
  refine ContMDiffAt.sum fun i _ => ?_
  rcases hq i with h | ⟨hx,hy⟩
  · apply (contMDiffAt_const (c := (0:V →L[ℝ] V))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := q)).preimage_mem_nhds
      ((isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds h)] with p hp
    simp only [A,image_eq_zero_of_nmem_tsupport (show p.1 ∉ tsupport (ρ i) from hp),zero_smul]
  · exact ((hr i q.1).comp q contMDiffAt_fst).smul
      (((changeAt hqb.2 hy).comp q contMDiffAt_snd).clm_comp
        ((changeAt hx hqb.1).comp q contMDiffAt_fst))

lemma averageNear (hJ : ContMDiff 𝕋 𝕋 ∞ (fun t : TX => (⟨t.1,J t.1 t.2⟩ : TX)))
    (hr : ∀ i, ContMDiff 𝕀 𝓘(ℝ) ∞ (ρ i))
    (hsub : ∀ i, tsupport (ρ i) ⊆ (chartAt V (c i)).source) (b : X) :
    Near 𝔻 𝕃 (reprOp b (average J c ρ)) (b,b) := by
  let j := fun x => (front b x).comp ((J x).comp (back b x))
  let a := reprOp b (raw (V := V) c ρ)
  let f := fun q : X × X => a q - (j q.2).comp ((a q).comp (j q.1))
  have ho := (chartAt V b).open_source
  have hs := (ho.prod ho).mem_nhds (show (b,b) ∈ (chartAt V b).source ×ˢ (chartAt V b).source
    from ⟨mem_chart_source V b,mem_chart_source V b⟩)
  have hf : Near 𝔻 𝕃 f (b,b) := by
    filter_upwards [hs,rawNear c ρ hr hsub b] with q hq ha
    exact ha.sub (((jAt J hJ hq.2).comp q contMDiffAt_snd).clm_comp
      (ha.clm_comp ((jAt J hJ hq.1).comp q contMDiffAt_fst)))
  apply hf.congr
  filter_upwards [hs] with q hq
  ext v
  simp only [reprOp,average,f,a,j,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply,map_sub,back_front hq.1,back_front hq.2]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube
