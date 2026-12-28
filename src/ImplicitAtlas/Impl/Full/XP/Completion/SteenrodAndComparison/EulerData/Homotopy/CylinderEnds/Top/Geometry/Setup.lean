import ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.Coords
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Local

/-!
# Slice solver facts and the data at an end of the cylinder
-/

open CategoryTheory TopologicalSpace Opposite Bundle Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.SA
open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.PointHomology
open scoped Manifold ContDiff TensorProduct
noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry

/-! ### Facts about the slice solver -/

section Model

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  {I : Finset ι} {b₀ : B} {t₀ : Set.Icc (0:ℝ) 1}
  {e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B)}

theorem continuousOn_endPoint :
    ContinuousOn (endPoint φ I b₀ t₀) {z | z.1.1 ∈ (chartAt (VFC.Rn n) b₀).target} :=
  (((chartAt (VFC.Rn n) b₀).continuousOn_symm.comp (continuous_fst.comp continuous_fst).continuousOn
      (fun _ h => h)).prod ((continuous_endTau t₀).comp continuous_snd).continuousOn).prod
    (continuous_snd.comp continuous_fst).continuousOn

theorem continuousOn_endCoords :
    ContinuousOn (endCoords φ I b₀ t₀)
      {P | P.1.1 ∈ (chartAt (VFC.Rn n) b₀).source} :=
  (((chartAt (VFC.Rn n) b₀).continuousOn.comp (continuous_fst.comp continuous_fst).continuousOn
      (fun _ h => h)).prod continuous_snd.continuousOn).prod
    ((continuous_endSig t₀).comp (continuous_snd.comp continuous_fst)).continuousOn

variable (𝔐 : EndModel S φ I b₀ t₀ e₀)

theorem psi_sol (v : VFC.Rn r) (p : (VFC.Rn n × Obs (famDim φ) I) × ℝ) (hv : ‖v‖ < 𝔐.a)
    (hp : dist p (endBase φ I b₀) < 𝔐.b) (h0 : 0 ≤ p.2)
    (heq : endEq S φ I b₀ t₀ e₀ p = v) : 𝔐.Ψ v p = p.1 := by
  have h1 : dist p.1 (endBase φ I b₀).1 < 𝔐.b := lt_of_le_of_lt (le_max_left _ _) hp
  have hN : p.1 + 𝔐.N 0 = p.1 := by rw [map_zero, add_zero]
  have := 𝔐.unique v p 0 hv hp (by rw [hN]; exact h1) h0 (by rw [hN]; exact heq)
  rwa [hN] at this

theorem psi_psi (v v' : VFC.Rn r) (p : (VFC.Rn n × Obs (famDim φ) I) × ℝ) (hv : ‖v‖ < 𝔐.a)
    (hv' : ‖v'‖ < 𝔐.a) (hp : dist p (endBase φ I b₀) < 𝔐.a) (h0 : 0 ≤ p.2)
    (hq : dist (𝔐.Ψ v p, p.2) (endBase φ I b₀) < 𝔐.a) :
    𝔐.Ψ v' (𝔐.Ψ v p, p.2) = 𝔐.Ψ v' p := by
  obtain ⟨ν₁, h1⟩ := 𝔐.range v p hv hp
  obtain ⟨ν₂, h2⟩ := 𝔐.range v' p hv' hp
  have hN : 𝔐.Ψ v p + 𝔐.N (ν₂ - ν₁) = 𝔐.Ψ v' p := by
    rw [h1, h2, map_sub]
    abel
  have h3 : dist (𝔐.Ψ v' p) (endBase φ I b₀).1 < 𝔐.b :=
    lt_of_le_of_lt (le_max_left _ _) (𝔐.maps v' p hv' hp)
  have := 𝔐.unique v' (𝔐.Ψ v p, p.2) (ν₂ - ν₁) hv' (hq.trans_le 𝔐.hab)
    (by show dist (𝔐.Ψ v p + 𝔐.N (ν₂ - ν₁)) (endBase φ I b₀).1 < 𝔐.b
        rw [hN]; exact h3) h0
    (by show endEq S φ I b₀ t₀ e₀ (𝔐.Ψ v p + 𝔐.N (ν₂ - ν₁), p.2) = v'
        rw [hN]; exact 𝔐.solve v' p hv' hp h0)
  exact this.trans hN

theorem exists_delta (heq : endEq S φ I b₀ t₀ e₀ (endBase φ I b₀) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 𝔐.a/2 ∧ ∀ (v : VFC.Rn r) (p : (VFC.Rn n × Obs (famDim φ) I) × ℝ),
      ‖v‖ < δ → dist p (endBase φ I b₀) < δ →
        dist (𝔐.Ψ v p, p.2) (endBase φ I b₀) < 𝔐.a/2 := by
  have h0 : 𝔐.Ψ 0 (endBase φ I b₀) = (endBase φ I b₀).1 :=
    psi_sol S φ 𝔐 0 _ (by rw [norm_zero]; exact 𝔐.ha)
      (by rw [dist_self]; exact 𝔐.ha.trans_le 𝔐.hab) (le_refl (0:ℝ)) heq
  let F : VFC.Rn r × ((VFC.Rn n × Obs (famDim φ) I) × ℝ) → (VFC.Rn n × Obs (famDim φ) I) × ℝ :=
    fun q => (𝔐.Ψ q.1 q.2, q.2.2)
  have hF : ContinuousOn F (Metric.ball 0 𝔐.a ×ˢ Metric.ball (endBase φ I b₀) 𝔐.a) :=
    𝔐.cont.prod ((continuous_snd.comp continuous_snd).continuousOn)
  have hFa : ContinuousAt F (0, endBase φ I b₀) :=
    hF.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self 𝔐.ha, Metric.mem_ball_self 𝔐.ha⟩)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hFa (𝔐.a/2) (half_pos 𝔐.ha)
  refine ⟨min δ (𝔐.a/2), lt_min hδ (half_pos 𝔐.ha), min_le_right _ _, fun v p hv hp => ?_⟩
  have h1 : dist ((v, p) : VFC.Rn r × ((VFC.Rn n × Obs (famDim φ) I) × ℝ))
      (0, endBase φ I b₀) < δ := by
    refine max_lt ?_ (hp.trans_le (min_le_left _ _))
    show dist v 0 < δ
    rw [dist_zero_right]
    exact hv.trans_le (min_le_left _ _)
  have h2 := h h1
  have h3 : F (0, endBase φ I b₀) = endBase φ I b₀ := by
    show (𝔐.Ψ 0 (endBase φ I b₀), (endBase φ I b₀).2) = endBase φ I b₀
    rw [h0]
  rw [h3] at h2
  exact h2

theorem psi_back (p : (VFC.Rn n × Obs (famDim φ) I) × ℝ) (hp : dist p (endBase φ I b₀) < 𝔐.a)
    (h1 : dist (p.1, (0:ℝ)) (endBase φ I b₀) < 𝔐.b) (heq : endEq S φ I b₀ t₀ e₀ (p.1, 0) = 0)
    (h2 : dist (𝔐.Ψ 0 p, p.2) (endBase φ I b₀) < 𝔐.b) : 𝔐.Ψ 0 (𝔐.Ψ 0 p, 0) = p.1 := by
  have hz : ‖(0 : VFC.Rn r)‖ < 𝔐.a := by rw [norm_zero]; exact 𝔐.ha
  obtain ⟨ν, hν⟩ := 𝔐.range 0 p hz hp
  have e1 : 𝔐.Ψ 0 p + 𝔐.N (-ν) = p.1 := by
    rw [hν, map_neg, add_neg_cancel_right]
  have hb1 : dist (𝔐.Ψ 0 p, (0:ℝ)) (endBase φ I b₀) < 𝔐.b := by
    refine max_lt (lt_of_le_of_lt (le_max_left _ _) h2) ?_
    show dist (0:ℝ) 0 < 𝔐.b
    rw [dist_self]
    exact 𝔐.ha.trans_le 𝔐.hab
  have hb2 : dist (𝔐.Ψ 0 p + 𝔐.N (-ν)) (endBase φ I b₀).1 < 𝔐.b := by
    rw [e1]
    exact lt_of_le_of_lt (le_max_left _ _) h1
  have he : endEq S φ I b₀ t₀ e₀ (𝔐.Ψ 0 p + 𝔐.N (-ν), 0) = 0 := by
    rw [e1]
    exact heq
  exact (𝔐.unique 0 (𝔐.Ψ 0 p, 0) (-ν) hz hb1 hb2 (le_refl (0:ℝ)) he).trans e1

end Model

/-! ### The cylinder atlas -/

section Cylinder

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid
    ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
  (I : Finset ι)

theorem continuous_cylPoint : Continuous (cylPoint S φ hv I) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem cylPoint_injective : Function.Injective (cylPoint S φ hv I) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem cylPoint_eq_zero (z : (boundaryAtlas S φ hv).Regular I) :
    famEq S φ I (cylPoint S φ hv I z).1 (cylPoint S φ hv I z).2 = 0 :=
  (show ↥(famSpace S φ I) from z.val).property.2

theorem continuous_of_cylPoint {T : Type} [TopologicalSpace T]
    (f : T → (boundaryAtlas S φ hv).Regular I)
    (h : Continuous (fun x => cylPoint S φ hv I (f x))) : Continuous f :=
  Continuous.subtype_mk
    (Continuous.subtype_mk h fun x => (show ↥(famSpace S φ I) from (f x).val).property)
    fun x => (f x).property

theorem mem_bd_iff (z : (boundaryAtlas S φ hv).Regular I) :
    z.val ∈ (boundaryAtlas S φ hv).charts.bd I ↔
      (cylPoint S φ hv I z).1.2.val = 0 ∨ (cylPoint S φ hv I z).1.2.val = 1 :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.LProj.mem_boundary
    (cylPoint S φ hv I z).1

theorem foot_point (x : ↥(famZeros S)) (y : (boundaryAtlas S φ hv).Regular I)
    (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x)) :
    cylPoint S φ hv I y = (x.val, 0) := by
  obtain ⟨h, hz, hf⟩ := p
  refine Prod.ext ?_ ?_
  · exact congrArg (fun q : ↥(famSpace S φ ∅) => q.val.1) hf
  · funext a
    exact hz a (Finset.not_mem_empty _)

theorem mk_foot (x : ↥(famZeros S)) (z : (boundaryAtlas S φ hv).Regular I)
    (h : cylPoint S φ hv I z = (x.val, 0)) :
    GA.Foot (boundaryAtlas S φ hv).transitions ∅ I z.val ((boundaryAtlas S φ hv).base x) := by
  refine ⟨Finset.empty_subset I, fun a _ => ?_, ?_⟩
  · show (cylPoint S φ hv I z).2 a = 0
    rw [h]
    rfl
  · refine Subtype.ext (Prod.ext ?_ (funext fun a => absurd a.2 (Finset.not_mem_empty _)))
    show (cylPoint S φ hv I z).1 = x.val
    exact congrArg Prod.fst h

variable {b₀ : B} {t₀ : Set.Icc (0:ℝ) 1}
  {e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B)}
  [MemTrivializationAtlas e₀] (𝔐 : EndModel S φ I b₀ t₀ e₀)

theorem model_mem (q : (VFC.Rn n × Obs (famDim φ) I) × ℝ) (hq : dist q (endBase φ I b₀) < 𝔐.b)
    (he : endEq S φ I b₀ t₀ e₀ q = 0) : endPoint φ I b₀ t₀ q ∈ famSpace S φ I :=
  ⟨(𝔐.good q hq).2.2.1, (endEq_zero_iff S φ I b₀ t₀ e₀ q (𝔐.good q hq).2.1).1 he⟩

/-- The regular point with coordinates `q`, for a solution `q` of the equation. -/
def mkReg (q : (VFC.Rn n × Obs (famDim φ) I) × ℝ) (hq : dist q (endBase φ I b₀) < 𝔐.b)
    (h0 : 0 ≤ q.2) (he : endEq S φ I b₀ t₀ e₀ q = 0) : (boundaryAtlas S φ hv).Regular I :=
  ⟨⟨endPoint φ I b₀ t₀ q, model_mem S φ I 𝔐 q hq he⟩,
    (𝔐.good q hq).2.2.2 h0 (model_mem S φ I 𝔐 q hq he)⟩

theorem cylPoint_mkReg (q : (VFC.Rn n × Obs (famDim φ) I) × ℝ)
    (hq : dist q (endBase φ I b₀) < 𝔐.b) (h0 : 0 ≤ q.2) (he : endEq S φ I b₀ t₀ e₀ q = 0) :
    cylPoint S φ hv I (mkReg S φ hv I 𝔐 q hq h0 he) = endPoint φ I b₀ t₀ q := rfl

theorem coords_solves (ht₀ : t₀.val = 0 ∨ t₀.val = 1) (z : (boundaryAtlas S φ hv).Regular I)
    (hs : (cylPoint S φ hv I z).1.1 ∈ (chartAt (VFC.Rn n) b₀).source)
    (hd : dist (endCoords φ I b₀ t₀ (cylPoint S φ hv I z)) (endBase φ I b₀) < 𝔐.b) :
    endEq S φ I b₀ t₀ e₀ (endCoords φ I b₀ t₀ (cylPoint S φ hv I z)) = 0 := by
  refine (endEq_zero_iff S φ I b₀ t₀ e₀ _ (𝔐.good _ hd).2.1).2 ?_
  rw [endPoint_endCoords φ I b₀ ht₀ _ hs]
  exact cylPoint_eq_zero S φ hv I z

end Cylinder

/-! ### The data at an end -/

section Data

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (I : Finset ι) (x : ↥(famZeros S)) (t₀ : Set.Icc (0:ℝ) 1)
  (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
  [MemTrivializationAtlas e₀]

/-- A slice solver at the end point `(x, t₀)` with a radius on which it is stable. -/
structure EndData where
  ht₀ : t₀.val = 0 ∨ t₀.val = 1
  hx : x.val.1 ∈ e₀.baseSet
  s₀ : VFC.Sec n r E
  hcol : ∀ (b : B) (z : ℝ), 0 ≤ z → z ≤ 1/4 → S (b, endTau t₀ z) = s₀ b
  h00 : s₀ x.val.1 = 0
  𝔐 : EndModel S φ I x.val.1 t₀ e₀
  δ : ℝ
  hδ : 0 < δ
  hδa : δ ≤ 𝔐.a / 2
  hΨ : ∀ (v : VFC.Rn r) (p : (VFC.Rn n × Obs (famDim φ) I) × ℝ), ‖v‖ < δ →
    dist p (endBase φ I x.val.1) < δ → dist (𝔐.Ψ v p, p.2) (endBase φ I x.val.1) < 𝔐.a / 2

variable {S φ I x t₀ e₀} (d : EndData S φ I x t₀ e₀)

theorem EndData.hδlt : d.δ < d.𝔐.a := by linarith [d.𝔐.ha, d.hδa]

theorem EndData.hδb : d.δ < d.𝔐.b := d.hδlt.trans_le d.𝔐.hab

theorem EndData.hδ8 : d.δ ≤ 1/8 := by
  have ha4 : d.𝔐.a ≤ 1/4 := d.𝔐.hab.trans d.𝔐.hb
  linarith [d.hδa]

theorem EndData.hn0 : ‖(0 : VFC.Rn r)‖ < d.𝔐.a := by rw [norm_zero]; exact d.𝔐.ha

theorem EndData.hn0δ : ‖(0 : VFC.Rn r)‖ < d.δ := by rw [norm_zero]; exact d.hδ

theorem EndData.hτs (s : unitInterval) : 0 ≤ d.δ/2 * (s:ℝ) ∧ d.δ/2 * (s:ℝ) ≤ d.δ/2 :=
  ⟨mul_nonneg (half_pos d.hδ).le s.2.1, mul_le_of_le_one_right (half_pos d.hδ).le s.2.2⟩

include d in
theorem EndData.hz₀ : endEq S φ I x.val.1 t₀ e₀ (endBase φ I x.val.1) = 0 :=
  endEq_collar S φ I x.val.1 t₀ e₀ d.hx d.s₀ d.hcol d.h00 0 le_rfl (by norm_num)

end Data

/-! ### The end point and the existence of the data -/

section Exists

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid
    ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))

theorem end_point_eq (I : Finset ι) (x : ↥(famZeros S)) (t₀ : Set.Icc (0:ℝ) 1) (hx0 : x.val.2 = t₀)
    (y : (boundaryAtlas S φ hv).Regular I)
    (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x)) :
    cylPoint S φ hv I y = ((x.val.1, t₀), 0) :=
  (foot_point S φ hv I x y p).trans (Prod.ext (Prod.ext rfl hx0) rfl)

theorem end_data (I : Finset ι) (x : ↥(famZeros S)) (t₀ : Set.Icc (0:ℝ) 1) (hx0 : x.val.2 = t₀)
    (y : (boundaryAtlas S φ hv).Regular I)
    (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x))
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hx : x.val.1 ∈ e₀.baseSet)
    (ht₀ : t₀.val = 0 ∨ t₀.val = 1) (s₀ : VFC.Sec n r E)
    (hcol : ∀ (b : B) (z : ℝ), 0 ≤ z → z ≤ 1/4 → S (b, endTau t₀ z) = s₀ b) :
    Nonempty (EndData S φ I x t₀ e₀) := by
  have hxb : x.val = (x.val.1, t₀) := Prod.ext rfl hx0
  have hpt := end_point_eq S φ hv I x t₀ hx0 y p
  have h00 : s₀ x.val.1 = 0 := by
    have e1 : ((x.val.1, endTau t₀ 0) : B × Set.Icc (0:ℝ) 1) = x.val := by
      rw [endTau_zero]; exact hxb.symm
    have h1 : ∀ q : B × Set.Icc (0:ℝ) 1, q = x.val → S q = 0 := fun q hq => by
      subst hq; exact x.property
    exact (hcol x.val.1 0 le_rfl (by norm_num)).symm.trans (h1 _ e1)
  have hpm : (((x.val.1, t₀), 0) : (B × Set.Icc (0:ℝ) 1) × Obs (famDim φ) I) ∈
      famSpace S φ I := by
    rw [← hpt]
    exact (show ↥(famSpace S φ I) from y.val).property
  have hreg : (⟨_, hpm⟩ : ↥(famSpace S φ I)) ∈ famRegular S φ I := by
    have e1 : (show ↥(famSpace S φ I) from y.val) = ⟨_, hpm⟩ := Subtype.ext hpt
    rw [← e1]
    exact y.property
  obtain ⟨𝔐⟩ := exists_endModel S φ I x.val.1 t₀ ht₀ s₀ hcol h00 hpm.1 hpm hreg
    ((boundaryAtlas S φ hv).reg_open I) e₀ hx
  have hz₀ : endEq S φ I x.val.1 t₀ e₀ (endBase φ I x.val.1) = 0 :=
    endEq_collar S φ I x.val.1 t₀ e₀ hx s₀ hcol h00 0 le_rfl (by norm_num)
  obtain ⟨δ, hδ, hδa, hΨ⟩ := exists_delta S φ 𝔐 hz₀
  exact ⟨{ ht₀ := ht₀, hx := hx, s₀ := s₀, hcol := hcol, h00 := h00, 𝔐 := 𝔐, δ := δ, hδ := hδ,
           hδa := hδa, hΨ := hΨ }⟩

end Exists

/-! ### The germ through the fibre identification -/

section Germ

variable (R : Type) [CommRing R]
  {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))

theorem end_germ (O : GA.OrientationSystem ↥(famZeros S) R) (θ : CylFibreComparison R S O)
    (hStalk : IsCylStalkComparison R S O θ) (x : ↥(famZeros S)) (t : O.fiber x) :
    ∃ (W : Opens B) (hbW : x.val.1 ∈ W) (a : O.openModule.obj (preOpen (cylZeroBase S) W)),
      HA.openGerm O.openModule (preOpen (cylZeroBase S) W) x hbW a = t ∧
      ∀ (τ : Set.Icc (0:ℝ) 1) (h : S (x.val.1, τ) = 0),
        θ ⟨(x.val.1, τ), h⟩ (HA.openGerm O.openModule (preOpen (cylZeroBase S) W)
          ⟨(x.val.1, τ), h⟩ hbW a) = θ x t := by
  obtain ⟨W₀, hb₀W, β₀, hβ₀⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.exists_homFamily R r n
      x.val.1 (θ x t)
  obtain ⟨W, _, hbW, a, hst⟩ := hStalk W₀ β₀ x hb₀W
  refine ⟨W, hbW, a, ?_, fun τ h => ?_⟩
  · apply (θ x).injective
    rw [hst x hbW]
    exact hβ₀
  · exact (hst ⟨(x.val.1, τ), h⟩ hbW).trans hβ₀

end Germ

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
