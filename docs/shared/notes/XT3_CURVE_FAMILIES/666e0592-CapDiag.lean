import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverEnd
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverChart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverEmbedded
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCylinder

-- file: CoverCap
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open Metric

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [T2Space M] [T2Space X] [CompactSpace M]
  {p : M → X} {q : ℂ → X} {u : ℂ → M} {b : ℝ} {e : ℕ}

def cap (e : ℕ) (b : ℝ) := (fun z : ℂ => z ^ e) ⁻¹' ball 0 b

theorem cap_open : IsOpen (cap e b) := isOpen_ball.preimage (continuous_id.pow e)

theorem cap_zero (he : 0 < e) (hb : 0 < b) : (0 : ℂ) ∈ cap e b := by
  simp only [cap,mem_preimage,zero_pow he.ne']
  exact mem_ball_self hb

theorem cap_punctured {z : ℂ} :
    z ∈ rootDomain e (ringDomain 0 b) ↔ z ∈ cap e b ∧ z ≠ 0 := by
  exact ⟨fun h => ⟨mem_ball_zero_iff.mpr h.2.2,h.1⟩,
    fun h => ⟨h.2,norm_pos_iff.mpr (pow_ne_zero e h.2),mem_ball_zero_iff.mp h.1⟩⟩

theorem cap_extension (he : 0 < e) (hb : 0 < b)
    (hp : Continuous p) (hf : (p ⁻¹' {q 0}).Finite)
    (hc : ContinuousAt q 0) (hi : InjOn q (ball 0 b))
    (hu : ContinuousOn u (rootDomain e (ringDomain 0 b)))
    (hj : InjOn u (rootDomain e (ringDomain 0 b)))
    (hm : ∀ z ∈ rootDomain e (ringDomain 0 b), p (u z) = q (z ^ e)) :
    ∃ v : ℂ → M, EqOn v u (rootDomain e (ringDomain 0 b)) ∧
      ContinuousOn v (cap e b) ∧ InjOn v (cap e b) ∧
      ∀ z ∈ cap e b, p (v z) = q (z ^ e) := by
  have h0 := cap_zero he hb
  have hD : rootDomain e (ringDomain 0 b) ∈ 𝓝[≠] (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (cap_open.mem_nhds h0)] with z hz hz'
    exact cap_punctured.mpr ⟨hz',hz⟩
  have henv : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt u z := by
    filter_upwards [hD] with z hz
    exact hu.continuousAt ((rootDomain_open (ringDomain_open _ _)).mem_nhds hz)
  have ht : Tendsto (p ∘ u) (𝓝[≠] (0 : ℂ)) (𝓝 (q 0)) := by
    have hpow : Tendsto (fun z : ℂ => z ^ e) (𝓝[≠] 0) (𝓝 0) := by
      have h := ((continuous_id (X := ℂ)).pow e).tendsto 0
      simpa [zero_pow he.ne'] using h.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    apply (hc.tendsto.comp hpow).congr'
    filter_upwards [hD] with z hz
    exact (hm z hz).symm
  obtain ⟨x,hx,hx'⟩ := end_limit hp hf ht henv
  let v : ℂ → M := fun z => if z = 0 then x else u z
  have hv : EqOn v u (rootDomain e (ringDomain 0 b)) := fun z hz => if_neg hz.1
  have hproj : ∀ z ∈ cap e b, p (v z) = q (z ^ e) := by
    intro z hz
    by_cases h : z = 0
    · subst z
      simp [v,zero_pow he.ne',hx]
    have h' := cap_punctured.mpr ⟨hz,h⟩
    rw [hv h',hm z h']
  refine ⟨v,hv,?_,?_,hproj⟩
  · intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases h : z = 0
    · subst z
      intro V hV
      have hV' : V ∈ 𝓝 x := by simpa [v] using hV
      have hm := eventually_nhdsWithin_iff.mp (show ∀ᶠ w in 𝓝[≠] (0 : ℂ), u w ∈ V from hx' hV')
      change v ⁻¹' V ∈ 𝓝 (0 : ℂ)
      filter_upwards [hm] with w hw
      by_cases hw' : w = 0
      · subst w
        exact (show v 0 ∈ V from mem_of_mem_nhds hV)
      exact (show v w ∈ V by simpa [v,hw'] using hw hw')
    have h' := cap_punctured.mpr ⟨hz,h⟩
    have hnh := (rootDomain_open (ringDomain_open _ _)).mem_nhds h'
    exact (hu.continuousAt hnh).congr (by filter_upwards [hnh] with w hw;exact (hv hw).symm)
  intro z hz w hw h
  have heq := hi (show z^e ∈ ball 0 b from hz) (show w^e ∈ ball 0 b from hw)
    ((hproj z hz).symm.trans ((congrArg p h).trans (hproj w hw)))
  by_cases h0z : z = 0
  · subst z
    rw [zero_pow he.ne'] at heq
    exact (Classical.byContradiction fun hne => pow_ne_zero e hne heq.symm : w = 0).symm
  have h0w : w ≠ 0 := by
    intro hw'
    rw [hw',zero_pow he.ne'] at heq
    exact pow_ne_zero e h0z heq
  have hz' := cap_punctured.mpr ⟨hz,h0z⟩
  have hw' := cap_punctured.mpr ⟨hw,h0w⟩
  exact hj hz' hw' ((hv hz').symm.trans (h.trans (hv hw')))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverCapDense
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open Metric
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]

theorem near_away {D : Set M} (hd : D.Finite) {U : Set M} {a : M} (hu : U ∈ 𝓝 a) :
    ∃ y ∈ U, y ∉ D := by
  let e := chartAt ℂ a
  have he : a ∈ e.source := mem_chart_source ℂ a
  have hD : (D \ {a})ᶜ ∈ 𝓝 a :=
    (hd.diff (t := {a})).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  have ht := e.map_source he
  have h : e.symm ⁻¹' (U ∩ (D \ {a})ᶜ) ∈ 𝓝 (e a) :=
    (e.continuousAt_symm ht).preimage_mem_nhds (by rw [e.left_inv he];exact inter_mem hu hD)
  obtain ⟨z,⟨⟨hu',hd'⟩,hz⟩,hne⟩ := Filter.nonempty_of_mem
    (show (e.symm ⁻¹' (U ∩ (D \ {a})ᶜ) ∩ e.target ∩ {e a}ᶜ) ∈ 𝓝[≠] (e a) from
      inter_mem (nhdsWithin_le_nhds (inter_mem h (e.open_target.mem_nhds ht))) self_mem_nhdsWithin)
  refine ⟨e.symm z,hu',fun hy => hd' ⟨hy,fun h => hne ?_⟩⟩
  exact (e.right_inv hz).symm.trans (congrArg e (show e.symm z = a from h))

theorem cap_dense_disjoint {X : Type*} {p : M → X} {x : X}
    (hf : (p ⁻¹' {x}).Finite) {U V : Set M} (hu : IsOpen U) (hv : IsOpen V)
    (h : Disjoint (U \ (p ⁻¹' {x})) (V \ (p ⁻¹' {x}))) : Disjoint U V := by
  apply disjoint_left.mpr
  intro y h1 h2
  obtain ⟨z,⟨h3,h4⟩,hne⟩ := near_away hf ((hu.inter hv).mem_nhds (show y ∈ U ∩ V from ⟨h1,h2⟩))
  exact disjoint_left.mp h ⟨h3,hne⟩ ⟨h4,hne⟩

def smallCap (e : ℕ) (r : ℝ) : Set ℂ :=
  closedBall 0 1 ∩ (fun z : ℂ => z ^ e) ⁻¹' closedBall 0 r

theorem smallCap_compact (e : ℕ) (r : ℝ) : IsCompact (smallCap e r) :=
  (isCompact_closedBall (0 : ℂ) 1).inter_right ((isCompact_closedBall (0 : ℂ) r).isClosed.preimage
    (show Continuous (fun z : ℂ => z ^ e) from continuous_id.pow e))

theorem smallCap_sub {r b : ℝ} (h : r < b) (e : ℕ) : smallCap e r ⊆ cap e b :=
  fun z hz => (show z^e ∈ ball (0 : ℂ) b from closedBall_subset_ball h (show z^e ∈ closedBall 0 r from hz.2))

theorem mem_smallCap {r : ℝ} (h : r ≤ 1) {e : ℕ} {z : ℂ} (hz : z ^ e ∈ ball 0 r) :
    z ∈ smallCap e r := by
  simp only [smallCap,mem_inter_iff,mem_preimage]
  refine ⟨mem_closedBall_zero_iff.mpr ?_,ball_subset_closedBall hz⟩
  by_contra! hh
  have hn := (mem_ball_zero_iff.mp hz).trans_le h
  rw [norm_pow] at hn
  exact (not_le_of_gt hn) (one_le_pow₀ hh.le)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CapFull
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open Metric

variable {M X F : Type} [TopologicalSpace M] [TopologicalSpace X] [T2Space M]
  [ChartedSpace ℂ M] {p : M → X} {q : ℂ → X} {b : ℝ}

theorem cap_full (hp : Continuous p) (hf : (p ⁻¹' {q 0}).Finite)
    (hb : 0 < b) (hq : InjOn q (ball 0 b)) (ho : 𝓝 (q 0) ≤ map q (𝓝 0))
    (t : Finset F) (e : F → ℕ) (v : F → ℂ → M)
    (hc : ∀ i, ContinuousOn (v i) (cap (e i) b))
    (he : ∀ i z, z ∈ cap (e i) b → p (v i z) = q (z ^ (e i)))
    (hcov : p ⁻¹' (q '' ringDomain 0 b) =
      ⋃ i ∈ t, v i '' rootDomain (e i) (ringDomain 0 b)) :
    p ⁻¹' (q '' ball 0 b) = ⋃ i ∈ t, v i '' cap (e i) b := by
  classical
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hb zero_lt_one)
  have hrb := lt_min_iff.mp hr' |>.1
  have hr1 := lt_min_iff.mp hr' |>.2
  let L := ⋃ i ∈ t, v i '' smallCap (e i) r
  have hL : IsCompact L :=
    t.finite_toSet.isCompact_biUnion (fun i _ =>
      (smallCap_compact _ _).image_of_continuousOn ((hc i).mono (smallCap_sub hrb _)))
  have hs : p ⁻¹' (q '' ball 0 r) \ p ⁻¹' {q 0} ⊆ L := by
    rintro y ⟨⟨z,hz,hy⟩,hne⟩
    have hz' : z ≠ 0 := fun h => hne (hy.symm.trans (congrArg q h))
    have hz0 := mem_ball_zero_iff.mp hz
    have hy' : y ∈ p ⁻¹' (q '' ringDomain 0 b) :=
      ⟨z,⟨norm_pos_iff.mpr hz',hz0.trans hrb⟩,hy⟩
    rw [hcov] at hy'
    obtain ⟨i,hi,w,hw,rfl⟩ := mem_iUnion₂.mp hy'
    have hm := (cap_punctured.mp hw).1
    have heq : w ^ e i = z :=
      hq hm (ball_subset_ball hrb.le hz) ((he i w hm).symm.trans hy.symm)
    exact mem_iUnion₂.mpr ⟨i,hi,w,mem_smallCap hr1.le (by rw [heq];exact hz),rfl⟩
  have hin : p ⁻¹' {q 0} ⊆ L := by
    intro y hy
    by_contra h
    have hm : q '' ball 0 r ∈ 𝓝 (p y) := by
      rw [show p y = q 0 from hy]
      exact ho (image_mem_map (ball_mem_nhds _ hr))
    obtain ⟨w,⟨hw,hL'⟩,hw'⟩ := near_away hf (inter_mem (hp.continuousAt.preimage_mem_nhds hm)
      (hL.isClosed.isOpen_compl.mem_nhds h))
    exact hL' (hs ⟨hw,hw'⟩)
  apply Subset.antisymm
  · rintro y ⟨z,hz,hy⟩
    by_cases h : z = 0
    · obtain ⟨i,hi,w,hw,rfl⟩ := mem_iUnion₂.mp (hin (show y ∈ p ⁻¹' {q 0} from
        hy.symm.trans (congrArg q h)))
      exact mem_iUnion₂.mpr ⟨i,hi,w,smallCap_sub hrb _ hw,rfl⟩
    have h' : y ∈ p ⁻¹' (q '' ringDomain 0 b) :=
      ⟨z,⟨norm_pos_iff.mpr h,mem_ball_zero_iff.mp hz⟩,hy⟩
    rw [hcov] at h'
    obtain ⟨i,hi,w,hw,rfl⟩ := mem_iUnion₂.mp h'
    exact mem_iUnion₂.mpr ⟨i,hi,w,(cap_punctured.mp hw).1,rfl⟩
  intro y hy
  obtain ⟨i,_,w,hw,rfl⟩ := mem_iUnion₂.mp hy
  exact ⟨_,hw,(he i w hw).symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverPowChart
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped Manifold ContDiff
open Metric

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] [T2Space M]
  [ChartedSpace ℂ M] [ChartedSpace ℂ X] {p : M → X} {q : ℂ → X}

theorem pow_chart {s : ℂ → M} {U : Set ℂ} {e : ℕ}
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p)
    (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (ho : IsOpen U) (hi : InjOn s U) (hc : ContinuousOn s U)
    (hq : ∀ z ∈ U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω q (z ^ e))
    (he : ∀ z ∈ U, p (s z) = q (z ^ e)) :
    ∃ c : PartialHomeomorph ℂ M, c.source = U ∧ (c : ℂ → M) = s ∧
      c.target = s '' U ∧
      (∀ z ∈ c.source, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω c z) ∧
      (∀ x ∈ c.target, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω c.symm x) := by
  have hh : ∀ z ∈ U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω s z := by
    intro z hz
    apply surface_sheet (F := p) ho hz hc hi (hf _) (hp _)
    have hw : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun w : ℂ => w^e) z :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.pow e)
    apply ((hq z hz).comp z hw).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with w hw'
    exact he w hw'
  obtain ⟨c,hcU,hcs⟩ := sheet_chart ho hi hh
  have hhol : ∀ z ∈ c.source, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω c z := by
    rw [hcU,hcs]
    exact hh
  refine ⟨c,hcU,hcs,?_,hhol,fun x hx => sheet_inverse c hx (hhol _ (c.map_target hx))⟩
  rw [← hcs,← hcU]
  exact c.image_source_eq_target.symm

theorem lifted_annuli {d : ℕ} {B : Set X} {a b : ℝ}
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p)
    (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    (ha : 0 ≤ a) (hb : a < b)
    (hq : ∀ z ∈ ringDomain a b, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω q z)
    (hi : InjOn q (ringDomain a b)) (hm : MapsTo q (ringDomain a b) B) :
    ∃ (P : Equiv.Perm (Fin d)) (t : Finset (Fin d)) (c : Fin d → PartialHomeomorph ℂ M),
      (∀ i, (c i).source = rootDomain (degreeAt P i) (ringDomain a b)) ∧
      (∀ i z, z ∈ (c i).source → p (c i z) = q (z ^ degreeAt P i)) ∧
      (∀ i z, z ∈ (c i).source → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i) z) ∧
      (∀ i z, z ∈ (c i).target → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i).symm z) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (c i).target (c j).target) ∧
      p ⁻¹' (q '' ringDomain a b) = ⋃ i ∈ t, (c i).target := by
  have hc : ContinuousOn q (ringDomain a b) :=
    fun z hz => (hq z hz).continuousAt.continuousWithinAt
  obtain ⟨P,t,u,hu,hui,he,hd,hcov⟩ := embedded_cover hT ha hb hc hi hm
  choose c hcs hcu hct hhol hinv using fun i => pow_chart hp hf
    (rootDomain_open (ringDomain_open a b)) (hui i) (hu i)
    (fun z hz => hq _ hz.2) (he i)
  refine ⟨P,t,c,hcs,?_,hhol,hinv,?_,?_⟩
  · intro i z hz
    rw [hcu]
    exact he _ _ ((hcs i) ▸ hz)
  · intro i hi j hj hne
    rw [hct,hct]
    exact hd i hi j hj hne
  simpa only [hct] using hcov

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverRamification
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped Manifold ContDiff
open Metric

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] [T2Space M] [T2Space X]
  [ChartedSpace ℂ M] [ChartedSpace ℂ X] [CompactSpace M]
  {p : M → X} {q : ℂ → X}

theorem lifted_discs {d : ℕ} {B : Set X} {b : ℝ}
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p)
    (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    (hb : 0 < b)
    (hq : ∀ z ∈ ball 0 b, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω q z)
    (hi : InjOn q (ball 0 b)) (hm : MapsTo q (ringDomain 0 b) B) :
    ∃ (P : Equiv.Perm (Fin d)) (t : Finset (Fin d)) (c : Fin d → PartialHomeomorph ℂ M),
      (∀ i, (c i).source = cap (degreeAt P i) b) ∧
      (∀ i z, z ∈ (c i).source → p (c i z) = q (z ^ degreeAt P i)) ∧
      (∀ i z, z ∈ (c i).source → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i) z) ∧
      (∀ i z, z ∈ (c i).target → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i).symm z) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (c i).target (c j).target) ∧
      p ⁻¹' (q '' ball 0 b) = ⋃ i ∈ t, (c i).target := by
  have hs : ringDomain 0 b ⊆ ball 0 b := fun _ h => mem_ball_zero_iff.mpr h.2
  have hc : ContinuousOn q (ringDomain 0 b) :=
    fun z hz => (hq z (hs hz)).continuousAt.continuousWithinAt
  obtain ⟨P,t,u,hu,hui,he,hd,hcov⟩ := embedded_cover hT le_rfl hb hc (hi.mono hs) hm
  have hq0 := hq _ (mem_ball_self hb)
  choose v hv hvc hvi hve using fun i =>
    cap_extension (degreeAt_pos P i) hb hp.continuous (hf _) hq0.continuousAt hi
      (hu i) (hui i) (he i)
  choose c hcs hcu hct hhol hinv using fun i =>
    pow_chart hp hf cap_open (hvi i) (hvc i) (fun _ hz => hq _ hz) (hve i)
  have hsub : ∀ i, (c i).target \ p ⁻¹' {q 0} ⊆
      u i '' rootDomain (degreeAt P i) (ringDomain 0 b) := by
    intro i
    rw [hct]
    rintro _ ⟨⟨z,hz,rfl⟩,hne⟩
    have hz' : z ≠ 0 := by
      intro h
      exact hne ((hve _ _ hz).trans (congrArg q (by rw [h,zero_pow (degreeAt_pos P i).ne'])))
    have h' := cap_punctured.mpr ⟨hz,hz'⟩
    exact ⟨_,h',(hv i h').symm⟩
  refine ⟨P,t,c,hcs,?_,hhol,hinv,?_,?_⟩
  · intro i z hz
    rw [hcu]
    exact hve _ _ ((hcs i) ▸ hz)
  · intro i hi j hj hne
    exact cap_dense_disjoint (hf _) (c i).open_target (c j).open_target
      ((hd i hi j hj hne).mono (hsub i) (hsub j))
  simp only [hct]
  refine cap_full hp.continuous (hf _) hb hi (sheet_open_at isOpen_ball hi
    (mem_ball_self hb) hq0) t (degreeAt P) v hvc hve ?_
  rw [hcov]
  exact iUnion_congr (fun i => iUnion_congr fun _ => (hv i).image_eq.symm)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverRegularDisc
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped Manifold ContDiff
open Metric

variable {M X Y : Type} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
  {p : M → X} {B : Set X} {d : ℕ}

theorem branches (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    {V : Set Y} {q : Y → X} (hr : radial V)
    (hq : ContinuousOn q V) (hm : MapsTo q V B) :
    ∃ u : Fin d → Y → M, (∀ i, ContinuousOn (u i) V) ∧
      (∀ i z, z ∈ V → p (u i z) = q z) ∧
      (∀ z ∈ V, Function.Injective (fun i => u i z)) ∧
      (∀ z ∈ V, ∀ y, p y = q z → ∃ i, u i z = y) := by
  classical
  let a := hr.choose
  let f : Y → B := fun z => if h : z ∈ V then ⟨q z,hm h⟩ else ⟨_,hm a.property⟩
  have he : ∀ z ∈ V, (f z).val = q z := fun z hz => by simp [f,hz]
  have hc : ContinuousOn f V :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hq.congr he)
  choose T hT using hT
  obtain ⟨v,hv,hvp,hvi,hvs⟩ := radial_lifts T hT hr hc
  refine ⟨fun i => Subtype.val ∘ v i,fun i => continuous_subtype_val.comp_continuousOn (hv i),
    fun i z hz => (congrArg Subtype.val (hvp i z hz)).trans (he z hz),
    fun z hz _ _ h => hvi z hz (Subtype.ext h),?_⟩
  intro z hz y hy
  have hy' : y ∈ p ⁻¹' B := show p y ∈ B by rw [hy];exact hm hz
  obtain ⟨i,hi⟩ := hvs z hz ⟨y,hy'⟩ (Subtype.ext (hy.trans (he z hz).symm))
  exact ⟨i,congrArg Subtype.val hi⟩

theorem regular_discs [T2Space M] [ChartedSpace ℂ M] [ChartedSpace ℂ X]
    {q : ℂ → X} {b : ℝ}
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p)
    (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    (hb : 0 < b)
    (hq : ∀ z ∈ ball 0 b, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω q z)
    (hi : InjOn q (ball 0 b)) (hm : MapsTo q (ball 0 b) B) :
    ∃ c : Fin d → PartialHomeomorph ℂ M,
      (∀ i, (c i).source = ball 0 b) ∧
      (∀ i z, z ∈ (c i).source → p (c i z) = q z) ∧
      (∀ i z, z ∈ (c i).source → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i) z) ∧
      (∀ i z, z ∈ (c i).target → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i).symm z) ∧
      Pairwise (fun i j => Disjoint (c i).target (c j).target) ∧
      p ⁻¹' (q '' ball 0 b) = ⋃ i, (c i).target := by
  have hc : ContinuousOn q (ball 0 b) :=
    fun z hz => (hq z hz).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hp',hi',hs⟩ := branches hT (radial_convex (convex_ball _ _) ⟨_,mem_ball_self hb⟩) hc hm
  have hui : ∀ i, InjOn (u i) (ball 0 b) := by
    intro i z hz w hw he
    exact hi hz hw ((hp' i z hz).symm.trans ((congrArg p he).trans (hp' i w hw)))
  choose c hcs hcu hct hhol hinv using fun i =>
    pow_chart (e := 1) (q := q) hp hf isOpen_ball (hui i) (hu i)
      (by intro z hz;rw [pow_one];exact hq z hz) (by intro z hz;rw [pow_one];exact hp' i z hz)
  refine ⟨c,hcs,?_,hhol,hinv,?_,?_⟩
  · intro i z hz
    rw [hcu]
    exact hp' i z ((hcs i) ▸ hz)
  · intro i j hij
    rw [hct,hct]
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    have hzw := hi hw hz ((hp' j w hw).symm.trans ((congrArg p he).trans (hp' i z hz)))
    subst w
    exact hij (hi' z hz he.symm)
  simp only [hct]
  apply Subset.antisymm
  · rintro y ⟨z,hz,hy⟩
    obtain ⟨i,hi⟩ := hs z hz y hy.symm
    exact mem_iUnion.mpr ⟨i,z,hz,hi⟩
  intro y hy
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
  exact ⟨z,hz,(hp' i z hz).symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverSwap
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {s t : ℂ} {r : ℝ} {e : ℕ}

def neckDomain (s : ℂ) (r : ℝ) (e : ℕ) : Set ℂ :=
  rootDomain e (ringDomain (‖s‖ / r) r)

theorem neck_mem {z : ℂ} (hr : 0 < r) :
    z ∈ neckDomain s r e ↔ z ≠ 0 ∧ ‖z ^ e‖ < r ∧ ‖s / (z ^ e)‖ < r := by
  have h : ∀ z : ℂ, z ≠ 0 → (‖s‖ / r < ‖z ^ e‖ ↔ ‖s / (z ^ e)‖ < r) := by
    intro w hw
    rw [norm_div,div_lt_iff₀ hr,div_lt_iff₀ (norm_pos_iff.mpr (pow_ne_zero e hw)),mul_comm]
  exact ⟨fun hz => ⟨hz.1,hz.2.2,(h z hz.1).mp hz.2.1⟩,
    fun hz => ⟨hz.1,(h z hz.1).mpr hz.2.2,hz.2.1⟩⟩

theorem neck_swap {z : ℂ} (hs : s ≠ 0) (hr : 0 < r) (he : 0 < e)
    (ht : t ^ e = s) (hz : z ∈ neckDomain s r e) : t/z ∈ neckDomain s r e := by
  obtain ⟨hz0,hz1,hz2⟩ := (neck_mem hr).mp hz
  have ht0 : t ≠ 0 := fun h => hs (ht.symm.trans (by rw [h,zero_pow he.ne']))
  rw [neck_mem hr,div_pow,ht,div_div_cancel₀ hs]
  exact ⟨div_ne_zero ht0 hz0,hz2,hz1⟩

theorem neck_root (he : 0 < e) (hs : s ≠ 0) :
    rootExp e (Complex.log s) ^ e = s :=
  (rootExp_pow he _).trans (Complex.exp_log hs)

theorem small_roots {α : Type*} {l : Filter α} {σ : α → ℂ} (he : 0 < e)
    (hs : Tendsto σ l (𝓝 0)) :
    ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ a in l, ∀ t : ℂ, t ^ e = σ a → t ∈ U := by
  intro U hu
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [hs (Metric.ball_mem_nhds _ (pow_pos hr e))] with a ha t ht
  apply h
  rw [mem_ball_zero_iff]
  have hh := mem_ball_zero_iff.mp ha
  rw [← ht,norm_pow] at hh
  by_contra! hle
  exact (not_le_of_gt hh) (pow_le_pow_left₀ hr.le hle e)

theorem root_limit {α : Type*} {l : Filter α} {σ b : α → ℂ}
    (he : 0 < e) (hs : Tendsto σ l (𝓝 0))
    (h : ∀ᶠ a in l, b a ^ e = σ a) : Tendsto b l (𝓝 0) := by
  intro U hu
  change b ⁻¹' U ∈ l
  filter_upwards [small_roots he hs U hu,h] with a ha hb
  exact ha _ hb

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
#print axioms cap_extension
#print axioms cap_full
#print axioms cap_dense_disjoint
#print axioms pow_chart
#print axioms lifted_annuli
#print axioms lifted_discs
#print axioms regular_discs
#print axioms neck_swap
#print axioms root_limit
