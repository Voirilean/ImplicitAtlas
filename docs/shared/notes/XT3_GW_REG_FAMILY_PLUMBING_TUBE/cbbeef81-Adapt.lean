import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.Pair
import ImplicitAtlas.Specs.Full.AN.TargetGeometry

/-! Finite-point corrections preserving the vertical first derivative. -/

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

open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.LocalAddition

variable [T2Space X] [CompactSpace X] [FiniteDimensional ℝ V]

lemma bump (x : X) {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ ρ : X → ℝ, ContMDiff 𝕀 𝓘(ℝ) ∞ ρ ∧ tsupport ρ ⊆ U ∧ ρ x = 1 := by
  classical
  let A : Bool → Set X := fun i => if i then U else {x}ᶜ
  have ho : ∀ i, IsOpen (A i) := by
    intro i
    cases i
    · exact isClosed_singleton.isOpen_compl
    · exact hU
  have hc : (univ : Set X) ⊆ ⋃ i, A i := by
    intro y _
    by_cases e : y = x
    · subst y; exact mem_iUnion.mpr ⟨true,hx⟩
    · exact mem_iUnion.mpr ⟨false,e⟩
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝕀 isClosed_univ A ho hc
  refine ⟨p true,(p true).contMDiff,hp true,?_⟩
  have hz : p false x = 0 :=
    image_eq_zero_of_nmem_tsupport fun h => hp false h (mem_singleton x)
  have hs := p.sum_eq_one (mem_univ x)
  rw [finsum_eq_sum_of_fintype] at hs
  simpa [Fintype.sum_bool,hz] using hs

def dc (c : PartialHomeomorph X V) (x : X) : V →L[ℝ] V := mfderiv 𝕀 𝕀 c x

/-- The discrepancy between chart-linear motion and the original local addition. -/
def offset (e : X → V → X) (x : X) (c : PartialHomeomorph X V) (w : V) : V :=
  (c x + dc c x w) - c (e x w)

def patch (e : X → V → X) (x : X) (c : PartialHomeomorph X V)
    (ρ : X → ℝ) (y : X) (v : V) :=
  step c (e y v) (ρ y • offset e x c (front x y v))

variable {e : X → V → X} {x : X} {c : PartialHomeomorph X V} {ρ : X → ℝ}

omit [T2Space X] [CompactSpace X] [FiniteDimensional ℝ V] in
lemma coordDeriv (h : Addition e) (hc : c ∈ IsManifold.maximalAtlas 𝕀 ∞ X) (hx : x ∈ c.source) :
    HasFDerivAt (c ∘ e x) (mfderiv 𝕀 𝕀 c x) 0 := by
  have he : MDifferentiableAt 𝕀 𝕀 (e x) 0 :=
    (((h.2.1 x).atPoint).comp (0:V) (fibre x 0)).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt 𝕀 𝕀 c (e x 0) := by
    rw [h.1]
    exact ((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
      (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have heq : mfderiv 𝕀 𝕀 (e x) 0 = ContinuousLinearMap.id ℝ V :=
    ContinuousLinearMap.ext (h.2.2 x)
  have hh : mfderiv 𝕀 𝕀 c (e x 0) = mfderiv 𝕀 𝕀 c x := by rw [h.1]
  have hf : MDifferentiableAt 𝕀 𝕀 (c ∘ e x) 0 := hm.comp 0 he
  have df := hf.differentiableAt.hasFDerivAt
  rw [← mfderiv_eq_fderiv, mfderiv_comp 0 hm he, hh,heq] at df
  exact df

omit [T2Space X] [CompactSpace X] [FiniteDimensional ℝ V] in
lemma offsetDeriv (h : Addition e) (hc : c ∈ IsManifold.maximalAtlas 𝕀 ∞ X) (hx : x ∈ c.source) :
    HasFDerivAt (offset e x c) (0 : V →L[ℝ] V) 0 := by
  have H := ((dc c x).hasFDerivAt.const_add (c x)).sub
    (coordDeriv h hc hx)
  change HasFDerivAt (offset e x c) (dc c x - dc c x) 0 at H
  rw [sub_self] at H
  exact H

omit [T2Space X] [CompactSpace X] [FiniteDimensional ℝ V] in
lemma patchNear (h : Addition e) (hc : c ∈ IsManifold.maximalAtlas 𝕀 ∞ X) (hx : x ∈ c.source)
    (hr : ContMDiff 𝕀 𝓘(ℝ) ∞ ρ) (hs : tsupport ρ ⊆ c.source ∩ (chartAt V x).source)
    (y : X) : Near 𝕋 𝕀 (fun t : TX => patch e x c ρ t.1 t.2) ⟨y,0⟩ := by
  have hy := h.2.1 y
  have hp : Continuous (fun z : TX => z.1) :=
    FiberBundle.continuous_proj V (TangentSpace 𝕀)
  by_cases hy' : y ∈ tsupport ρ
  · obtain ⟨hyc,hyt⟩ := hs hy'
    have hco (a : X) (ha : a ∈ c.source) : Near 𝕀 𝕀 c a := by
      filter_upwards [c.open_source.mem_nhds ha] with z hz
      exact (contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt (c.open_source.mem_nhds hz)
    have hce : Near 𝕋 𝕀 (fun t : TX => c (e t.1 t.2)) ⟨y,0⟩ :=
      Near.comp (by simp only [h.1]; exact hco y hyc) hy
    have hcex : Near 𝕀 𝕀 (c ∘ e x) 0 := by
      have hf : Near 𝕀 𝕋 (fun v : V => (⟨x,v⟩ : TX)) 0 := Eventually.of_forall (fibre x)
      have he : Near 𝕀 𝕀 (e x) 0 := Near.comp (f := fun v : V => (⟨x,v⟩ : TX)) (g := fun t : TX => e t.1 t.2) (h.2.1 x) hf
      exact Near.comp (by rw [h.1]; exact hco x hx) he
    have hoff : Near 𝕀 𝕀 (offset e x c) 0 := by
      filter_upwards [hcex] with z hz
      have hd : ContMDiffAt 𝕀 𝕀 ∞ (dc c x) z :=
        (dc c x).contDiff.contDiffAt.contMDiffAt
      exact (contMDiffAt_const.add hd).sub hz
    have hfront : Near 𝕋 𝕀 (fun t : TX => front x t.1 t.2) ⟨y,0⟩ := by
      filter_upwards [hp.continuousAt.preimage_mem_nhds ((chartAt V x).open_source.mem_nhds hyt)]
        with z hz using frontAt hz
    have hq : Near 𝕋 𝕀 (fun t : TX => offset e x c (front x t.1 t.2)) ⟨y,0⟩ :=
      Near.comp (g := offset e x c) (by simp only [map_zero]; exact hoff) hfront
    let F : TX → V := fun t => c (e t.1 t.2) + ρ t.1 • offset e x c (front x t.1 t.2)
    have hF : Near 𝕋 𝕀 F ⟨y,0⟩ := by
      filter_upwards [hce,hq] with z hz hqz
      exact hz.add (((hr z.1).comp z (Bundle.contMDiffAt_proj (TangentSpace 𝕀))).smul hqz)
    have h0 : F ⟨y,0⟩ = c y := by simp only [F,offset,h.1,map_zero,add_zero,sub_self,smul_zero]
    have hct : F ⟨y,0⟩ ∈ c.target := h0.symm ▸ c.map_source hyc
    have hi : Near 𝕀 𝕀 c.symm (F ⟨y,0⟩) := by
      filter_upwards [c.open_target.mem_nhds hct] with z hz
      exact (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds hz)
    apply (hi.comp hF).congr
    have he : e y 0 ∈ c.source := by rw [h.1]; exact hyc
    filter_upwards [hy.atPoint.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds he),
      hF.atPoint.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hct)] with t ht ht'
    exact step_of_mem c ht ht'
  · apply hy.congr
    filter_upwards [hp.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hy')] with t ht
    simp only [patch,image_eq_zero_of_nmem_tsupport (show t.1 ∉ tsupport ρ from ht),
      zero_smul,step_zero]

omit [T2Space X] [CompactSpace X] [FiniteDimensional ℝ V] in
lemma patchDeriv (h : Addition e) (hc : c ∈ IsManifold.maximalAtlas 𝕀 ∞ X) (hx : x ∈ c.source)
    (hs : tsupport ρ ⊆ c.source ∩ (chartAt V x).source) (y : X) (v : V) :
    mfderiv 𝕀 𝕀 (patch e x c ρ y) 0 v = (v : V) := by
  by_cases hr : ρ y = 0
  · have H : patch e x c ρ y = e y := by
      funext w
      simp only [patch,hr,zero_smul,step_zero]
    rw [H]; exact h.2.2 y v
  have hy := (hs (subset_tsupport ρ hr)).1
  let F := fun w : V => c (e y w) + ρ y • offset e x c (front x y w)
  let G := c ∘ e y
  have hG : HasFDerivAt G (mfderiv 𝕀 𝕀 c y) 0 := coordDeriv h hc hy
  have hq : HasFDerivAt (offset e x c) (0 : V →L[ℝ] V) (front x y 0) := by
    rw [map_zero]; exact offsetDeriv h hc hx
  have hF : HasFDerivAt F (mfderiv 𝕀 𝕀 c y) 0 := by
    have H := hG.add ((hq.comp 0 (front x y).hasFDerivAt).const_smul (ρ y))
    simp only [ContinuousLinearMap.zero_comp,smul_zero,add_zero] at H
    exact H
  have hF0 : F 0 = c y := by simp only [F,offset,h.1,map_zero,add_zero,sub_self,smul_zero]
  have hG0 : G 0 = c y := by simp only [G,Function.comp_apply,h.1]
  have hi := ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hy))).mdifferentiableAt (by simp)
  have hfi : MDifferentiableAt 𝕀 𝕀 c.symm (F 0) := by rw [hF0]; exact hi
  have hgi : MDifferentiableAt 𝕀 𝕀 c.symm (G 0) := by rw [hG0]; exact hi
  have he : ∀ᶠ w in 𝓝 (0:V), e y w ∈ c.source := by
    have ht : ContinuousAt (e y) 0 :=
      ((h.2.1 y).atPoint.comp (0:V) (fibre y 0)).continuousAt
    exact ht.preimage_mem_nhds (c.open_source.mem_nhds (by rw [h.1];exact hy))
  have hpe : patch e x c ρ y =ᶠ[𝓝 0] c.symm ∘ F := by
    filter_upwards [he,hF.continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds (show F 0 ∈ c.target by rw [hF0]; exact c.map_source hy))] with w hw ht
    exact step_of_mem c hw ht
  have hge : e y =ᶠ[𝓝 0] c.symm ∘ G := by
    filter_upwards [he] with w hw using (c.left_inv hw).symm
  have hd : mfderiv 𝕀 𝕀 (patch e x c ρ y) 0 = mfderiv 𝕀 𝕀 (e y) 0 := by
    rw [hpe.mfderiv_eq,hge.mfderiv_eq,mfderiv_comp 0 hfi hF.differentiableAt.mdifferentiableAt,
      mfderiv_comp 0 hgi hG.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,mfderiv_eq_fderiv,
      hF.fderiv,hG.fderiv,hF0,hG0]
  rw [hd]
  exact h.2.2 y v

lemma adaptOne (D : CodimTwoSubmanifold 𝕀 X) {s : Set X} (hs : s.Finite)
    (hx : x ∈ D.interior) (hn : x ∉ s) (h : Addition e) :
    ∃ e' : X → V → X, Addition e' ∧ (∀ y ∈ s, e' y = e y) ∧
      ∀ᶠ v in 𝓝 (0:V), e' x v ∈ D.interior ↔ v ∈ D.tangent x := by
  obtain ⟨c,hc,hx',p,_,_,hker,hlocal⟩ := D.localModel x hx.1
  rcases hlocal with ⟨_,ht⟩ | ⟨hbd,_⟩
  · obtain ⟨ρ,hr,hsup,hρ⟩ := bump (V := V) x ((c.open_source.inter
      (chartAt V x).open_source).inter hs.isClosed.isOpen_compl)
      ⟨⟨hx',mem_chart_source V x⟩,hn⟩
    have hs' : tsupport ρ ⊆ c.source ∩ (chartAt V x).source := hsup.trans inter_subset_left
    refine ⟨patch e x c ρ,⟨fun y => ?_,patchNear h hc hx' hr hs',fun y v => patchDeriv (V := V) h hc hx' hs' y v⟩,?_,?_⟩
    · simp only [patch,offset,map_zero,add_zero,h.1,sub_self,smul_zero,step_zero]
    · intro y hy
      have hh : ρ y = 0 := image_eq_zero_of_nmem_tsupport fun hy' => (hsup hy').2 hy
      funext w
      simp only [patch,hh,zero_smul,step_zero]
    · let L := dc c x
      have ht' : ∀ᶠ v in 𝓝 (0:V), c x + L v ∈ c.target :=
        (continuous_const.add L.continuous).continuousAt.preimage_mem_nhds
          (c.open_target.mem_nhds (by simpa using c.map_source hx'))
      have he : ∀ᶠ v in 𝓝 (0:V), e x v ∈ c.source :=
        ((h.2.1 x).atPoint.comp (0:V) (fibre x 0)).continuousAt.preimage_mem_nhds
          (c.open_source.mem_nhds (show e x 0 ∈ c.source by rw [h.1];exact hx'))
      filter_upwards [ht',he] with v hv he'
      have hp : patch e x c ρ x v = c.symm (c x + L v) := by
        have hq : ρ x • offset e x c (front x x v) = (c x + L v) - c (e x v) := by
          rw [hρ,one_smul,front_self]; rfl
        unfold patch
        have hvv : c (e x v) + (c x + L v - c (e x v)) = c x + L v := by abel
        rw [hq,step_of_mem c he' (by rwa [hvv]),hvv]
      have hh := ht _ (c.map_target hv)
      have hp0 : p (c x) = 0 := (ht x hx').1.mp hx.1
      change (c.symm (c x + L v) ∈ D.carrier ↔ p (c (c.symm (c x + L v))) = 0) ∧ _ at hh
      rw [hp,CodimTwoSubmanifold.interior,mem_diff,hh.1,c.right_inv hv,map_add,hp0,
        zero_add,hker,LinearMap.mem_ker]
      exact and_iff_left hh.2
  · exact (hx.2 hbd).elim

theorem adapted (D : CodimTwoSubmanifold 𝕀 X) {s : Set X} (hs : s.Finite)
    (hd : s ⊆ D.interior) :
    ∃ e : X → V → X, Addition e ∧ ∀ x ∈ s,
      ∀ᶠ v in 𝓝 (0:V), e x v ∈ D.interior ↔ v ∈ D.tangent x := by
  classical
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨e,h0,⟨U,ho,hu,he⟩,hD⟩ := exists_localAddition (V := V) (X := X)
    refine ⟨fun x v => e x v,⟨h0,?_,hD⟩,by simp⟩
    intro x
    filter_upwards [ho.mem_nhds (hu x)] with z hz
    exact he.contMDiffAt (ho.mem_nhds hz)
  | @insert x s hn hs ih =>
    obtain ⟨e,he,hE⟩ := ih (fun y hy => hd (mem_insert_of_mem _ hy))
    obtain ⟨f,hf,hfe,hx⟩ := adaptOne D hs (hd (mem_insert x s)) hn he
    refine ⟨f,hf,?_⟩
    intro y hy
    rcases mem_insert_iff.mp hy with rfl|hy
    · exact hx
    · rw [hfe y hy]; exact hE y hy

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube
