import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.Inverse
import ImplicitAtlas.Impl.Full.GW.VerticalExp.Main

/-! Tangent coordinates in a chart centred at a fixed base point. -/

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

open ImplicitAtlas.Full.GW.Vertical.LocalAddition

def front (b x : X) : V →L[ℝ] V :=
  fderiv ℝ (chartAt V b ∘ (chartAt V x).symm) (chartAt V x x)

def back (b x : X) : V →L[ℝ] V :=
  Trivialization.symmL ℝ (trivializationAt V (TangentSpace 𝕀) b) x

lemma front_apply (b x : X) (w : V) :
    front b x w = (trivializationAt V (TangentSpace 𝕀) b (⟨x,w⟩ : TX)).2 :=
  (triv_apply b x w).symm

omit [IsManifold 𝓘(ℝ, V) ∞ X] in
lemma front_self (x : X) : front (V := V) x x = ContinuousLinearMap.id ℝ V := by
  have he : (chartAt V x ∘ (chartAt V x).symm) =ᶠ[𝓝 (chartAt V x x)] id := by
    filter_upwards [(chartAt V x).open_target.mem_nhds ((chartAt V x).map_source
      (mem_chart_source V x))] with y hy using (chartAt V x).right_inv hy
  unfold front
  rw [he.fderiv_eq, fderiv_id]

lemma back_front {b x : X} (h : x ∈ (chartAt V b).source) (w : V) :
    back b x (front b x w) = w := by
  rw [front_apply]
  exact Trivialization.symm_apply_apply_mk (trivializationAt V (TangentSpace 𝕀) b) h w

lemma front_back [FiniteDimensional ℝ V] {b x : X} (h : x ∈ (chartAt V b).source) (w : V) :
    front b x (back b x w) = w := by
  have h1 : Function.LeftInverse (back b x) (front b x) := back_front h
  have h2 : Function.Surjective (front b x) :=
    (LinearMap.injective_iff_surjective (f := (front b x).toLinearMap)).mp h1.injective
  exact h1.rightInverse_of_surjective h2 w

lemma back_self (x : X) (w : V) : back x x w = w := by
  have h := back_front (mem_chart_source V x) w
  rw [front_self] at h
  exact h

lemma frontAt {b : X} {z : TX} (h : z.1 ∈ (chartAt V b).source) :
    ContMDiffAt 𝕋 𝕀 ∞ (fun t : TX => front b t.1 t.2) z := by
  let e := trivializationAt V (TangentSpace 𝕀) b
  have h₁ := Trivialization.contMDiffOn (IB := 𝕀) (n := ∞) e
  have hz : z ∈ e.source := h
  refine (contMDiffAt_snd.comp z (h₁.contMDiffAt (e.open_source.mem_nhds hz))).congr_of_eventuallyEq ?_
  filter_upwards with t using front_apply (V := V) b t.1 t.2

lemma backAt {b : X} {z : X × V} (h : z.1 ∈ (chartAt V b).source) :
    ContMDiffAt 𝕋 𝕋 ∞ (fun t : X × V => (⟨t.1,back (V := V) b t.1 t.2⟩ : TX)) z := by
  let e := trivializationAt V (TangentSpace 𝕀) b
  have h₁ := Trivialization.contMDiffOn_symm (IB := 𝕀) (n := ∞) e
  have hz : z ∈ e.target := by rw [e.target_eq]; exact ⟨h,mem_univ _⟩
  refine (h₁.contMDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hz] with p hp
  have hb : p.1 ∈ e.baseSet := by rw [e.target_eq] at hp; exact hp.1
  change (⟨p.1,e.symm p.1 p.2⟩ : TX) = _
  exact e.mk_symm hb p.2

lemma fibre (x : X) : ContMDiff 𝕀 𝕋 ∞ (fun v : V => (⟨x,v⟩ : TX)) := by
  intro v
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_const,?_⟩
  simp only [← front_apply,front_self,ContinuousLinearMap.id_apply]
  exact contMDiffAt_id

lemma scale {r : ℝ} : ContMDiff 𝕋 𝕋 ∞ (fun t : TX => (⟨t.1,r • t.2⟩ : TX)) := by
  intro t
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨Bundle.contMDiffAt_proj _,?_⟩
  simp only [← front_apply,map_smul]
  exact contMDiffAt_const.smul (frontAt (mem_chart_source V t.1))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube
