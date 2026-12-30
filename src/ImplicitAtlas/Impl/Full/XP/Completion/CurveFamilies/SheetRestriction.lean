import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SheetTrivial

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Covers

variable {M Y I : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [TopologicalSpace I] [DiscreteTopology I] [Nonempty I]

def restricted (p : M → Y) (B : Set Y) (x : p ⁻¹' B) : B := ⟨p x.val,x.property⟩

theorem restrict_triv {p : M → Y} (hp : Continuous p) {B : Set Y} (b : B)
    (s : I → Y → M) (U : Set Y) (ho : IsOpen U) (hb : b.val ∈ U)
    (hs : ∀ z ∈ U, (∀ i, ContinuousAt (s i) z ∧ p (s i z) = z ∧
      ∀ᶠ w in 𝓝 (s i z), s i (p w) = w) ∧
      Function.Injective (fun i => s i z) ∧ ∀ x, p x = z → ∃ i, s i z = x) :
    ∃ T : Trivialization I (restricted p B), b ∈ T.baseSet := by
  classical
  have hmem : ∀ (i : I) (z : B), z.val ∈ U → s i z.val ∈ p ⁻¹' B := by
    intro i z hz
    change p (s i z.val) ∈ B
    rw [((hs z.val hz).1 i).2.1]
    exact z.property
  let t (i : I) (z : B) : p ⁻¹' B :=
    if hz : z.val ∈ U then ⟨s i z.val,hmem i z hz⟩ else ⟨s i b.val,hmem i b hb⟩
  have he : ∀ (i : I) (z : B), z.val ∈ U → (t i z).val = s i z.val := by
    intro i z hz
    simp [t,hz]
  let V : Set B := Subtype.val ⁻¹' U
  have hV : IsOpen V := ho.preimage continuous_subtype_val
  have hc : Continuous (restricted p B) := (hp.comp continuous_subtype_val).subtype_mk _
  suffices hh : ∀ z ∈ V, (∀ i, ContinuousAt (t i) z ∧ restricted p B (t i z) = z ∧
      ∀ᶠ w in 𝓝 (t i z), t i (restricted p B w) = w) ∧
      Function.Injective (fun i => t i z) ∧ ∀ x, restricted p B x = z → ∃ i, t i z = x by
    obtain ⟨T,hT⟩ := trivialize hc t V hV hh
    exact ⟨T,hT.symm ▸ (show b ∈ V from hb)⟩
  intro z hz
  obtain ⟨h1,h2,h3⟩ := hs z.val hz
  refine ⟨?_,?_,?_⟩
  · intro i
    have ht : restricted p B (t i z) = z := by
      apply Subtype.ext
      change p (t i z).val = z.val
      rw [he i z hz,(h1 i).2.1]
    refine ⟨?_,ht,?_⟩
    · apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      apply ((h1 i).1.comp (continuous_subtype_val.continuousAt (x := z))).congr
      filter_upwards [hV.mem_nhds hz] with w hw
      exact (he i w hw).symm
    have hm : ∀ᶠ w in 𝓝 (t i z), s i (p w.val) = w.val := by
      have h := (h1 i).2.2
      rw [← he i z hz] at h
      exact continuous_subtype_val.continuousAt h
    filter_upwards [hm,hc.continuousAt (hV.mem_nhds (ht.symm ▸ hz))] with w hw hw'
    exact Subtype.ext ((he i _ hw').trans hw)
  · intro i j hij
    exact h2 ((he i z hz).symm.trans ((congrArg Subtype.val hij).trans (he j z hz)))
  intro x hx
  obtain ⟨i,hi⟩ := h3 x.val (congrArg Subtype.val hx)
  exact ⟨i,Subtype.ext ((he i z hz).trans hi)⟩
end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
