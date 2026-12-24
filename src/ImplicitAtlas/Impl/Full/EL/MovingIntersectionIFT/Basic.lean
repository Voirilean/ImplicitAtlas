import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.LocalZero
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.TangentKernel

/-!
Pardon, arXiv:1309.2370, B.1 (B.1.7): the intersection point of a transverse constraint depends
`C^l` on the parameter.  We compose a local defining submersion of the constraint with the
family, solve the plane variable by the parametrized local zero theorem, and translate
surjectivity of the composed derivative into transversality through the true tangent space.
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT

theorem parametricImplicitIntersection : ParametricImplicitIntersection := by
  intro ι _ W _ _ _ l u D w z V hV hz hu ht
  obtain ⟨hmem, ⟨hr, N, g, hN, haN, hg, hDg, hsurjg⟩, _, htr⟩ := ht
  have htan : ∀ a ∈ N, a ∈ D →
      trueTangentSpace D a = LinearMap.ker (fderiv ℝ g a).toLinearMap := by
    intro a ha haD
    exact SetLike.coe_injective
      (definingSubmersionTangent (max 1 l) D a hr haD N g hN ha hg hDg hsurjg).2
  have hgat : ∀ a ∈ N, ContDiffAt ℝ (max 1 l : ℕ) g a :=
    fun a ha => hg.contDiffAt (hN.mem_nhds ha)
  have h1r : (1 : WithTop ℕ∞) ≤ (max 1 l : ℕ) := by exact_mod_cast hr
  have huN : ∀ᶠ t in 𝓝 (w, z),
      ContDiffAt ℝ (max 1 l : ℕ) (fun t : W × PlaneCoord => u t.1 t.2) t ∧ u t.1 t.2 ∈ N :=
    (hu.eventually (by simp)).and (hu.continuousAt.preimage_mem_nhds (hN.mem_nhds haN))
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp huN
  obtain ⟨A', hA'sub, hA'o, hwA'⟩ := mem_nhds_iff.mp hA
  obtain ⟨B', hB'sub, hB'o, hzB'⟩ := mem_nhds_iff.mp hB
  have hgood : ∀ b ∈ A', ∀ y ∈ B',
      ContDiffAt ℝ (max 1 l : ℕ) (fun t : W × PlaneCoord => u t.1 t.2) (b, y) ∧ u b y ∈ N :=
    fun b hb y hy => hAB (mk_mem_prod (hA'sub hb) (hB'sub hy))
  have hslice : ∀ b ∈ A', ∀ y ∈ B', DifferentiableAt ℝ (u b) y := by
    intro b hb y hy
    have h := (hgood b hb y hy).1.differentiableAt h1r
    exact h.comp y ((differentiableAt_const b).prod differentiableAt_id)
  have hchain : ∀ b ∈ A', ∀ y ∈ B',
      fderiv ℝ (fun y => g (u b y)) y = (fderiv ℝ g (u b y)).comp (fderiv ℝ (u b) y) :=
    fun b hb y hy => fderiv_comp y ((hgat _ (hgood b hb y hy).2).differentiableAt h1r)
      (hslice b hb y hy)
  have hF : ContDiffAt ℝ (max 1 l : ℕ) (fun t : W × PlaneCoord => g (u t.1 t.2)) (w, z) :=
    (hgat _ haN).comp (w, z) hu
  have hsurj : Function.Surjective (fderiv ℝ (fun y => g (u w y)) z) := by
    rw [hchain w hwA' z hzB']
    intro v
    obtain ⟨e, he⟩ := hsurjg _ haN v
    have hsup : e ∈ LinearMap.range (fderiv ℝ (u w) z).toLinearMap ⊔
        trueTangentSpace D (u w z) := by
      rw [htr]; trivial
    obtain ⟨m, ⟨p, hp⟩, k, hk, hmk⟩ := Submodule.mem_sup.mp hsup
    rw [htan _ haN hmem, LinearMap.mem_ker] at hk
    refine ⟨p, ?_⟩
    have hp' : fderiv ℝ (u w) z p = m := hp
    have hk' : fderiv ℝ g (u w z) k = 0 := hk
    rw [ContinuousLinearMap.comp_apply, hp', ← he, ← hmk, map_add, hk', add_zero]
  obtain ⟨x, Ω, U, hΩ, hwΩ, hU, hzU, hUV, hxw, hx, hall⟩ :=
    parametricLocalZero (max 1 l) hr (fun b y => g (u b y)) w z (V ∩ B') (hV.inter hB'o)
      ⟨hz, hzB'⟩ hF ((hDg _ haN).mp hmem) hsurj
  have hgoodΩ : ∀ b ∈ Ω ∩ A', x b ∈ U ∧ u b (x b) ∈ D ∧ DifferentiableAt ℝ (u b) (x b) ∧
      LinearMap.range ((fderiv ℝ (u b) (x b) : PlaneCoord →L[ℝ] (ι → ℝ)) :
          PlaneCoord →ₗ[ℝ] (ι → ℝ)) ⊔ trueTangentSpace D (u b (x b)) = ⊤ ∧
      ∀ y ∈ U, u b y ∈ D → y = x b := by
    rintro b ⟨hbΩ, hbA⟩
    obtain ⟨hxU, h0, hs, huniq⟩ := hall b hbΩ
    have hxB : x b ∈ B' := (hUV hxU).2
    have hN' := (hgood b hbA _ hxB).2
    have hD' : u b (x b) ∈ D := (hDg _ hN').mpr h0
    refine ⟨hxU, hD', hslice b hbA _ hxB, ?_, ?_⟩
    · rw [htan _ hN' hD', eq_top_iff]
      intro e _
      rw [hchain b hbA _ hxB] at hs
      obtain ⟨p, hp⟩ := hs (fderiv ℝ g (u b (x b)) e)
      rw [ContinuousLinearMap.comp_apply] at hp
      refine Submodule.mem_sup.mpr ⟨fderiv ℝ (u b) (x b) p, ⟨p, rfl⟩,
        e - fderiv ℝ (u b) (x b) p, ?_, by abel⟩
      rw [LinearMap.mem_ker]
      show fderiv ℝ g (u b (x b)) (e - fderiv ℝ (u b) (x b) p) = 0
      rw [map_sub, hp, sub_self]
    · intro y hy hyD
      have hyB : y ∈ B' := (hUV hy).2
      exact huniq y hy ((hDg _ (hgood b hbA y hyB).2).mp hyD)
  have hwΩA : w ∈ Ω ∩ A' := ⟨hwΩ, hwA'⟩
  have hxΩ : ContDiffOn ℝ (max 1 l : ℕ) x (Ω ∩ A') := hx.mono inter_subset_left
  refine ⟨x, Ω ∩ A', ⟨hΩ.inter hA'o, hwΩA, hxw, hxΩ.continuousOn,
      fun b hb => (hgoodΩ b hb).2.1,
      fun b hb => ⟨(hgoodΩ b hb).2.2.1, (hgoodΩ b hb).2.2.2.1⟩⟩,
    ?_, fun b hb => (hUV (hgoodΩ b hb).1).1,
    hxΩ.of_le (by exact_mod_cast le_max_right 1 l),
    U, hU, hzU, fun y hy => (hUV hy).1,
    fun b hb => ⟨(hgoodΩ b hb).1, (hgoodΩ b hb).2.2.2.2⟩⟩
  intro x' hx' hx'w hx'D
  have h1 : ∀ᶠ b in 𝓝 w, x' b ∈ U := by
    refine hx'.preimage_mem_nhds (hU.mem_nhds ?_)
    rw [hx'w, hxw]; exact hzU
  filter_upwards [h1, hx'D, (hΩ.inter hA'o).mem_nhds hwΩA] with b hb1 hb2 hb3
  exact (hgoodΩ b hb3).2.2.2.2 _ hb1 hb2

end ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT
