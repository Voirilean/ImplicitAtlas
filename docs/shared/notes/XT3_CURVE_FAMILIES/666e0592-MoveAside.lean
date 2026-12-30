import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Follow

/-! A simultaneous, nonzero displacement of the disposable marks avoids any finite prescribed set. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open Pad
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
variable {g n r : ℕ} (F : CurveFamilyData g n)


theorem avoid {a : F.B} {i : Fin n} {φ : PartialHomeomorph F.T (BaseModel g n × ℂ)}
    (h : disc F a (F.F.mark i a) φ) (y : F.T) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, point F a φ a t ≠ y := by
  haveI := F.geom.total_hausdorff
  have hc : Continuous (fun t : ℂ => (a,t)) := continuous_const.prod_mk continuous_id
  by_cases hy : F.F.mark i a = y
  · subst y
    have ho := (hc.tendsto 0).eventually (ok_near F h)
    filter_upwards [self_mem_nhdsWithin,ho.filter_mono nhdsWithin_le_nhds] with t ht ht'
    intro e
    have he := (φ.right_inv ht'.2).symm.trans ((congrArg φ e).trans h.2.1)
    exact ht (congrArg Prod.snd he)
  have hi := (point_cont F h).comp (hc.tendsto 0)
  exact mem_nhdsWithin_of_mem_nhds (hi (isClosed_singleton.isOpen_compl.mem_nhds hy))

theorem move_aside (a : F.B) (J : Set (Fin n)) (x : Fin r → F.T) (hx : Function.Injective x)
    (hy : ∀ i, i ∉ J → ∀ j, F.F.mark i a ≠ x j) :
    ∃ β : Fin n → F.B → F.T, (∀ i, i ∉ J → β i = F.F.mark i) ∧
      (∀ᶠ b in 𝓝 a, ∀ i, follows F i (β i) b) ∧
        Function.Injective (Sum.elim (fun i => β i a) x) := by
  classical
  haveI := F.geom.total_hausdorff
  choose φ hd using fun i => get_disc F a (F.F.mark i a) (F.F.mark_section i a)
    (F.geom.marked_smooth i a)
  let β := fun (t : ℂ) (i : Fin n) (b : F.B) =>
    if i ∈ J then point F a (φ i) b t else F.F.mark i b
  have hβ : ∀ i, Tendsto (fun t => β t i a) (𝓝 (0 : ℂ)) (𝓝 (F.F.mark i a)) := by
    intro i
    by_cases h : i ∈ J
    · simp only [β,if_pos h]
      have hc : Continuous (fun t : ℂ => (a,t)) := continuous_const.prod_mk continuous_id
      exact (point_cont F (hd i)).comp (hc.tendsto 0)
    simp only [β,if_neg h]
    exact tendsto_const_nhds
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, ∀ᶠ b in 𝓝 a, follows F i (β t i) b := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i ∈ J
    · simp only [β,if_pos h]
      exact shift_near F (hd i)
    simp only [β,if_neg h]
    exact Eventually.of_forall (fun _ => Eventually.of_forall (original_follows F i))
  have h₂ : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i j, β t i a = β t j a → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ _ => hij)
    obtain ⟨V,W,hV,hW,hv,hw,hdis⟩ := t2_separation ((F.F.distinct a).ne hij)
    filter_upwards [hβ i (hV.mem_nhds hv),hβ j (hW.mem_nhds hw)] with t ht ht'
    exact fun e => (Set.disjoint_left.mp hdis ht ((congrArg (fun z => z ∈ W) e).mpr ht')).elim
  have h₃ : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i j, β t i a ≠ x j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i ∈ J
    · simp only [β,if_pos h]
      exact avoid F (hd i) (x j)
    simp only [β,if_neg h]
    exact Eventually.of_forall (fun _ => hy i h j)
  obtain ⟨t,hh,hij,hdis⟩ := ((h₁.filter_mono nhdsWithin_le_nhds).and
    ((h₂.filter_mono nhdsWithin_le_nhds).and h₃)).exists
  refine ⟨β t,fun i h => by simp only [β,if_neg h],eventually_all.mpr hh,?_⟩
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (hij i j e)
  · exact (hdis i j e).elim
  · exact (hdis j i e.symm).elim
  exact congrArg Sum.inr (hx e)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
