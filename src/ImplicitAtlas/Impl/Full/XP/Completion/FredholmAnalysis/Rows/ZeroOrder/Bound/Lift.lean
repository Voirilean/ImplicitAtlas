import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Chart

/-!
# Bounded operators induced on realizations by maps of representatives

A linear map of representatives which preserves the carriers and whose graph is closed with
respect to the seminorms induces a bounded operator between Banach realizations.  Closedness is
all that has to be checked: boundedness follows from the closed graph theorem.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open scoped ENNReal Topology

/-- A common almost everywhere convergent subsequence for finitely many sequences converging to
zero in `L²`. -/
theorem common_ae {J : Type*} [Finite J] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : J → ℕ → α → ℝ) (hm : ∀ j n, AEStronglyMeasurable (f j n) μ)
    (h : ∀ j, Tendsto (fun n => eLpNorm (f j n) 2 μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ j, ∀ᵐ y ∂μ, Tendsto (fun m => f j (ns m) y) atTop (𝓝 0) := by
  refine exists_common_subseq (fun j ns => ∀ᵐ y ∂μ, Tendsto (fun m => f j (ns m) y) atTop (𝓝 0))
    (fun j ns hns => ?_) (fun j ns ms hms hP => hP.mono fun y hy => hy.comp hms.tendsto_atTop)
  obtain ⟨ms, hms, hlim⟩ := exists_ae_subseq_of_eLpNorm (f := fun n => f j (ns n)) (g := 0)
    (fun n => hm j (ns n)) aestronglyMeasurable_zero
    (by simpa only [sub_zero] using (h j).comp hns.tendsto_atTop)
  exact ⟨ms, hms, hlim⟩

theorem exists_lift {S T : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {relX : X → S → Prop} {C : Set S} {n : S → ℝ} (hX : IsClassRealization X relX C n)
    {relY : Y → T → Prop} {C' : Set T} {m : T → ℝ} (hY : IsClassRealization Y relY C' m)
    (F : S →ₗ[ℝ] T) (hF : ∀ s ∈ C, F s ∈ C')
    (hclosed : ∀ (u : ℕ → S) (η : T), (∀ j, u j ∈ C) → η ∈ C' →
      Tendsto (fun j => n (u j)) atTop (𝓝 0) → Tendsto (fun j => m (F (u j) - η)) atTop (𝓝 0) →
      m η = 0) :
    ∃ Z : X →L[ℝ] Y, ∀ x s, relX x s → relY (Z x) (F s) := by
  have subX : ∀ {x x' s s'}, relX x s → relX x' s' → relX (x - x') (s - s') := by
    intro x x' s s' h h'
    have := hX.rel_add _ _ _ _ h (hX.rel_smul (-1) _ _ h')
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have subY : ∀ {x x' s s'}, relY x s → relY x' s' → relY (x - x') (s - s') := by
    intro x x' s s' h h'
    have := hY.rel_add _ _ _ _ h (hY.rel_smul (-1) _ _ h')
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have null : ∀ s ∈ C, n s = 0 → m (F s) = 0 := by
    intro s hs h0
    have hFs := hF s hs
    have m0 : m (F s - F s) = 0 := by
      obtain ⟨y, hy⟩ := hY.surj _ hFs
      have h := subY hy hy
      rw [← hY.norm_rep _ _ h, sub_self, norm_zero]
    exact hclosed (fun _ => s) (F s) (fun _ => hs) hFs (by simpa only [h0] using tendsto_const_nhds)
      (by simpa only [m0] using tendsto_const_nhds)
  have ex : ∀ x, ∃ y, ∀ s, relX x s → relY y (F s) := by
    intro x
    obtain ⟨s0, h0⟩ := hX.exists_rep x
    obtain ⟨y, hy⟩ := hY.surj _ (hF _ (hX.rep_mem _ _ h0))
    refine ⟨y, fun s hs => ?_⟩
    have hd := subX hs h0
    rw [sub_self] at hd
    have hn : n (s - s0) = 0 := by rw [← hX.norm_rep _ _ hd, norm_zero]
    have hm := null _ (hX.rep_mem _ _ hd) hn
    obtain ⟨z, hz⟩ := hY.surj _ (hF _ (hX.rep_mem _ _ hd))
    have z0 : z = 0 := by rw [← norm_eq_zero, hY.norm_rep _ _ hz, hm]
    have := hY.rel_add _ _ _ _ hy hz
    rwa [z0, add_zero, ← map_add, add_sub_cancel] at this
  choose Z hZ using ex
  have Zadd : ∀ x x', Z (x + x') = Z x + Z x' := by
    intro x x'
    obtain ⟨s, hs⟩ := hX.exists_rep x
    obtain ⟨s', hs'⟩ := hX.exists_rep x'
    have h1 := hZ (x + x') _ (hX.rel_add _ _ _ _ hs hs')
    rw [map_add] at h1
    exact hY.unique _ _ _ h1 (hY.rel_add _ _ _ _ (hZ x s hs) (hZ x' s' hs'))
  have Zsmul : ∀ (c : ℝ) x, Z (c • x) = c • Z x := by
    intro c x
    obtain ⟨s, hs⟩ := hX.exists_rep x
    have h1 := hZ (c • x) _ (hX.rel_smul c _ _ hs)
    rw [LinearMap.map_smul] at h1
    exact hY.unique _ _ _ h1 (hY.rel_smul c _ _ (hZ x s hs))
  let Zl : X →ₗ[ℝ] Y :=
    { toFun := Z
      map_add' := Zadd
      map_smul' := Zsmul }
  have hc : Continuous Zl := by
    refine Zl.continuous_of_seq_closed_graph fun u x y hu hZu => ?_
    have hz : Tendsto (fun j => u j - x) atTop (𝓝 0) := by simpa using hu.sub_const x
    have hZz : Tendsto (fun j => Z (u j - x) - (y - Z x)) atTop (𝓝 0) := by
      have h := (hZu.sub_const (Z x)).sub_const (y - Z x)
      rw [sub_self] at h
      refine h.congr fun j => ?_
      have e : Z (u j - x) = Zl (u j) - Z x := Zl.map_sub (u j) x
      rw [e]
      rfl
    choose s hs using fun j => hX.exists_rep (u j - x)
    obtain ⟨η, hη⟩ := hY.exists_rep (y - Z x)
    have hn : Tendsto (fun j => n (s j)) atTop (𝓝 0) := by
      have h := hz.norm
      rw [norm_zero] at h
      exact h.congr fun j => hX.norm_rep _ _ (hs j)
    have hm : Tendsto (fun j => m (F (s j) - η)) atTop (𝓝 0) := by
      have h := hZz.norm
      rw [norm_zero] at h
      exact h.congr fun j => hY.norm_rep _ _ (subY (hZ _ _ (hs j)) hη)
    have h0 := hclosed s η (fun j => hX.rep_mem _ _ (hs j)) (hY.rep_mem _ _ hη) hn hm
    have e : y - Z x = 0 := by rw [← norm_eq_zero, hY.norm_rep _ _ hη, h0]
    exact sub_eq_zero.1 e
  exact ⟨⟨Zl, hc⟩, hZ⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound
