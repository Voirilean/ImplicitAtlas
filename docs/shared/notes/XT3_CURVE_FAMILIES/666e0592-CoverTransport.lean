import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Transport.Basic

noncomputable section
open scoped Topology unitInterval
open Set Filter TopologicalSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Transport
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  {F : Type*} [TopologicalSpace F] [DiscreteTopology F]

variable {A : Type*} [TopologicalSpace A]

omit [DiscreteTopology F] in
theorem fibre_label (T : X → Trivialization F p) (hT : ∀ x, x ∈ (T x).baseSet) (x : X) :
    ∃ l : F → E, (∀ i, p (l i) = x) ∧ Function.Injective l ∧ ∀ y, p y = x → ∃ i, l i = y := by
  let l : F → E := fun i => (T x).toPartialHomeomorph.symm (x,i)
  refine ⟨l,fun _ => (T x).proj_symm_apply' (hT x),?_,?_⟩
  · have he : ∀ i : F, T x (l i) = (x,i) := by
      intro i
      apply (T x).toPartialHomeomorph.right_inv
      change (x,i) ∈ (T x).target
      rw [(T x).target_eq]
      exact ⟨hT x,mem_univ i⟩
    intro i j hij
    exact congrArg Prod.snd ((he i).symm.trans ((congrArg (T x) hij).trans (he j)))
  intro y hy
  refine ⟨(T x y).2,?_⟩
  have hs : y ∈ (T x).source := (T x).mem_source.mpr (hy.symm ▸ hT x)
  change (T x).toPartialHomeomorph.symm (x,(T x y).2) = y
  exact (congrArg (fun z => (T x).toPartialHomeomorph.symm (z,(T x y).2)) hy.symm).trans
    ((T x).symm_apply_mk_proj hs)

theorem lift_homotopy (T : X → Trivialization F p) (hT : ∀ x, x ∈ (T x).baseSet)
    (H : A × I → X) (hc : Continuous H) (e : A → E) (he : Continuous e)
    (h0 : ∀ a, p (e a) = H (a,0)) :
    ∃ s : A × I → E, Continuous s ∧ (∀ z, p (s z) = H z) ∧ (∀ a, s (a,0) = e a) := by
  have hl : ∀ a : A, ∃ γ : I → E,
      Continuous γ ∧ (∀ t, p (γ t) = H (a,t)) ∧ γ 0 = e a := fun a =>
    exists_lift_path T hT ⟨fun t => H (a,t),hc.comp (continuous_const.prod_mk continuous_id)⟩
      (e a) (h0 a)
  choose γ hγ hp hz using hl
  let s (z : A × I) := γ z.1 z.2
  have hs : ∀ z, p (s z) = H z := fun z => hp z.1 z.2
  refine ⟨s,continuous_lift_param T hT ⟨H,hc⟩ s hγ hs ?_,hs,hz⟩
  simpa only [s,hz] using he

theorem lift_all (T : X → Trivialization F p) (hT : ∀ x, x ∈ (T x).baseSet)
    (H : A × I → X) (hc : Continuous H) (x : X) (f : A → X)
    (h0 : ∀ a, H (a,0) = x) (h1 : ∀ a, H (a,1) = f a) :
    ∃ s : F → A → E, (∀ i, Continuous (s i)) ∧
      (∀ i a, p (s i a) = f a) ∧ (∀ a, Function.Injective (fun i => s i a)) ∧
      (∀ a y, p y = f a → ∃ i, s i a = y) := by
  obtain ⟨l,hl,hi,hs⟩ := fibre_label T hT x
  choose γ hγ hp hz using fun i => lift_homotopy T hT H hc (fun _ => l i)
    continuous_const fun a => (hl i).trans (h0 a).symm
  have hcov : IsCoveringMap p := IsCoveringMap.mk _ (fun _ => F) T hT
  have hpath : ∀ i a, Continuous fun t : I => γ i (a,t) := fun i _ =>
    (hγ i).comp (continuous_const.prod_mk continuous_id)
  refine ⟨fun i a => γ i (a,1),fun i => (hγ i).comp (continuous_id.prod_mk continuous_const),
    fun i a => (hp i (a,1)).trans (h1 a),?_,?_⟩
  · intro a i j hij
    have he := hcov.eq_of_comp_eq (hpath i a) (hpath j a)
      (funext fun t => (hp i (a,t)).trans (hp j (a,t)).symm) 1 hij
    exact hi ((hz i a).symm.trans ((congrFun he 0).trans (hz j a)))
  intro a y hy
  have hr : Continuous (fun t : I => H (a,σ t)) :=
    hc.comp (continuous_const.prod_mk unitInterval.continuous_symm)
  obtain ⟨u,hu,he,hu0⟩ := exists_lift_path T hT ⟨_,hr⟩ y
    (show p y = H (a,σ 0) by rw [unitInterval.symm_zero,h1,hy])
  have hup : ∀ t, p (u t) = H (a,σ t) := he
  obtain ⟨i,hi⟩ := hs (u 1) (by rw [hup,unitInterval.symm_one,h0])
  have heq := hcov.eq_of_comp_eq ((hpath i a).comp unitInterval.continuous_symm) hu
    (funext fun t => (hp i (a,σ t)).trans (hup t).symm) 1
    (by simp only [Function.comp_apply,unitInterval.symm_one,hz,hi])
  refine ⟨i,?_⟩
  simpa only [Function.comp_apply,unitInterval.symm_zero] using (congrFun heq 0).trans hu0

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
