import Mathlib

/-! A finite set of directions suffices for interpolation of every
homogeneous term of a fixed degree. The weights are themselves
diagonal evaluations of continuous multilinear forms. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {d : ℕ}

section
variable {A B : Type} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]

theorem finite_support (M : A → B) :
    ∃ (J : Type) (s : Finset J) (a : J → A) (L : J → B →ₗ[ℂ] ℂ),
      ∀ v, M v = ∑ j ∈ s, L j (M v) • M (a j) := by
  classical
  obtain ⟨J,a,_,hs,hi⟩ := exists_linearIndependent' ℂ M
  letI : Finite J := hi.finite
  letI := Fintype.ofFinite J
  let C := Finsupp.linearCombination ℂ (M ∘ a)
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective C (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨J,Finset.univ,a,fun j => (Finsupp.lapply j).comp L,fun v => ?_⟩
  have hm : M v ∈ LinearMap.range C := by
    rw [show C = Finsupp.linearCombination ℂ (M ∘ a) from rfl,
      Finsupp.range_linearCombination,hs]
    exact Submodule.subset_span (mem_range_self _)
  have he : C (L (M v)) = M v := by
    obtain ⟨x,hx⟩ := hm
    rw [← hx,show L (C x) = x from DFunLike.congr_fun hL x]
  refine he.symm.trans ?_
  unfold C
  rw [Finsupp.linearCombination_apply,Finsupp.sum_fintype]
  · rfl
  intro j
  exact zero_smul _ _
end

abbrev Form (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (d : ℕ) :=
  ContinuousMultilinearMap ℂ (fun _ : Fin d => V) ℂ

theorem form_finite : FiniteDimensional ℂ (Form V d) := by
  let L : Form V d →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin d => V) ℂ :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  apply FiniteDimensional.of_injective L
  intro f g h
  ext x
  exact congrArg (fun u : MultilinearMap ℂ (fun _ : Fin d => V) ℂ => u x) h

def eval (d : ℕ) (v : V) : Module.Dual ℂ (Form V d) where
  toFun f := f (fun _ => v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sampling (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (d : ℕ) :
    ∃ (J : Type) (s : Finset J) (a : J → V) (L : J → Form V d),
      ∀ (f : Form V d) (v : V),
        f (fun _ => v) = ∑ j ∈ s, L j (fun _ => v) * f (fun _ => a j) := by
  letI : FiniteDimensional ℂ (Form V d) := form_finite
  obtain ⟨J,s,a,L,h⟩ := finite_support (eval d (V := V))
  let e := Module.evalEquiv ℂ (Form V d)
  refine ⟨J,s,a,fun j => e.symm (L j),fun f v => ?_⟩
  have he := DFunLike.congr_fun (h v) f
  rw [LinearMap.sum_apply] at he
  refine he.trans (Finset.sum_congr rfl ?_)
  intro j _
  change L j (eval d v) * f (fun _ => a j) = _
  rw [← show L j (eval d v) = e.symm (L j) (fun _ => v) from
    (DFunLike.congr_fun (e.apply_symm_apply (L j)) (eval d v)).symm]

omit [FiniteDimensional ℂ V] in
theorem diagonal (L : Form V d) (v : V) : AnalyticAt ℂ (fun w => L (fun _ => w)) v := by
  let C : V →L[ℂ] (Fin d → V) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ V)
  exact L.analyticAt.comp (f := C) (C.analyticAt _)

omit [FiniteDimensional ℂ V] in
theorem scale (L : Form V d) (v : V) (t : ℂ) :
    L (fun _ => t • v) = t^d * L (fun _ => v) := by
  simpa using L.map_smul_univ (fun _ => t) (fun _ => v)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
