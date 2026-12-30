import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import VirtualFundamentalClass.Specs.ZeroChartLocalEquation

open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

private theorem local_frame {B : Type} [TopologicalSpace B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    {r : ℕ} [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    (o : ∀ x : B, Orientation ℝ (E x) (Fin r)) (h : coherent r o) (x : B) :
    ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ ∀ w ∈ U,
      ∃ he : w ∈ (trivializationAt (Rn r) E x).baseSet,
        Orientation.map (Fin r)
          ((trivializationAt (Rn r) E x).continuousLinearEquivAt ℝ w he).toLinearEquiv (o w) =
        Orientation.map (Fin r)
          ((trivializationAt (Rn r) E x).continuousLinearEquivAt ℝ x
            (FiberBundle.mem_baseSet_trivializationAt (Rn r) E x)).toLinearEquiv (o x) := by
  let e := trivializationAt (Rn r) E x
  let f := fun y : e.baseSet => Orientation.map (Fin r)
    (e.continuousLinearEquivAt ℝ y.val y.property).toLinearEquiv (o y.val)
  let a : e.baseSet := ⟨x, FiberBundle.mem_baseSet_trivializationAt (Rn r) E x⟩
  have hf : IsLocallyConstant f := h x
  refine ⟨Subtype.val '' {y | f y = f a},
    e.open_baseSet.isOpenMap_subtype_val _ (hf.isOpen_fiber (f a)), ⟨a, rfl, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.property, hy⟩

private theorem transport_comp {V W T : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]
    [Module ℝ V] [Module ℝ W] [Module ℝ T]
    (i : Type) (f : V ≃ₗ[ℝ] W) (g : W ≃ₗ[ℝ] T) (o : Orientation ℝ V i) :
    Orientation.map i g (Orientation.map i f o) = Orientation.map i (f.trans g) o := by
  induction o using Quotient.inductionOn with
  | _ z => rfl

theorem orientedPair_chart_transports :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ x : B, ∃ N : Set B, IsOpen N ∧ x ∈ N ∧ ∀ w ∈ N,
      w ∈ (chartAt (Rn n) x).source ∧
      ∃ (he : w ∈ (trivializationAt (Rn r) E x).baseSet)
        (J : Rn n ≃L[ℝ] Rn n) (K : Rn r ≃L[ℝ] Rn r),
        J.toContinuousLinearMap = fderiv ℝ
          (fun u => chartAt (Rn n) x ((chartAt (Rn n) w).symm u)) (chartAt (Rn n) w w) ∧
        (∀ v : E w, K (((trivializationAt (Rn r) E w).continuousLinearEquivAt ℝ w
          (FiberBundle.mem_baseSet_trivializationAt (Rn r) E w)) v) =
          ((trivializationAt (Rn r) E x).continuousLinearEquivAt ℝ w he) v) ∧
        Orientation.map (Fin n) J.toLinearEquiv (oB w) = oB x ∧
        Orientation.map (Fin r) K.toLinearEquiv (fibreOrientation oE w) = fibreOrientation oE x := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE h x
  obtain ⟨U, hU, hxU, hB⟩ := local_frame oB h.1 x
  obtain ⟨V, hV, hxV, hE⟩ := local_frame oE h.2 x
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
  rintro w ⟨hwU, hwV⟩
  obtain ⟨hb, hbw⟩ := hB w hwU
  obtain ⟨he, hew⟩ := hE w hwV
  let e := trivializationAt (Rn n) (TangentSpace 𝓘(ℝ, Rn n) : B → Type) x
  let J : Rn n ≃L[ℝ] Rn n := e.continuousLinearEquivAt ℝ w hb
  let f := (trivializationAt (Rn r) E w).continuousLinearEquivAt ℝ w
    (FiberBundle.mem_baseSet_trivializationAt (Rn r) E w)
  let g := (trivializationAt (Rn r) E x).continuousLinearEquivAt ℝ w he
  let K := f.symm.trans g
  refine ⟨?_, he, J, K, ?_, ?_, ?_, ?_⟩
  · rwa [TangentBundle.trivializationAt_baseSet] at hb
  · apply ContinuousLinearMap.ext
    intro v
    change tangentCoordChange 𝓘(ℝ, Rn n) w x w v = _
    rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  · intro v
    exact congrArg g (f.symm_apply_apply v)
  · have hself : (e.continuousLinearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt (Rn n) _ x)).toLinearEquiv =
        LinearEquiv.refl ℝ (Rn n) := by
      apply LinearEquiv.ext
      intro v
      exact tangentCoordChange_self (I := 𝓘(ℝ, Rn n)) (v := v) (mem_extChartAt_source x)
    refine hbw.trans ?_
    rw [hself]
    exact congrArg (fun a : Orientation ℝ (Rn n) (Fin n) ≃ Orientation ℝ (Rn n) (Fin n) =>
      a (oB x)) (Orientation.map_refl (Fin n))
  · change Orientation.map (Fin r) K.toLinearEquiv
      (Orientation.map (Fin r) f.toLinearEquiv (oE w)) = _
    rw [transport_comp]
    have hfg : f.toLinearEquiv.trans K.toLinearEquiv = g.toLinearEquiv := by
      apply LinearEquiv.ext
      intro v
      exact congrArg g (f.symm_apply_apply v)
    rw [hfg]
    exact hew

end XT3PertGen
end
