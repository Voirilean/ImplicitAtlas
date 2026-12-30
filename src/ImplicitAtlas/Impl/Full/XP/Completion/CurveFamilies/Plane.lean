import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Incidence

/-! Two charts of the incidence surface. The coordinates are base, pivot, slope.
In the infinity chart the old moving mark parameter is the product of pivot and slope. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

variable {E : Type}

abbrev Plane (E : Type) := E × ℂ × ℂ

def sphere (j : Bool) : PartialHomeomorph RiemannSphere ℂ :=
  if j then chartInf else chart0

theorem sphere_atlas (j : Bool) : sphere j ∈ atlas ℂ RiemannSphere := by
  cases j
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ rfl

theorem sphere_target (j : Bool) (s : ℂ) : s ∈ (sphere j).target := by
  cases j
  · exact trivial
  · simp [sphere,chartInf,chart0,PartialHomeomorph.trans_target]

theorem sphere_cover (s : RiemannSphere) : ∃ j, s ∈ (sphere j).source := by
  by_cases h : s = OnePoint.infty
  · subst s
    exact ⟨true,(mem_chartInf_source _).mpr (OnePoint.infty_ne_coe _)⟩
  exact ⟨false,(mem_chart0_source _).mpr h⟩

def encode (j : Bool) (t : Plane E) (s : RiemannSphere) : Plane E :=
  (t.1,if j then t.2.1 else t.2.2,sphere j s)

def decode (j : Bool) (u : Plane E) : Plane E :=
  (u.1, if j then (u.2.1,u.2.2 * u.2.1) else (u.2.2 * u.2.1,u.2.1))

theorem decode_inc (j : Bool) (u : Plane E) :
    inc (decode j u).2.1 (decode j u).2.2 ((sphere j).symm u.2.2) := by
  have h := (sphere j).map_target (sphere_target j u.2.2)
  have e := (sphere j).right_inv (sphere_target j u.2.2)
  cases j
  · apply (inc_chart h).mpr
    exact congrArg (fun z => z * u.2.1) e.symm
  · apply (inc_inf h).mpr
    exact congrArg (fun z => z * u.2.1) e.symm

theorem decode_encode (j : Bool) (t : Plane E) (s : RiemannSphere)
    (hs : s ∈ (sphere j).source) (he : inc t.2.1 t.2.2 s) : decode j (encode j t s) = t := by
  cases j
  · exact Prod.ext rfl (Prod.ext ((inc_chart hs).mp he).symm rfl)
  · exact Prod.ext rfl (Prod.ext rfl ((inc_inf hs).mp he).symm)

theorem encode_decode (j : Bool) (u : Plane E) :
    encode j (decode j u) ((sphere j).symm u.2.2) = u := by
  have h := (sphere j).right_inv (sphere_target j u.2.2)
  cases j <;> exact Prod.ext rfl (Prod.ext rfl h)

theorem decode_cont [TopologicalSpace E] (j : Bool) : Continuous (decode (E := E) j) := by
  have hf : Continuous (fun p : Plane E => p.1) := continuous_fst
  have hx : Continuous (fun p : Plane E => p.2.1) := continuous_snd.fst
  have hy : Continuous (fun p : Plane E => p.2.2) := continuous_snd.snd
  cases j
  · exact hf.prod_mk ((hy.mul hx).prod_mk hx)
  · exact hf.prod_mk (hx.prod_mk (hy.mul hx))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
