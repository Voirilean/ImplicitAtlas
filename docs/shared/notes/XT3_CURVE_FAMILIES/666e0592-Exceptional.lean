import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Frame

/-! The exceptional coordinate systems on the topological modification. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {A : Window X}


namespace Frame
variable (B : Frame A E) (j : Bool)

theorem pair_cont {U V W : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    {f : U → V} {g : U → W} {S : Set U} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => (f x,g x)) S :=
  continuousOn_iff_continuous_restrict.mpr
    ((continuousOn_iff_continuous_restrict.mp hf).prod_mk (continuousOn_iff_continuous_restrict.mp hg))

theorem make_cont : ContinuousOn (B.make j) (B.region j) := by
  have hf : ContinuousOn (fun u : Plane E => B.φ.symm (decode j u)) (B.region j) :=
    B.φ.continuousOn_symm.comp (decode_cont j).continuousOn (fun _ h => h.1)
  have hs : ContinuousOn (fun u : Plane E => (sphere j).symm u.2.2) (B.region j) :=
    (sphere j).continuousOn_symm.comp (continuous_snd.snd.continuousOn)
      (fun _ _ => sphere_target j _)
  have hc : ContinuousOn (fun u => (B.make j u).val) (B.region j) :=
    (pair_cont hf hs).congr fun _ h => B.made j h
  exact continuousOn_iff_continuous_restrict.mpr
    ((continuousOn_iff_continuous_restrict.mp hc).subtype_mk (fun u => (B.make j u.val).property))

theorem read_cont : ContinuousOn (B.read j) (near A j) := by
  have hf : ContinuousOn (fun p => B.φ (A.down p)) (near A j) :=
    B.φ.continuousOn.comp A.down_cont.continuousOn
      (fun p h => B.domain (show A.down p ∈ A.inner from h.1).1)
  have hs : ContinuousOn (fun p => sphere j (A.line p)) (near A j) :=
    (sphere j).continuousOn.comp A.line_cont.continuousOn (fun _ h => h.2)
  cases j
  · exact pair_cont hf.fst (pair_cont hf.snd.snd hs)
  · exact pair_cont hf.fst (pair_cont hf.snd.fst hs)

def exceptional : PartialHomeomorph A.T (Plane E) where
  toFun := B.read j
  invFun := B.make j
  source := near A j
  target := B.region j
  map_source' _ := B.read_target j
  map_target' _ := B.make_source j
  left_inv' _ := B.make_read j
  right_inv' _ := B.read_make j
  open_source := near_open j A
  open_target := B.region_open j
  continuousOn_toFun := B.read_cont j
  continuousOn_invFun := B.make_cont j

theorem cover (p : A.T) : p ∈ A.exterior.source ∨ ∃ j, p ∈ (B.exceptional j).source := by
  by_cases h : A.down p ∈ A.centre
  · obtain ⟨k,hk⟩ := sphere_cover (A.line p)
    exact Or.inr ⟨k,A.centre_inner h,hk⟩
  exact Or.inl h

end Frame
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
