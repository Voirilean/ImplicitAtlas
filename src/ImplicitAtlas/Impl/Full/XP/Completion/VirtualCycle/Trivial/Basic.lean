import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement

/-!
# Pardon §4.2, Def. 4.2.1 · compatibility with the PhaseOne deformation spaces

Over the trivial-group atlas `GA.ofTrivial B` the deformation space of Def. 4.2.1 is the
PhaseOne deformation space of `B`: the only difference is that the obstruction vector is indexed
by `Finset.univ` rather than by the index type.  The structure maps (4.2.1) agree on the nose.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Trivial

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  [Fintype ι] {d : ℤ} (B : ImplicitAtlas.Atlas X ι d)

/-- The deformation spaces of `GA.ofTrivial B` and of `B` are homeomorphic, by reindexing the
obstruction vector along `Finset.univ`. -/
def deformHomeomorph (I J : Finset ι) :
    ↥(deform (GA.ofTrivial B) I J) ≃ₜ ↥(ImplicitAtlas.deformation B I J) where
  toFun p := ⟨(fun a => p.val.1 ⟨a, Finset.mem_univ a⟩, p.val.2.1, p.val.2.2), p.property⟩
  invFun q := ⟨(fun a => q.val.1 a.val, q.val.2.1, q.val.2.2), q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prod_mk (continuous_pi fun a => ?_)
      (continuous_snd.comp continuous_subtype_val)) _
    exact (continuous_apply (⟨a, Finset.mem_univ a⟩ : ↥(Finset.univ : Finset ι))).comp
      (continuous_fst.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prod_mk (continuous_pi fun a => ?_)
      (continuous_snd.comp continuous_subtype_val)) _
    exact (continuous_apply a.val).comp (continuous_fst.comp continuous_subtype_val)

theorem proved : TrivialCompatStatement B := by
  intro I J I' J' h g k
  refine ⟨deformHomeomorph B I J, deformHomeomorph B I' J', ?_⟩
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rfl

#print axioms proved

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Trivial
end
