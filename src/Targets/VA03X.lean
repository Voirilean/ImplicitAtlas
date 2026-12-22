import ImplicitAtlas.Specs.Full.VA.AdjoinObstructions

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (A : GA.Atlas X ι d) (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (p : ↥(deform (A.restrict S g) I J)) (v : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ)) (K : KSet X) :
    extendDeformation A S g I J e (p,v) ∈ supp A (GA.upSet S I) (GA.upSet S J) K ↔
      p ∈ supp (A.restrict S g) I J K ∧ v = 0 := by
  exact extendDeformation_supp A S g I J e p v K
example (A : GA.Atlas X ι d) (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (p : ↥(deform (A.restrict S g) I J)) (v : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ)) :
    extendDeformation A S g I J e (p,v) ∈ boundaryPart A (GA.upSet S I) (GA.upSet S J) ↔
      p ∈ boundaryPart (A.restrict S g) I J := by
  exact extendDeformation_boundary A S g I J e p v
example (A : GA.Atlas X ι d) (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (p : ↥(deform (A.restrict S g) I J)) (v : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ)) :
    GA.eCompl A.lab (Finset.subset_univ (GA.upSet S Finset.univ))
      (extendDeformation A S g I J e (p,v)).val.1 = v := by
  exact extendDeformation_compl A S g I J e p v
example (A : GA.Atlas X ι d) (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (p : ↥(deform (A.restrict S g) I J)) (v : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ)) (a : ↥S) :
    (extendDeformation A S g I J e (p,v)).val.1 ⟨a.val, Finset.mem_univ _⟩ =
      p.val.1 ⟨a, Finset.mem_univ _⟩ := by
  exact extendDeformation_old A S g I J e p v a
example (A : GA.Atlas X ι d) (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (p : ↥(deform (A.restrict S g) I J)) (v : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ)) (a : ι) (ha : a ∉ S) :
    (extendDeformation A S g I J e (p,v)).val.2.1 a = 0 := by
  exact extendDeformation_time A S g I J e p v a ha
example (A : GA.Atlas X ι d) (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (p : ↥(deform (A.restrict S g) I J)) (v : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ)) :
    (extendDeformation A S g I J e (p,v)).val.2.2 = p.val.2.2 := by
  exact extendDeformation_chart A S g I J e p v

end ImplicitAtlas.Full.VA
end
