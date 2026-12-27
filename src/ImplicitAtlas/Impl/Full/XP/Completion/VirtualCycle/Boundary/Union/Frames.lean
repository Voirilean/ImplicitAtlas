import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.SideL
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.SideR

/-!
# The frames of a disjoint union (Pardon, arXiv:1309.2370v6, Lemma 5.2.3)

`e''` is the frame of the part containing the point, followed by the identification of the
orientation line of the chart of the part with that of the chart of the union.
-/

open CategoryTheory TopologicalSpace Topology Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {ι : Type} [DecidableEq ι]
  {d : ℤ} {lab : GA.Labels.{0,0} ι} {P : GA.PreAtlas X lab} {Q : GA.PreAtlas Y lab}
  {hP : P.Valid d} {hQ : Q.Valid d} (hU : (P.union Q).Valid d)
  {R : Type} [CommRing R] {O : OrientationSystem X R} {O' : OrientationSystem Y R}
  (e : ChartIdentification (SA hP) R O) (e' : ChartIdentification (SA hQ) R O')

def unionFrames : ChartIdentification (CU hU) R (unionSystem O O') :=
  fun I x y p =>
    match x, y, p with
    | Sum.inl x, ⟨Sum.inl a, ha⟩, p =>
      (fiberFst O O' x).trans
        ((e I x ⟨a, ha⟩ ((GA.foot_sum_inl P.transitions Q.transitions a ((SA hP).base x)).1 p)).trans
          (LinearEquiv.arrowCongr (LinearEquiv.refl R (ObsLine lab I R))
            (Fst.kappa (hP := hP) hU R I ⟨a, ha⟩)))
    | Sum.inr y, ⟨Sum.inr b, hb⟩, p =>
      (fiberSnd O O' y).trans
        ((e' I y ⟨b, hb⟩ ((GA.foot_sum_inr P.transitions Q.transitions b ((SA hQ).base y)).1 p)).trans
          (LinearEquiv.arrowCongr (LinearEquiv.refl R (ObsLine lab I R))
            (Snd.kappa (hQ := hQ) hU R I ⟨b, hb⟩)))
    | Sum.inl _, ⟨Sum.inr _, _⟩, p =>
      (GA.not_foot_sum_inr_inl P.transitions Q.transitions _ _ p).elim
    | Sum.inr _, ⟨Sum.inl _, _⟩, p =>
      (GA.not_foot_sum_inl_inr P.transitions Q.transitions _ _ p).elim

theorem unionFrames_fst (I : Finset ι) (x : X) (y : (SA hP).Regular I)
    (p : GA.Foot (SA hP).transitions ∅ I y.val ((SA hP).base x))
    (p' : GA.Foot (CU hU).transitions ∅ I (Fst.g hU I y).val ((CU hU).base (Sum.inl x)))
    (s : (unionSystem O O').fiber (Sum.inl x)) (w : ObsLine lab I R) :
    unionFrames hU e e' I (Sum.inl x) (Fst.g hU I y) p' s w =
      Fst.kappa hU R I y (e I x y p (fiberFst O O' x s) w) := rfl

theorem unionFrames_snd (I : Finset ι) (x : Y) (y : (SA hQ).Regular I)
    (p : GA.Foot (SA hQ).transitions ∅ I y.val ((SA hQ).base x))
    (p' : GA.Foot (CU hU).transitions ∅ I (Snd.g hU I y).val ((CU hU).base (Sum.inr x)))
    (s : (unionSystem O O').fiber (Sum.inr x)) (w : ObsLine lab I R) :
    unionFrames hU e e' I (Sum.inr x) (Snd.g hU I y) p' s w =
      Snd.kappa hU R I y (e' I x y p (fiberSnd O O' x s) w) := rfl

theorem sheaf_union (he : SheafIdentification (SA hP) R O e)
    (he' : SheafIdentification (SA hQ) R O' e') :
    SheafIdentification (CU hU) R (unionSystem O O') (unionFrames hU e e') := by
  intro I S hS
  constructor
  · intro s hs z0
    rcases hz : z0.1.base with x | x
    · exact Fst.sheaf_forward_part hU e (unionFrames hU e e') (unionFrames_fst hU e e') he I S hS
        s hs z0 ⟨x, hz.symm⟩
    · exact Snd.sheaf_forward_part hU e' (unionFrames hU e e') (unionFrames_snd hU e e') he' I S
        hS s hs z0 ⟨x, hz.symm⟩
  · intro t ht z0
    rcases hz : z0.1.base with x | x
    · exact Fst.sheaf_backward_part hU e (unionFrames hU e e') (unionFrames_fst hU e e') he I S hS
        t ht z0 ⟨x, hz.symm⟩
    · exact Snd.sheaf_backward_part hU e' (unionFrames hU e e') (unionFrames_snd hU e e') he' I S
        hS t ht z0 ⟨x, hz.symm⟩

theorem equivariant_union (he : EquivariantIdentification (SA hP) R O e)
    (he' : EquivariantIdentification (SA hQ) R O' e') :
    EquivariantIdentification (CU hU) R (unionSystem O O') (unionFrames hU e e') := by
  constructor
  · intro I x y p γ p' v w
    rcases x with x | x
    · exact Fst.equivariantTransport_part hU e (unionFrames hU e e') (unionFrames_fst hU e e') he
        I x y p γ p' v w
    · exact Snd.equivariantTransport_part hU e' (unionFrames hU e e') (unionFrames_snd hU e e') he'
        I x y p γ p' v w
  · intro I x y p γ h v w
    rcases x with x | x
    · exact Fst.equivariantStabilizer_part hU e (unionFrames hU e e') (unionFrames_fst hU e e') he
        I x y p γ h v w
    · exact Snd.equivariantStabilizer_part hU e' (unionFrames hU e e') (unionFrames_snd hU e e')
        he' I x y p γ h v w

theorem normal_union (he : NormalCompatible (SA hP) R O e)
    (he' : NormalCompatible (SA hQ) R O' e') :
    NormalCompatible (CU hU) R (unionSystem O O') (unionFrames hU e e') := by
  obtain ⟨uA, hexA, _, _, _, _, compatA⟩ := he
  obtain ⟨uB, hexB, _, _, _, _, compatB⟩ := he'
  let uC : NormalComparisonLaws (CU hU) R :=
    ⟨ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
        ι (X ⊕ Y) d (CU hU) R,
      ImplicitAtlas.Full.GA.Impl.Comparison.extension_bijective_of_rankOne (CU hU) R _
        (ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks ι (X ⊕ Y) d (CU hU) R).1⟩
  refine ⟨uC, ImplicitAtlas.Full.GA.Impl.OrientationExistence.normalModelExistence (CU hU),
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_independent (CU hU) R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_equivariant (CU hU) R,
    ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_comp (CU hU) R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_identity (CU hU) R, ?_⟩
  intro I J h y z x pI pJI c v
  rcases x with x | x
  · exact Fst.normal_part hU e (unionFrames hU e e') (unionFrames_fst hU e e') uA hexA compatA uC
      (ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_independent (CU hU) R)
      I J h y z x pI pJI c v _
  · exact Snd.normal_part hU e' (unionFrames hU e e') (unionFrames_snd hU e e') uB hexB compatB uC
      (ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_independent (CU hU) R)
      I J h y z x pI pJI c v _

theorem compatible_union (he : CompatibleIdentification (SA hP) R O e)
    (he' : CompatibleIdentification (SA hQ) R O' e') :
    CompatibleIdentification (CU hU) R (unionSystem O O') (unionFrames hU e e') :=
  ⟨sheaf_union hU e e' he.1 he'.1, equivariant_union hU e e' he.2.1 he'.2.1,
    normal_union hU e e' he.2.2 he'.2.2⟩

theorem framesAlong_fst (g : ∀ I, C((SA hP).Regular I, (CU hU).Regular I))
    (hg : ∀ I (y : (SA hP).Regular I), (g I y).val = Sum.inl y.val) :
    FramesAlong (SA hP) (CU hU) R rfl O (unionSystem O O') e (unionFrames hU e e') inl
      (thetaFst O O') g := by
  obtain rfl : g = fun I => Fst.g (hP := hP) hU I :=
    funext fun I => ContinuousMap.ext fun y => Subtype.ext (hg I y)
  intro I inj hbd hn x y p p' U hUm a w
  have h1 := unionFrames_fst hU e e' I x y p p'
    (HA.openGerm (unionSystem O O').openModule U (Sum.inl x) hUm a) w
  rw [fiberFst_openGerm] at h1
  exact h1.symm

theorem framesAlong_snd (g : ∀ I, C((SA hQ).Regular I, (CU hU).Regular I))
    (hg : ∀ I (y : (SA hQ).Regular I), (g I y).val = Sum.inr y.val) :
    FramesAlong (SA hQ) (CU hU) R rfl O' (unionSystem O O') e' (unionFrames hU e e') inr
      (thetaSnd O O') g := by
  obtain rfl : g = fun I => Snd.g (hQ := hQ) hU I :=
    funext fun I => ContinuousMap.ext fun y => Subtype.ext (hg I y)
  intro I inj hbd hn x y p p' U hUm a w
  have h1 := unionFrames_snd hU e e' I x y p p'
    (HA.openGerm (unionSystem O O').openModule U (Sum.inr x) hUm a) w
  rw [fiberSnd_openGerm] at h1
  exact h1.symm

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union

end
