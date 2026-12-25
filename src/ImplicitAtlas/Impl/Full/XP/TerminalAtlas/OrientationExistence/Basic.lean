import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Model
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Comparison
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Fibres
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue

/-!
# Existence of the virtual orientation sheaf (Pardon, arXiv:1309.2370, Def. 4.1.3)

Assembly of the five parts: normal models, the pointwise line facts (Def. 4.1.1–4.1.2,
A.6.2–A.6.5), the normal comparison laws, the algebraic fibres with their equivariance and
normal squares, and the sheaf glued from these fibres (A.1, A.6).
-/

open ImplicitAtlas.Full ImplicitAtlas.Full.GA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

/-- Every locally orientable implicit atlas over a ring in which the stabilizer orders are
invertible has a virtual orientation sheaf (Pardon, Def. 4.1.3). -/
theorem orientationExists :
    ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R],
      ImplicitAtlas.Full.GA.OrientationExists A R := by
  intro ι _ X _ _ _ d A R _ hU hO
  have hm : NormalModelExistence A :=
    ImplicitAtlas.Full.GA.Impl.OrientationExistence.allNormalModels ι X d A
  have hl : LocalOrientationLineFacts A R := allOrientationLineFacts ι X d A R hU hO
  obtain ⟨u, hf⟩ := allOrientationNormalFacts ι X d A R hU hO hm hl
  obtain ⟨F⟩ := allOrientationFibres ι X d A R hU hO hm hl u hf
  obtain ⟨O, j, hS⟩ := allOrientationGlue ι X d A R hU hO hm hl u hf F
  obtain ⟨hind, heqv, hcomp, hid⟩ := hf
  refine ⟨O, fun I x y p => (j x).trans (F.identify I x y p), hS, ⟨?_, ?_⟩, ?_⟩
  · intro I x y p g p' v w
    exact F.transport I x y p g p' (j x v) w
  · intro I x y p g h v w
    exact F.stabilizer I x y p g h (j x v) w
  · refine ⟨u, hm, hind, heqv, hcomp, hid, ?_⟩
    intro I J h y z x pI pJI c v
    exact F.square I J h y z x pI pJI c (j x v)

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

end
