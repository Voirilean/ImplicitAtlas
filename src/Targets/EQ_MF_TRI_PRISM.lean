import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFTriPrism.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_TRI_PRISM :
  ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
    ∀ (φ : simplexFaceIndex.Hom Y.toFaceIndex), φ.Valid →
      let Fac := fun i => {s : Y.toFaceIndex.face i //
        (Y.obj (Y.child i s)).topDim + 1 = (Y.obj i).topDim}
      ∃ (r : I → I) (e : ∀ i, PLEquiv (Y.obj (r i)).emb
        (fun z : Y.toFaceIndex.cell i × unitInterval =>
          (Fin.cons (z.2.val : ℝ) ((Y.obj i).emb z.1) : Euc ((Y.obj i).amb + 1)))),
        ∀ i, (Y.obj (r i)).topDim = (Y.obj i).topDim + 1 ∧
          ∃ (b : Fac (r i)) (side : Fac i ↪ Fac (r i)),
            b ∉ Set.range side ∧
            (∃ h : Y.child (r i) b.val = i,
              ∀ x, (e i).toEquiv (Y.incl (r i) b.val x) =
                (cast (congrArg Y.toFaceIndex.cell h) x, 0)) ∧
            (∀ s : Fac i, ∃ h : Y.child (r i) (side s).val = r (Y.child i s.val),
              ∀ x,
                let y := (e (Y.child i s.val)).toEquiv (cast (congrArg Y.toFaceIndex.cell h) x)
                (e i).toEquiv (Y.incl (r i) (side s).val x) = (Y.incl i s.val y.1, y.2)) ∧
            (let cap := fun t : Fac (r i) => t ≠ b ∧ t ∉ Set.range side
             (∀ t, cap t → Y.child (r i) t.val ∈ Set.range φ.toFun) ∧
             (i ∈ Set.range φ.toFun →
               (∃! t, cap t) ∧
               ∀ t, cap t → ∃ h : Y.child (r i) t.val = i,
                 ∀ x, (e i).toEquiv (Y.incl (r i) t.val x) =
                   (cast (congrArg Y.toFaceIndex.cell h) x, 1))) :=
  @ImplicitAtlas.Full.EQ.MFTriPrism.proved
