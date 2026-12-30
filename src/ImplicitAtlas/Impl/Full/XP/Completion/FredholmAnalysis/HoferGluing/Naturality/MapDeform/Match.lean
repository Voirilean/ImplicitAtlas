import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Align
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Casts
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
variable {T : FloerTarget} {p q r : FloerEnd T} {k R R₁ R₂ : ℕ} {δ L : ℝ}
  {B : Band T} {P : FloerRealTransport T} {A : FloerTube q}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {d : FloerGluingDiagram m₁ m₂} {X : Branch m₁} {Y : Branch m₂} {Z : Track d.glued}
  {z : unitInterval → FloerStage T q q k δ 0} {a : unitInterval}
  {n₁ : FloerModelledDatum T p q k δ} {n₂ : FloerModelledDatum T q r k δ}
  {e : FloerGluingDiagram n₁ n₂} {t : unitInterval}
  {ε : ℝ} {h₁ : X.At ε t n₁} {h₂ : Y.At ε t n₂} {h₃ : Z.Point t e.glued}
  {I : AuxInnerProduct (X.C.n+Y.C.n)}
  {S : FloerStabilization d} {R' : FloerStabilization e}

theorem Aligned.stab_glued (J : Aligned h₁.toPoint h₂.toPoint h₃)
    (h : S.Matches X.C Y.C I) (h' : R'.Matches h₁.stab h₂.stab I)
    (u : Aux (X.C.n + Y.C.n)) : Z.leave h₃.mem (coordL h' u) = coordL h u := by
  let E := castJoin h.1 h.2.1 S.e
  have hE := castJoin_apply h.1 h.2.1 S.e S.e_apply
  obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective u
  obtain ⟨η,hη⟩ := m₁.tgt.isRealization.exists_rep (X.C.L x)
  obtain ⟨θ,hθ⟩ := m₂.tgt.isRealization.exists_rep (Y.C.L y)
  obtain ⟨ζ,hζ,hb⟩ := (coordL_glued h E hE).2.2 x y η θ hη hθ
  obtain ⟨ζ',hζ',hc⟩ := (coordL_glued h' E hE).2.2 x y _ _
    (h₁.stab_rep _ _ hη) (h₂.stab_rep _ _ hθ)
  apply (Z.leave h₃.mem).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have hz := Z.leave_rep h₃.mem _ _ hζ
  exact e.glued.tgt.rel_injective
    (e.glued.tgt.ae_rep _ _ _ hζ' (J.forms η θ ζ ζ' hb hc)
      (e.glued.tgt.isRealization.rep_mem _ _ hz)) hz

theorem Aligned.stab_exit (J : Aligned h₁.toPoint h₂.toPoint h₃)
    (h : S.Matches X.C Y.C I) (h' : R'.Matches h₁.stab h₂.stab I)
    (u : Aux (R'.n₁ + R'.n₂)) :
    coordL h (auxCast (congrArg₂ (· + ·) h'.1 h'.2.1) u) = Z.leave h₃.mem (R'.L₃ u) := by
  rw [← J.stab_glued h h',coordL_apply]

theorem Branch.At.stab_exit (h : X.At ε t n₁)
    {l : ℕ} (hl : l = X.C.n) {M : Aux l →ₗ[ℝ] n₁.Y} (he : HEq M h.stab.L) (a : Aux l) :
    X.C.L (auxCast hl a) = X.leave h.toPoint.mem (M a) := by
  exact (h.stab_eq (auxCast hl a)).symm.trans (congrArg (X.leave h.toPoint.mem) (auxCast_apply_eq hl he a))

def ambientPre {n m : ℕ} (d : FloerGluingDiagram m₁ m₂)
    (E : (Aux n × Aux m) ≃ₗ[ℝ] Aux (n+m)) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : d.glued.W ≃L[ℝ] W) :
    ((Aux n × m₁.W) × (Aux m × m₂.W)) →ₗ[ℝ] Aux (n+m) × W where
  toFun x := (E (x.1.1,x.2.1), f (d.preglue (x.1.2,x.2.2)))
  map_add' x y := by
    exact Prod.ext (map_add E (x.1.1,x.2.1) (y.1.1,y.2.1))
      (map_add (f.toLinearMap.comp d.preglue) (x.1.2,x.2.2) (y.1.2,y.2.2))
  map_smul' a x := by
    exact Prod.ext (map_smul E a (x.1.1,x.2.1))
      (map_smul (f.toLinearMap.comp d.preglue) a (x.1.2,x.2.2))

def refPre {n m : ℕ} (d : FloerGluingDiagram m₁ m₂)
    (L₁ : Aux n →ₗ[ℝ] m₁.Y) (L₂ : Aux m →ₗ[ℝ] m₂.Y)
    (E : (Aux n × Aux m) ≃ₗ[ℝ] Aux (n+m)) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : d.glued.W ≃L[ℝ] W) :
    (stabilizedKernel m₁.op L₁ × stabilizedKernel m₂.op L₂) →ₗ[ℝ] Aux (n+m) × W :=
  (ambientPre d E f).comp ((LinearMap.ker (augmented m₁.op L₁).toLinearMap).subtype.prodMap
    (LinearMap.ker (augmented m₂.op L₂).toLinearMap).subtype)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
