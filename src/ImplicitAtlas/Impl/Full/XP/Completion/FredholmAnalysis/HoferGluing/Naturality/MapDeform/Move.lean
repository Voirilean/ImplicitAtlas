import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Match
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
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev Branch.K (X : Branch m₁) := stabilizedKernel m₁.op X.C.L

def brokenCoords (h : R'.Matches h₁.stab h₂.stab I) :
    Broken R' ≃ₗ[ℝ] X.K × Y.K :=
  prodLE (h₁.mapK h.1 R'.L₁ (h₁.stab_exit h.1 h.2.2.1))
    (h₂.mapK h.2.1 R'.L₂ (h₂.stab_exit h.2.1 h.2.2.2.1))

def placed (h : R'.Matches h₁.stab h₂.stab I) (x : Broken R') :
    (Aux X.C.n × m₁.W) × (Aux Y.C.n × m₂.W) :=
  ((auxCast h.1 x.1.1.1,X.enter h₁.toPoint.mem x.1.1.2),
    (auxCast h.2.1 x.2.1.1,Y.enter h₂.toPoint.mem x.2.1.2))

theorem Aligned.move_pre (J : Aligned h₁.toPoint h₂.toPoint h₃)
    (h : R'.Matches h₁.stab h₂.stab I) (f : d.glued.W ≃L[ℝ] W)
    (E : (Aux X.C.n × Aux Y.C.n) ≃ₗ[ℝ] Aux (X.C.n + Y.C.n))
    (hE : ∀ a b i, E.toLinearMap (a,b) i = Fin.addCases a b i)
    (x : X.K × Y.K) :
    movingPre (n := X.C.n + Y.C.n) (congrArg₂ (· + ·) h.1 h.2.1) ((Z.enter h₃.mem).trans f) (brokenCoords h) x =
      ambientPre d E f (placed h ((brokenCoords h).symm x)) := by
  let u := ((brokenCoords h).symm x).1.1
  let v := ((brokenCoords h).symm x).2.1
  refine Prod.ext (auxCast_addCases h.1 h.2.1 R'.e R'.e_apply E hE u.1 v.1) ?_
  have he := J.preglue (X.enter h₁.toPoint.mem u.2) (Y.enter h₂.toPoint.mem v.2)
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply] at he
  exact congrArg f he

theorem placed_close (h : R'.Matches h₁.stab h₂.stab I)
    {b : ℝ} (hb₁ : 2 * (ε * ‖X.Q‖) ≤ b) (hb₂ : 2 * (ε * ‖Y.Q‖) ≤ b)
    (hε : 0 < ε) (x : X.K × Y.K) :
    ‖(x.1.1,x.2.1) - placed h ((brokenCoords h).symm x)‖ ≤ b * ‖x‖ := by
  have hb : 0 ≤ b := le_trans (by positivity) hb₁
  refine max_le ?_ ?_
  · exact (h₁.mapK_inv_close h.1 R'.L₁ (h₁.stab_exit h.1 h.2.2.1) x.1).trans
      (mul_le_mul hb₁ (norm_fst_le x) (norm_nonneg _) hb)
  · exact (h₂.mapK_inv_close h.2.1 R'.L₂ (h₂.stab_exit h.2.1 h.2.2.2.1) x.2).trans
      (mul_le_mul hb₂ (norm_snd_le x) (norm_nonneg _) hb)

theorem Aligned.move_error (J : Aligned h₁.toPoint h₂.toPoint h₃)
    (h : R'.Matches h₁.stab h₂.stab I) (f : d.glued.W ≃L[ℝ] W)
    (E : (Aux X.C.n × Aux Y.C.n) ≃ₗ[ℝ] Aux (X.C.n + Y.C.n))
    (hE : ∀ a b i, E.toLinearMap (a,b) i = Fin.addCases a b i)
    {b C : ℝ} (hb₁ : 2 * (ε * ‖X.Q‖) ≤ b) (hb₂ : 2 * (ε * ‖Y.Q‖) ≤ b)
    (hε : 0 < ε) (hC : 0 ≤ C) (hn : ∀ u, ‖ambientPre d E f u‖ ≤ C * ‖u‖)
    (x : X.K × Y.K) :
    ‖refPre d X.C.L Y.C.L E f x -
      movingPre (n := X.C.n + Y.C.n) (congrArg₂ (· + ·) h.1 h.2.1) ((Z.enter h₃.mem).trans f) (brokenCoords h) x‖ ≤
      C * (b * ‖x‖) := by
  rw [J.move_pre h f E hE]
  change ‖ambientPre d E f (x.1.1,x.2.1) - ambientPre d E f _‖ ≤ _
  rw [← map_sub]
  exact (hn _).trans (mul_le_mul_of_nonneg_left (placed_close h hb₁ hb₂ hε x) hC)
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
