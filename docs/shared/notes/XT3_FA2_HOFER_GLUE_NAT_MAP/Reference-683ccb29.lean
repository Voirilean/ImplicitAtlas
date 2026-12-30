import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Numbers
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
variable {T : FloerTarget} {p q r : FloerEnd T} {k R R₁ R₂ : ℕ} {δ L : ℝ}
  {B : Band T} {P : FloerRealTransport T} {A : FloerTube q}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction

private theorem castSplit {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i j : ℕ} (h : i = j) (D : W →L[ℝ] Y) (L : Aux i →ₗ[ℝ] Y) (M : Aux j →ₗ[ℝ] Y)
    (hm : ∀ a, M (auxCast h a) = L a) (Q : Y →L[ℝ] Aux i × W)
    (hs : ∀ y, stabilizedValue D L (Q y) = y) :
    ∃ Q' : Y →L[ℝ] Aux j × W, SplitBy (augmented D M) Q' ∧ ‖Q'‖ ≤ ‖Q‖ := by
  subst h
  have he : M = L := LinearMap.ext fun x => by simpa only [auxCast_rfl_apply] using hm x
  subst M
  exact ⟨Q,hs,le_rfl⟩

private theorem castEntry {i j : ℕ} (h : i = j) (x : Aux j) :
    (auxCast h).symm x = castAuxCLM h x := by
  subst h
  apply (auxCast rfl).injective
  rw [LinearEquiv.apply_symm_apply, auxCast_rfl_apply]
  rfl

variable {X : Branch m₁} {Y : Branch m₂} {I : AuxInnerProduct (X.C.n+Y.C.n)}
    {F : FloerTubeDeformFamily m₁ m₂ A A L} {S : FloerStabilization F.d₁}
    {c C U V ε : ℝ}

abbrev fixedJoin (h : S.Matches X.C Y.C I) := castJoin h.1 h.2.1 S.e
abbrev fixedPre (h : S.Matches X.C Y.C I) :=
  refPre F.d₁ X.C.L Y.C.L (fixedJoin (F := F) (X := X) (Y := Y) h) F.transport.entry
abbrev fixedStab (h : S.Matches X.C Y.C I) := F.transport.exit.toLinearMap.comp (coordL h)

theorem fixedJoin_apply (h : S.Matches X.C Y.C I) :
    ∀ a b i, (fixedJoin (F := F) (X := X) (Y := Y) h).toLinearMap (a,b) i = Fin.addCases a b i :=
  castJoin_apply h.1 h.2.1 S.e S.e_apply

theorem fixedStab_apply (h : S.Matches X.C Y.C I) (x : Aux X.C.n × Aux Y.C.n) :
    fixedStab (F := F) (X := X) (Y := Y) h (fixedJoin (F := F) (X := X) (Y := Y) h x) =
      F.transport.exit (S.L₃ (matchAuxJoin S h x)) := by
  change F.transport.exit (coordL h (auxCast (congrArg₂ (· + ·) h.1 h.2.1)
    (S.e ((auxCast h.1).symm x.1,(auxCast h.2.1).symm x.2)))) = _
  rw [coordL_apply,castEntry,castEntry]
  rfl

/-- Quantitative estimates at the single reference diagram. -/
structure Reference (X : Branch m₁) (Y : Branch m₂)
    (I : AuxInnerProduct (X.C.n+Y.C.n)) (F : FloerTubeDeformFamily m₁ m₂ A A L)
    {S : FloerStabilization F.d₁} (h : S.Matches X.C Y.C I)
    (Q : F.transport.Y →L[ℝ] Aux (X.C.n + Y.C.n) × F.transport.W)
    (c C U V ε : ℝ) : Prop where
  split : SplitBy (augmented (conjugated F.d₁.glued.op F.transport.entry F.transport.exit)
    (fixedStab (F := F) (X := X) (Y := Y) h)) Q
  norm : ‖Q‖ ≤ V
  upper : ∀ v : Aux (X.C.n + Y.C.n) × F.transport.W,
    gluedL2NormSq F.d₁ F.l2Full₁ I (v.1,F.transport.entry.symm v.2) ≤ (C * ‖v‖)^2
  lower : ∀ x : X.K × Y.K,
    (c * ‖x‖)^2 ≤ gluedL2NormSq F.d₁ F.l2Full₁ I
      (F.d₁.preglueKernel (fixedJoin (F := F) (X := X) (Y := Y) h) X.C.L Y.C.L x)
  ambient : ∀ u, ‖ambientPre F.d₁ (fixedJoin (F := F) (X := X) (Y := Y) h) F.transport.entry u‖ ≤ U * ‖u‖
  defect : ∀ x, ‖augmented (conjugated F.d₁.glued.op F.transport.entry F.transport.exit)
    (fixedStab (F := F) (X := X) (Y := Y) h) (fixedPre (F := F) (X := X) (Y := Y) h x)‖ ≤ ε * ‖x‖

theorem reference_of_estimates (h : S.Matches X.C Y.C I)
    (Q : F.transport.Y →L[ℝ] Aux (S.n₁+S.n₂) × F.transport.W)
    (hs : ∀ y, stabilizedValue (F.transport.path 0).1 (F.transport.exit.toLinearMap.comp S.L₃) (Q y) = y)
    (hn : ‖Q‖ ≤ V)
    (hu : ∀ a w, gluedL2NormSq F.d₁ F.l2Full₁ I (a,F.transport.entry.symm w) ≤ (C * ‖(a,w)‖)^2)
    (hl : ∀ x : X.K × Y.K, (c * ‖x‖)^2 ≤ gluedL2NormSq F.d₁ F.l2Full₁ I
      (F.d₁.preglueKernel (fixedJoin (F := F) (X := X) (Y := Y) h) X.C.L Y.C.L x))
    (ha : ∀ u, ‖ambientPre F.d₁ (fixedJoin (F := F) (X := X) (Y := Y) h) F.transport.entry u‖ ≤ U * ‖u‖)
    (hd : ∀ x : X.K × Y.K, ‖F.transport.exit (F.d₁.glued.op (F.d₁.preglue (x.1.1.2,x.2.1.2)) +
      S.L₃ (matchAuxJoin S h (x.1.1.1,x.2.1.1)))‖ ≤ ε * ‖x‖) :
    ∃ Q', Reference X Y I F h Q' c C U V ε := by
  rw [F.transport.path.source] at hs
  obtain ⟨Q',hQ',hq⟩ := castSplit (congrArg₂ (· + ·) h.1 h.2.1) _ (F.transport.exit.toLinearMap.comp S.L₃)
    (fixedStab (F := F) (X := X) (Y := Y) h)
    (fun a => congrArg F.transport.exit (coordL_apply h a)) Q hs
  refine ⟨Q',hQ',hq.trans hn,fun v => hu v.1 v.2,hl,ha,?_⟩
  intro x
  change ‖fixedStab (F := F) (X := X) (Y := Y) h
      (fixedJoin (F := F) (X := X) (Y := Y) h (x.1.1.1,x.2.1.1)) +
    F.transport.exit (F.d₁.glued.op (F.transport.entry.symm (F.transport.entry
      (F.d₁.preglue (x.1.1.2,x.2.1.2)))))‖ ≤ _
  rw [fixedStab_apply (F := F) (X := X) (Y := Y) h, F.transport.entry.symm_apply_apply,
    add_comm, ← map_add]
  exact hd x

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
