import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Assemble
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Estimate
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 260000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
variable {T : FloerTarget} {p q r : FloerEnd T} {k R R₁ R₂ : ℕ} {δ L : ℝ}
  {B : Band T} {P : FloerRealTransport T} {A : FloerTube q}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
  {X : Branch m₁} {Y : Branch m₂}
  {F : FloerTubeDeformFamily m₁ m₂ A A L} {Z : Track F.d₁.glued}
  {z : unitInterval → FloerStage T q q k δ 0} {a : unitInterval}
  {n₁ : FloerModelledDatum T p q k δ} {n₂ : FloerModelledDatum T q r k δ}
  {e : FloerGluingDiagram n₁ n₂} {t : unitInterval}
  {c C U V ε ρ : ℝ} {h₁ : X.At ε t n₁} {h₂ : Y.At ε t n₂} {h₃ : Z.Point t e.glued}
  {I : AuxInnerProduct (X.C.n+Y.C.n)}
  {S : FloerStabilization F.d₁} {R' : FloerStabilization e}
  {h : S.Matches X.C Y.C I}
  {Q : F.transport.Y →L[ℝ] Aux (X.C.n + Y.C.n) × F.transport.W}
  {n₁' : FloerModelledDatum T p q k δ} {n₂' : FloerModelledDatum T q r k δ}
  {e' : FloerGluingDiagram n₁' n₂'} {t' : unitInterval}
  {h₁' : X.At ε t' n₁'} {h₂' : Y.At ε t' n₂'} {h₃' : Z.Point t' e'.glued}
  {S₀ : FloerStabilization e} {S₁ : FloerStabilization e'}
  {κ₀ : Broken S₀ ≃ₗ[ℝ] stabilizedKernel e.glued.op S₀.L₃}
  {κ₁ : Broken S₁ ≃ₗ[ℝ] stabilizedKernel e'.glued.op S₁.L₃}

local notation "D₀" => conjugated F.d₁.glued.op F.transport.entry F.transport.exit
local notation "g₀" => fixedPre (F := F) (X := X) (Y := Y) h
local notation "L₀" => fixedStab (F := F) (X := X) (Y := Y) h

/-- The three transports are built on the same segment. At both endpoints the
auxiliary coordinates are related by the prescribed casts. -/
theorem Reference.bridge (H : Reference X Y I F h Q c C U V ε)
    (ha : Allows c C U V (max ‖X.Q‖ ‖Y.Q‖) ε ρ)
    (J : Joined (d := F.d₁) B P A L X.toTrack Y.toTrack Z z a)
    (hg : Good B P F.d₁.glued.stage.path)
    (hs : ∀ u, Admissible B X.toTrack Y.toTrack ε (segMap t t' u))
    (hc : ∀ u, Scaled Z F.transport.entry F.transport.exit ρ (segMap t t' u))
    (hn : Near B Z.center.map e.glued.stage.map)
    (hn' : Near B Z.center.map e'.glued.stage.map)
    (j : Aligned (d := F.d₁) h₁.toPoint h₂.toPoint h₃)
    (j' : Aligned (d := F.d₁) h₁'.toPoint h₂'.toPoint h₃')
    (h₀ : S₀.Matches h₁.stab h₂.stab I) (hl : e.L2Sub = ⊤) (hk : S₀.Glued κ₀)
    (h₀' : S₁.Matches h₁'.stab h₂'.stab I) (hl' : e'.L2Sub = ⊤) (hk' : S₁.Glued κ₁) :
    ∃ (T₁ : FloerTransport n₁ n₁') (T₂ : FloerTransport n₂ n₂')
      (T₃ : FloerTransport e.glued e'.glued),
      Nonempty (FloerGluingKernelFamily e S₀ κ₀ e' S₁ κ₁ T₁ T₂ T₃) := by
  have hm := fun u => (J.mem _ (hs u).2.2.1 (hs u).2.2.2).2
  let T₃ := renorm (Z.link h₃ h₃' hm) F.transport.entry F.transport.exit
  have hd (u : unitInterval) : ‖(show F.transport.W →L[ℝ] F.transport.Y from (T₃.path u).1) - D₀‖ ≤ ρ := hc u (hm u)
  let B₁ := Branch.leg h₁ h₁' (fun u => (hs u).1)
  let B₂ := Branch.leg h₂ h₂' (fun u => (hs u).2.1)
  have hf : fredholmCondition D₀ := by
    have h' := (F.transport.path 0).2
    rw [F.transport.path.source] at h'
    exact h'
  let B₃ : Leg T₃ (X.C.n+Y.C.n) :=
    { L := L₀, D := D₀, fred := hf, Q := Q, split := H.split,
      can := fun u => nearly_split H.split (ha.ratio (norm_nonneg _) (hd u) (norm_nonneg _) H.norm) }
  have E : Ends S₀ S₁ B₁ B₂ B₃ :=
    ⟨h₀.1,h₀.2.1,h₀'.1,h₀'.2.1,
      h₁.stab_exit h₀.1 h₀.2.2.1,h₂.stab_exit h₀.2.1 h₀.2.2.2.1,
      fun x => congrArg F.transport.exit (j.stab_exit h h₀ x),
      h₁'.stab_exit h₀'.1 h₀'.2.2.1,h₂'.stab_exit h₀'.2.1 h₀'.2.2.2.1,
      fun x => congrArg F.transport.exit (j'.stab_exit h h₀' x)⟩
  refine ⟨_,_,T₃,assemble E hk hk' hl hl' I
    (auxCast_inner_eq _ h₀.2.2.2.2) (auxCast_inner_eq _ h₀'.2.2.2.2) g₀ ?_ ?_⟩
  · have he : E.source = brokenCoords h₀ := by
      apply LinearEquiv.ext
      intro x
      rfl
    rw [he]
    exact H.endpoint ha J hg hn j h₀ hl (hd 0)
  · have he : E.target = brokenCoords h₀' := by
      apply LinearEquiv.ext
      intro x
      rfl
    rw [he]
    exact H.endpoint ha J hg hn' j' h₀' hl' (hd 1)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
