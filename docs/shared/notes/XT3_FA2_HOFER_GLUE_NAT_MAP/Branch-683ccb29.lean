import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Track
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold ContDiff Topology

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

variable {m n n' : FloerModelledDatum T p q k δ} {a s t : unitInterval} {ε : ℝ}

/-- A reference splitting on a component of a broken trajectory. -/
structure Branch (m : FloerModelledDatum T p q k δ) extends Track m where
  C : FloerCompactStabilization m
  Q : m.Y →L[ℝ] Aux C.n × m.W
  split : SplitBy (augmented m.op C.L) Q

namespace Branch
variable (X : Branch m)

theorem exists_branch (U : Track m) (C : FloerCompactStabilization m) :
    ∃ X : Branch m, X.toTrack = U ∧ X.C = C := by
  obtain ⟨Q,hQ⟩ := exists_right_inverse m.op m.fredholm C.L C.surj
  exact ⟨⟨U,C,Q,hQ⟩,rfl,rfl⟩

def Small (ε : ℝ) : Prop := ε * ‖X.Q‖ ≤ 1/2

structure At (ε : ℝ) (s : unitInterval) (n : FloerModelledDatum T p q k δ) : Prop where
  toPoint : X.Point s n
  bound : ‖X.op ⟨n.stage.includeData,toPoint.mem⟩ - m.op‖ ≤ ε
  small : X.Small ε

theorem at_of_point (h : X.Point s n) (hc : X.Close ε s) (hs : X.Small ε) : X.At ε s n := by
  obtain ⟨h₁,h₂⟩ := hc
  refine ⟨h,?_,hs⟩
  rw [show (⟨n.stage.includeData,h.mem⟩ : X.V) = ⟨_,h₁⟩ from Subtype.ext h.eq]
  exact h₂

theorem exists_at (hc : X.Close ε s) (hs : X.Small ε) : ∃ n, X.At ε s n := by
  obtain ⟨n,hp,hm⟩ := exists_modelledDatum (X.γ s)
  refine ⟨n, X.at_of_point ⟨?_,hp,hm⟩ hc hs⟩
  rw [includeData_eq_of_path_map _ _ hp hm]
  exact hc.choose

variable {X}

theorem At.near (h : X.At ε s n) :
    ‖X.op ⟨n.stage.includeData,h.toPoint.mem⟩ - m.op‖ * ‖X.Q‖ ≤ 1/2 :=
  (mul_le_mul_of_nonneg_right h.bound (norm_nonneg _)).trans h.small

theorem At.can (h : X.At ε s n) :
    CanCorrect (augmented (X.op ⟨n.stage.includeData,h.toPoint.mem⟩) X.C.L) X.Q :=
  nearly_split X.split h.near

def At.stab (h : X.At ε s n) := X.moveStab X.C h.toPoint.mem h.can

theorem At.stab_eq (h : X.At ε s n) (a : Aux X.C.n) :
    X.leave h.toPoint.mem (h.stab.L a) = X.C.L a :=
  X.moveStab_eq X.C h.toPoint.mem h.can a

theorem At.stab_rep (h : X.At ε s n) (a : Aux X.C.n)
    (η : PlaneCoord → PlaneCoord →L[ℝ] T.E) (hη : m.tgt.rel (X.C.L a) η) :
    n.tgt.rel (h.stab.L a)
      (fun y => (X.tgt n.stage h.toPoint.mem y).toContinuousLinearMap.comp (η y)) :=
  X.leave_rep h.toPoint.mem _ _ hη

theorem At.path_base (h : X.At ε s n) : n.stage.path = m.stage.path :=
  h.toPoint.path.trans (X.path _)

def At.mapK (h : X.At ε s n) {l : ℕ} (hl : l = X.C.n)
    (L : Aux l →ₗ[ℝ] n.Y) (hL : ∀ a, X.C.L (auxCast hl a) = X.leave h.toPoint.mem (L a)) :
    stabilizedKernel n.op L ≃ₗ[ℝ] stabilizedKernel m.op X.C.L :=
  (stabKernelEquiv n.op (X.op ⟨n.stage.includeData,h.toPoint.mem⟩) (X.enter h.toPoint.mem) (X.leave h.toPoint.mem)
    (fun w => by rw [← X.op_comm,ContinuousLinearEquiv.symm_apply_apply]) hl L X.C.L
    (fun a => (hL a).symm)).trans (changeKernel X.split.canCorrect h.can).symm

theorem At.mapK_inv_close (h : X.At ε s n) {l : ℕ} (hl : l = X.C.n)
    (L : Aux l →ₗ[ℝ] n.Y) (hL : ∀ a, X.C.L (auxCast hl a) = X.leave h.toPoint.mem (L a))
    (z : stabilizedKernel m.op X.C.L) :
    let u := ((h.mapK hl L hL).symm z).1
    ‖z.1 - (auxCast hl u.1, X.enter h.toPoint.mem u.2)‖ ≤ 2 * (ε * ‖X.Q‖) * ‖z‖ := by
  let v := proj (augmented (X.op ⟨n.stage.includeData,h.toPoint.mem⟩) X.C.L) X.Q z.1
  change ‖z.1 - (auxCast hl ((auxCast hl).symm v.1),
    X.enter h.toPoint.mem ((X.enter h.toPoint.mem).symm v.2))‖ ≤ _
  rw [LinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,Prod.mk.eta]
  exact (proj_close X.split h.near h.can z).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.bound
      (norm_nonneg _)) (by norm_num)) (norm_nonneg _))

variable (hs : X.At ε s n) (ht : X.At ε t n') (h : ∀ u, X.Close ε (segMap s t u))

def edge (hs : X.At ε s n) (ht : X.At ε t n') (h : ∀ u, X.Close ε (segMap s t u)) :=
  X.link hs.toPoint ht.toPoint (fun u => (h u).choose)

def leg (hs : X.At ε s n) (ht : X.At ε t n') (h : ∀ u, X.Close ε (segMap s t u)) :
    Leg (edge hs ht h) X.C.n where
  L := X.C.L
  D := m.op
  fred := m.fredholm
  Q := X.Q
  split := X.split
  can := fun u => nearly_split X.split
    ((mul_le_mul_of_nonneg_right (h u).choose_spec (norm_nonneg _)).trans hs.small)

end Branch
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
