import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverQuotConnected
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSpare

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n d : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {T : Type} [TopologicalSpace T]
    (g : LiftedSite C D → PartialHomeomorph ℂ T)

abbrev reserve :=
  spare (exponent C D) (fun k => limitRadius C k.1) g

abbrev island (k : LiftedSite C D) :=
  g k '' closedCap (exponent C D k) (limitRadius C k.1/2)

theorem speed_ge (D : Decoration C d) (k : LiftedSite C D) : 0 < exponent C D k :=
  degreeAt_pos _ _

theorem radius_ge (D : Decoration C d) (k : LiftedSite C D) : 0 < limitRadius C k.1 :=
  C.H.pos.trans_le (radius_bounds C k.1).1

theorem origin_in (k : LiftedSite C D) : g k 0 ∈ island C g k := by
  refine ⟨0,?_,rfl⟩
  change ‖(0 : ℂ) ^ exponent C D k‖ ≤ limitRadius C k.1/2
  rw [zero_pow (speed_ge C D k).ne',norm_zero]
  exact (half_pos (radius_ge C D k)).le

theorem not_reserved (k : LiftedSite C D) {x : T} (hx : x ∈ island C g k) :
    x ∉ reserve C g := fun h => h (mem_iUnion.mpr ⟨k,hx⟩)

theorem shift_degree (D : Decoration C d) (j : Fin C.m × Fin d) :
    exponent C D (schifferIndex C D j) = 1 := degree_one j.2

theorem shift_island (j : Fin C.m × Fin d) :
    island C g (schifferIndex C D j) =
      g (schifferIndex C D j) '' Metric.closedBall 0 C.ρ := by
  unfold island
  rw [shift_degree]
  apply congrArg (fun U : Set ℂ => g (schifferIndex C D j) '' U)
  ext z
  change ‖z^1‖ ≤ 2*C.ρ/2 ↔ _
  rw [pow_one,mem_closedBall_zero_iff]
  constructor <;> intro h <;> linarith

theorem shift_injective (D : Decoration C d) : Function.Injective (schifferIndex C D) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  have he : k = l := Sum.inl.inj (congrArg Sigma.fst h)
  subst l
  exact Prod.ext rfl (congrArg (fun x : LiftedSite C D => x.2.val) h)

theorem mark_injective (D : Decoration C d) : Function.Injective (markIndex C D) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  have he : k = l := Sum.inr.inj (Sum.inr.inj (congrArg Sigma.fst h))
  subst l
  exact congrArg (Sigma.mk k) (Subtype.ext (congrArg (fun x : LiftedSite C D => x.2.val) h))

variable (hs : ∀ k, (g k).source = cap (exponent C D k) (limitRadius C k.1))
    (hd : Pairwise (fun j k => Disjoint (g j).target (g k).target))

include hs in
theorem origin_in_source (k : LiftedSite C D) : (0 : ℂ) ∈ (g k).source :=
  (hs k).symm ▸ cap_zero (speed_ge C D k) (radius_ge C D k)

include hs in
theorem island_sub (k : LiftedSite C D) : island C g k ⊆ (g k).target := by
  rintro _ ⟨z,hz,rfl⟩
  apply (g k).map_source
  rw [hs]
  exact closedCap_sub (half_lt_self (radius_ge C D k)) hz

include hs hd in
theorem island_unique {j k : LiftedSite C D} {x : T}
    (hj : x ∈ island C g j) (hk : x ∈ island C g k) : j = k := by
  by_contra h
  exact disjoint_left.mp (hd h) (island_sub C g hs _ hj) (island_sub C g hs _ hk)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
