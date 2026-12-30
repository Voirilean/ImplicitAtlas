import ImplicitAtlas.Specs.Full.HF.StableTrajectories
import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.ChainComparison

set_option synthInstance.maxHeartbeats 200000

/-!
# Canonical map `h2ToFloer` and basepoint invariance of spherical classes

Defines the canonical injective homomorphism
`h2ToFloer : GW.H₂ X →+ AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X`, shows it sends
`gluedClass D v u` to `[triangleCap T v] - [triangleCap T u]`, and proves that spherical classes
in `GW.H₂ X` are invariant under basepoint change along a continuous path.
-/

noncomputable section

open scoped Classical Topology
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.DiskContract
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SphereImage
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.ChainComparison

namespace ImplicitAtlas.Full.HF.CapGroup

local instance (priority := high) {Y : Type} : AddCommGroup (AN.FloerCap.Chains Y) :=
  FreeAbelianGroup.addCommGroup _

local instance (priority := high) {Y : Type} : AddGroup (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddGroup

local instance (priority := high) {Y : Type} : AddMonoid (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddMonoid

local instance (priority := high) {Y : Type} : AddZeroClass (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddZeroClass

local instance (priority := high) {Y : Type} : Add (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAdd

local instance (priority := high) {Y : Type} : Sub (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toSub

local instance (priority := high) {Y : Type} : Neg (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toNeg

local instance (priority := high) {Y : Type} : AddCommMagma (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddCommMagma

variable {X : Type} [TopologicalSpace X]

/-- Injective group homomorphism `GW.H₂ X →+ AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X`
induced by `chainToFloer`. -/
def h2ToFloer : GW.H₂ X →+ AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X :=
  QuotientAddGroup.lift
    ((relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype).toAddSubgroup
    ((QuotientAddGroup.mk' (AN.FloerCap.boundaries X)).comp
      (chainToFloer.comp (relCycles (∅ : Set X) 2).subtype.toAddMonoidHom))
    (by
      intro c hc
      change QuotientAddGroup.mk' (AN.FloerCap.boundaries X) (chainToFloer c.val) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact (mem_relBoundaries_iff_mem_floerBoundaries c.val).mp hc)

theorem h2ToFloer_relClass (c : Chain 2 X) (hc : c ∈ relCycles (∅ : Set X) 2) :
    h2ToFloer (relClass c hc) = QuotientAddGroup.mk' (AN.FloerCap.boundaries X) (chainToFloer c) :=
  rfl

theorem h2ToFloer_injective : Function.Injective (h2ToFloer (X := X)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  change QuotientAddGroup.mk' (AN.FloerCap.boundaries X) (chainToFloer c) = 0 at ha
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at ha
  have hbd : c ∈ relBoundaries (∅ : Set X) 2 :=
    (mem_relBoundaries_iff_mem_floerBoundaries c).mpr ha
  exact (Submodule.Quotient.mk_eq_zero _).mpr hbd

/-- On any glued cap class `gluedClass D v u`, `h2ToFloer` evaluates to the difference of the
corresponding `triangleCap` chains modulo `AN.FloerCap.boundaries X`. -/
theorem h2ToFloer_gluedClass (D : DiskChain) (T : TriangleChart) {γ : LoopCircle → X}
    (u v : Cap γ) :
    h2ToFloer (gluedClass D v u) =
      QuotientAddGroup.mk (triangleCap T v).chain - QuotientAddGroup.mk (triangleCap T u).chain := by
  rw [gluedClass_indep D (recapDiskChain T) v u, gluedClass, h2ToFloer_relClass,
    diskChain_recapDiskChain_sub T v u, map_sub, chainToFloer_chartSimplex,
    chainToFloer_chartSimplex, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk_sub]

private lemma prism1_eq_of_eq_on_rim {Y : Type} [TopologicalSpace Y]
    (H₁ H₂ : C(unitInterval × CappingDisk, Y))
    (heq : ∀ (t : unitInterval) (z : CappingDisk), z ∈ Set.range boundaryPoint → H₁ (t, z) = H₂ (t, z)) :
    prism1 H₁ (Finsupp.single rim 1) = prism1 H₂ (Finsupp.single rim 1) := by
  unfold prism1
  rw [lift_single_one, lift_single_one]
  have hterm : ∀ v : Fin 3 → Fin 2 × Bool, term H₁ rim v = term H₂ rim v := fun v => by
    refine ContinuousMap.ext fun p => ?_
    exact heq _ _ ⟨circleModel (Circle.exp (2 * Real.pi * (spaceCoord v p).1 1)), rfl⟩
  rw [hterm, hterm]

/-- Along any path `Joined x y`, every spherical class based at `y` equals a spherical class
based at `x` in `GW.H₂ X`. -/
theorem gluedClass_based_path_invariant (D : DiskChain) {x y : X} (hxy : Joined x y)
    (u : BasedDisk y) :
    ∃ u' : BasedDisk x, gluedClass D u' (constantCap x) = gluedClass D u (constantCap y) := by
  obtain ⟨γ⟩ := hxy
  let Hfun : unitInterval × CappingDisk → X := fun p =>
    let t : ℝ := p.1.val
    let r : ℝ := ‖p.2.val‖
    if h : 2 * r ≤ 1 + t then
      u.val ⟨((2 / (1 + t)) : ℝ) • p.2.val, by
        have ht : 0 ≤ t := p.1.2.1
        have hpos : 0 < 1 + t := by linarith only [ht]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hpos.le),
          div_mul_eq_mul_div, div_le_iff₀ hpos]
        linarith only [h]⟩
    else
      γ ⟨max 0 (min 1 (2 - 2 * r + t)), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hH_cont : Continuous Hfun := by
    let S₁ : Set (unitInterval × CappingDisk) := {p | 2 * ‖p.2.val‖ ≤ 1 + (p.1 : ℝ)}
    let S₂ : Set (unitInterval × CappingDisk) := {p | 1 + (p.1 : ℝ) ≤ 2 * ‖p.2.val‖}
    have hS₁ : IsClosed S₁ :=
      isClosed_le (continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
        (continuous_const.add (continuous_subtype_val.comp continuous_fst))
    have hS₂ : IsClosed S₂ :=
      isClosed_le (continuous_const.add (continuous_subtype_val.comp continuous_fst))
        (continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
    let f₁ : unitInterval × CappingDisk → X := fun p =>
      let t : ℝ := p.1.val
      let w : ℂ := ((2 / (1 + t)) : ℝ) • p.2.val
      let w' : CappingDisk :=
        if hw : ‖w‖ ≤ 1 then ⟨w, hw⟩ else ⟨(‖w‖⁻¹ : ℝ) • w, by
          have hwpos : 0 < ‖w‖ := by linarith only [not_le.mp hw]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le), inv_mul_cancel₀ hwpos.ne']⟩
      u.val w'
    let f₂ : unitInterval × CappingDisk → X := fun p =>
      γ ⟨max 0 (min 1 (2 - 2 * ‖p.2.val‖ + (p.1 : ℝ))),
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
    have hf₁_cont : ContinuousOn f₁ S₁ := by
      let g : S₁ → CappingDisk := fun p =>
        ⟨((2 / (1 + (p.1.1 : ℝ))) : ℝ) • p.1.2.val, by
          have ht : 0 ≤ (p.1.1 : ℝ) := p.1.1.2.1
          have hpos : 0 < 1 + (p.1.1 : ℝ) := by linarith only [ht]
          have hp' : 2 * ‖p.1.2.val‖ ≤ 1 + (p.1.1 : ℝ) := p.2
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hpos.le),
            div_mul_eq_mul_div, div_le_iff₀ hpos]
          linarith only [hp']⟩
      have hg_cont : Continuous g := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.smul ?_ (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        refine continuous_const.div (continuous_const.add
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) ?_
        intro p
        have ht : 0 ≤ (p.1.1 : ℝ) := p.1.1.2.1
        linarith only [ht]
      rw [continuousOn_iff_continuous_restrict]
      refine (u.val.continuous.comp hg_cont).congr fun p => ?_
      have hnorm : ‖((2 / (1 + (p.1.1 : ℝ))) : ℝ) • p.1.2.val‖ ≤ 1 := (g p).2
      change u.val (g p) = f₁ p.1
      simp only [f₁, dif_pos hnorm]
      rfl
    have hf₂_cont : Continuous f₂ := by
      refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
      refine continuous_const.max (continuous_const.min ?_)
      exact (continuous_const.sub (continuous_const.mul
        (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))).add
        (continuous_subtype_val.comp continuous_fst)
    have hEq1 : ∀ p ∈ S₁, Hfun p = f₁ p := fun p hp => by
      have hp' : 2 * ‖p.2.val‖ ≤ 1 + (p.1 : ℝ) := hp
      have hnorm : ‖((2 / (1 + (p.1 : ℝ))) : ℝ) • p.2.val‖ ≤ 1 := by
        have ht : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have hpos : 0 < 1 + (p.1 : ℝ) := by linarith only [ht]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hpos.le),
          div_mul_eq_mul_div, div_le_iff₀ hpos]
        linarith only [hp']
      simp only [Hfun, f₁, dif_pos hp', dif_pos hnorm]
    have hEq2 : ∀ p ∈ S₂, Hfun p = f₂ p := fun p hp => by
      by_cases h1 : 2 * ‖p.2.val‖ ≤ 1 + (p.1 : ℝ)
      · have heq : 2 * ‖p.2.val‖ = 1 + (p.1 : ℝ) := le_antisymm h1 hp
        have ht : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have hpos : 0 < 1 + (p.1 : ℝ) := by linarith only [ht]
        have hnorm : ‖((2 / (1 + (p.1 : ℝ))) : ℝ) • p.2.val‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hpos.le),
            div_mul_eq_mul_div, heq, div_self hpos.ne']
        have hbd : Hfun p = y := by
          simp only [Hfun, dif_pos h1]
          exact u.property ⟨((2 / (1 + (p.1 : ℝ))) : ℝ) • p.2.val, hnorm⟩
        have hf2_eq : f₂ p = y := by
          have hval : max (0 : ℝ) (min 1 (2 - 2 * ‖p.2.val‖ + (p.1 : ℝ))) = 1 := by
            rw [heq, show (2 - (1 + (p.1 : ℝ)) + (p.1 : ℝ)) = 1 by ring]
            norm_num
          change γ ⟨max 0 (min 1 (2 - 2 * ‖p.2.val‖ + (p.1 : ℝ))), _⟩ = y
          have hsub : (⟨max 0 (min 1 (2 - 2 * ‖p.2.val‖ + (p.1 : ℝ))),
              ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : unitInterval) = 1 :=
            Subtype.ext hval
          rw [hsub]
          exact γ.target
        exact hbd.trans hf2_eq.symm
      · simp only [Hfun, f₂, dif_neg h1]
    have hc1 : ContinuousOn Hfun S₁ := hf₁_cont.congr hEq1
    have hc2 : ContinuousOn Hfun S₂ := hf₂_cont.continuousOn.congr hEq2
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : Hfun ⁻¹' C = (S₁ ∩ Hfun ⁻¹' C) ∪ (S₂ ∩ Hfun ⁻¹' C) := by
      ext p
      simp only [mem_union, mem_inter_iff, mem_preimage]
      constructor
      · intro hp
        rcases le_total (2 * ‖p.2.val‖) (1 + (p.1 : ℝ)) with h | h
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨h, hp⟩
      · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
    rw [hpre]
    exact (hc1.preimage_isClosed_of_isClosed hS₁ hC).union (hc2.preimage_isClosed_of_isClosed hS₂ hC)
  let H : C(unitInterval × CappingDisk, X) := ⟨Hfun, hH_cont⟩
  let Hc : C(unitInterval × CappingDisk, X) :=
    ⟨fun p => γ p.1, γ.continuous.comp continuous_fst⟩
  have hH_bdry : ∀ (t : unitInterval) (z : CappingDisk), z ∈ Set.range boundaryPoint →
      H (t, z) = γ t := by
    rintro t z ⟨w, rfl⟩
    have hw : ‖(boundaryPoint w).val‖ = 1 := w.property
    change Hfun (t, boundaryPoint w) = γ t
    by_cases h1 : 2 * ‖(boundaryPoint w).val‖ ≤ 1 + (t : ℝ)
    · have ht1 : (t : ℝ) = 1 := by linarith only [hw, h1, t.2.2]
      have ht_eq : t = 1 := Subtype.ext ht1
      simp only [Hfun, dif_pos h1]
      have hsc : ((2 / (1 + (t : ℝ))) : ℝ) • (boundaryPoint w).val = (boundaryPoint w).val := by
        rw [ht1]; norm_num
      have hsub : (⟨((2 / (1 + (t : ℝ))) : ℝ) • (boundaryPoint w).val,
          by rw [hsc]; exact (boundaryPoint w).2⟩ : CappingDisk) = boundaryPoint w :=
        Subtype.ext hsc
      rw [hsub, u.property w, ht_eq, γ.target]
    · simp only [Hfun, dif_neg h1, hw]
      have hval : max (0 : ℝ) (min 1 (2 - 2 * 1 + (t : ℝ))) = (t : ℝ) := by
        rw [show (2 - 2 * 1 + (t : ℝ)) = (t : ℝ) by ring, min_eq_right t.2.2, max_eq_right t.2.1]
      have hsub : (⟨max 0 (min 1 (2 - 2 * 1 + (t : ℝ))),
          ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : unitInterval) = t :=
        Subtype.ext hval
      rw [hsub]
  let u' : BasedDisk x :=
    ⟨⟨fun z => H (0, z), H.continuous.comp (continuous_const.prod_mk continuous_id)⟩,
      fun w => (hH_bdry 0 (boundaryPoint w) ⟨w, rfl⟩).trans γ.source⟩
  have hH0 : ∀ z, H (0, z) = u'.val z := fun _ => rfl
  have hH1 : ∀ z, H (1, z) = u.val z := fun z => by
    change Hfun (1, z) = u.val z
    have h1 : 2 * ‖z.val‖ ≤ 1 + ((1 : unitInterval) : ℝ) := by
      have hz := z.2
      change 2 * ‖z.val‖ ≤ 1 + 1
      linarith only [hz]
    simp only [Hfun, dif_pos h1]
    congr 1
    apply Subtype.ext
    change ((2 / (1 + 1 : ℝ)) : ℝ) • z.val = z.val
    norm_num
  have hHc0 : ∀ z, Hc (0, z) = (constantCap x).val z := fun _ => γ.source
  have hHc1 : ∀ z, Hc (1, z) = (constantCap y).val z := fun _ => γ.target
  have hp1 := LinearMap.congr_fun (prism_formula H u'.val u.val hH0 hH1) D.chain
  have hp2 := LinearMap.congr_fun (prism_formula Hc (constantCap x).val (constantCap y).val hHc0 hHc1) D.chain
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply] at hp1 hp2
  have hbd : boundaryPos 1 D.chain = Finsupp.single rim 1 := D.oriented
  rw [hbd] at hp1 hp2
  have hpr : prism1 H (Finsupp.single rim 1) = prism1 Hc (Finsupp.single rim 1) :=
    prism1_eq_of_eq_on_rim H Hc (fun t z hz => hH_bdry t z hz)
  refine ⟨u', ?_⟩
  rw [gluedClass, gluedClass, relClass, relClass, Submodule.Quotient.eq]
  refine (mem_relBoundaries_empty_iff _).mpr ⟨prism2 Hc D.chain - prism2 H D.chain, ?_⟩
  rw [map_sub]
  change boundaryPos 2 (prism2 Hc D.chain) - boundaryPos 2 (prism2 H D.chain) =
    (diskChain D u' - diskChain D (constantCap x)) - (diskChain D u - diskChain D (constantCap y))
  have hsub : (boundaryPos 2 (prism2 Hc D.chain) + prism1 Hc (Finsupp.single rim 1)) -
      (boundaryPos 2 (prism2 H D.chain) + prism1 H (Finsupp.single rim 1)) =
      (diskChain D (constantCap y) - diskChain D (constantCap x)) -
      (diskChain D u - diskChain D u') := by
    rw [hp1, hp2]
    rfl
  rw [hpr] at hsub
  have hcancel : (boundaryPos 2 (prism2 Hc D.chain) + prism1 Hc (Finsupp.single rim 1)) -
      (boundaryPos 2 (prism2 H D.chain) + prism1 Hc (Finsupp.single rim 1)) =
      boundaryPos 2 (prism2 Hc D.chain) - boundaryPos 2 (prism2 H D.chain) := by abel
  rw [hcancel] at hsub
  rw [hsub]
  abel

end ImplicitAtlas.Full.HF.CapGroup
end
