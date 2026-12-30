import ImplicitAtlas.Impl.Full.HF.MFResolutionDescent.RegradeAndBoundary

/-!
# MF resolution descent: diagonal coefficient

The diagonal MF coefficient over a degenerate edge is a unit.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical TensorProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.HF.MFResolutionDescent

open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.DgModule
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.DiagonalUnit
open ImplicitAtlas.Full.FA.DescentAlgebra
open ImplicitAtlas.Full.FA.TwistedRelations

section DiagonalUnitMF

variable {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram X.toSemiBase P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]

/-- A flow triple with empty flow space has vanishing MF coefficient. -/
theorem mfCoefficient_eq_zero_of_isEmpty {n : ℕ}
    (ρ : MFAugmentedResolutionCell E A ω R n)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (hempty : IsEmpty ((ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X.obj t)) :
    mfCoefficient ρ t = 0 := by
  have hQ : ¬ ρ.replacement.Q.Supp t := fun hQ => by
    obtain ⟨x⟩ := FModule.nonempty_of_supp _ t
      (ρ.obsSupp t ((ρ.replacement.supp t).mp hQ))
    exact isEmptyElim x
  have hzero : IsInitialObj (ρ.replacement.Q.obj t) := by
    by_contra h
    exact hQ (FModule.Supp.nonzero t h)
  obtain ⟨hI⟩ := hzero
  have hid : 𝟙 (ρ.replacement.Q.obj t) = 0 := hI.hom_ext _ _
  have hlam : ρ.lamTilde t = 0 := by
    have h := congrArg (fun f => (f.f (FreeResolution.cochainDegree t)).hom (ρ.lamTilde t)) hid
    simpa using h
  unfold mfCoefficient
  split
  · rw [hlam]
    simp
  · rfl

section DiagCell

variable (ρ : MFAugmentedResolutionCell E A ω R 1) (v : X.cell 0)
  (hf : ρ.toSemiMap.toHom.app (topStdSimplex 1) = degenerateSimplex X v 1)
  (hreg : DegenerateDiagonalRegular E A ω)

include hf hreg in
private theorem mf_lam_zero (T : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (h : (Generators.pullback ρ.toSemiMap.toHom P).action _ T.q <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ T.p) :
    ρ.lamSystem.chain T = 0 := by
  have hQ : ¬ ρ.replacement.Q.Supp T := fun hQ => by
    have hX : (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X.Supp T :=
      ρ.obsSupp T ((ρ.replacement.supp T).mp hQ)
    have hne := FModule.nonempty_of_supp _ T hX
    rw [ρ.toResolutionAtlasData.pullback_fmodule] at hne
    change Nonempty (E.X.obj (T.along ρ.toSemiMap.toHom)) at hne
    have h1 := app_vertex ρ.toSemiMap.toHom v hf ((SemiBase.stdSimplex 1).vertex T.σ)
    have h2 := app_vertex ρ.toSemiMap.toHom v hf ((SemiBase.stdSimplex 1).lastVertex T.σ)
    have h3 := action_le_of_flow hreg v (T.along ρ.toSemiMap.toHom)
      (cast (congrArg P.gen h1) T.p) (cast (congrArg P.gen h2) T.q)
      (app_deg ρ.toSemiMap.toHom v hf T.σ)
      ((cast_heq _ _ : HEq (T.along ρ.toSemiMap.toHom).p T.p).trans (cast_heq _ _).symm)
      ((cast_heq _ _ : HEq (T.along ρ.toSemiMap.toHom).q T.q).trans (cast_heq _ _).symm) hne
    have e1 := FA.DiagonalUnit.action_cast (P := P) h1 T.p
    have e2 := FA.DiagonalUnit.action_cast (P := P) h2 T.q
    have h4 := e1 ▸ e2 ▸ h3
    exact absurd h (not_lt.mpr h4)
  have hzero : IsInitialObj (ρ.replacement.Q.obj T) := by
    by_contra h0
    exact hQ (FModule.Supp.nonzero T h0)
  obtain ⟨hI⟩ := hzero
  have hid : 𝟙 (ρ.replacement.Q.obj T) = 0 := hI.hom_ext _ _
  have h0 := congrArg (fun f => (f.f (FreeResolution.cochainDegree T)).hom (ρ.lamSystem.chain T)) hid
  simpa using h0

variable (p : (Generators.pullback ρ.toSemiMap.toHom P).gen
    ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)))
  (q : (Generators.pullback ρ.toSemiMap.toHom P).gen
    ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1)))
  (hpq : HEq p q)

include hf hpq in
private theorem mf_action_diag :
    (Generators.pullback ρ.toSemiMap.toHom P).action _ p =
      (Generators.pullback ρ.toSemiMap.toHom P).action _ q := by
  have hvtx := app_vertex ρ.toSemiMap.toHom v hf
  have hp' := FA.DiagonalUnit.action_cast (P := P)
    (hvtx ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1))) p
  have hq' := FA.DiagonalUnit.action_cast (P := P)
    (hvtx ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1))) q
  refine hp'.symm.trans (Eq.trans ?_ hq')
  exact congrArg (P.action v) (eq_of_heq ((cast_heq _ _).trans (hpq.trans (cast_heq _ _).symm)))

include hf hpq in
private theorem mf_vdim_diag : (diagT ρ.toSemiMap.toHom p q).vdim = 0 := by
  have hvtx := app_vertex ρ.toSemiMap.toHom v hf
  have h1 := hvtx ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1))
  have h2 := hvtx ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1))
  have hgr : ∀ {a b : X.toSemiBase.cell 0} (h : a = b) (x : P.gen a),
      P.grade b (cast (congrArg P.gen h) x) = P.grade a x := fun h _ => by subst h; rfl
  have eqg : (Generators.pullback ρ.toSemiMap.toHom P).grade _ p =
      (Generators.pullback ρ.toSemiMap.toHom P).grade _ q := by
    refine (hgr h1 p).symm.trans (Eq.trans ?_ (hgr h2 q))
    exact congrArg (P.grade v) (eq_of_heq ((cast_heq _ _).trans (hpq.trans (cast_heq _ _).symm)))
  unfold FlowTriple.vdim diagT
  dsimp only
  rw [eqg]
  ring

include hf hreg hpq in
private theorem mf_lam_closed_diag :
    ((ρ.replacement.Q.obj (diagT ρ.toSemiMap.toHom p q)).d
      (FreeResolution.cochainDegree (diagT ρ.toSemiMap.toHom p q))
      (FreeResolution.cochainDegree (diagT ρ.toSemiMap.toHom p q) + 1)).hom
        (ρ.lamSystem.chain (diagT ρ.toSemiMap.toHom p q)) = 0 := by
  set t := diagT ρ.toSemiMap.toHom p q with htdef
  have hd := FreeResolution.cochainDegree_homogeneous
    (P := Generators.pullback ρ.toSemiMap.toHom P)
  have hpqa := mf_action_diag ρ v hf p q hpq
  have hfaces : ∀ k ∈ Finset.Ico 1 t.n, ρ.lamSystem.faces t k = 0 := by
    intro k hk
    obtain ⟨_, hn⟩ := Finset.mem_Ico.mp hk
    change k < 1 at hn
    omega
  have hprods : ∀ k, (ρ.lamSystem.products t k).sum (fun _ x => x) = 0 := by
    intro k
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hk, q'⟩ := i
    have hmid := ρ.lamSystem.products_mem t k _ hi
    have h := ρ.lamSystem.products_eq hd t ⟨k, hk⟩ q' hmid.1 hmid.2
    change ρ.lamSystem.products t k ⟨hk, q'⟩ = 0
    rw [h]
    have hk2 : k < 2 := hk
    have hzero : ρ.lamSystem.chain (t.left ⟨k, hk⟩ q' hmid.1) = 0 ∨
        ρ.lamSystem.chain (t.right ⟨k, hk⟩ q' hmid.2) = 0 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with h1 | h1
      · have hk0 : k = 0 := by omega
        refine Or.inr (mf_lam_zero ρ v hf hreg _ ?_)
        have ep := congrArg (fun z : (Generators.pullback ρ.toSemiMap.toHom P).total =>
          (Generators.pullback ρ.toSemiMap.toHom P).action z.1 z.2)
          (t.right_p_total ⟨k, hk⟩ q' hmid.2)
        have eq := congrArg (fun z : (Generators.pullback ρ.toSemiMap.toHom P).total =>
          (Generators.pullback ρ.toSemiMap.toHom P).action z.1 z.2)
          (t.right_q_total ⟨k, hk⟩ q' hmid.2)
        have hlt : (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
            (Generators.pullback ρ.toSemiMap.toHom P).action _ q' := by
          rcases hmid.1 with h' | h'
          · exact absurd h' (by omega)
          · exact h'
        have hq' : (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q <
            (Generators.pullback ρ.toSemiMap.toHom P).action _ q' := by
          change (Generators.pullback ρ.toSemiMap.toHom P).action _ q < _
          rw [← hpqa]; exact hlt
        exact eq.trans_lt (hq'.trans_eq ep.symm)
      · refine Or.inl (mf_lam_zero ρ v hf hreg _ ?_)
        have ep := congrArg (fun z : (Generators.pullback ρ.toSemiMap.toHom P).total =>
          (Generators.pullback ρ.toSemiMap.toHom P).action z.1 z.2)
          (t.left_p_total ⟨k, hk⟩ q' hmid.1)
        have eq := congrArg (fun z : (Generators.pullback ρ.toSemiMap.toHom P).total =>
          (Generators.pullback ρ.toSemiMap.toHom P).action z.1 z.2)
          (t.left_q_total ⟨k, hk⟩ q' hmid.1)
        have hlt : (Generators.pullback ρ.toSemiMap.toHom P).action _ q' <
            (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q := by
          rcases hmid.2 with h' | h'
          · change k < 1 at h'; omega
          · exact h'
        have hq' : (Generators.pullback ρ.toSemiMap.toHom P).action _ q' <
            (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p := by
          change _ < (Generators.pullback ρ.toSemiMap.toHom P).action _ p
          rw [hpqa]; exact hlt
        exact eq.trans_lt (hq'.trans_eq ep.symm)
    rcases hzero with hz | hz
    · rw [hz]
      change ((ρ.replacement.Q.prod t ⟨k, hk⟩ q' hmid.1 hmid.2).f _).hom
        (FreeResolution.tensorElem _ _ _ _ _ _ 0 _) = 0
      unfold FreeResolution.tensorElem
      rw [TensorProduct.zero_tmul, map_zero, map_zero]
    · rw [hz]
      change ((ρ.replacement.Q.prod t ⟨k, hk⟩ q' hmid.1 hmid.2).f _).hom
        (FreeResolution.tensorElem _ _ _ _ _ _ _ 0) = 0
      unfold FreeResolution.tensorElem
      rw [TensorProduct.tmul_zero, map_zero, map_zero]
  rw [ρ.lamSystem.boundary t]
  unfold Resolution.systemBoundaryR
  rw [Finset.sum_eq_zero (fun k _ => by rw [hprods k, smul_zero]),
    Finset.sum_eq_zero (fun k hk => by rw [hfaces k hk, smul_zero]), sub_self]

include hf hreg hpq in
/-- **Main local count for the MF resolution**: on a 1-cell lying over a degenerate edge, the
diagonal MF coefficient `EQ.mfCoefficient ρ (diagT ... p q)` is a unit. -/
theorem isUnit_mf_diag : IsUnit (mfCoefficient ρ (diagT ρ.toSemiMap.toHom p q)) := by
  set dt := diagT ρ.toSemiMap.toHom p q with hdt
  have hW : (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X =
      E.toFlowCategoryDiagram.X.pullback ρ.toSemiMap.toHom :=
    ρ.toResolutionAtlasData.pullback_fmodule
  have hstr : Subsingleton (FModule.Strata
      (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X dt) :=
    subsingleton_strata ρ.toSemiMap.toHom v hf p q hreg _ hW hpq
  have hr : dt.along ρ.toSemiMap.toHom = diagTriple v (p₀ ρ.toSemiMap.toHom v hf p) :=
    along_diag ρ.toSemiMap.toHom v hf p q hpq
  have hEne : Nonempty (E.X.obj (dt.along ρ.toSemiMap.toHom)) := obj_nonempty hreg v _ _ hr
  have hEsub : Subsingleton (E.X.obj (dt.along ρ.toSemiMap.toHom)) := obj_subsingleton hreg v _ _ hr
  have hobj : (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X.obj dt =
      E.toFlowCategoryDiagram.X.obj (dt.along ρ.toSemiMap.toHom) := by rw [hW]; rfl
  have hne : Nonempty ((ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X.obj dt) := by
    rw [hobj]; exact hEne
  have hsub : Subsingleton ((ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X.obj dt) := by
    rw [hobj]; exact hEsub
  have hs : (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X.Supp dt := by
    refine FModule.Supp.nonzero dt (fun hI => ?_)
    obtain ⟨hI⟩ := hI
    obtain ⟨x⟩ := hne
    exact ((hI.to (TopCat.of PEmpty)) x : PEmpty).elim
  set top := FModule.Strata.top
    (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X dt hs with htopdef
  have htop : ∀ s : FModule.Strata
      (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X dt, s = top :=
    fun s => hstr.elim _ _
  have hcod : ∀ s : FModule.Strata
      (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X dt, s.codim = 0 :=
    fun s => by
      rw [htop s]
      exact (FModule.Strata.codim_eq_zero_iff _ dt hs top).mpr rfl
  have hv0 : dt.vdim = 0 := mf_vdim_diag ρ v hf p q hpq
  have hdeg : FreeResolution.cochainDegree dt = 0 := by
    unfold FreeResolution.cochainDegree; omega
  -- 1. The boundary complex vanishes in all degrees because the single stratum has empty boundary.
  have hbdTot : ∀ n, Subsingleton ((HA.totalDiagram (ρ.bdDiag dt)).X n) := by
    intro n
    refine subsingleton_flagSum (ρ.bdDiag dt) (fun a b hab m => ?_) n
    have htop_pair : a.codim = 0 ∧ b.codim = 0 := ⟨hcod a, hcod b⟩
    have iso_bd : (ρ.bdDiag dt).obj a b hab ≅ (ρ.localModel dt a b hab).virtualBd :=
      (ρ.bdTermIso dt a b hab).trans (eqToIso (if_pos htop_pair))
    refine subsingleton_of_cxIso iso_bd m ?_
    refine subsingleton_mfVirtualBd (closedA ρ.geom dt hab) (ρ.localModel dt a b hab) (fun J => ?_) m
    refine Set.eq_empty_of_forall_not_mem fun y hy => ?_
    have hy' : (ρ.subAtlas.atlas dt b).chartLevel J y.val < (⟨a, hab⟩ : {x // x ≤ b}) := hy
    exact absurd (Subtype.ext (hstr.elim _ _)) (ne_of_lt hy')
  have hbd : ∀ n, Subsingleton ((ρ.boundary.obj dt).X n) := fun n =>
    subsingleton_of_cxIso (ρ.bdIso dt) n (hbdTot (n - -dt.vdim))
  set lam := ρ.chainSystem.chain dt with hlam
  have hmu : ρ.mu dt = 0 := (hbd _).elim _ _
  -- 2. The coherent orientation generates `H⁰` of `ρ.relative.obj dt`.
  have hgenO : ∀ x : CornerSpace
      (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram dt top,
      ∃ φ : ↥(((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).O dt top).fiber x) ≃ₗ[ℤ] ℤ,
        φ ((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).ω dt hs x) = 1 := by
    intro x
    obtain ⟨Φ⟩ := ρ.toResolutionAtlasData.pullback_pinned
    have hE : E.X.Supp (dt.along ρ.toSemiMap.toHom) := by
      refine FModule.Supp.nonzero _ (fun hI => ?_)
      obtain ⟨hI⟩ := hI
      obtain ⟨y⟩ := hEne
      exact ((hI.to (TopCat.of PEmpty)) y : PEmpty).elim
    have hsubE : Subsingleton (E.X.Strata (dt.along ρ.toSemiMap.toHom)) :=
      ⟨fun a b => (Φ.κ dt).symm.injective (hstr.elim _ _)⟩
    have hκ : Φ.κ dt top = FModule.Strata.top E.X (dt.along ρ.toSemiMap.toHom) hE := hsubE.elim _ _
    have key : ∀ (s' : E.X.Strata (dt.along ρ.toSemiMap.toHom)),
        s' = FModule.Strata.top E.X (dt.along ρ.toSemiMap.toHom) hE →
        ∀ (y : CornerSpace E.toFlowCategoryDiagram (dt.along ρ.toSemiMap.toHom) s')
          (θ : ↥(((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).O dt top).fiber x) ≃ₗ[ℤ]
            ↥((ω.O (dt.along ρ.toSemiMap.toHom) s').fiber y)),
          (∀ x' : CornerSpace E.toFlowCategoryDiagram (dt.along ρ.toSemiMap.toHom)
              (FModule.Strata.top E.X (dt.along ρ.toSemiMap.toHom) hE),
            HEq (θ ((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).ω dt hs x))
              (ω.ω (dt.along ρ.toSemiMap.toHom) hE x')) →
          ∃ φ : ↥(((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).O dt top).fiber x) ≃ₗ[ℤ] ℤ,
            φ ((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).ω dt hs x) = 1 := by
      intro s' hs' y θ hθ
      subst hs'
      obtain ⟨φ, hφ⟩ := omega_generates hreg v _ _ hr hE y
      exact ⟨θ.trans φ, by rw [LinearEquiv.trans_apply, eq_of_heq (hθ y), hφ]⟩
    refine key (Φ.κ dt top) hκ (Φ.e dt top x) (Φ.θ dt top x) (fun x' => ?_)
    refine Φ.θ_ω dt hs hE x x' ?_
    have heq : ∀ {α β : Type} (_ : α = β) [Subsingleton β] (a : α) (b : β), HEq a b := by
      intro α β h _ a b
      subst h
      exact heq_of_eq (Subsingleton.elim _ _)
    exact @heq _ _ (congrArg (fun T : TopCat => ↥T) hobj) hEsub x.val x'.val
  have gen : ∀ z₀ : (ρ.relative.obj dt).X (FreeResolution.cochainDegree dt),
      ((ρ.relative.obj dt).d (FreeResolution.cochainDegree dt)
        (FreeResolution.cochainDegree dt + 1)).hom z₀ = 0 →
      ∃ (r : R) (b : (ρ.relative.obj dt).X (FreeResolution.cochainDegree dt - 1)),
        z₀ = r • lam + ((ρ.relative.obj dt).d (FreeResolution.cochainDegree dt - 1)
          (FreeResolution.cochainDegree dt)).hom b := by
    intro z₀ hz₀
    obtain ⟨zl, hzl1, hzl2⟩ := ρ.pair_class dt hs
    rw [hmu, neg_zero, map_zero, zero_add] at hzl1
    refine cone_generates (ρ.bdArrow.app dt) hbd _ lam (ρ.coneIso dt hs) zl hzl1
      (fun m => ?_) z₀ hz₀
    have hsign : ((dt.vdim.negOnePow : ℤˣ) : ℤ) = 1 := by
      rw [hv0, Int.negOnePow_zero, Units.val_one]
    rw [hzl2, hsign, one_smul]
    haveI : Subsingleton (CornerSpace
        (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram dt top) :=
      ⟨fun a b => Subtype.ext (hsub.elim _ _)⟩
    haveI : Nonempty (CornerSpace
        (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram dt top) := by
      obtain ⟨x⟩ := hne
      exact ⟨⟨x, le_of_eq (htop _)⟩⟩
    exact coeffSections_generated ((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).O dt top) R
      ((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).ω dt hs)
      ((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).ω_section dt hs) hgenO m
  -- 3. Regularity of the top closed stratum atlas gives a section at `∅`, which via `ρ.normalized`
  -- lifts `ρ.fundamentalCycle dt` to a closed degree-`0` chain `z0` in `ρ.relative.obj dt`.
  have hpull : ∀ J (y : ((ResolutionPullback.atlas A ρ.toSemiMap.toHom).atlas dt top).atlas.charts.space J),
      y ∈ ((ResolutionPullback.atlas A ρ.toSemiMap.toHom).atlas dt top).atlas.charts.reg J := by
    intro J y
    obtain ⟨Φ⟩ := ρ.toResolutionAtlasData.pullback_pinned
    exact ((Φ.h_restriction dt top).2.2.2.2.2.1 J y).mpr
      (all_reg hreg v _ (dt.along ρ.toSemiMap.toHom) hr (Φ.κ dt top) _ _)
  have hsubreg : ∀ J (y : (ρ.subAtlas.atlas dt top).atlas.charts.space J),
      y ∈ (ρ.subAtlas.atlas dt top).atlas.charts.reg J := fun J y =>
    ((ρ.subRestr dt top).2.2.2.2.2.1 J y).mpr (hpull _ _)
  let B := closedA ρ.geom dt (le_refl top)
  have hcorner : CornerSpace
      (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram dt top :=
    ⟨Classical.choice hne, le_of_eq (htop _)⟩
  have hbase : ↥(VA.closedStratum (ρ.subAtlas.atlas dt top).baseStrata
      (⟨top, le_refl top⟩ : {x // x ≤ top})) :=
    ⟨hcorner, le_of_eq (Subtype.ext (hstr.elim _ _))⟩
  let x₀ : B.charts.space ∅ := B.base hbase
  have hx₀ : x₀ ∈ B.charts.reg ∅ := hsubreg ∅ x₀.val
  obtain ⟨Ffr, ⟨V, ι_obs, hι_obs, hcmp_obs, hfund_eq⟩,
    ⟨Jrel, _Jbd, hJrel, _hJbd, _hcone⟩⟩ := ρ.normalized dt hs
  obtain ⟨ι_rel, hι_rel, hcmp_rel, _⟩ := hJrel ∅ ∅ le_rfl
  obtain ⟨z, hdz, hpz⟩ := exists_mf_virtual_lift B
    (ρ.localModel dt top top le_rfl) (ρ.obsModel dt top) (ρ.localPush dt top top le_rfl)
    x₀ hx₀ Ffr V ι_obs hι_obs hcmp_obs ι_rel hι_rel hcmp_rel
  have hdim : (ρ.subAtlas.atlas dt top).baseStrata.dim ⟨top, le_refl top⟩ =
      dt.vdim - (top.codim : ℤ) := by
    rw [ρ.subAtlas.baseStrata_eq]
    exact (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.stratification_dim dt top
  obtain ⟨z0, hz0, hsz⟩ := exists_rel_lift_of_localPush top hdim
    (ρ.relDiag dt) (ρ.obsDiag dt)
    (ρ.relTermIso dt top top le_rfl) (ρ.obsTermIso dt top top le_rfl)
    (ρ.relIso dt) (ρ.obsIso dt)
    (ρ.pushNat dt) (ρ.localPush dt top top le_rfl).push
    (ρ.pushNat_eq dt top top le_rfl) (ρ.sStar.app dt) (ρ.sStar_eq dt)
    z hdz (ρ.fundamentalCycle dt)
    (hfund_eq.trans (congrArg (fun u =>
      ((ρ.obsIso dt).inv.f 0).hom
        (((HA.vertexIncl (ρ.obsDiag dt) top).f 0).hom
          (((ρ.obsTermIso dt top top le_rfl).inv.f 0).hom u))) hpz.symm))
  -- 4. Conclude by `FA.DiagonalUnit.unit_of_fundamental`.
  have hqis : ∀ i, Function.Bijective
      (HomologicalComplex.homologyMap (ρ.replacement.π.app dt) i).hom := by
    intro i
    have : IsIso (HomologicalComplex.homologyMap (ρ.replacement.π.app dt) i) :=
      ρ.replacement.qis dt i
    exact ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap (ρ.replacement.π.app dt) i)
  unfold mfCoefficient
  rw [dif_pos hv0]
  exact unit_of_fundamental (ρ.sStar.app dt) (ρ.replacement.π.app dt)
    (ρ.fundamentalMap.app dt) (FreeResolution.cochainDegree dt) hdeg lam (ρ.lamTilde dt) z0
    (ρ.fundamentalCycle dt) hz0 gen hsz (ρ.fundamental_closed dt) (ρ.pi_lamTilde dt)
    (mf_lam_closed_diag ρ v hf hreg p q hpq) hqis (fun i => ρ.replacement.surj dt i)
    (ρ.constIso dt) (fun k hk => ρ.const_vanish dt k hk)
    (fun w hw hπ => ρ.fundamental_to_one dt hs w hw hπ)

end DiagCell

end DiagonalUnitMF

end ImplicitAtlas.Full.HF.MFResolutionDescent
end
