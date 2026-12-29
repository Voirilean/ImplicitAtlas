import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.Orient
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal.FaceRef
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceFace.Main
import ImplicitAtlas.Impl.Full.GA.ScalarOrient.Basic

/-!
# Reference homeomorphisms, base change, and germ-boundary transfer for `StepCorner`

Helper module split out from `OrientMain.lean` to keep elaboration fast and modular:
- `cornerRefHomeo`: canonical regular/boundary homeomorphisms for a corner reference map;
- `absCoeff_*`: base-change lemmas from `ℤ` to `R` on absolute chains and relief data;
- `germ_transfer_Z`: transports `GermBoundary` across chart homeomorphisms.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open scoped TensorProduct Classical

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.Orient

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Full.GA.UniversalIdent
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal
  (face_obs image_cornerRefIdx_restr image_cornerRefIdx_inc regDim_cornerRefIdx dimE_cornerRefIdx
   obsIncl_injective cornerRefIdx_injective cornerRefIdx_labelAt)
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction
  (obsIncl obsIncl_heq obsIncl_apply inclEquiv bdPart_boundaryLineMap)

/-! ### Space-cast homeomorphism and canonical reference homeomorphisms -/

private def spaceCastHomeo {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e : I = J) : C.space I ≃ₜ C.space J := by
  subst e
  exact Homeomorph.refl _

private theorem spaceCastHomeo_heq {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e : I = J) (y : C.space I) :
    HEq (spaceCastHomeo C e y) y := by
  subst e
  exact HEq.rfl

private theorem spaceCastHomeo_reg_iff {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e : I = J) (y : C.space I) :
    spaceCastHomeo C e y ∈ C.reg J ↔ y ∈ C.reg I := by
  subst e; rfl

private theorem spaceCastHomeo_bd_iff {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e : I = J) (y : C.space I) :
    spaceCastHomeo C e y ∈ C.bd J ↔ y ∈ C.bd I := by
  subst e; rfl

theorem cornerRefHomeo (c : GeomContext) (t : FlowTriple c.P)
    {s u : c.F.X.Strata t} (hs : s ≤ u)
    (mu : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
      C((closedA c.data t hs).charts.space I,
        (c.Atl.atlas t s).atlas.charts.space (I.image (cornerRefIdx c t hs))))
    (hmu : IsCornerRefMap c t hs mu)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u)) :
    ∃ (e_reg : (closedA c.data t hs).Regular I ≃ₜ
        (c.Atl.atlas t s).atlas.Regular (I.image (cornerRefIdx c t hs)))
      (e_bd : GA.BoundaryRegular (closedA c.data t hs) I ≃ₜ
        GA.BoundaryRegular (c.Atl.atlas t s).atlas (I.image (cornerRefIdx c t hs))),
      (∀ z, (e_reg z).val = mu I z.val) ∧
      (∀ z, (e_bd z).val = e_reg z.val) ∧
      (∀ z : (closedA c.data t hs).Regular I,
        z.val ∈ (closedA c.data t hs).charts.bd I ↔
          (e_reg z).val ∈ (c.Atl.atlas t s).atlas.charts.bd (I.image (cornerRefIdx c t hs))) := by
  have eI : (I.image (restrIdx c.subB.index hs)).image (Resolution.incIdx c.e t s) =
      I.image (cornerRefIdx c t hs) := by
    ext b
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨restrIdx c.subB.index hs a, ⟨a, ha, rfl⟩, rfl⟩
  let e_sp : (closedA c.data t hs).charts.space I ≃ₜ
      (c.Atl.atlas t s).atlas.charts.space (I.image (cornerRefIdx c t hs)) :=
    (c.data.ident.restr t s u hs I).trans
      ((c.hc t s (I.image (restrIdx c.subB.index hs))).trans
        (spaceCastHomeo (c.Atl.atlas t s).atlas.charts eI))
  have he_sp : ∀ y, e_sp y = mu I y := by
    intro y
    have hl : (c.Atl.atlas t u).chartLevel (I.image (Resolution.incIdx c.e t u))
        (c.hc t u I y.val) ≤ ⟨s, hs⟩ := by
      change ((c.Atl.atlas t u).chartLevel _ (c.hc t u I y.val)).1 ≤ s
      rw [← c.level t u I y.val]
      exact y.property
    have h1 := hmu I y hl
    have h2 := c.hc_restr t s u hs I y.val y.property hl
    have h3 := spaceCastHomeo_heq (c.Atl.atlas t s).atlas.charts eI
      (c.hc t s (I.image (restrIdx c.subB.index hs)) (c.data.ident.restr t s u hs I y))
    exact eq_of_heq (h3.trans (h2.trans h1.symm))
  have hreg_iff : ∀ y : (closedA c.data t hs).charts.space I,
      y ∈ (closedA c.data t hs).charts.reg I ↔
        e_sp y ∈ (c.Atl.atlas t s).atlas.charts.reg (I.image (cornerRefIdx c t hs)) := by
    intro y
    change y ∈ (closedA c.data t hs).charts.reg I ↔
      spaceCastHomeo (c.Atl.atlas t s).atlas.charts eI
        (c.hc t s _ (c.data.ident.restr t s u hs I y)) ∈ _
    rw [spaceCastHomeo_reg_iff]
    have hr1 := (c.data.ident.restr_isRestriction t s u hs).2.2.2.2.2.1 I y
    have hr2 := (c.restriction t s).2.2.2.2.2.1 (I.image (restrIdx c.subB.index hs))
      (c.data.ident.restr t s u hs I y)
    exact hr1.trans hr2
  have hbd_iff : ∀ y : (closedA c.data t hs).charts.space I,
      y ∈ (closedA c.data t hs).charts.bd I ↔
        e_sp y ∈ (c.Atl.atlas t s).atlas.charts.bd (I.image (cornerRefIdx c t hs)) := by
    intro y
    change y ∈ (closedA c.data t hs).charts.bd I ↔
      spaceCastHomeo (c.Atl.atlas t s).atlas.charts eI
        (c.hc t s _ (c.data.ident.restr t s u hs I y)) ∈ _
    rw [spaceCastHomeo_bd_iff]
    have hb2 := (c.restriction t s).2.2.2.2.2.2.1 (I.image (restrIdx c.subB.index hs))
      (c.data.ident.restr t s u hs I y)
    have hb1 : y ∈ (closedA c.data t hs).charts.bd I ↔
        c.data.ident.restr t s u hs I y ∈
          (c.subB.atlas t s).atlas.charts.bd (I.image (restrIdx c.subB.index hs)) := by
      rw [← (c.subB.atlas t s).chart_bd]
      change (c.subB.atlas t u).chartLevel I y.val < ⟨s, hs⟩ ↔
        (c.subB.atlas t s).chartLevel _ (c.data.ident.restr t s u hs I y) ∈
          (c.subB.atlas t s).baseStrata.boundary
      rw [show (c.subB.atlas t s).baseStrata.boundary = {v | v.1 < s} by
        rw [c.subB.baseStrata_eq t s]; rfl]
      change ((c.subB.atlas t u).chartLevel I y.val).1 < s ↔
        ((c.subB.atlas t s).chartLevel _ (c.data.ident.restr t s u hs I y)).1 < s
      rw [c.data.ident.restr_level t s u hs I y]
    exact hb1.trans hb2
  let e_reg : (closedA c.data t hs).Regular I ≃ₜ
      (c.Atl.atlas t s).atlas.Regular (I.image (cornerRefIdx c t hs)) :=
    { toFun := fun z => ⟨e_sp z.val, (hreg_iff z.val).mp z.property⟩
      invFun := fun w => ⟨e_sp.symm w.val, (hreg_iff (e_sp.symm w.val)).mpr (by
        rw [e_sp.apply_symm_apply]; exact w.property)⟩
      left_inv := fun z => Subtype.ext (e_sp.symm_apply_apply z.val)
      right_inv := fun w => Subtype.ext (e_sp.apply_symm_apply w.val)
      continuous_toFun := Continuous.subtype_mk (e_sp.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (e_sp.symm.continuous.comp continuous_subtype_val) _ }
  let e_bd : GA.BoundaryRegular (closedA c.data t hs) I ≃ₜ
      GA.BoundaryRegular (c.Atl.atlas t s).atlas (I.image (cornerRefIdx c t hs)) :=
    { toFun := fun z => ⟨e_reg z.val, (hbd_iff z.val.val).mp z.property⟩
      invFun := fun w => ⟨e_reg.symm w.val, (hbd_iff (e_reg.symm w.val).val).mpr (by
        have : e_sp (e_reg.symm w.val).val = w.val.val := e_sp.apply_symm_apply w.val.val
        rw [this]; exact w.property)⟩
      left_inv := fun z => Subtype.ext (e_reg.symm_apply_apply z.val)
      right_inv := fun w => Subtype.ext (e_reg.apply_symm_apply w.val)
      continuous_toFun := Continuous.subtype_mk (e_reg.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (e_reg.symm.continuous.comp continuous_subtype_val) _ }
  exact ⟨e_reg, e_bd, fun z => he_sp z.val, fun _ => rfl, fun z => hbd_iff z.val⟩

/-! ### Homeomorphism pushforward on point homology and relief data -/

private theorem pointMap_id_eq {U : Type} [TopologicalSpace U] (u : U) (n : ℕ)
    (hm : Set.MapsTo (ContinuousMap.id U) ({u}ᶜ : Set U) ({u}ᶜ : Set U))
    (a : HA.pointH ℤ u n) :
    HA.pointMap ℤ u u n (ContinuousMap.id U) hm a = a := by
  change (HomologicalComplex.homologyMap (HA.pairMap ℤ _ _ (ContinuousMap.id U) hm) n).hom a = a
  rw [HA.pairMap_id, HomologicalComplex.homologyMap_id]
  rfl

theorem pointMap_homeo_bij {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (e : U ≃ₜ V) (u : U) (v : V) (h : e u = v) (n : ℕ)
    (hm : Set.MapsTo (⟨e, e.continuous⟩ : C(U, V)) ({u}ᶜ : Set U) ({v}ᶜ : Set V)) :
    Function.Bijective (HA.pointMap ℤ u v n ⟨e, e.continuous⟩ hm) := by
  have h' : e.symm v = u := by rw [← h, e.symm_apply_apply]
  have hm' : Set.MapsTo (⟨e.symm, e.symm.continuous⟩ : C(V, U)) ({v}ᶜ : Set V) ({u}ᶜ : Set U) :=
    fun _ hx he => hx (e.symm.injective (he.trans h'.symm))
  refine Function.bijective_iff_has_inverse.mpr ⟨HA.pointMap ℤ v u n ⟨e.symm, e.symm.continuous⟩ hm',
    fun a => ?_, fun b => ?_⟩
  · have hcomp := (HA.Impl.LocalCross.pointMap_comp ℤ u v u n
      ⟨e, e.continuous⟩ ⟨e.symm, e.symm.continuous⟩ hm hm' a).symm
    refine hcomp.trans ?_
    have heq : (⟨e.symm, e.symm.continuous⟩ : C(V, U)).comp ⟨e, e.continuous⟩ = ContinuousMap.id U :=
      ContinuousMap.ext fun x => e.symm_apply_apply x
    exact (pointMap_congr (R := ℤ) u u n heq _ (fun _ hx => hx) a).trans
      (pointMap_id_eq u n (fun _ hx => hx) a)
  · have hcomp := (HA.Impl.LocalCross.pointMap_comp ℤ v u v n
      ⟨e.symm, e.symm.continuous⟩ ⟨e, e.continuous⟩ hm' hm b).symm
    refine hcomp.trans ?_
    have heq : (⟨e, e.continuous⟩ : C(U, V)).comp ⟨e.symm, e.symm.continuous⟩ = ContinuousMap.id V :=
      ContinuousMap.ext fun x => e.apply_symm_apply x
    exact (pointMap_congr (R := ℤ) v v n heq _ (fun _ hx => hx) b).trans
      (pointMap_id_eq v n (fun _ hx => hx) b)

private def castChain {R Y : Type} [CommRing R] [TopologicalSpace Y] {m n : ℕ} (h : m = n)
    (x : singularChain R Y m) : singularChain R Y n := h ▸ x

@[reducible] def bdMap {X1 X2 ι1 ι2 : Type} [TopologicalSpace X1] [CompactSpace X1] [T2Space X1]
    [TopologicalSpace X2] [CompactSpace X2] [T2Space X2] [DecidableEq ι1] [DecidableEq ι2]
    {d1 d2 : ℤ} {A1 : GA.Atlas X1 ι1 d1} {A2 : GA.Atlas X2 ι2 d2}
    {I1 : Finset ι1} {I2 : Finset ι2}
    (eb : GA.BoundaryRegular A1 I1 ≃ₜ GA.BoundaryRegular A2 I2) :
    C(↥(bdSet A1 I1), ↥(bdSet A2 I2)) :=
  ⟨eb, eb.continuous⟩

private theorem pm_cast_cl {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (f : C(U, V)) (u : U) (v : V) (hm : Set.MapsTo f ({u}ᶜ : Set U) ({v}ᶜ : Set V))
    {n1 n2 : ℕ} (hn : n1 = n2) (x : singularChain ℤ U n1)
    (hx : RelC ℤ ({u}ᶜ : Set U) n1 x) :
    castL (R := ℤ) v hn (HA.pointMap ℤ u v n1 f hm (cl ℤ ({u}ᶜ : Set U) n1 x)) =
      cl ℤ ({v}ᶜ : Set V) n2 (push ℤ n2 f (castChain hn x)) := by
  subst hn
  exact (pm_cl (R := ℤ) f hm hx).2

private theorem push_relC {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    {S : Set U} {T : Set V} (f : C(U, V)) (hf : Set.MapsTo f S T) :
    ∀ (m : ℕ) (a : singularChain ℤ U m), RelC ℤ S m a → RelC ℤ T m (push ℤ m f a)
  | 0, _, _ => rel_zero _ _
  | k + 1, a, ha => by
    rw [rel_succ] at ha ⊢
    rw [push_bd]
    exact push_supp f hf ha

private theorem homeo_push_data
    {M1 M2 : Type} [TopologicalSpace M1] [TopologicalSpace M2]
    {B1 : Set M1} {B2 : Set M2}
    (e : M1 ≃ₜ M2) (eb : ↥B1 ≃ₜ ↥B2) (heb : ∀ z : ↥B1, (eb z).val = e z.val)
    (K : Set M1) {n1 n2 : ℕ} (hn : n1 = n2)
    (a : singularChain ℤ ↥B1 (n1 - 1)) (b : singularChain ℤ M1 n1)
    (hdata : Data (B := B1) n1 K a b) :
    Data (B := B2) n2 (e '' K)
      (push ℤ (n2 - 1) ⟨eb, eb.continuous⟩ (castChain (congrArg (· - 1) hn) a))
      (push ℤ n2 ⟨e, e.continuous⟩ (castChain hn b)) := by
  subst hn
  let ebM : C(↥B1, ↥B2) := ⟨eb, eb.continuous⟩
  let eM : C(M1, M2) := ⟨e, e.continuous⟩
  change Data (B := B2) n1 (e '' K)
    (push ℤ (n1 - 1) ebM a)
    (push ℤ n1 eM b)
  have hrel_eb : RelC ℤ (Subtype.val ⁻¹' (e '' K)ᶜ : Set ↥B2) (n1 - 1)
      (push ℤ (n1 - 1) ebM a) := by
    have hmap : Set.MapsTo ebM
        (Subtype.val ⁻¹' Kᶜ : Set ↥B1)
        (Subtype.val ⁻¹' (e '' K)ᶜ : Set ↥B2) := by
      rintro w hw ⟨z, hz, hez⟩
      exact hw (e.injective (hez.trans (heb w)) ▸ hz)
    exact push_relC ebM hmap (n1 - 1) a hdata.1
  have hbd_e : GA.Impl.ReliefStalk.dd n1 (push ℤ n1 eM b) +
      push ℤ (n1 - 1) (jB B2) (push ℤ (n1 - 1) ebM a) ∈
      supp ℤ (e '' K)ᶜ (n1 - 1) := by
    have hmap : Set.MapsTo eM Kᶜ (e '' K)ᶜ := by
      rintro w hw ⟨z, hz, hez⟩
      exact hw (e.injective hez ▸ hz)
    have hcomp : (jB B2).comp ebM = eM.comp (jB B1) :=
      ContinuousMap.ext fun z => heb z
    have hdd : ∀ (n : ℕ) (x : singularChain ℤ M1 n),
        GA.Impl.ReliefStalk.dd n (push ℤ n eM x) =
        push ℤ (n - 1) eM (GA.Impl.ReliefStalk.dd n x) := by
      intro n x
      cases n with
      | zero => simp [GA.Impl.ReliefStalk.dd, push, map_zero]
      | succ k =>
        change bd ℤ k (push ℤ (k + 1) eM x) = push ℤ k eM (bd ℤ k x)
        exact push_bd ℤ k eM x
    have hcomp_push : push ℤ (n1 - 1) (jB B2) (push ℤ (n1 - 1) ebM a) =
      push ℤ (n1 - 1) eM (push ℤ (n1 - 1) (jB B1) a) := by
      calc push ℤ (n1 - 1) (jB B2) (push ℤ (n1 - 1) ebM a)
          = push ℤ (n1 - 1) ((jB B2).comp ebM) a :=
              (push_comp ℤ (n1 - 1) ebM (jB B2) a).symm
        _ = push ℤ (n1 - 1) (eM.comp (jB B1)) a := by rw [hcomp]
        _ = push ℤ (n1 - 1) eM (push ℤ (n1 - 1) (jB B1) a) :=
              push_comp ℤ (n1 - 1) (jB B1) eM a
    rw [hdd n1 b, hcomp_push, ← map_add]
    exact push_supp eM hmap hdata.2
  exact ⟨hrel_eb, hbd_e⟩

lemma zsmul_eq_int_smul {M : Type*} [AddCommGroup M] (m : Module ℤ M) (k : ℤ) (x : M) :
    k • x = @HSMul.hSMul ℤ M M (@instHSMul ℤ M (@SMulZeroClass.toSMul ℤ M _
      (@SMulWithZero.toSMulZeroClass ℤ M _ _ (@MulActionWithZero.toSMulWithZero ℤ M _ _
        (@Module.toMulActionWithZero ℤ M _ _ m))))) k x := by
  exact (@Int.cast_smul_eq_zsmul ℤ M _ _ m k x).symm

/-! ### Base-change helpers from `ℤ` to `R` on absolute chains -/

private theorem absCoeff_mem_supp (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y]
    (S : Set Y) (n : ℕ) (x : singularChain ℤ Y n) (hx : x ∈ supp ℤ S n) :
    VA.absCoeff ℤ R n x ∈ supp R S n := by
  rw [← pr_eq_zero] at hx ⊢
  have h : VA.relCoeff ℤ R S n (pr ℤ S n x) = pr R S n (VA.absCoeff ℤ R n x) :=
    VA.relCoeff_proj ℤ R S n x
  rw [hx, map_zero] at h
  exact h.symm

private theorem rel_sub {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y]
    {S : Set Y} {n : ℕ} {x y : singularChain R Y n}
    (hx : RelC R S n x) (hy : RelC R S n y) : RelC R S n (x - y) := by
  rw [sub_eq_add_neg, ← neg_one_smul R y]
  exact rel_add hx (rel_smul (-1) hy)

private theorem cl_sub {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y]
    {S : Set Y} {n : ℕ} {x y : singularChain R Y n}
    (hx : RelC R S n x) (hy : RelC R S n y) :
    cl R S n (x - y) = cl R S n x - cl R S n y := by
  rw [sub_eq_add_neg, ← neg_one_smul R y, cl_add hx (rel_smul (-1) hy), cl_smul (-1) hy,
    neg_one_smul, ← sub_eq_add_neg]

theorem absCoeff_rel (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y]
    (S : Set Y) (n : ℕ) (x : singularChain ℤ Y n) (hx : RelC ℤ S n x) :
    RelC R S n (VA.absCoeff ℤ R n x) := by
  cases n with
  | zero => exact rel_zero _ _
  | succ k =>
    rw [rel_succ] at hx ⊢
    rw [← GA.Impl.ScalarOrient.coeff_bd ℤ R k x]
    exact absCoeff_mem_supp R S k _ hx

theorem absCoeff_data (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]
    {B : Set M} (n : ℕ) (K : Set M) (a : singularChain ℤ ↥B (n - 1)) (b : singularChain ℤ M n)
    (h : Data n K a b) :
    Data n K (VA.absCoeff ℤ R (n - 1) a) (VA.absCoeff ℤ R n b) := by
  refine ⟨absCoeff_rel R _ (n - 1) a h.1, ?_⟩
  have hdd : GA.Impl.ReliefStalk.dd n (VA.absCoeff ℤ R n b) =
      VA.absCoeff ℤ R (n - 1) (GA.Impl.ReliefStalk.dd n b) := by
    cases n with
    | zero => simp [GA.Impl.ReliefStalk.dd]
    | succ k => exact (GA.Impl.ScalarOrient.coeff_bd ℤ R k b).symm
  rw [hdd, ← GA.Impl.ScalarOrient.coeff_push ℤ R (n - 1) (jB B) a, ← map_add]
  exact absCoeff_mem_supp R Kᶜ (n - 1) _ h.2

theorem absCoeff_isCoeffClass (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y]
    (S : Set Y) (n : ℕ) (x : singularChain ℤ Y n) (hx : RelC ℤ S n x) :
    GA.IsCoeffClass R S n (cl ℤ S n x) (cl R S n (VA.absCoeff ℤ R n x)) := by
  have hxR := absCoeff_rel R S n x hx
  obtain ⟨zZ, hzZ_i⟩ := lift_cycle (HA.singularPair ℤ S) n (pr ℤ S n x) hx
  obtain ⟨zR, hzR_i⟩ := lift_cycle (HA.singularPair R S) n (pr R S n (VA.absCoeff ℤ R n x)) hxR
  refine ⟨zZ, zR, ?_, ?_, ?_⟩
  · rw [cl_of hx, chainClass_eq (HA.singularPair ℤ S) n (pr ℤ S n x) hx zZ hzZ_i]
  · rw [cl_of hxR, chainClass_eq (HA.singularPair R S) n
      (pr R S n (VA.absCoeff ℤ R n x)) hxR zR hzR_i]
  · rw [hzR_i, hzZ_i]
    exact (VA.relCoeff_proj ℤ R S n x).symm

theorem absCoeff_pm (R : Type) [CommRing R] {Y Z : Type}
    [TopologicalSpace Y] [TopologicalSpace Z]
    (y : Y) (z : Z) (f : C(Y, Z)) (hm : Set.MapsTo f ({y}ᶜ : Set Y) ({z}ᶜ : Set Z))
    (n : ℕ) (x : singularChain ℤ Y n) (hx : RelC ℤ ({y}ᶜ : Set Y) n x)
    (w : singularChain ℤ Z n) (hw : RelC ℤ ({z}ᶜ : Set Z) n w)
    (heq : pm (R := ℤ) ({y}ᶜ : Set Y) ({z}ᶜ : Set Z) f hm n (cl ℤ ({y}ᶜ : Set Y) n x) =
      cl ℤ ({z}ᶜ : Set Z) n w) :
    pm (R := R) ({y}ᶜ : Set Y) ({z}ᶜ : Set Z) f hm n
        (cl R ({y}ᶜ : Set Y) n (VA.absCoeff ℤ R n x)) =
      cl R ({z}ᶜ : Set Z) n (VA.absCoeff ℤ R n w) := by
  have hxR := absCoeff_rel R ({y}ᶜ : Set Y) n x hx
  have hwR := absCoeff_rel R ({z}ᶜ : Set Z) n w hw
  have hpushZ := pm_cl (R := ℤ) f hm hx
  have hpushR := pm_cl (R := R) f hm hxR
  rw [hpushZ.2] at heq
  have hdiffZ : RelC ℤ ({z}ᶜ : Set Z) n (push ℤ n f x - w) :=
    rel_sub hpushZ.1 hw
  have h0Z : cl ℤ ({z}ᶜ : Set Z) n (push ℤ n f x - w) = 0 := by
    rw [cl_sub hpushZ.1 hw, heq, sub_self]
  obtain ⟨u, hu⟩ := (cl_eq_zero_iff hdiffZ).mp h0Z
  have huR : push R n f (VA.absCoeff ℤ R n x) - VA.absCoeff ℤ R n w -
      bd R n (VA.absCoeff ℤ R (n + 1) u) ∈ supp R ({z}ᶜ : Set Z) n := by
    have h1 := absCoeff_mem_supp R ({z}ᶜ : Set Z) n _ hu
    rw [map_sub, map_sub, GA.Impl.ScalarOrient.coeff_push, GA.Impl.ScalarOrient.coeff_bd] at h1
    exact h1
  have hdiffR : RelC R ({z}ᶜ : Set Z) n (push R n f (VA.absCoeff ℤ R n x) - VA.absCoeff ℤ R n w) :=
    rel_sub hpushR.1 hwR
  have h0R : cl R ({z}ᶜ : Set Z) n
      (push R n f (VA.absCoeff ℤ R n x) - VA.absCoeff ℤ R n w) = 0 :=
    (cl_eq_zero_iff hdiffR).mpr ⟨VA.absCoeff ℤ R (n + 1) u, huR⟩
  rw [cl_sub hpushR.1 hwR, sub_eq_zero] at h0R
  rw [hpushR.2]
  exact h0R

/-! ### Germ-boundary transfer across chart homeomorphisms -/

private theorem germ_transfer_Z_eq
    {M0 M1 N0 N1 : Type} [TopologicalSpace M0] [TopologicalSpace M1]
    [TopologicalSpace N0] [TopologicalSpace N1]
    (e0 : M0 ≃ₜ N0) (e1 : M1 ≃ₜ N1)
    (f0 : C(M0, M1)) (j : C(N0, N1))
    (hsq : ∀ z, j (e0 z) = e1 (f0 z))
    (y' : M0) {nA0 nA1 nB0 nB1 : ℕ}
    (hn0 : nA0 = nB0) (hn1 : nA1 = nB1) (hdeg : nA0 = nA1)
    (b0_Z : singularChain ℤ M0 nA0) (hb0_rel : RelC ℤ ({y'}ᶜ : Set M0) nA0 b0_Z)
    (a1_Z : singularChain ℤ M1 nA1) (ha1_rel : RelC ℤ ({f0 y'}ᶜ : Set M1) nA1 a1_Z)
    (hm : Set.MapsTo f0 ({y'}ᶜ : Set M0) ({f0 y'}ᶜ : Set M1))
    (hjm : Set.MapsTo j ({e0 y'}ᶜ : Set N0) ({j (e0 y')}ᶜ : Set N1))
    (hP : HEq
      (HA.pointMap ℤ (e0 y') (j (e0 y')) nB0 j hjm
        (cl ℤ ({e0 y'}ᶜ : Set N0) nB0 (push ℤ nB0 ⟨e0, e0.continuous⟩ (castChain hn0 b0_Z))))
      (cl ℤ ({j (e0 y')}ᶜ : Set N1) nB1 (push ℤ nB1 ⟨e1, e1.continuous⟩ (castChain hn1 a1_Z)))) :
    castL (R := ℤ) (f0 y') hdeg
        (pm (R := ℤ) ({y'}ᶜ : Set M0) ({f0 y'}ᶜ : Set M1) f0 hm nA0
          (cl ℤ ({y'}ᶜ : Set M0) nA0 b0_Z)) =
      cl ℤ ({f0 y'}ᶜ : Set M1) nA1 a1_Z := by
  subst hn0 hn1 hdeg
  have he1_m_y : Set.MapsTo (⟨e1, e1.continuous⟩ : C(M1, N1))
      ({f0 y'}ᶜ : Set M1) ({j (e0 y')}ᶜ : Set N1) :=
    fun _ hz h => hz (e1.injective (h.trans (hsq y')))
  have he0_m_y : Set.MapsTo (⟨e0, e0.continuous⟩ : C(M0, N0))
      ({y'}ᶜ : Set M0) ({e0 y'}ᶜ : Set N0) :=
    fun _ hz h => hz (e0.injective h)
  have hbij_y := pointMap_homeo_bij e1 (f0 y') (j (e0 y')) (hsq y').symm nA0 he1_m_y
  apply hbij_y.injective
  have hRHS : HA.pointMap ℤ (f0 y') (j (e0 y')) nA0 ⟨e1, e1.continuous⟩ he1_m_y
      (cl ℤ ({f0 y'}ᶜ : Set M1) nA0 a1_Z) =
      cl ℤ ({j (e0 y')}ᶜ : Set N1) nA0 (push ℤ nA0 ⟨e1, e1.continuous⟩ a1_Z) :=
    (pm_cl (R := ℤ) ⟨e1, e1.continuous⟩ he1_m_y ha1_rel).2
  have hLHS : HA.pointMap ℤ (f0 y') (j (e0 y')) nA0 ⟨e1, e1.continuous⟩ he1_m_y
      (HA.pointMap ℤ y' (f0 y') nA0 f0 hm (cl ℤ ({y'}ᶜ : Set M0) nA0 b0_Z)) =
      HA.pointMap ℤ (e0 y') (j (e0 y')) nA0 j hjm
        (cl ℤ ({e0 y'}ᶜ : Set N0) nA0 (push ℤ nA0 ⟨e0, e0.continuous⟩ b0_Z)) := by
    rw [← HA.Impl.LocalCross.pointMap_comp]
    have hcomp : (⟨e1, e1.continuous⟩ : C(M1, N1)).comp f0 =
        j.comp ⟨e0, e0.continuous⟩ := ContinuousMap.ext fun z => (hsq z).symm
    rw [pointMap_congr (R := ℤ) y' (j (e0 y')) nA0 hcomp _ (hjm.comp he0_m_y)]
    rw [HA.Impl.LocalCross.pointMap_comp]
    exact congrArg _ (pm_cl (R := ℤ) ⟨e0, e0.continuous⟩ he0_m_y hb0_rel).2
  exact hLHS.trans ((eq_of_heq hP).trans hRHS.symm)

private theorem germ_transfer_Z_step
    {Y0 Y1 κ0 κ1 : Type}
    [TopologicalSpace Y0] [CompactSpace Y0] [T2Space Y0]
    [TopologicalSpace Y1] [CompactSpace Y1] [T2Space Y1]
    [DecidableEq κ0] [DecidableEq κ1]
    {e0 e1 : ℤ}
    (B0 : GA.Atlas Y0 κ0 e0) (B1 : GA.Atlas Y1 κ1 e1)
    (K0 : Finset κ0) (K1 : Finset κ1)
    (j : C(B0.Regular K0, GA.BoundaryRegular B1 K1))
    (K0_p : Set (B0.Regular K0)) (hK0_p : IsCompact K0_p)
    (a0_p : singularChain ℤ ↥(bdSet B0 K0) (GA.regDim B0 K0 - 1))
    (b0_p : singularChain ℤ (B0.Regular K0) (GA.regDim B0 K0))
    (hdata0_p : Data (GA.regDim B0 K0) K0_p a0_p b0_p)
    (K1_p : Set (B1.Regular K1)) (hK1_p : IsCompact K1_p)
    (a1_p : singularChain ℤ ↥(bdSet B1 K1) (GA.regDim B1 K1 - 1))
    (b1_p : singularChain ℤ (B1.Regular K1) (GA.regDim B1 K1))
    (hdata1_p : Data (GA.regDim B1 K1) K1_p a1_p b1_p)
    (z : B0.Regular K0) (hm0 : z ∈ K0_p) (hz_nb : z.val ∉ B0.charts.bd K0)
    (wzv : B1.Regular K1) (wzp : wzv.val ∈ B1.charts.bd K1) (hm1 : wzv ∈ K1_p)
    (hjm : Set.MapsTo j ({z}ᶜ : Set (B0.Regular K0))
      ({(⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1)}ᶜ : Set (GA.BoundaryRegular B1 K1)))
    (hS : ∀ (a0_loc : GA.chartLine B0 K0 z ℤ) (a1_loc : GA.chartLine B1 K1 wzv ℤ),
      (mkCycle B0 K0 ℤ ⟨K0_p, hK0_p⟩ a0_p b0_p hdata0_p).Represents z hm0 a0_loc →
      (mkCycle B1 K1 ℤ ⟨K1_p, hK1_p⟩ a1_p b1_p hdata1_p).Represents wzv hm1 a1_loc →
      HEq (HA.pointMap ℤ z (⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1) (GA.regDim B0 K0) j hjm
            (intPart z hz_nb a0_loc))
          (bdPart wzv wzp a1_loc)) :
    HEq (HA.pointMap ℤ z (⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1) (GA.regDim B0 K0) j hjm
          (cl ℤ ({z}ᶜ : Set (B0.Regular K0)) (GA.regDim B0 K0) b0_p))
        (cl ℤ ({(⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1)}ᶜ : Set (GA.BoundaryRegular B1 K1))
          (GA.regDim B1 K1 - 1) a1_p) := by
  let x0 := cl ℤ ({z}ᶜ : Set (B0.Regular K0)) (GA.regDim B0 K0) b0_p
  let x1 : HA.pointH ℤ (⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1) (GA.regDim B1 K1 - 1) :=
    cl ℤ ({(⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1)}ᶜ : Set (GA.BoundaryRegular B1 K1))
      (GA.regDim B1 K1 - 1) a1_p
  let a0_loc : GA.chartLine B0 K0 z ℤ :=
    (eqToHom (GA.chartLine_of_not_bd B0 K0 z hz_nb ℤ).symm).hom x0
  have hint_eq : intPart z hz_nb a0_loc = x0 :=
    ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction.eqToHom_cancel'
      (GA.chartLine_of_not_bd B0 K0 z hz_nb ℤ) x0
  let a1_loc : GA.chartLine B1 K1 wzv ℤ :=
    (eqToHom (GA.chartLine_of_bd B1 K1 wzv wzp ℤ).symm).hom x1
  have hbd_eq : bdPart wzv wzp a1_loc = x1 :=
    ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction.eqToHom_cancel'
      (GA.chartLine_of_bd B1 K1 wzv wzp ℤ) x1
  have hrep0_y := represents B0 K0 ℤ ⟨K0_p, hK0_p⟩ a0_p b0_p hdata0_p z hm0 a0_loc
    (fun hb => absurd hb hz_nb) (fun _ => hint_eq)
  have hrep1_y := represents B1 K1 ℤ ⟨K1_p, hK1_p⟩ a1_p b1_p hdata1_p wzv hm1 a1_loc
    (fun _ => hbd_eq) (fun hb => absurd wzp hb)
  have hP := hS a0_loc a1_loc hrep0_y hrep1_y
  have heq_both : ∀ {α β : Type} {x₁ x₂ : α} {y₁ y₂ : β},
      x₁ = x₂ → y₁ = y₂ → HEq x₁ y₁ → HEq x₂ y₂ := by
    rintro _ _ _ _ _ _ rfl rfl h; exact h
  exact heq_both
    (congrArg (HA.pointMap ℤ z (⟨wzv, wzp⟩ : GA.BoundaryRegular B1 K1) (GA.regDim B0 K0) j hjm) hint_eq)
    hbd_eq hP

private theorem germ_transfer_Z_core
    {Y0 Y1 κ0 κ1 : Type}
    [TopologicalSpace Y0] [CompactSpace Y0] [T2Space Y0]
    [TopologicalSpace Y1] [CompactSpace Y1] [T2Space Y1]
    [DecidableEq κ0] [DecidableEq κ1]
    {e0 e1 : ℤ}
    (B0 : GA.Atlas Y0 κ0 e0) (B1 : GA.Atlas Y1 κ1 e1)
    (K0 : Finset κ0) (K1 : Finset κ1)
    (j : C(B0.Regular K0, GA.BoundaryRegular B1 K1))
    (y0'' : B0.Regular K0) (hy0'' : y0''.val ∈ B0.charts.bd K0)
    (v0 : GA.chartLine B0 K0 y0'' ℤ) (v1 : GA.chartLine B1 K1 (j y0'').val ℤ)
    (HG : GermBoundary j y0'' v0 v1)
    (K0_p : Set (B0.Regular K0)) (hK0_p : IsCompact K0_p)
    (hy0_int : y0'' ∈ interior K0_p)
    (a0_p : singularChain ℤ ↥(bdSet B0 K0) (GA.regDim B0 K0 - 1))
    (b0_p : singularChain ℤ (B0.Regular K0) (GA.regDim B0 K0))
    (hdata0_p : Data (GA.regDim B0 K0) K0_p a0_p b0_p)
    (hv0_p : (eqToHom (GA.chartLine_of_bd B0 K0 y0'' hy0'' ℤ)).hom v0 =
      cl ℤ ({⟨y0'', hy0''⟩}ᶜ : Set (GA.BoundaryRegular B0 K0)) (GA.regDim B0 K0 - 1) a0_p)
    (K1_p : Set (B1.Regular K1)) (hK1_p : IsCompact K1_p)
    (hy1_int : (j y0'').val ∈ interior K1_p)
    (a1_p : singularChain ℤ ↥(bdSet B1 K1) (GA.regDim B1 K1 - 1))
    (b1_p : singularChain ℤ (B1.Regular K1) (GA.regDim B1 K1))
    (hdata1_p : Data (GA.regDim B1 K1) K1_p a1_p b1_p)
    (hv1_p : (eqToHom (GA.chartLine_of_bd B1 K1 (j y0'').val (j y0'').property ℤ)).hom v1 =
      cl ℤ ({j y0''}ᶜ : Set (GA.BoundaryRegular B1 K1)) (GA.regDim B1 K1 - 1) a1_p) :
    ∃ V0 : Set (B0.Regular K0), IsOpen V0 ∧ y0'' ∈ V0 ∧
      ∀ z ∈ V0, z ∈ K0_p → (j z).val ∈ K1_p → z.val ∉ B0.charts.bd K0 →
        ∀ (hjm : Set.MapsTo j ({z}ᶜ : Set (B0.Regular K0))
            ({j z}ᶜ : Set (GA.BoundaryRegular B1 K1))),
          HEq
            (HA.pointMap ℤ z (j z) (GA.regDim B0 K0) j hjm
              (cl ℤ ({z}ᶜ : Set (B0.Regular K0)) (GA.regDim B0 K0) b0_p))
            (cl ℤ ({j z}ᶜ : Set (GA.BoundaryRegular B1 K1)) (GA.regDim B1 K1 - 1) a1_p) := by
  let rc0 := mkCycle B0 K0 ℤ ⟨K0_p, hK0_p⟩ a0_p b0_p hdata0_p
  let rc1 := mkCycle B1 K1 ℤ ⟨K1_p, hK1_p⟩ a1_p b1_p hdata1_p
  have hrep0 : rc0.Represents y0'' (interior_subset hy0_int) v0 :=
    represents B0 K0 ℤ ⟨K0_p, hK0_p⟩ a0_p b0_p hdata0_p
      y0'' (interior_subset hy0_int) v0 (fun _ => hv0_p) (fun hb => absurd hy0'' hb)
  have hrep1_aux : ∀ (wy : GA.BoundaryRegular B1 K1) (hy1 : wy.val ∈ interior K1_p)
      (v : GA.chartLine B1 K1 wy.val ℤ),
      (eqToHom (GA.chartLine_of_bd B1 K1 wy.val wy.property ℤ)).hom v =
        cl ℤ ({wy}ᶜ : Set (GA.BoundaryRegular B1 K1)) (GA.regDim B1 K1 - 1) a1_p →
      rc1.Represents wy.val (interior_subset hy1) v := by
    rintro ⟨wyv, wyp⟩ hy1 v hv
    exact represents B1 K1 ℤ ⟨K1_p, hK1_p⟩ a1_p b1_p hdata1_p
      wyv (interior_subset hy1) v (fun _ => hv) (fun hb => absurd wyp hb)
  have hrep1 : rc1.Represents (j y0'').val (interior_subset hy1_int) v1 :=
    hrep1_aux (j y0'') hy1_int v1 hv1_p
  have hev := HG ⟨K0_p, hK0_p⟩ hy0_int rc0 hrep0 ⟨K1_p, hK1_p⟩ hy1_int rc1 hrep1
  rw [Filter.eventually_iff_exists_mem] at hev
  obtain ⟨S0, hS0_nhds, hS0⟩ := hev
  obtain ⟨V0, hV0S, hV0_open, hy0V0⟩ := mem_nhds_iff.mp hS0_nhds
  refine ⟨V0, hV0_open, hy0V0, fun z hzV hm0 hm1 hz_nb hjm => ?_⟩
  have hcall : ∀ (wz : GA.BoundaryRegular B1 K1) (hm1' : wz.val ∈ K1_p)
      (hjm' : Set.MapsTo j ({z}ᶜ : Set (B0.Regular K0)) ({wz}ᶜ : Set (GA.BoundaryRegular B1 K1)))
      (hS' : ∀ (a0l : GA.chartLine B0 K0 z ℤ) (a1l : GA.chartLine B1 K1 wz.val ℤ),
        rc0.Represents z hm0 a0l → rc1.Represents wz.val hm1' a1l →
        HEq (HA.pointMap ℤ z wz (GA.regDim B0 K0) j hjm' (intPart z hz_nb a0l))
            (bdPart wz.val wz.property a1l)),
      HEq (HA.pointMap ℤ z wz (GA.regDim B0 K0) j hjm'
            (cl ℤ ({z}ᶜ : Set (B0.Regular K0)) (GA.regDim B0 K0) b0_p))
          (cl ℤ ({wz}ᶜ : Set (GA.BoundaryRegular B1 K1)) (GA.regDim B1 K1 - 1) a1_p) := by
    rintro ⟨wzv, wzp⟩ hm1' hjm' hS'
    exact germ_transfer_Z_step B0 B1 K0 K1 j K0_p hK0_p a0_p b0_p hdata0_p
      K1_p hK1_p a1_p b1_p hdata1_p z hm0 hz_nb wzv wzp hm1' hjm' hS'
  exact hcall (j z) hm1 hjm (fun a0l a1l hr0 hr1 => hS0 z (hV0S hzV) hm0 hm1 hz_nb a0l a1l hr0 hr1 hjm)

private theorem germ_transfer_Z_nhd
    {X0 X1 Y0 Y1 ι0 ι1 κ0 κ1 : Type}
    [TopologicalSpace X0] [CompactSpace X0] [T2Space X0]
    [TopologicalSpace X1] [CompactSpace X1] [T2Space X1]
    [TopologicalSpace Y0] [CompactSpace Y0] [T2Space Y0]
    [TopologicalSpace Y1] [CompactSpace Y1] [T2Space Y1]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq κ0] [DecidableEq κ1]
    {d0 d1 e0 e1 : ℤ}
    (A0 : GA.Atlas X0 ι0 d0) (A1 : GA.Atlas X1 ι1 d1)
    (B0 : GA.Atlas Y0 κ0 e0) (B1 : GA.Atlas Y1 κ1 e1)
    (I0 : Finset ι0) (I1 : Finset ι1) (K0 : Finset κ0) (K1 : Finset κ1)
    (e0_reg : A0.Regular I0 ≃ₜ B0.Regular K0)
    (e0_bd : GA.BoundaryRegular A0 I0 ≃ₜ GA.BoundaryRegular B0 K0)
    (he0_bd : ∀ z, (e0_bd z).val = e0_reg z.val)
    (he0_bd_iff : ∀ z : A0.Regular I0, z.val ∈ A0.charts.bd I0 ↔ (e0_reg z).val ∈ B0.charts.bd K0)
    (e1_reg : A1.Regular I1 ≃ₜ B1.Regular K1)
    (e1_bd : GA.BoundaryRegular A1 I1 ≃ₜ GA.BoundaryRegular B1 K1)
    (he1_bd : ∀ z, (e1_bd z).val = e1_reg z.val)
    (f0 : C(A0.Regular I0, GA.BoundaryRegular A1 I1))
    (j : C(B0.Regular K0, GA.BoundaryRegular B1 K1))
    (hjinj : Function.Injective j)
    (hsq : ∀ z, j (e0_reg z) = e1_bd (f0 z))
    (hn0 : GA.regDim A0 I0 = GA.regDim B0 K0)
    (hn1 : GA.regDim A1 I1 = GA.regDim B1 K1)
    (y0 : GA.BoundaryRegular A0 I0) (y1 : GA.BoundaryRegular A1 I1)
    (y0'' : B0.Regular K0) (hy0'' : y0''.val ∈ B0.charts.bd K0)
    (hy0_eq : e0_reg y0.val = y0'') (hy1_eq : e1_bd y1 = j y0'')
    (v0 : GA.chartLine B0 K0 y0'' ℤ) (v1 : GA.chartLine B1 K1 (j y0'').val ℤ)
    (HG : GermBoundary j y0'' v0 v1)
    (W0 : Opens (A0.Regular I0)) (K0_set : Set (A0.Regular I0))
    (hK0 : IsCompact K0_set) (hW0K : (W0 : Set _) ⊆ K0_set) (hy0W : y0.val ∈ W0)
    (a0_Z : singularChain ℤ ↥(bdSet A0 I0) (GA.regDim A0 I0 - 1))
    (b0_Z : singularChain ℤ (A0.Regular I0) (GA.regDim A0 I0))
    (hdata0 : Data (GA.regDim A0 I0) K0_set a0_Z b0_Z)
    (hv0_eq : (eqToHom (GA.chartLine_of_bd B0 K0 y0'' hy0'' ℤ)).hom v0 =
      castL (R := ℤ) (⟨y0'', hy0''⟩ : GA.BoundaryRegular B0 K0) (congrArg (· - 1) hn0)
        (HA.pointMap ℤ y0 ⟨y0'', hy0''⟩ (GA.regDim A0 I0 - 1)
          ⟨e0_bd, e0_bd.continuous⟩
          (fun _ hz h => hz (e0_bd.injective (h.trans (Subtype.ext ((he0_bd y0).trans hy0_eq)).symm)))
          (cl ℤ ({y0}ᶜ : Set (GA.BoundaryRegular A0 I0)) (GA.regDim A0 I0 - 1) a0_Z)))
    (W1 : Opens (A1.Regular I1)) (K1_set : Set (A1.Regular I1))
    (hK1 : IsCompact K1_set) (hW1K : (W1 : Set _) ⊆ K1_set) (hy1W : y1.val ∈ W1)
    (a1_Z : singularChain ℤ ↥(bdSet A1 I1) (GA.regDim A1 I1 - 1))
    (b1_Z : singularChain ℤ (A1.Regular I1) (GA.regDim A1 I1))
    (hdata1 : Data (GA.regDim A1 I1) K1_set a1_Z b1_Z)
    (hv1_eq : (eqToHom (GA.chartLine_of_bd B1 K1 (j y0'').val (j y0'').property ℤ)).hom v1 =
      castL (R := ℤ) (j y0'') (congrArg (· - 1) hn1)
        (HA.pointMap ℤ y1 (j y0'') (GA.regDim A1 I1 - 1) ⟨e1_bd, e1_bd.continuous⟩
          (fun _ hz h => hz (e1_bd.injective (h.trans hy1_eq.symm)))
          (cl ℤ ({y1}ᶜ : Set (GA.BoundaryRegular A1 I1)) (GA.regDim A1 I1 - 1) a1_Z))) :
    ∃ (U : Opens (A0.Regular I0)),
      y0.val ∈ U ∧ U.1 ⊆ W0.1 ∧
      ∀ y' ∈ (U : Set _), y' ∉ bdSet A0 I0 →
        RelC ℤ ({f0 y'}ᶜ : Set (GA.BoundaryRegular A1 I1)) (GA.regDim A1 I1 - 1) a1_Z ∧
        ∀ (hjm : Set.MapsTo j ({e0_reg y'}ᶜ : Set (B0.Regular K0))
            ({j (e0_reg y')}ᶜ : Set (GA.BoundaryRegular B1 K1))),
          HEq
            (HA.pointMap ℤ (e0_reg y') (j (e0_reg y')) (GA.regDim B0 K0) j hjm
              (cl ℤ ({e0_reg y'}ᶜ : Set (B0.Regular K0)) (GA.regDim B0 K0)
                (push ℤ (GA.regDim B0 K0) ⟨e0_reg, e0_reg.continuous⟩ (castChain hn0 b0_Z))))
            (cl ℤ ({j (e0_reg y')}ᶜ : Set (GA.BoundaryRegular B1 K1)) (GA.regDim B1 K1 - 1)
              (push ℤ (GA.regDim B1 K1 - 1) ⟨e1_bd, e1_bd.continuous⟩ (castChain (congrArg (· - 1) hn1) a1_Z))) := by
  have hK0_c : IsCompact (e0_reg '' K0_set) := hK0.image e0_reg.continuous
  have hK1_c : IsCompact (e1_reg '' K1_set) := hK1.image e1_reg.continuous
  have hdata0_p := homeo_push_data e0_reg e0_bd he0_bd K0_set hn0 a0_Z b0_Z hdata0
  have hdata1_p := homeo_push_data e1_reg e1_bd he1_bd K1_set hn1 a1_Z b1_Z hdata1
  have hy0_int : y0'' ∈ interior (e0_reg '' K0_set) := by
    rw [← hy0_eq]
    exact interior_maximal (Set.image_mono hW0K) (e0_reg.isOpenMap _ W0.2) ⟨y0.val, hy0W, rfl⟩
  have hy1_int : (j y0'').val ∈ interior (e1_reg '' K1_set) := by
    have : (j y0'').val = e1_reg y1.val := by rw [← hy1_eq, he1_bd]
    rw [this]
    exact interior_maximal (Set.image_mono hW1K) (e1_reg.isOpenMap _ W1.2) ⟨y1.val, hy1W, rfl⟩
  have hv0_p := hv0_eq.trans (pm_cast_cl (⟨e0_bd, e0_bd.continuous⟩ : C(GA.BoundaryRegular A0 I0, GA.BoundaryRegular B0 K0))
    y0 ⟨y0'', hy0''⟩
    (fun _ hz h => hz (e0_bd.injective (h.trans (Subtype.ext ((he0_bd y0).trans hy0_eq)).symm)))
    (congrArg (· - 1) hn0) a0_Z (data_relB hdata0 y0 (hW0K hy0W)))
  have hv1_p := hv1_eq.trans (pm_cast_cl (⟨e1_bd, e1_bd.continuous⟩ : C(GA.BoundaryRegular A1 I1, GA.BoundaryRegular B1 K1))
    y1 (j y0'')
    (fun _ hz h => hz (e1_bd.injective (h.trans hy1_eq.symm)))
    (congrArg (· - 1) hn1) a1_Z (data_relB hdata1 y1 (hW1K hy1W)))
  obtain ⟨V0, hV0_open, hy0V0, hV0⟩ :=
    germ_transfer_Z_core B0 B1 K0 K1 j y0'' hy0'' v0 v1 HG
      (e0_reg '' K0_set) hK0_c hy0_int _ _ hdata0_p hv0_p
      (e1_reg '' K1_set) hK1_c hy1_int _ _ hdata1_p hv1_p
  have hf0_y0 : f0 y0.val = y1 :=
    e1_bd.injective ((hsq y0.val).symm.trans ((congrArg j hy0_eq).trans hy1_eq.symm))
  let U : Opens (A0.Regular I0) :=
    ⟨(W0 : Set _) ∩ f0 ⁻¹' ((Subtype.val : GA.BoundaryRegular A1 I1 → _) ⁻¹' (W1 : Set _)) ∩
      e0_reg ⁻¹' V0,
      (W0.2.inter ((W1.2.preimage continuous_subtype_val).preimage f0.continuous)).inter
        (hV0_open.preimage e0_reg.continuous)⟩
  refine ⟨U, ⟨⟨hy0W, by show (f0 y0.val).val ∈ W1; rw [hf0_y0]; exact hy1W⟩,
    by show e0_reg y0.val ∈ V0; rw [hy0_eq]; exact hy0V0⟩, fun _ hz => hz.1.1, ?_⟩
  intro y' hy' hy'B
  have hy'_K0 : y' ∈ K0_set := hW0K hy'.1.1
  have hfy'_K1 : (f0 y').val ∈ K1_set := hW1K hy'.1.2
  refine ⟨data_relB hdata1 (f0 y') hfy'_K1, fun hjm => ?_⟩
  have he0y'_nb : (e0_reg y').val ∉ B0.charts.bd K0 := mt (he0_bd_iff y').mpr hy'B
  have hm0 : e0_reg y' ∈ e0_reg '' K0_set := ⟨y', hy'_K0, rfl⟩
  have hm1 : (j (e0_reg y')).val ∈ e1_reg '' K1_set := by
    rw [hsq y', he1_bd]; exact ⟨(f0 y').val, hfy'_K1, rfl⟩
  exact hV0 (e0_reg y') hy'.2 hm0 hm1 he0y'_nb hjm

theorem germ_transfer_Z
    {X0 X1 Y0 Y1 ι0 ι1 κ0 κ1 : Type}
    [TopologicalSpace X0] [CompactSpace X0] [T2Space X0]
    [TopologicalSpace X1] [CompactSpace X1] [T2Space X1]
    [TopologicalSpace Y0] [CompactSpace Y0] [T2Space Y0]
    [TopologicalSpace Y1] [CompactSpace Y1] [T2Space Y1]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq κ0] [DecidableEq κ1]
    {d0 d1 e0 e1 : ℤ}
    (A0 : GA.Atlas X0 ι0 d0) (A1 : GA.Atlas X1 ι1 d1)
    (B0 : GA.Atlas Y0 κ0 e0) (B1 : GA.Atlas Y1 κ1 e1)
    (I0 : Finset ι0) (I1 : Finset ι1) (K0 : Finset κ0) (K1 : Finset κ1)
    (e0_reg : A0.Regular I0 ≃ₜ B0.Regular K0)
    (e0_bd : GA.BoundaryRegular A0 I0 ≃ₜ GA.BoundaryRegular B0 K0)
    (he0_bd : ∀ z, (e0_bd z).val = e0_reg z.val)
    (he0_bd_iff : ∀ z : A0.Regular I0, z.val ∈ A0.charts.bd I0 ↔ (e0_reg z).val ∈ B0.charts.bd K0)
    (e1_reg : A1.Regular I1 ≃ₜ B1.Regular K1)
    (e1_bd : GA.BoundaryRegular A1 I1 ≃ₜ GA.BoundaryRegular B1 K1)
    (he1_bd : ∀ z, (e1_bd z).val = e1_reg z.val)
    (f0 : C(A0.Regular I0, GA.BoundaryRegular A1 I1))
    (j : C(B0.Regular K0, GA.BoundaryRegular B1 K1))
    (hjinj : Function.Injective j)
    (hsq : ∀ z, j (e0_reg z) = e1_bd (f0 z))
    (hn0 : GA.regDim A0 I0 = GA.regDim B0 K0)
    (hn1 : GA.regDim A1 I1 = GA.regDim B1 K1)
    (hdeg : GA.regDim A0 I0 = GA.regDim A1 I1 - 1)
    (y0 : GA.BoundaryRegular A0 I0) (y1 : GA.BoundaryRegular A1 I1)
    (y0'' : B0.Regular K0) (hy0'' : y0''.val ∈ B0.charts.bd K0)
    (hy0_eq : e0_reg y0.val = y0'') (hy1_eq : e1_bd y1 = j y0'')
    (v0 : GA.chartLine B0 K0 y0'' ℤ) (v1 : GA.chartLine B1 K1 (j y0'').val ℤ)
    (HG : GermBoundary j y0'' v0 v1)
    (W0 : Opens (A0.Regular I0)) (K0_set : Set (A0.Regular I0))
    (hK0 : IsCompact K0_set) (hW0K : (W0 : Set _) ⊆ K0_set) (hy0W : y0.val ∈ W0)
    (a0_Z : singularChain ℤ ↥(bdSet A0 I0) (GA.regDim A0 I0 - 1))
    (b0_Z : singularChain ℤ (A0.Regular I0) (GA.regDim A0 I0))
    (hdata0 : Data (GA.regDim A0 I0) K0_set a0_Z b0_Z)
    (hv0_eq : (eqToHom (GA.chartLine_of_bd B0 K0 y0'' hy0'' ℤ)).hom v0 =
      castL (R := ℤ) (⟨y0'', hy0''⟩ : GA.BoundaryRegular B0 K0) (congrArg (· - 1) hn0)
        (HA.pointMap ℤ y0 ⟨y0'', hy0''⟩ (GA.regDim A0 I0 - 1)
          ⟨e0_bd, e0_bd.continuous⟩
          (fun _ hz h => hz (e0_bd.injective (h.trans (Subtype.ext ((he0_bd y0).trans hy0_eq)).symm)))
          (cl ℤ ({y0}ᶜ : Set (GA.BoundaryRegular A0 I0)) (GA.regDim A0 I0 - 1) a0_Z)))
    (W1 : Opens (A1.Regular I1)) (K1_set : Set (A1.Regular I1))
    (hK1 : IsCompact K1_set) (hW1K : (W1 : Set _) ⊆ K1_set) (hy1W : y1.val ∈ W1)
    (a1_Z : singularChain ℤ ↥(bdSet A1 I1) (GA.regDim A1 I1 - 1))
    (b1_Z : singularChain ℤ (A1.Regular I1) (GA.regDim A1 I1))
    (hdata1 : Data (GA.regDim A1 I1) K1_set a1_Z b1_Z)
    (hv1_eq : (eqToHom (GA.chartLine_of_bd B1 K1 (j y0'').val (j y0'').property ℤ)).hom v1 =
      castL (R := ℤ) (j y0'') (congrArg (· - 1) hn1)
        (HA.pointMap ℤ y1 (j y0'') (GA.regDim A1 I1 - 1) ⟨e1_bd, e1_bd.continuous⟩
          (fun _ hz h => hz (e1_bd.injective (h.trans hy1_eq.symm)))
          (cl ℤ ({y1}ᶜ : Set (GA.BoundaryRegular A1 I1)) (GA.regDim A1 I1 - 1) a1_Z))) :
    ∃ (U : Opens (A0.Regular I0)),
      y0.val ∈ U ∧ U.1 ⊆ W0.1 ∧
      ∀ y' ∈ (U : Set _), y' ∉ bdSet A0 I0 →
        RelC ℤ ({f0 y'}ᶜ : Set (GA.BoundaryRegular A1 I1)) (GA.regDim A1 I1 - 1) a1_Z ∧
        ∀ (hm : Set.MapsTo f0 ({y'}ᶜ : Set (A0.Regular I0)) ({f0 y'}ᶜ : Set (GA.BoundaryRegular A1 I1))),
          castL (R := ℤ) (f0 y') hdeg
            (pm (R := ℤ) ({y'}ᶜ : Set (A0.Regular I0)) ({f0 y'}ᶜ : Set (GA.BoundaryRegular A1 I1)) f0 hm (GA.regDim A0 I0)
              (cl ℤ ({y'}ᶜ : Set (A0.Regular I0)) (GA.regDim A0 I0) b0_Z)) =
          cl ℤ ({f0 y'}ᶜ : Set (GA.BoundaryRegular A1 I1)) (GA.regDim A1 I1 - 1) a1_Z := by
  obtain ⟨U, hy0U, hUW, hU⟩ :=
    germ_transfer_Z_nhd A0 A1 B0 B1 I0 I1 K0 K1 e0_reg e0_bd he0_bd he0_bd_iff
      e1_reg e1_bd he1_bd f0 j hjinj hsq hn0 hn1 y0 y1 y0'' hy0'' hy0_eq hy1_eq
      v0 v1 HG W0 K0_set hK0 hW0K hy0W a0_Z b0_Z hdata0 hv0_eq
      W1 K1_set hK1 hW1K hy1W a1_Z b1_Z hdata1 hv1_eq
  refine ⟨U, hy0U, hUW, fun y' hy' hy'B => ?_⟩
  obtain ⟨ha1_rel, hP_all⟩ := hU y' hy' hy'B
  refine ⟨ha1_rel, fun hm => ?_⟩
  have hjm : Set.MapsTo j ({e0_reg y'}ᶜ : Set (B0.Regular K0))
      ({j (e0_reg y')}ᶜ : Set (GA.BoundaryRegular B1 K1)) :=
    fun _ hz h => hz (hjinj h)
  exact germ_transfer_Z_eq (M1 := GA.BoundaryRegular A1 I1) (N1 := GA.BoundaryRegular B1 K1)
    e0_reg e1_bd f0 j hsq y' hn0 (congrArg (· - 1) hn1) hdeg
    b0_Z (data_relI hdata0 y' (hW0K (hUW hy')) hy'B) a1_Z ha1_rel hm hjm (hP_all hjm)

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.Orient

end
