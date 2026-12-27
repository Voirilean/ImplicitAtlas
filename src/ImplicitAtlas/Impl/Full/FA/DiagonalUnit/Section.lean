import Mathlib
import ImplicitAtlas.Specs.Full.VA.GlobalObstructionPush
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.VA.BoundaryPartial
import ImplicitAtlas.Impl.Full.VA.TwistedPartial.Projection
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Empty.Proof

/-!
Two facts about the virtual cochains of an implicit atlas (Pardon, arXiv:1309.2370v6, §4.2),
used for the diagonal flow space of §7.7.

* A point of the global chart `X_∅` which is regular gives a section of the obstruction
  projection, so every closed element of degree `0` of `C_{-•}(E;A)` is the push-forward of a
  closed virtual chain carried by the vertex `I = J = ∅`.
* If the atlas has empty boundary, the boundary cochains vanish.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Classical TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.DiagonalUnit

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

theorem subsingleton_of_isZeroM {R : Type} [CommRing R] {M : ModuleCat.{0} R} (h : IsZero M) :
    Subsingleton M := by
  have e : 𝟙 M = 0 := h.eq_of_src _ _
  have z : ∀ a : M, a = 0 := fun a => by
    have ha := congrArg (fun f => f.hom a) e
    simpa using ha
  exact ⟨fun a b => (z a).trans (z b).symm⟩

/-! ### A section of the obstruction projection at a regular point -/

section Sec

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (B : GA.Atlas X ι d)
  (R : Type) [CommRing R] (x₀ : B.charts.space ∅) (hx₀ : x₀ ∈ B.charts.reg ∅)

include hx₀ in
theorem secPoint_mem (w : GA.E B.lab Finset.univ) :
    ((w, fun _ => (0 : ℝ), x₀) : GA.E B.lab Finset.univ × (ι → ℝ) × B.charts.space ∅) ∈
      deform B ∅ ∅ := by
  have key : ∀ I : Finset ι, I = ∅ → ∃ y ∈ B.charts.reg I, GA.Foot B.transitions I ∅ x₀ y := by
    intro I hI
    subst hI
    exact ⟨x₀, hx₀, (B.compatible.1 ∅ x₀ x₀).2 rfl⟩
  refine ⟨Finset.Subset.refl _, hx₀, fun _ => le_refl _, fun _ _ => rfl,
    fun a => absurd a.2 (Finset.not_mem_empty _), key _ ?_⟩
  ext a
  simp [positiveIndex]

def secMapPoint : C(GA.E B.lab Finset.univ, ↥(deform B ∅ ∅)) :=
  ⟨fun w => ⟨(w, fun _ => (0 : ℝ), x₀), secPoint_mem B x₀ hx₀ w⟩,
    (continuous_id.prod_mk continuous_const).subtype_mk _⟩

theorem secMapPoint_mapsTo :
    Set.MapsTo (secMapPoint B x₀ hx₀) ({0}ᶜ : Set (GA.E B.lab Finset.univ))
      (supp B ∅ ∅ (fullSupport X))ᶜ :=
  fun _ hw hs => hw hs.1

def rawSec : vectorPair R B.lab Finset.univ ⟶
    HA.singularPair R (supp B ∅ ∅ (fullSupport X))ᶜ :=
  HA.pairMap R _ _ (secMapPoint B x₀ hx₀) (secMapPoint_mapsTo B x₀ hx₀)

theorem rawSec_obstruction : rawSec B R x₀ hx₀ ≫ rawObstruction B R ∅ ∅ = 𝟙 _ := by
  unfold rawSec rawObstruction
  rw [HA.pairMap_comp]
  refine Eq.trans ?_ (HA.pairMap_id R ({0}ᶜ : Set (GA.E B.lab Finset.univ)) (fun _ h => h))
  exact RelativePartial.pairCongr fun _ => rfl

theorem secMapPoint_act (g : GA.Gamma B.lab Finset.univ) (w : GA.E B.lab Finset.univ) :
    secMapPoint B x₀ hx₀ (GA.rhoMap B.lab Finset.univ g w) =
      deformAct B ∅ ∅ g (secMapPoint B x₀ hx₀ w) := by
  have h1 : Subsingleton (GA.Gamma B.lab (∅ : Finset ι)) := by
    unfold GA.Gamma
    infer_instance
  have h2 : B.charts.act ∅ (GA.gammaRes B.lab (Finset.subset_univ ∅) g) x₀ = x₀ := by
    rw [Subsingleton.elim (GA.gammaRes B.lab (Finset.subset_univ ∅) g) 1]
    exact B.charts.act_one ∅ x₀
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext rfl h2.symm)

theorem rawSec_equivariant (g : GA.Gamma B.lab Finset.univ) :
    vectorAction R B.lab Finset.univ g ≫ rawSec B R x₀ hx₀ =
      rawSec B R x₀ hx₀ ≫ deformChainAct B R ∅ ∅ (fullSupport X) g := by
  unfold rawSec deformChainAct vectorAction
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr (secMapPoint_act B x₀ hx₀ g)

def twistedSec : vectorChains R B.lab Finset.univ ⟶ twistedChains B R ∅ ∅ (fullSupport X) :=
  fixedMap R B.lab Finset.univ _ (vectorAction R B.lab Finset.univ) _
    (deformChainAct B R ∅ ∅ (fullSupport X)) (rawSec B R x₀ hx₀)
    (rawSec_equivariant B R x₀ hx₀)

theorem twistedSec_obstruction :
    twistedSec B R x₀ hx₀ ≫ twistedObstruction B R ∅ ∅ = 𝟙 _ := by
  unfold twistedSec twistedObstruction
  rw [fixedMap_comp]
  refine Eq.trans ?_ (fixedMap_id R B.lab Finset.univ _ (vectorAction R B.lab Finset.univ))
  exact RelativePartial.fixedCongr (rawSec_obstruction B R x₀ hx₀)

end Sec

/-! ### Reverse regrading of a chain map -/

section Regrade

variable {R : Type} [CommRing R] (d m : ℤ) {C D : ChainComplex (ModuleCat.{0} R) ℕ}

def backComponent (g : D ⟶ C) (q : ℤ) :
    ((HA.regradeFunctor R m).obj D).X q ⟶ ((HA.regradeFunctor R (d + m)).obj C).X (d + q) :=
  if h : q ≤ m then
    (D.extendXIso (chainIndex m) (Offset.targetEq m h)).hom ≫
    g.f (m - q).toNat ≫ (C.extendXIso (chainIndex (d + m)) (Offset.sourceEq d m h)).inv
  else 0

theorem backComponent_comm (g : D ⟶ C) (q r : ℤ) :
    backComponent d m g q ≫ ((HA.regradeFunctor R (d + m)).obj C).d (d + q) (d + r) =
      ((HA.regradeFunctor R m).obj D).d q r ≫ backComponent d m g r := by
  by_cases h : q ≤ m
  · by_cases k : r ≤ m
    · change backComponent d m g q ≫ (C.extend (chainIndex (d + m))).d (d + q) (d + r) =
        (D.extend (chainIndex m)).d q r ≫ backComponent d m g r
      unfold backComponent
      rw [dif_pos h, dif_pos k, D.extend_d_eq (chainIndex m) (Offset.targetEq m h)
        (Offset.targetEq m k), C.extend_d_eq (chainIndex (d + m)) (Offset.sourceEq d m h)
        (Offset.sourceEq d m k)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.Hom.comm_assoc]
    · exact (HA.regrade_isZero_of_lt R (d + m) (d + r) C (by omega)).eq_of_tgt _ _
  · exact (HA.regrade_isZero_of_lt R m q D (by omega)).eq_of_src _ _

def backMap (g : D ⟶ C) :
    (HA.regradeFunctor R m).obj D ⟶ Offset.translate d ((HA.regradeFunctor R (d + m)).obj C) where
  f := backComponent d m g
  comm' q r _ := backComponent_comm d m g q r

theorem backMap_map (g : D ⟶ C) (f : C ⟶ D) (h : g ≫ f = 𝟙 D) :
    backMap d m g ≫ Offset.map d m f = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext q
  change backComponent d m g q ≫ Offset.component d m f q = 𝟙 _
  by_cases hq : q ≤ m
  · unfold backComponent Offset.component
    rw [dif_pos hq, dif_pos hq]
    have h' : g.f (m - q).toNat ≫ f.f (m - q).toNat = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, h, HomologicalComplex.id_f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h', Iso.hom_inv_id]
  · exact (HA.regrade_isZero_of_lt R m q D (by omega)).eq_of_src _ _

end Regrade

/-! ### The lift of a closed degree zero element -/

section Lift

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (B : GA.Atlas X ι d)
  (R : Type) [CommRing R] (hu : GA.UnitsAt B.lab R)

theorem exists_virtual_lift (x₀ : B.charts.space ∅) (hx₀ : x₀ ∈ B.charts.reg ∅)
    (v : (vectorMinus R B.lab Finset.univ).X 0)
    (hv : ((vectorMinus R B.lab Finset.univ).d 0 1).hom v = 0) :
    ∃ z : ((VA.virtualRel B R hu).obj (fullSupport X)).X (d + 0),
      (((VA.virtualRel B R hu).obj (fullSupport X)).d (d + 0) (d + 1)).hom z = 0 ∧
      ((VA.virtualPush B R hu).f 0).hom z = v := by
  set S := backMap d (GA.dimE B.lab Finset.univ : ℤ) (twistedSec B R x₀ hx₀) with hS
  set y := (S.f 0).hom v with hy
  have hpush : ((VA.partialPush B R ∅ ∅).f 0).hom y = v := by
    have h := backMap_map d (GA.dimE B.lab Finset.univ : ℤ) (twistedSec B R x₀ hx₀)
      (twistedObstruction B R ∅ ∅) (twistedSec_obstruction B R x₀ hx₀)
    exact congrArg (fun m => (m.f 0).hom v) h
  have hdy : ((Offset.translate d ((VA.partialRel B R ∅ ∅).obj (fullSupport X))).d 0 1).hom y = 0 := by
    have h : ((Offset.translate d ((VA.partialRel B R ∅ ∅).obj (fullSupport X))).d 0 1).hom y =
        (S.f 1).hom (((vectorMinus R B.lab Finset.univ).d 0 1).hom v) :=
      congrArg (fun m => m.hom v) (S.comm 0 1)
    rw [h, hv, map_zero]
  set T := Offset.translateMap d
    (HA.vertexIncl (VA.relDiagram B R hu (fullSupport X)) (∅ : Finset ι)) with hT
  refine ⟨(T.f 0).hom y, ?_, ?_⟩
  · have h : ((Offset.translate d ((VA.virtualRel B R hu).obj (fullSupport X))).d 0 1).hom
        ((T.f 0).hom y) =
        (T.f 1).hom (((Offset.translate d ((VA.partialRel B R ∅ ∅).obj (fullSupport X))).d 0 1).hom y) :=
      congrArg (fun m => m.hom y) (T.comm 0 1)
    rw [hdy, map_zero] at h
    exact h
  · have h := VA.virtualPush_vertex B R hu (∅ : Finset ι)
    rw [transitionWeight_self, one_smul] at h
    exact (congrArg (fun m => (m.f 0).hom y) h).trans hpush

end Lift

/-! ### Vanishing of the boundary cochains -/

theorem subsingleton_flagSum {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]
    (F : HA.Diagram R S) (h : ∀ a b (hab : a ≤ b) (n : ℤ), Subsingleton ((F.obj a b hab).X n))
    (q : ℤ) : Subsingleton (HA.flagSum F q) := by
  have h' : ∀ p : ℕ, Subsingleton (HA.flagColumn F p (q + (p : ℤ))) := fun p =>
    ⟨fun a b => DFinsupp.ext fun σ => (h _ _ _ _).elim _ _⟩
  exact ⟨fun a b => DFinsupp.ext fun p => (h' p).elim _ _⟩

section Boundary

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (B : GA.Atlas X ι d)
  (R : Type) [CommRing R]

theorem subsingleton_boundaryK (hbd : ∀ J, B.charts.bd J = ∅) (I J : Finset ι) (K : KSet X)
    (n : ℤ) : Subsingleton (((boundaryK B R I J).obj K).X n) := by
  have hE : IsEmpty ↥(boundaryPart B I J) := ⟨fun p => by
    have h := p.2
    rw [mem_boundaryPart, hbd] at h
    exact h⟩
  have h0 : IsZero (HA.singularPair R (boundarySupport B I J K)ᶜ) := by
    have e : (boundarySupport B I J K)ᶜ = (∅ : Set ↥(boundaryPart B I J))ᶜ :=
      Set.ext fun p => (hE.false p).elim
    rw [e]
    exact HA.isZero_singularPair_compl_empty R _
  have h1 : ∀ m, Subsingleton ((boundaryChains B R I J K).X m) := by
    intro m
    have hm : Subsingleton ((HA.singularPair R (boundarySupport B I J K)ᶜ).X m) :=
      subsingleton_of_isZeroM ((HomologicalComplex.eval _ _ m).map_isZero h0)
    have ht : ∀ z : (HA.singularPair R (boundarySupport B I J K)ᶜ).X m ⊗[R]
        Module.Dual R (GA.ObsLine B.lab Finset.univ R), z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
      | add a b ha hb => rw [ha, hb, add_zero]
    exact ⟨fun a b => Subtype.ext ((ht a.val).trans (ht b.val).symm)⟩
  have h2 : IsZero (boundaryChains B R I J K) := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    ext m x
    exact (h1 m).elim _ _
  exact subsingleton_of_isZeroM ((HomologicalComplex.eval _ _ n).map_isZero
    (((ImplicitAtlas.chainIndex (d + (GA.dimE B.lab Finset.univ : ℤ))).extendFunctor
      (ModuleCat.{0} R)).map_isZero h2))

theorem subsingleton_virtualBd (hu : GA.UnitsAt B.lab R) (hbd : ∀ J, B.charts.bd J = ∅) (n : ℤ) :
    Subsingleton (((VA.virtualBd B R hu).obj (fullSupport X)).X n) :=
  subsingleton_flagSum (VA.bdDiagram B R hu (fullSupport X))
    (fun I J _ m => subsingleton_boundaryK B R hbd I J _ m) n

end Boundary

end ImplicitAtlas.Full.FA.DiagonalUnit

end
