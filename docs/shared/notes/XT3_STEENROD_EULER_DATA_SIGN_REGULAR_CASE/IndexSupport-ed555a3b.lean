import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Homology
import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main

import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Alg
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Support
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Local
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
import ImplicitAtlas.Specs.Full.SA.SectionEulerSignReduction
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkVanishing.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.Basic

import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

section Support

open ImplicitAtlas.Full.XP.CechOpenBasics

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)

/-- Order the marked vertices of the first support before the other vertices. -/
theorem marked_order {I : Type} (S : Set I) :
    ∃ (_ : LinearOrder I), ∀ i j : I, i ≤ j → j ∈ S → i ∈ S := by
  classical
  letI : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let k : I → ℕ := fun i => if i ∈ S then 0 else 1
  let f : I → ℕ ×ₗ I := fun i => toLex (k i, i)
  have hi : Function.Injective f := fun _ _ h => congrArg (fun a => (ofLex a).2) h
  refine ⟨LinearOrder.lift' f hi, ?_⟩
  intro i j hij hj
  have hle : k i ≤ k j := by
    change toLex (k i, i) ≤ toLex (k j, j) at hij
    exact (Prod.Lex.le_iff.mp hij).elim le_of_lt (fun h => le_of_eq h.1)
  by_contra h
  simp only [k, if_neg h, if_pos hj] at hle
  omega

/-- On a simplex in the union of the marked subfamilies, the front face
is marked for the first class or the back face is marked for the second. -/
theorem cup_union_vanish (V : HA.OpenCechCover X) [LinearOrder V.ι]
    {S T : Set V.ι} (hS : ∀ i j : V.ι, i ≤ j → j ∈ S → i ∈ S)
    (a : HA.CechCochains F V p) (b : HA.CechCochains G V q)
    (ha : a ∈ relVanishing F V S p) (hb : b ∈ relVanishing G V T q) :
    Data.cupAlt pair V hm a b ∈ relVanishing H V (S ∪ T) m := by
  intro t ht
  rw [Data.cupAlt_apply]
  split_ifs with hi
  · let z := t ∘ Tuple.sort t
    have hz : Monotone z := Tuple.monotone_sort t
    let k : Fin (m + 1) := ⟨p, by omega⟩
    have h0 : Data.cupRaw pair V hm a b z = 0 := by
      by_cases h : z k ∈ S
      · have h₁ : a (z ∘ frontFace hm) = 0 :=
          ha _ (fun i => hS _ _ (hz (show frontFace hm i ≤ k from
            Fin.le_def.mpr (by simp only [frontFace, k]; omega))) h)
        unfold Data.cupRaw pull
        rw [h₁, map_zero, map_zero, LinearMap.zero_apply]
      · have h₂ : b (z ∘ backFace hm) = 0 := by
          apply hb
          intro i
          have hu : z (backFace hm i) ∈ S ∪ T := ht _
          exact hu.resolve_left fun h' => h (hS _ _ (hz (show k ≤ backFace hm i from
            Fin.le_def.mpr (by simp only [backFace, k]; omega))) h')
        unfold Data.cupRaw pull
        rw [h₂, map_zero, map_zero]
    unfold pull
    rw [h0, map_zero, smul_zero]
  · rfl

end Support
section Orders

open ImplicitAtlas.Full.XP.CechOpenBasics

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)

variable (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))

theorem alt_ext {V : HA.OpenCechCover X} [LinearOrder V.ι]
    {c d : HA.CechCochains H V m} (hc : c ∈ HA.cechAlt H V m)
    (hd : d ∈ HA.cechAlt H V m) (he : ∀ t, StrictMono t → c t = d t) : c = d := by
  funext t
  by_cases ht : Function.Injective t
  · have hs : StrictMono (t ∘ Tuple.sort t) :=
      (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)
    have h1 := hc.2 (Tuple.sort t) t
    rw [he _ hs, hd.2] at h1
    have h2 := congrArg (fun y => ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) • y) h1
    simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h2
    exact h2.symm
  · rw [hc.1 t ht, hd.1 t ht]

variable {A : Opens X} (V : PairCover X A)
    (a : HA.CechCochains F V.cover p) (ha : a ∈ relCocycles F V.forget p)
    (b : HA.CechCochains G V.cover q) (hb : b ∈ relCocycles G V q)

include ha hb hpair in
theorem ordered_mem [LinearOrder V.cover.ι] :
    Data.cupAlt pair V.cover hm a b ∈ relCocycles H V m :=
  ⟨⟨Data.cupAlt_mem pair V.cover hm a b, Data.cupAlt_cocycle pair V.cover hm a b
    hpair ha.1.2 hb.1.2⟩, Data.cupAlt_vanishing pair V.cover hm a b V.sub hb.2⟩

def doubleCover : PairCover X A where
  cover := {
    ι := V.cover.ι ⊕ₗ V.cover.ι
    set := fun i => V.cover.set (Sum.elim id id (ofLex i))
    covers := fun x => by
      obtain ⟨i, hi⟩ := V.cover.covers x
      exact ⟨toLex (Sum.inl i), hi⟩ }
  sub := {i | Sum.elim id id (ofLex i) ∈ V.sub}
  sub_le := fun i hi => V.sub_le _ hi
  sub_covers := fun x hx => by
    obtain ⟨i, hi, hix⟩ := V.sub_covers x hx
    exact ⟨toLex (Sum.inl i), hi, hix⟩

def foldCover : PairCoverMap (ContinuousMap.id X) V (doubleCover V) :=
  ⟨fun i => Sum.elim id id (ofLex i), fun _ _ h => h, fun _ h => h⟩

def foldOpen : PairCoverMap (ContinuousMap.id X) V.forget (doubleCover V).forget :=
  ⟨(foldCover V).toFun, fun _ _ h => h, fun _ h => h⟩

theorem sum_orders {I J : Type} (l : LinearOrder I) (r : LinearOrder J) :
    ∃ (o : LinearOrder (I ⊕ₗ J)),
      @StrictMono I (I ⊕ₗ J) l.toPreorder o.toPreorder (fun i : I => toLex (Sum.inl i : I ⊕ J)) ∧
      @StrictMono J (I ⊕ₗ J) r.toPreorder o.toPreorder (fun i : J => toLex (Sum.inr i : I ⊕ J)) := by
  exact ⟨inferInstance, fun _ _ h => Sum.Lex.inl h, fun _ _ h => Sum.Lex.inr h⟩

def copyCover (side : Bool) : PairCoverMap (ContinuousMap.id X) (doubleCover V) V :=
  match side with
  | false => ⟨fun i => toLex (Sum.inl i), fun _ _ h => h, fun _ h => h⟩
  | true => ⟨fun i => toLex (Sum.inr i), fun _ _ h => h, fun _ h => h⟩

include ha hb hpair in
theorem copy_cup [LinearOrder V.cover.ι] [LinearOrder (doubleCover V).cover.ι] (side : Bool)
    (he : StrictMono (copyCover V side).toFun) :
    (copyCover V side).pull (idCoeff H) m
      (Data.cupAlt pair (doubleCover V).cover hm
        ((foldOpen V).pull (idCoeff F) p a) ((foldCover V).pull (idCoeff G) q b)) =
      Data.cupAlt pair V.cover hm a b := by
  have hc := ordered_mem pair hm hpair (doubleCover V) _
    ((foldOpen V).pull_cocycles (idCoeff F) p a ha) _
    ((foldCover V).pull_cocycles (idCoeff G) q b hb)
  refine alt_ext ((copyCover V side).pull_cocycles (idCoeff H) m _ hc).1.1
    (Data.cupAlt_mem pair V.cover hm a b) (fun t ht => ?_)
  rw [Data.cupAlt_strictMono pair V.cover hm a b t ht]
  let k := copyCover V side
  let a' := (foldOpen V).pull (idCoeff F) p a
  let b' := (foldCover V).pull (idCoeff G) q b
  have eq := Data.cupAlt_strictMono pair (doubleCover V).cover hm a' b'
    (k.toFun ∘ t) (he.comp ht)
  change (H.res (HA.cechPatch (doubleCover V).cover (k.toFun ∘ t)) (HA.cechPatch V.cover t) _).hom
    (Data.cupAlt pair (doubleCover V).cover hm a' b' (k.toFun ∘ t)) = _
  rw [eq]
  dsimp only [k, a', b', Data.cupRaw, pull]
  let P := HA.cechPatch V.cover t
  let Q := HA.cechPatch V.cover (t ∘ frontFace hm)
  let W := HA.cechPatch V.cover (t ∘ backFace hm)
  have hQ : P ≤ Q := fun _ hx i => hx (frontFace hm i)
  have hW : P ≤ W := fun _ hx i => hx (backFace hm i)
  cases side <;>
    change (H.res P P le_rfl).hom (pair P
      ((F.res Q P hQ).hom ((F.res Q Q le_rfl).hom (a (t ∘ frontFace hm))))
      ((G.res W P hW).hom ((G.res W W le_rfl).hom (b (t ∘ backFace hm))))) = _ <;>
    rw [H.res_self_apply, F.res_self_apply, G.res_self_apply]

def cupClass (l : LinearOrder V.cover.ι) : RelCechH H A m :=
  relClass H A m V _ (ordered_mem pair hm hpair V a ha b hb)

include ha hb hpair in
theorem cup_order (l r : LinearOrder V.cover.ι) :
    cupClass pair hm hpair V a ha b hb l = cupClass pair hm hpair V a ha b hb r := by
  obtain ⟨o, hl, hr⟩ := sum_orders l r
  letI : LinearOrder (doubleCover V).cover.ι := o
  let c := Data.cupAlt pair (doubleCover V).cover hm
        ((foldOpen V).pull (idCoeff F) p a) ((foldCover V).pull (idCoeff G) q b)
  have hc : c ∈ relCocycles H (doubleCover V) m := ordered_mem pair hm hpair (doubleCover V) _
    ((foldOpen V).pull_cocycles (idCoeff F) p a ha) _
    ((foldCover V).pull_cocycles (idCoeff G) q b hb)
  have e (s : LinearOrder V.cover.ι) (i : Bool) (h : StrictMono (copyCover V i).toFun) :
      cupClass pair hm hpair V a ha b hb s = relClass H A m (doubleCover V) c hc := by
    rw [← Data.relClass_pull (copyCover V i) c hc]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (congrArg (relIn H A m V) (copy_cup pair hm hpair V a ha b hb i h).symm))
  exact (e l false hl).trans (e r true hr).symm

include ha hb in
theorem cupAlt_mono [LinearOrder V.cover.ι] (t : Fin (m+1) → V.cover.ι)
    (ht : Monotone t) :
    Data.cupAlt pair V.cover hm a b t = Data.cupRaw pair V.cover hm a b t := by
  by_cases hi : Function.Injective t
  · exact Data.cupAlt_strictMono pair V.cover hm a b _ (ht.strictMono_of_injective hi)
  rw [Data.cupAlt_apply, if_neg hi]
  unfold Data.cupRaw pull
  by_cases hf : Function.Injective (t ∘ frontFace hm)
  · have hg : ¬ Function.Injective (t ∘ backFace hm) := by
      intro hb'
      apply hi
      apply StrictMono.injective
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      by_cases h : i.val < p
      · have hs := (ht.comp (show Monotone (frontFace hm) from fun _ _ h => h)).strictMono_of_injective hf
        let j : Fin p := ⟨i.val, h⟩
        exact hs (Fin.castSucc_lt_succ j)
      · have hl : Monotone (backFace hm) :=
          fun _ _ h => Nat.add_le_add_left h _
        have hs := (ht.comp hl).strictMono_of_injective hb'
        let j : Fin q := ⟨i.val - p, by omega⟩
        have k := hs (Fin.castSucc_lt_succ j)
        have e₁ : backFace hm j.castSucc = i.castSucc := Fin.ext (by simp [j, backFace]; omega)
        have e₂ : backFace hm j.succ = i.succ := Fin.ext (by simp [j, backFace]; omega)
        simp only [Function.comp_apply, e₁, e₂] at k
        exact k
    rw [hb.1.1.1 _ hg, map_zero, map_zero]
  · rw [ha.1.1.1 _ hf, map_zero, map_zero, LinearMap.zero_apply]

variable {W : PairCover X A} (f : PairCoverMap (ContinuousMap.id X) V W)

def forgetMap : PairCoverMap (ContinuousMap.id X) V.forget W.forget :=
  ⟨f.toFun, f.le, fun _ h => h⟩

include hpair ha hb in
theorem cup_refine_mono [LinearOrder V.cover.ι] [LinearOrder W.cover.ι] (hf : Monotone f.toFun) :
    f.pull (idCoeff H) m (Data.cupAlt pair V.cover hm a b) =
      Data.cupAlt pair W.cover hm ((forgetMap V f).pull (idCoeff F) p a)
        (f.pull (idCoeff G) q b) := by
  refine alt_ext (f.pull_cocycles (idCoeff H) m _ (ordered_mem pair hm hpair V a ha b hb)).1.1
    (Data.cupAlt_mem pair W.cover hm _ _) (fun t ht => ?_)
  rw [Data.cupAlt_strictMono pair W.cover hm _ _ _ ht]
  let P := HA.cechPatch V.cover (f.toFun ∘ t)
  let Q := HA.cechPatch W.cover t
  have h : Q ≤ P := fun _ hx i => f.le _ (hx i)
  change (H.res P Q h).hom (Data.cupAlt pair V.cover hm a b (f.toFun ∘ t)) = _
  rw [cupAlt_mono pair hm V a ha b hb _ (hf.comp ht.monotone)]
  unfold Data.cupRaw pull
  rw [hpair]
  exact congrArg₂ (fun x y => pair Q x y)
    ((F.res_res_apply _ _ _).trans (F.res_res_apply _ _ _).symm)
    ((G.res_res_apply _ _ _).trans (G.res_res_apply _ _ _).symm)

theorem order_refinement {I J : Type} [LinearOrder I] (u : J → I) :
    ∃ (s : LinearOrder J), @Monotone J I s.toPreorder _ u := by
  letI : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  let g : J → I ×ₗ J := fun i => toLex (u i, i)
  refine ⟨LinearOrder.lift' g (fun _ _ h => congrArg (fun a => (ofLex a).2) h), ?_⟩
  intro i j h
  change toLex (u i, i) ≤ toLex (u j, j) at h
  exact (Prod.Lex.le_iff.mp h).elim le_of_lt (fun u => le_of_eq u.1)

include hpair ha hb in
theorem cup_refine (l : LinearOrder V.cover.ι) (r : LinearOrder W.cover.ι) :
    cupClass pair hm hpair V a ha b hb l =
      cupClass pair hm hpair W _ ((forgetMap V f).pull_cocycles (idCoeff F) p a ha)
        _ (f.pull_cocycles (idCoeff G) q b hb) r := by
  obtain ⟨s, hf⟩ := order_refinement f.toFun
  rw [cup_order pair hm hpair W _ _ _ _ r s]
  unfold cupClass
  rw [← Data.relClass_pull f]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (congrArg (relIn H A m W) (cup_refine_mono pair hm hpair V a ha b hb f hf)))

end Orders

section Leibniz

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.XP.CechOpenBasics Data

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    (V : HA.OpenCechCover X) {p q m : ℕ} (hm : p + q = m)
    (a : HA.CechCochains F V p) (b : HA.CechCochains G V q) [LinearOrder V.ι]
variable (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
  (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
include hpair

/-- The face split from Data.cupD_strictMono with both coboundary terms
retained. In particular the meeting vertex contributes opposite signs. -/
theorem cup_leibniz (t : Fin (m+2) → V.ι) (ht : StrictMono t) :
    HA.cechD H V m (cupAlt pair V hm a b) t =
      cupAlt pair V (show p+1+q = m+1 by omega) (HA.cechD F V p a) b t +
      ((-1 : ℤ)^p) • cupAlt pair V (show p+(q+1) = m+1 by omega) a (HA.cechD G V q b) t := by
  rw [cupAlt_strictMono pair V _ (HA.cechD F V p a) b t ht,
    cupAlt_strictMono pair V _ a (HA.cechD G V q b) t ht]
  rw [cechD_apply]
  have hface : ∀ i : Fin (m+2), pull H V (cupAlt pair V hm a b) t i.succAbove =
      pair (HA.cechPatch V t) (pull F V a t (i.succAbove ∘ frontFace hm))
        (pull G V b t (i.succAbove ∘ backFace hm)) := by
    intro i
    have hi : StrictMono (t ∘ i.succAbove) := ht.comp (Fin.strictMono_succAbove i)
    have h0 := cupAlt_strictMono pair V hm a b _ hi
    unfold pull
    rw [h0]
    unfold cupRaw pull
    rw [hpair]
    refine congrArg₂ (fun x y => pair (HA.cechPatch V t) x y) ?_ ?_
    · exact F.res_res_apply _ _ _
    · exact G.res_res_apply _ _ _
  simp only [hface]
  subst hm
  have hn : (p+1) + (q+1) = p+q+2 := by omega
  let F' : Fin (p+2) → Fin (p+q+2) := fun k => ⟨k.val, by omega⟩
  let B'' : Fin (q+2) → Fin (p+q+2) := fun k => ⟨p + k.val, by omega⟩
  let F0 : Fin (p+1) → Fin (p+q+2) := fun k => ⟨k.val, by omega⟩
  let B' : Fin (q+1) → Fin (p+q+2) := fun k => ⟨p + 1 + k.val, by omega⟩
  have hlast : F' ∘ (Fin.last (p+1)).succAbove = F0 := by
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove_last, F', F0, Fin.coe_castSucc]
  have hzero : B'' ∘ (0 : Fin (q+2)).succAbove = B' := by
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, Fin.zero_succAbove, B'', B', Fin.val_succ]
    omega
  have da' : ∑ i : Fin (p+1), ((-1 : ℤ) ^ (i : ℕ)) • pull F V a t (F' ∘ i.castSucc.succAbove) =
      pull F V (HA.cechD F V p a) t F' - ((-1 : ℤ) ^ (p+1)) • pull F V a t F0 := by
    rw [eq_sub_iff_add_eq, res_cechD]
    conv_rhs => rw [Fin.sum_univ_castSucc, hlast]
    simp only [Fin.coe_castSucc, Fin.val_last]
  have db' : ∑ j : Fin (q+1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
      pull G V b t (B'' ∘ j.succ.succAbove) =
      pull G V (HA.cechD G V q b) t B'' - pull G V b t B' := by
    rw [eq_sub_iff_add_eq, res_cechD]
    conv_rhs => rw [Fin.sum_univ_succ, hzero]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
    exact add_comm _ _
  rw [← Fin.sum_congr' _ hn, Fin.sum_univ_add]
  have s1 : ∀ i : Fin (p+1),
      ((-1 : ℤ) ^ ((Fin.cast hn (Fin.castAdd (q+1) i) : Fin (p+q+2)) : ℕ)) •
        pair (HA.cechPatch V t)
          (pull F V a t ((Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ frontFace rfl))
          (pull G V b t ((Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ backFace rfl)) =
      (pair (HA.cechPatch V t)).flip (pull G V b t B')
        (((-1 : ℤ) ^ (i : ℕ)) • pull F V a t (F' ∘ i.castSucc.succAbove)) := by
    intro i
    have hv : ((Fin.cast hn (Fin.castAdd (q+1) i) : Fin (p+q+2)) : ℕ) = i.val := rfl
    have e1 : (Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ frontFace (rfl : p + q = p + q) =
        F' ∘ i.castSucc.succAbove := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, frontFace, F', hv, Fin.coe_castSucc]
    have e2 : (Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ backFace (rfl : p + q = p + q) =
        B' := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, backFace, B', hv]
      have := i.isLt
      split_ifs <;> omega
    rw [e1, e2, hv, map_zsmul, LinearMap.flip_apply]
  have s2 : ∀ j : Fin (q+1),
      ((-1 : ℤ) ^ ((Fin.cast hn (Fin.natAdd (p+1) j) : Fin (p+q+2)) : ℕ)) •
        pair (HA.cechPatch V t)
          (pull F V a t ((Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ frontFace rfl))
          (pull G V b t ((Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ backFace rfl)) =
      ((-1 : ℤ) ^ p) • pair (HA.cechPatch V t) (pull F V a t F0)
        (((-1 : ℤ) ^ ((j : ℕ) + 1)) • pull G V b t (B'' ∘ j.succ.succAbove)) := by
    intro j
    have hv : ((Fin.cast hn (Fin.natAdd (p+1) j) : Fin (p+q+2)) : ℕ) = p + 1 + j.val := rfl
    have e1 : (Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ frontFace (rfl : p + q = p + q) =
        F0 := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, frontFace, F0, hv]
      have := k.isLt
      split_ifs <;> omega
    have e2 : (Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ backFace (rfl : p + q = p + q) =
        B'' ∘ j.succ.succAbove := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, backFace, B'', hv, Fin.val_succ]
      split_ifs <;> omega
    rw [e1, e2, hv, map_zsmul, smul_smul, ← pow_add]
    congr 2
    omega
  rw [Finset.sum_congr rfl (fun i _ => s1 i), Finset.sum_congr rfl (fun j _ => s2 j),
    ← map_sum, da', ← Finset.smul_sum, ← map_sum, db']
  change _ = pair (HA.cechPatch V t) (pull F V (HA.cechD F V p a) t F') (pull G V b t B') +
    ((-1 : ℤ) ^ p) • pair (HA.cechPatch V t) (pull F V a t F0) (pull G V (HA.cechD G V q b) t B'')
  rw [map_sub, map_zsmul, map_sub, smul_sub, pow_succ, mul_neg_one, neg_smul]
  simp only [LinearMap.flip_apply]
  abel

end Leibniz

section CupExact

open ImplicitAtlas.Full.XP.CechOpenBasics Data
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    {A : Opens X} (V : PairCover X A) [LinearOrder V.cover.ι]
    (a : HA.CechCochains F V.cover p) (b : HA.CechCochains G V.cover q)

include hpair in
theorem cup_exact_left (ha : a ∈ relCoboundaries F V.forget p)
    (hb : b ∈ relCocycles G V q) : cupAlt pair V.cover hm a b ∈ relCoboundaries H V m := by
  cases p with
  | zero =>
    have he : a = 0 := (Submodule.mem_bot R).mp ha
    rw [he, show cupAlt pair V.cover hm (0 : HA.CechCochains F V.cover 0) b = 0 by
      funext t; simp [cupAlt, cupRaw, pull]]
    exact zero_mem _
  | succ p =>
    obtain ⟨u, -, rfl⟩ := ha
    obtain ⟨k, hk, rfl⟩ : ∃ k, p+q = k ∧ m = k+1 := ⟨p+q, rfl, by omega⟩
    refine ⟨cupAlt pair V.cover hk u b, ⟨cupAlt_mem _ _ _ _ _, cupAlt_vanishing _ _ _ _ _ _ hb.2⟩, ?_⟩
    refine alt_ext (cechD_alt H V.cover (cupAlt_mem _ _ _ _ _)) (cupAlt_mem _ _ _ _ _) ?_
    intro t ht
    have hb' : HA.cechD G V.cover q b = 0 := hb.1.2
    rw [cup_leibniz pair V.cover hk u b hpair t ht, hb',
      cupAlt_strictMono pair V.cover _ u _ t ht]
    simp only [cupRaw, pull, Pi.zero_apply, map_zero, smul_zero, add_zero]
    rfl

include hpair in
theorem cup_exact_right (ha : a ∈ relCocycles F V.forget p)
    (hb : b ∈ relCoboundaries G V q) : cupAlt pair V.cover hm a b ∈ relCoboundaries H V m := by
  cases q with
  | zero =>
    have he : b = 0 := (Submodule.mem_bot R).mp hb
    rw [he, show cupAlt pair V.cover hm a (0 : HA.CechCochains G V.cover 0) = 0 by
      funext t; simp [cupAlt, cupRaw, pull]]
    exact zero_mem _
  | succ q =>
    obtain ⟨u, ⟨-, hu⟩, rfl⟩ := hb
    obtain ⟨k, hk, rfl⟩ : ∃ k, p+q = k ∧ m = k+1 := ⟨p+q, rfl, by omega⟩
    refine ⟨((-1 : ℤ)^p) • cupAlt pair V.cover hk a u,
      Submodule.smul_of_tower_mem _ _ ⟨cupAlt_mem _ _ _ _ _, cupAlt_vanishing _ _ _ _ _ _ hu⟩, ?_⟩
    rw [map_zsmul]
    refine alt_ext (Submodule.smul_of_tower_mem _ _ (cechD_alt H V.cover (cupAlt_mem _ _ _ _ _)))
      (cupAlt_mem _ _ _ _ _) ?_
    intro t ht
    have ha' : HA.cechD F V.cover p a = 0 := ha.1.2
    rw [Pi.smul_apply, cup_leibniz pair V.cover hk a u hpair t ht, ha',
      cupAlt_strictMono pair V.cover _ _ u t ht]
    simp only [cupRaw, pull, Pi.zero_apply, map_zero, LinearMap.zero_apply, zero_add, smul_smul,
      ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul]

end CupExact

section Descent
open scoped Classical DirectSum
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F H : HA.OpenModule R X} {A B : Opens X} {p m : ℕ}

/-- Descend a family of cochain maps along the two kinds of relations in the
relative Čech direct sum: individual coboundaries and cover refinements. -/
theorem descend
    (f : ∀ V : PairCover X A, HA.CechCochains F V.cover p →ₗ[R] RelAmbient H B m)
    (hz : ∀ V a, a ∈ relCocycles F V p → f V a ∈ relZ H B m)
    (hb : ∀ V a, a ∈ relCoboundaries F V p → f V a ∈ relB H B m)
    (hn : ∀ V W (g : PairCoverMap (ContinuousMap.id X) V W) a (ha : a ∈ relCocycles F V p),
      (Submodule.Quotient.mk ⟨f W (g.pull (idCoeff F) p a),
        hz W _ (g.pull_cocycles (idCoeff F) p a ha)⟩ : RelCechH H B m) =
        Submodule.Quotient.mk ⟨f V a, hz V a ha⟩) :
    ∃ L : RelCechH F A p →ₗ[R] RelCechH H B m,
      ∀ V a (ha : a ∈ relCocycles F V p),
        L (relClass F A p V a ha) = Submodule.Quotient.mk ⟨f V a, hz V a ha⟩ := by
  let T : RelAmbient F A p →ₗ[R] RelAmbient H B m :=
    DirectSum.toModule R (PairCover X A) _ f
  have app (V : PairCover X A) (a : HA.CechCochains F V.cover p) :
      T (relIn F A p V a) = f V a := DirectSum.toModule_lof (R := R) _ _
  have h₁ : relZ F A p ≤ (relZ H B m).comap T := by
    refine iSup_le fun V => ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_comap, app]
    exact hz V _ hx
  have h₂ : relB F A p ≤ (relB H B m).comap T := by
    refine sup_le (iSup_le fun V => ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rw [Submodule.mem_comap, app]
      exact hb V _ hx
    · rintro _ ⟨V, W, g, a, ha, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, app, app]
      exact (Submodule.Quotient.eq ((relB H B m).comap (relZ H B m).subtype)).mp (hn V W g a ha)
  refine ⟨HA.subQuotMap T (fun _ h => h₁ h) (fun _ h => h₂ h), ?_⟩
  intro V a ha
  exact congrArg Submodule.Quotient.mk (Subtype.ext (app V a))

end Descent

section Bilinear

open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))

def cupLinear (V : HA.OpenCechCover X) [LinearOrder V.ι] :
    HA.CechCochains F V p →ₗ[R] HA.CechCochains G V q →ₗ[R] HA.CechCochains H V m := by
  refine LinearMap.mk₂ R (fun a b => cupAlt pair V hm a b) ?_ ?_ ?_ ?_
  all_goals
    intros
    funext t
    dsimp only
    rw [cupAlt_apply]
    split_ifs with ht
    · simp only [cupAlt_apply, if_pos ht, cupRaw, pull, Pi.add_apply, Pi.smul_apply, map_add,
        map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_comm (_ : ℤ) (_ : R)]
    · simp [cupAlt, ht]

end Bilinear

section SupportedOrder
open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical

/-- A linear order with a specified initial segment. -/
def Initial {I : Type} (S : Set I) (o : LinearOrder I) : Prop :=
  ∀ i j : I, i ≤ j → j ∈ S → i ∈ S

theorem merge_initial {I J : Type} (S : Set I) (T : Set J) (l r : LinearOrder I)
    (hl : Initial S l) (hr : Initial S r) (t : LinearOrder J) (a b : I → J)
    (ha : ∀ i, a i ∈ T ↔ i ∈ S) (hb : ∀ i, b i ∈ T ↔ i ∈ S)
    (ht : @StrictMono I J l.toPreorder t.toPreorder a)
    (ht' : @StrictMono I J r.toPreorder t.toPreorder b) :
    ∃ (o : LinearOrder J), Initial T o ∧
      @StrictMono I J l.toPreorder o.toPreorder a ∧
      @StrictMono I J r.toPreorder o.toPreorder b := by
  let k := fun i : J => if i ∈ T then (0 : ℕ) else 1
  let f := fun i => toLex (k i,i)
  have hi : Function.Injective f := fun _ _ h => congrArg (fun z => (ofLex z).2) h
  refine ⟨LinearOrder.lift' f hi,?_,?_,?_⟩
  · intro i j hij hj
    have hk : k i ≤ k j :=
      (Prod.Lex.le_iff.mp (show f i ≤ f j from hij)).elim le_of_lt (fun h => le_of_eq h.1)
    by_contra hn
    simp [k,hn,hj] at hk
  · intro i j hij
    change f (a i) < f (a j)
    apply Prod.Lex.lt_iff.mpr
    have e := ht hij
    by_cases hj : a j ∈ T
    · exact Or.inr ⟨(if_pos ((ha i).mpr (hl i j (@le_of_lt _ l.toPreorder i j hij)
        ((ha j).mp hj)))).trans (if_pos hj).symm,e⟩
    by_cases hi' : a i ∈ T
    · exact Or.inl (show k (a i) < k (a j) by simp [k,hi',hj])
    exact Or.inr ⟨(if_neg hi').trans (if_neg hj).symm,e⟩
  · intro i j hij
    change f (b i) < f (b j)
    apply Prod.Lex.lt_iff.mpr
    have e := ht' hij
    by_cases hj : b j ∈ T
    · exact Or.inr ⟨(if_pos ((hb i).mpr (hr i j (@le_of_lt _ r.toPreorder i j hij)
        ((hb j).mp hj)))).trans (if_pos hj).symm,e⟩
    by_cases hi' : b i ∈ T
    · exact Or.inl (show k (b i) < k (b j) by simp [k,hi',hj])
    exact Or.inr ⟨(if_neg hi').trans (if_neg hj).symm,e⟩

theorem double_initial {I : Type} (S : Set I) (l r : LinearOrder I)
    (hl : Initial S l) (hr : Initial S r) :
    ∃ (o : LinearOrder (I ⊕ₗ I)),
      Initial {i | Sum.elim id id (ofLex i) ∈ S} o ∧
      @StrictMono I (I ⊕ₗ I) l.toPreorder o.toPreorder (fun i : I => toLex (Sum.inl i : I ⊕ I)) ∧
      @StrictMono I (I ⊕ₗ I) r.toPreorder o.toPreorder (fun i : I => toLex (Sum.inr i : I ⊕ I)) := by
  obtain ⟨t,ht,ht'⟩ := sum_orders l r
  exact merge_initial S _ l r hl hr t _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl) ht ht'

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    {A : Opens X} (V : PairCover X A) (S : Set V.cover.ι)
    (a : HA.CechCochains F V.cover p) (ha : a ∈ HA.cechCocycles F V.cover p)
    (hs : a ∈ relVanishing F V.cover S p)
    (b : HA.CechCochains G V.cover q) (hb : b ∈ HA.cechCocycles G V.cover q)
    (ht : b ∈ relVanishing G V.cover (V.sub \ S) q)

include hpair ha hs hb ht in
theorem union_mem (o : LinearOrder V.cover.ι) (ho : Initial S o) :
    cupAlt pair V.cover hm a b ∈ relCocycles H V m := by
  refine ⟨⟨cupAlt_mem _ _ _ _ _,cupAlt_cocycle pair V.cover hm a b hpair ha.2 hb.2⟩,?_⟩
  intro t hu
  exact cup_union_vanish pair hm V.cover ho a b hs ht t fun i =>
    or_iff_not_imp_left.mpr fun h => ⟨hu i,h⟩

def union_class (o : LinearOrder V.cover.ι) (ho : Initial S o) : RelCechH H A m :=
  relClass H A m V _ (union_mem pair hm hpair V S a ha hs b hb ht o ho)

include ha hs hb ht hpair in
theorem union_order (l r : LinearOrder V.cover.ι) (hl : Initial S l) (hr : Initial S r) :
    union_class pair hm hpair V S a ha hs b hb ht l hl =
      union_class pair hm hpair V S a ha hs b hb ht r hr := by
  obtain ⟨o,ho,hl',hr'⟩ := double_initial S l r hl hr
  letI : LinearOrder (doubleCover V).cover.ι := o
  let k := foldOpen V
  let T : Set (doubleCover V).cover.ι := {i | k.toFun i ∈ S}
  let x := k.pull (idCoeff F) p a
  let y := k.pull (idCoeff G) q b
  have ha' : a ∈ relCocycles F V.forget p := ⟨ha,fun _ h => (h 0).elim⟩
  have hb' : b ∈ relCocycles G V.forget q := ⟨hb,fun _ h => (h 0).elim⟩
  have hx : x ∈ HA.cechCocycles F (doubleCover V).cover p :=
    (k.pull_cocycles (idCoeff F) p a ha').1
  have hy : y ∈ HA.cechCocycles G (doubleCover V).cover q :=
    (k.pull_cocycles (idCoeff G) q b hb').1
  have hx' : x ∈ relVanishing F (doubleCover V).cover T p := by
    intro t h
    change (F.res _ _ _).hom (a (k.toFun ∘ t)) = 0
    rw [hs (k.toFun ∘ t) h,map_zero]
  have hy' : y ∈ relVanishing G (doubleCover V).cover ((doubleCover V).sub \ T) q := by
    intro t h
    change (G.res _ _ _).hom (b (k.toFun ∘ t)) = 0
    rw [ht (k.toFun ∘ t) h,map_zero]
  let c := cupAlt pair (doubleCover V).cover hm x y
  have hc : c ∈ relCocycles H (doubleCover V) m :=
    union_mem pair hm hpair (doubleCover V) T x hx hx' y hy hy' o ho
  have e (s : LinearOrder V.cover.ι) (h₀ : Initial S s) (i : Bool)
      (h : StrictMono (copyCover V i).toFun) :
      union_class pair hm hpair V S a ha hs b hb ht s h₀ =
        relClass H A m (doubleCover V) c hc := by
    letI : LinearOrder V.forget.cover.ι := s
    letI : LinearOrder (doubleCover V.forget).cover.ι := o
    rw [← relClass_pull (copyCover V i) c hc]
    cases i
    · exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m V)
        (copy_cup pair hm hpair V.forget a ha' b hb' false h).symm))
    · exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m V)
        (copy_cup pair hm hpair V.forget a ha' b hb' true h).symm))
  exact (e l hl false hl').trans (e r hr true hr').symm

variable {W : PairCover X A} (g : PairCoverMap (ContinuousMap.id X) V W)

include hs in
theorem union_pull_left :
    g.pull (idCoeff F) p a ∈ relVanishing F W.cover (g.toFun ⁻¹' S) p := by
  intro t h
  change (F.res _ _ _).hom (a (g.toFun ∘ t)) = 0
  rw [hs (g.toFun ∘ t) h,map_zero]

include ht in
theorem union_pull_right :
    g.pull (idCoeff G) q b ∈ relVanishing G W.cover (W.sub \ (g.toFun ⁻¹' S)) q := by
  intro t h
  change (G.res _ _ _).hom (b (g.toFun ∘ t)) = 0
  rw [ht (g.toFun ∘ t) (fun i => ⟨g.maps_sub _ (h i).1,(h i).2⟩),map_zero]

theorem open_pull_mem {L : HA.OpenModule R X} {k : ℕ} {c : HA.CechCochains L V.cover k}
    (hc : c ∈ HA.cechCocycles L V.cover k) :
    g.pull (idCoeff L) k c ∈ HA.cechCocycles L W.cover k :=
  ((forgetMap V g).pull_cocycles (idCoeff L) k c ⟨hc,fun _ h => (h 0).elim⟩).1

include ha hs hb ht hpair in
theorem union_refine (l : LinearOrder V.cover.ι) (r : LinearOrder W.cover.ι)
    (hl : Initial S l) (hr : Initial (g.toFun ⁻¹' S) r) :
    union_class pair hm hpair V S a ha hs b hb ht l hl =
      union_class pair hm hpair W (g.toFun ⁻¹' S) _ (open_pull_mem V g ha)
        (union_pull_left V S a hs g) _ (open_pull_mem V g hb) (union_pull_right V S b ht g) r hr := by
  obtain ⟨s,hg⟩ := order_refinement g.toFun
  have h₀ : Initial (g.toFun ⁻¹' S) s := fun _ _ h h' => hl _ _ (hg h) h'
  rw [union_order pair hm hpair W _ _ _ _ _ _ _ r s hr h₀]
  unfold union_class
  rw [← relClass_pull g]
  have ha' : a ∈ relCocycles F V.forget p := ⟨ha,fun _ h => (h 0).elim⟩
  have hb' : b ∈ relCocycles G V.forget q := ⟨hb,fun _ h => (h 0).elim⟩
  letI : LinearOrder V.forget.cover.ι := l
  letI : LinearOrder W.forget.cover.ι := s
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m W)
    (cup_refine_mono pair hm hpair V.forget a ha' b hb' (forgetMap V g) hg)))

end SupportedOrder
section SupportedExact

open ImplicitAtlas.Full.XP.CechOpenBasics Data
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    {A : Opens X} (V : PairCover X A) [o : LinearOrder V.cover.ι] (S : Set V.cover.ι)
    (ho : Initial S o)
    (a : HA.CechCochains F V.cover p) (b : HA.CechCochains G V.cover q)

variable {D : Opens X} (hD : ∀ i ∈ S, V.cover.set i ≤ D)
    (hS : ∀ x ∈ D, ∃ i ∈ S, x ∈ V.cover.set i)

def unionCover : PairCover X (D ⊔ A) where
  cover := V.cover
  sub := S ∪ V.sub
  sub_le := by
    intro i hi x hx
    rcases hi with h|h
    · exact Or.inl (hD i h hx)
    exact Or.inr (V.sub_le i h hx)
  sub_covers := by
    intro x hx
    rcases hx with h|h
    · obtain ⟨i,hi,hx⟩ := hS x h
      exact ⟨i,Or.inl hi,hx⟩
    obtain ⟨i,hi,hx⟩ := V.sub_covers x h
    exact ⟨i,Or.inr hi,hx⟩

include hpair ho in
theorem union_exact (ha : a ∈ HA.cechCocycles F V.cover p) (hs : a ∈ relVanishing F V.cover S p)
    (hb : b ∈ relCoboundaries G V q) : cupAlt pair V.cover hm a b ∈ relCoboundaries H (unionCover V S hD hS) m := by
  letI : LinearOrder (unionCover V S hD hS).cover.ι := o
  cases q with
  | zero =>
    have he : b = 0 := (Submodule.mem_bot R).mp hb
    rw [he, show cupAlt pair V.cover hm a (0 : HA.CechCochains G V.cover 0) = 0 by
      funext t; simp [cupAlt, cupRaw, pull]]
    exact zero_mem _
  | succ q =>
    obtain ⟨u, ⟨-, hu⟩, rfl⟩ := hb
    obtain ⟨k, hk, rfl⟩ : ∃ k, p+q = k ∧ m = k+1 := ⟨p+q, rfl, by omega⟩
    refine ⟨((-1 : ℤ)^p) • cupAlt pair V.cover hk a u,
      Submodule.smul_of_tower_mem _ _ ⟨cupAlt_mem _ _ _ _ _, cup_union_vanish pair hk V.cover ho a u hs hu⟩, ?_⟩
    rw [map_zsmul]
    refine alt_ext (Submodule.smul_of_tower_mem _ _ (cechD_alt H V.cover (cupAlt_mem _ _ _ _ _)))
      (cupAlt_mem _ _ _ _ _) ?_
    intro t ht
    have ha' : HA.cechD F V.cover p a = 0 := ha.2
    rw [Pi.smul_apply]
    change (-1 : ℤ)^p • HA.cechD H V.cover k (cupAlt pair V.cover hk a u) t = _
    rw [cup_leibniz pair V.cover hk a u hpair t ht, ha',
      cupAlt_strictMono pair V.cover _ _ u t ht]
    simp only [cupRaw, pull, Pi.zero_apply, map_zero, LinearMap.zero_apply, zero_add, smul_smul,
      ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul]

end SupportedExact

section SupportedDescent
open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    {D A : Opens X} (V : PairCover X D) (W : PairCover X A)

def firstMark : Set (prodPair V.cover W).cover.ι := {i | i.1 ∈ V.sub}

def supportPair : PairCover X (D ⊔ A) :=
  unionCover (prodPair V.cover W) (firstMark V W) (D := D)
    (fun i hi _ h => V.sub_le i.1 hi h.1) (fun x hx => by
      obtain ⟨i,hi,hix⟩ := V.sub_covers x hx
      obtain ⟨j,hjx⟩ := W.cover.covers x
      exact ⟨(i,j),hi,hix,hjx⟩)

def supportOrd : LinearOrder (prodPair V.cover W).cover.ι :=
  (marked_order (firstMark V W)).choose

theorem supportInitial : Initial (firstMark V W) (supportOrd V W) :=
  (marked_order (firstMark V W)).choose_spec

def supportCup :
    HA.CechCochains F V.cover p →ₗ[R] HA.CechCochains G W.cover q →ₗ[R] RelAmbient H (D ⊔ A) m := by
  let P := prodPair V.cover W
  letI : LinearOrder P.cover.ι := supportOrd V W
  let L := cupLinear pair hm P.cover
  let p₁ := (prodPairFst V.forget W).pull (idCoeff F) p
  let p₂ := (prodPairSnd V.cover W).pull (idCoeff G) q
  refine LinearMap.mk₂ R (fun a b => relIn H (D ⊔ A) m (supportPair V W) (L (p₁ a) (p₂ b))) ?_ ?_ ?_ ?_
  all_goals intros; simp only [map_add, map_smul, LinearMap.smul_apply, LinearMap.add_apply]

variable (a : HA.CechCochains F V.cover p) (b : HA.CechCochains G W.cover q)
    (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q)

include ha in
theorem support_first :
    (prodPairFst V.forget W).pull (idCoeff F) p a ∈
      relVanishing F (prodPair V.cover W).cover (firstMark V W) p := by
  intro t h
  change (F.res _ _ _).hom (a (Prod.fst ∘ t)) = 0
  rw [ha.2 (Prod.fst ∘ t) h,map_zero]

include hb in
theorem support_last :
    (prodPairSnd V.cover W).pull (idCoeff G) q b ∈
      relVanishing G (prodPair V.cover W).cover ((supportPair V W).sub \ firstMark V W) q := by
  intro t h
  change (G.res _ _ _).hom (b (Prod.snd ∘ t)) = 0
  rw [hb.2 (Prod.snd ∘ t) (fun i => (h i).1.resolve_left (h i).2),map_zero]

include hpair ha hb in
theorem support_mem : supportCup pair hm V W a b ∈ relZ H (D ⊔ A) m :=
  Submodule.mem_iSup_of_mem (supportPair V W) ⟨_,
    union_mem pair hm hpair (supportPair V W) (firstMark V W) _
      (open_pull_mem V.forget (prodPairFst V.forget W) ha.1)
      (support_first V W a ha) _ (open_pull_mem W (prodPairSnd V.cover W) hb.1)
      (support_last V W b hb) (supportOrd V W) (supportInitial V W),rfl⟩

def supportClass : RelCechH H (D ⊔ A) m :=
  Submodule.Quotient.mk ⟨supportCup pair hm V W a b, support_mem pair hm hpair V W a b ha hb⟩

include hpair ha hb in
theorem support_refine {W' : PairCover X A} (g : PairCoverMap (ContinuousMap.id X) W W') :
    supportClass pair hm hpair V W' a (g.pull (idCoeff G) q b)
      ha (g.pull_cocycles (idCoeff G) q b hb) =
      supportClass pair hm hpair V W a b ha hb := by
  let P := supportPair V W
  let Q := supportPair V W'
  let k : PairCoverMap (ContinuousMap.id X) P Q := {
    toFun := fun i => (i.1,g.toFun i.2)
    le := fun i _ h => ⟨h.1,g.le i.2 h.2⟩
    maps_sub := fun i h => Or.imp id (g.maps_sub i.2) h }
  let u := prodPairFst V.forget W
  let v := prodPairSnd V.cover W
  let u' := prodPairFst V.forget W'
  let v' := prodPairSnd V.cover W'
  let a₀ := u.pull (idCoeff F) p a
  let b₀ := v.pull (idCoeff G) q b
  have he : k.pull (idCoeff F) p a₀ = u'.pull (idCoeff F) p a :=
    funext fun _ => F.res_res_apply _ _ _
  have he' : k.pull (idCoeff G) q b₀ = v'.pull (idCoeff G) q (g.pull (idCoeff G) q b) :=
    funext fun _ => (G.res_res_apply _ _ _).trans (G.res_res_apply _ _ _).symm
  symm
  refine Eq.trans (union_refine pair hm hpair P (firstMark V W) a₀
    (open_pull_mem V.forget u ha.1) (support_first V W a ha) b₀
    (open_pull_mem W v hb.1) (support_last V W b hb) k (supportOrd V W)
    (supportOrd V W') (supportInitial V W) (supportInitial V W')) ?_
  letI : LinearOrder Q.cover.ι := supportOrd V W'
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H (D ⊔ A) m Q)
    (congrArg₂ (fun x y => cupAlt pair Q.cover hm x y) he he')))

include hpair ha in
theorem support_exact (h : b ∈ relCoboundaries G W q) :
    supportCup pair hm V W a b ∈ relB H (D ⊔ A) m := by
  let P := prodPair V.cover W
  letI : LinearOrder P.cover.ι := supportOrd V W
  let u := prodPairFst V.forget W
  let v := prodPairSnd V.cover W
  have hd : ∀ i ∈ firstMark V W, P.cover.set i ≤ D :=
    fun i hi _ hz => V.sub_le i.1 hi hz.1
  have hs : ∀ x ∈ D, ∃ i ∈ firstMark V W, x ∈ P.cover.set i := by
    intro x hx
    obtain ⟨i,hi,hix⟩ := V.sub_covers x hx
    obtain ⟨j,hjx⟩ := W.cover.covers x
    exact ⟨(i,j),hi,hix,hjx⟩
  exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (supportPair V W)
    ⟨_,union_exact pair hm hpair P (firstMark V W) (supportInitial V W) _ _ hd hs
      (open_pull_mem V.forget u ha.1) (support_first V W a ha)
      (v.pull_coboundaries (idCoeff G) q b h),rfl⟩)

include hpair ha in
theorem support_linear (A : Opens X) :
    ∃ L : RelCechH G A q →ₗ[R] RelCechH H (D ⊔ A) m,
      ∀ (W : PairCover X A) b (hb : b ∈ relCocycles G W q),
        L (relClass G A q W b hb) = supportClass pair hm hpair V W a b ha hb := by
  apply descend (fun W => supportCup pair hm V W a)
    (fun W b hb => support_mem pair hm hpair V W a b ha hb)
  · exact fun W b h => support_exact pair hm hpair V W a b ha h
  · exact fun W _ g b hb => support_refine pair hm hpair V W a b ha hb g

end SupportedDescent
section CupPull

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
  (relPull_relClass)

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
    {F G H : HA.OpenModule R X} {F' G' H' : HA.OpenModule R Y}
    {A : Opens X} {A' : Opens Y} (f : C(X,Y))

/-- Realize a relative pullback on any compatible pair cover, including one
without duplicated marked indices. -/
theorem pull_on_pair (hf : ∀ x ∈ A, f x ∈ A') (φ : F'.Hom (HA.directOpen f F))
    {p : ℕ} {V : PairCover Y A'} {W : PairCover X A}
    (m : PairCoverMap f V W) (c : HA.CechCochains F' V.cover p) (hc : c ∈ relCocycles F' V p) :
    relPull f hf φ p (relClass F' A' p V c hc) =
      relClass F A p W (m.pull φ p c) (m.pull_cocycles φ p c hc) := by
  classical
  let T := PairCover.comap f hf V
  let g : W.cover.ι → T.cover.ι := fun b => if h : b ∈ W.sub then
    Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ else Sum.inl (m.toFun b)
  let k : PairCoverMap (ContinuousMap.id X) T W := {
    toFun := g
    le := by
      intro b x hx
      change x ∈ T.cover.set (g b)
      by_cases h : b ∈ W.sub
      · rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
        exact ⟨m.le b hx, W.sub_le b h hx⟩
      · rw [show g b = Sum.inl (m.toFun b) from dif_neg h]
        exact m.le b hx
    maps_sub := by
      intro b h
      rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
      exact ⟨_, rfl⟩ }
  let k₀ := PairCover.comapMap f hf V
  have he : (fun b => k₀.toFun (k.toFun b)) = m.toFun := by
    funext b
    change k₀.toFun (g b) = _
    by_cases h : b ∈ W.sub
    · rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
      rfl
    · rw [show g b = Sum.inl (m.toFun b) from dif_neg h]
      rfl
  have hle : ∀ b, W.cover.set b ≤ preOpen f (V.cover.set (k₀.toFun (k.toFun b))) :=
    fun b x hx => k₀.le _ (k.le b hx)
  have hc' : k.pull (idCoeff F) p (k₀.pull φ p c) = m.pull φ p c := by
    refine Eq.trans ?_ (LinearMap.congr_fun (pairPull_index_congr f φ V.cover W.cover
      _ _ hle m.le he p) c)
    funext t
    exact F.res_res_apply _ _ _
  rw [relPull_relClass, ← Data.relClass_pull k]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn F A p W) hc'))

/-- For an exact inverse image of the marked open, keep the old ordered
index set; in particular the two faces are pulled back in the same order. -/
def exactCover (V : PairCover Y A') (h : ∀ x, x ∈ A ↔ f x ∈ A') : PairCover X A where
  cover := V.cover.comap f
  sub := V.sub
  sub_le i hi x hx := (h x).mpr (V.sub_le i hi hx)
  sub_covers x hx := V.sub_covers (f x) ((h x).mp hx)

end CupPull

section PullSupported
open ImplicitAtlas.Full.XP.CechOpenBasics Data

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
    {F G H : HA.OpenModule R X} {F' G' H' : HA.OpenModule R Y}
    {A D : Opens X} {A' D' : Opens Y} (f : C(X,Y))

def exactPull (V : PairCover Y A') (h : ∀ x, x ∈ A ↔ f x ∈ A') :
    PairCoverMap f V (exactCover f V h) :=
  ⟨id, fun _ _ hx => hx, fun _ hx => hx⟩

theorem exactPull_eval (V : PairCover Y A') (h : ∀ x, x ∈ A ↔ f x ∈ A')
    (δ : F'.Hom (HA.directOpen f F)) (n : ℕ) (c : HA.CechCochains F' V.cover n)
    (t : Fin (n+1) → V.cover.ι) :
    (exactPull f V h).pull δ n c t = (δ.app (op (HA.cechPatch V.cover t))).hom (c t) :=
  F.res_self_apply _ _

theorem pull_projection {T' : Opens Y} {T : Opens X}
    (V : PairCover Y A') (W : PairCover Y T')
    (h : ∀ x, x ∈ A ↔ f x ∈ A') (h' : ∀ x, x ∈ T ↔ f x ∈ T')
    (u : PairCoverMap (ContinuousMap.id Y) V W)
    (v : PairCoverMap (ContinuousMap.id X) (exactCover f V h) (exactCover f W h'))
    (hv : v.toFun = u.toFun)
    (δ : F'.Hom (HA.directOpen f F)) (n : ℕ) (c : HA.CechCochains F' V.cover n) :
    (exactPull f W h').pull δ n (u.pull (idCoeff F') n c) =
      v.pull (idCoeff F) n ((exactPull f V h).pull δ n c) := by
  funext t
  let P := HA.cechPatch W.cover t
  let Q := HA.cechPatch V.cover (u.toFun ∘ t)
  have he : P ≤ Q := fun _ hx j => u.le _ (hx j)
  rw [exactPull_eval]
  change (δ.app (op P)).hom ((F'.res Q P he).hom (c (u.toFun ∘ t))) = _
  rw [coeff_res f δ]
  have hx : HA.cechPatch (exactCover f W h').cover t ≤
      HA.cechPatch (exactCover f V h).cover (v.toFun ∘ t) :=
    fun _ hx j => v.le _ (hx j)
  change _ = (F.res _ _ hx).hom ((exactPull f V h).pull δ n c (v.toFun ∘ t))
  revert hx
  rw [hv]
  intro hx
  rw [exactPull_eval]
  rfl

theorem exact_cup (V : PairCover Y A') (h : ∀ x, x ∈ A ↔ f x ∈ A')
    (φ : F'.Hom (HA.directOpen f F)) (γ : G'.Hom (HA.directOpen f G))
    (η : H'.Hom (HA.directOpen f H))
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    (pair' : ∀ U : Opens Y, F'.obj U →ₗ[R] G'.obj U →ₗ[R] H'.obj U)
    (hnat : ∀ (V : Opens Y) (u : F'.obj V) (v : G'.obj V),
      (η.app (op V)).hom (pair' V u v) =
        pair (preOpen f V) ((φ.app (op V)).hom u) ((γ.app (op V)).hom v))
    {p q m : ℕ} (hm : p + q = m) (a : HA.CechCochains F' V.cover p)
    (b : HA.CechCochains G' V.cover q) [o : LinearOrder V.cover.ι]
    (hc : cupAlt pair' V.cover hm a b ∈ relCocycles H' V m) :
    letI : LinearOrder (exactCover f V h).cover.ι := o
    (exactPull f V h).pull η m (cupAlt pair' V.cover hm a b) =
      cupAlt pair (exactCover f V h).cover hm
        ((exactPull f V h).pull φ p a) ((exactPull f V h).pull γ q b) := by
  letI : LinearOrder (exactCover f V h).cover.ι := o
  let k := exactPull f V h
  refine alt_ext (k.pull_cocycles η m _ hc).1.1 (cupAlt_mem _ _ _ _ _) ?_
  intro t ht
  rw [exactPull_eval, cupAlt_strictMono pair' V.cover hm a b t ht,
    cupAlt_strictMono pair _ hm _ _ t ht]
  unfold cupRaw pull
  rw [hnat,coeff_res f φ,coeff_res f γ,exactPull_eval,exactPull_eval]
  rfl


theorem support_pull (V : PairCover Y D') (W : PairCover Y A')
    (hD : ∀ x, x ∈ D ↔ f x ∈ D') (hA : ∀ x, x ∈ A ↔ f x ∈ A')
    (φ : F'.Hom (HA.directOpen f F)) (γ : G'.Hom (HA.directOpen f G))
    (η : H'.Hom (HA.directOpen f H))
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    (pair' : ∀ U : Opens Y, F'.obj U →ₗ[R] G'.obj U →ₗ[R] H'.obj U)
    (hnat : ∀ (V : Opens Y) (u : F'.obj V) (v : G'.obj V),
      (η.app (op V)).hom (pair' V u v) =
        pair (preOpen f V) ((φ.app (op V)).hom u) ((γ.app (op V)).hom v))
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    (hpair' : ∀ (U W : Opens Y) (h : W ≤ U) (x : F'.obj U) (y : G'.obj U),
      (H'.res U W h).hom (pair' U x y) = pair' W ((F'.res U W h).hom x) ((G'.res U W h).hom y))
    {p q m : ℕ} (hm : p + q = m) (a : HA.CechCochains F' V.cover p)
    (b : HA.CechCochains G' W.cover q) (ha : a ∈ relCocycles F' V p)
    (hb : b ∈ relCocycles G' W q) :
    relPull f (A := D ⊔ A) (A' := D' ⊔ A')
      (fun x h => Or.imp (hD x).mp (hA x).mp h) η m (supportClass pair' hm hpair' V W a b ha hb) =
    supportClass pair hm hpair (exactCover f V hD) (exactCover f W hA)
      _ _ ((exactPull f V hD).pull_cocycles φ p a ha)
        ((exactPull f W hA).pull_cocycles γ q b hb) := by
  let V₀ := exactCover f V hD
  let W₀ := exactCover f W hA
  let P := supportPair V W
  let Q := supportPair V₀ W₀
  let u := prodPairFst V.forget W
  let v := prodPairSnd V.cover W
  let u₀ := prodPairFst V₀.forget W₀
  let v₀ := prodPairSnd V₀.cover W₀
  let a' := u.pull (idCoeff F') p a
  let b' := v.pull (idCoeff G') q b
  letI : LinearOrder P.cover.ι := supportOrd V W
  have hx : ∀ x, x ∈ D ⊔ A ↔ f x ∈ D' ⊔ A' :=
    fun x => or_congr (hD x) (hA x)
  have hc : cupAlt pair' P.cover hm a' b' ∈ relCocycles H' P m :=
    union_mem pair' hm hpair' P (firstMark V W) _
      (open_pull_mem V.forget u ha.1)
      (support_first V W a ha) _ (open_pull_mem W v hb.1)
      (support_last V W b hb) (supportOrd V W) (supportInitial V W)
  change relPull f _ η m (relClass H' _ m P _ hc) = _
  rw [pull_on_pair _ _ _ (exactPull f P hx)]
  have he : (exactPull f P hx).pull φ p a' =
      u₀.pull (idCoeff F) p ((exactPull f V hD).pull φ p a) :=
    pull_projection f V.forget (prodPair V.cover W).forget (A := ⊥) (T := ⊥)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) u u₀ rfl φ p a
  have he' : (exactPull f P hx).pull γ q b' =
      v₀.pull (idCoeff G) q ((exactPull f W hA).pull γ q b) :=
    pull_projection f W (prodPair V.cover W) hA hA v v₀ rfl γ q b
  have eq := exact_cup f P hx φ γ η pair pair' hnat hm a' b' hc
  rw [he,he'] at eq
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H (D ⊔ A) m Q) eq))

end PullSupported
section Coeff

variable (R : Type) [CommRing R] (N K : ℕ)

abbrev modelHom := ModuleCat.of R (modelOrientation R K →ₗ[R] modelOrientation R N)

def modelPair {Z : Type} [TopologicalSpace Z] (U : Opens Z) :
    (locallyConstantOpen Z (modelHom R N K)).obj U →ₗ[R]
      (locallyConstantOpen Z (modelOrientation R K)).obj U →ₗ[R]
        (locallyConstantOpen Z (modelOrientation R N)).obj U :=
  show locallyConstantSections (modelHom R N K) U →ₗ[R]
    locallyConstantSections (modelOrientation R K) U →ₗ[R]
      locallyConstantSections (modelOrientation R N) U from
  LinearMap.mk₂ R
    (fun a b => ⟨fun z => a.1 z (b.1 z), by
      have ha : IsLocallyConstant a.1 := a.2
      have hb : IsLocallyConstant b.1 := b.2
      rw [IsLocallyConstant.iff_eventually_eq] at ha hb
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro z
      filter_upwards [ha z, hb z] with y hy hy'
      rw [hy, hy']⟩)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun a b c => Subtype.ext (funext fun z => map_add (a.1 z) (b.1 z) (c.1 z)))
    (fun d a b => Subtype.ext (funext fun z => map_smul (a.1 z) d (b.1 z)))

end Coeff
section HalfSpaceSplit

abbrev FaceLabel (n : ℕ) := Option (Fin n × Bool)

def labelRank (k : Fin (n+1)) : FaceLabel n → Fin (n+1)
  | none => k
  | some (i, _) => k.succAbove i

def positiveLabel : FaceLabel n → Prop
  | none => True
  | some (_, b) => b = true

theorem rank_none (k : Fin (n+1)) (t : Fin (n+1) → FaceLabel n)
    (ht : ∀ i, labelRank k (t i) = i) : t k = none := by
  have h := ht k
  cases e : t k with
  | none => rfl
  | some v =>
    rw [e] at h
    exact (Fin.succAbove_ne k v.1 h).elim

theorem rank_some (k : Fin (n+1)) (t : Fin (n+1) → FaceLabel n)
    (ht : ∀ i, labelRank k (t i) = i) (i : Fin n) :
    ∃ b, t (k.succAbove i) = some (i,b) := by
  have h := ht (k.succAbove i)
  cases e : t (k.succAbove i) with
  | none =>
    rw [e] at h
    exact (Fin.succAbove_ne k i h.symm).elim
  | some v =>
    rw [e] at h
    have h' : v.1 = i := Fin.succAbove_right_injective (p := k) h
    exact ⟨v.2, congrArg some (Prod.ext h' rfl)⟩

open scoped Classical in
theorem rank_det (k : Fin (n+1)) (t : Fin (n+1) → FaceLabel n)
    (ht : ∀ i, labelRank k (t i) = i) :
    (halfSpaceMatrix n t).det = if ∀ i, positiveLabel (t i) then (-1 : ℤ)^k.val else 0 := by
  split
  next hall =>
    have e : (halfSpaceMatrix n t).submatrix Fin.succ k.succAbove = 1 := by
      ext i j
      obtain ⟨b, h⟩ := rank_some k t ht j
      have hb := hall (k.succAbove j)
      rw [h] at hb
      change b = true at hb
      change (if t (k.succAbove j) = some (i,true) then (1 : ℤ) else 0) = _
      rw [h, hb, Matrix.one_apply]
      simp [eq_comm]
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single k]
    · have hk : halfSpaceMatrix n t 0 k = 1 := if_pos (rank_none k t ht)
      rw [e, Matrix.det_one, hk, mul_one, mul_one]
    · intro i _ hi
      have hz : halfSpaceMatrix n t 0 i = 0 := by
        refine if_neg ?_
        intro hi'
        have h := ht i
        rw [hi'] at h
        exact hi h.symm
      rw [hz, mul_zero, zero_mul]
    · simp
  next h =>
    push_neg at h
    obtain ⟨i, hi⟩ := h
    cases e : t i with
    | none => rw [e] at hi; exact (hi trivial).elim
    | some v =>
      refine Matrix.det_eq_zero_of_row_eq_zero v.1.succ fun j => ?_
      refine if_neg ?_
      intro hj
      have h₁ := ht i
      have h₂ := ht j
      rw [e] at h₁
      rw [hj] at h₂
      have hij : i = j := h₁.symm.trans h₂
      rw [hij,hj] at hi
      exact hi rfl


variable {p q : ℕ}

def leftLabel (p q : ℕ) : FaceLabel (p+q) → FaceLabel p
  | none => none
  | some (i,b) => if h : i.val < p then some (⟨i.val,h⟩,b) else none

def rightLabel (p q : ℕ) : FaceLabel (p+q) → FaceLabel q
  | none => none
  | some (i,b) => if h : i.val < p then none else some (⟨i.val-p,by omega⟩,b)

def middle (p q : ℕ) : Fin (p+q+1) := ⟨p, by omega⟩

theorem rank_val (k : Fin (n+1)) (i : Fin n) (b : Bool) :
    (labelRank k (some (i,b))).val = if i.val < k.val then i.val else i.val+1 := by
  change (if i.val < k.val then i.castSucc else i.succ).val = _
  split <;> rfl

theorem rank_left (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : ∀ i, labelRank (middle p q) (t i) = i) (i : Fin (p+1)) :
    labelRank (Fin.last p) (leftLabel p q (t (frontFace (show p+q=p+q from rfl) i))) = i := by
  have h := ht (frontFace (show p+q=p+q from rfl) i)
  cases e : t (frontFace (show p+q=p+q from rfl) i) with
  | none =>
    rw [e] at h
    have hh := congrArg Fin.val h
    exact Fin.ext hh
  | some v =>
    rw [e] at h
    apply Fin.ext
    have hh := congrArg Fin.val h
    rw [rank_val] at hh
    change (if v.1.val < p then v.1.val else v.1.val + 1) = i.val at hh
    simp only [leftLabel]
    split
    · rw [rank_val]
      simp only [Fin.val_last]
      split_ifs at *
      omega
    · change p = i.val
      split_ifs at hh
      omega

theorem rank_right (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : ∀ i, labelRank (middle p q) (t i) = i) (i : Fin (q+1)) :
    labelRank 0 (rightLabel p q (t (backFace (show p+q=p+q from rfl) i))) = i := by
  have h := ht (backFace (show p+q=p+q from rfl) i)
  cases e : t (backFace (show p+q=p+q from rfl) i) with
  | none =>
    rw [e] at h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change p = p + i.val at hh
    exact (Nat.add_left_cancel (show p + 0 = p + i.val by simpa using hh))
  | some v =>
    rw [e] at h
    apply Fin.ext
    have hh := congrArg Fin.val h
    rw [rank_val] at hh
    change (if v.1.val < p then v.1.val else v.1.val + 1) = p + i.val at hh
    simp only [rightLabel]
    split
    · change 0 = i.val
      split_ifs at hh
      omega
    · rw [rank_val]
      simp only [Fin.val_zero, Nat.not_lt_zero, if_false]
      split_ifs at hh
      omega


theorem split_det (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : ∀ i, labelRank (middle p q) (t i) = i) :
    (halfSpaceMatrix (p+q) t).det =
      (halfSpaceMatrix p (leftLabel p q ∘ t ∘ frontFace (show p+q=p+q from rfl))).det *
      (halfSpaceMatrix q (rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl))).det := by
  classical
  have hL : ∀ i, labelRank (Fin.last p)
      ((leftLabel p q ∘ t ∘ frontFace (show p+q=p+q from rfl)) i) = i := rank_left t ht
  have hR : ∀ i, labelRank 0
      ((rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl)) i) = i := rank_right t ht
  rw [rank_det _ _ ht, rank_det _ _ hL, rank_det _ _ hR]
  by_cases h : ∀ i, positiveLabel (t i)
  · rw [if_pos h, if_pos, if_pos]
    · simp [middle]
    · intro i
      simp only [Function.comp_apply]
      specialize h (backFace (show p+q=p+q from rfl) i)
      cases e : t (backFace (show p+q=p+q from rfl) i) with
      | none => trivial
      | some v =>
        rw [e] at h
        simp only [rightLabel]
        split <;> [trivial; exact h]
    · intro i
      simp only [Function.comp_apply]
      specialize h (frontFace (show p+q=p+q from rfl) i)
      cases e : t (frontFace (show p+q=p+q from rfl) i) with
      | none => trivial
      | some v =>
        rw [e] at h
        simp only [leftLabel]
        split <;> [exact h; trivial]
  rw [if_neg h]
  push_neg at h
  obtain ⟨i, hi⟩ := h
  have hh := ht i
  cases e : t i with
  | none =>
    rw [e] at hi
    exact (hi trivial).elim
  | some v =>
    rw [e] at hi hh
    have hr := congrArg Fin.val hh
    rw [rank_val] at hr
    change (if v.1.val < p then v.1.val else v.1.val + 1) = i.val at hr
    by_cases hv : v.1.val < p
    · rw [if_neg, zero_mul]
      intro h
      have he : i.val ≤ p := by split_ifs at hr; omega
      let j : Fin (p+1) := ⟨i.val, by omega⟩
      specialize h j
      change positiveLabel (leftLabel p q (t i)) at h
      rw [e] at h
      simp only [leftLabel, dif_pos hv] at h
      exact hi h
    · have hz : ¬ ∀ i, positiveLabel
          ((rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl)) i) := by
        intro h
        have he : p ≤ i.val := by split_ifs at hr; omega
        let j : Fin (q+1) := ⟨i.val-p, by omega⟩
        specialize h j
        have hj : backFace (show p+q=p+q from rfl) j = i :=
          Fin.ext (Nat.add_sub_of_le he)
        simp only [Function.comp_apply, hj, e, rightLabel, dif_neg hv] at h
        exact hi h
      rw [if_neg hz, mul_zero]


def labelBool : FaceLabel n → Bool
  | none => false
  | some (_,b) => b

def labelCode (k : Fin (n+1)) (x : FaceLabel n) : ℕ :=
  2*(labelRank k x).val + if labelBool x then 1 else 0

private theorem bit_le {a b : ℕ} {u v : Bool}
    (h : 2*a + (if u then 1 else 0) ≤ 2*b + (if v then 1 else 0)) : a ≤ b := by
  apply le_of_not_gt
  intro hba
  have hl := Nat.mul_le_mul_left 2 (show b+1 ≤ a from hba)
  rw [Nat.mul_succ] at hl
  have hv : (if v then 1 else 0 : ℕ) ≤ 1 := by
    split
    · exact le_refl _
    · exact Nat.zero_le _
  exact (Nat.not_succ_le_self (2*b+1)) (hl.trans
    ((Nat.le_add_right _ _).trans (h.trans (Nat.add_le_add_left hv _))))

theorem labelCode_injective (k : Fin (n+1)) : Function.Injective (labelCode k) := by
  intro x y e
  have he : labelRank k x = labelRank k y := by
    apply Fin.ext
    exact le_antisymm (bit_le e.le) (bit_le e.ge)
  have hb : labelBool x = labelBool y := by
    unfold labelCode at e
    rw [he] at e
    cases hx : labelBool x <;> cases hy : labelBool y <;> simp_all
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some v => exact (Fin.succAbove_ne k v.1 he.symm).elim
  | some u =>
    cases y with
    | none => exact (Fin.succAbove_ne k u.1 he).elim
    | some v =>
      refine congrArg some (Prod.ext ?_ hb)
      exact Fin.succAbove_right_injective (p := k) he

def labelOrder (k : Fin (n+1)) : LinearOrder (FaceLabel n) :=
  LinearOrder.lift' _ (labelCode_injective k)

theorem label_rank_order (k : Fin (n+1)) (t : Fin (n+1) → FaceLabel n)
    (ht : StrictMono (fun i => labelCode k (t i)))
    (hopp : ∀ i j a, t i = some (a,false) → t j = some (a,true) → False) :
    ∀ i, labelRank k (t i) = i := by
  have h : StrictMono (fun i => labelRank k (t i)) := by
    intro i j hij
    have he := ht hij
    change labelCode k (t i) < labelCode k (t j) at he
    unfold labelCode at he
    have hle : labelRank k (t i) ≤ labelRank k (t j) := by
      exact bit_le he.le
    refine lt_of_le_of_ne hle ?_
    intro h
    change labelRank k (t i) = labelRank k (t j) at h
    rw [h] at he
    have hb : labelBool (t i) = false ∧ labelBool (t j) = true := by
      cases hi : labelBool (t i) <;> cases hj : labelBool (t j) <;> simp_all
    obtain ⟨a, ha⟩ : ∃ a, t j = some (a,true) := by
      cases e : t j with
      | none => simp [e, labelBool] at hb
      | some v =>
        rw [e] at hb
        exact ⟨v.1, congrArg some (Prod.ext rfl hb.2)⟩
    rw [ha] at h
    cases e : t i with
    | none =>
      rw [e] at h
      exact Fin.succAbove_ne k a h.symm
    | some v =>
      rw [e] at h hb
      have h' : v.1 = a := Fin.succAbove_right_injective (p := k) h
      exact hopp i j a (e.trans (congrArg some (Prod.ext h' hb.1))) ha
  have hl := h.id_le
  have hr : StrictMono (fun i : Fin (n+1) => (labelRank k (t i.rev)).rev) :=
    fun _ _ hij => Fin.rev_lt_rev.mpr (h (Fin.rev_lt_rev.mpr hij))
  intro i
  have h₁ := hl i
  have h₂ := hr.id_le i.rev
  change i ≤ labelRank k (t i) at h₁
  change i.rev ≤ (labelRank k (t i.rev.rev)).rev at h₂
  rw [Fin.rev_rev, Fin.rev_le_rev] at h₂
  exact le_antisymm h₂ h₁


theorem patch_det (p q : ℕ) (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : StrictMono (fun i => labelCode (middle p q) (t i)))
    (x : HA.cechPatch (halfSpaceCover (p+q)).cover t) :
    (halfSpaceMatrix (p+q) t).det =
      (halfSpaceMatrix p (leftLabel p q ∘ t ∘ frontFace (show p+q=p+q from rfl))).det *
      (halfSpaceMatrix q (rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl))).det := by
  apply split_det
  refine label_rank_order _ _ ht ?_
  intro i j a hi hj
  have h₁ : x.val ∈ (halfSpaceCover (p+q)).cover.set (t i) := x.2 i
  have h₂ : x.val ∈ (halfSpaceCover (p+q)).cover.set (t j) := x.2 j
  rw [hi] at h₁
  rw [hj] at h₂
  exact lt_asymm (show x.val a < 0 from h₁) (show 0 < x.val a from h₂)

theorem ordered_model_pair {R : Type} [CommRing R] (p q : ℕ)
    (a : modelOrientation R q →ₗ[R] modelOrientation R (p+q)) (b : modelOrientation R q)
    (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : StrictMono (fun i => labelCode (middle p q) (t i)))
    (x : HA.cechPatch (halfSpaceCover (p+q)).cover t) :
    (halfSpaceCochain R (p+q) (a b) t).1 x =
    ((halfSpaceMatrix p (leftLabel p q ∘ t ∘ frontFace (show p+q=p+q from rfl))).det • a)
      ((halfSpaceMatrix q (rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl))).det • b) := by
  change (halfSpaceMatrix (p+q) t).det • a b = _
  rw [patch_det p q t ht x, LinearMap.smul_apply, map_zsmul, mul_smul]

variable (R : Type) [CommRing R] (p q : ℕ)

def firstHalf (a : modelHom R (p+q) q) :
    HA.CechCochains (locallyConstantOpen (VFC.Rn (p+q)) (modelHom R (p+q) q))
      (halfSpaceCover (p+q)).cover p :=
  fun t => ⟨fun _ => (halfSpaceMatrix p (leftLabel p q ∘ t)).det • a, IsLocallyConstant.const _⟩

def secondHalf (b : modelOrientation R q) :
    HA.CechCochains (locallyConstantOpen (VFC.Rn (p+q)) (modelOrientation R q))
      (halfSpaceCover (p+q)).cover q :=
  fun t => ⟨fun _ => (halfSpaceMatrix q (rightLabel p q ∘ t)).det • b, IsLocallyConstant.const _⟩

/-- Exact ordered-product calculation on the split Euclidean model,
including the two cases of an empty coordinate block. -/
theorem split_cup (a : modelOrientation R q →ₗ[R] modelOrientation R (p+q))
    (b : modelOrientation R q) :
    letI : LinearOrder (halfSpaceCover (p+q)).cover.ι := labelOrder (middle p q)
    Data.cupAlt (modelPair R (p+q) q) (halfSpaceCover (p+q)).cover
      (show p+q=p+q from rfl) (firstHalf R p q a) (secondHalf R p q b) =
    halfSpaceCochain R (p+q) (a b) := by
  letI : LinearOrder (halfSpaceCover (p+q)).cover.ι := labelOrder (middle p q)
  refine alt_ext (Data.cupAlt_mem _ _ _ _ _) (halfSpaceCochain_mem R (p+q) (a b)).1.1 ?_
  intro t ht
  rw [Data.cupAlt_strictMono _ _ _ _ _ t ht]
  exact Subtype.ext (funext fun x => (ordered_model_pair p q a b t ht x).symm)

end HalfSpaceSplit

section SupportedCupValue
open Data ImplicitAtlas.Full.XP.CechOpenBasics
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    {D A : Opens X} (V : PairCover X D) (W : PairCover X A)

include hpair in
theorem support_forget (a : HA.CechCochains F V.cover p) (b : HA.CechCochains G W.cover q)
    (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q) :
    IsCupProduct pair hm
      (relPull (ContinuousMap.id X) (A := ⊥) (A' := D) (fun _ h => h.elim)
        (idCoeff F) p (relClass F D p V a ha))
      (relClass G A q W b hb)
      (relPull (ContinuousMap.id X) (A := A) (A' := D ⊔ A)
        (fun _ h => Or.inr h) (idCoeff H) m (supportClass pair hm hpair V W a b ha hb)) := by
  let P := prodPair V.cover W
  let Q := supportPair V W
  let u : PairCoverMap (ContinuousMap.id X) V P.forget := prodPairFst V W
  let v := prodPairSnd V.cover W
  let w : PairCoverMap (ContinuousMap.id X) Q P := ⟨id, fun _ _ h => h, fun _ h => Or.inr h⟩
  let a' := u.pull (idCoeff F) p a
  let b' := v.pull (idCoeff G) q b
  letI : LinearOrder P.cover.ι := supportOrd V W
  let c := cupAlt pair P.cover hm a' b'
  have hc : c ∈ relCocycles H Q m :=
    union_mem pair hm hpair Q (firstMark V W) _
      (open_pull_mem V.forget (prodPairFst V.forget W) ha.1)
      (support_first V W a ha) _ (open_pull_mem W v hb.1)
      (support_last V W b hb) (supportOrd V W) (supportInitial V W)
  refine ⟨P, supportOrd V W, a', u.pull_cocycles (idCoeff F) p a ha,
    b', v.pull_cocycles (idCoeff G) q b hb, _, w.pull_cocycles (idCoeff H) m c hc,
    pull_on_pair _ _ _ u a ha, (relClass_pull v b hb).symm, pull_on_pair _ _ _ w c hc, ?_⟩
  intro t ht
  have he : w.pull (idCoeff H) m c t = c t := H.res_self_apply _ _
  exact he.trans (cupAlt_strictMono pair P.cover hm a' b' t ht)

end SupportedCupValue

section SpaceProduct
open Data ImplicitAtlas.Full.XP.CechOpenBasics
open scoped Classical

variable (p q : ℕ)

theorem test_marked_iff (i : FaceLabel (p+q)) :
    leftLabel p q i ≠ none ↔ (labelRank (middle p q) i).val < p := by
  rcases i with _|⟨k,b⟩
  · change none ≠ (none : FaceLabel p) ↔ p < p
    simp
  rw [rank_val]
  unfold leftLabel
  change (if h : k.val < p then some ((⟨k.val,h⟩ : Fin p),b) else none) ≠ none ↔
    (if k.val < p then k.val else k.val + 1) < p
  split_ifs with h
  · exact iff_of_true (by simp) h
  exact iff_of_false (by simp) (by omega)

theorem initial_labels :
    Initial {a : FaceLabel (p+q) | leftLabel p q a ≠ none} (labelOrder (middle p q)) := by
  intro i j h hj
  change labelCode (middle p q) i ≤ labelCode (middle p q) j at h
  exact (test_marked_iff p q i).mpr
    (lt_of_le_of_lt (bit_le h) ((test_marked_iff p q j).mp hj))

variable {X : Type} [TopologicalSpace X] {D A : Opens X}
    (V : PairCover X D) (W : PairCover X A)
    (f : C(X,VFC.Rn (p+q))) (h : ∀ x, x ∈ D ⊔ A ↔ f x ∈ punctured (p+q))
    (u : FaceLabel (p+q) → V.cover.ι) (v : FaceLabel (p+q) → W.cover.ι)
    (hu : ∀ a, preOpen f ((halfSpaceCover (p+q)).cover.set a) ≤ V.cover.set (u a))
    (hv : ∀ a, preOpen f ((halfSpaceCover (p+q)).cover.set a) ≤ W.cover.set (v a))
    (hm : ∀ a, u a ∈ V.sub ↔ leftLabel p q a ≠ none)
    (hn : ∀ a, rightLabel p q a ≠ none → v a ∈ W.sub)

def combineMap : PairCoverMap (ContinuousMap.id X) (supportPair V W)
    (exactCover f (halfSpaceCover (p+q)) h) where
  toFun i := (u i,v i)
  le i _ hi := ⟨hu i hi,hv i hi⟩
  maps_sub := by
    rintro _ ⟨⟨i,b⟩,rfl⟩
    by_cases hi : i.val < p
    · exact Or.inl ((hm _).mpr (by simp [leftLabel,hi]))
    · exact Or.inr (hn _ (by simp [rightLabel,hi]))

variable (R : Type) [CommRing R]
    (a : HA.CechCochains (locallyConstantOpen X (modelHom R (p+q) q)) V.cover p)
    (b : HA.CechCochains (locallyConstantOpen X (modelOrientation R q)) W.cover q)
    (α : modelHom R (p+q) q) (β : modelOrientation R q)

include hm hn hu hv in
theorem combined_split
    (ha : a ∈ relCocycles (locallyConstantOpen X (modelHom R (p+q) q)) V p)
    (hb : b ∈ relCocycles (locallyConstantOpen X (modelOrientation R q)) W q)
    (he : ∀ (t : Fin (p+1) → FaceLabel (p+q)) (z : HA.cechPatch V.cover (u ∘ t)),
      (a (u ∘ t)).1 z = (halfSpaceMatrix p (leftLabel p q ∘ t)).det • α)
    (he' : ∀ (t : Fin (q+1) → FaceLabel (p+q)) (z : HA.cechPatch W.cover (v ∘ t)),
      (b (v ∘ t)).1 z = (halfSpaceMatrix q (rightLabel p q ∘ t)).det • β) :
    supportClass (modelPair R (p+q) q) (show p+q=p+q from rfl) (fun _ _ _ _ _ => rfl)
      V W a b ha hb =
    relPull f (A := D ⊔ A) (A' := punctured (p+q)) (fun x => (h x).mp)
      (locallyConstantPull (modelOrientation R (p+q)) f) (p+q)
      (halfSpaceClass R (p+q) (α β)) := by
  let Q := exactCover f (halfSpaceCover (p+q)) h
  let P := supportPair V W
  let k := combineMap p q V W f h u v hu hv hm hn
  let F := locallyConstantOpen X (modelHom R (p+q) q)
  let G := locallyConstantOpen X (modelOrientation R q)
  let H := locallyConstantOpen X (modelOrientation R (p+q))
  let l := prodPairFst V.forget W
  let r := prodPairSnd V.cover W
  letI : LinearOrder Q.cover.ι := labelOrder (middle p q)
  have hk : Initial (k.toFun ⁻¹' firstMark V W) (labelOrder (middle p q)) :=
    fun i j hij hj => (hm i).mpr (initial_labels p q i j hij ((hm j).mp hj))
  refine Eq.trans (union_refine (modelPair R (p+q) q) (show p+q=p+q from rfl)
    (fun _ _ _ _ _ => rfl) P (firstMark V W) _ (open_pull_mem V.forget l ha.1)
    (support_first V W a ha) _ (open_pull_mem W r hb.1)
    (support_last V W b hb) k (supportOrd V W) _ (supportInitial V W) hk) ?_
  unfold halfSpaceClass
  rw [pull_on_pair _ _ _ (exactPull f (halfSpaceCover (p+q)) h)]
  let a' := k.pull (idCoeff F) p (l.pull (idCoeff F) p a)
  let b' := k.pull (idCoeff G) q (r.pull (idCoeff G) q b)
  let c := (exactPull f (halfSpaceCover (p+q)) h).pull
    (locallyConstantPull (modelOrientation R (p+q)) f) (p+q) (halfSpaceCochain R (p+q) (α β))
  have hc : c ∈ relCocycles H Q (p+q) :=
    (exactPull f (halfSpaceCover (p+q)) h).pull_cocycles _ _ _ (halfSpaceCochain_mem _ _ _)
  have e : cupAlt (modelPair R (p+q) q) Q.cover (show p+q=p+q from rfl) a' b' = c := by
    refine alt_ext (cupAlt_mem _ _ _ _ _) hc.1.1 ?_
    intro t ht
    rw [cupAlt_strictMono _ _ _ _ _ t ht]
    refine Subtype.ext (funext fun z => ?_)
    let i := frontFace (show p+q=p+q from rfl)
    let j := backFace (show p+q=p+q from rfl)
    have hz : f z.val ∈ HA.cechPatch (halfSpaceCover (p+q)).cover t := z.2
    let z₁ : HA.cechPatch V.cover (u ∘ t ∘ i) := ⟨z.1,fun n => hu _ (z.2 (i n))⟩
    let z₂ : HA.cechPatch W.cover (v ∘ t ∘ j) := ⟨z.1,fun n => hv _ (z.2 (j n))⟩
    change (a (u ∘ t ∘ i)).1 z₁ ((b (v ∘ t ∘ j)).1 z₂) =
      (halfSpaceCochain R (p+q) (α β) t).1 ⟨_,hz⟩
    rw [he,he']
    exact (ordered_model_pair p q α β t ht ⟨_,hz⟩).symm
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H (D ⊔ A) (p+q) Q) e))

end SpaceProduct

section LabelAux
variable {p : ℕ}
abbrev OpenLabel (p : ℕ) := Option (Option (Fin p × Bool))
open scoped Classical

def stairWeight (p : ℕ) (t : Fin (p+1) → OpenLabel p) : ℤ :=
  if ∀ k, t k ≠ none then (halfSpaceMatrix p (fun k => (t k).join)).det else 0

theorem stairWeight_zero (t : Fin (p+1) → OpenLabel p) (h : ∀ k, t k ≠ some none) :
    stairWeight p t = 0 := by
  unfold stairWeight
  split_ifs with ht
  · apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro k
    change (if (t k).join = none then (1 : ℤ) else 0) = 0
    apply if_neg
    cases e : t k with
    | none => exact (ht k e).elim
    | some a => exact fun h' => h k (e.trans (congrArg some h'))
  · rfl

theorem stairWeight_repeat (t : Fin (p+1) → OpenLabel p) (ht : ¬ Function.Injective t) :
    stairWeight p t = 0 := by
  unfold stairWeight
  split_ifs
  · simp only [Function.Injective, not_forall] at ht
    obtain ⟨a,b,hab,hn⟩ := ht
    refine Matrix.det_zero_of_column_eq hn fun j => ?_
    change (if (t a).join = halfSpaceTop p j then (1 : ℤ) else 0) =
      if (t b).join = halfSpaceTop p j then 1 else 0
    rw [hab]
  · rfl

theorem stairWeight_perm (t : Fin (p+1) → OpenLabel p)
    (σ : Equiv.Perm (Fin (p+1))) :
    stairWeight p (t ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * stairWeight p t := by
  have he : (∀ k, (t ∘ σ) k ≠ none) ↔ ∀ k, t k ≠ none :=
    ⟨fun h k => by obtain ⟨j,rfl⟩ := σ.surjective k; exact h j,fun h k => h _⟩
  unfold stairWeight
  by_cases h : ∀ k, t k ≠ none
  · have hm : halfSpaceMatrix p (fun k => ((t ∘ σ) k).join) =
        (halfSpaceMatrix p (fun k => (t k).join)).submatrix id σ := by
      ext i j
      rfl
    rw [if_pos (he.mpr h),if_pos h,hm,Matrix.det_permute']
    simp
  · rw [if_neg (mt he.mp h),if_neg h,mul_zero]


end LabelAux
section WeightedCover
open TopologicalSpace
open ImplicitAtlas.Full.SA
open scoped Classical
variable {X R : Type} [TopologicalSpace X] [CommRing R] {p : ℕ}
    (F : HA.OpenModule R X) (V : HA.OpenCechCover X) (W : Opens X) (z : F.obj W)
    (a : (Fin (p+1) → V.ι) → ℤ)

theorem sections_empty (hF : HA.OpenSheafCondition F) (U : Opens X)
    (hU : IsEmpty ↥U) : Subsingleton (F.obj U) := by
  let g := fun _ : Empty => U
  have he : (⨆ i, g i) = U := by
    simp only [g,iSup_of_empty]
    exact le_antisymm bot_le (fun x hx => (hU.false ⟨x,hx⟩).elim)
  rw [← he]
  have h := hF Empty g (fun i => i.elim) (fun i => i.elim)
  exact ⟨fun x y => h.unique (fun i => i.elim) (fun i => i.elim)⟩

def supportedWeight : HA.CechCochains F V p :=
  fun t => if h : HA.cechPatch V t ≤ W then
    a t • (F.res W _ h).hom z else 0

theorem supportedWeight_zero (t : Fin (p+1) → V.ι) (ht : a t = 0) :
    supportedWeight F V W z a t = 0 := by
  simp [supportedWeight,ht]

theorem supportedWeight_restrict
    (ha : ∀ t, a t ≠ 0 → HA.cechPatch V t ≤ W) (t : Fin (p+1) → V.ι)
    (U : Opens X) (h : U ≤ HA.cechPatch V t) (hU : U ≤ W) :
    (F.res _ _ h).hom (supportedWeight F V W z a t) = a t • (F.res W U hU).hom z := by
  by_cases ht : a t = 0
  · rw [supportedWeight_zero F V W z a t ht, map_zero, ht, zero_smul]
  rw [supportedWeight, dif_pos (ha t ht), map_zsmul]
  exact congrArg (a t • ·) (F.res_res_apply (ha t ht) h z)

theorem supportedWeight_closed (hF : ∀ U : Opens X, IsEmpty ↥U → Subsingleton (F.obj U))
    (ha : ∀ t, a t ≠ 0 → HA.cechPatch V t ≤ W)
    (hb : ∀ t, ¬ Function.Injective t → a t = 0)
    (hc : ∀ (σ : Equiv.Perm (Fin (p+1))) (t : Fin (p+1) → V.ι),
      a (t ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * a t)
    (hd : ∀ t : Fin (p+2) → V.ι, ∀ x ∈ HA.cechPatch V t,
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val * a (t ∘ i.succAbove) = 0) :
    supportedWeight F V W z a ∈ HA.cechCocycles F V p := by
  refine ⟨⟨fun t ht => supportedWeight_zero F V W z a t (hb t ht), ?_⟩,?_⟩
  · intro σ t
    by_cases ht : a t = 0
    · rw [supportedWeight_zero F V W z a t ht,
        supportedWeight_zero F V W z a (t ∘ σ) (by rw [hc,ht,mul_zero]),map_zero,smul_zero]
    rw [supportedWeight_restrict F V W z a ha _ _ _ (ha t ht), hc, mul_smul]
    rw [supportedWeight,dif_pos (ha t ht)]
  · change HA.cechD _ _ p (supportedWeight F V W z a) = 0
    funext t
    rcases isEmpty_or_nonempty (HA.cechPatch V t) with h|⟨⟨x,hx⟩⟩
    · exact (hF _ h).elim _ _
    change ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
      (F.res _ _ (HA.cechPatch_le_comp V t i.succAbove)).hom
        (supportedWeight F V W z a (t ∘ i.succAbove)) = 0
    by_cases hw : HA.cechPatch V t ≤ W
    · calc
        _ = ∑ i : Fin (p+2), ((-1 : ℤ)^i.val * a (t ∘ i.succAbove)) • (F.res W _ hw).hom z := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [supportedWeight_restrict F V W z a ha _ _ _ hw, mul_smul]
        _ = 0 := by rw [← Finset.sum_smul,hd t x hx,zero_smul]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hz : a (t ∘ i.succAbove) = 0 := by
        by_contra h
        exact hw ((HA.cechPatch_le_comp V t i.succAbove).trans (ha _ h))
      rw [supportedWeight_zero F V W z a _ hz,map_zero,smul_zero]

end WeightedCover

section Ambient
open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full.SA
variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R] {p : ℕ}

/-- An extension needs no global retraction, only the separation relations of the labels. -/
structure AmbientOpens (Y : Type) [TopologicalSpace Y] (p : ℕ) where
  set : OpenLabel p → Opens Y
  covers : ∀ y : Y, ∃ a, y ∈ set a
  exterior : Disjoint (set none : Set Y) (set (some none) : Set Y)
  opposite : ∀ j : Fin p, Disjoint (set (some (some (j,false))) : Set Y)
      (set (some (some (j,true))) : Set Y)

variable (V : AmbientOpens Y p)

def AmbientOpens.marked : Opens Y :=
  ⨆ a : {a : OpenLabel p // a ≠ some none}, V.set a.val

theorem AmbientOpens.mem_marked (y : Y) :
    y ∈ V.marked ↔ ∃ a : OpenLabel p, a ≠ some none ∧ y ∈ V.set a := by
  simp [AmbientOpens.marked,TopologicalSpace.Opens.mem_iSup]

def AmbientOpens.pair : PairCover Y V.marked where
  cover := ⟨OpenLabel p,V.set,V.covers⟩
  sub := {a | a ≠ some none}
  sub_le a ha y hy := (V.mem_marked y).mpr ⟨a,ha,hy⟩
  sub_covers y := (V.mem_marked y).mp

theorem AmbientOpens.boundary (t : Fin (p+2) → OpenLabel p)
    (x : Y) (hx : ∀ k, x ∈ V.set (t k)) :
    ∑ i : Fin (p+2), (-1 : ℤ)^i.val * stairWeight p (t ∘ i.succAbove) = 0 := by
  by_cases ha : ∃ k, t k = some none
  · obtain ⟨k,hk⟩ := ha
    have hne (j : Fin (p+2)) : t j ≠ none := by
      intro hj
      exact Set.disjoint_left.mp (V.exterior) (show x ∈ V.set none by
        rw [← hj]; exact hx j) (show x ∈ V.set (some none) by rw [← hk]; exact hx k)
    let v := fun j => (t j).join
    have hv (j : Fin (p+2)) : t j = some (v j) := by
      unfold v
      cases h : t j with
      | none => exact (hne j h).elim
      | some a => rfl
    have he (i : Fin (p+2)) : stairWeight p (t ∘ i.succAbove) =
        (halfSpaceMatrix p (v ∘ i.succAbove)).det := by
      unfold stairWeight
      rw [if_pos (show ∀ j, (t ∘ i.succAbove) j ≠ none from fun j => hne (i.succAbove j))]
      rfl
    simp only [he]
    apply halfSpace_boundary_det p v
    intro k m j hk hm
    have h₁ := hx k
    have h₂ := hx m
    rw [hv k,hk] at h₁
    rw [hv m,hm] at h₂
    exact Set.disjoint_left.mp (V.opposite j) h₁ h₂
  · push_neg at ha
    exact Finset.sum_eq_zero fun i _ => by rw [stairWeight_zero (t ∘ i.succAbove) (fun j => ha (i.succAbove j)), mul_zero]

theorem AmbientOpens.core (t : Fin (p+1) → OpenLabel p) (ht : stairWeight p t ≠ 0) :
    HA.cechPatch V.pair.cover t ≤ V.set (some none) := by
  have h : ∃ k, t k = some none := by
    by_contra! h
    exact ht (stairWeight_zero t h)
  obtain ⟨k,hk⟩ := h
  intro y hy
  exact hk ▸ (show y ∈ V.set (t k) from hy k)

variable (G : HA.OpenModule R Y) (z : G.obj (V.set (some none)))

theorem AmbientOpens.cocycle (hG : ∀ U : Opens Y, IsEmpty ↥U → Subsingleton (G.obj U)) :
    supportedWeight G V.pair.cover _ z (stairWeight p) ∈ relCocycles G V.pair p := by
  refine ⟨supportedWeight_closed G V.pair.cover _ z (stairWeight p) hG V.core
    (fun t ht => stairWeight_repeat t ht) (fun σ t => stairWeight_perm t σ)
    (fun t x hx => V.boundary t x hx),?_⟩
  intro t ht
  exact supportedWeight_zero G V.pair.cover _ z (stairWeight p) t (stairWeight_zero t ht)


end Ambient

section OrderedBlocks
open ImplicitAtlas.Full.HA

def blocks {p q k : ℕ} (e : Fin p ⊕ Fin q ≃ Fin k) :
    VFC.Rn k ≃ₜ (VFC.Rn p × VFC.Rn q) where
  toFun x := ((EuclideanSpace.equiv (Fin p) ℝ).symm (fun i => x (e (.inl i))),
    (EuclideanSpace.equiv (Fin q) ℝ).symm (fun j => x (e (.inr j))))
  invFun u := (EuclideanSpace.equiv (Fin k) ℝ).symm
    (fun i => Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm i))
  left_inv x := by
    apply PiLp.ext
    intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    change Sum.elim (fun j => x (e (.inl j))) (fun j => x (e (.inr j))) (e.symm (e a)) = x (e a)
    rw [e.symm_apply_apply]
    cases a <;> rfl
  right_inv u := by
    refine Prod.ext (PiLp.ext (fun i => ?_)) (PiLp.ext (fun i => ?_))
    · change Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm (e (.inl i))) = u.1 i
      rw [e.symm_apply_apply]; rfl
    · change Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm (e (.inr i))) = u.2 i
      rw [e.symm_apply_apply]; rfl
  continuous_toFun := ((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp
    (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) (e (.inl i))).continuous)).prod_mk
    ((EuclideanSpace.equiv (Fin q) ℝ).symm.continuous.comp
      (continuous_pi fun j => (EuclideanSpace.proj (𝕜 := ℝ) (e (.inr j))).continuous))
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    cases e.symm i with
    | inl j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst
    | inr j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd

/-- The section frame puts the p normal coordinates first. The cochain model
uses the q test coordinates first. This permutation is fixed before taking
any coefficient ring. -/
def normalBlocks (p q : ℕ) : VFC.Rn (p+q) ≃ₜ (VFC.Rn p × VFC.Rn q) :=
  blocks (((Equiv.sumComm (Fin p) (Fin q)).trans finSumFinEquiv).trans (finCongr (Nat.add_comm q p)))

theorem normalBlocks_zero (p q : ℕ) : normalBlocks p q 0 = (0,0) := rfl


end OrderedBlocks

section LinearBlocks


def linearBlocks {n : ℕ} (r p : ℕ) (hd : p+r=n) :
    VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p) :=
  let h := blocks (((Equiv.sumComm (Fin r) (Fin p)).trans finSumFinEquiv).trans (finCongr hd))
  { toLinearEquiv :=
      { toFun := h
        invFun := h.symm
        left_inv := h.symm_apply_apply
        right_inv := h.apply_symm_apply
        map_add' := fun _ _ => Prod.ext (PiLp.ext fun _ => rfl) (PiLp.ext fun _ => rfl)
        map_smul' := fun _ _ => Prod.ext (PiLp.ext fun _ => rfl) (PiLp.ext fun _ => rfl) }
    continuous_toFun := h.continuous
    continuous_invFun := h.symm.continuous }

theorem linearBlocks_first (p r : ℕ) (z : VFC.Rn (p+r)) (i : Fin r) :
    (linearBlocks r p rfl z).1 i = z (Fin.natAdd p i) := rfl

theorem linearBlocks_second (p r : ℕ) (z : VFC.Rn (p+r)) (i : Fin p) :
    (linearBlocks r p rfl z).2 i = z (Fin.castAdd r i) := rfl

theorem split_derivative {p r n : ℕ} (hd : p+r=n)
    (Q : VFC.Rn n → VFC.Rn r × VFC.Rn p)
    (L : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p))
    (v : VFC.Rn n)
    (h : HasStrictFDerivAt Q (L : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn p)) v) :
    HasStrictFDerivAt ((linearBlocks r p hd).symm ∘ Q)
      ((L.trans (linearBlocks r p hd).symm) : VFC.Rn n →L[ℝ] VFC.Rn n) v :=
  (linearBlocks r p hd).symm.toContinuousLinearMap.hasStrictFDerivAt.comp v h


end LinearBlocks

section CoordinateLabels
open ImplicitAtlas.Full.HA.PointHomology

theorem block_labels (p r : ℕ) (w : VFC.Rn (p+r)) (a : FaceLabel (p+r))
    (h : w ∈ (halfSpaceCover (p+r)).cover.set a) :
    (linearBlocks r p rfl w).2 ∈ (halfSpaceCover p).cover.set (leftLabel p r a) ∧
    (linearBlocks r p rfl w).1 ∈ (halfSpaceCover r).cover.set (rightLabel p r a) := by
  rcases a with _|⟨i,t⟩
  · exact ⟨trivial,trivial⟩
  by_cases hi : i.val < p
  · let j : Fin p := ⟨i.val,hi⟩
    have he : (linearBlocks r p rfl w).2 j = w i :=
      (linearBlocks_second p r w j).trans (congrArg w (Fin.ext rfl))
    rw [leftLabel,rightLabel,dif_pos hi,dif_pos hi]
    refine ⟨?_,trivial⟩
    cases t
    · change (linearBlocks r p rfl w).2 j < 0
      rw [he]
      exact h
    · change 0 < (linearBlocks r p rfl w).2 j
      rw [he]
      exact h
  let j : Fin r := ⟨i.val-p,by omega⟩
  have eq : Fin.natAdd p j = i := Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi))
  have he : (linearBlocks r p rfl w).1 j = w i :=
    (linearBlocks_first p r w j).trans (congrArg w eq)
  rw [leftLabel,rightLabel,dif_neg hi,dif_neg hi]
  refine ⟨trivial,?_⟩
  cases t
  · change (linearBlocks r p rfl w).1 j < 0
    rw [he]
    exact h
  · change 0 < (linearBlocks r p rfl w).1 j
    rw [he]
    exact h


end CoordinateLabels

section WeightPull
open ImplicitAtlas.Full.XP.CechOpenBasics
open scoped Classical
variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
    {F : HA.OpenModule R Y} {p : ℕ} (V : AmbientOpens Y p)
    (σ : F.obj (V.set (some none))) (f : C(X,Y)) {D : Opens X}
    (hD : ∀ x, x ∈ D ↔ f x ∈ V.marked)
    (M : ModuleCat.{0} R) (φ : F.Hom (HA.directOpen f (locallyConstantOpen X M)))
    (α : M) (hα : ∀ z : preOpen f (V.set (some none)),
      ((φ.app (op (V.set (some none)))).hom σ).1 z = α)

include hα in
theorem weight_pull (t : Fin (p+1) → FaceLabel p)
    (z : HA.cechPatch (exactCover f V.pair hD).cover (some ∘ t)) :
    (((exactPull f V.pair hD).pull φ p
      (supportedWeight F V.pair.cover _ σ (stairWeight p))) (some ∘ t)).1 z =
    (halfSpaceMatrix p t).det • α := by
  let u := (some ∘ t : Fin (p+1) → OpenLabel p)
  have he : stairWeight p u = (halfSpaceMatrix p t).det := by
    unfold stairWeight
    rw [if_pos (show ∀ k, u k ≠ none from fun k => Option.some_ne_none _)]
    rfl
  rw [exactPull_eval,← he]
  by_cases hw : stairWeight p u = 0
  · rw [supportedWeight_zero F V.pair.cover _ σ (stairWeight p) (some ∘ t) hw,map_zero,hw,zero_smul]
    rfl
  let W := HA.cechPatch V.pair.cover u
  let h := V.core u hw
  rw [supportedWeight,dif_pos h,map_zsmul,coeff_res f φ]
  let z₀ : preOpen f (V.set (some none)) := ⟨z.val,h z.2⟩
  exact congrArg (stairWeight p u • ·) (hα z₀)

theorem half_pull {r : ℕ} (g : C(X,VFC.Rn r)) {A : Opens X}
    (hA : ∀ x, x ∈ A ↔ g x ∈ punctured r)
    (β : modelOrientation R r) (t : Fin (r+1) → FaceLabel r)
    (z : HA.cechPatch (exactCover g (halfSpaceCover r) hA).cover t) :
    (((exactPull g (halfSpaceCover r) hA).pull (locallyConstantPull (modelOrientation R r) g)
      r (halfSpaceCochain R r β)) t).1 z =
    (halfSpaceMatrix r t).det • β := by
  rw [exactPull_eval]
  rfl

end WeightPull


section IndexSupport
open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
    {F G H : HA.OpenModule R Y} {p r n : ℕ} (hn : p+r=n)
    (pair : ∀ U : Opens Y, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    (hpair : ∀ (U W : Opens Y) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    (V : AmbientOpens Y p) (σ : F.obj (V.set (some none)))
    (ha : supportedWeight F V.pair.cover _ σ (stairWeight p) ∈ relCocycles F V.pair p)
    {A' : Opens Y} (W : PairCover Y A') (b : HA.CechCochains G W.cover r)
    (hb : b ∈ relCocycles G W r)
    (f : C(X,Y)) {D A : Opens X}
    (hD : ∀ x, x ∈ D ↔ f x ∈ V.marked) (hA : ∀ x, x ∈ A ↔ f x ∈ A')
    (φ : F.Hom (HA.directOpen f (locallyConstantOpen X (modelHom R n r))))
    (γ : G.Hom (HA.directOpen f (locallyConstantOpen X (modelOrientation R r))))
    (η : H.Hom (HA.directOpen f (locallyConstantOpen X (modelOrientation R n))))
    (hnat : ∀ (U : Opens Y) (u : F.obj U) (v : G.obj U),
      (η.app (op U)).hom (pair U u v) =
        modelPair R n r (preOpen f U) ((φ.app (op U)).hom u) ((γ.app (op U)).hom v))
    (α : modelHom R n r) (hα : ∀ z : preOpen f (V.set (some none)),
      ((φ.app (op (V.set (some none)))).hom σ).1 z = α)
    (g : C(X,VFC.Rn r)) (hg : ∀ x, x ∈ A ↔ g x ∈ punctured r)
    (k : C(X,VFC.Rn n)) (hk : ∀ x, x ∈ D ⊔ A ↔ k x ∈ punctured n)
    (hg' : ∀ x, (linearBlocks r p hn (k x)).1 = g x)
    (hu : ∀ x a, (linearBlocks r p hn (k x)).2 ∈ (halfSpaceCover p).cover.set a →
      f x ∈ V.set (some a))

include hnat hα hg' hu in
theorem index_support
    (hβ : relPull f (A := A) (A' := A') (fun x => (hA x).mp) γ r
        (relClass G A' r W b hb) =
      relPull g (A := A) (A' := punctured r) (fun x => (hg x).mp)
        (locallyConstantPull (modelOrientation R r) g) r (tautologicalClass R r)) :
    relPull f (A := D ⊔ A) (A' := V.marked ⊔ A')
      (fun x h => Or.imp (hD x).mp (hA x).mp h) η n
        (supportClass pair hn hpair V.pair W _ b ha hb) =
      relPull k (A := D ⊔ A) (A' := punctured n) (fun x => (hk x).mp)
        (locallyConstantPull (modelOrientation R n) k) n
        (halfSpaceClass R n (α (standardGenerator R r))) := by
  subst n
  let a := supportedWeight F V.pair.cover _ σ (stairWeight p)
  let P := exactCover f V.pair hD
  let Q := exactCover g (halfSpaceCover r) hg
  let a' := (exactPull f V.pair hD).pull φ p a
  have ha' := (exactPull f V.pair hD).pull_cocycles φ p a ha
  let c := halfSpaceCochain R r (standardGenerator R r)
  let ψ := locallyConstantPull (modelOrientation R r) g
  let c' := (exactPull g (halfSpaceCover r) hg).pull ψ r c
  have hc' := (exactPull g (halfSpaceCover r) hg).pull_cocycles ψ r c
    (halfSpaceCochain_mem R r (standardGenerator R r))
  have hb' := (exactPull f W hA).pull_cocycles γ r b hb
  obtain ⟨J,hJ⟩ := support_linear (modelPair R (p+r) r) (show p+r=p+r from rfl)
    (fun _ _ _ _ _ => rfl) P a' ha' A
  rw [support_pull f V.pair W hD hA φ γ η (modelPair R (p+r) r) pair hnat
    (fun _ _ _ _ _ => rfl) hpair rfl a b ha hb,← hJ _ _ hb']
  unfold tautologicalClass halfSpaceClass at hβ
  rw [pull_on_pair _ _ _ (exactPull f W hA),pull_on_pair _ _ _ (exactPull g (halfSpaceCover r) hg)]
    at hβ
  rw [hβ,hJ _ _ hc']
  let u := fun i => some (leftLabel p r i)
  have hu' : ∀ i, preOpen k ((halfSpaceCover (p+r)).cover.set i) ≤ P.cover.set (u i) :=
    fun i x h => hu x _ (block_labels p r _ i h).1
  have hv' : ∀ i, preOpen k ((halfSpaceCover (p+r)).cover.set i) ≤
      Q.cover.set (rightLabel p r i) := by
    intro i x hx
    change g x ∈ (halfSpaceCover r).cover.set (rightLabel p r i)
    rw [← hg']
    exact (block_labels p r _ i hx).2
  have hm : ∀ i, u i ∈ P.sub ↔ leftLabel p r i ≠ none := by
    intro i
    change some (leftLabel p r i) ≠ some none ↔ _
    simp
  have hq : ∀ i, rightLabel p r i ≠ none → rightLabel p r i ∈ Q.sub := by
    intro i
    cases h : rightLabel p r i with
    | none => exact fun hn => (hn rfl).elim
    | some v => exact fun _ => ⟨v,rfl⟩
  exact combined_split p r P Q k hk u (rightLabel p r) hu' hv' hm hq R a' c' α
    (standardGenerator R r) ha' hc'
    (fun t => weight_pull V σ f hD _ φ α hα (leftLabel p r ∘ t))
    (fun t => half_pull g hg (standardGenerator R r) (rightLabel p r ∘ t))

end IndexSupport

section UniformFamily
open Bundle TopologicalSpace Data
open scoped Manifold ContDiff Topology
variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
  [MemTrivializationAtlas e]
  (d : Trivialization (VFC.Rn n)
    (TotalSpace.proj : TotalSpace (VFC.Rn n) (TangentFibre n B) → B))
  [MemTrivializationAtlas d]

def inFrames (x : B) (he : x ∈ e.baseSet) (hd : x ∈ d.baseSet)
    (φ : vectorOrientation R r (E x) →ₗ[R] vectorOrientation R n (TangentFibre n B x)) :
    modelOrientation R r →ₗ[R] modelOrientation R n :=
  (orientationEquiv R n (d.continuousLinearEquivAt ℝ x hd)).toLinearMap ∘ₗ φ ∘ₗ
    (orientationEquiv R r (e.continuousLinearEquivAt ℝ x he)).symm.toLinearMap

theorem constant_family (U : Opens B) (V : Opens U)
    (he : ∀ z : V, z.val.val ∈ e.baseSet) (hd : ∀ z : V, z.val.val ∈ d.baseSet)
    (x : V)
    (φ : vectorOrientation R r (E x.val.val) →ₗ[R]
      vectorOrientation R n (TangentFibre n B x.val.val)) :
    ∃ σ : homFamilies R n r (E := E) (openIncl U) V, σ.1 x = φ ∧
      ∀ z : V, inFrames R e d z.val.val (he z) (hd z) (σ.1 z) =
        inFrames R e d x.val.val (he x) (hd x) φ := by
  let f := inFrames R e d x.val.val (he x) (hd x) φ
  let β : ∀ z : V, vectorOrientation R r (E z.val.val) →ₗ[R]
      vectorOrientation R n (TangentFibre n B z.val.val) := fun z =>
    (orientationEquiv R n (d.continuousLinearEquivAt ℝ z.val.val (hd z))).symm.toLinearMap ∘ₗ f ∘ₗ
      (orientationEquiv R r (e.continuousLinearEquivAt ℝ z.val.val (he z))).toLinearMap
  have hβ : IsHomFamily R n r (openIncl U) V β := by
    intro e₂ _ d₂ _ z₀ hz hz'
    obtain ⟨c,hc⟩ := transport_local R r e₂ e hz (he z₀)
    obtain ⟨c',hc'⟩ := transport_local R n d d₂ (hd z₀) hz'
    refine ⟨c' ∘ₗ f ∘ₗ c,?_⟩
    have hv : Continuous (fun z : V => z.val.val) := continuous_subtype_val.comp continuous_subtype_val
    filter_upwards [hv.continuousAt.eventually hc,hv.continuousAt.eventually hc'] with z h₁ h₂ h h' w
    have a₁ := h₁ h (he z) w
    have a₂ := h₂ (hd z) h' (β z w)
    refine a₂.trans ?_
    have a₃ : (fibreTransport R n d z.val.val (hd z)).hom (β z w) =
        f ((fibreTransport R r e z.val.val (he z)).hom w) :=
      (orientationEquiv R n (d.continuousLinearEquivAt ℝ z.val.val (hd z))).apply_symm_apply _
    exact (congrArg c' a₃).trans (congrArg (fun y => c' (f y)) a₁)
  refine ⟨⟨β,hβ⟩,?_,?_⟩
  · refine LinearMap.ext fun w => ?_
    let F := orientationEquiv R r (e.continuousLinearEquivAt ℝ _ (he x))
    let G := orientationEquiv R n (d.continuousLinearEquivAt ℝ _ (hd x))
    change G.symm (G (φ (F.symm (F w)))) = φ w
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  intro z
  refine LinearMap.ext fun w => ?_
  let F := orientationEquiv R r (e.continuousLinearEquivAt ℝ _ (he z))
  let G := orientationEquiv R n (d.continuousLinearEquivAt ℝ _ (hd z))
  change G (G.symm (f (F (F.symm w)))) = f w
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end UniformFamily

section AnchorRestriction
open TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas.Full.SA ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000

variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)


variable {p : ℕ} (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
    (V : AmbientOpens U p)
    (σ : homFamilies R n r (E := E) (openIncl U) (V.set (some none)))

omit [T2Space B] [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
theorem hom_empty (W : Opens U) (hW : IsEmpty ↥W) :
    Subsingleton ((homOrientation R n r (E := E) (openIncl U)).obj W) :=
  ⟨fun _ _ => Subtype.ext (funext fun z => (hW.false z).elim)⟩

def anchorClass : RelCechH (homOrientation R n r (E := E) (openIncl U)) V.marked p :=
  relClass _ _ _ V.pair _ (V.cocycle (homOrientation R n r (E := E) (openIncl U)) σ
    (hom_empty R (n := n) (r := r) (E := E) U))

end AnchorRestriction
section EulerTest
variable {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    {ι : Type} (s : VFC.Sec n r E)


variable [T2Space B] [DecidableEq ι] [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
  (relPull_relPull)

section Chart

variable {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z]
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e]

omit [T2Space B] [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
theorem trivial_pull_congr {D : Opens Z}
    (g g' : C(Z, TotalSpace (VFC.Rn r) E)) (h : g = g')
    (hg : ∀ z ∈ D, g z ∈ zeroComplement r)
    (hg' : ∀ z ∈ D, g' z ∈ zeroComplement r)
    (hb : ∀ z, (bundleProj r) (g z) ∈ e.baseSet)
    (hb' : ∀ z, (bundleProj r) (g' z) ∈ e.baseSet) (τ : ThomGroup R r E) :
    relPull g hg (trivializationCoeff R r e (bundleProj r) g hb) r τ =
      relPull g' hg' (trivializationCoeff R r e (bundleProj r) g' hb') r τ := by
  subst g'
  rfl

omit [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
/-- Local normalization of the Euler factor. Along any map into a trivializing
neighbourhood the Euler class is the pullback of the standard half-space class
by the fibre coordinates of the section, with the actual relative supports. -/
theorem eulerOn_trivial {U : Opens B} (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
    {D : Opens Z} (f : C(Z, U))
    (hf : ∀ z ∈ D, f z ∈ compactCompl (zerosCompact s U hU))
    (hb : ∀ z, (f z).val ∈ e.baseSet)
    (χ : C(Z, VFC.Rn r))
    (hχ : ∀ z, χ z = (e ((asBundleSection s).toMap r (f z).val)).2)
    (hp : ∀ z ∈ D, χ z ∈ punctured r)
    {τ : ThomGroup R r E} (hτ : IsThomClass R r τ) :
    relPull f (A := D) (A' := compactCompl (zerosCompact s U hU)) hf
        (trivializationCoeff R r e (openIncl U) f hb) r (eulerOn R s τ U hU) =
      relPull χ (A := D) (A' := punctured r) hp
        (locallyConstantPull (modelOrientation R r) χ) r (tautologicalClass R r) := by
  let V : Opens B := ⟨e.baseSet, e.open_baseSet⟩
  have hV : (V : Set B) ⊆ e.baseSet := Set.Subset.rfl
  let graph : C(Z, ↥V × VFC.Rn r) :=
    ⟨fun z => (⟨(f z).val, hb z⟩, χ z),
      (((openIncl U).comp f).continuous.subtype_mk _).prod_mk χ.continuous⟩
  have hgr : ∀ z ∈ D, graph z ∈ chartPunctured r V := hp
  let t := (asBundleSection s).toMap r
  let g := t.comp ((openIncl U).comp f)
  have hnon : ∀ z ∈ D, (openIncl U).comp f z ∈ (asBundleSection s).nonzeroOpen r :=
    fun z hz hz0 => hf z hz ⟨⟨(f z).val, hz0⟩, Subtype.ext rfl⟩
  have hg : ∀ z ∈ D, g z ∈ zeroComplement r := hnon
  have hg' : ∀ z ∈ D, (trivialChart r e V hV).comp graph z ∈ zeroComplement r :=
    fun z hz => trivialChart_maps r e V hV (graph z) (hgr z hz)
  have heq : g = (trivialChart r e V hV).comp graph := by
    ext1 z
    refine congrArg (TotalSpace.mk (f z).val) ?_
    change s (f z).val = e.symm (f z).val (χ z)
    rw [hχ]
    exact (e.symm_apply_apply_mk (hb z) (s (f z).val)).symm
  let pr : C(↥V × VFC.Rn r, VFC.Rn r) := ⟨Prod.snd, continuous_snd⟩
  have hpr : ∀ y ∈ chartPunctured r V, pr y ∈ punctured r := fun _ h => h
  have ht : ∀ x ∈ (asBundleSection s).nonzeroOpen r, t x ∈ zeroComplement r := fun _ h => h
  have hi : ∀ x ∈ compactCompl (zerosCompact s U hU),
      openIncl U x ∈ (asBundleSection s).nonzeroOpen r :=
    fun z hz hz0 => hz ⟨⟨z.val, hz0⟩, Subtype.ext rfl⟩
  have hr := congrArg
    (relPull graph (A := D) (A' := chartPunctured r V) hgr
      (locallyConstantPull (modelOrientation R r) graph) r) (hτ e V hV)
  rw [relPull_relPull (trivialChart r e V hV) _ _ graph hgr _ hg'
    (trivializationCoeff R r e (bundleProj r) ((trivialChart r e V hV).comp graph) hb)
    (fun _ _ => rfl)] at hr
  rw [relPull_relPull pr hpr _ graph hgr _ hp
    (locallyConstantPull (modelOrientation R r) (pr.comp graph)) (fun _ _ => rfl)] at hr
  have h₁ := relPull_relPull (openIncl U) hi
    (orientationPull R r (E := E) (ContinuousMap.id B) (openIncl U)) f hf
    (trivializationCoeff R r e (openIncl U) f hb) hnon
    (trivializationCoeff R r e (ContinuousMap.id B) ((openIncl U).comp f) hb)
    (fun _ _ => rfl) (eulerSupported R r τ (asBundleSection s))
  have h₂ := relPull_relPull t ht (orientationPull R r (E := E) (bundleProj r) t)
    ((openIncl U).comp f) hnon
    (trivializationCoeff R r e (ContinuousMap.id B) ((openIncl U).comp f) hb) hg
    (trivializationCoeff R r e (bundleProj r) g hb) (fun _ _ => rfl) τ
  exact h₁.trans (h₂.trans ((trivial_pull_congr e g _ heq hg hg' hb hb τ).trans hr))

end Chart

section HomTrivial
variable (R : Type) [CommRing R]
variable {Z : Type} [TopologicalSpace Z] {U : Opens B}
    (f : C(Z, U))
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e]
    (e' : Trivialization (VFC.Rn n)
      (TotalSpace.proj : TotalSpace (VFC.Rn n) (TangentFibre n B) → B))
    [MemTrivializationAtlas e']
    (he : ∀ z, (f z).val ∈ e.baseSet) (he' : ∀ z, (f z).val ∈ e'.baseSet)

/-- Trivialize the Hom local system by conjugation with the orientation isomorphisms. -/
def homCoeff : (homOrientation R n r (E := E) (openIncl U)).Hom
    (HA.directOpen f (locallyConstantOpen Z (modelHom R n r))) where
  app W := ModuleCat.ofHom
    { toFun := fun a => ⟨fun z =>
        (fibreTransport R n e' (f z.1).val (he' z.1)).hom.comp
          ((a.1 ⟨f z.1, z.2⟩).comp
            (Data.orientationEquiv R r (e.continuousLinearEquivAt ℝ _ (he z.1))).symm.toLinearMap), by
        apply (IsLocallyConstant.iff_eventually_eq _).mpr
        intro z₀
        obtain ⟨L, hL⟩ := a.2 e e' ⟨f z₀.1, z₀.2⟩ (he z₀.1) (he' z₀.1)
        have hc : Continuous fun z : preOpen f W.unop => (⟨f z.1, z.2⟩ : W.unop) :=
          (f.continuous.comp continuous_subtype_val).subtype_mk _
        have hval (z : preOpen f W.unop)
            (hz : ∀ w : vectorOrientation R r (E (f z.1).val),
              (fibreTransport R n e' (f z.1).val (he' z.1)).hom (a.1 ⟨f z.1, z.2⟩ w) =
                L ((fibreTransport R r e (f z.1).val (he z.1)).hom w)) :
            (fibreTransport R n e' (f z.1).val (he' z.1)).hom.comp
              ((a.1 ⟨f z.1, z.2⟩).comp
                (Data.orientationEquiv R r (e.continuousLinearEquivAt ℝ _ (he z.1))).symm.toLinearMap) =
              L := by
          apply LinearMap.ext
          intro v
          let T := Data.orientationEquiv R r (e.continuousLinearEquivAt ℝ _ (he z.1))
          exact (hz (T.symm v)).trans (congrArg L (T.apply_symm_apply v))
        filter_upwards [hc.continuousAt.eventually hL] with z hz
        exact (hval z (hz (he z.1) (he' z.1))).trans
          (hval z₀ (hL.self_of_nhds (he z₀.1) (he' z₀.1))).symm⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext z
        apply LinearMap.ext
        intro v
        exact map_add (fibreTransport R n e' (f z.1).val (he' z.1)).hom _ _
      map_smul' := by
        intro d a
        apply Subtype.ext
        funext z
        apply LinearMap.ext
        intro v
        exact map_smul (fibreTransport R n e' (f z.1).val (he' z.1)).hom d _ }
  naturality _ _ _ := rfl


end HomTrivial
end EulerTest

section EulerIndex
open Bundle TopologicalSpace Opposite
open scoped Manifold ContDiff
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 900000
variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]

    {p : ℕ} (hn : p+r=n) (U : Opens B) (hU : ∀ z : ↥(VFC.zeros s), z.val ∈ U)
    (V : AmbientOpens U p)
    (σ : homFamilies R n r (E := E) (openIncl U) (V.set (some none)))

omit [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
theorem anchor_product {τ : ThomGroup R r E} (hτ : IsThomClass R r τ) :
    ∃ c : RelCechH (baseOrientation R n (openIncl U))
      (V.marked ⊔ compactCompl (zerosCompact s U hU)) n,
    IsCupProduct (orientationPairing R n r (E := E) (openIncl U)) hn
      (relPull (ContinuousMap.id U) (A := ⊥) (A' := V.marked) (fun _ h => h.elim)
        (idCoeff _) p (anchorClass R (E := E) U V σ))
      (eulerOn R s τ U hU)
      (relPull (ContinuousMap.id U) (A := compactCompl (zerosCompact s U hU))
        (A' := V.marked ⊔ compactCompl (zerosCompact s U hU)) (fun _ h => Or.inr h)
        (idCoeff _) n c) ∧
    ∀ {Z : Type} [TopologicalSpace Z] (f : C(Z,U)) (D A : Opens Z)
      (hD : ∀ z, z ∈ D ↔ f z ∈ V.marked)
      (hA : ∀ z, z ∈ A ↔ f z ∈ compactCompl (zerosCompact s U hU))
      (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
      [MemTrivializationAtlas e]
      (e' : Trivialization (VFC.Rn n)
        (TotalSpace.proj : TotalSpace (VFC.Rn n) (TangentFibre n B) → B))
      [MemTrivializationAtlas e']
      (he : ∀ z, (f z).val ∈ e.baseSet) (he' : ∀ z, (f z).val ∈ e'.baseSet)
      (α : modelHom R n r)
      (_ : ∀ z : preOpen f (V.set (some none)),
        inFrames R e e' (f z.val).val (he z.val) (he' z.val) (σ.1 ⟨f z.val,z.2⟩) = α)
      (g : C(Z,VFC.Rn r))
      (_ : ∀ z, g z = (e ((asBundleSection s).toMap r (f z).val)).2)
      (_ : ∀ z, z ∈ A ↔ g z ∈ punctured r)
      (k : C(Z,VFC.Rn n)) (hk : ∀ z, z ∈ D ⊔ A ↔ k z ∈ punctured n),
      (∀ z, (linearBlocks r p hn (k z)).1 = g z) →
      (∀ z a, (linearBlocks r p hn (k z)).2 ∈ (halfSpaceCover p).cover.set a →
        f z ∈ V.set (some a)) →
      relPull f (A := D ⊔ A) (A' := V.marked ⊔ compactCompl (zerosCompact s U hU))
        (fun z h => Or.imp (hD z).mp (hA z).mp h)
        (trivializationCoeff R n e' (openIncl U) f he') n c =
      relPull k (A := D ⊔ A) (A' := punctured n) (fun z => (hk z).mp)
        (locallyConstantPull (modelOrientation R n) k) n
        (halfSpaceClass R n (α (standardGenerator R r))) := by
  let F := homOrientation R n r (E := E) (openIncl U)
  let G := orientationAlong R r (E := E) (openIncl U)
  let a := supportedWeight F V.pair.cover _ σ (stairWeight p)
  have ha := V.cocycle F σ (hom_empty R (n := n) (r := r) (E := E) U)
  obtain ⟨W,b,hb,hβ⟩ := Data.exists_relClass (eulerOn R s τ U hU)
  let pair := orientationPairing R n r (E := E) (openIncl U)
  refine ⟨supportClass pair hn (fun _ _ _ _ _ => rfl) V.pair W a b ha hb,?_,?_⟩
  · rw [hβ]
    exact support_forget pair hn (fun _ _ _ _ _ => rfl) V.pair W a b ha hb
  intro Z _ f D A hD hA e _ e' _ he he' α hα g hg hg' k hk hk' hu
  refine index_support hn pair (fun _ _ _ _ _ => rfl) V σ ha W b hb f hD hA
    (homCoeff R f e e' he he') (trivializationCoeff R r e (openIncl U) f he)
    (trivializationCoeff R n e' (openIncl U) f he') ?_ α hα g hg' k hk hk' hu ?_
  · intro W a b
    apply Subtype.ext
    funext z
    let T := Data.orientationEquiv R r (e.continuousLinearEquivAt ℝ _ (he z.1))
    exact congrArg (fibreTransport R n e' (f z.1).val (he' z.1)).hom
      (congrArg (a.1 ⟨f z.1, z.2⟩) (T.symm_apply_apply (b.1 ⟨f z.1,z.2⟩)).symm)
  rw [← hβ]
  exact eulerOn_trivial s e hU f (fun z => (hA z).mp) he g hg (fun z => (hg' z).mp) hτ

end EulerIndex
section StairBox
open ImplicitAtlas (KSet CompactCover)

variable {p k : ℕ}

def stairBox (p : ℕ) (a : ℝ) : Set (VFC.Rn p) := {x | ∀ i, x i ∈ Set.Icc (-a) a}

def stairInterior (p : ℕ) (a : ℝ) : Set (VFC.Rn p) := {x | ∀ i, x i ∈ Set.Ioo (-a) a}

theorem stairBox_compact (p : ℕ) (a : ℝ) : IsCompact (stairBox p a) := by
  let f : (Fin p → ℝ) → VFC.Rn p := (EuclideanSpace.equiv (Fin p) ℝ).symm
  have hf : Continuous f := by
    exact (EuclideanSpace.equiv (Fin p) ℝ).symm.continuous
  have he : stairBox p a = f '' Set.Icc (fun _ => -a) (fun _ => a) := by
    ext x
    exact ⟨fun hx => ⟨fun i => x i, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, rfl⟩,
      by rintro ⟨u, hu, rfl⟩; exact fun i => ⟨hu.1 i, hu.2 i⟩⟩
  rw [he]
  exact isCompact_Icc.image hf

theorem stairInterior_open (p : ℕ) (a : ℝ) : IsOpen (stairInterior p a) := by
  rw [show stairInterior p a = ⋂ i : Fin p,
       (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (-a) a by ext; simp [stairInterior]]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)


end StairBox

section StairOpen
open TopologicalSpace
open ImplicitAtlas.Full.SA
variable {X : Type} [TopologicalSpace X] [T2Space X]
    {p : ℕ} (f : C(VFC.Rn p,X)) (hf : Topology.IsOpenEmbedding f)

include hf in
def stairOpens : OpenLabel p → Opens X
  | none => ⟨(f '' stairBox p (5/2))ᶜ,
      ((stairBox_compact p _).image f.continuous).isClosed.isOpen_compl⟩
  | some none => ⟨f '' stairInterior p (5/2), hf.isOpenMap _ (stairInterior_open p _)⟩
  | some (some (i,true)) => ⟨f '' {x | -1 < x i}, hf.isOpenMap _
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)⟩
  | some (some (i,false)) => ⟨f '' {x | x i < -1}, hf.isOpenMap _
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)⟩


end StairOpen

section ExtGeometry
open TopologicalSpace ImplicitAtlas.Full.SA
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
    [CompactSpace X] {p : ℕ} (i : C(X,B)) (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    (U W D : Opens B) (route : C(W,X))

omit [T2Space X] [CompactSpace X] in
def patchPull (A : Opens X) : Opens B :=
  ⟨Subtype.val '' (preOpen route A : Set W), W.2.isOpenMap_subtype_val _ (preOpen route A).2⟩

omit [T2Space X] [CompactSpace X] in
theorem mem_patchPull (A : Opens X) (x : B) :
    x ∈ patchPull W route A ↔ ∃ h : x ∈ W, route ⟨x,h⟩ ∈ A := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.2,hy⟩
  · rintro ⟨h,h'⟩
    exact ⟨⟨x,h⟩,h',rfl⟩

include hf in
def patchOutside : Opens B :=
  U ⊓ (⟨(closure (D : Set B))ᶜ,isClosed_closure.isOpen_compl⟩ ⊔
    patchPull W route (stairOpens f hf none))

include hf in
def patchDomain : Opens B := D ⊔ patchOutside f hf U W D route

include hf in
def patchSet : OpenLabel p → Opens (patchDomain f hf U W D route)
  | none => preOpen (openIncl _) (patchOutside f hf U W D route)
  | some none => preOpen (openIncl _) (D ⊓ patchPull W route (stairOpens f hf (some none)))
  | some (some a) => preOpen (openIncl _) (patchPull W route (stairOpens f hf (some (some a))))


end ExtGeometry

section Compression
open TopologicalSpace
open scoped Topology

def shrinkReal (x : ℝ) := x / (1 + |x|)

theorem shrinkReal_mono : StrictMono shrinkReal := by
  intro x y h
  unfold shrinkReal
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans h.le)]
    nlinarith
  rcases le_total y 0 with hy|hy
  · rw [abs_of_nonpos hx,abs_of_nonpos hy]
    nlinarith
  rw [abs_of_nonpos hx,abs_of_nonneg hy]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy]

theorem shrinkReal_bound (x : ℝ) : ‖shrinkReal x‖ < 1 := by
  rw [shrinkReal,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1 + |x| by positivity),
    div_lt_one (by positivity)]
  linarith

theorem shrinkReal_open : Topology.IsOpenEmbedding shrinkReal := by
  have hc : Continuous shrinkReal := continuous_id.div (continuous_const.add continuous_id.abs)
    (fun x => ne_of_gt (by positivity))
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc
    shrinkReal_mono.injective ?_
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,b,⟨h₁,h₂⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hx)
  refine Filter.mem_of_superset (Ioo_mem_nhds (shrinkReal_mono h₁) (shrinkReal_mono h₂)) ?_
  intro y hy
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc (h₁.trans h₂).le hc.continuousOn
    (show y ∈ Set.Icc (shrinkReal a) (shrinkReal b) from ⟨hy.1.le,hy.2.le⟩)
  rw [← hz] at hy
  exact ⟨z,hsub ⟨shrinkReal_mono.lt_iff_lt.mp hy.1,shrinkReal_mono.lt_iff_lt.mp hy.2⟩,hz⟩

variable (p : ℕ) (c : ℝ)

def squeeze (x : VFC.Rn p) : VFC.Rn p :=
  (EuclideanSpace.equiv (Fin p) ℝ).symm
    (fun i => c * (shrinkReal (x i) - shrinkReal (-1)))

theorem squeeze_coord (hc : 0 < c) (i : Fin p) (x y : VFC.Rn p) :
    squeeze p c x i < squeeze p c y i ↔ x i < y i := by
  change c * (shrinkReal (x i) - shrinkReal (-1)) < c * (shrinkReal (y i) - shrinkReal (-1)) ↔ _
  have hm : StrictMono (fun z : ℝ => c * (shrinkReal z - shrinkReal (-1))) :=
    fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_right (shrinkReal_mono h) _) hc
  exact hm.lt_iff_lt

theorem squeeze_open (hc : 0 < c) : Topology.IsOpenEmbedding (squeeze p c) := by
  let E := (EuclideanSpace.equiv (Fin p) ℝ).toHomeomorph
  let g := fun _ : Fin p => fun z => c * (shrinkReal z - shrinkReal (-1))
  have hg (i : Fin p) : Topology.IsOpenEmbedding (g i) := by
    let e : ℝ ≃ₜ ℝ := (Homeomorph.addRight (-shrinkReal (-1))).trans
      (Homeomorph.smulOfNeZero c hc.ne')
    exact e.isOpenEmbedding.comp shrinkReal_open
  have ho : IsOpenMap (Pi.map g) :=
    IsOpenMap.piMap (fun i => (hg i).isOpenMap) (by
      change Set.Finite _
      exact Set.toFinite _)
  have hi : Function.Injective (Pi.map g) :=
    fun _ _ h => funext fun i => (hg i).injective (congrFun h i)
  have ht : Continuous (Pi.map g) :=
    continuous_pi fun i => (hg i).continuous.comp (continuous_apply i)
  exact E.symm.isOpenEmbedding.comp
    ((Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ht hi ho).comp E.isOpenEmbedding)

theorem squeeze_small {V : Set (VFC.Rn p)} (h : V ∈ 𝓝 (0 : VFC.Rn p)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, squeeze p c x ∈ V := by
  let E := (EuclideanSpace.equiv (Fin p) ℝ).symm
  have he : E ⁻¹' V ∈ 𝓝 0 := E.continuous.continuousAt (by rw [map_zero];exact h)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε/2,half_pos hε,fun x => hball ?_⟩
  change (fun i => ε/2 * (shrinkReal (x i) - shrinkReal (-1))) ∈ Metric.ball (0 : Fin p → ℝ) ε
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hε]
  intro i
  have hlt := lt_of_le_of_lt (norm_sub_le (shrinkReal (x i)) (shrinkReal (-1)))
    (add_lt_add (shrinkReal_bound (x i)) (shrinkReal_bound (-1)))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (half_pos hε)]
  rw [Real.norm_eq_abs] at hlt
  nlinarith

end Compression

section LabelPreparation
open ImplicitAtlas.Full.HA.PointHomology
theorem vertex_neg (p : ℕ) (j : Fin p) : standardVertices p 0 j = -1 := by
  change EuclideanSpace.proj j (standardVertices p 0) = (-1 : ℝ)
  simp only [standardVertices, Fin.cons_zero, map_neg, map_sum, PiLp.proj_apply,
    EuclideanSpace.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]


variable {p : ℕ}
theorem squeeze_start (c : ℝ) : squeeze p c (standardVertices p 0) = 0 := by
  apply PiLp.ext
  intro i
  change c * (shrinkReal (standardVertices p 0 i) - shrinkReal (-1)) = 0
  rw [vertex_neg,sub_self,mul_zero]
end LabelPreparation

section SqueezeSign
open ImplicitAtlas.Full.HA.PointHomology
theorem squeeze_sign (p : ℕ) (c : ℝ) (hc : 0 < c) (z : VFC.Rn p) (i : Fin p) :
    (0 < squeeze p c z i ↔ -1 < z i) ∧ (squeeze p c z i < 0 ↔ z i < -1) := by
  have a := squeeze_coord p c hc i (standardVertices p 0) z
  have b := squeeze_coord p c hc i z (standardVertices p 0)
  rw [squeeze_start,vertex_neg] at a b
  exact ⟨a,b⟩

end SqueezeSign

section PatchLabels
open TopologicalSpace
open ImplicitAtlas.Full.HA.PointHomology
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
    {p r : ℕ} (i : C(X,B)) (f : C(VFC.Rn p, X))
    (hf : Topology.IsOpenEmbedding f) (U W D : Opens B) (route : C(W,X))
    (hD : closure (D : Set B) ⊆ W)

include hD in
theorem patch_center (z : patchDomain f hf U W D route)
    (hz : z ∈ patchSet f hf U W D route (some none)) :
    z.val ∈ W := hD (subset_closure hz.1)

theorem patch_labels (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn p))
    (c : ℝ) (hc : 0 < c) (hc' : ∀ v, P (i (f v)) = (0,squeeze p c v))
    (hρ : ∀ z : W, P (i (route z)) = (0,(P z.val).2))
    (z : patchDomain f hf U W D route)
    (hz : z ∈ patchSet f hf U W D route (some none)) (a : FaceLabel p)
    (ha : (P z.val).2 ∈ (halfSpaceCover p).cover.set a) :
    z ∈ patchSet f hf U W D route (some a) := by
  rcases a with _|⟨j,t⟩
  · exact hz
  obtain ⟨hw,v,_,hv⟩ := (mem_patchPull W route (stairOpens f hf (some none)) z.val).mp hz.2
  have eq : squeeze p c v = (P z.val).2 := by
    have h := hρ ⟨z.val,hw⟩
    rw [← hv,hc'] at h
    exact congrArg Prod.snd h
  apply (mem_patchPull W route (stairOpens f hf (some (some (j,t)))) z.val).mpr
  refine ⟨hw,?_⟩
  rw [← hv]
  cases t
  · exact ⟨v,(squeeze_sign p c hc v j).2.mp (by rw [eq]; exact ha),rfl⟩
  · exact ⟨v,(squeeze_sign p c hc v j).1.mp (by rw [eq]; exact ha),rfl⟩

end PatchLabels
#print axioms weight_pull
#print axioms half_pull
#print axioms index_support
#print axioms anchor_product
#print axioms patch_center
#print axioms patch_labels
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

