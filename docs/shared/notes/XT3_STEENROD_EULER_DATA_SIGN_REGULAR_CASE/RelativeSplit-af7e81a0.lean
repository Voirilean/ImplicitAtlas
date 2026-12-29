import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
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
#print axioms merge_initial
#print axioms double_initial
#print axioms union_mem
#print axioms union_order
#print axioms union_pull_left
#print axioms union_pull_right
#print axioms open_pull_mem
#print axioms union_refine
#print axioms union_exact
#print axioms supportInitial
#print axioms support_first
#print axioms support_last
#print axioms support_mem
#print axioms support_refine
#print axioms support_exact
#print axioms support_linear
#print axioms pull_on_pair
#print axioms exactPull_eval
#print axioms pull_projection
#print axioms exact_cup
#print axioms support_pull
#print axioms rank_none
#print axioms rank_some
#print axioms rank_det
#print axioms rank_val
#print axioms rank_left
#print axioms rank_right
#print axioms split_det
#print axioms labelCode_injective
#print axioms label_rank_order
#print axioms patch_det
#print axioms ordered_model_pair
#print axioms split_cup
#print axioms support_forget
#print axioms test_marked_iff
#print axioms initial_labels
#print axioms combined_split
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

