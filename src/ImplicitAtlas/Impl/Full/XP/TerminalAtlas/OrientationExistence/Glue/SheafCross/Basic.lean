import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross.Chain
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame.Basic
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExtension

/-!
# Cross product of relief cycles with the normal class (Pardon Def. 4.1.3, A.6, Remark 4.2.2)

`exists_cross_cycle`: on a normal local product chart `X_J^reg ⇢ X_I^reg × E_{J∖I}` a relief
cycle `(a, b)` of the chart `I` and a normal class `ω` give the relief cycle `(a × e, b × e)` of the
chart `J`, whose point values on the zero slice are `chartDecomposition⁻¹(· ⊗ ω)`.

The last section collects consequences for the passage between the charts `I ⊆ J`.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Full.GA.Impl.BoundaryExact
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross

/-! ## Point values of the chart decomposition in terms of chains -/

section Value

variable {R : Type} [CommRing R]

theorem inverseCross_cl (l : RelativeShuffleLeibniz R) {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (w : U × V) (x : U) (v : V) (hw : w = (x, v)) (r p q : ℕ)
    (hr : r = p + q) (hbij : Function.Bijective (pointCross R l x v p q)) (hpq : p + q = r)
    (a : singularChain R U p) (b : singularChain R V q) (ha : RelC R ({x}ᶜ : Set U) p a)
    (hb : RelC R ({v}ᶜ : Set V) q b) :
    (NormalProduct.inverseCross R l w x v hw r p q hr hbij).symm
        (cl R ({x}ᶜ : Set U) p a ⊗ₜ[R] cl R ({v}ᶜ : Set V) q b) =
      cl R ({w}ᶜ : Set (U × V)) r (sh R p q r hpq a b) := by
  subst hw
  subst hr
  exact (pointCross_cl R l x v p q a b ha hb).2

theorem decomposition_value {X U V : Type} [TopologicalSpace X] [TopologicalSpace U]
    [TopologicalSpace V] [T2Space X] [T2Space U] [T2Space V] (hex : PointExcision R)
    (l : RelativeShuffleLeibniz R) (e : PartialHomeomorph X (U × V)) (x : X) (hx : x ∈ e.source)
    (u : U) (v : V) (hw : e x = (u, v)) (r p q K k : ℕ) (hr : r = p + q)
    (hbij : Function.Bijective (pointCross R l u v p q)) (hrK : r = K) (hpk : p = k)
    (α : pointH R u p) (a : singularChain R U k)
    (hα : castPt R u hpk α = cl R ({u}ᶜ : Set U) k a) (ha : RelC R ({u}ᶜ : Set U) k a)
    (b : singularChain R V q) (hb : RelC R ({v}ᶜ : Set V) q b) (hkq : k + q = K)
    (g : C(↥e.target, X)) (hg : ∀ t : ↥e.target, g t = e.symm t.1)
    (c : singularChain R ↥e.target K)
    (hc : RelC R ({⟨e x, e.map_source hx⟩}ᶜ : Set ↥e.target) K c)
    (hcl : cl R ({e x}ᶜ : Set (U × V)) K (push R K (incl e.target) c) =
      cl R ({e x}ᶜ : Set (U × V)) K (sh R k q K hkq a b)) :
    RelC R ({x}ᶜ : Set X) K (push R K g c) ∧
      castPt R x hrK ((pointTransport R hex e x hx r).symm
        ((NormalProduct.inverseCross R l (e x) u v hw r p q hr hbij).symm
          (α ⊗ₜ[R] cl R ({v}ᶜ : Set V) q b))) = cl R ({x}ᶜ : Set X) K (push R K g c) := by
  subst hrK
  subst hpk
  have hα' : α = cl R ({u}ᶜ : Set U) _ a := hα
  have h1 := pointTransport_cl hex e x hx _ g hg c hc
  refine ⟨h1.1, ?_⟩
  show (pointTransport R hex e x hx _).symm _ = _
  rw [LinearEquiv.symm_apply_eq, h1.2.2, hcl, hα']
  exact inverseCross_cl l (e x) u v hw _ _ q hr hbij hkq a b ha hb

theorem compl_preimage_subset_compl_point {Z : Type} [TopologicalSpace Z] (T C : Set Z) (p : Z)
    (hp : p ∈ T) (hpC : p ∈ C) :
    incl T ⁻¹' Cᶜ ⊆ ({(⟨p, hp⟩ : ↥T)}ᶜ : Set ↥T) := by
  intro v hv hvw
  apply hv
  show v.1 ∈ C
  rw [Set.mem_singleton_iff.mp hvw]
  exact hpC

theorem rel_of_subset {Z : Type} [TopologicalSpace Z] (A B : Set Z) (h : A ⊆ B) (k : ℕ)
    (b : singularChain R Z k) (hb : RelC R A k b) : RelC R B k b :=
  rel_mono h hb

/-- A relative cycle of an open subset relative to the complement of a set is a relative cycle
relative to the complement of each of its points. -/
theorem rel_point_of_compl {Z : Type} [TopologicalSpace Z] (T C : Set Z) (p : Z) (hp : p ∈ T)
    (hpC : p ∈ C) (k : ℕ) (b : singularChain R ↥T k) (h : RelC R (incl T ⁻¹' Cᶜ) k b) :
    RelC R ({(⟨p, hp⟩ : ↥T)}ᶜ : Set ↥T) k b :=
  rel_of_subset (incl T ⁻¹' Cᶜ) _ (compl_preimage_subset_compl_point T C p hp hpC) k b h

theorem extraZero_iff_added_eq {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d)
    (I J : Finset ι) (w : A.charts.space J) :
    w ∈ ImplicitAtlas.Full.GA.extraZero A.charts I J ↔ added A.charts I J w = 0 := by
  constructor
  · intro h
    funext a
    exact h ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩ (Finset.mem_sdiff.mp a.property).2
  · intro h a ha
    exact congrFun h ⟨a.val, Finset.mem_sdiff.mpr ⟨a.property, ha⟩⟩

theorem shuffleSet_compl {U V : Type} (K : Set U) (D : Set V) :
    relativeShuffleSet Kᶜ Dᶜ = (K ×ˢ D)ᶜ := by
  ext ⟨x, y⟩
  simp only [relativeShuffleSet, Set.mem_union, Set.mem_prod, Set.mem_univ, Set.mem_compl_iff,
    and_true, true_and, not_and_or]

end Value

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]

/-! ## Compact neighbourhoods and the chain data of relief cycles -/

theorem exists_compact_nhd_in (I : Finset ι) (y : A.Regular I) (V : Set (A.Regular I))
    (hV : IsOpen V) (hy : y ∈ V) :
    ∃ K : Set (A.Regular I), IsCompact K ∧ y ∈ interior K ∧ K ⊆ V := by
  have hV' : IsOpen (Subtype.val '' V : Set (A.charts.space I)) :=
    (A.reg_open I).isOpenMap_subtype_val V hV
  have hyV : y.val ∈ (Subtype.val '' V : Set (A.charts.space I)) := ⟨y, hy, rfl⟩
  have hreg : (Subtype.val '' V : Set (A.charts.space I)) ⊆ A.charts.reg I := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have key : ∃ K : Set (A.charts.space I), IsCompact K ∧ y.val ∈ interior K ∧
      K ⊆ Subtype.val '' V := by
    rcases ImplicitAtlas.Full.GA.Impl.LineRank.projection A I y with
      ⟨m, _, e, hye, _⟩ | ⟨m, _, e, hye, _, _⟩
    · exact compact_nhd_of_chart e hV' hye hyV
    · haveI : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
      exact compact_nhd_of_chart e hV' hye hyV
  obtain ⟨K, hK, hyK, hKV⟩ := key
  refine ⟨Subtype.val ⁻¹' K, ?_, preimage_interior_subset_interior_preimage
    continuous_subtype_val hyK, ?_⟩
  · rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset (by simpa using hKV.trans hreg)]
    exact hK
  · intro z hz
    obtain ⟨z', hz', he⟩ := hKV hz
    rwa [← Subtype.val_injective he]

/-- The chains of a relief cycle of positive dimension. -/
theorem relief_data (I : Finset ι) (K : ImplicitAtlas.KSet (A.Regular I)) (m n : ℕ)
    (hm : m = n+1)
    (bdc : (singularPair R (reliefBdSet A I K)ᶜ).X (m-1)) (ch : (singularPair R K.1ᶜ).X m)
    (hbdc : (singularPair R (reliefBdSet A I K)ᶜ).d (m-1)
      ((ComplexShape.down ℕ).next (m-1)) bdc = 0)
    (hbe : (singularPair R K.1ᶜ).d m (m-1) ch =
      -((pairMap R (reliefBdSet A I K)ᶜ K.1ᶜ (bdSetIncl A I) (fun _ hy => hy)).f (m-1) bdc)) :
    ∃ (a : singularChain R (BoundaryRegular A I) n) (b : singularChain R (A.Regular I) (n+1)),
      RelC R ((Subtype.val : BoundaryRegular A I → A.Regular I) ⁻¹' K.1)ᶜ n a ∧
      bd R n b + push R n ⟨Subtype.val, continuous_subtype_val⟩ a ∈ supp R K.1ᶜ n ∧
      (∀ (y : A.Regular I) (hy : y ∈ K.1) (v : pointH R y m),
        IsClassOf (singularPair R ({y}ᶜ : Set (A.Regular I))) m
          ((pairMap R K.1ᶜ ({y}ᶜ : Set (A.Regular I)) (ContinuousMap.id _)
            (mapsTo_compl_singleton y hy)).f m ch) v →
        RelC R ({y}ᶜ : Set (A.Regular I)) (n+1) b ∧
          castPt R y hm v = cl R ({y}ᶜ : Set (A.Regular I)) (n+1) b) ∧
      (∀ (y : A.Regular I) (hb : y.val ∈ A.charts.bd I) (hy : y ∈ K.1)
        (v : pointH R (⟨y, hb⟩ : BoundaryRegular A I) (m-1)),
        IsClassOf (singularPair R ({⟨y, hb⟩}ᶜ : Set (BoundaryRegular A I))) (m-1)
          ((pairMap R (reliefBdSet A I K)ᶜ ({⟨y, hb⟩}ᶜ : Set (BoundaryRegular A I))
            (bdSetIdent A I) (mapsTo_bd_singleton y hb hy)).f (m-1) bdc) v →
        RelC R ({⟨y, hb⟩}ᶜ : Set (BoundaryRegular A I)) n a ∧
          castPt R (⟨y, hb⟩ : BoundaryRegular A I) (show m - 1 = n by omega) v =
            cl R ({⟨y, hb⟩}ᶜ : Set (BoundaryRegular A I)) n a) := by
  subst hm
  obtain ⟨b, rfl⟩ := pr_surj (R := R) K.1ᶜ (n+1) ch
  obtain ⟨a0, rfl⟩ := pr_surj (R := R) (reliefBdSet A I K)ᶜ n bdc
  have m1 : Set.MapsTo (bdSetIdent A I) (reliefBdSet A I K)ᶜ
      ((Subtype.val : BoundaryRegular A I → A.Regular I) ⁻¹' K.1)ᶜ := fun y hy h => hy h
  have hrel0 : RelC R (reliefBdSet A I K)ᶜ n a0 := hbdc
  have h1 := pm_cl (R := R) (bdSetIdent A I) m1 hrel0
  refine ⟨push R n (bdSetIdent A I) a0, b, h1.1, ?_, ?_, ?_⟩
  · have e2 : push R n ⟨Subtype.val, continuous_subtype_val⟩ (push R n (bdSetIdent A I) a0) =
        push R n (bdSetIncl A I) a0 := by
      rw [← push_comp]
      rfl
    have hbe' : pr R K.1ᶜ n (bd R n b) = -(pr R K.1ᶜ n (push R n (bdSetIncl A I) a0)) :=
      (proj_d R K.1ᶜ n b).symm.trans (hbe.trans (congrArg Neg.neg
        (pairMap_pr (R := R) (reliefBdSet A I K)ᶜ K.1ᶜ (bdSetIncl A I) (fun _ hy => hy) n a0)))
    rw [e2, ← pr_eq_zero, map_add, hbe']
    exact neg_add_cancel _
  · intro y hy v hv
    have e : (pairMap R K.1ᶜ ({y}ᶜ : Set (A.Regular I)) (ContinuousMap.id _)
        (mapsTo_compl_singleton y hy)).f (n+1) (pr R K.1ᶜ (n+1) b) =
        pr R ({y}ᶜ : Set (A.Regular I)) (n+1) b := by
      rw [pairMap_pr, push_id]
    rw [e, isClassOf_pr] at hv
    exact hv
  · intro y hb hy v hv
    have e : (pairMap R (reliefBdSet A I K)ᶜ ({⟨y, hb⟩}ᶜ : Set (BoundaryRegular A I))
        (bdSetIdent A I) (mapsTo_bd_singleton y hb hy)).f n (pr R (reliefBdSet A I K)ᶜ n a0) =
        pr R ({⟨y, hb⟩}ᶜ : Set (BoundaryRegular A I)) n (push R n (bdSetIdent A I) a0) :=
      pairMap_pr _ _ _ _ _ _
    have hv' : IsClassOf (singularPair R ({⟨y, hb⟩}ᶜ : Set (BoundaryRegular A I))) n
        (pr R ({⟨y, hb⟩}ᶜ : Set (BoundaryRegular A I)) n (push R n (bdSetIdent A I) a0)) v :=
      e ▸ hv
    rw [isClassOf_pr] at hv'
    exact hv'

/-- The chain of a relief cycle of dimension zero. -/
theorem relief_data_zero (I : Finset ι) (K : ImplicitAtlas.KSet (A.Regular I)) (m : ℕ)
    (hm : m = 0) (ch : (singularPair R K.1ᶜ).X m) :
    ∃ b : singularChain R (A.Regular I) 0,
      ∀ (y : A.Regular I) (hy : y ∈ K.1) (v : pointH R y m),
        IsClassOf (singularPair R ({y}ᶜ : Set (A.Regular I))) m
          ((pairMap R K.1ᶜ ({y}ᶜ : Set (A.Regular I)) (ContinuousMap.id _)
            (mapsTo_compl_singleton y hy)).f m ch) v →
        RelC R ({y}ᶜ : Set (A.Regular I)) 0 b ∧
          castPt R y hm v = cl R ({y}ᶜ : Set (A.Regular I)) 0 b := by
  subst hm
  obtain ⟨b, rfl⟩ := pr_surj (R := R) K.1ᶜ 0 ch
  refine ⟨b, fun y hy v hv => ?_⟩
  have e : (pairMap R K.1ᶜ ({y}ᶜ : Set (A.Regular I)) (ContinuousMap.id _)
      (mapsTo_compl_singleton y hy)).f 0 (pr R K.1ᶜ 0 b) =
      pr R ({y}ᶜ : Set (A.Regular I)) 0 b := by
    rw [pairMap_pr, push_id]
  rw [e, isClassOf_pr] at hv
  exact hv

/-- A relief cycle from chains `(a, b)`. -/
theorem relief_build (J : Finset ι) (K : ImplicitAtlas.KSet (A.Regular J)) (m n : ℕ)
    (hm : m = n+1) (a : singularChain R (BoundaryRegular A J) n)
    (b : singularChain R (A.Regular J) (n+1))
    (h1 : RelC R ((Subtype.val : BoundaryRegular A J → A.Regular J) ⁻¹' K.1)ᶜ n a)
    (h2 : bd R n b + push R n ⟨Subtype.val, continuous_subtype_val⟩ a ∈ supp R K.1ᶜ n) :
    ∃ (bdc : (singularPair R (reliefBdSet A J K)ᶜ).X (m-1)) (ch : (singularPair R K.1ᶜ).X m),
      (singularPair R (reliefBdSet A J K)ᶜ).d (m-1) ((ComplexShape.down ℕ).next (m-1)) bdc = 0 ∧
      (singularPair R K.1ᶜ).d m (m-1) ch =
        -((pairMap R (reliefBdSet A J K)ᶜ K.1ᶜ (bdSetIncl A J) (fun _ hy => hy)).f (m-1) bdc) ∧
      (∀ (w : A.Regular J) (hw : w ∈ K.1) (v : pointH R w m),
        RelC R ({w}ᶜ : Set (A.Regular J)) (n+1) b →
        castPt R w hm v = cl R ({w}ᶜ : Set (A.Regular J)) (n+1) b →
        IsClassOf (singularPair R ({w}ᶜ : Set (A.Regular J))) m
          ((pairMap R K.1ᶜ ({w}ᶜ : Set (A.Regular J)) (ContinuousMap.id _)
            (mapsTo_compl_singleton w hw)).f m ch) v) ∧
      (∀ (w : A.Regular J) (hb : w.val ∈ A.charts.bd J) (hw : w ∈ K.1)
        (v : pointH R (⟨w, hb⟩ : BoundaryRegular A J) (m-1)),
        RelC R ({⟨w, hb⟩}ᶜ : Set (BoundaryRegular A J)) n a →
        castPt R (⟨w, hb⟩ : BoundaryRegular A J) (show m - 1 = n by omega) v =
          cl R ({⟨w, hb⟩}ᶜ : Set (BoundaryRegular A J)) n a →
        IsClassOf (singularPair R ({⟨w, hb⟩}ᶜ : Set (BoundaryRegular A J))) (m-1)
          ((pairMap R (reliefBdSet A J K)ᶜ ({⟨w, hb⟩}ᶜ : Set (BoundaryRegular A J))
            (bdSetIdent A J) (mapsTo_bd_singleton w hb hw)).f (m-1) bdc) v) := by
  subst hm
  obtain ⟨φ, hφ1, hφ2⟩ : ∃ φ : C(BoundaryRegular A J, ↥(bdSet A J)),
      (bdSetIncl A J).comp φ = ⟨Subtype.val, continuous_subtype_val⟩ ∧
      (bdSetIdent A J).comp φ = ContinuousMap.id _ :=
    ⟨⟨fun w => ⟨w.1, w.2⟩, continuous_subtype_val.subtype_mk _⟩,
      ContinuousMap.ext fun _ => rfl, ContinuousMap.ext fun _ => rfl⟩
  have mφ : Set.MapsTo φ ((Subtype.val : BoundaryRegular A J → A.Regular J) ⁻¹' K.1)ᶜ
      (reliefBdSet A J K)ᶜ := by
    intro w hw h
    apply hw
    have e : (φ w).1 = w.1 := DFunLike.congr_fun hφ1 w
    show w.1 ∈ K.1
    rw [← e]
    exact h
  have h1φ := pm_cl (R := R) φ mφ h1
  refine ⟨pr R (reliefBdSet A J K)ᶜ n (push R n φ a), pr R K.1ᶜ (n+1) b, h1φ.1, ?_, ?_, ?_⟩
  · have h3 : pr R K.1ᶜ n (bd R n b) =
        -(pr R K.1ᶜ n (push R n ⟨Subtype.val, continuous_subtype_val⟩ a)) := by
      rw [eq_neg_iff_add_eq_zero, ← map_add, pr_eq_zero]
      exact h2
    have e1 : push R n (bdSetIncl A J) (push R n φ a) =
        push R n ⟨Subtype.val, continuous_subtype_val⟩ a := by
      rw [← push_comp, hφ1]
    exact (proj_d R K.1ᶜ n b).trans (h3.trans (congrArg Neg.neg
      ((congrArg (pr R K.1ᶜ n) e1.symm).trans
        (pairMap_pr (R := R) (reliefBdSet A J K)ᶜ K.1ᶜ (bdSetIncl A J) (fun _ hy => hy) n
          (push R n φ a)).symm)))
  · intro w hw v hr hv
    have e : (pairMap R K.1ᶜ ({w}ᶜ : Set (A.Regular J)) (ContinuousMap.id _)
        (mapsTo_compl_singleton w hw)).f (n+1) (pr R K.1ᶜ (n+1) b) =
        pr R ({w}ᶜ : Set (A.Regular J)) (n+1) b := by
      rw [pairMap_pr, push_id]
    rw [e, isClassOf_pr]
    exact ⟨hr, hv⟩
  · intro w hb hw v hr hv
    have e : (pairMap R (reliefBdSet A J K)ᶜ ({⟨w, hb⟩}ᶜ : Set (BoundaryRegular A J))
        (bdSetIdent A J) (mapsTo_bd_singleton w hb hw)).f n
          (pr R (reliefBdSet A J K)ᶜ n (push R n φ a)) =
        pr R ({⟨w, hb⟩}ᶜ : Set (BoundaryRegular A J)) n a := by
      rw [pairMap_pr, ← push_comp, hφ2, push_id]
    have H : IsClassOf (singularPair R ({⟨w, hb⟩}ᶜ : Set (BoundaryRegular A J))) n
        (pr R ({⟨w, hb⟩}ᶜ : Set (BoundaryRegular A J)) n a) v :=
      (isClassOf_pr _ _ _ _).mpr ⟨hr, hv⟩
    exact e.symm ▸ H

/-- A relief cycle from a single relative cycle. -/
theorem relief_build_closed (J : Finset ι) (K : ImplicitAtlas.KSet (A.Regular J)) (m : ℕ)
    (b : singularChain R (A.Regular J) m) (hb : RelC R K.1ᶜ m b) :
    ∃ (bdc : (singularPair R (reliefBdSet A J K)ᶜ).X (m-1)) (ch : (singularPair R K.1ᶜ).X m),
      (singularPair R (reliefBdSet A J K)ᶜ).d (m-1) ((ComplexShape.down ℕ).next (m-1)) bdc = 0 ∧
      (singularPair R K.1ᶜ).d m (m-1) ch =
        -((pairMap R (reliefBdSet A J K)ᶜ K.1ᶜ (bdSetIncl A J) (fun _ hy => hy)).f (m-1) bdc) ∧
      (∀ (w : A.Regular J) (hw : w ∈ K.1) (v : pointH R w m),
        RelC R ({w}ᶜ : Set (A.Regular J)) m b → v = cl R ({w}ᶜ : Set (A.Regular J)) m b →
        IsClassOf (singularPair R ({w}ᶜ : Set (A.Regular J))) m
          ((pairMap R K.1ᶜ ({w}ᶜ : Set (A.Regular J)) (ContinuousMap.id _)
            (mapsTo_compl_singleton w hw)).f m ch) v) := by
  refine ⟨0, pr R K.1ᶜ m b, map_zero _, ?_, fun w hw v hr hv => ?_⟩
  · rw [map_zero, neg_zero]
    have h : (singularPair R K.1ᶜ).d m ((ComplexShape.down ℕ).next m) (pr R K.1ᶜ m b) = 0 := hb
    rwa [next_eq] at h
  · have e : (pairMap R K.1ᶜ ({w}ᶜ : Set (A.Regular J)) (ContinuousMap.id _)
        (mapsTo_compl_singleton w hw)).f m (pr R K.1ᶜ m b) =
        pr R ({w}ᶜ : Set (A.Regular J)) m b := by
      rw [pairMap_pr, push_id]
    rw [e, isClassOf_pr]
    exact ⟨hr, hv⟩

/-! ## The cross product of a relief cycle with the normal class -/

theorem exists_cross_cycle (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (y0 : A.Regular I) (z0 : A.Regular J) (c : NormalModel A I J y0 z0)
    (K : ImplicitAtlas.KSet (A.Regular I)) (hK : y0 ∈ interior K.1) :
    ∃ K' : ImplicitAtlas.KSet (A.Regular J), z0 ∈ interior K'.1 ∧
      (∀ w ∈ K'.1, w ∈ c.chart.source ∧ (c.chart w).1 ∈ K.1) ∧
      ∀ (ω : ObsLine A.lab (J \ I) R) (cyc : ReliefCycle A I R K),
        ∃ cyc' : ReliefCycle A J R K',
        ∀ (y : A.Regular I) (w : A.Regular J)
          (p : ImplicitAtlas.Full.GA.Foot A.transitions I J w.val y.val)
          (c' : NormalModel A I J y w),
          c'.chart = c.chart → ∀ (hw : w ∈ K'.1) (hy : y ∈ K.1) (a : chartLine A I y R),
            cyc.Represents y hy a →
              cyc'.Represents w hw
                ((chartDecomposition A R u I J h y w p c').symm (a ⊗ₜ[R] ω)) := by
  classical
  -- the normal simplex around `0`
  have hm : Module.finrank ℝ (E A.lab (J \ I)) = dimE A.lab (J \ I) := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_coe_sort (J \ I) (fun a => A.lab.dim a)
  have htar : (y0, (0 : E A.lab (J \ I))) ∈ c.chart.target := by
    rw [← c.atPoint]
    exact c.chart.map_source c.atSource
  obtain ⟨U, V, hU, hV, hyU, h0V, hUV⟩ := isOpen_prod_iff.mp c.chart.open_target y0 0 htar
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV 0 h0V
  obtain ⟨pb, hpb, hpc⟩ := exists_basis_around hm (0 : E A.lab (J \ I)) ε hε
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ = (2 * ((dimE A.lab (J \ I) + 1 : ℕ) : ℝ))⁻¹ :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Set (E A.lab (J \ I)), D = {x | ∀ i, κ ≤ pb.coord i x} := ⟨_, rfl⟩
  have hD_hull : D ⊆ convexHull ℝ (Set.range pb) := by
    rw [pb.convexHull_eq_nonneg_coord, hD]
    intro x hx i
    exact le_trans hκ0.le (hx i)
  have hDclosed : IsClosed D := by
    rw [hD, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (coord_cont pb i)
  have hDc : IsCompact D :=
    IsCompact.of_isClosed_subset (Set.finite_range pb).isCompact_convexHull hDclosed hD_hull
  have hDV : D ⊆ V :=
    hD_hull.trans ((convexHull_min (by rintro _ ⟨i, rfl⟩; exact hpb i) (convex_ball 0 ε)).trans hεV)
  have hκlt : κ < ((dimE A.lab (J \ I) + 1 : ℕ) : ℝ)⁻¹ := by
    have hpos : (0:ℝ) < ((dimE A.lab (J \ I) + 1 : ℕ) : ℝ) := by positivity
    rw [hκ, ← one_div, ← one_div]
    exact one_div_lt_one_div_of_lt hpos (by linarith)
  have h0D : (0 : E A.lab (J \ I)) ∈ interior D := by
    refine interior_maximal (t := {x | ∀ i, κ < pb.coord i x}) ?_ ?_ ?_
    · rw [hD]
      exact fun x hx i => (hx i).le
    · rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (coord_cont pb i)
    · intro i
      rw [hpc i]
      exact hκlt
  have hsum : ∑ _i : Fin (dimE A.lab (J \ I) + 1), κ ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hκ, mul_inv,
      ← mul_assoc, mul_comm (((dimE A.lab (J \ I) + 1 : ℕ) : ℝ)), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), mul_one]
    norm_num
  obtain ⟨e, he⟩ : ∃ e : singularChain R (E A.lab (J \ I)) (dimE A.lab (J \ I)),
      e = single R (affE pb) 1 := ⟨_, rfl⟩
  have heD : RelC R Dᶜ (dimE A.lab (J \ I)) e := by
    rw [he]
    exact (simplex_gen pb R (fun _ => κ) (fun _ => hκ0) hsum Dᶜ (by rw [hD])).1
  have hgen : RelC R ({0}ᶜ : Set (E A.lab (J \ I))) (dimE A.lab (J \ I)) e ∧
      Function.Bijective (fun r : R => r • cl R ({0}ᶜ : Set (E A.lab (J \ I)))
        (dimE A.lab (J \ I)) e) := by
    rw [he]
    exact simplex_gen_point pb R (0 : E A.lab (J \ I)) (fun i => by rw [hpc i]; positivity)
  -- compact neighbourhoods
  obtain ⟨K1, hK1c, hyK1, hK1⟩ := exists_compact_nhd_in A I y0 (U ∩ interior K.1)
    (hU.inter isOpen_interior) ⟨hyU, hK⟩
  obtain ⟨C, hC⟩ : ∃ C : Set (A.Regular I × E A.lab (J \ I)), C = K1 ×ˢ D := ⟨_, rfl⟩
  have hCc : IsCompact C := by
    rw [hC]
    exact hK1c.prod hDc
  have hCT : C ⊆ c.chart.target := by
    rw [hC]
    exact fun t ht => hUV ⟨(hK1 ht.1).1, hDV ht.2⟩
  have hK1K : K1 ⊆ K.1 := fun t ht => interior_subset (hK1 ht).2
  have hK'c : IsCompact (c.chart.symm '' C) :=
    hCc.image_of_continuousOn (c.chart.continuousOn_symm.mono hCT)
  have hnotK' : ∀ t ∈ c.chart.target, t ∉ C → c.chart.symm t ∉ c.chart.symm '' C := by
    rintro t ht htC ⟨s, hs, hst⟩
    exact htC (c.chart.symm.injOn (hCT hs) ht hst ▸ hs)
  refine ⟨⟨c.chart.symm '' C, hK'c⟩, ?_, ?_, ?_⟩
  · have ho : IsOpen (c.chart.source ∩ c.chart ⁻¹' (interior K1 ×ˢ interior D)) :=
      c.chart.isOpen_inter_preimage (isOpen_interior.prod isOpen_interior)
    refine interior_maximal ?_ ho ⟨c.atSource, by
      rw [Set.mem_preimage, c.atPoint]; exact ⟨hyK1, h0D⟩⟩
    rintro w ⟨hw, hwt⟩
    refine ⟨c.chart w, ?_, c.chart.left_inv hw⟩
    rw [hC]
    exact ⟨interior_subset hwt.1, interior_subset hwt.2⟩
  · rintro w ⟨t, ht, rfl⟩
    refine ⟨c.chart.map_target (hCT ht), ?_⟩
    rw [c.chart.right_inv (hCT ht)]
    rw [hC] at ht
    exact hK1K ht.1
  intro ω cyc
  obtain ⟨ω0, hω0⟩ : ∃ ω0 : ObsLine A.lab (J \ I) R,
      ω0 = cl R ({0}ᶜ : Set (E A.lab (J \ I))) (dimE A.lab (J \ I)) e := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : R, r • ω0 = ω := by
    rw [hω0]
    exact hgen.2.2 ω
  suffices H : ∃ cyc' : ReliefCycle A J R ⟨c.chart.symm '' C, hK'c⟩,
      ∀ (y : A.Regular I) (w : A.Regular J)
        (p : ImplicitAtlas.Full.GA.Foot A.transitions I J w.val y.val)
        (c' : NormalModel A I J y w),
        c'.chart = c.chart → ∀ (hw : w ∈ c.chart.symm '' C) (hy : y ∈ K.1)
          (a : chartLine A I y R), cyc.Represents y hy a →
            cyc'.Represents w hw
              ((chartDecomposition A R u I J h y w p c').symm (a ⊗ₜ[R] ω0)) by
    obtain ⟨cyc', H⟩ := H
    refine ⟨reliefSmul r cyc', fun y w p c' hc hw hy a ha => ?_⟩
    have H' := represents_smul r (H y w p c' hc hw hy a ha)
    have e' : (chartDecomposition A R u I J h y w p c').symm (a ⊗ₜ[R] ω) =
        r • (chartDecomposition A R u I J h y w p c').symm (a ⊗ₜ[R] ω0) := by
      rw [← hr, TensorProduct.tmul_smul, map_smul]
    rw [e']
    exact H'
  have hn : regDim A J = regDim A I + dimE A.lab (J \ I) := regDim_split A I J h y0
  -- the chart maps
  obtain ⟨g, hg⟩ : ∃ g : C(↥c.chart.target, A.Regular J),
      ∀ v : ↥c.chart.target, g v = c.chart.symm v.1 :=
    ⟨⟨fun v => c.chart.symm v.1, c.chart.continuousOn_symm.comp_continuous
      continuous_subtype_val (fun v => v.2)⟩, fun _ => rfl⟩
  have mg : Set.MapsTo g (incl c.chart.target ⁻¹' Cᶜ) (c.chart.symm '' C)ᶜ := by
    intro v hv
    rw [hg]
    exact hnotK' v.1 v.2 hv
  have htC : ∀ w ∈ c.chart.symm '' C, c.chart w ∈ C := by
    rintro w ⟨t, ht, rfl⟩
    rw [c.chart.right_inv (hCT ht)]
    exact ht
  rcases Nat.eq_zero_or_pos (regDim A I) with h0 | hpos
  · -- dimension zero: there is no boundary
    have hnb : ∀ y : A.Regular I, y.val ∉ A.charts.bd I := by
      intro y hy
      have hd := (A.regular_dimension I y.val y.property).2 hy
      unfold regDim at h0
      omega
    obtain ⟨bI, hint⟩ := relief_data_zero A R I K (regDim A I) h0 cyc.chain
    have hq : 0 + dimE A.lab (J \ I) = regDim A J := by omega
    obtain ⟨bP, hbP⟩ : ∃ bP : singularChain R (A.Regular I × E A.lab (J \ I)) (regDim A J),
        bP = sh R 0 (dimE A.lab (J \ I)) (regDim A J) hq bI e := ⟨_, rfl⟩
    have hrP : RelC R Cᶜ (regDim A J) bP := by
      rw [hbP, hC, ← shuffleSet_compl]
      exact rel_sh R u.leibniz _ _ _ _ _ hq bI e (rel_zero _ _) heD
    obtain ⟨bT, hbT, hpt⟩ := excision_lift c.chart.target c.chart.open_target C hCc hCT
      (regDim A J) bP hrP
    have h6 := pm_cl (R := R) g mg hbT
    obtain ⟨bdc, ch, hbdc, hbe, hQ⟩ := relief_build_closed A R J ⟨c.chart.symm '' C, hK'c⟩
      (regDim A J) (push R (regDim A J) g bT) h6.1
    refine ⟨⟨bdc, ch, hbdc, hbe⟩, fun y w p c' hc hw hy a ha => ?_⟩
    obtain ⟨proj', chart', atS', atP', nor', sl', bnd'⟩ := c'
    change chart' = c.chart at hc
    subst hc
    have hyb : y.val ∉ A.charts.bd I := hnb y
    have hwb : w.val ∉ A.charts.bd J := fun hwb => hyb (by
      have := (bnd' w atS').mp hwb
      rwa [atP'] at this)
    unfold ReliefCycle.Represents at ha ⊢
    rw [dif_neg hyb] at ha
    rw [dif_neg hwb]
    have hpoint := hint y hy _ ha
    have htw : c.chart w ∈ C := htC w hw
    have hp := hpt (c.chart w) htw
    have hrT := rel_point_of_compl (R := R) c.chart.target C (c.chart w)
      (c.chart.map_source atS') htw (regDim A J) bT hbT
    have hcl : cl R ({c.chart w}ᶜ : Set (A.Regular I × E A.lab (J \ I))) (regDim A J)
        (push R (regDim A J) (incl c.chart.target) bT) =
        cl R ({c.chart w}ᶜ : Set (A.Regular I × E A.lab (J \ I))) (regDim A J)
          (sh R 0 (dimE A.lab (J \ I)) (regDim A J) hq bI e) := by
      rw [← hbP]
      exact hp.2.2
    have Vd := decomposition_value u.excision u.leibniz c.chart w atS' y
      (0 : E A.lab (J \ I)) atP' (regDim A J) (regDim A I) (dimE A.lab (J \ I)) (regDim A J) 0 hn
      (u.interior I J h y w p ⟨proj', c.chart, atS', atP', nor', sl', bnd'⟩ hyb) rfl h0 _ bI
      hpoint.2 hpoint.1 e hgen.1 hq g hg bT hrT hcl
    rw [chartDecomposition_symm_interior A R u I J h y w p
      ⟨proj', c.chart, atS', atP', nor', sl', bnd'⟩ hyb hwb hn a ω0, eqToHom_cancel, hω0]
    exact hQ w hw _ Vd.1 Vd.2
  · obtain ⟨k, hk⟩ : ∃ k, regDim A I = k+1 := ⟨regDim A I - 1, by omega⟩
    obtain ⟨aI, bI, haI, hbI, hint, hbdry⟩ := relief_data A R I K (regDim A I) k hk cyc.bdChain
      cyc.chain cyc.bd_closed cyc.boundary_eq
    have hJ : regDim A J = k + dimE A.lab (J \ I) + 1 := by omega
    have hq1 : k + 1 + dimE A.lab (J \ I) = k + dimE A.lab (J \ I) + 1 := by omega
    obtain ⟨j, hj⟩ : ∃ j : C(BoundaryRegular A I × E A.lab (J \ I),
        A.Regular I × E A.lab (J \ I)),
        j = ContinuousMap.prodMap ⟨Subtype.val, continuous_subtype_val⟩ (ContinuousMap.id _) :=
      ⟨_, rfl⟩
    have hjv : ∀ v : BoundaryRegular A I × E A.lab (J \ I), j v = (v.1.val, v.2) := by
      intro v
      rw [hj]
      rfl
    obtain ⟨jT, hjT⟩ : ∃ jT : C(↥(j ⁻¹' c.chart.target), ↥c.chart.target),
        ∀ v, (jT v).1 = j v.1 :=
      ⟨⟨fun v => ⟨j v.1, v.2⟩, (j.continuous.comp continuous_subtype_val).subtype_mk _⟩,
        fun _ => rfl⟩
    obtain ⟨aP, haP⟩ : ∃ aP : singularChain R (BoundaryRegular A I × E A.lab (J \ I))
        (k + dimE A.lab (J \ I)),
        aP = sh R k (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I)) rfl aI e := ⟨_, rfl⟩
    obtain ⟨bP, hbP⟩ : ∃ bP : singularChain R (A.Regular I × E A.lab (J \ I))
        (k + dimE A.lab (J \ I) + 1),
        bP = sh R (k+1) (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I) + 1) hq1 bI e := ⟨_, rfl⟩
    have hraP : RelC R (j ⁻¹' C)ᶜ (k + dimE A.lab (J \ I)) aP := by
      have h1 : RelC R ((Subtype.val : BoundaryRegular A I → A.Regular I) ⁻¹' K1)ᶜ k aI :=
        rel_mono (Set.compl_subset_compl.mpr (Set.preimage_mono hK1K)) haI
      have h2 := rel_sh R u.leibniz _ Dᶜ k (dimE A.lab (J \ I)) _ rfl aI e h1 heD
      rw [← haP, shuffleSet_compl] at h2
      refine rel_mono (Set.compl_subset_compl.mpr ?_) h2
      intro v hv
      rw [Set.mem_preimage, hjv, hC] at hv
      exact hv
    have hbcP : bd R (k + dimE A.lab (J \ I)) bP + push R (k + dimE A.lab (J \ I)) j aP ∈
        supp R Cᶜ (k + dimE A.lab (J \ I)) := by
      have h1 := sh_bd_left R u.leibniz K1ᶜ Dᶜ k (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I))
        rfl hq1 bI e heD
      have h2 : push R (k + dimE A.lab (J \ I)) j aP =
          sh R k (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I)) rfl
            (push R k ⟨Subtype.val, continuous_subtype_val⟩ aI) e := by
        rw [haP, hj, push_sh, push_id]
      have h3 : bd R k bI + push R k ⟨Subtype.val, continuous_subtype_val⟩ aI ∈
          supp R K1ᶜ k :=
        supp_mono (Set.compl_subset_compl.mpr hK1K) _ hbI
      have h4 := sh_supp_left R K1ᶜ Dᶜ k (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I)) rfl _ e h3
      rw [map_add, LinearMap.add_apply] at h4
      have h5 := add_mem h1 h4
      rw [shuffleSet_compl, ← hC, ← hbP, ← h2] at h5
      have e5 : ∀ x y z : singularChain R (A.Regular I × E A.lab (J \ I))
          (k + dimE A.lab (J \ I)), x - y + (y + z) = x + z := fun x y z => by abel
      rwa [e5] at h5
    obtain ⟨aT, bT, haT, hcone, hpint, hpbd⟩ := cone_excision j c.chart.target
      c.chart.open_target C hCc hCT jT hjT (k + dimE A.lab (J \ I)) aP bP hraP hbcP
    -- push to the chart `J`
    have hjmem : ∀ v : ↥(j ⁻¹' c.chart.target), (v.1.1.val, v.1.2) ∈ c.chart.target := by
      intro v
      have h1 : j v.1 ∈ c.chart.target := v.2
      rwa [hjv] at h1
    obtain ⟨gd, hgd⟩ : ∃ gd : C(↥(j ⁻¹' c.chart.target), BoundaryRegular A J),
        ∀ v, (gd v).1 = c.chart.symm (v.1.1.val, v.1.2) :=
      ⟨⟨fun v => (c.edgeHomeomorph.symm ⟨v.1, hjmem v⟩).val,
        continuous_subtype_val.comp (c.edgeHomeomorph.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))⟩, fun _ => rfl⟩
    have mgd : Set.MapsTo gd (incl (j ⁻¹' c.chart.target) ⁻¹' (j ⁻¹' C)ᶜ)
        ((Subtype.val : BoundaryRegular A J → A.Regular J) ⁻¹' (c.chart.symm '' C))ᶜ := by
      intro v hv hmem
      have h1 : (gd v).1 ∈ c.chart.symm '' C := hmem
      rw [hgd] at h1
      refine hnotK' _ (hjmem v) (fun h2 => hv ?_) h1
      show j v.1 ∈ C
      rw [hjv]
      exact h2
    have hraW := pm_cl (R := R) gd mgd haT
    have hbW : bd R (k + dimE A.lab (J \ I)) (push R (k + dimE A.lab (J \ I) + 1) g bT) +
        push R (k + dimE A.lab (J \ I)) ⟨Subtype.val, continuous_subtype_val⟩
          (push R (k + dimE A.lab (J \ I)) gd aT) ∈
        supp R (c.chart.symm '' C)ᶜ (k + dimE A.lab (J \ I)) := by
      have ec : (⟨Subtype.val, continuous_subtype_val⟩ :
          C(BoundaryRegular A J, A.Regular J)).comp gd = g.comp jT := by
        refine ContinuousMap.ext fun v => ?_
        show (gd v).1 = g (jT v)
        rw [hgd, hg, hjT, hjv]
      have e1 : push R (k + dimE A.lab (J \ I)) ⟨Subtype.val, continuous_subtype_val⟩
          (push R (k + dimE A.lab (J \ I)) gd aT) =
          push R (k + dimE A.lab (J \ I)) g (push R (k + dimE A.lab (J \ I)) jT aT) := by
        rw [← push_comp, ← push_comp, ec]
      rw [push_bd, e1, ← map_add]
      exact push_supp g mg hcone
    obtain ⟨bdc, ch, hbdc, hbe, hQint, hQbd⟩ := relief_build A R J ⟨c.chart.symm '' C, hK'c⟩
      (regDim A J) (k + dimE A.lab (J \ I)) hJ (push R (k + dimE A.lab (J \ I)) gd aT)
      (push R (k + dimE A.lab (J \ I) + 1) g bT) hraW.1 hbW
    refine ⟨⟨bdc, ch, hbdc, hbe⟩, fun y w p c' hc hw hy a ha => ?_⟩
    obtain ⟨proj', chart', atS', atP', nor', sl', bnd'⟩ := c'
    change chart' = c.chart at hc
    subst hc
    obtain ⟨c', hc'⟩ : ∃ c' : NormalModel A I J y w,
        c' = ⟨proj', c.chart, atS', atP', nor', sl', bnd'⟩ := ⟨_, rfl⟩
    have hc'chart : c'.chart = c.chart := by rw [hc']
    rw [← hc']
    have htw : c.chart w ∈ C := htC w hw
    have htwy : c.chart w = (y, 0) := atP'
    unfold ReliefCycle.Represents at ha ⊢
    by_cases hyb : y.val ∈ A.charts.bd I
    · have hwb : w.val ∈ A.charts.bd J := (bnd' w atS').mpr (by rw [atP']; exact hyb)
      rw [dif_pos hyb] at ha
      rw [dif_pos hwb]
      have hpoint := hbdry y hyb hy _ ha
      have hsrc : w ∈ c'.chart.source := c'.atSource
      have he' : (⟨w, hwb⟩ : BoundaryRegular A J) ∈ (c'.edgeAt hwb).source :=
        (c'.edgeAtSource hwb ⟨w, hwb⟩).mpr hsrc
      have heqv : (((c'.edgeAt hwb) ⟨w, hwb⟩).1.val, ((c'.edgeAt hwb) ⟨w, hwb⟩).2) =
          c.chart w := by
        rw [← hc'chart]
        exact c'.edgeAtEq hwb ⟨w, hwb⟩ he'
      have heq : (c'.edgeAt hwb) ⟨w, hwb⟩ = ((⟨y, hyb⟩ : BoundaryRegular A I), 0) := by
        obtain ⟨h1, h2⟩ := Prod.mk.inj (heqv.trans htwy)
        exact Prod.ext (Subtype.ext h1) h2
      have hn' : regDim A J - 1 = (regDim A I - 1) + dimE A.lab (J \ I) :=
        regDim_split_boundary A I J h y hyb
      have htgt : (c'.edgeAt hwb).target = j ⁻¹' c.chart.target := by
        ext v
        rw [Set.mem_preimage, hjv, ← hc'chart]
        exact c'.edgeAtTarget hwb v
      -- transport the boundary chain to the target of the edge chart
      obtain ⟨gd', hgd'⟩ : ∃ gd' : C(↥(c'.edgeAt hwb).target, ↥(j ⁻¹' c.chart.target)),
          ∀ v, (gd' v).1 = v.1 :=
        ⟨⟨fun v => ⟨v.1, htgt ▸ v.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ => rfl⟩
      obtain ⟨gd'', hgd''⟩ : ∃ gd'' : C(↥(j ⁻¹' c.chart.target), ↥(c'.edgeAt hwb).target),
          ∀ v, (gd'' v).1 = v.1 :=
        ⟨⟨fun v => ⟨v.1, htgt.symm ▸ v.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ => rfl⟩
      have hgsymm : ∀ t : ↥(c'.edgeAt hwb).target,
          (gd.comp gd') t = (c'.edgeAt hwb).symm t.1 := by
        intro t
        have hs : gd (gd' t) ∈ (c'.edgeAt hwb).source := by
          refine (c'.edgeAtSource hwb _).mpr ?_
          rw [hc'chart, hgd, hgd']
          have h1 := hjmem (gd' t)
          rw [hgd'] at h1
          exact c.chart.map_target h1
        have ht : (c'.edgeAt hwb) (gd (gd' t)) = t.1 := by
          have h1 := c'.edgeAtEq hwb _ hs
          have h2 : c'.chart (gd (gd' t)).1 = (t.1.1.val, t.1.2) := by
            rw [hc'chart, hgd, hgd']
            have h3 := hjmem (gd' t)
            rw [hgd'] at h3
            exact c.chart.right_inv h3
          obtain ⟨e1, e2⟩ := Prod.mk.inj (h1.trans h2)
          exact Prod.ext (Subtype.ext e1) e2
        show gd (gd' t) = _
        rw [← ht, (c'.edgeAt hwb).left_inv hs]
      have hxC : j ((c'.edgeAt hwb) ⟨w, hwb⟩) ∈ C := by
        rw [hjv, heqv]
        exact htw
      have hp := hpbd _ hxC
      have haT' := pm_cl (R := R) gd'' (A := incl (j ⁻¹' c.chart.target) ⁻¹' (j ⁻¹' C)ᶜ)
        (B := ({⟨(c'.edgeAt hwb) ⟨w, hwb⟩, (c'.edgeAt hwb).map_source he'⟩}ᶜ :
          Set ↥(c'.edgeAt hwb).target)) (fun v hv hvx => hv (by
          have h1 : v.1 = (c'.edgeAt hwb) ⟨w, hwb⟩ :=
            (hgd'' v).symm.trans (congrArg Subtype.val (Set.mem_singleton_iff.mp hvx))
          show j v.1 ∈ C
          rw [h1]
          exact hxC)) haT
      have eincl : push R (k + dimE A.lab (J \ I)) (incl (c'.edgeAt hwb).target)
          (push R (k + dimE A.lab (J \ I)) gd'' aT) =
          push R (k + dimE A.lab (J \ I)) (incl (j ⁻¹' c.chart.target)) aT := by
        rw [← push_comp]
        have ec : (incl (c'.edgeAt hwb).target).comp gd'' = incl (j ⁻¹' c.chart.target) :=
          ContinuousMap.ext fun v => hgd'' v
        rw [ec]
      have egd : push R (k + dimE A.lab (J \ I)) (gd.comp gd')
          (push R (k + dimE A.lab (J \ I)) gd'' aT) =
          push R (k + dimE A.lab (J \ I)) gd aT := by
        rw [← push_comp]
        have ec : (gd.comp gd').comp gd'' = gd := by
          refine ContinuousMap.ext fun v => ?_
          show gd (gd' (gd'' v)) = gd v
          have h1 : gd' (gd'' v) = v := Subtype.ext ((hgd' _).trans (hgd'' _))
          rw [h1]
        rw [ec]
      have hcl : cl R ({(c'.edgeAt hwb) ⟨w, hwb⟩}ᶜ :
          Set (BoundaryRegular A I × E A.lab (J \ I))) (k + dimE A.lab (J \ I))
          (push R (k + dimE A.lab (J \ I)) (incl (c'.edgeAt hwb).target)
            (push R (k + dimE A.lab (J \ I)) gd'' aT)) =
          cl R ({(c'.edgeAt hwb) ⟨w, hwb⟩}ᶜ : Set (BoundaryRegular A I × E A.lab (J \ I)))
            (k + dimE A.lab (J \ I))
            (sh R k (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I)) rfl aI e) := by
        rw [eincl, ← haP]
        exact hp.2.2
      have Vd := decomposition_value u.excision u.leibniz (c'.edgeAt hwb) ⟨w, hwb⟩ he'
        (⟨y, hyb⟩ : BoundaryRegular A I) (0 : E A.lab (J \ I)) heq (regDim A J - 1)
        (regDim A I - 1) (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I)) k hn'
        (u.boundary I J h y w p c' hyb) (by omega) (by omega) _ aI hpoint.2 hpoint.1 e hgen.1
        rfl (gd.comp gd') hgsymm _ haT'.1 hcl
      rw [egd] at Vd
      rw [chartDecomposition_symm_boundary A R u I J h y w p c' hyb hwb he' heq hn' a ω0,
        eqToHom_cancel, hω0]
      exact hQbd w hwb hw _ Vd.1 Vd.2
    · have hwb : w.val ∉ A.charts.bd J := fun hwb => hyb (by
        have := (bnd' w atS').mp hwb
        rwa [atP'] at this)
      rw [dif_neg hyb] at ha
      rw [dif_neg hwb]
      have hpoint := hint y hy _ ha
      have htj : c.chart w ∉ Set.range j := by
        rintro ⟨x, hx⟩
        rw [hjv, htwy] at hx
        have h1 : x.1.val = y := congrArg Prod.fst hx
        exact hyb (h1 ▸ x.1.2)
      have hp := hpint (c.chart w) htw htj
      have hcl : cl R ({c.chart w}ᶜ : Set (A.Regular I × E A.lab (J \ I)))
          (k + dimE A.lab (J \ I) + 1)
          (push R (k + dimE A.lab (J \ I) + 1) (incl c.chart.target) bT) =
          cl R ({c.chart w}ᶜ : Set (A.Regular I × E A.lab (J \ I)))
            (k + dimE A.lab (J \ I) + 1)
            (sh R (k+1) (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I) + 1) hq1 bI e) := by
        rw [← hbP]
        exact hp.2.2.1
      have Vd := decomposition_value u.excision u.leibniz c.chart w atS' y
        (0 : E A.lab (J \ I)) htwy (regDim A J) (regDim A I) (dimE A.lab (J \ I))
        (k + dimE A.lab (J \ I) + 1) (k+1) hn (u.interior I J h y w p c' hyb) hJ hk _ bI
        hpoint.2 hpoint.1 e hgen.1 hq1 g hg bT hp.2.2.2 hcl
      have Dc := chartDecomposition_symm_interior A R u I J h y w p c' hyb hwb hn a ω0
      subst hc'
      rw [Dc, eqToHom_cancel, hω0]
      exact hQint w hw _ Vd.1 Vd.2

/-! ## Zero sets in the charts `I ⊆ J` -/

/-- A regular zero of the chart `I` whose base point lies in the image of the chart `J` has a
regular zero of the chart `J` above it. -/
theorem exists_zero_above (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (x : X)
    (hy : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x))
    (hx : ∃ w : A.charts.space J, ImplicitAtlas.Full.GA.Foot A.transitions ∅ J w (A.base x)) :
    ∃ w : A.Regular J, ImplicitAtlas.Full.GA.Foot A.transitions I J w.val y.val ∧
      ImplicitAtlas.Full.GA.Foot A.transitions ∅ J w.val (A.base x) := by
  obtain ⟨w', hw'⟩ := hx
  have hxfoot : A.base x ∈ A.charts.foot ∅ J := by
    obtain ⟨h0, hz, hp⟩ := hw'
    rw [← hp]
    exact (A.transitions.psi ∅ J h0 ⟨w', hz⟩).property
  have hyfoot : y.val ∈ A.charts.foot I J :=
    (A.compatible.2.2.2.2.2.1 ∅ I J h y.val (A.base x) hy).mp hxfoot
  obtain ⟨⟨w, hz⟩, hw⟩ := A.transitions.surj I J h ⟨y.val, hyfoot⟩
  have hf : ImplicitAtlas.Full.GA.Foot A.transitions I J w y.val :=
    ⟨h, hz, congrArg Subtype.val hw⟩
  exact ⟨⟨w, (A.lifts I J h w y.val hf y.property).1⟩, hf,
    (A.compatible.2.1 ∅ I J (Finset.empty_subset I) h w (A.base x)).mpr ⟨y.val, hf, hy⟩⟩

/-- On the source of a normal model, zeros of the chart `J` lie on the zero slice. -/
theorem zero_of_chart {I J : Finset ι} (h : I ⊆ J) {y0 : A.Regular I} {z0 : A.Regular J}
    (c : NormalModel A I J y0 z0) (w : A.Regular J) (hw : w ∈ c.chart.source) (x : X)
    (hx : ImplicitAtlas.Full.GA.Foot A.transitions ∅ J w.val (A.base x)) :
    ImplicitAtlas.Full.GA.Foot A.transitions I J w.val (c.chart w).1.val ∧
      ImplicitAtlas.Full.GA.Foot A.transitions ∅ I (c.chart w).1.val (A.base x) ∧
      c.chart w = ((c.chart w).1, 0) := by
  obtain ⟨y, hwy, hyx⟩ :=
    (A.compatible.2.1 ∅ I J (Finset.empty_subset I) h w.val (A.base x)).mp hx
  obtain ⟨h', hz, hp⟩ := hwy
  have hf := c.slice w hw hz
  have hy : (c.chart w).1.val = y := by
    obtain ⟨h'', hz', hp'⟩ := hf
    exact hp'.symm.trans hp
  refine ⟨hf, hy ▸ hyx, Prod.ext rfl ?_⟩
  rw [c.normal w hw]
  exact (extraZero_iff_added_eq A I J w.val).mp hz

/-- Zeros of the chart `I` in the target of a normal model lift to zeros of the chart `J`. -/
theorem zero_lift {I J : Finset ι} (h : I ⊆ J) {y0 : A.Regular I} {z0 : A.Regular J}
    (c : NormalModel A I J y0 z0) (y : A.Regular I)
    (hy : (y, (0 : E A.lab (J \ I))) ∈ c.chart.target) (x : X)
    (hx : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x)) :
    ∃ w : A.Regular J, w ∈ c.chart.source ∧ c.chart w = (y, 0) ∧ w = c.chart.symm (y, 0) ∧
      ImplicitAtlas.Full.GA.Foot A.transitions I J w.val y.val ∧
      ImplicitAtlas.Full.GA.Foot A.transitions ∅ J w.val (A.base x) := by
  have hs := c.chart.map_target hy
  have hc := c.chart.right_inv hy
  have hz : (c.chart.symm (y, 0)).val ∈ ImplicitAtlas.Full.GA.extraZero A.charts I J := by
    refine (extraZero_iff_added_eq A I J _).mpr ?_
    rw [← c.normal _ hs, hc]
  have hf := c.slice _ hs hz
  rw [hc] at hf
  exact ⟨_, hs, hc, rfl, hf,
    (A.compatible.2.1 ∅ I J (Finset.empty_subset I) h _ (A.base x)).mpr ⟨y.val, hf, hx⟩⟩

/-- The chart of a normal model is a normal model at every point of its zero slice. -/
theorem exists_model_at {I J : Finset ι} (h : I ⊆ J) {y0 : A.Regular I} {z0 : A.Regular J}
    (c : NormalModel A I J y0 z0) (y : A.Regular I) (w : A.Regular J) (hw : w ∈ c.chart.source)
    (hc : c.chart w = (y, 0))
    (p : ImplicitAtlas.Full.GA.Foot A.transitions I J w.val y.val) :
    ∃ c' : NormalModel A I J y w, c'.chart = c.chart :=
  ⟨⟨(A.lifts I J h w.val y.val p y.property).2.1, c.chart, hw, hc, c.normal, c.slice,
    c.boundary⟩, rfl⟩

/-- Extension of a regular section of the chart `I` by the normal factor is regular on the
chart `J`, at every point near which it is such an extension. -/
theorem regular_normalExtension_at (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (S : Set (RegularZero A I))
    (t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R)
    (ht : IsRegularSection A I R S t) (T : Set (RegularZero A J))
    (s : ∀ w : T, ObsLine A.lab J R →ₗ[R] chartLine A J w.1.chart R)
    (w0 : T) (z1 : S) (c : NormalModel A I J z1.1.chart w0.1.chart)
    (N : Set (A.Regular J)) (hN : IsOpen N) (hw0 : w0.1.chart ∈ N)
    (hs : ∀ w : T, w.1.chart ∈ N → w.1.chart ∈ c.chart.source →
      ∃ z : S, ∃ (p : ImplicitAtlas.Full.GA.Foot A.transitions I J w.1.chart.val z.1.chart.val)
        (c' : NormalModel A I J z.1.chart w.1.chart), c'.chart = c.chart ∧
          s w = normalExtension A R u I J h z.1.chart w.1.chart p c' (t z)) :
    ∃ K : ImplicitAtlas.KSet (A.Regular J), w0.1.chart ∈ interior K.1 ∧
      ∀ ω : ObsLine A.lab J R, ∃ cyc : ReliefCycle A J R K,
        ∀ (w : T) (hw : w.1.chart ∈ K.1), cyc.Represents w.1.chart hw (s w ω) := by
  obtain ⟨K, hK, hcyc⟩ := ht z1
  obtain ⟨K', hz0, hsrc, hcross⟩ := exists_cross_cycle A R u I J h z1.1.chart w0.1.chart c K hK
  obtain ⟨K'', hK''c, hK''i, hK''⟩ := exists_compact_nhd_in A J w0.1.chart (interior K'.1 ∩ N)
    (isOpen_interior.inter hN) ⟨hz0, hw0⟩
  have hsub : K'' ⊆ K'.1 := fun w hw => interior_subset (hK'' hw).1
  refine ⟨⟨K'', hK''c⟩, hK''i, fun ω => ?_⟩
  have H : ∀ ξ : ObsLine A.lab I R ⊗[R] ObsLine A.lab (J \ I) R,
      ∃ cyc : ReliefCycle A J R K', ∀ (w : T) (z : S)
        (p : ImplicitAtlas.Full.GA.Foot A.transitions I J w.1.chart.val z.1.chart.val)
        (c' : NormalModel A I J z.1.chart w.1.chart), c'.chart = c.chart →
        ∀ (hw : w.1.chart ∈ K'.1), z.1.chart ∈ K.1 →
          cyc.Represents w.1.chart hw
            ((chartDecomposition A R u I J h z.1.chart w.1.chart p c').symm
              (TensorProduct.map (t z) (LinearMap.id :
                ObsLine A.lab (J \ I) R →ₗ[R] ObsLine A.lab (J \ I) R) ξ)) := by
    intro ξ
    induction ξ using TensorProduct.induction_on with
    | zero =>
      refine ⟨reliefZero A J R K', fun w z p c' _ hw _ => ?_⟩
      rw [map_zero, map_zero]
      exact represents_zero _ hw
    | tmul α ω' =>
      obtain ⟨cyc, hc⟩ := hcyc α
      obtain ⟨cyc', hc'⟩ := hcross ω' cyc
      refine ⟨cyc', fun w z p c' hcc hw hz => ?_⟩
      rw [TensorProduct.map_tmul]
      exact hc' z.1.chart w.1.chart p c' hcc hw hz _ (hc z hz)
    | add x y hx hy =>
      obtain ⟨cx, hcx⟩ := hx
      obtain ⟨cy, hcy⟩ := hy
      refine ⟨reliefAdd cx cy, fun w z p c' hcc hw hz => ?_⟩
      rw [map_add, map_add]
      exact represents_add (hcx w z p c' hcc hw hz) (hcy w z p c' hcc hw hz)
  obtain ⟨cyc, hc⟩ := H (obsDecomposition A R u I J h ω)
  refine ⟨reliefRestrict (K := K') (K' := ⟨K'', hK''c⟩) hsub cyc, fun w hw => ?_⟩
  have hw' : w.1.chart ∈ K'.1 := hsub hw
  obtain ⟨z, p, c', hcc, he⟩ := hs w (hK'' hw).2 (hsrc _ hw').1
  have hz : z.1.chart ∈ K.1 := by
    have h1 : c.chart w.1.chart = (z.1.chart, 0) := by
      rw [← hcc]
      exact c'.atPoint
    have h2 := (hsrc _ hw').2
    rwa [h1] at h2
  have H' := hc w z p c' hcc hw' hz
  rw [he]
  exact represents_restrict (K' := ⟨K'', hK''c⟩) hsub hw H'

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross

end
