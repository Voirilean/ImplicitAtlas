import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex.Transport
import ImplicitAtlas.Impl.Full.GA.Restriction.Subset

/-!
Pardon, arXiv:1309.2370v6, Definition 5.1.1 and Lemma 5.2.1: for `S ⊆ T`, the subatlas `A|_S`
and the subatlas `(A|_T)|_{S'}`, where `S'` is the preimage of `S` in `T`, differ only by the
type of their indices.  Here the maps of implicit atlases between them in both directions are
constructed, with the correspondence of supports.
-/
open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

section Cast

variable {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)

/-- `X_I → X_J` for `I = J`. -/
def castSpace {I J : Finset ι} (e : I = J) : C(C.space I, C.space J) := by
  subst e
  exact ContinuousMap.id _

theorem castSpace_castSpace {I J : Finset ι} (e : I = J) (e' : J = I) (x : C.space I) :
    castSpace C e' (castSpace C e x) = x := by
  subst e
  rfl

theorem castSpace_act {I J : Finset ι} (e : I = J) (g : GA.Gamma L I) (x : C.space I) :
    castSpace C e (C.act I g x) =
      C.act J (fun b => g ⟨b.val, e.symm ▸ b.property⟩) (castSpace C e x) := by
  subst e
  rfl

theorem castSpace_coord {I J : Finset ι} (e : I = J) (b : ι) (hb : b ∈ J) (x : C.space I) :
    C.coord J ⟨b, hb⟩ (castSpace C e x) = C.coord I ⟨b, e.symm ▸ hb⟩ x := by
  subst e
  rfl

theorem castSpace_reg {I J : Finset ι} (e : I = J) (x : C.space I) :
    castSpace C e x ∈ C.reg J ↔ x ∈ C.reg I := by
  subst e
  rfl

theorem castSpace_foot (P : GA.Footprints C) {I I' J J' : Finset ι} (eI : I = I') (eJ : J = J')
    (y : C.space J) (x : C.space I) :
    GA.Foot P I' J' (castSpace C eJ y) (castSpace C eI x) ↔ GA.Foot P I J y x := by
  subst eI eJ
  rfl

end Cast

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (S T : Finset ι) (hST : S ⊆ T)

/-- The preimage of `S` in `T`. -/
abbrev sub : Finset ↥(↑T : Set ι) := S.subtype (fun a => a ∈ (↑T : Set ι))

theorem mem_sub (b : ↥(↑T : Set ι)) : b ∈ sub S T ↔ b.1 ∈ S := Finset.mem_subtype

/-- The bijection of the two index types. -/
def idx : ↥(↑(sub S T) : Set ↥(↑T : Set ι)) ≃ ↥(↑S : Set ι) where
  toFun a := ⟨a.1.1, (mem_sub S T a.1).1 a.2⟩
  invFun b := ⟨⟨b.1, hST b.2⟩, (mem_sub S T ⟨b.1, hST b.2⟩).2 b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

include hST in
theorem upEq (I : Finset ↥(↑(sub S T) : Set ↥(↑T : Set ι))) (K : Finset ↥(↑S : Set ι))
    (h : ∀ a, a ∈ I ↔ idx S T hST a ∈ K) :
    GA.upSet (↑T : Set ι) (GA.upSet (↑(sub S T) : Set ↥(↑T : Set ι)) I) =
      GA.upSet (↑S : Set ι) K := by
  ext b
  simp only [GA.mem_upSet]
  constructor
  · rintro ⟨_, hs, hI⟩
    exact ⟨(mem_sub S T _).1 hs, (h _).1 hI⟩
  · rintro ⟨hS, hK⟩
    exact ⟨hST hS, (mem_sub S T ⟨b, hST hS⟩).2 hS, (h ((idx S T hST).symm ⟨b, hS⟩)).2 hK⟩

include hST in
theorem upEq' (K : Finset ↥(↑S : Set ι)) (I : Finset ↥(↑(sub S T) : Set ↥(↑T : Set ι)))
    (h : ∀ a, a ∈ K ↔ (idx S T hST).symm a ∈ I) :
    GA.upSet (↑S : Set ι) K =
      GA.upSet (↑T : Set ι) (GA.upSet (↑(sub S T) : Set ↥(↑T : Set ι)) I) :=
  (upEq S T hST I K (fun a => (h (idx S T hST a)).symm)).symm

variable (hv : GA.RestrictionValid A (↑T : Set ι))
  (hvS : GA.RestrictionValid A (↑S : Set ι))
  (hv' : GA.RestrictionValid (A.restrict (↑T : Set ι) hv)
    (↑(sub S T) : Set ↥(↑T : Set ι)))

/-- `(A|_T)|_{S'}`. -/
abbrev atlasT := (A.restrict (↑T : Set ι) hv).restrict (↑(sub S T) : Set ↥(↑T : Set ι)) hv'

/-- `A|_S`. -/
abbrev atlasS := A.restrict (↑S : Set ι) hvS

/-- The footprint graphs of the two subatlases correspond. -/
theorem foot_iff (I J : Finset ↥(↑(sub S T) : Set ↥(↑T : Set ι)))
    (K M : Finset ↥(↑S : Set ι)) (hI : ∀ a, a ∈ I ↔ idx S T hST a ∈ K)
    (hJ : ∀ a, a ∈ J ↔ idx S T hST a ∈ M) (y : (atlasT A S T hv hv').charts.space J)
    (x : (atlasT A S T hv hv').charts.space I) :
    GA.Foot (atlasS A S hvS).transitions K M
        (castSpace A.charts (upEq S T hST J M hJ) y)
        (castSpace A.charts (upEq S T hST I K hI) x) ↔
      GA.Foot (atlasT A S T hv hv').transitions I J y x :=
  (GA.foot_restrict_iff A.transitions K M _ _).trans
    ((castSpace_foot A.charts A.transitions _ _ y x).trans
      ((GA.foot_restrict_iff (A.transitions.restrict (↑T : Set ι)) I J y x).trans
        (GA.foot_restrict_iff A.transitions _ _ y x)).symm)

/-- `(A|_T)|_{S'} → A|_S`. -/
def fwd : AtlasMap (atlasT A S T hv hv') (atlasS A S hvS) where
  idx := idx S T hST
  gam _ := MulEquiv.refl _
  obs _ := ContinuousLinearEquiv.refl ℝ _
  obs_act _ _ _ := rfl
  dim_eq := rfl
  chart I K h := castSpace A.charts (upEq S T hST I K h)
  chart_act I K h g x := by
    refine (castSpace_act A.charts (upEq S T hST I K h) (GA.gammaUp (GA.gammaUp g)) x).trans ?_
    refine congrArg (fun u => A.charts.act (GA.upSet (↑S : Set ι) K) u
      (castSpace A.charts (upEq S T hST I K h) x)) (funext fun b => ?_)
    obtain ⟨hS, hK⟩ := GA.mem_upSet.1 b.property
    have ha : (idx S T hST).symm ⟨b.val, hS⟩ ∈ I := (h _).2 hK
    exact (gamEq_apply
      ({ idx := memEquiv (idx S T hST) I K h
         gam := fun _ => MulEquiv.refl _
         obs := fun _ => ContinuousLinearEquiv.refl ℝ _
         obs_act := fun _ _ _ => rfl } :
        FinIso (atlasT A S T hv hv').lab I (atlasS A S hvS).lab K) g ⟨_, ha⟩).symm
  chart_coord I K h a x :=
    castSpace_coord A.charts (upEq S T hST I K h) a.val.val _ x
  chart_reg I K h x hx := (castSpace_reg A.charts (upEq S T hST I K h) x).2 hx
  chart_foot I K h J L h' y x hf := (foot_iff A S T hST hv hvS hv' I J K L h h' y x).2 hf

/-- `A|_S → (A|_T)|_{S'}`. -/
def bwd : AtlasMap (atlasS A S hvS) (atlasT A S T hv hv') where
  idx := (idx S T hST).symm
  gam _ := MulEquiv.refl _
  obs _ := ContinuousLinearEquiv.refl ℝ _
  obs_act _ _ _ := rfl
  dim_eq := rfl
  chart K I h := castSpace A.charts (upEq' S T hST K I h)
  chart_act K I h g x := by
    refine (castSpace_act A.charts (upEq' S T hST K I h) (GA.gammaUp g) x).trans ?_
    refine congrArg (fun u => A.charts.act
      (GA.upSet (↑T : Set ι) (GA.upSet (↑(sub S T) : Set ↥(↑T : Set ι)) I)) u
      (castSpace A.charts (upEq' S T hST K I h) x)) (funext fun b => ?_)
    obtain ⟨hT, hb⟩ := GA.mem_upSet.1 b.property
    obtain ⟨hs, hI⟩ := GA.mem_upSet.1 hb
    have ha : idx S T hST ⟨⟨b.val, hT⟩, hs⟩ ∈ K := (h _).2 hI
    exact (gamEq_apply
      ({ idx := memEquiv (idx S T hST).symm K I h
         gam := fun _ => MulEquiv.refl _
         obs := fun _ => ContinuousLinearEquiv.refl ℝ _
         obs_act := fun _ _ _ => rfl } :
        FinIso (atlasS A S hvS).lab K (atlasT A S T hv hv').lab I) g ⟨_, ha⟩).symm
  chart_coord K I h a x :=
    castSpace_coord A.charts (upEq' S T hST K I h) a.val.val _ x
  chart_reg K I h x hx := (castSpace_reg A.charts (upEq' S T hST K I h) x).2 hx
  chart_foot K I h M J h' y x hf := by
    have hI : ∀ a, a ∈ I ↔ idx S T hST a ∈ K := fun a => (h (idx S T hST a)).symm
    have hJ : ∀ a, a ∈ J ↔ idx S T hST a ∈ M := fun a => (h' (idx S T hST a)).symm
    have key := (foot_iff A S T hST hv hvS hv' I J K M hI hJ
      (castSpace A.charts (upEq' S T hST M J h') y)
      (castSpace A.charts (upEq' S T hST K I h) x)).1
    rw [castSpace_castSpace, castSpace_castSpace] at key
    exact key hf

theorem fwd_supp : SuppIff (fwd A S T hST hv hvS hv') := by
  intro I J Z p
  rw [mem_supp, mem_supp, deformTo_vec, deformTo_foot]
  have hE : ∀ a, a ∈ (∅ : Finset ↥(↑(sub S T) : Set ↥(↑T : Set ι))) ↔
      idx S T hST a ∈ (∅ : Finset ↥(↑S : Set ι)) := fun _ => by simp
  have key : ∀ x : X, GA.Foot (atlasS A S hvS).transitions ∅
        ((fwd A S T hST hv hvS hv').intervalEmb J)
        ((fwd A S T hST hv hvS hv').chart J _ ((fwd A S T hST hv hvS hv').mem_intervalEmb J)
          p.val.2.2) ((atlasS A S hvS).base x) ↔
      GA.Foot (atlasT A S T hv hv').transitions ∅ J p.val.2.2
        ((atlasT A S T hv hv').base x) := fun x =>
    foot_iff A S T hST hv hvS hv' ∅ J ∅ _ hE
      ((fwd A S T hST hv hvS hv').mem_intervalEmb J) p.val.2.2
      ((atlasT A S T hv hv').base x)
  refine and_congr ?_ (exists_congr fun x => and_congr_right fun _ => key x)
  exact (obsEq ((fwd A S T hST hv hvS hv').fin _ _
    (fwd A S T hST hv hvS hv').mem_univ)).map_eq_zero_iff

/-- The deformation spaces of the two subatlases are homeomorphic. -/
def fwd_inverse : DeformInverse (fwd A S T hST hv hvS hv') where
  inv I J :=
    deformTo (bwd A S T hST hv hvS hv') ((fwd A S T hST hv hvS hv').intervalEmb I)
      ((fwd A S T hST hv hvS hv').intervalEmb J) I J
      (fun a => (Finset.mem_map_equiv (f := idx S T hST)))
      (fun a => (Finset.mem_map_equiv (f := idx S T hST)))
  left I J p := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
    · funext a
      let ψ := (fwd A S T hST hv hvS hv').fin _ _ (fwd A S T hST hv hvS hv').mem_univ
      let χ := (bwd A S T hST hv hvS hv').fin _ _ (bwd A S T hST hv hvS hv').mem_univ
      exact (obsEq_apply χ (obsEq ψ p.val.1) (ψ.idx a)).trans (obsEq_apply ψ p.val.1 a)
    · exact castSpace_castSpace A.charts _ _ p.val.2.2
  right I J q := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
    · funext a
      let ψ := (fwd A S T hST hv hvS hv').fin _ _ (fwd A S T hST hv hvS hv').mem_univ
      let χ := (bwd A S T hST hv hvS hv').fin _ _ (bwd A S T hST hv hvS hv').mem_univ
      exact (obsEq_apply ψ (obsEq χ q.val.1) (χ.idx a)).trans (obsEq_apply χ q.val.1 a)
    · exact castSpace_castSpace A.charts _ _ q.val.2.2

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
end
