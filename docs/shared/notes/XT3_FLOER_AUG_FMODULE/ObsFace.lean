import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActObs.Main

/-! The two face maps on obstruction chains commute (Pardon Defs. 7.1.4 and 7.3.3). -/
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}

open ResolutionPullback.Atlas FaceObs VA
open scoped Classical

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

variable {T X Y V : FlowTriple P} (a : FaceDatum T X) (b : FaceDatum T Y)
  (c : FaceDatum X V) (d : FaceDatum Y V) (h₁ : a.k.val < b.k.val)
  (h₂ : c.k.val = b.k.val - 1) (h₃ : d.k.val = a.k.val)

include h₁ h₂ h₃ in
theorem slotFaces (x : CornerSlot V) :
    (x.ofFace c).ofFace a = (x.ofFace d).ofFace b := by
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofFace_m]
  · have hk : k.val < x.pos.m + 1 := by simpa only [ofFace_m] using k.isLt
    have hk' : k.val < (x.ofFace d).pos.m + 1 := by simpa only [ofFace_m] using hk
    have hl' : l.val < (x.ofFace c).pos.m + 1 := by simpa only [ofFace_m] using l.isLt
    rw [ofFace_shift b _ k ⟨_, hk'⟩ rfl, ofFace_shift d _ ⟨_, hk'⟩ ⟨_, hk⟩ rfl,
        ofFace_shift a _ l ⟨_, hl'⟩ rfl, ofFace_shift c _ ⟨_, hl'⟩ ⟨_, hk⟩ hkl.symm]
    unfold faceShift
    split_ifs <;> omega
  · simp only [ofFace_p]
  · simp only [ofFace_q]

omit [∀ t, Finite (A.index t)] in
theorem cornerIndex_heq {s s' : D.X.Strata T} (e : s = s')
    {x : cornerIndex D A.index T s} {y : cornerIndex D A.index T s'}
    (hx : x.1.1 = y.1.1) (hy : HEq x.2 y.2) : HEq x y := by
  subst s'
  exact heq_of_eq (Sigma.ext (Subtype.ext hx) hy)

theorem added_heq (data : AugmentationData A R) (v : D.X.Strata V)
    {s s' : D.X.Strata T} (e : s = s')
    {r : cornerIndex D A.index V v → cornerIndex D A.index T s}
    {r' : cornerIndex D A.index V v → cornerIndex D A.index T s'}
    [Fintype ↥(Set.range r)] [Fintype ↥(Set.range r')]
    (er : ∀ x, HEq (r x) (r' x))
    {f : vectorMinus R (A.atlas V v).atlas.lab Finset.univ ⟶
      vectorMinus R (A.atlas T s).atlas.lab Finset.univ}
    {g : vectorMinus R (A.atlas V v).atlas.lab Finset.univ ⟶
      vectorMinus R (A.atlas T s').atlas.lab Finset.univ}
    (hf : IsAdded R _ _ (data.seedAt T s) r f)
    (hg : IsAdded R _ _ (data.seedAt T s') r' g) : HEq f g := by
  subst s'
  exact heq_of_eq (ActObs.isAdded_unique_eq R (funext fun x => eq_of_heq (er x)) hf hg)

include h₁ h₂ h₃ in
theorem obsFaceFace (oc : ∀ t, ObsCoherent data t)
    (fa : ObsFaceCoherent data a) (fb : ObsFaceCoherent data b)
    (fc : ObsFaceCoherent data c) (fd : ObsFaceCoherent data d) :
    obsFace fc (oc V) (oc X) ≫ obsFace fa (oc X) (oc T) =
      obsFace fd (oc V) (oc Y) ≫ obsFace fb (oc Y) (oc T) := by
  have eqs := faceStratum_faceStratum D.X a b c d h₁ h₂ h₃
  unfold obsFace
  erw [ActObs.totalMap_reindex_comp, ActObs.totalMap_reindex_comp]
  refine eq_of_heq (ActObs.totalMap_reindex_congr (G := fun T => obsDiag (oc T)) rfl
    _ _ _ _ (fun v => heq_of_eq (eqs v)) _ _ fun _ v _ => ?_)
  have L := IsAdded.comp R (r₂ := faceIdx A.index a (faceStratum D.X c v))
    (data.ident.face_isRestriction a _).1 (face_label data a _) (face_seed data a _)
    (isAdded_face data c v) (isAdded_face data a _)
  have M := IsAdded.comp R (r₂ := faceIdx A.index b (faceStratum D.X d v))
    (data.ident.face_isRestriction b _).1 (face_label data b _) (face_seed data b _)
    (isAdded_face data d v) (isAdded_face data b _)
  refine added_heq data v (eqs v) (fun x => ?_) L M
  refine cornerIndex_heq (A := A) (eqs v) (slotFaces a b c d h₁ h₂ h₃ x.1.1) ?_
  simp only [Function.comp_apply, faceIdx]
  exact (cast_heq _ _).trans ((cast_heq _ _).trans
    ((cast_heq _ _).trans (cast_heq _ _)).symm)

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
