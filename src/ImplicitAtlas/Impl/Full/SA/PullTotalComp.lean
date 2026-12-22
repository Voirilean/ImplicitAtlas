import ImplicitAtlas.Impl.Full.SA.PullOrientationComp

/-!
# Functoriality of signed pullback on total Čech cochains

Pardon, Remark A.4.1, footnote 42 (p. 119), Definitions A.9.1–4 (pp. 130–131).
We keep the point labels, even for equal open sets, and test collapse on each
simplex separately. The coefficient maps are those of the given pullback data.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.SA.PullDatum

variable {I J L : Type} [LinearOrder I] [LinearOrder J] [LinearOrder L]
    {R : Type} [CommRing R] {A : FaceSystem R I} {B : FaceSystem R J}
    {C : FaceSystem R L} {a : I → J} {b : J → L}

omit [LinearOrder I] in
private theorem transport_component {p : ℕ} {i : ℤ} (x : A.Column p i)
    {S T : Finset I} (e : S = T) (hs : S.card = p + 1) (ht : T.card = p + 1) :
    (eqToHom (congrArg A.obj e)).f i (x ⟨S, hs⟩) = x ⟨T, ht⟩ := by
  subst T
  rfl

/-- An identity datum acts trivially on every column. -/
theorem column_identity (D : PullDatum id A A) (h : D.IsIdentity)
    (p : ℕ) (i : ℤ) (x : A.Column p i) : D.column p i x = x := by
  funext S
  have e : (S.val.image id).card = p + 1 := by rw [Finset.image_id, S.property]
  rw [column_apply, dif_pos e, pullSign_identity, one_smul, h S.val]
  exact transport_component x Finset.image_id e S.property

/-- Successive signed pullbacks agree with pullback by the composite.
A collapsed simplex cannot regain dimension in the next image. -/
theorem column_composite (D : PullDatum a A B) (E : PullDatum b B C)
    (H : PullDatum (b ∘ a) A C) (h : D.IsComposite E H)
    (p : ℕ) (i : ℤ) (x : C.Column p i) :
    D.column p i (E.column p i x) = H.column p i x := by
  funext S
  have e : (S.val.image a).image b = S.val.image (b ∘ a) := Finset.image_image
  by_cases ha : (S.val.image a).card = p + 1
  · rw [D.column_apply, dif_pos ha, E.column_apply, H.column_apply]
    by_cases hb : ((S.val.image a).image b).card = p + 1
    · have hc : (S.val.image (b ∘ a)).card = p + 1 := e ▸ hb
      have inj : Set.InjOn (b ∘ a) (S.val : Set I) :=
        Finset.card_image_iff.mp (hc.trans S.property.symm)
      have coeff := congrArg (fun f : C.obj ((S.val.image a).image b) ⟶ A.obj S.val =>
        f.f i (x ⟨(S.val.image a).image b, hb⟩)) (h S.val)
      simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at coeff
      rw [transport_component x e hb hc] at coeff
      rw [dif_pos hb, dif_pos hc, map_zsmul, coeff, pullSign_composite a b S.val inj, mul_smul]
    · have hc : (S.val.image (b ∘ a)).card ≠ p + 1 := by rw [← e]; exact hb
      rw [dif_neg hb, dif_neg hc, map_zero, smul_zero]
  · have hc : (S.val.image (b ∘ a)).card ≠ p + 1 := by
      intro hc
      have hle : (S.val.image a).card ≤ S.val.card := Finset.card_image_le
      have hle' : ((S.val.image a).image b).card ≤ (S.val.image a).card :=
        Finset.card_image_le
      rw [e, hc] at hle'
      exact ha (le_antisymm (hle.trans_eq S.property) hle')
    rw [D.column_apply, dif_neg ha, H.column_apply, dif_neg hc]

/-- The total complex is a direct sum over the columns. -/
theorem pullback_identity (D : PullDatum id A A) (h : D.IsIdentity) :
    D.pullback = 𝟙 A.total := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  change D.pullbackMap q = LinearMap.id
  apply DirectSum.linearMap_ext
  intro p
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, pullbackMap_lof, D.column_identity h]
  rfl

/-- The total cochain maps compose contravariantly, before taking the limit over covers. -/
theorem pullback_composite (D : PullDatum a A B) (E : PullDatum b B C)
    (H : PullDatum (b ∘ a) A C) (h : D.IsComposite E H) :
    E.pullback ≫ D.pullback = H.pullback := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  change D.pullbackMap q ∘ₗ E.pullbackMap q = H.pullbackMap q
  apply DirectSum.linearMap_ext
  intro p
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    E.pullbackMap_lof, D.pullbackMap_lof, H.pullbackMap_lof, D.column_composite E H h]

end ImplicitAtlas.Full.SA.PullDatum
end
