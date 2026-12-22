import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Natural
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Witness
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Components
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Positions
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Bridge

/-! # The componentwise square of a product and a face map (support for FA02DM)
Pardon §7.1, (7.1.1), (7.1.2), Definition 7.1.4 (iii), (7.1.6): at each factor of the common
coarsening, the product component followed by the face component equals the componentwise face
component of the paired family followed by the product component.  Away from the merged pair and
the inserted vertex all maps are transports; at the merged pair `prod_face_left`/`prod_face_right`
apply; elsewhere the product maps agree after transport. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.ProdFaceDiamond
open CategoryTheory MonoidalCategory ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {u v₁ v₂ : FlowFactors t}

section Cases
variable (W : FModule C P)
variable (c₁ : Coarsens u v₁) (h₁ : c₁.IsProd) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace)
  (p₁ : c₁.ProductPosition h₁) (p₂ : c₂.FacePosition h₂)
  (q₁ : (prodFaceD₁ c₁ h₁ c₂ h₂).FacePosition (prodFaceD₁_isFace c₁ h₁ c₂ h₂))
  (q₂ : (prodFaceD₂ c₁ c₂ h₂).ProductPosition (prodFaceD₂_isProd c₁ h₁ c₂ h₂))
include p₁ p₂ q₁ q₂

/-- The componentwise square at the factor `i`. -/
def HComp (i : Fin v₁.m) : Prop :=
  W.productComponent p₁ i ≫ W.faceComponent q₁ i =
    pairMap (X := fun j : Fin (v₁.m + 1) => W.obj (u.factor (j.cast h₁.1)))
      (Y := fun j : Fin (v₁.m + 1) =>
        W.obj (v₂.factor (j.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1)))
      (fun j => W.faceComponent p₂ (j.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1)) p₁.slot i ≫
      eqToHom (congrArg (fun k => pairFam (fun j : Fin (v₁.m + 1) =>
        W.obj (v₂.factor (j.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1))) k i)
        (Fin.ext (slot₂_val c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂)).symm) ≫
        W.productComponent q₂ i

theorem hcomp_lt (i : Fin v₁.m) (hi : i < p₁.slot) : HComp W c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ i := by
  have hs := slot₂_val c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  have hlt := Fin.lt_def.mp hi
  have hi' : i < q₂.slot := Fin.lt_def.mpr (by rw [hs]; exact hlt)
  have r := slot₁_rel c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  unfold HComp
  rw [prodComp_lt W p₁ hi, prodComp_lt W q₂ hi', pairMap_lt _ hi]
  by_cases hq : i.val = p₂.slot.val
  · have hv₁ : i.val = q₁.slot.val := by
      have := r.1 (by omega)
      omega
    obtain ⟨d₁, hk₁, e₁⟩ := faceComp_at W q₁ hv₁
    obtain ⟨d₂, hk₂, e₂⟩ :=
      faceComp_at W p₂ (i := i.castSucc.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1) hq
    have hk : d₂.k.val = d₁.k.val :=
      hk₂.trans ((k₁_same c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ (by omega)).symm.trans hk₁.symm)
    have key := faceMap_transport W d₂ d₁ (q₂.before i hi').symm (p₁.before i hi).symm hk
    rw [e₁, e₂]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rw [key]
    simp only [← Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  · have hne₂ : i.castSucc.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1 ≠ p₂.slot :=
      fun h => hq (by simpa using congrArg Fin.val h)
    have hne₁ : i ≠ q₁.slot := by
      intro h
      have hv := congrArg Fin.val h
      rcases Nat.lt_or_ge p₁.slot.val p₂.slot.val with hh | hh
      · have := r.2 hh
        omega
      · have := r.1 (by omega)
        omega
    rw [faceComp_off W p₂ hne₂, faceComp_off W q₁ hne₁]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

theorem hcomp_gt (i : Fin v₁.m) (hi : p₁.slot < i) : HComp W c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ i := by
  have hs := slot₂_val c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  have hlt := Fin.lt_def.mp hi
  have hi' : q₂.slot < i := Fin.lt_def.mpr (by rw [hs]; exact hlt)
  have r := slot₁_rel c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  unfold HComp
  rw [prodComp_gt W p₁ hi, prodComp_gt W q₂ hi', pairMap_gt _ hi]
  by_cases hq : i.val + 1 = p₂.slot.val
  · have hv₁ : i.val = q₁.slot.val := by
      have := r.2 (by omega)
      omega
    obtain ⟨d₁, hk₁, e₁⟩ := faceComp_at W q₁ hv₁
    obtain ⟨d₂, hk₂, e₂⟩ :=
      faceComp_at W p₂ (i := i.succ.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1) hq
    have hk : d₂.k.val = d₁.k.val :=
      hk₂.trans ((k₁_same c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ (by omega)).symm.trans hk₁.symm)
    have key := faceMap_transport W d₂ d₁ (q₂.after i hi').symm (p₁.after i hi).symm hk
    rw [e₁, e₂]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rw [key]
    simp only [← Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  · have hne₂ : i.succ.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1 ≠ p₂.slot :=
      fun h => hq (by simpa using congrArg Fin.val h)
    have hne₁ : i ≠ q₁.slot := by
      intro h
      have hv := congrArg Fin.val h
      have := r.2 (by omega)
      omega
    rw [faceComp_off W p₂ hne₂, faceComp_off W q₁ hne₁]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

theorem hcomp_eq (i : Fin v₁.m) (hi : i = p₁.slot) : HComp W c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ i := by
  subst hi
  have hs := slot₂_val c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  have r := slot₁_rel c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  unfold HComp
  obtain ⟨d₃, hk₃, hm₃, e₃, hq₃⟩ := prodComp_at W q₂ (i := p₁.slot) hs.symm
  rw [prodComp_slot W p₁, hq₃, pairMap_eq]
  by_cases hL : p₂.slot.val = p₁.slot.val
  · -- the vertex is inserted into the left merged factor
    have hv₁ : p₁.slot.val = q₁.slot.val := by
      have := r.1 (by omega)
      omega
    obtain ⟨d₁, hk₁, e₁⟩ := faceComp_at W q₁ hv₁
    obtain ⟨d₂, hk₂, e₂⟩ :=
      faceComp_at W p₂ (i := p₁.slot.castSucc.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1) hL.symm
    have hne : p₁.slot.succ.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1 ≠ p₂.slot := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    rw [e₁, e₂, faceComp_off W p₂ hne]
    have k1 : d₁.k.val = d₂.k.val :=
      hk₁.trans ((k₁_same c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ (by omega)).trans hk₂.symm)
    have k2 : p₁.datum.k.val + 1 = d₃.k.val :=
      (cuts_left c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ hL).trans hk₃.symm
    have key := core_left W d₃ d₂ p₁.datum d₁ (p₂.other _ hne).symm k1 k2
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [key]
  · by_cases hR : p₂.slot.val = p₁.slot.val + 1
    · -- the vertex is inserted into the right merged factor
      have hv₁ : p₁.slot.val = q₁.slot.val := by
        have := r.2 (by omega)
        omega
      obtain ⟨d₁, hk₁, e₁⟩ := faceComp_at W q₁ hv₁
      obtain ⟨d₂, hk₂, e₂⟩ :=
        faceComp_at W p₂ (i := p₁.slot.succ.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1) hR.symm
      have hne : p₁.slot.castSucc.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1 ≠ p₂.slot :=
        fun h => by
          have := congrArg Fin.val h
          simp at this
          omega
      rw [e₁, e₂, faceComp_off W p₂ hne]
      obtain ⟨hc1, hc2⟩ := cuts_right c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ hR
      have k1 : p₁.datum.k.val = d₃.k.val := hc1.trans hk₃.symm
      have k2 : d₁.k.val = d₃.k.val + d₂.k.val := by
        rw [hk₁, hk₂, hk₃]
        exact hc2
      have key := core_right W d₃ d₂ p₁.datum d₁ (p₂.other _ hne).symm k1 k2
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [key]
    · -- the vertex lies in another factor
      have hne₃ : p₁.slot.castSucc.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1 ≠ p₂.slot :=
        fun h => by
          have := congrArg Fin.val h
          simp at this
          omega
      have hne₄ : p₁.slot.succ.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1 ≠ p₂.slot :=
        fun h => by
          have := congrArg Fin.val h
          simp at this
          omega
      have hne₁ : p₁.slot ≠ q₁.slot := by
        intro h
        have hv := congrArg Fin.val h
        rcases Nat.lt_or_ge p₁.slot.val p₂.slot.val with hh | hh
        · have := r.2 hh
          omega
        · have := r.1 (by omega)
          omega
      rw [faceComp_off W q₁ hne₁, faceComp_off W p₂ hne₃, faceComp_off W p₂ hne₄]
      have cut : p₁.datum.k.val = d₃.k.val :=
        (cuts_other c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ hL hR).symm.trans hk₃.symm
      have mid : (⟨_, p₁.datum.q⟩ : P.total) = ⟨_, d₃.q⟩ :=
        (mid_eq c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂).trans hm₃.symm
      have key := prodMap_transport W p₁.datum d₃ (q₁.other p₁.slot hne₁).symm
        (p₂.other _ hne₃).symm (p₂.other _ hne₄).symm cut mid
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [key]

theorem hcomp_all (i : Fin v₁.m) : HComp W c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ i := by
  rcases lt_trichotomy i p₁.slot with h | h | h
  · exact hcomp_lt W c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ i h
  · exact hcomp_eq W c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ i h
  · exact hcomp_gt W c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ i h

end Cases

end ImplicitAtlas.Full.FA.ProdFaceDiamond
end
