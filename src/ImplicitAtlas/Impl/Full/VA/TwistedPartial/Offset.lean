import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-! Index translation for (4.2.7). Both sides use the original singular
boundary. The change is a relabelling, not a mapping-cone suspension. -/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA.Offset
variable {R : Type} [CommRing R] (d m : ℤ)
  {C D E : ChainComplex (ModuleCat.{0} R) ℕ}

def translate (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    CochainComplex (ModuleCat.{0} R) ℤ where
  X q := K.X (d + q)
  d q r := K.d (d + q) (d + r)
  shape := by
    intro q r h
    apply K.shape
    simp only [ComplexShape.up_Rel] at h ⊢
    omega
  d_comp_d' := fun q r s _ _ => K.d_comp_d _ _ _

def translateMap {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) :
    translate d K ⟶ translate d L where
  f q := f.f (d + q)
  comm' q r _ := f.comm (d + q) (d + r)

theorem sourceEq {q : ℤ} (h : q ≤ m) :
    (chainIndex (d+m)).f (m-q).toNat = d+q := by
  change d+m - ((m-q).toNat : ℤ) = d+q
  omega

theorem targetEq {q : ℤ} (h : q ≤ m) :
    (chainIndex m).f (m-q).toNat = q := by
  change m - ((m-q).toNat : ℤ) = q
  omega

def component (f : C ⟶ D) (q : ℤ) :
    ((HA.regradeFunctor R (d+m)).obj C).X (d+q) ⟶ ((HA.regradeFunctor R m).obj D).X q :=
  if h : q ≤ m then
    (C.extendXIso (chainIndex (d+m)) (sourceEq d m h)).hom ≫
    f.f (m-q).toNat ≫ (D.extendXIso (chainIndex m) (targetEq m h)).inv
  else 0

theorem component_comm (f : C ⟶ D) (q r : ℤ) :
    component d m f q ≫ ((HA.regradeFunctor R m).obj D).d q r =
      ((HA.regradeFunctor R (d+m)).obj C).d (d+q) (d+r) ≫ component d m f r := by
  by_cases h : q ≤ m
  · by_cases k : r ≤ m
    · change component d m f q ≫ (D.extend (chainIndex m)).d q r =
        (C.extend (chainIndex (d+m))).d (d+q) (d+r) ≫ component d m f r
      unfold component
      rw [dif_pos h, dif_pos k, D.extend_d_eq (chainIndex m) (targetEq m h) (targetEq m k),
        C.extend_d_eq (chainIndex (d+m)) (sourceEq d m h) (sourceEq d m k)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.Hom.comm_assoc]
    · exact (HA.regrade_isZero_of_lt R m r D (by omega)).eq_of_tgt _ _
  · exact (HA.regrade_isZero_of_lt R (d+m) (d+q) C (by omega)).eq_of_src _ _

def map (f : C ⟶ D) :
    translate d ((HA.regradeFunctor R (d+m)).obj C) ⟶ (HA.regradeFunctor R m).obj D where
  f := component d m f
  comm' q r _ := component_comm d m f q r

theorem map_precomp (f : C ⟶ D) (g : D ⟶ E) :
    translateMap d ((HA.regradeFunctor R (d+m)).map f) ≫ map d m g =
      map d m (f ≫ g) := by
  apply HomologicalComplex.Hom.ext
  funext q
  change (HomologicalComplex.extendMap f (chainIndex (d+m))).f (d+q) ≫ component d m g q =
    component d m (f ≫ g) q
  by_cases h : q ≤ m
  · unfold component
    rw [dif_pos h, dif_pos h, HomologicalComplex.extendMap_f f (chainIndex (d+m)) (sourceEq d m h)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.comp_f]
  · exact (HA.regrade_isZero_of_lt R m q E (by omega)).eq_of_tgt _ _

end ImplicitAtlas.Full.VA.Offset
end
