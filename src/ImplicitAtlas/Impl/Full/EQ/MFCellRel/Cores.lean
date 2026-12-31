import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Casts

/-! Pardon, arXiv:1309.2370v6, §7.3: the Koszul bookkeeping of the composition laws.  An identity
between unshifted term maps, with its sign, becomes an identity without sign between the maps
of the doubly shifted complexes. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {R : Type} [CommRing R]

theorem tensorIn_castX_left (C D : HA.ComplexOf R) (m p p' q : ℤ) (hp : p = p')
    (h' : p' + q = m) (h : p + q = m) (x : C.X p) (y : D.X q) :
    HA.tensorIn C D m p' q h' (HA.castX C hp x ⊗ₜ[R] y) =
      HA.tensorIn C D m p q h (x ⊗ₜ[R] y) := by
  subst hp; rfl

theorem tensorIn_castX_right (C D : HA.ComplexOf R) (m p q q' : ℤ) (hq : q = q')
    (h' : p + q' = m) (h : p + q = m) (x : C.X p) (y : D.X q) :
    HA.tensorIn C D m p q' h' (x ⊗ₜ[R] HA.castX D hq y) =
      HA.tensorIn C D m p q h (x ⊗ₜ[R] y) := by
  subst hq; rfl

/-- Face on the left factor of a product. -/
theorem left_core {C1 C1' C2 D D2 D'' : HA.ComplexOf R} (a a' b c1 c1' c2 t t' e e2 ed : ℤ)
    (ha : a' = a + 1) (hc : c1' = c1 + 1) (he : e2 = e) (hD : D2 = D'')
    (h1 : c1 + c2 = -1 + ed) (h2 : t' = a' + b + -1) (h3 : t' + ed = t + e)
    (h4 : a' + c1 = a + c1') (h5 : c1' + c2 = -1 + e2) (h6 : t = a + b + -1)
    (g0 : C1 ⟶ C1') (F : HA.tensorCx C1 C2 ⟶ D) (g' : D ⟶ D'')
    (F' : HA.tensorCx C1' C2 ⟶ D2)
    (hF : HEq (HA.tensorMap g0 (𝟙 C2) ≫ F') (HA.shiftSign R c2 • (F ≫ g'))) :
    HEq (mvP a' b c1 c2 t' ed h1 h2 F ≫ mv t' ed t e h3 g')
      (HA.tensorMap (mv a' c1 a c1' h4 g0) (𝟙 (shiftCx b (shiftCx c2 C2))) ≫
        mvP a b c1' c2 t e2 h5 h6 F') := by
  subst he; subst hD
  have hF' := eq_of_heq hF
  have key : ∀ (m p q : ℤ) (h : p + q = m) (x : C1.X p) (y : C2.X q),
      (F'.f m).hom (HA.tensorIn C1' C2 m p q h ((g0.f p).hom x ⊗ₜ[R] y)) =
        HA.shiftSign R c2 •
          (g'.f m).hom ((F.f m).hom (HA.tensorIn C1 C2 m p q h (x ⊗ₜ[R] y))) := by
    intro m p q h x y
    have H := congrArg (fun φ : HA.tensorCx C1 C2 ⟶ D2 =>
      (φ.f m).hom (HA.tensorIn C1 C2 m p q h (x ⊗ₜ[R] y))) hF'
    exact (congrArg (F'.f m).hom (HA.tensorMapAux_in g0 (𝟙 C2) m p q h x y)).symm.trans H
  refine heq_of_eq (HomologicalComplex.Hom.ext (funext fun n => ModuleCat.hom_ext
    (DirectSum.linearMap_ext R fun ⟨⟨i, j⟩, h⟩ => TensorProduct.ext' fun x y => ?_)))
  change ((mv t' ed t e2 h3 g').f n).hom (((mvP a' b c1 c2 t' ed h1 h2 F).f n).hom
      (HA.tensorIn (shiftCx a' (shiftCx c1 C1)) (shiftCx b (shiftCx c2 C2)) n i j h
        (x ⊗ₜ[R] y))) =
    ((mvP a b c1' c2 t e2 h5 h6 F').f n).hom
      (((HA.tensorMap (mv a' c1 a c1' h4 g0) (𝟙 (shiftCx b (shiftCx c2 C2)))).f n).hom
        (HA.tensorIn (shiftCx a' (shiftCx c1 C1)) (shiftCx b (shiftCx c2 C2)) n i j h
          (x ⊗ₜ[R] y)))
  have ex : ((HA.tensorMap (mv a' c1 a c1' h4 g0) (𝟙 (shiftCx b (shiftCx c2 C2)))).f n).hom
      (HA.tensorIn (shiftCx a' (shiftCx c1 C1)) (shiftCx b (shiftCx c2 C2)) n i j h
        (x ⊗ₜ[R] y)) =
      HA.tensorIn (shiftCx a (shiftCx c1' C1')) (shiftCx b (shiftCx c2 C2)) n i j h
        (((mv a' c1 a c1' h4 g0).f i).hom x ⊗ₜ[R] y) :=
    HA.tensorMapAux_in (mv a' c1 a c1' h4 g0) (𝟙 (shiftCx b (shiftCx c2 C2))) n i j h x y
  rw [ex, mv_in a' c1 a c1' h4 g0 i x]
  rw [mvP_in a' b c1 c2 t' ed h1 h2 F n i j ((i - a' - c1) + (j - b - c2)) h rfl x y]
  rw [mvP_in a b c1' c2 t e2 h5 h6 F' n i j ((i - a' - c1) + (j - b - c2)) h (by omega) _ y]
  rw [mv_in t' ed t e2 h3 g' n]
  rw [tensorIn_castX_left C1' C2 _ (i - a' - c1) _ _ _ _ rfl]
  rw [key]
  erw [map_smul (g'.f _).hom, map_smul, map_smul, smul_smul, castX_hom, castX_castX,
    GA.shiftSign_mul]
  refine congr_arg₂ (· • ·) (shiftSign_congr ?_) rfl
  subst ha hc
  ring

/-- Face on the right factor of a product. -/
theorem right_core {C1 C2 C2' D D2 D'' : HA.ComplexOf R} (a b b' c1 c2 c2' t t' e e2 ed s0 : ℤ)
    (hb : b' = b + 1) (hc : c2' = c2 + 1) (hs : s0 = -a) (he : e2 = e) (hD : D2 = D'')
    (h1 : c1 + c2 = -1 + ed) (h2 : t' = a + b' + -1) (h3 : t' + ed = t + e)
    (h4 : b' + c2 = b + c2') (h5 : c1 + c2' = -1 + e2) (h6 : t = a + b + -1)
    (g0 : C2 ⟶ C2') (F : HA.tensorCx C1 C2 ⟶ D) (g' : D ⟶ D'')
    (F' : HA.tensorCx C1 C2' ⟶ D2)
    (hF : HEq (HA.tensorMap (𝟙 C1) g0 ≫ F') (HA.shiftSign R s0 • (F ≫ g'))) :
    HEq (mvP a b' c1 c2 t' ed h1 h2 F ≫ mv t' ed t e h3 g')
      (HA.tensorMap (𝟙 (shiftCx a (shiftCx c1 C1))) (mv b' c2 b c2' h4 g0) ≫
        mvP a b c1 c2' t e2 h5 h6 F') := by
  subst he; subst hD
  have hF' := eq_of_heq hF
  have key : ∀ (m p q : ℤ) (h : p + q = m) (x : C1.X p) (y : C2.X q),
      (F'.f m).hom (HA.tensorIn C1 C2' m p q h (x ⊗ₜ[R] (g0.f q).hom y)) =
        HA.shiftSign R s0 •
          (g'.f m).hom ((F.f m).hom (HA.tensorIn C1 C2 m p q h (x ⊗ₜ[R] y))) := by
    intro m p q h x y
    have H := congrArg (fun φ : HA.tensorCx C1 C2 ⟶ D2 =>
      (φ.f m).hom (HA.tensorIn C1 C2 m p q h (x ⊗ₜ[R] y))) hF'
    exact (congrArg (F'.f m).hom (HA.tensorMapAux_in (𝟙 C1) g0 m p q h x y)).symm.trans H
  refine heq_of_eq (HomologicalComplex.Hom.ext (funext fun n => ModuleCat.hom_ext
    (DirectSum.linearMap_ext R fun ⟨⟨i, j⟩, h⟩ => TensorProduct.ext' fun x y => ?_)))
  change ((mv t' ed t e2 h3 g').f n).hom (((mvP a b' c1 c2 t' ed h1 h2 F).f n).hom
      (HA.tensorIn (shiftCx a (shiftCx c1 C1)) (shiftCx b' (shiftCx c2 C2)) n i j h
        (x ⊗ₜ[R] y))) =
    ((mvP a b c1 c2' t e2 h5 h6 F').f n).hom
      (((HA.tensorMap (𝟙 (shiftCx a (shiftCx c1 C1))) (mv b' c2 b c2' h4 g0)).f n).hom
        (HA.tensorIn (shiftCx a (shiftCx c1 C1)) (shiftCx b' (shiftCx c2 C2)) n i j h
          (x ⊗ₜ[R] y)))
  have ex : ((HA.tensorMap (𝟙 (shiftCx a (shiftCx c1 C1))) (mv b' c2 b c2' h4 g0)).f n).hom
      (HA.tensorIn (shiftCx a (shiftCx c1 C1)) (shiftCx b' (shiftCx c2 C2)) n i j h
        (x ⊗ₜ[R] y)) =
      HA.tensorIn (shiftCx a (shiftCx c1 C1)) (shiftCx b (shiftCx c2' C2')) n i j h
        (x ⊗ₜ[R] ((mv b' c2 b c2' h4 g0).f j).hom y) :=
    HA.tensorMapAux_in (𝟙 (shiftCx a (shiftCx c1 C1))) (mv b' c2 b c2' h4 g0) n i j h x y
  rw [ex, mv_in b' c2 b c2' h4 g0 j y]
  rw [mvP_in a b' c1 c2 t' ed h1 h2 F n i j ((i - a - c1) + (j - b' - c2)) h rfl x y]
  rw [mvP_in a b c1 c2' t e2 h5 h6 F' n i j ((i - a - c1) + (j - b' - c2)) h (by omega) x _]
  rw [mv_in t' ed t e2 h3 g' n]
  rw [tensorIn_castX_right C1 C2' _ _ (j - b' - c2) _ _ _ rfl]
  rw [key]
  erw [map_smul (g'.f _).hom, map_smul, map_smul, smul_smul, castX_hom, castX_castX,
    GA.shiftSign_mul]
  refine congr_arg₂ (· • ·) (shiftSign_congr ?_) rfl
  subst hb hc hs
  ring

/-- Associativity of three product steps. -/
theorem assoc_core {C1 C2 C3 D1 D2 D3 D4 : HA.ComplexOf R}
    (a b c c1 c2 c3 t1 t3 t e1 e2 e3 e4 : ℤ) (he : e4 = e2) (hD : D4 = D2)
    (h11 : c1 + c2 = -1 + e1) (h12 : t1 = a + b + -1) (h21 : e1 + c3 = -1 + e2)
    (h22 : t = t1 + c + -1) (h31 : c2 + c3 = -1 + e3) (h32 : t3 = b + c + -1)
    (h41 : c1 + e3 = -1 + e4) (h42 : t = a + t3 + -1)
    (F1 : HA.tensorCx C1 C2 ⟶ D1) (F2 : HA.tensorCx D1 C3 ⟶ D2)
    (F3 : HA.tensorCx C2 C3 ⟶ D3) (F4 : HA.tensorCx C1 D3 ⟶ D4)
    (hF : HEq (HA.tensorMap F1 (𝟙 C3) ≫ F2)
      (HA.shiftSign R (c3 - a) •
        ((assocIso C1 C2 C3).hom ≫ HA.tensorMap (𝟙 C1) F3 ≫ F4))) :
    HEq ((assocIso (shiftCx a (shiftCx c1 C1)) (shiftCx b (shiftCx c2 C2))
          (shiftCx c (shiftCx c3 C3))).inv ≫
        HA.tensorMap (mvP a b c1 c2 t1 e1 h11 h12 F1) (𝟙 (shiftCx c (shiftCx c3 C3))) ≫
          mvP t1 c e1 c3 t e2 h21 h22 F2)
      (HA.tensorMap (𝟙 (shiftCx a (shiftCx c1 C1))) (mvP b c c2 c3 t3 e3 h31 h32 F3) ≫
        mvP a t3 c1 e3 t e4 h41 h42 F4) := by
  subst he; subst hD
  have hF' := eq_of_heq hF
  have keyF : ∀ (m p q r : ℤ) (h : p + q + r = m) (x : C1.X p) (y : C2.X q) (z : C3.X r),
      (F2.f m).hom (HA.tensorIn D1 C3 m (p + q) r h
          ((F1.f (p + q)).hom (HA.tensorIn C1 C2 (p + q) p q rfl (x ⊗ₜ[R] y)) ⊗ₜ[R] z)) =
        HA.shiftSign R (c3 - a) • (F4.f m).hom (HA.tensorIn C1 D3 m p (q + r) (by omega)
          (x ⊗ₜ[R] (F3.f (q + r)).hom (HA.tensorIn C2 C3 (q + r) q r rfl (y ⊗ₜ[R] z)))) := by
    intro m p q r h x y z
    have H := congrArg (fun φ : HA.tensorCx (HA.tensorCx C1 C2) C3 ⟶ D4 =>
      (φ.f m).hom (HA.tensorIn (HA.tensorCx C1 C2) C3 m (p + q) r h
        (HA.tensorIn C1 C2 (p + q) p q rfl (x ⊗ₜ[R] y) ⊗ₜ[R] z))) hF'
    have e1' := HA.tensorMapAux_in F1 (𝟙 C3) m (p + q) r h
      (HA.tensorIn C1 C2 (p + q) p q rfl (x ⊗ₜ[R] y)) z
    have e2' := assocIso_spec C1 C2 C3 m p q r h x y z
    have e3' := HA.tensorMapAux_in (𝟙 C1) F3 m p (q + r) (by omega) x
      (HA.tensorIn C2 C3 (q + r) q r rfl (y ⊗ₜ[R] z))
    refine (congrArg (F2.f m).hom e1').symm.trans (H.trans ?_)
    change HA.shiftSign R (c3 - a) • (F4.f m).hom (((HA.tensorMap (𝟙 C1) F3).f m).hom
      (((assocIso C1 C2 C3).hom.f m).hom (HA.tensorIn (HA.tensorCx C1 C2) C3 m (p + q) r h
        (HA.tensorIn C1 C2 (p + q) p q rfl (x ⊗ₜ[R] y) ⊗ₜ[R] z)))) = _
    refine congrArg (fun w => HA.shiftSign R (c3 - a) • (F4.f m).hom w) ?_
    exact (congrArg ((HA.tensorMap (𝟙 C1) F3).f m).hom e2').trans e3'
  refine heq_of_eq ((Iso.inv_comp_eq _).mpr ?_)
  refine HomologicalComplex.Hom.ext (funext fun n => ModuleCat.hom_ext (LinearMap.ext fun w => ?_))
  let L := HA.tensorMap (mvP a b c1 c2 t1 e1 h11 h12 F1) (𝟙 (shiftCx c (shiftCx c3 C3))) ≫
    mvP t1 c e1 c3 t e4 h21 h22 F2
  let Rr := (assocIso (shiftCx a (shiftCx c1 C1)) (shiftCx b (shiftCx c2 C2))
      (shiftCx c (shiftCx c3 C3))).hom ≫
    HA.tensorMap (𝟙 (shiftCx a (shiftCx c1 C1))) (mvP b c c2 c3 t3 e3 h31 h32 F3) ≫
      mvP a t3 c1 e3 t e4 h41 h42 F4
  change (L.f n).hom w = (Rr.f n).hom w
  refine left_induction (A := shiftCx a (shiftCx c1 C1)) (B := shiftCx b (shiftCx c2 C2))
    (C := shiftCx c (shiftCx c3 C3)) (P := fun w => (L.f n).hom w = (Rr.f n).hom w)
    ?_ ?_ (fun i j k h x y z => ?_) w
  · exact (map_zero (L.f n).hom).trans (map_zero (Rr.f n).hom).symm
  · intro u v hu hv
    exact (map_add (L.f n).hom u v).trans
      ((congrArg₂ (· + ·) hu hv).trans (map_add (Rr.f n).hom u v).symm)
  have eM1 := HA.tensorMapAux_in (mvP a b c1 c2 t1 e1 h11 h12 F1)
    (𝟙 (shiftCx c (shiftCx c3 C3))) n (i + j) k h
    (HA.tensorIn (shiftCx a (shiftCx c1 C1)) (shiftCx b (shiftCx c2 C2)) (i + j) i j rfl
      (x ⊗ₜ[R] y)) z
  have eA := assocIso_spec (shiftCx a (shiftCx c1 C1)) (shiftCx b (shiftCx c2 C2))
    (shiftCx c (shiftCx c3 C3)) n i j k h x y z
  have eM3 := HA.tensorMapAux_in (𝟙 (shiftCx a (shiftCx c1 C1)))
    (mvP b c c2 c3 t3 e3 h31 h32 F3) n i (j + k) (by omega) x
    (HA.tensorIn (shiftCx b (shiftCx c2 C2)) (shiftCx c (shiftCx c3 C3)) (j + k) j k rfl
      (y ⊗ₜ[R] z))
  refine (congrArg ((mvP t1 c e1 c3 t e4 h21 h22 F2).f n).hom eM1).trans
    (Eq.trans ?_ (congrArg ((mvP a t3 c1 e3 t e4 h41 h42 F4).f n).hom
      ((congrArg ((HA.tensorMap (𝟙 (shiftCx a (shiftCx c1 C1)))
        (mvP b c c2 c3 t3 e3 h31 h32 F3)).f n).hom eA).trans eM3)).symm)
  rw [mvP_in a b c1 c2 t1 e1 h11 h12 F1 (i + j) i j ((i - a - c1) + (j - b - c2)) rfl rfl x y,
    mvP_in b c c2 c3 t3 e3 h31 h32 F3 (j + k) j k ((j - b - c2) + (k - c - c3)) rfl rfl y z]
  erw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  erw [map_smul, map_smul, map_smul, map_smul]
  erw [mvP_in t1 c e1 c3 t e4 h21 h22 F2 n (i + j) k
    (((i - a - c1) + (j - b - c2)) + (k - c - c3)) h (by omega) _ z]
  erw [mvP_in a t3 c1 e3 t e4 h41 h42 F4 n i (j + k)
    (((i - a - c1) + (j - b - c2)) + (k - c - c3)) (by omega) (by omega) x _]
  erw [tensorIn_castX_left D1 C3 _ ((i - a - c1) + (j - b - c2)) _ _ _ _ rfl]
  erw [tensorIn_castX_right C1 D3 _ _ ((j - b - c2) + (k - c - c3)) _ _ _ (by omega)]
  erw [keyF]
  erw [map_smul, smul_smul, smul_smul, smul_smul, GA.shiftSign_mul, GA.shiftSign_mul,
    GA.shiftSign_mul]
  refine congr_arg₂ (· • ·) ?_ rfl
  refine (shiftSign_congr ?_).trans (shiftSign_add_two_mul _ (-a))
  have e1v : e1 = c1 + c2 + 1 := by omega
  have e3v : e3 = c2 + c3 + 1 := by omega
  subst h12 h32 e1v e3v
  ring

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
