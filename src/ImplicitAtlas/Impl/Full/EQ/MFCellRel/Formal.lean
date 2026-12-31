import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Cores

/-! Pardon, arXiv:1309.2370v6, §7.3: the composition laws on the terms of the stratum diagrams,
stated for arbitrary complexes.  Each law reduces to an identity of the unshifted term maps, after
cancelling the identifications of the terms with the shifted complexes. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

theorem mv_comp_mv_assoc {C D E W : HA.ComplexOf R} (a b t e u v : ℤ) (h : a + b = t + e)
    (h' : t + e = u + v) (f : C ⟶ D) (g : D ⟶ E) (k : shiftCx u (shiftCx v E) ⟶ W) :
    mv a b t e h f ≫ mv t e u v h' g ≫ k = mv a b u v (h.trans h') (f ≫ g) ≫ k := by
  rw [← Category.assoc, mv_comp_mv]

theorem tensor_cancel_left' {P0 P1 Q Q' S S' U : HA.ComplexOf R} (k : ℤ) (i : Q ≅ Q')
    (f : P0 ⟶ P1) (g : P1 ⟶ shiftCx k Q') (w : S ⟶ S')
    (m : HA.tensorCx (shiftCx k Q') S' ⟶ U) :
    HA.tensorMap (f ≫ g ≫ shiftMap i.inv k) (𝟙 S) ≫ HA.tensorMap (shiftMap i.hom k) w ≫ m =
      HA.tensorMap f w ≫ HA.tensorMap g (𝟙 S') ≫ m := by
  rw [← Category.assoc f, tensor_cancel_left, ← Category.assoc (HA.tensorMap f w),
    ← HA.tensorMap_comp, Category.comp_id]

theorem tensor_cancel_right' {P0 P1 Q Q' S S' U : HA.ComplexOf R} (k : ℤ) (i : Q ≅ Q')
    (f : P0 ⟶ P1) (g : P1 ⟶ shiftCx k Q') (w : S ⟶ S')
    (m : HA.tensorCx S' (shiftCx k Q') ⟶ U) :
    HA.tensorMap (𝟙 S) (f ≫ g ≫ shiftMap i.inv k) ≫ HA.tensorMap w (shiftMap i.hom k) ≫ m =
      HA.tensorMap w f ≫ HA.tensorMap (𝟙 S') g ≫ m := by
  rw [← Category.assoc f, tensor_cancel_right, ← Category.assoc (HA.tensorMap w f),
    ← HA.tensorMap_comp, Category.comp_id]

/-- Face--face, on abstract terms. -/
theorem ff_formal {O O1 O2 Oe Oe' M M1 M2 N N' : HA.ComplexOf R}
    (v x y t cs cps cqs caps cbqs : ℤ)
    (h1 : -v + cs = -x + cps) (h2 : -x + cps = -t + caps)
    (h3 : -v + cs = -y + cqs) (h4 : -y + cqs = -t + cbqs)
    (r : O ≅ shiftCx cs M) (rX : O1 ≅ shiftCx cps M1) (rY : O2 ≅ shiftCx cqs M2)
    (e1 : Oe ≅ shiftCx caps N) (e2 : Oe' ≅ shiftCx cbqs N')
    (Fp : M ⟶ M1) (Fa : M1 ⟶ N) (Fq : M ⟶ M2) (Fb : M2 ⟶ N')
    (hN : N = N') (hOe : Oe = Oe') (hc : caps = cbqs) (he : HEq e1 e2)
    (hF : HEq (Fp ≫ Fa) (Fq ≫ Fb)) :
    HEq ((shiftMap r.hom (-v) ≫ mv (-v) cs (-x) cps h1 Fp ≫ shiftMap rX.inv (-x)) ≫
          shiftMap rX.hom (-x) ≫ mv (-x) cps (-t) caps h2 Fa ≫ shiftMap e1.inv (-t))
      ((shiftMap r.hom (-v) ≫ mv (-v) cs (-y) cqs h3 Fq ≫ shiftMap rY.inv (-y)) ≫
          shiftMap rY.hom (-y) ≫ mv (-y) cqs (-t) cbqs h4 Fb ≫ shiftMap e2.inv (-t)) := by
  subst hN
  subst hOe
  subst hc
  cases (eq_of_heq he)
  simp only [Category.assoc, shiftMap_iso_cancel]
  refine heq_of_eq (congrArg (shiftMap r.hom (-v) ≫ ·) ?_)
  rw [mv_comp_mv_assoc, mv_comp_mv_assoc, eq_of_heq hF]

/-- Face times product on the left, on abstract terms. -/
theorem left_formal {AO BO AO1 TO Oe Oe' M1' M1 M2 N' N D2 : HA.ComplexOf R}
    (a a' b c1 c1' c2 t t' e e2 ed : ℤ)
    (ha : a' = a + 1) (hc : c1' = c1 + 1) (he : e2 = e) (hD : D2 = N)
    (h1 : c1 + c2 = -1 + ed) (h2 : t' = a' + b + -1) (h3 : t' + ed = t + e)
    (h4 : a' + c1 = a + c1') (h5 : c1' + c2 = -1 + e2) (h6 : t = a + b + -1)
    (rX' : AO ≅ shiftCx c1 M1') (rY : BO ≅ shiftCx c2 M2) (rX : AO1 ≅ shiftCx c1' M1)
    (rT : TO ≅ shiftCx ed N') (eb1 : Oe ≅ shiftCx e N) (eb2 : Oe' ≅ shiftCx e2 D2)
    (g0 : M1' ⟶ M1) (F : HA.tensorCx M1' M2 ⟶ N') (g' : N' ⟶ N) (F' : HA.tensorCx M1 M2 ⟶ D2)
    (hOe : Oe' = Oe) (heb : HEq eb2 eb1)
    (hF : HEq (HA.tensorMap g0 (𝟙 M2) ≫ F') (HA.shiftSign R c2 • (F ≫ g'))) :
    HEq ((HA.tensorMap (shiftMap rX'.hom a') (shiftMap rY.hom b) ≫
            mvP a' b c1 c2 t' ed h1 h2 F ≫ shiftMap rT.inv t') ≫
          shiftMap rT.hom t' ≫ mv t' ed t e h3 g' ≫ shiftMap eb1.inv t)
      (HA.tensorMap (shiftMap rX'.hom a' ≫ mv a' c1 a c1' h4 g0 ≫ shiftMap rX.inv a)
            (𝟙 (shiftCx b BO)) ≫
          HA.tensorMap (shiftMap rX.hom a) (shiftMap rY.hom b) ≫
            mvP a b c1' c2 t e2 h5 h6 F' ≫ shiftMap eb2.inv t) := by
  subst hD
  subst he
  subst hOe
  cases (eq_of_heq heb)
  have H := eq_of_heq (left_core a a' b c1 c1' c2 t t' e2 e2 ed ha hc rfl rfl h1 h2 h3 h4 h5 h6
    g0 F g' F' hF)
  simp only [Category.assoc, shiftMap_iso_cancel]
  rw [tensor_cancel_left' a rX]
  refine heq_of_eq (congrArg (HA.tensorMap (shiftMap rX'.hom a') (shiftMap rY.hom b) ≫ ·) ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ shiftMap eb2.inv t) H).trans (Category.assoc _ _ _))

/-- Face times product on the right, on abstract terms. -/
theorem right_formal {AO BO BO1 TO Oe Oe' M1 M2' M2 N' N D2 : HA.ComplexOf R}
    (a b b' c1 c2 c2' t t' e e2 ed s0 : ℤ)
    (hb : b' = b + 1) (hc : c2' = c2 + 1) (hs : s0 = -a) (he : e2 = e) (hD : D2 = N)
    (h1 : c1 + c2 = -1 + ed) (h2 : t' = a + b' + -1) (h3 : t' + ed = t + e)
    (h4 : b' + c2 = b + c2') (h5 : c1 + c2' = -1 + e2) (h6 : t = a + b + -1)
    (rX : AO ≅ shiftCx c1 M1) (rY' : BO ≅ shiftCx c2 M2') (rY : BO1 ≅ shiftCx c2' M2)
    (rT : TO ≅ shiftCx ed N') (eb1 : Oe ≅ shiftCx e N) (eb2 : Oe' ≅ shiftCx e2 D2)
    (g0 : M2' ⟶ M2) (F : HA.tensorCx M1 M2' ⟶ N') (g' : N' ⟶ N) (F' : HA.tensorCx M1 M2 ⟶ D2)
    (hOe : Oe' = Oe) (heb : HEq eb2 eb1)
    (hF : HEq (HA.tensorMap (𝟙 M1) g0 ≫ F') (HA.shiftSign R s0 • (F ≫ g'))) :
    HEq ((HA.tensorMap (shiftMap rX.hom a) (shiftMap rY'.hom b') ≫
            mvP a b' c1 c2 t' ed h1 h2 F ≫ shiftMap rT.inv t') ≫
          shiftMap rT.hom t' ≫ mv t' ed t e h3 g' ≫ shiftMap eb1.inv t)
      (HA.tensorMap (𝟙 (shiftCx a AO))
            (shiftMap rY'.hom b' ≫ mv b' c2 b c2' h4 g0 ≫ shiftMap rY.inv b) ≫
          HA.tensorMap (shiftMap rX.hom a) (shiftMap rY.hom b) ≫
            mvP a b c1 c2' t e2 h5 h6 F' ≫ shiftMap eb2.inv t) := by
  subst hD
  subst he
  subst hOe
  cases (eq_of_heq heb)
  have H := eq_of_heq (right_core a b b' c1 c2 c2' t t' e2 e2 ed s0 hb hc hs rfl rfl h1 h2 h3 h4
    h5 h6 g0 F g' F' hF)
  simp only [Category.assoc, shiftMap_iso_cancel]
  rw [tensor_cancel_right' b rY]
  refine heq_of_eq (congrArg (HA.tensorMap (shiftMap rX.hom a) (shiftMap rY'.hom b') ≫ ·) ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ shiftMap eb2.inv t) H).trans (Category.assoc _ _ _))

/-- Product associativity, on abstract terms. -/
theorem assoc_formal {AO BO CO TO1 TO2 Oe Oe' M1 M2 M3 D1 D2 D3 D4 : HA.ComplexOf R}
    (a b c c1 c2 c3 t1 t3 t e1 e2 e3 e4 : ℤ) (he : e4 = e2) (hD : D4 = D2)
    (h11 : c1 + c2 = -1 + e1) (h12 : t1 = a + b + -1) (h21 : e1 + c3 = -1 + e2)
    (h22 : t = t1 + c + -1) (h31 : c2 + c3 = -1 + e3) (h32 : t3 = b + c + -1)
    (h41 : c1 + e3 = -1 + e4) (h42 : t = a + t3 + -1)
    (rA : AO ≅ shiftCx c1 M1) (rB : BO ≅ shiftCx c2 M2) (rC : CO ≅ shiftCx c3 M3)
    (rT1 : TO1 ≅ shiftCx e1 D1) (rT2 : TO2 ≅ shiftCx e3 D3)
    (eb1 : Oe ≅ shiftCx e2 D2) (eb2 : Oe' ≅ shiftCx e4 D4)
    (F1 : HA.tensorCx M1 M2 ⟶ D1) (F2 : HA.tensorCx D1 M3 ⟶ D2)
    (F3 : HA.tensorCx M2 M3 ⟶ D3) (F4 : HA.tensorCx M1 D3 ⟶ D4)
    (hOe : Oe' = Oe) (heb : HEq eb2 eb1)
    (hF : HEq (HA.tensorMap F1 (𝟙 M3) ≫ F2)
      (HA.shiftSign R (c3 - a) • ((assocIso M1 M2 M3).hom ≫ HA.tensorMap (𝟙 M1) F3 ≫ F4))) :
    HEq ((assocIso (shiftCx a AO) (shiftCx b BO) (shiftCx c CO)).inv ≫
        HA.tensorMap (HA.tensorMap (shiftMap rA.hom a) (shiftMap rB.hom b) ≫
              mvP a b c1 c2 t1 e1 h11 h12 F1 ≫ shiftMap rT1.inv t1) (𝟙 (shiftCx c CO)) ≫
          HA.tensorMap (shiftMap rT1.hom t1) (shiftMap rC.hom c) ≫
            mvP t1 c e1 c3 t e2 h21 h22 F2 ≫ shiftMap eb1.inv t)
      (HA.tensorMap (𝟙 (shiftCx a AO))
            (HA.tensorMap (shiftMap rB.hom b) (shiftMap rC.hom c) ≫
              mvP b c c2 c3 t3 e3 h31 h32 F3 ≫ shiftMap rT2.inv t3) ≫
        HA.tensorMap (shiftMap rA.hom a) (shiftMap rT2.hom t3) ≫
          mvP a t3 c1 e3 t e4 h41 h42 F4 ≫ shiftMap eb2.inv t) := by
  subst hD
  subst he
  subst hOe
  cases (eq_of_heq heb)
  have H := eq_of_heq (assoc_core a b c c1 c2 c3 t1 t3 t e1 e4 e3 e4 rfl rfl h11 h12 h21 h22 h31
    h32 h41 h42 F1 F2 F3 F4 hF)
  rw [tensor_cancel_left' t1 rT1, tensor_cancel_right' t3 rT2]
  have hn := assoc_inv_natural (shiftMap rA.hom a) (shiftMap rB.hom b) (shiftMap rC.hom c)
  refine heq_of_eq ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _) |>.trans ?_))
  refine congrArg (HA.tensorMap (shiftMap rA.hom a)
    (HA.tensorMap (shiftMap rB.hom b) (shiftMap rC.hom c)) ≫ ·) ?_
  have hH := congrArg (· ≫ shiftMap eb2.inv t) H
  simpa only [Category.assoc] using hH

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
