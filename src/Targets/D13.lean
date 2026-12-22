import ImplicitAtlas.Specs.TwoChartArrow

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas
variable {L R Z : Type} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace Z]
    {a b : ℕ} (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b))
    (p : C(L, VFC.Rn a × VFC.Rn b)) (q : C(R, VFC.Rn a × VFC.Rn b))
    (u : C(↥{z : Z | g z = 0} × VFC.Rn b, L))
    (v : C(VFC.Rn a × ↥{z : Z | f z = 0}, R))
    (hu : p.comp u = (obstruction f g).comp (atOne f g))
    (hv : q.comp v = (obstruction f g).comp (atZero f g))

theorem verify_d13_one :
    oneOuter f g p u hu = relativeMap _ _ u (by
      intro x hx
      change p (u x) ≠ 0
      exact fun e => hx ((DFunLike.congr_fun hu x).symm.trans e)) := rfl
theorem verify_d13_zero :
    zeroOuter f g q v hv = relativeMap _ _ v (by
      intro x hx
      change q (v x) ≠ 0
      exact fun e => hx ((DFunLike.congr_fun hv x).symm.trans e)) := rfl
theorem verify_d13_signed :
    twoArrow f g p q u v hu hv = biprod.desc
      (biprod.lift (oneOuter f g p u hu)
        (biprod.lift (-(obsLeg (obstruction f g) (atOne f g))) 0))
      (biprod.lift 0
        (biprod.lift (obsLeg (obstruction f g) (atZero f g)) (-(zeroOuter f g q v hv)))) := rfl
theorem verify_d13_push :
    twoProjection f g p q = biprod.desc (obsPush p) (biprod.desc (obsPush (obstruction f g)) (obsPush q)) := rfl
theorem verify_d13_cancel :
    twoArrow f g p q u v hu hv ≫ twoProjection f g p q = 0 :=
  twoArrow_projection f g p q u v hu hv

end ImplicitAtlas
end
