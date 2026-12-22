import ImplicitAtlas.Specs.TwoChartCone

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
variable (m : ℤ)

theorem verify_d14_cone : twoCone f g p q u v hu hv m =
    CochainComplex.mappingCone ((chainRegrade m).map (twoArrow f g p q u v hu hv)) := rfl
theorem verify_d14_push :
    CochainComplex.mappingCone.inr ((chainRegrade m).map (twoArrow f g p q u v hu hv)) ≫
      twoConePush f g p q u v hu hv m = (chainRegrade m).map (twoProjection f g p q) :=
  twoConePush_right f g p q u v hu hv m
theorem verify_d14_zero :
    (CochainComplex.mappingCone.inl ((chainRegrade m).map (twoArrow f g p q u v hu hv))).comp
      (CochainComplex.HomComplex.Cochain.ofHom (twoConePush f g p q u v hu hv m))
      (show (-1 : ℤ) + 0 = -1 by rfl) = 0 :=
  twoConePush_left f g p q u v hu hv m

end ImplicitAtlas
end
