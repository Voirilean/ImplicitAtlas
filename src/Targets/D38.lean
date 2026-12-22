import ImplicitAtlas.Specs.AtlasTwoCone

open CategoryTheory
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {d : ℤ} (A : Atlas X Bool d)

theorem verify_d38_p (x : A.charts.space {false} × VFC.Rn (A.charts.dim true)) :
    pairP A x = (outerCoord A false x.1, x.2) := rfl
theorem verify_d38_q (x : VFC.Rn (A.charts.dim false) × A.charts.space {true}) :
    pairQ A x = (x.1, outerCoord A true x.2) := rfl
theorem verify_d38_u (x : ↥{z | pairCoord A true z = 0} × VFC.Rn (A.charts.dim true)) :
    pairU A x = (pairLeg A false x.1, x.2) := rfl
theorem verify_d38_v (x : VFC.Rn (A.charts.dim false) × ↥{z | pairCoord A false z = 0}) :
    pairV A x = (x.1, pairLeg A true x.2) := rfl
theorem verify_d38_cone : atlasTwoCone A = twoCone (pairCoord A false) (pairCoord A true) (pairP A) (pairQ A)
    (pairU A) (pairV A) (pairHU A) (pairHV A)
    (d + (A.charts.dim false : ℤ) + (A.charts.dim true : ℤ)) := rfl
theorem verify_d38_push : atlasTwoPush A = twoConePush (pairCoord A false) (pairCoord A true) (pairP A) (pairQ A)
    (pairU A) (pairV A) (pairHU A) (pairHV A)
    (d + (A.charts.dim false : ℤ) + (A.charts.dim true : ℤ)) := rfl

end ImplicitAtlas
end
