import ImplicitAtlas.Specs.Full.SA.RigidCechComplexes

/-!
# Interface lemmas for the `K`-supported Čech complexes (A.9.1)

Interface lemmas connecting the support-enlargement maps `supportMono` with the direct
limit `compactSupportCech` over the compact subsets of `X`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [T2Space X]
variable (F : OpenPresheaf R X)

/-- Enlarging the support and then mapping into the compactly supported Čech complex is the
canonical map from the smaller support. -/
theorem supportMono_compactIn {K L : KSet X} (h : K ≤ L) :
    supportMono F h ≫ compactSupportCechIn F L = compactSupportCechIn F K :=
  colimit.w (compactSupportFunctor F) (homOfLE h)

/-- The canonical maps into the compactly supported Čech complex commute with enlargement of
the support. -/
theorem compactSupportCechIn_supportMono {K L : KSet X} (h : K ≤ L) (V : RigidCover X) :
    supportCechIn F K V ≫ compactSupportCechIn F K =
      (sheafSystemMap (Support.enlarge F h) V).total ≫ supportCechIn F L V ≫
        compactSupportCechIn F L :=
  calc supportCechIn F K V ≫ compactSupportCechIn F K
      = supportCechIn F K V ≫ (supportMono F h ≫ compactSupportCechIn F L) :=
        congrArg (supportCechIn F K V ≫ ·) (supportMono_compactIn F h).symm
    _ = (supportCechIn F K V ≫ supportMono F h) ≫ compactSupportCechIn F L :=
      (Category.assoc _ _ _).symm
    _ = ((sheafSystemMap (Support.enlarge F h) V).total ≫ supportCechIn F L V) ≫
        compactSupportCechIn F L :=
      congrArg (· ≫ compactSupportCechIn F L) (supportCechIn_supportMono F h V)

end ImplicitAtlas.Full.SA
end
