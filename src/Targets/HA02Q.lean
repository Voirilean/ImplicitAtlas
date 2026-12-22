import ImplicitAtlas.Specs.Full.HA.Sheafification

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA
variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- 单位：任意预层到其层化的自然变换，真实构造。 -/
example (F : OpenModule R X) : F.Hom (sheafifyOpen F) := toSheafification F
/-- 自然变换上的作用，真实构造。 -/
example {F G : OpenModule R X} (u : F.Hom G) : (sheafifyOpen F).Hom (sheafifyOpen G) :=
  sheafifyOpenMap u
example (F : OpenModule R X) :
    sheafifyOpenMap (𝟙 F.diagram) = 𝟙 (sheafifyOpen F).diagram := sheafifyOpenMap_id F
example {F G H : OpenModule R X} (u : F.Hom G) (v : G.Hom H) :
    sheafifyOpenMap (u ≫ v) = sheafifyOpenMap u ≫ sheafifyOpenMap v :=
  sheafifyOpenMap_comp u v
example {F G : OpenModule R X} (u : F.Hom G) :
    toSheafification F ≫ sheafifyOpenMap u = u ≫ toSheafification G :=
  toSheafification_naturality u
/-- 层化恒满足 (Sh)：待证陈述，形状锁定为 `OpenSheafCondition (sheafifyOpen F)`。 -/
example (F : OpenModule R X) :
    sheafifyOpen_isSheaf F ↔ OpenSheafCondition (sheafifyOpen F) := Iff.rfl
/-- 泛性质：待证陈述，形状锁定。 -/
example (F G : OpenModule R X) (hG : OpenSheafCondition G) :
    sheafification_universal F G hG ↔
      ∀ u : F.Hom G, ∃! v : (sheafifyOpen F).Hom G, toSheafification F ≫ v = u := Iff.rfl

end ImplicitAtlas.Full.HA
end
