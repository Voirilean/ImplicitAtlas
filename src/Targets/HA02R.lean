import ImplicitAtlas.Specs.Full.HA.RawInverseImage

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

/-- A.3.5(i)：预拉回预层在 `U` 上的值是 `F` 在像集 `f(U)` 上的邻域截面余极限，定义上成立。 -/
example (f : C(X,Y)) (F : OpenModule R Y) (U : Opens X) :
    (rawInverseOpen f F).obj U = aroundSections F (f '' U.1) := rfl
/-- 限制映射是像包含诱导的 `aroundRes`，定义上成立。 -/
example (f : C(X,Y)) (F : OpenModule R Y) {U V : Opens X} (h : V ≤ U) :
    (rawInverseOpen f F).res U V h =
      aroundRes F (Set.image_mono (show V.1 ⊆ U.1 from h)) := rfl
/-- 自然变换上的作用，真实构造。 -/
example (f : C(X,Y)) {F G : OpenModule R Y} (u : F.Hom G) :
    (rawInverseOpen f F).Hom (rawInverseOpen f G) := rawInverseOpenMap f u
example (f : C(X,Y)) {F G : OpenModule R Y} (u : F.Hom G) (U : Opens X) :
    (rawInverseOpenMap f u).app (op U) = aroundStalkMap u (f '' U.1) := rfl
example (f : C(X,Y)) (F : OpenModule R Y) :
    rawInverseOpenMap f (𝟙 F.diagram) = 𝟙 (rawInverseOpen f F).diagram :=
  rawInverseOpenMap_id f F
example (f : C(X,Y)) {F G H : OpenModule R Y} (u : F.Hom G) (v : G.Hom H) :
    rawInverseOpenMap f (u ≫ v) = rawInverseOpenMap f u ≫ rawInverseOpenMap f v :=
  rawInverseOpenMap_comp f u v

end ImplicitAtlas.Full.HA
end
