import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.RigidCover
import ImplicitAtlas.Specs.Full.SA.FaceCech
import ImplicitAtlas.Specs.Full.SA.FacePullback
import ImplicitAtlas.Specs.Full.SA.RigidCechComplexes
import ImplicitAtlas.Specs.Full.SA.RigidCechPullback

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

example (f : C(X, Y)) (x : RigidIndex X) : rigidIndexMap f x = f x := rfl
example (f : C(X, Y)) (F : OpenPresheaf R X) (U : Opens Y) :
    (pushforward f F).obj (op U) =
      F.obj (op ⟨f ⁻¹' (U : Set Y), U.isOpen.preimage f.continuous⟩) := pushforward_obj f F U
example (f : C(X, Y)) (F : OpenPresheaf R X) (V : RigidCover Y) :
    PullDatum (rigidIndexMap f)
      (sheafSystem F (rigidPull f V)) (sheafSystem (pushforward f F) V) := sheafPullDatum f F V
example (f : C(X, Y)) (F : OpenPresheaf R X) : sheafCech (pushforward f F) ⟶ sheafCech F :=
  sheafCechPull f F
example (f : C(X, Y)) (F : OpenPresheaf R X) (V : RigidCover Y) :
    sheafCechIn (pushforward f F) V ≫ sheafCechPull f F =
      (sheafPullDatum f F V).pullback ≫ sheafCechIn F (rigidPull f V) := sheafCechPull_ι f F V

section Proper
variable [T2Space X] [T2Space Y]
example (f : C(X, Y)) (hf : IsProperMap f) (F : OpenPresheaf R X) :
    compactSupportCech (pushforward f F) ⟶ compactSupportCech F := compactSupportPull f hf F
end Proper

section KPresheaves
variable [CompactSpace X] [CompactSpace Y] [T2Space Y]
example (f : C(X, Y)) (F : KPresheaf X) (K : KSet Y) :
    (kPush f F).obj K = F.obj ⟨f ⁻¹' K.1, (K.2.isClosed.preimage f.continuous).isCompact⟩ :=
  kPush_obj f F K
example (f : C(X, Y)) (F : KPresheaf X) : kCech (kPush f F) ⟶ kCech F := kCechPull f F
example (f : C(X, Y)) (F : KPresheaf X) (V : RigidCover Y) :
    kCechIn (kPush f F) V ≫ kCechPull f F =
      (kPullDatum f F V).pullback ≫ kCechIn F (rigidPull f V) := kCechPull_ι f F V
end KPresheaves

end ImplicitAtlas.Full.SA
end
