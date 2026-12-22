import Mathlib
import ImplicitAtlas.Impl.Full.SA.TransportChainPush.Boundary

open CategoryTheory
open ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {P : Pieces X} {Q : Pieces Y}

example {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) (p : ℕ) (S : nerveFaces P (p+1)) (x : ↥(F.fiber (transportMin S))) :
    transportPush R u p (transportBoundary R F p (DirectSum.lof R (nerveFaces P (p+1))
        (fun T : nerveFaces P (p+1) => ↥(F.fiber (transportMin T))) S x)) =
      transportBoundary R G p (transportPush R u (p+1) (DirectSum.lof R (nerveFaces P (p+1))
        (fun T : nerveFaces P (p+1) => ↥(F.fiber (transportMin T))) S x)) :=
  transportPush_boundary R u p S x