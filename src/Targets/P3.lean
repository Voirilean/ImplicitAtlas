import Mathlib
import ImplicitAtlas.Impl.Full.SA.TransportChainPush.ChainMap

open CategoryTheory
open ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}

example {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) (p : ℕ) :
    (transportChainMap R u).f (Int.negSucc p) = ModuleCat.ofHom (transportPush R u (p+1)) :=
  transportChainMap_f R u p

example {a : NerveArrow P P} {F : NerveTransport R P} (u : TransportMap a F F)
    (h : ∀ w : ↥P.parts, w.val.Nonempty → a.vertex w = w)
    (happ : ∀ (w : ↥P.parts) (hw : w.val.Nonempty),
      u.app w = eqToHom (congrArg F.fiber (h w hw).symm)) :
    transportChainMap R u = 𝟙 (transportComplex R F) := transportChainMap_id R u h happ

example {a : NerveArrow P Q} {b : NerveArrow Q U} {c : NerveArrow P U}
    {F : NerveTransport R P} {G : NerveTransport R Q} {H : NerveTransport R U}
    (u : TransportMap a F G) (v : TransportMap b G H) (w : TransportMap c F H)
    (h : ∀ x : ↥P.parts, x.val.Nonempty → c.vertex x = b.vertex (a.vertex x))
    (happ : ∀ (x : ↥P.parts) (hx : x.val.Nonempty),
      w.app x = u.app x ≫ v.app (a.vertex x) ≫ eqToHom (congrArg H.fiber (h x hx).symm)) :
    transportChainMap R w = transportChainMap R u ≫ transportChainMap R v :=
  transportChainMap_comp R u v w h happ

example {a b : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) (v : TransportMap b F G)
    (h : ∀ w : ↥P.parts, w.val.Nonempty → a.vertex w = b.vertex w)
    (happ : ∀ (w : ↥P.parts) (hw : w.val.Nonempty),
      u.app w = v.app w ≫ eqToHom (congrArg G.fiber (h w hw).symm)) :
    transportChainMap R u = transportChainMap R v := transportChainMap_agree R u v h happ