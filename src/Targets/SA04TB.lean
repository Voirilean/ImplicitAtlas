import Mathlib
import ImplicitAtlas.Specs.Full.SA.TransportChainPush

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}

example {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) {p : ℕ} (S : nerveFaces P p) (h : Set.InjOn a.vertex S.val)
    (x : ↥(F.fiber (transportMin S))) : ↥(G.fiber (transportMin (a.imageFace S h))) :=
  transportPushCoefficient R u S h x

example {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) (p : ℕ) : transportGroup R F p →ₗ[R] transportGroup R G p :=
  transportPush R u p

example {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) (p : ℕ) (r : R) (S : nerveFaces P p)
    (x : ↥(F.fiber (transportMin S))) (h : Set.InjOn a.vertex S.val) :
    letI := nerveOrder P
    letI := nerveOrder Q
    transportPush R u p (r • DirectSum.lof R (nerveFaces P p)
        (fun T : nerveFaces P p => ↥(F.fiber (transportMin T))) S x) =
      (r * (pullSign a.vertex S.val : R)) • DirectSum.lof R (nerveFaces Q p)
        (fun T : nerveFaces Q p => ↥(G.fiber (transportMin T))) (a.imageFace S h)
        (transportPushCoefficient R u S h x) := transportPush_kept R u p r S x h

example {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) (p : ℕ) (S : nerveFaces P p) (x : ↥(F.fiber (transportMin S)))
    (h : ¬ Set.InjOn a.vertex S.val) :
    transportPush R u p (DirectSum.lof R (nerveFaces P p)
      (fun T : nerveFaces P p => ↥(F.fiber (transportMin T))) S x) = 0 :=
  transportPush_collapsed R u p S x h

example {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) (p : ℕ) (S : nerveFaces P (p+1)) (x : ↥(F.fiber (transportMin S))) :
    transportPush R u p (transportBoundary R F p (DirectSum.lof R (nerveFaces P (p+1))
        (fun T : nerveFaces P (p+1) => ↥(F.fiber (transportMin T))) S x)) =
      transportBoundary R G p (transportPush R u (p+1) (DirectSum.lof R (nerveFaces P (p+1))
        (fun T : nerveFaces P (p+1) => ↥(F.fiber (transportMin T))) S x)) :=
  transportPush_boundary R u p S x

example {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) : transportComplex R F ⟶ transportComplex R G :=
  transportChainMap R u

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
end ImplicitAtlas.Full.SA
end
