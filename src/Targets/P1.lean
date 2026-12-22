import Mathlib
import ImplicitAtlas.Impl.Full.SA.TransportChainPush.BoundaryKept

open CategoryTheory
open ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {P : Pieces X} {Q : Pieces Y}

example {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) {p : ℕ} {r : R} (S : nerveFaces P p)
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

example (a : NerveArrow P Q) {p : ℕ} (S : nerveFaces P p) (h : Set.InjOn a.vertex S.val)
    (v : ↥S.val) : a.vertex v.val ∈ (a.imageFace S h).val := imageFace_mem a S h v

example (a : NerveArrow P Q) {p : ℕ} (S : nerveFaces P (p+1)) (h : Set.InjOn a.vertex S.val)
    (v : ↥S.val) (hv : Set.InjOn a.vertex (nerveDelete S v).val) :
    a.imageFace (nerveDelete S v) hv =
      nerveDelete (a.imageFace S h) ⟨a.vertex v.val, imageFace_mem a S h v⟩ :=
  imageFace_delete a S h v hv

example {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) {p : ℕ} (S : nerveFaces P (p+1)) (x : ↥(F.fiber (transportMin S)))
    (v : ↥S.val) (hv : Set.InjOn a.vertex (nerveDelete S v).val) (y : Y)
    (hy1 : y ∈ closure (a.vertex (transportMin S)).val)
    (hy2 : y ∈ closure (transportMin (a.imageFace (nerveDelete S v) hv)).val) :
    transportPushCoefficient R u (nerveDelete S v) hv (transportFaceEdge R F S v x) =
      transportEdge R G (a.vertex (transportMin S)) (transportMin (a.imageFace (nerveDelete S v) hv))
        ⟨y, hy1, hy2⟩ ((u.app (transportMin S)).hom x) :=
  transportPushCoefficient_delete R u S x v hv y hy1 hy2

example {a : NerveArrow P Q} {F : NerveTransport R P} {G : NerveTransport R Q}
    (u : TransportMap a F G) (p : ℕ) (S : nerveFaces P (p+1)) (x : ↥(F.fiber (transportMin S)))
    (h : Set.InjOn a.vertex S.val) :
    transportPush R u p (transportBoundary R F p (DirectSum.lof R (nerveFaces P (p+1))
        (fun T : nerveFaces P (p+1) => ↥(F.fiber (transportMin T))) S x)) =
      transportBoundary R G p (transportPush R u (p+1) (DirectSum.lof R (nerveFaces P (p+1))
        (fun T : nerveFaces P (p+1) => ↥(F.fiber (transportMin T))) S x)) :=
  transportPush_boundary_of_injOn R u p S x h