import Mathlib
import ImplicitAtlas.Specs.Full.SA.TransportChainDef

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {P : Pieces X}

example {p : ℕ} : DecidableEq (nerveFaces P p) := inferInstance
example (F : NerveTransport R P) {p : ℕ} (S : nerveFaces P p) : transportMin S ∈ S.val :=
  transportMin_mem S
example (F : NerveTransport R P) (v w : ↥P.parts) (h : (closure v.val ∩ closure w.val).Nonempty) :
    ↥(F.fiber v) →ₗ[R] ↥(F.fiber w) := transportEdge R F v w h
example (F : NerveTransport R P) (v w : ↥P.parts) (h h' : (closure v.val ∩ closure w.val).Nonempty) :
    transportEdge R F v w h = transportEdge R F v w h' := transportEdge_irrel R F v w h h'
example (F : NerveTransport R P) (v : ↥P.parts) (h : (closure v.val ∩ closure v.val).Nonempty)
    (z : ↥(F.fiber v)) : transportEdge R F v v h z = z := transportEdge_refl R F v h z
example (F : NerveTransport R P) (a b c : ↥P.parts) (x : X) (ha : x ∈ closure a.val)
    (hb : x ∈ closure b.val) (hc : x ∈ closure c.val) (z : ↥(F.fiber a)) :
    transportEdge R F a c ⟨x, ha, hc⟩ z =
      transportEdge R F b c ⟨x, hb, hc⟩ (transportEdge R F a b ⟨x, ha, hb⟩ z) :=
  transportEdge_triangle R F a b c x ha hb hc z
example (F : NerveTransport R P) (p : ℕ) : transportGroup R F (p+1) →ₗ[R] transportGroup R F p :=
  transportBoundary R F p
example (F : NerveTransport R P) {p : ℕ} (S : nerveFaces P (p+1)) (a : ↥S.val) (x : X)
    (h1 : x ∈ closure (transportMin S).val) (h2 : x ∈ closure (transportMin (nerveDelete S a)).val) :
    transportFaceEdge R F S a =
      transportEdge R F (transportMin S) (transportMin (nerveDelete S a)) ⟨x, h1, h2⟩ :=
  transportFaceEdge_eq R F S a x h1 h2
example (F : NerveTransport R P) (p : ℕ) (S : nerveFaces P (p+1)) (x : ↥(F.fiber (transportMin S))) :
    letI := nerveOrder P
    transportBoundary R F p (DirectSum.lof R _ _ S x) =
      ∑ a : ↥S.val, faceSign R S.val a.val •
        DirectSum.lof R _ _ (nerveDelete S a) (transportFaceEdge R F S a x) :=
  transportBoundary_lof R F p S x
example (F : NerveTransport R P) (p : ℕ) (x : transportGroup R F (p+2)) :
    transportBoundary R F p (transportBoundary R F (p+1) x) = 0 := transportBoundary_sq R F p x
example (F : NerveTransport R P) : CochainComplex (ModuleCat.{0} R) ℤ := transportComplex R F
example (F : NerveTransport R P) (n : ℤ) (h : 0 < n) : Subsingleton ((transportComplex R F).X n) :=
  transportComplex_positive R F n h
example (F : NerveTransport R P) (p : ℕ) :
    (transportComplex R F).X (Int.negSucc p) = ModuleCat.of R (transportGroup R F (p+1)) :=
  transportComplex_X_negSucc R F p
example (F : NerveTransport R P) :
    (transportComplex R F).d (Int.negSucc 0) (Int.negSucc 0 + 1) =
      ModuleCat.ofHom (transportBoundary R F 0) := transportComplex_d_zero R F
example (F : NerveTransport R P) (p : ℕ) :
    (transportComplex R F).d (Int.negSucc (p+1)) (Int.negSucc (p+1) + 1) =
      ModuleCat.ofHom (transportBoundary R F (p+1)) := transportComplex_d_succ R F p
example (F : NerveTransport R P) (n : ℕ) :
    (transportComplex R F).d (Int.ofNat n) (Int.ofNat n + 1) = 0 :=
  transportComplex_d_nonneg R F n
end ImplicitAtlas.Full.SA
end
