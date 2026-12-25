import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Basic
import ImplicitAtlas.Impl.Full.HA.CrossAssoc.RawBoundary
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
# Associativity of the point cross product

Pardon, *Implicit atlases and virtual fundamental chains*, Remark 4.2.2: the local cross product on
point homology is associative up to the associativity map `(X × Y) × Z → X × (Y × Z)`, with the
obvious bookkeeping of the total degree.  This module assembles the proof from pieces already in
the mainline:

* `ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy` : the chain-level identity `push_assoc_shuffle`
  (`assocMap` sends the left-normalised triple shuffle to the right-normalised one) and
* `ImplicitAtlas.Impl.Full.HA.CrossAssoc.RawBoundary` : `relativeShuffle_proj` and
  `singularPairProj_cast`, which identify `relativeShuffle` on projected chains.

The argument is: both sides are homology classes of triple relative shuffle cycles; applying the
monomorphism `iCycles` and the surjectivity of the absolute projection reduces to absolute chains,
where everything is the shuffle identity of Pardon (A.7.2) together with the sign identity
`(-1)^(pq + (p+q)r) = (-1)^(qr + p(q+r))`.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains (push)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy (assocMap push_assoc_shuffle castChain_eq_cast)
open ImplicitAtlas.Full.HA.Impl.CrossAssoc.RawBoundary (relativeShuffle_proj singularPairProj_cast)
open ImplicitAtlas.Full.HA.Impl.LocalCross (homologyMap_cast)

namespace ImplicitAtlas.Full.HA.Impl.PointCrossAssoc

variable (R : Type) [CommRing R]

/-! ### Cast bookkeeping -/

/-- Composing two relabelings of modules. -/
theorem relCast_trans {M N P : ModuleCat.{0} R} (h₁ : M = N) (h₂ : N = P) (x : ↥M) :
    relCast R (h₁.trans h₂) x = relCast R h₂ (relCast R h₁ x) := by
  subst h₁
  subst h₂
  rfl

/-- Relabeling a cycle along a degree equality commutes with `homologyπ`. -/
theorem relCast_homologyπ_cast (K : ChainComplex (ModuleCat.{0} R) ℕ) {m n : ℕ} (h : m = n)
    (w : ↥(K.cycles m)) :
    relCast R (congrArg (fun n => K.homology n) h) ((K.homologyπ m).hom w) =
      ((K.homologyπ n).hom) (relCast R (congrArg (fun n => K.cycles n) h) w) := by
  subst h
  rfl

/-- Relabeling a cycle along a degree equality commutes with `iCycles`. -/
theorem relCast_iCycles_deg (K : ChainComplex (ModuleCat.{0} R) ℕ) {m n : ℕ} (h : m = n)
    (w : ↥(K.cycles m)) :
    ((K.iCycles n).hom) (relCast R (congrArg (fun n => K.cycles n) h) w) =
      relCast R (congrArg K.X h) ((K.iCycles m).hom w) := by
  subst h
  rfl

/-- `homologyMap` on a cycle class is the class of the pushed cycle. -/
theorem homologyMap_homologyπ {K L : ChainComplex (ModuleCat.{0} R) ℕ} (φ : K ⟶ L) (n : ℕ)
    (w : ↥(K.cycles n)) :
    (HomologicalComplex.homologyMap φ n).hom ((K.homologyπ n).hom w) =
      (L.homologyπ n).hom ((HomologicalComplex.cyclesMap φ n).hom w) :=
  congrArg (fun m => m.hom w) (HomologicalComplex.homologyπ_naturality φ n)

/-- Componentwise form of `cyclesMap_i`. -/
theorem cyclesMap_i_apply {K L : ChainComplex (ModuleCat.{0} R) ℕ} (φ : K ⟶ L) (n : ℕ)
    (w : ↥(K.cycles n)) :
    ((L.iCycles n).hom) (((HomologicalComplex.cyclesMap φ n).hom) w) =
      ((φ.f n).hom') (((K.iCycles n).hom) w) :=
  congrArg (fun m => m.hom w) (HomologicalComplex.cyclesMap_i φ n)

/-- Componentwise form of `pairMap_proj` on a chain. -/
theorem pairMap_proj_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X)
    (B : Set Y) (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ) (z : singularChain R X n) :
    ((pairMap R A B f hf).f n).hom' (((singularPairProj R A).f n).hom' z) =
      ((singularPairProj R B).f n).hom' (push R n f z) := by
  have h0 := congrArg (fun F => F.f n) (pairMap_proj R A B f hf)
  simp only [HomologicalComplex.comp_f] at h0
  exact ConcreteCategory.congr_hom h0 z

/-- Pardon Remark 4.2.2: the associativity map carries the iterated relative shuffle set
`(A ×ˢ univ ∪ univ ×ˢ B) ×ˢ univ ∪ …` into the right-normalised one. -/
theorem assocMap_mapsTo {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (A : Set X) (B : Set Y) (C : Set Z) :
    Set.MapsTo (assocMap X Y Z) (relativeShuffleSet (relativeShuffleSet A B) C)
      (relativeShuffleSet A (relativeShuffleSet B C)) := by
  intro w hw
  show (w.1.1, (w.1.2, w.2)) ∈ relativeShuffleSet A (relativeShuffleSet B C)
  simp only [relativeShuffleSet, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, and_true]
    at hw ⊢
  tauto

/-- Chain-level core: the two bracketings of a triple relative shuffle, pushed through
`assocMap`, agree as cycles (Pardon Remark 4.2.2). -/
theorem assoc_cycles {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (h : RelativeShuffleLeibniz R) (A : Set X) (B : Set Y) (C : Set Z)
    (p q r : ℕ) (a0 : ↥((singularPair R A).cycles p)) (b0 : ↥((singularPair R B).cycles q))
    (c0 : ↥((singularPair R C).cycles r)) :
    ((HomologicalComplex.cyclesMap
        (pairMap R (relativeShuffleSet (relativeShuffleSet A B) C)
          (relativeShuffleSet A (relativeShuffleSet B C)) (assocMap X Y Z)
          (assocMap_mapsTo A B C)) (p + q + r)).hom)
      (LocalProduct.shuffleCycle R (relativeShuffleSet A B) C (p + q) r h
        (LocalProduct.shuffleCycle R A B p q h a0 b0) c0) =
      relCast R (congrArg (fun n => (singularPair R (relativeShuffleSet A (relativeShuffleSet B C))).cycles n)
          (Nat.add_assoc p q r).symm)
        (LocalProduct.shuffleCycle R A (relativeShuffleSet B C) p (q + r) h a0
          (LocalProduct.shuffleCycle R B C q r h b0 c0)) := by
  obtain ⟨a1, ha1⟩ :=
    singularPairProj_surjective R A p (((singularPair R A).iCycles p).hom a0)
  obtain ⟨b1, hb1⟩ :=
    singularPairProj_surjective R B q (((singularPair R B).iCycles q).hom b0)
  obtain ⟨c1, hc1⟩ :=
    singularPairProj_surjective R C r (((singularPair R C).iCycles r).hom c0)
  have key : ((pairMap R (relativeShuffleSet (relativeShuffleSet A B) C)
        (relativeShuffleSet A (relativeShuffleSet B C)) (assocMap X Y Z)
        (assocMap_mapsTo A B C)).f (p + q + r)).hom'
      (((singularPairProj R (relativeShuffleSet (relativeShuffleSet A B) C)).f (p + q + r)).hom'
        (shuffleChain R (p + q) r (shuffleChain R p q a1 b1) c1)) =
      relCast R (congrArg (singularPair R (relativeShuffleSet A (relativeShuffleSet B C))).X
          (Nat.add_assoc p q r).symm)
        (((singularPairProj R (relativeShuffleSet A (relativeShuffleSet B C))).f (p + (q + r))).hom'
          (shuffleChain R p (q + r) a1 (shuffleChain R q r b1 c1))) := by
    rw [pairMap_proj_push R (relativeShuffleSet (relativeShuffleSet A B) C)
        (relativeShuffleSet A (relativeShuffleSet B C)) (assocMap X Y Z) (assocMap_mapsTo A B C)
        (p + q + r) _, push_assoc_shuffle R p q r a1 b1 c1,
      ← castChain_eq_cast R (X × (Y × Z)) (Nat.add_assoc p q r).symm _,
      singularPairProj_cast R (Nat.add_assoc p q r).symm _ _]
  apply (ModuleCat.mono_iff_injective
    ((singularPair R (relativeShuffleSet A (relativeShuffleSet B C))).iCycles (p + q + r))).mp
    inferInstance
  rw [relCast_iCycles_deg R _ (Nat.add_assoc p q r).symm _, cyclesMap_i_apply R _ _ _]
  simp only [LocalProduct.shuffleCycle_rep]
  rw [← ha1, ← hb1, ← hc1, relativeShuffle_proj R A B p q a1 b1,
    relativeShuffle_proj R B C q r b1 c1]
  simp only [map_smul, LinearMap.smul_apply]
  rw [relativeShuffle_proj R (relativeShuffleSet A B) C (p + q) r _ _,
    relativeShuffle_proj R A (relativeShuffleSet B C) p (q + r) _ _]
  simp only [map_smul]
  rw [key, smul_smul, smul_smul, ← pow_add, ← pow_add]
  have he : p * q + (p + q) * r = q * r + p * (q + r) := by ring
  rw [he]

/-! ### Descending the cross product through relabelings -/

/-- `relativeCross` commutes with a relabeling of the left-hand set: casting the input and
crossing equals crossing and casting the output (both are the descent of one bilinear map). -/
theorem relativeCross_cast_left {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    {S T : Set W} (C : Set Y) (p q : ℕ) (h : RelativeShuffleLeibniz R) (hST : S = T)
    (u : ↥((singularPair R S).homology p)) (v : ↥((singularPair R C).homology q)) :
    (LocalProduct.relativeCross R T C p q h)
        (relCast R (congrArg (fun s => (singularPair R s).homology p) hST) u) v =
      relCast R (congrArg (fun s => (singularPair R (relativeShuffleSet s C)).homology (p + q)) hST)
        ((LocalProduct.relativeCross R S C p q h) u v) := by
  subst hST
  rfl

/-- `relativeCross` commutes with a relabeling of the right-hand set. -/
theorem relativeCross_cast_right {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    (A : Set W) {S T : Set Y} (p q : ℕ) (h : RelativeShuffleLeibniz R) (hST : S = T)
    (u : ↥((singularPair R A).homology p)) (v : ↥((singularPair R S).homology q)) :
    (LocalProduct.relativeCross R A T p q h) u
        (relCast R (congrArg (fun s => (singularPair R s).homology q) hST) v) =
      relCast R (congrArg (fun s => (singularPair R (relativeShuffleSet A s)).homology (p + q)) hST)
        ((LocalProduct.relativeCross R A S p q h) u v) := by
  subst hST
  rfl

/-- Unfolding `pointCross` on a pure tensor: it is `relativeCross` followed by the
identification `pointShuffleSet`. -/
theorem pointCross_unfold (h : RelativeShuffleLeibniz R) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (x : X) (y : Y) (p q : ℕ) (a : pointH R x p) (b : pointH R y q) :
    pointCross R h x y p q (a ⊗ₜ[R] b) =
      relCast R (congrArg (fun S => (singularPair R S).homology (p + q)) (pointShuffleSet x y))
        (LocalProduct.relativeCross R {x}ᶜ {y}ᶜ p q h a b) := by
  rw [pointCross, TensorProduct.lift.tmul, pointCrossBilinear, postcomp2_apply]

/-! ### Associativity -/

/-- **Associativity of the point cross product** (Pardon, Remark 4.2.2).  Transporting the
left bracketing `(a × b) × c` through the associativity map `α : (X × Y) × Z → X × (Y × Z)`
gives the right bracketing `a × (b × c)`, up to the relabeling of total degree
`p + (q + r) = p + q + r`. -/
theorem pointCross_assoc (h : RelativeShuffleLeibniz R) {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (x : X) (y : Y) (z : Z)
    (p q r : ℕ) (a : pointH R x p) (b : pointH R y q) (c : pointH R z r)
    (α : C((X × Y) × Z, X × (Y × Z))) (hαeq : ∀ w, α w = (w.1.1, (w.1.2, w.2)))
    (hα : Set.MapsTo α {((x, y), z)}ᶜ {(x, (y, z))}ᶜ) :
    pointMap R ((x, y), z) (x, (y, z)) (p + q + r) α hα
        (pointCross R h (x, y) z (p + q) r (pointCross R h x y p q (a ⊗ₜ[R] b) ⊗ₜ[R] c)) =
      relCast R (congrArg (pointH R (x, (y, z))) (Nat.add_assoc p q r).symm)
        (pointCross R h x (y, z) p (q + r) (a ⊗ₜ[R] pointCross R h y z q r (b ⊗ₜ[R] c))) := by
  have hαmap : α = assocMap X Y Z := ContinuousMap.ext fun w => hαeq w
  subst hαmap
  obtain ⟨a0, rfl⟩ := LocalProduct.class_surjective (singularPair R ({x}ᶜ : Set X)) p a
  obtain ⟨b0, rfl⟩ := LocalProduct.class_surjective (singularPair R ({y}ᶜ : Set Y)) q b
  obtain ⟨c0, rfl⟩ := LocalProduct.class_surjective (singularPair R ({z}ᶜ : Set Z)) r c
  have h₁ : relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y) = ({(x, y)}ᶜ : Set (X × Y)) :=
    pointShuffleSet x y
  have h₄ : relativeShuffleSet ({y}ᶜ : Set Y) ({z}ᶜ : Set Z) = ({(y, z)}ᶜ : Set (Y × Z)) :=
    pointShuffleSet y z
  have h₃ : relativeShuffleSet ({x}ᶜ : Set X) ({(y, z)}ᶜ : Set (Y × Z))
      = ({(x, (y, z))}ᶜ : Set (X × (Y × Z))) := pointShuffleSet x (y, z)
  have h₂' : relativeShuffleSet ({(x, y)}ᶜ : Set (X × Y)) ({z}ᶜ : Set Z)
      = ({((x, y), z)}ᶜ : Set ((X × Y) × Z)) := pointShuffleSet (x, y) z
  have h₂ : relativeShuffleSet (relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) ({z}ᶜ : Set Z)
      = ({((x, y), z)}ᶜ : Set ((X × Y) × Z)) :=
    (congrArg (fun s => relativeShuffleSet s ({z}ᶜ : Set Z)) h₁).trans h₂'
  have h₃' : relativeShuffleSet ({x}ᶜ : Set X) (relativeShuffleSet ({y}ᶜ : Set Y) ({z}ᶜ : Set Z))
      = ({(x, (y, z))}ᶜ : Set (X × (Y × Z))) :=
    (congrArg (fun s => relativeShuffleSet ({x}ᶜ : Set X) s) h₄).trans h₃
  -- left bracketing
  rw [pointCross_rep R h x y p q a0 b0,
    pointCross_unfold R h (x, y) z (p + q) r _ _,
    relativeCross_cast_left R ({z}ᶜ : Set Z) (p + q) r h h₁ _ _,
    LocalProduct.relativeCross_rep R (relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y))
      ({z}ᶜ : Set Z) (p + q) r h _ c0,
    ← relCast_trans]
  have hi : (congrArg (fun s => (singularPair R (relativeShuffleSet s ({z}ᶜ : Set Z))).homology
        (p + q + r)) h₁).trans
      (congrArg (fun s => (singularPair R s).homology (p + q + r)) h₂')
      = congrArg (fun s => (singularPair R s).homology (p + q + r)) h₂ := rfl
  rw [hi]
  simp only [pointMap]
  rw [homologyMap_cast R h₂ h₃' (assocMap X Y Z)
      (assocMap_mapsTo ({x}ᶜ : Set X) ({y}ᶜ : Set Y) ({z}ᶜ : Set Z)) hα
      (p + q + r) _,
    homologyMap_homologyπ R _ _ _,
    assoc_cycles R h ({x}ᶜ : Set X) ({y}ᶜ : Set Y) ({z}ᶜ : Set Z) p q r a0 b0 c0,
    ← relCast_homologyπ_cast R _ (Nat.add_assoc p q r).symm _]
  -- right bracketing
  rw [pointCross_rep R h y z q r b0 c0,
    pointCross_unfold R h x (y, z) p (q + r) _ _,
    relativeCross_cast_right R ({x}ᶜ : Set X) p (q + r) h h₄ _ _,
    LocalProduct.relativeCross_rep R ({x}ᶜ : Set X) (relativeShuffleSet ({y}ᶜ : Set Y) ({z}ᶜ : Set Z))
      p (q + r) h _ _]
  -- both sides are now iterated relabelings of one class; compose them
  have h₃'H : (singularPair R (relativeShuffleSet ({x}ᶜ : Set X)
        (relativeShuffleSet ({y}ᶜ : Set Y) ({z}ᶜ : Set Z)))).homology (p + q + r)
      = (singularPair R ({(x, (y, z))}ᶜ : Set (X × (Y × Z)))).homology (p + q + r) :=
    congrArg (fun s => (singularPair R s).homology (p + q + r)) h₃'
  have eL : (singularPair R (relativeShuffleSet ({x}ᶜ : Set X)
        (relativeShuffleSet ({y}ᶜ : Set Y) ({z}ᶜ : Set Z)))).homology (p + (q + r))
      = (singularPair R (relativeShuffleSet ({x}ᶜ : Set X)
        (relativeShuffleSet ({y}ᶜ : Set Y) ({z}ᶜ : Set Z)))).homology (p + q + r) :=
    congrArg (fun n => (singularPair R (relativeShuffleSet ({x}ᶜ : Set X)
      (relativeShuffleSet ({y}ᶜ : Set Y) ({z}ᶜ : Set Z)))).homology n) (Nat.add_assoc p q r).symm
  have h₃H : (singularPair R (relativeShuffleSet ({x}ᶜ : Set X) ({(y, z)}ᶜ : Set (Y × Z)))).homology
        (p + (q + r))
      = (singularPair R ({(x, (y, z))}ᶜ : Set (X × (Y × Z)))).homology (p + (q + r)) :=
    congrArg (fun s => (singularPair R s).homology (p + (q + r))) h₃
  have h₄H : (singularPair R (relativeShuffleSet ({x}ᶜ : Set X)
        (relativeShuffleSet ({y}ᶜ : Set Y) ({z}ᶜ : Set Z)))).homology (p + (q + r))
      = (singularPair R (relativeShuffleSet ({x}ᶜ : Set X) ({(y, z)}ᶜ : Set (Y × Z)))).homology
        (p + (q + r)) :=
    congrArg (fun s => (singularPair R (relativeShuffleSet ({x}ᶜ : Set X) s)).homology (p + (q + r))) h₄
  have eR := congrArg (pointH R (x, (y, z))) (Nat.add_assoc p q r).symm
  calc relCast R h₃'H (relCast R eL
          (((singularPair R (relativeShuffleSet ({x}ᶜ : Set X)
            (relativeShuffleSet ({y}ᶜ : Set Y) ({z}ᶜ : Set Z)))).homologyπ (p + (q + r))).hom
            (LocalProduct.shuffleCycle R ({x}ᶜ : Set X)
              (relativeShuffleSet ({y}ᶜ : Set Y) ({z}ᶜ : Set Z)) p (q + r) h a0
              (LocalProduct.shuffleCycle R ({y}ᶜ : Set Y) ({z}ᶜ : Set Z) q r h b0 c0))))
      = relCast R (eL.trans h₃'H) _ := (relCast_trans R eL h₃'H _).symm
    _ = relCast R (h₄H.trans (h₃H.trans eR)) _ := rfl
    _ = relCast R eR (relCast R (h₄H.trans h₃H) _) := relCast_trans R (h₄H.trans h₃H) eR _
    _ = relCast R eR (relCast R h₃H (relCast R h₄H _)) :=
        congrArg (relCast R eR) (relCast_trans R h₄H h₃H _)

end ImplicitAtlas.Full.HA.Impl.PointCrossAssoc

end
