import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.SStar.Push

/-!
The maps (4.2.12) on the terms of the augmented complexes commute with the enlargement of the
atlas (Pardon, arXiv:1309.2370v6, (4.2.13), (4.2.14), (7.3.10)).
-/

open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ### Transport of degrees -/

theorem tensor_apply_cast {C D E : HA.ComplexOf R} (F : HA.tensorCx C D ⟶ E)
    {n n' i i' j j' : ℤ} (hn : n = n') (hi : i = i') (hj : j = j') (h : i + j = n)
    (h' : i' + j' = n') (a : C.X i) (b : D.X j) :
    (F.f n').hom (HA.tensorIn C D n' i' j' h' (HA.castX C hi a ⊗ₜ[R] HA.castX D hj b)) =
      HA.castX E hn ((F.f n).hom (HA.tensorIn C D n i j h (a ⊗ₜ[R] b))) := by
  subst hn hi hj
  rfl

theorem castX_extend_inv (K : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℤ) (p : ℕ) {k k' : ℤ}
    (h : (ImplicitAtlas.chainIndex m).f p = k) (h' : (ImplicitAtlas.chainIndex m).f p = k')
    (e : k = k') (v : K.X p) :
    HA.castX ((HA.regradeFunctor R m).obj K) e
        ((K.extendXIso (ImplicitAtlas.chainIndex m) h).inv v) =
      (K.extendXIso (ImplicitAtlas.chainIndex m) h').inv v := by
  subst e
  rfl

theorem regrade_map_inv {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) (m : ℤ) (p : ℕ)
    (k : ℤ) (h : (ImplicitAtlas.chainIndex m).f p = k) (v : C.X p) :
    (((HA.regradeFunctor R m).map f).f k).hom
        ((C.extendXIso (ImplicitAtlas.chainIndex m) h).inv v) =
      (D.extendXIso (ImplicitAtlas.chainIndex m) h).inv ((f.f p).hom v) := by
  have H := HomologicalComplex.extendMap_f f (ImplicitAtlas.chainIndex m) h
  refine (ConcreteCategory.congr_hom H _).trans ?_
  exact congrArg (fun z => (D.extendXIso (ImplicitAtlas.chainIndex m) h).inv ((f.f p).hom z))
    ((C.extendXIso (ImplicitAtlas.chainIndex m) h).inv_hom_id_apply v)

theorem regrade_eqToHom_inv (D : ChainComplex (ModuleCat.{0} R) ℕ) {m m' : ℤ} (e : m = m')
    (k : ℤ) (p : ℕ) (h : (ImplicitAtlas.chainIndex m).f p = k)
    (h' : (ImplicitAtlas.chainIndex m').f p = k)
    (hX : (HA.regradeFunctor R m).obj D = (HA.regradeFunctor R m').obj D) (v : D.X p) :
    ((eqToHom hX).f k).hom ((D.extendXIso (ImplicitAtlas.chainIndex m) h).inv v) =
      (D.extendXIso (ImplicitAtlas.chainIndex m') h').inv v := by
  subst e
  rfl

/-! ### The pushforward in the gradings of (4.2.7) -/

section Partial

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

theorem partialPush_of_unshifted (q : ℤ) (a : ℕ)
    (w : ((partialRel A R I J).obj (fullSupport X)).X (d + q))
    (v : (vectorChains R A.lab Finset.univ).X a)
    (h3 : (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))).f a = d + q)
    (h4 : (ImplicitAtlas.chainIndex (GA.dimE A.lab Finset.univ : ℤ)).f a = q)
    (hu : ((partialPushUnshifted A R I J).f (d + q)).hom w =
      ((vectorChains R A.lab Finset.univ).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) h3).inv v) :
    ((VA.partialPush A R I J).f q).hom w =
      ((vectorChains R A.lab Finset.univ).extendXIso
        (ImplicitAtlas.chainIndex (GA.dimE A.lab Finset.univ : ℤ)) h4).inv v := by
  have h4' : (GA.dimE A.lab Finset.univ : ℤ) - (a : ℤ) = q := h4
  have hq : q ≤ (GA.dimE A.lab Finset.univ : ℤ) := by omega
  obtain rfl : a = ((GA.dimE A.lab Finset.univ : ℤ) - q).toNat := by omega
  rw [partialPush_component A R I J q hq]
  have H := HomologicalComplex.extendMap_f (twistedObstruction A R I J)
    (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) h3
  have c := (ConcreteCategory.congr_hom H w).symm.trans hu
  have key : ∀ {M N : ModuleCat.{0} R} (e : M ≅ N) (z : N), e.hom.hom (e.inv.hom z) = z :=
    fun e z => e.inv_hom_id_apply z
  have c' := congrArg (fun z => (((vectorChains R A.lab Finset.univ).extendXIso
    (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) h3).hom).hom z) c
  simp only [ModuleCat.comp_apply] at c'
  have c'' := (key _ _).symm.trans (c'.trans (key _ v))
  exact congrArg (fun z => (((vectorChains R A.lab Finset.univ).extendXIso
    (ImplicitAtlas.chainIndex (GA.dimE A.lab Finset.univ : ℤ)) h4).inv).hom z) c''

theorem partialRel_eq_zero (q : ℤ) (hq : (GA.dimE A.lab Finset.univ : ℤ) < q)
    (w : ((partialRel A R I J).obj (fullSupport X)).X (d + q)) : w = 0 := by
  have h : Limits.IsZero (((partialRel A R I J).obj (fullSupport X)).X (d + q)) :=
    regrade_isZero_of_lt R _ _ _ (by omega)
  exact ConcreteCategory.congr_hom (h.eq_of_src (𝟙 _) 0) w

end Partial

/-! ### Enlargement -/

section Product

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {κ : Type} [DecidableEq κ] [Fintype κ] {e : ℤ} (Q : GA.Atlas Y κ e)
  (S : Set κ) [Fintype ↥S] (g : GA.RestrictionValid Q S) (J₁ J₂ : Finset ↥S) (hJ : J₁ ⊆ J₂)

/-- `adjoinRel_partialPush` in the gradings of (4.2.7). -/
theorem partialPush_adjoinRel (q : ℤ)
    (y : ((partialRel (Q.restrict S g) R J₁ J₂).obj (fullSupport Y)).X (e + q))
    (zc : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0) :
    ((VA.partialPush Q R (GA.upSet S J₁) (GA.upSet S J₂)).f q).hom
        (((adjoinRel Q R S g J₁ J₂ hJ (fullSupport Y)).f (e + q)).hom
          (HA.tensorIn ((partialRel (Q.restrict S g) R J₁ J₂).obj (fullSupport Y))
            (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
            (e + q) (e + q) 0 (add_zero _) (y ⊗ₜ[R] zc))) =
      ((vectorProduct R Q.lab S).f q).hom
        (HA.tensorIn (vectorMinus R (Q.lab.restrict S) Finset.univ)
          (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
          q q 0 (add_zero _)
          (((VA.partialPush (Q.restrict S g) R J₁ J₂).f q).hom y ⊗ₜ[R] zc)) := by
  by_cases hq : q ≤ (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ)
  swap
  · have h0 : y = 0 := partialRel_eq_zero (Q.restrict S g) J₁ J₂ q (lt_of_not_ge hq) y
    subst h0
    simp only [map_zero, TensorProduct.zero_tmul]
  have hdim := adjoin_dimE Q.lab S
  set p : ℕ := ((GA.dimE (Q.lab.restrict S) Finset.univ : ℤ) - q).toNat with hp
  set r : ℕ := GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ) with hr
  have hp' : (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ) - (p : ℤ) = q := by omega
  have h1 : (ImplicitAtlas.chainIndex
      (e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ))).f p = e + q := by
    show e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ) - (p : ℤ) = e + q
    omega
  have h2 : (ImplicitAtlas.chainIndex
      (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ)).f p = q := hp'
  have h3 : (ImplicitAtlas.chainIndex (e + (GA.dimE Q.lab Finset.univ : ℤ))).f (p + r) =
      e + q := by
    show e + (GA.dimE Q.lab Finset.univ : ℤ) - ((p + r : ℕ) : ℤ) = e + q
    omega
  have h4 : (ImplicitAtlas.chainIndex (GA.dimE Q.lab Finset.univ : ℤ)).f (p + r) = q := by
    show (GA.dimE Q.lab Finset.univ : ℤ) - ((p + r : ℕ) : ℤ) = q
    omega
  have h5 : (ImplicitAtlas.chainIndex (r : ℤ)).f r = 0 := by
    show (r : ℤ) - (r : ℤ) = 0
    omega
  have key : ∀ {M N : ModuleCat.{0} R} (i : M ≅ N) (z : M), i.inv.hom (i.hom.hom z) = z :=
    fun i z => i.hom_inv_id_apply z
  set x : (vectorChains R (Q.lab.restrict S) Finset.univ).X p :=
    (twistedObstruction (Q.restrict S g) R J₁ J₂).f p
      ((((twistedChains (Q.restrict S g) R J₁ J₂ (fullSupport Y)).extendXIso
        (ImplicitAtlas.chainIndex (e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ))) h1).hom).hom y)
    with hx
  set z0 : (vectorChains R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X r :=
    (((vectorChains R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).extendXIso
      (ImplicitAtlas.chainIndex (r : ℤ)) h5).hom).hom zc with hz0
  have hzc : (((vectorChains R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).extendXIso
      (ImplicitAtlas.chainIndex (r : ℤ)) h5).inv).hom z0 = zc := key _ zc
  -- the pushforward of `y` before enlarging
  have hy : ((partialPushUnshifted (Q.restrict S g) R J₁ J₂).f (e + q)).hom y =
      ((vectorChains R (Q.lab.restrict S) Finset.univ).extendXIso
        (ImplicitAtlas.chainIndex (e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ))) h1).inv x := by
    have H := HomologicalComplex.extendMap_f (twistedObstruction (Q.restrict S g) R J₁ J₂)
      (ImplicitAtlas.chainIndex (e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ))) h1
    exact ConcreteCategory.congr_hom H y
  have hy' : ((VA.partialPush (Q.restrict S g) R J₁ J₂).f q).hom y =
      ((vectorChains R (Q.lab.restrict S) Finset.univ).extendXIso
        (ImplicitAtlas.chainIndex (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ)) h2).inv x :=
    partialPush_of_unshifted (Q.restrict S g) J₁ J₂ q p y x h1 h2 hy
  rw [hy']
  -- the product of the two chains
  set v : (vectorChains R Q.lab Finset.univ).X (p + r) :=
    vectorChainProduct R Q.lab S p r x z0 with hv
  have hR : ((vectorProduct R Q.lab S).f q).hom
      (HA.tensorIn (vectorMinus R (Q.lab.restrict S) Finset.univ)
        (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
        q q 0 (add_zero _)
        ((((vectorChains R (Q.lab.restrict S) Finset.univ).extendXIso
          (ImplicitAtlas.chainIndex (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ)) h2).inv x) ⊗ₜ[R]
            zc)) =
      ((vectorChains R Q.lab Finset.univ).extendXIso
        (ImplicitAtlas.chainIndex (GA.dimE Q.lab Finset.univ : ℤ)) h4).inv v := by
    have hn : (GA.dimE Q.lab Finset.univ : ℤ) - ((p + r : ℕ) : ℤ) = q := h4
    have hi : (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ) - (p : ℤ) = q := hp'
    have hj : (r : ℤ) - (r : ℤ) = 0 := h5
    have T := tensor_apply_cast (vectorProduct R Q.lab S) hn hi hj
      (show (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ) - (p : ℤ) + ((r : ℤ) - (r : ℤ)) =
        (GA.dimE Q.lab Finset.univ : ℤ) - ((p + r : ℕ) : ℤ) by omega) (add_zero q)
      ((HA.regradeIso R (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ)
        (vectorChains R (Q.lab.restrict S) Finset.univ) p).inv x)
      ((HA.regradeIso R (r : ℤ)
        (vectorChains R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) r).inv z0)
    have a1 : HA.castX (vectorMinus R (Q.lab.restrict S) Finset.univ) hi
        ((HA.regradeIso R (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ)
          (vectorChains R (Q.lab.restrict S) Finset.univ) p).inv x) =
        ((vectorChains R (Q.lab.restrict S) Finset.univ).extendXIso
          (ImplicitAtlas.chainIndex (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ)) h2).inv x :=
      castX_extend_inv _ _ _ _ h2 hi x
    have a2 : HA.castX (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) hj
        ((HA.regradeIso R (r : ℤ)
          (vectorChains R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) r).inv z0) =
        zc :=
      (castX_extend_inv _ _ _ _ h5 hj z0).trans hzc
    rw [a1, a2] at T
    refine T.trans ?_
    have hvcp : ((vectorProduct R Q.lab S).f
        ((GA.dimE Q.lab Finset.univ : ℤ) - ((p + r : ℕ) : ℤ))).hom
          (HA.tensorIn (vectorMinus R (Q.lab.restrict S) Finset.univ)
            (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
            ((GA.dimE Q.lab Finset.univ : ℤ) - ((p + r : ℕ) : ℤ))
            ((GA.dimE (Q.lab.restrict S) Finset.univ : ℤ) - (p : ℤ))
            ((r : ℤ) - (r : ℤ)) (by omega)
            ((HA.regradeIso R (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ)
              (vectorChains R (Q.lab.restrict S) Finset.univ) p).inv x ⊗ₜ[R]
            (HA.regradeIso R (r : ℤ)
              (vectorChains R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) r).inv z0)) =
        (HA.regradeIso R (GA.dimE Q.lab Finset.univ : ℤ)
          (vectorChains R Q.lab Finset.univ) (p + r)).inv v :=
      (key (HA.regradeIso R (GA.dimE Q.lab Finset.univ : ℤ)
        (vectorChains R Q.lab Finset.univ) (p + r)) _).symm
    refine (congrArg (HA.castX (vectorMinus R Q.lab Finset.univ) hn) hvcp).trans ?_
    exact castX_extend_inv _ _ _ _ h4 hn v
  refine Eq.trans ?_ hR.symm
  refine partialPush_of_unshifted Q (GA.upSet S J₁) (GA.upSet S J₂) q (p + r) _ v h3 h4 ?_
  -- the enlargement commutes with the pushforward
  have H := adjoinRel_partialPush Q R S g J₁ J₂ hJ
    (show e + (GA.dimE Q.lab Finset.univ : ℤ) =
      e + (GA.dimE (Q.restrict S g).lab Finset.univ : ℤ) + (r : ℤ) by
        show _ = e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ) + (r : ℤ)
        omega)
  have H' := ConcreteCategory.congr_hom (congrArg (fun φ => φ.f (e + q)) H)
    (HA.tensorIn ((partialRel (Q.restrict S g) R J₁ J₂).obj (fullSupport Y))
      (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
      (e + q) (e + q) 0 (add_zero _) (y ⊗ₜ[R] zc))
  refine H'.trans ?_
  have M : ((HA.tensorMap (partialPushUnshifted (Q.restrict S g) R J₁ J₂)
      (𝟙 (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)))).f
        (e + q)).hom
      (HA.tensorIn ((partialRel (Q.restrict S g) R J₁ J₂).obj (fullSupport Y))
        (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
        (e + q) (e + q) 0 (add_zero _) (y ⊗ₜ[R] zc)) =
      HA.tensorIn _ _ (e + q) (e + q) 0 (add_zero _)
        (((partialPushUnshifted (Q.restrict S g) R J₁ J₂).f (e + q)).hom y ⊗ₜ[R] zc) :=
    HA.tensorMapAux_in _ _ _ _ _ _ _ _
  refine (congrArg (fun w => ((adjoinVectorAt R Q.lab S
    (e + (GA.dimE (Q.restrict S g).lab Finset.univ : ℤ)) (r : ℤ)
    (e + (GA.dimE Q.lab Finset.univ : ℤ)) (by
      show _ = e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ) + (r : ℤ)
      omega)).f (e + q)).hom w) (M.trans (by rw [hy]))).trans ?_
  have hn : e + (GA.dimE Q.lab Finset.univ : ℤ) - ((p + r : ℕ) : ℤ) = e + q := h3
  have hi : e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ) - (p : ℤ) = e + q := h1
  have hj : (r : ℤ) - (r : ℤ) = 0 := h5
  have hk : e + (GA.dimE Q.lab Finset.univ : ℤ) =
      e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ) + (r : ℤ) := by omega
  have T := tensor_apply_cast (adjoinVectorAt R Q.lab S
      (e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ)) (r : ℤ)
      (e + (GA.dimE Q.lab Finset.univ : ℤ)) hk) hn hi hj
    (show e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ) - (p : ℤ) + ((r : ℤ) - (r : ℤ)) =
      e + (GA.dimE Q.lab Finset.univ : ℤ) - ((p + r : ℕ) : ℤ) by omega) (add_zero (e + q))
    ((HA.regradeIso R (e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ))
      (vectorChains R (Q.lab.restrict S) Finset.univ) p).inv x)
    ((HA.regradeIso R (r : ℤ)
      (vectorChains R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) r).inv z0)
  have a1 : HA.castX ((HA.regradeFunctor R
        (e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ))).obj
          (vectorChains R (Q.lab.restrict S) Finset.univ)) hi
      ((HA.regradeIso R (e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ))
        (vectorChains R (Q.lab.restrict S) Finset.univ) p).inv x) =
      ((vectorChains R (Q.lab.restrict S) Finset.univ).extendXIso
        (ImplicitAtlas.chainIndex (e + (GA.dimE (Q.lab.restrict S) Finset.univ : ℤ))) h1).inv x :=
    castX_extend_inv _ _ _ _ h1 hi x
  have a2 : HA.castX (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) hj
      ((HA.regradeIso R (r : ℤ)
        (vectorChains R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) r).inv z0) =
      zc :=
    (castX_extend_inv _ _ _ _ h5 hj z0).trans hzc
  erw [a1, a2] at T
  refine T.trans ?_
  have Sh := adjoinVectorAt_shift R Q.lab S e hk (by omega) p r x z0
  have hs : HA.shiftSign R (e * ((r : ℤ) - (r : ℤ))) = 1 := by
    rw [sub_self, mul_zero]
    rfl
  erw [hs, one_smul] at Sh
  have Sh' := congrArg (fun w => (HA.regradeIso R (e + (GA.dimE Q.lab Finset.univ : ℤ))
    (vectorChains R Q.lab Finset.univ) (p + r)).inv.hom w) Sh
  have Sh'' := (key (HA.regradeIso R (e + (GA.dimE Q.lab Finset.univ : ℤ))
    (vectorChains R Q.lab Finset.univ) (p + r)) _).symm.trans Sh'
  refine (congrArg (HA.castX ((HA.regradeFunctor R (e + (GA.dimE Q.lab Finset.univ : ℤ))).obj
    (vectorChains R Q.lab Finset.univ)) hn) Sh'').trans ?_
  exact castX_extend_inv _ _ _ _ h3 hn v

end Product

/-! ### Enlargement along a map of atlases -/

section Transport

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ d} (φ : AtlasMap P Q)

theorem twisted_obstruction_transport (I J : Finset ι) (K L : Finset κ)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L) :
    twistedTransport φ I J K L hI hJ R ≫ twistedObstruction Q R K L =
      twistedObstruction P R I J ≫
        vectorChainsTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R := by
  unfold twistedTransport twistedObstruction vectorChainsTransport
  apply fixedTransport_natural
  unfold rawTransport rawObstruction
  dsimp only [originPairIso]
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr (fun p => rfl)

theorem partialPush_transport (I J : Finset ι) (K L : Finset κ)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L) (q : ℤ)
    (y : ((partialRel P R I J).obj (fullSupport X)).X (d + q)) :
    ((VA.partialPush Q R K L).f q).hom (((partialTransport φ I J K L hI hJ R).f (d + q)).hom y) =
      ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R).f q).hom
        (((VA.partialPush P R I J).f q).hom y) := by
  by_cases hq : q ≤ (GA.dimE P.lab Finset.univ : ℤ)
  swap
  · have h0 : y = 0 := partialRel_eq_zero P I J q (lt_of_not_ge hq) y
    subst h0
    simp only [map_zero]
  have hE : GA.dimE P.lab Finset.univ = GA.dimE Q.lab Finset.univ :=
    dimE_eq (φ.fin Finset.univ Finset.univ φ.mem_univ)
  have hE' : (GA.dimE P.lab Finset.univ : ℤ) = (GA.dimE Q.lab Finset.univ : ℤ) := by
    exact_mod_cast hE
  set p : ℕ := ((GA.dimE P.lab Finset.univ : ℤ) - q).toNat with hp
  have h1 : (ImplicitAtlas.chainIndex (d + (GA.dimE P.lab Finset.univ : ℤ))).f p = d + q := by
    show d + (GA.dimE P.lab Finset.univ : ℤ) - (p : ℤ) = d + q
    omega
  have h2 : (ImplicitAtlas.chainIndex (GA.dimE P.lab Finset.univ : ℤ)).f p = q := by
    show (GA.dimE P.lab Finset.univ : ℤ) - (p : ℤ) = q
    omega
  have h3 : (ImplicitAtlas.chainIndex (d + (GA.dimE Q.lab Finset.univ : ℤ))).f p = d + q := by
    show d + (GA.dimE Q.lab Finset.univ : ℤ) - (p : ℤ) = d + q
    omega
  have h4 : (ImplicitAtlas.chainIndex (GA.dimE Q.lab Finset.univ : ℤ)).f p = q := by
    show (GA.dimE Q.lab Finset.univ : ℤ) - (p : ℤ) = q
    omega
  have key : ∀ {M N : ModuleCat.{0} R} (i : M ≅ N) (z : M), i.inv.hom (i.hom.hom z) = z :=
    fun i z => i.hom_inv_id_apply z
  obtain ⟨y0, rfl⟩ : ∃ y0, y = (((twistedChains P R I J (fullSupport X)).extendXIso
      (ImplicitAtlas.chainIndex (d + (GA.dimE P.lab Finset.univ : ℤ))) h1).inv).hom y0 :=
    ⟨_, (key _ y).symm⟩
  have a1 : ((partialPushUnshifted P R I J).f (d + q)).hom
      ((((twistedChains P R I J (fullSupport X)).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE P.lab Finset.univ : ℤ))) h1).inv).hom y0) =
      ((vectorChains R P.lab Finset.univ).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE P.lab Finset.univ : ℤ))) h1).inv
          (((twistedObstruction P R I J).f p).hom y0) :=
    regrade_map_inv _ _ p (d + q) h1 y0
  have a2 : ((partialTransport φ I J K L hI hJ R).f (d + q)).hom
      ((((twistedChains P R I J (fullSupport X)).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE P.lab Finset.univ : ℤ))) h1).inv).hom y0) =
      (((twistedChains Q R K L (fullSupport Y)).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE Q.lab Finset.univ : ℤ))) h3).inv).hom
          (((twistedTransport φ I J K L hI hJ R).f p).hom y0) := by
    have b := regrade_map_inv (twistedTransport φ I J K L hI hJ R)
      (d + (GA.dimE P.lab Finset.univ : ℤ)) p (d + q) h1 y0
    refine (congrArg _ b).trans ?_
    exact regrade_eqToHom_inv _ φ.total_eq (d + q) p h1 h3 _ _
  have a3 : ((partialPushUnshifted Q R K L).f (d + q)).hom
      ((((twistedChains Q R K L (fullSupport Y)).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE Q.lab Finset.univ : ℤ))) h3).inv).hom
          (((twistedTransport φ I J K L hI hJ R).f p).hom y0)) =
      ((vectorChains R Q.lab Finset.univ).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE Q.lab Finset.univ : ℤ))) h3).inv
          (((twistedObstruction Q R K L).f p).hom
            (((twistedTransport φ I J K L hI hJ R).f p).hom y0)) :=
    regrade_map_inv _ _ p (d + q) h3 _
  rw [a2, partialPush_of_unshifted Q K L q p _ _ h3 h4 a3,
    partialPush_of_unshifted P I J q p _ _ h1 h2 a1]
  have b := regrade_map_inv
    (vectorChainsTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R)
    (GA.dimE P.lab Finset.univ : ℤ) p q h2 (((twistedObstruction P R I J).f p).hom y0)
  have c := regrade_eqToHom_inv
    (vectorChains R Q.lab Finset.univ) hE' q p h2 h4
    (congrArg (fun k : ℕ => (HA.regradeFunctor R (k : ℤ)).obj (vectorChains R Q.lab Finset.univ)) hE)
    (((vectorChainsTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R).f p).hom
      (((twistedObstruction P R I J).f p).hom y0))
  refine Eq.trans ?_ ((congrArg _ b).trans c).symm
  have n := ConcreteCategory.congr_hom
    (congrArg (fun ψ => ψ.f p) (twisted_obstruction_transport (R := R) φ I J K L hI hJ)) y0
  exact congrArg (fun z => (((vectorChains R Q.lab Finset.univ).extendXIso
    (ImplicitAtlas.chainIndex (GA.dimE Q.lab Finset.univ : ℤ)) h4).inv).hom z) n

theorem virtualTransport_flag (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R) (p : ℕ) (q : ℤ)
    (σ : HA.BarFlag (Finset ι) p)
    (y : (HA.flagValue (relDiagram P R hP (fullSupport X)) σ).X (q + (p : ℤ))) :
    ((virtualTransport φ R hP hQ).f q).hom
        (HA.flagSumIn (relDiagram P R hP (fullSupport X)) p q
          (HA.flagIn (relDiagram P R hP (fullSupport X)) p (q + (p : ℤ)) σ y)) =
      HA.flagSumIn (relDiagram Q R hQ (fullSupport Y)) p q
        (HA.flagIn (relDiagram Q R hQ (fullSupport Y)) p (q + (p : ℤ))
          (pushFlag φ.intervalEmb φ.intervalEmb.strictMono σ)
          (((partialTransport φ (σ 0) (σ (Fin.last p)) (φ.intervalEmb (σ 0))
            (φ.intervalEmb (σ (Fin.last p))) (φ.mem_intervalEmb _) (φ.mem_intervalEmb _) R).f
              (q + (p : ℤ))).hom y)) := by
  change reindexSum φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ (fullSupport Y)) q
    (HA.flagSumMap (relDiagramTransport φ R hP hQ) q
      (HA.flagSumIn (relDiagram P R hP (fullSupport X)) p q
        (HA.flagIn (relDiagram P R hP (fullSupport X)) p (q + (p : ℤ)) σ y))) = _
  rw [HA.flagSumMap_in, HA.flagColumnMap_in]
  refine (reindexSum_in _ _ _ q p _).trans ?_
  exact congrArg _ (reindexColumn_in _ _ _ p _ σ _)

end Transport

/-! ### Enlargement commutes with (4.2.12) -/

theorem virtualPush_flag_zero {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (h : GA.UnitsAt A.lab R)
    (σ : HA.BarFlag (Finset ι) 0) (q : ℤ)
    (x : (HA.flagValue (relDiagram A R h (fullSupport X)) σ).X (d + q + ((0 : ℕ) : ℤ))) :
    ((VA.virtualPush A R h).f q).hom (HA.flagSumIn (relDiagram A R h (fullSupport X)) 0 (d + q)
        (HA.flagIn (relDiagram A R h (fullSupport X)) 0 (d + q + ((0 : ℕ) : ℤ)) σ x)) =
      transitionWeight A.lab R h (σ 0) ∅ •
        ((VA.partialPush A R (σ 0) (σ (Fin.last 0))).f q).hom
          (HA.castX ((partialRel A R (σ 0) (σ (Fin.last 0))).obj (fullSupport X))
            (show d + q + ((0 : ℕ) : ℤ) = d + q by simp) x) := by
  obtain ⟨I, rfl⟩ : ∃ I, σ = HA.vertexFlag I := ⟨σ 0, eq_vertexFlag σ⟩
  exact virtualPush_flag_vertex A h I q x

section Enlarge

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  (P : GA.Atlas X ι d) (Q : GA.Atlas Y κ e) (S : Set κ) [Fintype ↥S]
  (g : GA.RestrictionValid Q S) (φ : AtlasMap P (Q.restrict S g))

theorem virtualPush_enlarge (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
    (zc : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).d 0 1).hom
      zc = 0)
    (q m : ℤ) (hm : m = d + q) (hm' : m = e + q)
    (x : ((virtualRel P R hP).obj (fullSupport X)).X m) :
    ((VA.virtualPush Q R hQ).f q).hom
        (HA.castX ((virtualRel Q R hQ).obj (fullSupport Y)) hm'
          (((virtualTransport φ R hP (adjoinUnits Q R S g hQ) ≫ tensorCycle _ _ zc hz ≫
            extendVirtualRel Q R hQ S g (adjoinUnits Q R S g hQ) (fullSupport Y)).f m).hom x)) =
      ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R ≫
          tensorCycle _ _ zc hz ≫ vectorProduct R Q.lab S).f q).hom
        (((VA.virtualPush P R hP).f q).hom
          (HA.castX ((virtualRel P R hP).obj (fullSupport X)) hm x)) := by
  obtain rfl : d = e := φ.dim_eq
  subst hm
  refine LinearMap.congr_fun (f := ((VA.virtualPush Q R hQ).f q).hom ∘ₗ
      ((virtualTransport φ R hP (adjoinUnits Q R S g hQ) ≫ tensorCycle _ _ zc hz ≫
        extendVirtualRel Q R hQ S g (adjoinUnits Q R S g hQ) (fullSupport Y)).f (d + q)).hom)
    (g := ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R ≫
        tensorCycle _ _ zc hz ≫ vectorProduct R Q.lab S).f q).hom ∘ₗ
      ((VA.virtualPush P R hP).f q).hom) (flagSum_ext _ _ _ _ ?_) x
  intro p σ y
  set τ : HA.BarFlag (Finset κ) p :=
    extendFlag S (pushFlag φ.intervalEmb φ.intervalEmb.strictMono σ) with hτ
  set w := ((adjoinRel Q R S g (φ.intervalEmb (σ 0)) (φ.intervalEmb (σ (Fin.last p)))
      (φ.intervalEmb.monotone (σ.monotone (Fin.zero_le _))) (fullSupport Y)).f
        (d + q + (p : ℤ))).hom
    (HA.tensorIn ((partialRel (Q.restrict S g) R (φ.intervalEmb (σ 0))
        (φ.intervalEmb (σ (Fin.last p)))).obj (fullSupport Y))
      (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
      (d + q + (p : ℤ)) (d + q + (p : ℤ)) 0 (add_zero _)
      (((partialTransport φ (σ 0) (σ (Fin.last p)) (φ.intervalEmb (σ 0))
        (φ.intervalEmb (σ (Fin.last p))) (φ.mem_intervalEmb _) (φ.mem_intervalEmb _) R).f
          (d + q + (p : ℤ))).hom y ⊗ₜ[R] zc)) with hw
  have H1 : ((virtualTransport φ R hP (adjoinUnits Q R S g hQ) ≫ tensorCycle _ _ zc hz ≫
        extendVirtualRel Q R hQ S g (adjoinUnits Q R S g hQ) (fullSupport Y)).f (d + q)).hom
      (HA.flagSumIn (relDiagram P R hP (fullSupport X)) p (d + q)
        (HA.flagIn (relDiagram P R hP (fullSupport X)) p (d + q + (p : ℤ)) σ y)) =
      HA.flagSumIn (relDiagram Q R hQ (fullSupport Y)) p (d + q)
        (HA.flagIn (relDiagram Q R hQ (fullSupport Y)) p (d + q + (p : ℤ)) τ w) := by
    change ((extendVirtualRel Q R hQ S g (adjoinUnits Q R S g hQ) (fullSupport Y)).f (d + q)).hom
      (HA.tensorIn ((virtualRel (Q.restrict S g) R (adjoinUnits Q R S g hQ)).obj (fullSupport Y))
        (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
        (d + q) (d + q) 0 (add_zero _)
        (((virtualTransport φ R hP (adjoinUnits Q R S g hQ)).f (d + q)).hom
          (HA.flagSumIn (relDiagram P R hP (fullSupport X)) p (d + q)
            (HA.flagIn (relDiagram P R hP (fullSupport X)) p (d + q + (p : ℤ)) σ y)) ⊗ₜ[R] zc)) = _
    rw [virtualTransport_flag φ hP (adjoinUnits Q R S g hQ) p (d + q) σ y]
    exact extendVirtualRel_flag Q R hQ S g (adjoinUnits Q R S g hQ) (fullSupport Y)
      (d + q) (d + q) 0 (add_zero _) p _ _ zc
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  refine (congrArg ((VA.virtualPush Q R hQ).f q).hom H1).trans ?_
  clear H1
  cases p with
  | succ p =>
    refine (virtualPush_positive Q R hQ q p _).trans ?_
    refine Eq.trans ?_ (congrArg
      ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R ≫
        tensorCycle _ _ zc hz ≫ vectorProduct R Q.lab S).f q).hom
      (virtualPush_positive P R hP q p _)).symm
    exact (map_zero _).symm
  | zero =>
    refine (virtualPush_flag_zero Q hQ τ q w).trans ?_
    refine Eq.trans ?_ (congrArg
      ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R ≫
        tensorCycle _ _ zc hz ≫ vectorProduct R Q.lab S).f q).hom
      (virtualPush_flag_zero P hP σ q y)).symm
    rw [map_smul]
    have hweight : transitionWeight Q.lab R hQ (τ 0) ∅ =
        transitionWeight P.lab R hP (σ 0) ∅ := by
      have h1 := transitionWeight_transport φ R hP (adjoinUnits Q R S g hQ) (σ 0) ∅
        (φ.intervalEmb (σ 0)) ∅ (φ.mem_intervalEmb _) (by simp)
      have h2 := adjoinWeight Q R S g hQ (φ.intervalEmb (σ 0)) ∅
      have h3 : GA.upSet S (∅ : Finset ↥S) = (∅ : Finset κ) := by
        simp [GA.upSet]
      rw [h3] at h2
      exact (h1.trans h2).symm
    rw [hweight]
    refine congrArg (fun z => transitionWeight P.lab R hP (σ 0) ∅ • z) ?_
    have hn : d + q + ((0 : ℕ) : ℤ) = d + q := by simp
    have C : ∀ (n : ℤ) (h : n = d + q)
        (y : ((partialRel P R (σ 0) (σ (Fin.last 0))).obj (fullSupport X)).X n),
        HA.castX ((partialRel Q R (τ 0) (τ (Fin.last 0))).obj (fullSupport Y)) h
          (((adjoinRel Q R S g (φ.intervalEmb (σ 0)) (φ.intervalEmb (σ (Fin.last 0)))
            (φ.intervalEmb.monotone (σ.monotone (Fin.zero_le _))) (fullSupport Y)).f n).hom
            (HA.tensorIn ((partialRel (Q.restrict S g) R (φ.intervalEmb (σ 0))
                (φ.intervalEmb (σ (Fin.last 0)))).obj (fullSupport Y))
              (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
              n n 0 (add_zero _)
              (((partialTransport φ (σ 0) (σ (Fin.last 0)) (φ.intervalEmb (σ 0))
                (φ.intervalEmb (σ (Fin.last 0))) (φ.mem_intervalEmb _)
                (φ.mem_intervalEmb _) R).f n).hom y ⊗ₜ[R] zc))) =
        ((adjoinRel Q R S g (φ.intervalEmb (σ 0)) (φ.intervalEmb (σ (Fin.last 0)))
            (φ.intervalEmb.monotone (σ.monotone (Fin.zero_le _))) (fullSupport Y)).f (d + q)).hom
          (HA.tensorIn ((partialRel (Q.restrict S g) R (φ.intervalEmb (σ 0))
              (φ.intervalEmb (σ (Fin.last 0)))).obj (fullSupport Y))
            (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
            (d + q) (d + q) 0 (add_zero _)
            (((partialTransport φ (σ 0) (σ (Fin.last 0)) (φ.intervalEmb (σ 0))
              (φ.intervalEmb (σ (Fin.last 0))) (φ.mem_intervalEmb _)
              (φ.mem_intervalEmb _) R).f (d + q)).hom
                (HA.castX ((partialRel P R (σ 0) (σ (Fin.last 0))).obj (fullSupport X)) h y)
              ⊗ₜ[R] zc)) := by
      intro n h y
      subst h
      rfl
    refine (congrArg ((VA.partialPush Q R (τ 0) (τ (Fin.last 0))).f q).hom (C _ hn y)).trans ?_
    refine (partialPush_adjoinRel Q S g (φ.intervalEmb (σ 0)) (φ.intervalEmb (σ (Fin.last 0)))
      (φ.intervalEmb.monotone (σ.monotone (Fin.zero_le _))) q _ zc).trans ?_
    exact congrArg (fun z => ((vectorProduct R Q.lab S).f q).hom
        (HA.tensorIn (vectorMinus R (Q.lab.restrict S) Finset.univ)
          (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
          q q 0 (add_zero _) (z ⊗ₜ[R] zc)))
      (partialPush_transport (Q := Q.restrict S g) φ (σ 0) (σ (Fin.last 0)) _ _ _ _ q _)

end Enlarge

end ImplicitAtlas.Full.FA.AugmentedCoherence
