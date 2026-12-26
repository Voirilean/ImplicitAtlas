import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Homology
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Exactness of mapping cones: transport along quasi-isomorphisms, short exact
sequences and changes of the regrading degree.
-/

open CategoryTheory Limits
noncomputable section

namespace ImplicitAtlas.Full.VA.PartialPurity

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof

set_option maxHeartbeats 1000000

variable {R : Type} [CommRing R]

section Cone

variable {V T V' T' : CochainComplex (ModuleCat.{0} R) ℤ} {u : V ⟶ T} {u' : V' ⟶ T'}

theorem comm_apply {A B : CochainComplex (ModuleCat.{0} R) ℤ} (f : A ⟶ B) (i j : ℤ)
    (x : A.X i) : B.d i j (f.f i x) = f.f j (A.d i j x) := by
  rw [← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply]

theorem d_d_apply (A : CochainComplex (ModuleCat.{0} R) ℤ) (i j k : ℤ) (x : A.X i) :
    A.d j k (A.d i j x) = 0 := by
  rw [← ModuleCat.comp_apply, A.d_comp_d]
  rfl

theorem sq_apply {A B C D : CochainComplex (ModuleCat.{0} R) ℤ} (a : A ⟶ B) (v : B ⟶ D)
    (w : A ⟶ C) (b : C ⟶ D) (h : a ≫ v = w ≫ b) (i : ℤ) (x : A.X i) :
    v.f i (a.f i x) = b.f i (w.f i x) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, h]

theorem surj_of_bij' {A B : CochainComplex (ModuleCat.{0} R) ℤ} (f : A ⟶ B) (m n : ℤ)
    (hm : m + 1 = n) (h : Function.Bijective (HomologicalComplex.homologyMap f n))
    (w : B.X n) (hw : B.d n (n + 1) w = 0) :
    ∃ u : A.X n, A.d n (n + 1) u = 0 ∧ ∃ v : B.X m, f.f n u = w + B.d m n v := by
  obtain rfl : m = n - 1 := by omega
  exact surj_of_bijective f n h w hw

theorem inj_of_bij' {A B : CochainComplex (ModuleCat.{0} R) ℤ} (f : A ⟶ B) (m n : ℤ)
    (hm : m + 1 = n) (h : Function.Bijective (HomologicalComplex.homologyMap f n))
    (u : A.X n) (hu : A.d n (n + 1) u = 0) (hv : ∃ v : B.X m, B.d m n v = f.f n u) :
    ∃ v : A.X m, A.d m n v = u := by
  obtain rfl : m = n - 1 := by omega
  exact inj_of_bijective f n h u hu hv

/-- Exactness of the cone of `u'` at `q` gives exactness of the cone of `u` at `q`,
for a commutative square whose vertical maps are quasi-isomorphisms. -/
theorem ex_cone_of_square (a : V' ⟶ V) (b : T' ⟶ T) (h : a ≫ u = u' ≫ b)
    (ha : ∀ n, Function.Bijective (HomologicalComplex.homologyMap a n))
    (hb : ∀ n, Function.Bijective (HomologicalComplex.homologyMap b n))
    (q : ℤ) (hx : Ex (HA.cone u') q) : Ex (HA.cone u) q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by ring⟩
  refine Ex_of_succ _ r fun z hz => ?_
  obtain ⟨x, y⟩ := (z : V.X (r + 1 + 1) × T.X (r + 1))
  have hz' := (cone_d_apply u (r + 1) x y).symm.trans hz
  have h1 : V.d (r + 1 + 1) (r + 1 + 1 + 1) x = 0 := neg_eq_zero.1 (congrArg Prod.fst hz')
  have h2 : u.f (r + 1 + 1) x + T.d (r + 1) (r + 1 + 1) y = 0 := congrArg Prod.snd hz'
  obtain ⟨x', hx', v, hv⟩ := surj_of_bij' a (r + 1) (r + 1 + 1) rfl (ha _) x h1
  have hux : b.f (r + 1 + 1) (u'.f (r + 1 + 1) x') =
      T.d (r + 1) (r + 1 + 1) (u.f (r + 1) v - y) := by
    rw [← sq_apply a u u' b h, hv, map_add, map_sub, ← comm_apply u,
      eq_neg_of_add_eq_zero_left h2]
    abel
  obtain ⟨w', hw'⟩ := inj_of_bij' b (r + 1) (r + 1 + 1) rfl (hb _) _
    (by rw [comm_apply, hx', map_zero]) ⟨_, hux.symm⟩
  have hcyc1 : (HA.cone u').d (r + 1) (r + 1 + 1)
      ((x', -w') : V'.X (r + 1 + 1) × T'.X (r + 1)) = 0 := by
    refine (cone_d_apply u' (r + 1) x' (-w')).trans (Prod.ext ?_ ?_)
    · show -(V'.d (r + 1 + 1) (r + 1 + 1 + 1) x') = 0
      rw [hx', neg_zero]
    · show u'.f (r + 1 + 1) x' + T'.d (r + 1) (r + 1 + 1) (-w') = 0
      rw [map_neg, hw', add_neg_cancel]
  obtain ⟨p, hp⟩ := ex_get hx r (r + 1 + 1) rfl rfl _ hcyc1
  obtain ⟨c', e'⟩ := (p : V'.X (r + 1) × T'.X r)
  have hp' := (cone_d_apply u' r c' e').symm.trans hp
  have hc1 : -(V'.d (r + 1) (r + 1 + 1) c') = x' := congrArg Prod.fst hp'
  have he1 : u'.f (r + 1) c' + T'.d r (r + 1) e' = -w' := congrArg Prod.snd hp'
  have hcyc2 : T.d (r + 1) (r + 1 + 1) (y - u.f (r + 1) v + b.f (r + 1) w') = 0 := by
    rw [map_add, map_sub, comm_apply b, hw', ← sq_apply a u u' b h, hv, map_add,
      ← comm_apply u, eq_neg_of_add_eq_zero_right h2]
    abel
  obtain ⟨t', ht', s, hs⟩ := surj_of_bij' b r (r + 1) rfl (hb _) _ hcyc2
  have hcyc3 : (HA.cone u').d (r + 1) (r + 1 + 1)
      ((0, t') : V'.X (r + 1 + 1) × T'.X (r + 1)) = 0 := by
    refine (cone_d_apply u' (r + 1) 0 t').trans (Prod.ext ?_ ?_)
    · show -(V'.d (r + 1 + 1) (r + 1 + 1 + 1) 0) = 0
      rw [map_zero, neg_zero]
    · show u'.f (r + 1 + 1) 0 + T'.d (r + 1) (r + 1 + 1) t' = 0
      rw [map_zero, ht', add_zero]
  obtain ⟨p2, hp2⟩ := ex_get hx r (r + 1 + 1) rfl rfl _ hcyc3
  obtain ⟨c'', e''⟩ := (p2 : V'.X (r + 1) × T'.X r)
  have hp2' := (cone_d_apply u' r c'' e'').symm.trans hp2
  have hc2 : -(V'.d (r + 1) (r + 1 + 1) c'') = 0 := congrArg Prod.fst hp2'
  have he2 : u'.f (r + 1) c'' + T'.d r (r + 1) e'' = t' := congrArg Prod.snd hp2'
  refine ⟨((a.f (r + 1) c' + a.f (r + 1) c'' + v, b.f r e' + b.f r e'' - s) :
    V.X (r + 1) × T.X r), (cone_d_apply u r _ _).trans (Prod.ext ?_ ?_)⟩
  · show -(V.d (r + 1) (r + 1 + 1) (a.f (r + 1) c' + a.f (r + 1) c'' + v)) = x
    rw [map_add, map_add, comm_apply a, comm_apply a, neg_eq_iff_eq_neg.1 hc1,
      neg_eq_zero.1 hc2, map_zero, add_zero, map_neg, hv]
    abel
  · show u.f (r + 1) (a.f (r + 1) c' + a.f (r + 1) c'' + v) +
      T.d r (r + 1) (b.f r e' + b.f r e'' - s) = y
    have k1 : b.f (r + 1) (u'.f (r + 1) c') + b.f (r + 1) (T'.d r (r + 1) e') =
        -(b.f (r + 1) w') := by rw [← map_add, he1, map_neg]
    have k2 : b.f (r + 1) (u'.f (r + 1) c'') + b.f (r + 1) (T'.d r (r + 1) e'') =
        b.f (r + 1) t' := by rw [← map_add, he2]
    rw [map_add, map_add, map_sub, map_add, sq_apply a u u' b h, sq_apply a u u' b h,
      comm_apply b, comm_apply b]
    rw [hs] at k2
    rw [eq_sub_of_add_eq k1, eq_sub_of_add_eq k2]
    abel

/-- Exactness of the cone of the middle term of a short exact sequence of arrows. -/
theorem ex_cone_of_ses {VP TP VB TB : CochainComplex (ModuleCat.{0} R) ℤ} {uP : VP ⟶ TP}
    {uB : VB ⟶ TB} (iV : VP ⟶ V) (iT : TP ⟶ T) (pV : V ⟶ VB) (pT : T ⟶ TB)
    (hi : iV ≫ u = uP ≫ iT) (hp : pV ≫ uB = u ≫ pT)
    (injV : ∀ n, Function.Injective (iV.f n)) (injT : ∀ n, Function.Injective (iT.f n))
    (surV : ∀ n, Function.Surjective (pV.f n)) (surT : ∀ n, Function.Surjective (pT.f n))
    (exV : ∀ n x, pV.f n x = 0 → ∃ x0, iV.f n x0 = x)
    (exT : ∀ n x, pT.f n x = 0 → ∃ x0, iT.f n x0 = x)
    (ivp : ∀ n x, pV.f n (iV.f n x) = 0)
    (q : ℤ) (hP : Ex (HA.cone uP) q) (hB : Ex (HA.cone uB) q) : Ex (HA.cone u) q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by ring⟩
  refine Ex_of_succ _ r fun z hz => ?_
  obtain ⟨x, y⟩ := (z : V.X (r + 1 + 1) × T.X (r + 1))
  have hz' := (cone_d_apply u (r + 1) x y).symm.trans hz
  have h1 : V.d (r + 1 + 1) (r + 1 + 1 + 1) x = 0 := neg_eq_zero.1 (congrArg Prod.fst hz')
  have h2 : u.f (r + 1 + 1) x + T.d (r + 1) (r + 1 + 1) y = 0 := congrArg Prod.snd hz'
  have hcycB : (HA.cone uB).d (r + 1) (r + 1 + 1)
      ((pV.f _ x, pT.f _ y) : VB.X (r + 1 + 1) × TB.X (r + 1)) = 0 := by
    refine (cone_d_apply uB (r + 1) _ _).trans (Prod.ext ?_ ?_)
    · show -(VB.d (r + 1 + 1) (r + 1 + 1 + 1) (pV.f _ x)) = 0
      rw [comm_apply, h1, map_zero, neg_zero]
    · show uB.f (r + 1 + 1) (pV.f _ x) + TB.d (r + 1) (r + 1 + 1) (pT.f _ y) = 0
      rw [sq_apply pV uB u pT hp, comm_apply, ← map_add, h2, map_zero]
  obtain ⟨w, hw⟩ := ex_get hB r (r + 1 + 1) rfl rfl _ hcycB
  obtain ⟨cb, eb⟩ := (w : VB.X (r + 1) × TB.X r)
  have hw' := (cone_d_apply uB r cb eb).symm.trans hw
  have hcb : -(VB.d (r + 1) (r + 1 + 1) cb) = pV.f _ x := congrArg Prod.fst hw'
  have heb : uB.f (r + 1) cb + TB.d r (r + 1) eb = pT.f _ y := congrArg Prod.snd hw'
  obtain ⟨c, rfl⟩ := surV _ cb
  obtain ⟨e, rfl⟩ := surT _ eb
  obtain ⟨xP, hxP⟩ := exV (r + 1 + 1) (x + V.d (r + 1) (r + 1 + 1) c) (by
    rw [map_add, ← hcb, comm_apply, neg_add_cancel])
  obtain ⟨yP, hyP⟩ := exT (r + 1) (y - u.f (r + 1) c - T.d r (r + 1) e) (by
    rw [map_sub, map_sub, ← heb, sq_apply pV uB u pT hp, comm_apply pT]
    abel)
  have hcycP : (HA.cone uP).d (r + 1) (r + 1 + 1)
      ((xP, yP) : VP.X (r + 1 + 1) × TP.X (r + 1)) = 0 := by
    refine (cone_d_apply uP (r + 1) _ _).trans (Prod.ext ?_ ?_)
    · show -(VP.d (r + 1 + 1) (r + 1 + 1 + 1) xP) = 0
      refine neg_eq_zero.2 (injV _ ?_)
      rw [← comm_apply iV, hxP, map_add, h1, d_d_apply, add_zero, map_zero]
    · show uP.f (r + 1 + 1) xP + TP.d (r + 1) (r + 1 + 1) yP = 0
      refine injT _ ?_
      rw [map_add, map_zero, ← sq_apply iV u uP iT hi, ← comm_apply iT, hxP, hyP,
        map_add, map_sub, map_sub, d_d_apply, sub_zero, ← comm_apply u]
      rw [eq_neg_of_add_eq_zero_left h2]
      abel
  obtain ⟨p, hp2⟩ := ex_get hP r (r + 1 + 1) rfl rfl _ hcycP
  obtain ⟨cP, eP⟩ := (p : VP.X (r + 1) × TP.X r)
  have hp' := (cone_d_apply uP r cP eP).symm.trans hp2
  have hcP : -(VP.d (r + 1) (r + 1 + 1) cP) = xP := congrArg Prod.fst hp'
  have heP : uP.f (r + 1) cP + TP.d r (r + 1) eP = yP := congrArg Prod.snd hp'
  refine ⟨((c + iV.f (r + 1) cP, e + iT.f r eP) : V.X (r + 1) × T.X r),
    (cone_d_apply u r _ _).trans (Prod.ext ?_ ?_)⟩
  · show -(V.d (r + 1) (r + 1 + 1) (c + iV.f (r + 1) cP)) = x
    rw [map_add, comm_apply iV, neg_eq_iff_eq_neg.1 hcP, map_neg, hxP]
    abel
  · show u.f (r + 1) (c + iV.f (r + 1) cP) + T.d r (r + 1) (e + iT.f r eP) = y
    have k : iT.f (r + 1) (uP.f (r + 1) cP) + iT.f (r + 1) (TP.d r (r + 1) eP) =
        y - u.f (r + 1) c - T.d r (r + 1) e := by rw [← map_add, heP, hyP]
    rw [map_add, map_add, sq_apply iV u uP iT hi, comm_apply iT]
    rw [eq_sub_of_add_eq k]
    abel

/-- Transport of cone exactness along degree shifting isomorphisms. -/
theorem ex_cone_shift (j : ℤ) (φ : ∀ i i', i + j = i' → V.X i ≃ₗ[R] V'.X i')
    (ψ : ∀ i i', i + j = i' → T.X i ≃ₗ[R] T'.X i')
    (hφ : ∀ i i' (h : i + j = i') (x : V.X i),
      φ (i + 1) (i' + 1) (by omega) (V.d i (i + 1) x) = V'.d i' (i' + 1) (φ i i' h x))
    (hψ : ∀ i i' (h : i + j = i') (x : T.X i),
      ψ (i + 1) (i' + 1) (by omega) (T.d i (i + 1) x) = T'.d i' (i' + 1) (ψ i i' h x))
    (hu : ∀ i i' (h : i + j = i') (x : V.X i),
      ψ i i' h (u.f i x) = u'.f i' (φ i i' h x))
    (q s : ℤ) (hs : q + j = s) (hx : Ex (HA.cone u') s) : Ex (HA.cone u) q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by ring⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by ring⟩
  have ht : r + j = t := by omega
  refine Ex_of_succ _ r fun z hz => ?_
  obtain ⟨x, y⟩ := (z : V.X (r + 1 + 1) × T.X (r + 1))
  have hz' := (cone_d_apply u (r + 1) x y).symm.trans hz
  have h1 : V.d (r + 1 + 1) (r + 1 + 1 + 1) x = 0 := neg_eq_zero.1 (congrArg Prod.fst hz')
  have h2 : u.f (r + 1 + 1) x + T.d (r + 1) (r + 1 + 1) y = 0 := congrArg Prod.snd hz'
  have hcyc : (HA.cone u').d (t + 1) (t + 1 + 1)
      ((φ (r + 1 + 1) (t + 1 + 1) (by omega) x, ψ (r + 1) (t + 1) (by omega) y) :
        V'.X (t + 1 + 1) × T'.X (t + 1)) = 0 := by
    refine (cone_d_apply u' (t + 1) _ _).trans (Prod.ext ?_ ?_)
    · show -(V'.d (t + 1 + 1) (t + 1 + 1 + 1) (φ (r + 1 + 1) (t + 1 + 1) (by omega) x)) = 0
      rw [← hφ (r + 1 + 1) (t + 1 + 1) (by omega), h1, map_zero, neg_zero]
    · show u'.f (t + 1 + 1) (φ (r + 1 + 1) (t + 1 + 1) (by omega) x) +
        T'.d (t + 1) (t + 1 + 1) (ψ (r + 1) (t + 1) (by omega) y) = 0
      rw [← hu (r + 1 + 1) (t + 1 + 1) (by omega), ← hψ (r + 1) (t + 1) (by omega),
        ← map_add, h2, map_zero]
  obtain ⟨p, hp⟩ := ex_get hx t (t + 1 + 1) rfl rfl _ hcyc
  obtain ⟨c', e'⟩ := (p : V'.X (t + 1) × T'.X t)
  have hp' := (cone_d_apply u' t c' e').symm.trans hp
  have hc : -(V'.d (t + 1) (t + 1 + 1) c') = φ (r + 1 + 1) (t + 1 + 1) (by omega) x :=
    congrArg Prod.fst hp'
  have he : u'.f (t + 1) c' + T'.d t (t + 1) e' = ψ (r + 1) (t + 1) (by omega) y :=
    congrArg Prod.snd hp'
  set c := (φ (r + 1) (t + 1) (by omega)).symm c' with hcdef
  set e := (ψ r t ht).symm e' with hedef
  have hc' : φ (r + 1) (t + 1) (by omega) c = c' := LinearEquiv.apply_symm_apply _ _
  have he' : ψ r t ht e = e' := LinearEquiv.apply_symm_apply _ _
  refine ⟨((c, e) : V.X (r + 1) × T.X r), (cone_d_apply u r _ _).trans (Prod.ext ?_ ?_)⟩
  · show -(V.d (r + 1) (r + 1 + 1) c) = x
    apply (φ (r + 1 + 1) (t + 1 + 1) (by omega)).injective
    rw [map_neg, hφ (r + 1) (t + 1) (by omega), hc', hc]
  · show u.f (r + 1) c + T.d r (r + 1) e = y
    apply (ψ (r + 1) (t + 1) (by omega)).injective
    rw [map_add, hu (r + 1) (t + 1) (by omega), hψ r t ht, hc', he', he]

end Cone

end ImplicitAtlas.Full.VA.PartialPurity
