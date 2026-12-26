import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement

/-!
# Pardon Def. A.9.11 · the constant model

Pardon, arXiv:1309.2370v6, Def. A.9.11 and (A.9.9), pp. 132–133: for the constant sheaf with its
canonical adapted partition the local system of a refinement is the constant-coefficient nerve
chain complex, compatibly with refinement.  The comparison sends the generator `(S, r)` to
`r · S`.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]

abbrev unitAdaptation : AdaptedPartition R X := constantAdaptation R X (ModuleCat.of R R)

variable {X}

/-- A chain of the constant system is a chain with coefficients in `R`. -/
def constantLevel (P : (unitAdaptation R X).Refines) (p : ℕ) :
    transportGroup R ((unitAdaptation R X).transport P) p →ₗ[R] NerveGroup R P.val p :=
  DirectSum.toModule R (nerveFaces P.val p) (NerveGroup R P.val p)
    fun S => (Finsupp.lsingle S : R →ₗ[R] NerveGroup R P.val p)

theorem constantLevel_lof (P : (unitAdaptation R X).Refines) (p : ℕ) (S : nerveFaces P.val p)
    (r : R) :
    constantLevel R P p (DirectSum.lof R (nerveFaces P.val p)
      (fun T : nerveFaces P.val p =>
        ↥(((unitAdaptation R X).transport P).fiber (transportMin T))) S r) =
      Finsupp.single S r := by
  unfold constantLevel
  exact DirectSum.toModule_lof (R := R) (ι := nerveFaces P.val p)
    (φ := fun S => (Finsupp.lsingle S : R →ₗ[R] NerveGroup R P.val p)) S r

theorem constantEdge (P : (unitAdaptation R X).Refines) (v w : ↥P.val.parts)
    (h : (closure v.val ∩ closure w.val).Nonempty) (r : R) :
    transportEdge R ((unitAdaptation R X).transport P) v w h r = r := by
  unfold transportEdge
  rw [constantAdaptation_edge]
  rfl

theorem constantLevel_boundary (P : (unitAdaptation R X).Refines) (p : ℕ) :
    (nerveBoundary R P.val p).comp (constantLevel R P (p+1)) =
      (constantLevel R P p).comp
        (transportBoundary R ((unitAdaptation R X).transport P) p) := by
  apply DirectSum.linearMap_ext R
  intro S
  apply LinearMap.ext
  intro r
  letI := nerveOrder P.val
  change nerveBoundary R P.val p (constantLevel R P (p+1)
      (DirectSum.lof R (nerveFaces P.val (p+1))
        (fun T : nerveFaces P.val (p+1) =>
          ↥(((unitAdaptation R X).transport P).fiber (transportMin T))) S r)) =
    constantLevel R P p (transportBoundary R ((unitAdaptation R X).transport P) p
      (DirectSum.lof R (nerveFaces P.val (p+1))
        (fun T : nerveFaces P.val (p+1) =>
          ↥(((unitAdaptation R X).transport P).fiber (transportMin T))) S r))
  rw [constantLevel_lof, transportBoundary_lof]
  simp only [nerveBoundary, Finsupp.linearCombination_single, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : transportFaceEdge R ((unitAdaptation R X).transport P) S a r = r :=
    constantEdge R P _ _ _ r
  rw [e, constantLevel_lof, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
    mul_comm]

theorem constantLevel_push {V W : (unitAdaptation R X).Refines} (h : V ≤ W) (p : ℕ) :
    (constantLevel R V p).comp (transportPush R ((unitAdaptation R X).step h) p) =
      (nerveMap R (NerveArrow.refine (show V.val ≤ W.val from h)) p).comp
        (constantLevel R W p) := by
  apply DirectSum.linearMap_ext R
  intro S
  apply LinearMap.ext
  intro r
  change constantLevel R V p (transportPush R ((unitAdaptation R X).step h) p
      (DirectSum.lof R (nerveFaces W.val p)
        (fun T : nerveFaces W.val p =>
          ↥(((unitAdaptation R X).transport W).fiber (transportMin T))) S r)) =
    nerveMap R (NerveArrow.refine (show V.val ≤ W.val from h)) p (constantLevel R W p
      (DirectSum.lof R (nerveFaces W.val p)
        (fun T : nerveFaces W.val p =>
          ↥(((unitAdaptation R X).transport W).fiber (transportMin T))) S r))
  rw [constantLevel_lof]
  by_cases hinj : Set.InjOn (NerveArrow.refine (show V.val ≤ W.val from h)).vertex S.val
  · have hk := transportPush_kept R ((unitAdaptation R X).step h) p 1 S r hinj
    rw [one_smul, one_mul] at hk
    have hv : (transportMin S).val.Nonempty :=
      NerveArrow.actual_vertex S _ (transportMin_mem S)
    have hc : transportPushCoefficient R ((unitAdaptation R X).step h) S hinj r = r := by
      unfold transportPushCoefficient
      rw [LinearMap.comp_apply, constantAdaptation_step (ModuleCat.of R R) h _ hv]
      exact constantEdge R V _ _ _ r
    rw [hk, hc, map_smul, constantLevel_lof, nerveMap_kept R _ S r hinj, Finsupp.smul_single,
      smul_eq_mul, mul_comm]
  · rw [transportPush_collapsed R ((unitAdaptation R X).step h) p S r hinj, map_zero,
      nerveMap_collapsed R _ S r hinj]

def constantMapDegree (P : (unitAdaptation R X).Refines) :
    ∀ n : ℤ, (transportComplex R ((unitAdaptation R X).transport P)).X n ⟶
      (nerveComplex R P.val).X n
  | .ofNat 0 => ModuleCat.ofHom (constantLevel R P 0)
  | .ofNat (_+1) => 0
  | .negSucc p => ModuleCat.ofHom (constantLevel R P (p+1))

def constantChainMap (P : (unitAdaptation R X).Refines) :
    transportComplex R ((unitAdaptation R X).transport P) ⟶ nerveComplex R P.val where
  f := constantMapDegree R P
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    unfold transportComplex nerveComplex
    rw [CochainComplex.of_d, CochainComplex.of_d]
    cases i with
    | ofNat n =>
      change _ ≫ (0 : NerveChains.obj R P.val (Int.ofNat n) ⟶ _) =
        (0 : TransportChains.obj R ((unitAdaptation R X).transport P) (Int.ofNat n) ⟶ _) ≫ _
      rw [Limits.comp_zero, Limits.zero_comp]
    | negSucc p =>
      apply ModuleCat.hom_ext
      cases p with
      | zero => exact constantLevel_boundary R P 0
      | succ p => exact constantLevel_boundary R P (p+1)

/-- Pardon Def. A.9.11: the constant system is the nerve system. -/
theorem constantModel : ConstantModelStatement R X := by
  refine ⟨⟨fun P => constantChainMap R P, ?_⟩, ?_⟩
  · intro V W h
    change transportChainMap R ((unitAdaptation R X).step h) ≫ constantChainMap R V =
      constantChainMap R W ≫ nerveChainMap R (NerveArrow.refine (show V.val ≤ W.val from h))
    apply HomologicalComplex.hom_ext
    intro n
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    match n with
    | .negSucc p =>
      rw [transportChainMap_f R]
      apply ModuleCat.hom_ext
      exact constantLevel_push R h (p+1)
    | .ofNat 0 =>
      change (transportChainMap R ((unitAdaptation R X).step h)).f 0 ≫ _ = _
      rw [transportChainMap_f_zero]
      apply ModuleCat.hom_ext
      exact constantLevel_push R h 0
    | .ofNat (k+1) =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      letI := nerveComplex_positive R V.val (Int.ofNat (k+1))
        (show (0 : ℤ) < ((k+1 : ℕ) : ℤ) by omega)
      exact Subsingleton.elim _ _
  · intro p P S r
    change constantLevel R P (p+1) (DirectSum.lof R (nerveFaces P.val (p+1))
      (fun T : nerveFaces P.val (p+1) =>
        ↥(((unitAdaptation R X).transport P).fiber (transportMin T))) S r) =
      r • Finsupp.single S (1 : R)
    rw [constantLevel_lof, Finsupp.smul_single, smul_eq_mul, mul_one]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels
end
