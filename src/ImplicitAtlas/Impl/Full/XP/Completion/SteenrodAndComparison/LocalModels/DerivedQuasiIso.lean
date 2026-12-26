import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedSelfComparison.Homology

/-!
# Pardon A.9.8 · derived limits preserve levelwise quasi-isomorphisms

Pardon, arXiv:1309.2370v6, Appendix A.9.8, equation (A.9.7): a map of inverse systems of cochain
complexes which is a quasi-isomorphism at every index induces a quasi-isomorphism of derived
limits (`DerivedLimitPreservesQuasiIso`).

The proof is by elements of the product totalization.  A levelwise lifting property of
quasi-isomorphisms is applied column by column, by induction on the nerve degree; each output
column only involves its own column and the preceding one, so no convergence or boundedness
condition is needed (and no directedness of the index set).
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.CompactCech.SelfProof

variable {R : Type} [CommRing R]

/-- Levelwise lifting property of a quasi-isomorphism: a cycle of the source whose image is the
boundary of `w` is the boundary of some `v` whose image differs from `w` by a boundary. -/
theorem lift_of_quasiIso {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) [QuasiIso f]
    (i j k l : ℤ) (hij : i+1 = j) (hjk : j+1 = k) (hkl : k+1 = l) (x : K.X k) (w : L.X j)
    (hx : K.d k l x = 0) (hfw : f.f k x = L.d j k w) :
    ∃ (v : K.X j) (u : L.X i), K.d j k v = x ∧ f.f j v + L.d i j u = w := by
  have hb : ∀ m : ℤ, Function.Bijective (HomologicalComplex.homologyMap f m).hom := fun m =>
    ⟨(ModuleCat.mono_iff_injective _).1 inferInstance,
      (ModuleCat.epi_iff_surjective _).1 inferInstance⟩
  obtain ⟨v', hv'⟩ := boundary_of_bijective f j k l hjk hkl (hb k) x hx w hfw.symm
  have hcomm : L.d j k (f.f j v') = f.f k (K.d j k v') := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, f.comm]
  have hz : L.d j k (f.f j v' - w) = 0 := by
    change (L.d j k).hom ((f.f j).hom v' - w) = 0
    rw [map_sub]
    change L.d j k (f.f j v') - L.d j k w = 0
    rw [hcomm, hv', hfw, sub_self]
  obtain ⟨y, x', hy, h⟩ := cocycle_lift_of_bijective f i j k hij hjk (hb j) _ hz
  refine ⟨v' - y, -x', ?_, ?_⟩
  · change (K.d j k).hom (v' - y) = x
    rw [map_sub]
    change K.d j k v' - K.d j k y = x
    rw [hv', hy, sub_zero]
  · change (f.f j).hom (v' - y) + (L.d i j).hom (-x') = w
    rw [map_sub, map_neg]
    have h' : (L.d i j).hom x' = (f.f j).hom v' - w - (f.f j).hom y := eq_sub_of_add_eq h
    rw [h']
    abel

variable {I : Type} [Preorder I] {F G : InverseComplex R I}

theorem vertical_apply (F : InverseComplex R I) (q : ℕ) (i j : ℤ) (x : F.Column q i)
    (σ : Fin (q+1) →o I) :
    F.vertical q i j x σ = (-1 : R)^q • (F.obj (σ 0)).d i j (x σ) := rfl

/-- A map of systems, seen over the identity reindexing. -/
def overId (a : InverseComplex.Hom F G) :
    InverseComplex.Hom (F.reindex (⟨id, monotone_id⟩ : I →o I)) G :=
  ⟨fun i => a.app i, fun h => a.comm h⟩

/-- The action of a map of systems on one column. -/
def colMap (a : InverseComplex.Hom F G) (q : ℕ) (i : ℤ) : F.Column q i →ₗ[R] G.Column q i :=
  F.along (⟨id, monotone_id⟩ : I →o I) (overId a) q i

theorem colMap_apply (a : InverseComplex.Hom F G) (q : ℕ) (i : ℤ) (x : F.Column q i)
    (σ : Fin (q+1) →o I) : colMap a q i x σ = (a.app (σ 0)).f i (x σ) := rfl

theorem colMap_vertical (a : InverseComplex.Hom F G) (q : ℕ) (i j : ℤ) (x : F.Column q i) :
    colMap a q j (F.vertical q i j x) = G.vertical q i j (colMap a q i x) :=
  F.along_vertical _ (overId a) q i j x

theorem colMap_hStep (a : InverseComplex.Hom F G) (q : ℕ) {i j : ℤ} (h : i = j)
    (x : F.Column q i) :
    colMap a (q+1) j (F.hStep q h x) = G.hStep q h (colMap a q i x) :=
  F.along_hStep _ (overId a) q h x

theorem neg_one_pow_sq (m : ℕ) : (-1 : R)^m * (-1)^m = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The invariant of a column of the lift which allows the next column to be constructed. -/
private def LiftInv (a : InverseComplex.Hom F G) (n : ℤ) (x : F.Total (n+1+1)) (w : G.Total (n+1))
    (q : ℕ) (p : F.Column q (n+1-(q:ℤ)) × G.Column q (n-(q:ℤ))) : Prop :=
  F.hStep q (show n+1+1-(q:ℤ) = n+1+1+1-((q+1:ℕ):ℤ) by omega)
      (F.vertical q (n+1-(q:ℤ)) (n+1+1-(q:ℤ)) p.1) =
    F.hStep q (show n+1+1-(q:ℤ) = n+1+1+1-((q+1:ℕ):ℤ) by omega) (x q) ∧
  G.hStep q (show n+1-(q:ℤ) = n+1+1-((q+1:ℕ):ℤ) by omega)
      (colMap a q (n+1-(q:ℤ)) p.1 + G.vertical q (n-(q:ℤ)) (n+1-(q:ℤ)) p.2) =
    G.hStep q (show n+1-(q:ℤ) = n+1+1-((q+1:ℕ):ℤ) by omega) (w q)

/-- The two equations in column `q+1`. -/
private def LiftStep (a : InverseComplex.Hom F G) (n : ℤ) (x : F.Total (n+1+1)) (w : G.Total (n+1))
    (q : ℕ) (p : F.Column q (n+1-(q:ℤ)) × G.Column q (n-(q:ℤ)))
    (p' : F.Column (q+1) (n+1-((q+1:ℕ):ℤ)) × G.Column (q+1) (n-((q+1:ℕ):ℤ))) : Prop :=
  F.vertical (q+1) (n+1-((q+1:ℕ):ℤ)) (n+1+1-((q+1:ℕ):ℤ)) p'.1
      + F.hStep q (show n+1-(q:ℤ) = n+1+1-((q+1:ℕ):ℤ) by omega) p.1 = x (q+1) ∧
  colMap a (q+1) (n+1-((q+1:ℕ):ℤ)) p'.1
      + G.vertical (q+1) (n-((q+1:ℕ):ℤ)) (n+1-((q+1:ℕ):ℤ)) p'.2
      + G.hStep q (show n-(q:ℤ) = n+1-((q+1:ℕ):ℤ) by omega) p.2 = w (q+1)

/-- Lifting in the product totalization. -/
theorem total_lift (a : InverseComplex.Hom F G) (ha : ∀ i, QuasiIso (a.app i)) (n : ℤ)
    (x : F.Total (n+1+1)) (w : G.Total (n+1)) (hx : F.totalD (n+1+1) x = 0)
    (hw : ∀ q, colMap a q (n+1+1-(q:ℤ)) (x q) = G.totalD (n+1) w q) :
    ∃ (v : F.Total (n+1)) (u : G.Total n), F.totalD (n+1) v = x ∧
      ∀ q, colMap a q (n+1-(q:ℤ)) (v q) + G.totalD n u q = w q := by
  have hx0 : F.vertical 0 (n+1+1-((0:ℕ):ℤ)) (n+1+1+1-((0:ℕ):ℤ)) (x 0) = 0 := by
    have h := congrFun hx 0
    simp only [InverseComplex.totalD, LinearMap.add_apply, Pi.add_apply,
      InverseComplex.internal_apply, InverseComplex.nerve_zero, add_zero] at h
    exact h
  have hxs : ∀ q : ℕ,
      F.vertical (q+1) (n+1+1-((q+1:ℕ):ℤ)) (n+1+1+1-((q+1:ℕ):ℤ)) (x (q+1))
        + F.hStep q (show n+1+1-(q:ℤ) = n+1+1+1-((q+1:ℕ):ℤ) by omega) (x q) = 0 := by
    intro q
    have h := congrFun hx (q+1)
    simp only [InverseComplex.totalD, LinearMap.add_apply, Pi.add_apply,
      InverseComplex.internal_apply, InverseComplex.nerve_succ] at h
    exact h
  have hw0 : colMap a 0 (n+1+1-((0:ℕ):ℤ)) (x 0)
      = G.vertical 0 (n+1-((0:ℕ):ℤ)) (n+1+1-((0:ℕ):ℤ)) (w 0) := by
    have h := hw 0
    simp only [InverseComplex.totalD, LinearMap.add_apply, Pi.add_apply,
      InverseComplex.internal_apply, InverseComplex.nerve_zero, add_zero] at h
    exact h
  have hws : ∀ q : ℕ, colMap a (q+1) (n+1+1-((q+1:ℕ):ℤ)) (x (q+1))
      = G.vertical (q+1) (n+1-((q+1:ℕ):ℤ)) (n+1+1-((q+1:ℕ):ℤ)) (w (q+1))
        + G.hStep q (show n+1-(q:ℤ) = n+1+1-((q+1:ℕ):ℤ) by omega) (w q) := by
    intro q
    have h := hw (q+1)
    simp only [InverseComplex.totalD, LinearMap.add_apply, Pi.add_apply,
      InverseComplex.internal_apply, InverseComplex.nerve_succ] at h
    exact h
  have base : ∃ p : F.Column 0 (n+1-((0:ℕ):ℤ)) × G.Column 0 (n-((0:ℕ):ℤ)),
      F.vertical 0 (n+1-((0:ℕ):ℤ)) (n+1+1-((0:ℕ):ℤ)) p.1 = x 0 ∧
      colMap a 0 (n+1-((0:ℕ):ℤ)) p.1
        + G.vertical 0 (n-((0:ℕ):ℤ)) (n+1-((0:ℕ):ℤ)) p.2 = w 0 := by
    have key : ∀ σ : Fin (0+1) →o I, ∃ (v : (F.obj (σ 0)).X (n+1-((0:ℕ):ℤ)))
        (u : (G.obj (σ 0)).X (n-((0:ℕ):ℤ))),
        (F.obj (σ 0)).d (n+1-((0:ℕ):ℤ)) (n+1+1-((0:ℕ):ℤ)) v = x 0 σ ∧
        (a.app (σ 0)).f (n+1-((0:ℕ):ℤ)) v
          + (G.obj (σ 0)).d (n-((0:ℕ):ℤ)) (n+1-((0:ℕ):ℤ)) u = w 0 σ := by
      intro σ
      haveI := ha (σ 0)
      refine lift_of_quasiIso (a.app (σ 0)) _ _ _ (n+1+1+1-((0:ℕ):ℤ)) (by omega) (by omega)
        (by omega) (x 0 σ) (w 0 σ) ?_ ?_
      · have h := congrFun hx0 σ
        rw [vertical_apply, pow_zero, one_smul] at h
        exact h
      · have h := congrFun hw0 σ
        rw [vertical_apply, pow_zero, one_smul] at h
        exact h
    choose v u h1 h2 using key
    refine ⟨(v, u), ?_, ?_⟩
    · funext σ
      rw [vertical_apply, pow_zero, one_smul]
      exact h1 σ
    · funext σ
      rw [Pi.add_apply, vertical_apply, pow_zero, one_smul]
      exact h2 σ
  have step : ∀ (q : ℕ) (p : F.Column q (n+1-(q:ℤ)) × G.Column q (n-(q:ℤ))),
      LiftInv a n x w q p → ∃ p', LiftStep a n x w q p p' := by
    intro q p hp
    have e : n+1-(q:ℤ) = n+1+1-((q+1:ℕ):ℤ) := by omega
    have g : n+1+1-(q:ℤ) = n+1+1+1-((q+1:ℕ):ℤ) := by omega
    have e' : n-(q:ℤ) = n+1-((q+1:ℕ):ℤ) := by omega
    have hA : F.vertical (q+1) (n+1+1-((q+1:ℕ):ℤ)) (n+1+1+1-((q+1:ℕ):ℤ))
        (x (q+1) - F.hStep q e p.1) = 0 := by
      have hm := F.mixed_hStep q e g p.1
      have h1 : F.hStep q g (F.vertical q (n+1-(q:ℤ)) (n+1+1-(q:ℤ)) p.1)
          = F.hStep q g (x q) := hp.1
      have h2 : F.vertical (q+1) (n+1+1-((q+1:ℕ):ℤ)) (n+1+1+1-((q+1:ℕ):ℤ)) (x (q+1))
          + F.hStep q g (x q) = 0 := hxs q
      rw [map_sub, eq_neg_of_add_eq_zero_left h2, eq_neg_of_add_eq_zero_left hm, h1, sub_self]
    have hB : colMap a (q+1) (n+1+1-((q+1:ℕ):ℤ)) (x (q+1) - F.hStep q e p.1)
        = G.vertical (q+1) (n+1-((q+1:ℕ):ℤ)) (n+1+1-((q+1:ℕ):ℤ))
          (w (q+1) - G.hStep q e' p.2) := by
      have hm := G.mixed_hStep q e' e p.2
      have h1 : G.hStep q e (colMap a q (n+1-(q:ℤ)) p.1
          + G.vertical q (n-(q:ℤ)) (n+1-(q:ℤ)) p.2) = G.hStep q e (w q) := hp.2
      have h2 : colMap a (q+1) (n+1+1-((q+1:ℕ):ℤ)) (x (q+1))
          = G.vertical (q+1) (n+1-((q+1:ℕ):ℤ)) (n+1+1-((q+1:ℕ):ℤ)) (w (q+1))
            + G.hStep q e (w q) := hws q
      rw [map_sub, map_sub, colMap_hStep, h2, ← h1, map_add,
        eq_neg_of_add_eq_zero_left hm]
      abel
    have key : ∀ σ : Fin (q+1+1) →o I, ∃ (v : (F.obj (σ 0)).X (n+1-((q+1:ℕ):ℤ)))
        (u : (G.obj (σ 0)).X (n-((q+1:ℕ):ℤ))),
        (F.obj (σ 0)).d (n+1-((q+1:ℕ):ℤ)) (n+1+1-((q+1:ℕ):ℤ)) v
          = (-1 : R)^(q+1) • (x (q+1) - F.hStep q e p.1) σ ∧
        (a.app (σ 0)).f (n+1-((q+1:ℕ):ℤ)) v
          + (G.obj (σ 0)).d (n-((q+1:ℕ):ℤ)) (n+1-((q+1:ℕ):ℤ)) u
          = (w (q+1) - G.hStep q e' p.2) σ := by
      intro σ
      haveI := ha (σ 0)
      refine lift_of_quasiIso (a.app (σ 0)) _ _ _ (n+1+1+1-((q+1:ℕ):ℤ)) (by omega) (by omega)
        (by omega) _ _ ?_ ?_
      · have h := congrFun hA σ
        rw [vertical_apply] at h
        change ((F.obj (σ 0)).d _ _).hom ((-1 : R)^(q+1) • (x (q+1) - F.hStep q e p.1) σ) = 0
        rw [map_smul]
        exact h
      · have h := congrFun hB σ
        rw [vertical_apply, colMap_apply] at h
        change ((a.app (σ 0)).f _).hom ((-1 : R)^(q+1) • (x (q+1) - F.hStep q e p.1) σ) = _
        rw [map_smul]
        change (-1 : R)^(q+1) • (a.app (σ 0)).f _ ((x (q+1) - F.hStep q e p.1) σ) = _
        rw [h, smul_smul, neg_one_pow_sq, one_smul]
    choose v u h1 h2 using key
    refine ⟨(v, fun σ => (-1 : R)^(q+1) • u σ), ?_, ?_⟩
    · funext σ
      rw [Pi.add_apply, vertical_apply]
      change (-1 : R)^(q+1) • (F.obj (σ 0)).d _ _ (v σ) + F.hStep q e p.1 σ = x (q+1) σ
      rw [h1 σ, smul_smul, neg_one_pow_sq, one_smul, Pi.sub_apply, sub_add_cancel]
    · funext σ
      rw [Pi.add_apply, Pi.add_apply, vertical_apply, colMap_apply]
      change (a.app (σ 0)).f _ (v σ)
          + (-1 : R)^(q+1) • ((G.obj (σ 0)).d _ _).hom ((-1 : R)^(q+1) • u σ)
          + G.hStep q e' p.2 σ = w (q+1) σ
      rw [map_smul, smul_smul, neg_one_pow_sq, one_smul]
      change (a.app (σ 0)).f _ (v σ) + (G.obj (σ 0)).d _ _ (u σ)
          + G.hStep q e' p.2 σ = w (q+1) σ
      rw [h2 σ, Pi.sub_apply, sub_add_cancel]
  have inv0 : ∀ p : F.Column 0 (n+1-((0:ℕ):ℤ)) × G.Column 0 (n-((0:ℕ):ℤ)),
      F.vertical 0 (n+1-((0:ℕ):ℤ)) (n+1+1-((0:ℕ):ℤ)) p.1 = x 0 →
      colMap a 0 (n+1-((0:ℕ):ℤ)) p.1
        + G.vertical 0 (n-((0:ℕ):ℤ)) (n+1-((0:ℕ):ℤ)) p.2 = w 0 →
      LiftInv a n x w 0 p := by
    intro p h1 h2
    exact ⟨by rw [h1], by rw [h2]⟩
  have invs : ∀ (q : ℕ) p p', LiftStep a n x w q p p' → LiftInv a n x w (q+1) p' := by
    intro q p p' h
    constructor
    · rw [eq_sub_of_add_eq h.1, map_sub, InverseComplex.hStep_sq, sub_zero]
    · rw [eq_sub_of_add_eq h.2, map_sub, InverseComplex.hStep_sq, sub_zero]
  let s : (q : ℕ) → {p : F.Column q (n+1-(q:ℤ)) × G.Column q (n-(q:ℤ)) // LiftInv a n x w q p} :=
    fun q => Nat.rec
      (motive := fun q => {p : F.Column q (n+1-(q:ℤ)) × G.Column q (n-(q:ℤ)) //
        LiftInv a n x w q p})
      ⟨base.choose, inv0 _ base.choose_spec.1 base.choose_spec.2⟩
      (fun q ih => ⟨(step q ih.1 ih.2).choose, invs q ih.1 _ (step q ih.1 ih.2).choose_spec⟩) q
  refine ⟨fun q => (s q).1.1, fun q => (s q).1.2, ?_, ?_⟩
  · funext q
    cases q with
    | zero =>
      simp only [InverseComplex.totalD, LinearMap.add_apply, Pi.add_apply,
        InverseComplex.internal_apply, InverseComplex.nerve_zero, add_zero]
      exact base.choose_spec.1
    | succ q =>
      simp only [InverseComplex.totalD, LinearMap.add_apply, Pi.add_apply,
        InverseComplex.internal_apply, InverseComplex.nerve_succ]
      exact (step q (s q).1 (s q).2).choose_spec.1
  · intro q
    cases q with
    | zero =>
      simp only [InverseComplex.totalD, LinearMap.add_apply, Pi.add_apply,
        InverseComplex.internal_apply, InverseComplex.nerve_zero, add_zero]
      exact base.choose_spec.2
    | succ q =>
      simp only [InverseComplex.totalD, LinearMap.add_apply, Pi.add_apply,
        InverseComplex.internal_apply, InverseComplex.nerve_succ]
      rw [← add_assoc]
      exact (step q (s q).1 (s q).2).choose_spec.2

/-- Pardon A.9.8 (A.9.7). -/
theorem derivedLimitMap_quasiIso (a : InverseComplex.Hom F G) (ha : ∀ i, QuasiIso (a.app i)) :
    QuasiIso (derivedLimitMap a) := by
  refine ⟨fun m => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, m = n+1+1 := ⟨m-2, by omega⟩
  refine homologyMap_bijective_of_elements (derivedLimitMap a) (n+1) (n+1+1) (n+1+1+1)
    rfl rfl ?_ ?_
  · rintro z hz ⟨y, hy⟩
    rw [derivedLimit_d] at hz hy
    obtain ⟨v, u, hv, -⟩ := total_lift a ha n z y hz (fun q => (congrFun hy q).symm)
    refine ⟨v, ?_⟩
    rw [derivedLimit_d]
    exact hv
  · intro x hx
    rw [derivedLimit_d] at hx
    obtain ⟨v, u, hv, hvu⟩ := total_lift a ha (n+1) 0 x (map_zero _) (fun q => by
      change colMap a q _ 0 = _
      rw [map_zero]
      exact (congrFun hx q).symm)
    refine ⟨v, u, ?_, ?_⟩
    · rw [derivedLimit_d]
      exact hv
    · rw [derivedLimit_d]
      funext q
      exact (add_comm _ _).trans (hvu q)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels
end
