import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.TwistedRelations.Coefficients

/-!
# The twisted resolution maps (Pardon §7.7, Def. 7.7.3 and (7.6.1))

`twistedResolutionMaps` proves `TwistedResolutionMapStatement`: for arbitrary face data `F` the
maps (7.7.3) preserve the Novikov modules, are `R`- and `R[[H]]`-linear, of degree `1 − dim` and
action-bounded, and for Novikov presentations with a common action of the scalars they form a
differential graded nerve diagram on `Z̃•`.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.TwistedRelations

open scoped Classical

/-! ## Transport along equalities of vertices -/

section Transport

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {R : Type} [CommRing R]

theorem series_cast {z w : Z.cell 0} (h : w = z) {c : P.gen z → R}
    (hc : c ∈ novikovSeries (P.grade z) (P.action z)) :
    (fun g => c (cast (congrArg P.gen h) g)) ∈ novikovSeries (P.grade w) (P.action w) := by
  subst h
  exact hc

theorem good_cast {z z' w w' : Z.cell 0} (hz : z' = z) (hw : w' = w) {d : ℤ}
    {K : P.gen z → P.gen w → R}
    (h : Good (P.grade z) (P.action z) (P.grade w) (P.action w) d K) :
    Good (P.grade z') (P.action z') (P.grade w') (P.action w') d
      (fun p q => K (cast (congrArg P.gen hz) p) (cast (congrArg P.gen hw) q)) := by
  subst hz hw
  exact h

end Transport

/-! ## The coefficient matrices of the faces of `Δⁿ` -/

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]

section Simplex

variable {n : ℕ} (ρ : ResolutionData E A ω R n)

/-- The `i`-th vertex of `Δⁿ`. -/
def vtx (i : Fin (n + 1)) : (SemiBase.stdSimplex n).cell 0 := ⟨fun _ => i, strictMono_fin_one _⟩

/-- The generators over the `i`-th vertex of `Δⁿ`. -/
abbrev Gv (i : Fin (n + 1)) : Type := (Generators.pullback ρ.toSemiMap.toHom P).gen (vtx i)

/-- The coefficient matrix of the simplex `σ` of `Δⁿ` with first vertex `i` and last vertex `j`. -/
def C {m : ℕ} (σ : (SemiBase.stdSimplex n).cell m) (i j : Fin (n + 1)) (hi : σ.1 0 = i)
    (hj : σ.1 (Fin.last m) = j) (p : Gv ρ i) (q : Gv ρ j) : R :=
  twistedCoefficientAt ρ σ (cast (congrArg (fun k => Gv ρ k) hi.symm) p)
    (cast (congrArg (fun k => Gv ρ k) hj.symm) q)

theorem good_C {m : ℕ} (σ : (SemiBase.stdSimplex n).cell m) (i j : Fin (n + 1)) (hi : σ.1 0 = i)
    (hj : σ.1 (Fin.last m) = j) :
    Good ((Generators.pullback ρ.toSemiMap.toHom P).grade (vtx i))
      ((Generators.pullback ρ.toSemiMap.toHom P).action (vtx i))
      ((Generators.pullback ρ.toSemiMap.toHom P).grade (vtx j))
      ((Generators.pullback ρ.toSemiMap.toHom P).action (vtx j))
      (1 - (m : ℤ)) (C ρ σ i j hi hj) := by
  subst hi hj
  exact good_at ρ σ

theorem C_ne {m : ℕ} (σ : (SemiBase.stdSimplex n).cell m) (i j : Fin (n + 1)) (hi : σ.1 0 = i)
    (hj : σ.1 (Fin.last m) = j) (p : Gv ρ i) (q : Gv ρ j) (h : C ρ σ i j hi hj p q ≠ 0) :
    0 < m ∨ (Generators.pullback ρ.toSemiMap.toHom P).action (vtx i) p <
      (Generators.pullback ρ.toSemiMap.toHom P).action (vtx j) q := by
  subst hi hj
  exact (at_ne ρ σ p q h).choose

theorem C_eq_coef {m : ℕ} (σ : (SemiBase.stdSimplex n).cell m) (i j : Fin (n + 1))
    (hi : σ.1 0 = i) (hj : σ.1 (Fin.last m) = j) (p : Gv ρ i) (q : Gv ρ j)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (hσ : (⟨t.n, t.σ⟩ : Σ m, (SemiBase.stdSimplex n).cell m) = ⟨m, σ⟩)
    (hp : HEq t.p p) (hq : HEq t.q q) :
    twistedCoefficient ρ t = C ρ σ i j hi hj p q := by
  rw [coef_eq_at]
  exact at_congr ρ hσ (hp.trans (cast_heq _ _).symm) (hq.trans (cast_heq _ _).symm)

/-- The matrix of the front face `[0 … j]`. -/
def Lm (j : Fin (n + 1)) : Gv ρ 0 → Gv ρ j → R :=
  C ρ ⟨intervalEmb 0 j, intervalEmb_strictMono _ _⟩ 0 j (intervalEmb_zero _ _)
    (intervalEmb_last (Fin.zero_le _))

/-- The matrix of the back face `[j … n]`. -/
def Rm (j : Fin (n + 1)) : Gv ρ j → Gv ρ (Fin.last n) → R :=
  C ρ ⟨intervalEmb j (Fin.last n), intervalEmb_strictMono _ _⟩ j (Fin.last n)
    (intervalEmb_zero _ _) (intervalEmb_last (Fin.le_last _))

/-- The top flow triple of `Δⁿ`. -/
def topTriple (g : Gv ρ 0) (r : Gv ρ (Fin.last n))
    (h : 0 < n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action (vtx 0) g <
      (Generators.pullback ρ.toSemiMap.toHom P).action (vtx (Fin.last n)) r) :
    FlowTriple (Generators.pullback ρ.toSemiMap.toHom P) :=
  ⟨n, topStdSimplex n, g, r, h⟩

theorem term_eq (g : Gv ρ 0) (r : Gv ρ (Fin.last n))
    (h : 0 < n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action (vtx 0) g <
      (Generators.pullback ρ.toSemiMap.toHom P).action (vtx (Fin.last n)) r)
    (k : Fin (n + 1)) (q : Gv ρ k) :
    Lm ρ k g q * Rm ρ k q r =
      if hm : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _
              (topTriple ρ g r h).p < (Generators.pullback ρ.toSemiMap.toHom P).action (vtx k) q) ∧
          (k.val < n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action (vtx k) q <
            (Generators.pullback ρ.toSemiMap.toHom P).action _ (topTriple ρ g r h).q) then
        twistedCoefficient ρ ((topTriple ρ g r h).left k q hm.1) *
          twistedCoefficient ρ ((topTriple ρ g r h).right k q hm.2)
      else 0 := by
  split_ifs with hm
  · have hσL : (⟨((topTriple ρ g r h).left k q hm.1).n, ((topTriple ρ g r h).left k q hm.1).σ⟩ :
        Σ m, (SemiBase.stdSimplex n).cell m) =
        ⟨_, ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩⟩ := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => Fin.ext ?_)))
      exact (Nat.zero_add _).symm
    have hσR : (⟨((topTriple ρ g r h).right k q hm.2).n,
        ((topTriple ρ g r h).right k q hm.2).σ⟩ : Σ m, (SemiBase.stdSimplex n).cell m) =
        ⟨_, ⟨intervalEmb k (Fin.last n), intervalEmb_strictMono _ _⟩⟩ := rfl
    rw [C_eq_coef ρ _ 0 k (intervalEmb_zero _ _) (intervalEmb_last (Fin.zero_le _)) g q
        ((topTriple ρ g r h).left k q hm.1) hσL
        (Sigma.mk.inj_iff.1 ((topTriple ρ g r h).left_p_total k q hm.1)).2
        (Sigma.mk.inj_iff.1 ((topTriple ρ g r h).left_q_total k q hm.1)).2,
      C_eq_coef ρ _ k (Fin.last n) (intervalEmb_zero _ _) (intervalEmb_last (Fin.le_last _)) q r
        ((topTriple ρ g r h).right k q hm.2) hσR
        (Sigma.mk.inj_iff.1 ((topTriple ρ g r h).right_p_total k q hm.2)).2
        (Sigma.mk.inj_iff.1 ((topTriple ρ g r h).right_q_total k q hm.2)).2]
    rfl
  · by_contra hne
    apply hm
    have h1 := C_ne ρ _ _ _ _ _ g q (left_ne_zero_of_mul hne)
    have h2 := C_ne ρ _ _ _ _ _ q r (right_ne_zero_of_mul hne)
    refine ⟨h1.imp (fun h => ?_) id, h2.imp (fun h => ?_) id⟩
    · simpa using h
    · simp only [Fin.val_last] at h
      omega

theorem relation_zero (ρ : ResolutionData E A ω R 0) (g : Gv ρ 0) (r : Gv ρ (Fin.last 0))
    (j : Fin 1) : matComp (Lm ρ j) (Rm ρ j) g r = 0 := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  by_cases ha : (Generators.pullback ρ.toSemiMap.toHom P).action (vtx 0) g <
      (Generators.pullback ρ.toSemiMap.toHom P).action (vtx (Fin.last 0)) r
  · have h := coef_relation ρ (topTriple ρ g r (Or.inr ha))
    refine Eq.trans (finsum_congr fun q => term_eq ρ g r (Or.inr ha) 0 q) ?_
    refine Eq.trans ?_ (h.trans (Finset.sum_eq_zero fun k hk => ?_))
    · refine Eq.symm (Eq.trans (Fintype.sum_eq_single (⟨0, Nat.one_pos⟩ : Fin 1)
        fun k hk => (hk (Subsingleton.elim _ _)).elim) ?_)
      exact (congrArg₂ (· * ·) (pow_zero (-1 : R)) rfl).trans (one_mul _)
    · simp [topTriple] at hk
  · refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    by_contra hne
    apply ha
    have h1 := C_ne ρ _ _ _ _ _ g q (left_ne_zero_of_mul hne)
    have h2 := C_ne ρ _ _ _ _ _ q r (right_ne_zero_of_mul hne)
    rcases h1 with h1 | h1
    · simp at h1
    rcases h2 with h2 | h2
    · simp at h2
    exact h1.trans h2

theorem relation_succ {m : ℕ} (ρ : ResolutionData E A ω R (m + 1)) (g : Gv ρ 0)
    (r : Gv ρ (Fin.last (m + 1))) :
    (∑ k : Fin (m + 2), (-1 : R) ^ (k : ℕ) * matComp (Lm ρ k) (Rm ρ k) g r) =
      ∑ k ∈ Finset.Ico 1 (m + 1), (-1 : R) ^ k *
        (if h : 1 ≤ k ∧ k < m + 1 then
          C ρ ⟨Fin.succAbove (⟨k, by omega⟩ : Fin (m + 2)), Fin.strictMono_succAbove _⟩ 0
            (Fin.last (m + 1)) (succAbove_zero_of_pos _ (by simp; omega))
            (succAbove_last_of_lt _ (by simp; omega)) g r
        else 0) := by
  have h := coef_relation ρ (topTriple ρ g r (Or.inl (Nat.succ_pos m)))
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun k _ => ?_
    exact congrArg _ (finsum_congr fun q => term_eq ρ g r (Or.inl (Nat.succ_pos m)) k q)
  · refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    have h2' : k < m + 1 := h2
    refine congrArg _ ?_
    rw [dif_pos (show 0 < k ∧ k < (topTriple ρ g r (Or.inl (Nat.succ_pos m))).n from ⟨h1, h2⟩),
      dif_pos (show 1 ≤ k ∧ k < m + 1 from ⟨h1, h2'⟩)]
    refine C_eq_coef ρ _ _ _ _ _ g r _ rfl ?_ ?_
    · exact (Sigma.mk.inj_iff.1 (FlowTriple.omit_p_total _ _ _ _)).2
    · exact (Sigma.mk.inj_iff.1 (FlowTriple.omit_q_total _ _ _ _)).2

end Simplex

/-! ## The dg-nerve diagram on the resolution -/

variable (F : ResolutionFaceData E A ω R)

/-- The vertex of `Z` under a vertex of the resolution. -/
abbrev zv (v : (resolutionSemiBase F).cell 0) : Z.cell 0 := v.toSemiMap.app 0 (topStdSimplex 0)

theorem zv_vertexAt {m : ℕ} (τ : ResolutionData E A ω R m) (i : Fin (m + 1)) :
    zv F ((resolutionSemiBase F).vertexAt τ i) = τ.toSemiMap.app 0 (vtx i) :=
  F.toSemiMap_face τ (fun _ => i) (strictMono_fin_one _) (topStdSimplex 0)

/-- The coefficient matrix of a simplex of the resolution. -/
def Km {m : ℕ} (τ : ResolutionData E A ω R m)
    (p : P.gen (zv F ((resolutionSemiBase F).vertex τ)))
    (q : P.gen (zv F ((resolutionSemiBase F).lastVertex τ))) : R :=
  twistedCoefficientAt τ (topStdSimplex m) (cast (congrArg P.gen (zv_vertexAt F τ 0)) p)
    (cast (congrArg P.gen (zv_vertexAt F τ (Fin.last m))) q)

theorem good_Km {m : ℕ} (τ : ResolutionData E A ω R m) :
    Good (P.grade (zv F ((resolutionSemiBase F).vertex τ)))
      (P.action (zv F ((resolutionSemiBase F).vertex τ)))
      (P.grade (zv F ((resolutionSemiBase F).lastVertex τ)))
      (P.action (zv F ((resolutionSemiBase F).lastVertex τ)))
      (1 - (m : ℤ)) (Km F τ) :=
  good_cast (zv_vertexAt F τ 0) (zv_vertexAt F τ (Fin.last m)) (good_at τ (topStdSimplex m))

theorem Km_act {m : ℕ} (τ : ResolutionData E A ω R m) (g : H)
    (p : P.gen (zv F ((resolutionSemiBase F).vertex τ)))
    (q : P.gen (zv F ((resolutionSemiBase F).lastVertex τ))) :
    Km F τ (E.gen.act _ g p) (E.gen.act _ g q) = Km F τ p q := by
  obtain ⟨pid⟩ := τ.pullback_pinned
  have step : ∀ (z w : Z.cell 0) (h : z = w) (x : P.gen z),
      cast (congrArg P.gen h) (E.gen.act z g x) = E.gen.act w g (cast (congrArg P.gen h) x) := by
    intro z w h x
    subst h
    rfl
  unfold Km
  refine Eq.trans (congrArg₂ (twistedCoefficientAt τ (topStdSimplex m))
    (step _ _ (zv_vertexAt F τ 0) p) (step _ _ (zv_vertexAt F τ (Fin.last m)) q)) ?_
  have := at_act τ (topStdSimplex m) g (cast (congrArg P.gen (zv_vertexAt F τ 0)) p)
    (cast (congrArg P.gen (zv_vertexAt F τ (Fin.last m))) q)
  rw [pid.gen_act, pid.gen_act] at this
  exact this

/-- The `H`-action on the generators over a vertex of `Z`. -/
@[reducible]
def genAction (E : EquivariantFlowCategoryDiagram Z P H) (z : Z.cell 0) : MulAction H (P.gen z) where
  smul g p := E.gen.act z g p
  one_smul := E.gen.act_one z
  mul_smul := E.gen.act_mul z

section Diagram

variable {Γ : GradedActionGroup H} (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
  {S : Type} [Ring S] {G : GradedRingStr S}
  (obj : (resolutionSemiBase F).cell 0 → GradedModule.{0, 0} S G)
  (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
    (obj v).carrier ≃ novikovSubmodule R (P.grade (zv F v)) (P.action (zv F v)))
  (act : S → (H → R))
  (hpres : ∀ v : (resolutionSemiBase F).cell 0,
    IsNovikovPresentation E Γ act (zv F v) (obj v) (carrierEquiv v))

include hpres

theorem coord_add (v : (resolutionSemiBase F).cell 0) (x y : (obj v).carrier) :
    (carrierEquiv v (x + y)).1 = (carrierEquiv v x).1 + (carrierEquiv v y).1 :=
  (hpres v).1 x y

theorem coord_smul (v : (resolutionSemiBase F).cell 0) (s : S) (x : (obj v).carrier) :
    letI := genAction E (zv F v)
    (carrierEquiv v (s • x)).1 = novikovAct (act s) (carrierEquiv v x).1 :=
  ((hpres v).2.2 s).2 x

/-- The underlying function of the map attached to a simplex of the resolution. -/
def resFun {m : ℕ} (τ : ResolutionData E A ω R m)
    (x : (obj ((resolutionSemiBase F).vertex τ)).carrier) :
    (obj ((resolutionSemiBase F).lastVertex τ)).carrier :=
  (carrierEquiv _).symm ⟨mat (Km F τ) (carrierEquiv _ x).1, (good_Km F τ).mem (carrierEquiv _ x).2⟩

omit hpres in
theorem coord_resFun {m : ℕ} (τ : ResolutionData E A ω R m)
    (x : (obj ((resolutionSemiBase F).vertex τ)).carrier) :
    (carrierEquiv _ (resFun F obj carrierEquiv τ x)).1 = mat (Km F τ) (carrierEquiv _ x).1 := by
  simp [resFun]

omit hpres in
theorem coord_inj (v : (resolutionSemiBase F).cell 0) (x y : (obj v).carrier)
    (h : (carrierEquiv v x).1 = (carrierEquiv v y).1) : x = y :=
  (carrierEquiv v).injective (Subtype.ext h)

include hΓ

/-- The map attached to a simplex of the resolution. -/
def resMap {m : ℕ} (τ : (resolutionSemiBase F).cell m) :
    GradedModule.Hom (obj ((resolutionSemiBase F).vertex τ))
      (obj ((resolutionSemiBase F).lastVertex τ)) (1 - (m : ℤ)) where
  toLinearMap :=
    { toFun := resFun F obj carrierEquiv τ
      map_add' := fun x y => by
        refine coord_inj F obj carrierEquiv _ _ _ ?_
        rw [coord_resFun, coord_add F obj carrierEquiv act hpres,
          coord_add F obj carrierEquiv act hpres, coord_resFun, coord_resFun]
        exact (good_Km F τ).add (carrierEquiv _ x).2 (carrierEquiv _ y).2
      map_smul' := fun s x => by
        refine coord_inj F obj carrierEquiv _ _ _ ?_
        rw [RingHom.id_apply, coord_resFun, coord_smul F obj carrierEquiv act hpres,
          coord_smul F obj carrierEquiv act hpres, coord_resFun]
        letI := genAction E (zv F ((resolutionSemiBase F).vertex τ))
        letI := genAction E (zv F ((resolutionSemiBase F).lastVertex τ))
        refine (good_Km F τ).novikovAct_comm Γ.a (fun g p => ?_) (fun g p q => Km_act F τ g p q)
          (((hpres ((resolutionSemiBase F).vertex τ)).2.2 s).1.2) (carrierEquiv _ x).2
        rw [hΓ.2]
        exact E.gen.action_act _ g p }
  homogeneous := by
    intro i x hx
    refine ((hpres _).2.1 _ _).mpr ?_
    show (carrierEquiv _ (resFun F obj carrierEquiv τ x)).1 ∈ _
    rw [coord_resFun]
    exact (good_Km F τ).piece (((hpres _).2.1 _ _).mp hx)

omit hpres hΓ in
/-- Coordinates of an element over the `i`-th vertex of a simplex `ρ` of the resolution. -/
def Yc {n : ℕ} (ρ : ResolutionData E A ω R n) (i : Fin (n + 1))
    (x : (obj ((resolutionSemiBase F).vertexAt ρ i)).carrier) : Gv ρ i → R :=
  fun g => (carrierEquiv _ x).1 (cast (congrArg P.gen (zv_vertexAt F ρ i).symm) g)

omit hpres hΓ in
theorem coord_vertexCast (v w : (resolutionSemiBase F).cell 0) (h : v = w) (y : (obj v).carrier)
    (q : P.gen (zv F w)) (q' : P.gen (zv F v)) (hq : HEq q q') :
    (carrierEquiv w (vertexCast obj h y)).1 q = (carrierEquiv v y).1 q' := by
  subst h
  rw [eq_of_heq hq]
  rfl

theorem coord_faceEdge {n m : ℕ} (ρ : ResolutionData E A ω R n)
    (f : Fin (m + 1) → Fin (n + 1)) (hf : StrictMono f) {i j : Fin (n + 1)} (hi : f 0 = i)
    (hj : f (Fin.last m) = j) (x : (obj ((resolutionSemiBase F).vertexAt ρ i)).carrier) :
    Yc F obj carrierEquiv ρ j
        (faceEdge (Z := resolutionSemiBase F) obj
          (fun {_} σ => resMap F hΓ obj carrierEquiv act hpres σ) ρ f hf hi hj x) =
      mat (C ρ ⟨f, hf⟩ i j hi hj) (Yc F obj carrierEquiv ρ i x) := by
  funext r
  subst hi hj
  have hz : zv F ((resolutionSemiBase F).vertex ((resolutionSemiBase F).face ρ f hf)) =
      ρ.toSemiMap.app 0 (vtx (f 0)) := by
    rw [(resolutionSemiBase F).vertex_face ρ f hf]
    exact zv_vertexAt F ρ (f 0)
  have hz' : zv F ((resolutionSemiBase F).lastVertex ((resolutionSemiBase F).face ρ f hf)) =
      ρ.toSemiMap.app 0 (vtx (f (Fin.last m))) := by
    rw [(resolutionSemiBase F).lastVertex_face ρ f hf]
    exact zv_vertexAt F ρ (f (Fin.last m))
  unfold Yc faceEdge
  refine (coord_vertexCast F obj carrierEquiv _ _ _ _ _ (cast (congrArg P.gen hz'.symm) r)
    ((cast_heq _ _).trans (cast_heq _ _).symm)).trans ?_
  refine (congrFun (coord_resFun F obj carrierEquiv _ _) _).trans ?_
  refine Eq.trans (finsum_comp_equiv (Equiv.cast (congrArg P.gen hz.symm))).symm ?_
  refine finsum_congr fun g => ?_
  congr 1
  · exact coord_vertexCast F obj carrierEquiv _ _ _ _ _ _
      ((cast_heq _ _).trans (cast_heq _ _).symm)
  · refine (F.twistedCoefficientAt_face ρ f hf (topStdSimplex m) _ _).trans ?_
    refine at_congr ρ rfl ?_ ?_
    · exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
    · exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))

omit hpres hΓ in
theorem Yc_mem {n : ℕ} (ρ : ResolutionData E A ω R n) (i : Fin (n + 1))
    (x : (obj ((resolutionSemiBase F).vertexAt ρ i)).carrier) :
    Yc F obj carrierEquiv ρ i x ∈ novikovSeries
      ((Generators.pullback ρ.toSemiMap.toHom P).grade (vtx i))
      ((Generators.pullback ρ.toSemiMap.toHom P).action (vtx i)) :=
  series_cast (zv_vertexAt F ρ i).symm (carrierEquiv _ x).2

omit hΓ in
/-- The coordinates as an additive map. -/
def Yhom {n : ℕ} (ρ : ResolutionData E A ω R n) (i : Fin (n + 1)) :
    (obj ((resolutionSemiBase F).vertexAt ρ i)).carrier →+ (Gv ρ i → R) :=
  AddMonoidHom.mk' (Yc F obj carrierEquiv ρ i) fun x y => by
    funext g
    exact congrFun (coord_add F obj carrierEquiv act hpres _ x y) _

omit hΓ in
theorem Yhom_injective {n : ℕ} (ρ : ResolutionData E A ω R n) (i : Fin (n + 1)) :
    Function.Injective (Yhom F obj carrierEquiv act hpres ρ i) := by
  intro x y h
  refine coord_inj F obj carrierEquiv _ _ _ (funext fun q => ?_)
  have := congrFun h (cast (congrArg P.gen (zv_vertexAt F ρ i)) q)
  have e : cast (congrArg P.gen (zv_vertexAt F ρ i).symm)
      (cast (congrArg P.gen (zv_vertexAt F ρ i)) q) = q := by simp
  exact e ▸ this

theorem coord_through {n : ℕ} (ρ : ResolutionData E A ω R n) (k : ℕ)
    (x : (obj ((resolutionSemiBase F).vertex ρ)).carrier) :
    Yc F obj carrierEquiv ρ (Fin.last n)
        (rightEdge (Z := resolutionSemiBase F) obj
          (fun {_} σ => resMap F hΓ obj carrierEquiv act hpres σ) ρ k
          (leftEdge (Z := resolutionSemiBase F) obj
            (fun {_} σ => resMap F hΓ obj carrierEquiv act hpres σ) ρ k x)) =
      mat (matComp (Lm ρ (clampFin n k)) (Rm ρ (clampFin n k)))
        (Yc F obj carrierEquiv ρ 0 x) := by
  unfold rightEdge leftEdge
  rw [coord_faceEdge, coord_faceEdge]
  exact Good.mat_mat (good_C ρ _ _ _ _ _) (good_C ρ _ _ _ _ _) (Yc_mem F obj carrierEquiv ρ 0 x)

theorem resRelation {n : ℕ} (ρ : (resolutionSemiBase F).cell n) :
    DgRelation (Z := resolutionSemiBase F) obj
      (fun {_} σ => resMap F hΓ obj carrierEquiv act hpres σ) ρ := by
  intro x
  refine Yhom_injective F obj carrierEquiv act hpres ρ (Fin.last n) ?_
  rw [map_sum, map_sum]
  simp only [map_zsmul]
  funext r
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have left : ∀ k : ℕ, Yhom F obj carrierEquiv act hpres ρ (Fin.last n)
      (rightEdge (Z := resolutionSemiBase F) obj
        (fun {_} σ => resMap F hΓ obj carrierEquiv act hpres σ) ρ k
        (leftEdge (Z := resolutionSemiBase F) obj
          (fun {_} σ => resMap F hΓ obj carrierEquiv act hpres σ) ρ k x)) r =
      ∑ᶠ g, Yc F obj carrierEquiv ρ 0 x g *
        matComp (Lm ρ (clampFin n k)) (Rm ρ (clampFin n k)) g r :=
    fun k => congrFun (coord_through F hΓ obj carrierEquiv act hpres ρ k x) r
  simp only [left]
  cases n with
  | zero =>
    rw [Finset.sum_range_one, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    refine mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun g => ?_)
    rw [relation_zero, mul_zero]
  | succ m =>
    have right : ∀ k ∈ Finset.Ico 1 (m + 1), Yhom F obj carrierEquiv act hpres ρ (Fin.last (m + 1))
        (skipEdge (Z := resolutionSemiBase F) obj
          (fun {_} σ => resMap F hΓ obj carrierEquiv act hpres σ) ρ k x) r =
        ∑ᶠ g, Yc F obj carrierEquiv ρ 0 x g *
          (if h : 1 ≤ k ∧ k < m + 1 then
            C ρ ⟨Fin.succAbove (⟨k, by omega⟩ : Fin (m + 2)), Fin.strictMono_succAbove _⟩ 0
              (Fin.last (m + 1)) (succAbove_zero_of_pos _ (by simp; omega))
              (succAbove_last_of_lt _ (by simp; omega)) g r
          else 0) := by
      intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      have h : 1 ≤ k ∧ k < m + 1 := ⟨h1, h2⟩
      simp only [skipEdge, dif_pos h]
      exact congrFun (coord_faceEdge F hΓ obj carrierEquiv act hpres ρ _ _ _ _ x) r
    have fin : ∀ j : Fin (m + 2), (Function.support fun g : Gv ρ 0 =>
        Yc F obj carrierEquiv ρ 0 x g * matComp (Lm ρ j) (Rm ρ j) g r).Finite := fun j =>
      Good.finite_support_comp (good_C ρ _ _ _ _ _) (good_C ρ _ _ _ _ _)
        (Yc_mem F obj carrierEquiv ρ 0 x) r
    have fin'' : ∀ k ∈ Finset.Ico 1 (m + 1), (Function.support fun g : Gv ρ 0 =>
        Yc F obj carrierEquiv ρ 0 x g *
          (if h : 1 ≤ k ∧ k < m + 1 then
            C ρ ⟨Fin.succAbove (⟨k, by omega⟩ : Fin (m + 2)), Fin.strictMono_succAbove _⟩ 0
              (Fin.last (m + 1)) (succAbove_zero_of_pos _ (by simp; omega))
              (succAbove_last_of_lt _ (by simp; omega)) g r
          else 0)).Finite := by
      intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      have h : 1 ≤ k ∧ k < m + 1 := ⟨h1, h2⟩
      simp only [dif_pos h]
      exact Good.finite_support (good_C ρ _ _ _ _ _) (Yc_mem F obj carrierEquiv ρ 0 x) r
    have fin1 : ∀ k ∈ Finset.range (m + 2), (Function.support fun g : Gv ρ 0 =>
        (-1 : R) ^ k * (Yc F obj carrierEquiv ρ 0 x g *
          matComp (Lm ρ (clampFin (m + 1) k)) (Rm ρ (clampFin (m + 1) k)) g r)).Finite :=
      fun k _ => (fin _).subset (Function.support_mul_subset_right _ _)
    have fin' : ∀ k ∈ Finset.Ico 1 (m + 1), (Function.support fun g : Gv ρ 0 =>
        (-1 : R) ^ k * (Yc F obj carrierEquiv ρ 0 x g *
          (if h : 1 ≤ k ∧ k < m + 1 then
            C ρ ⟨Fin.succAbove (⟨k, by omega⟩ : Fin (m + 2)), Fin.strictMono_succAbove _⟩ 0
              (Fin.last (m + 1)) (succAbove_zero_of_pos _ (by simp; omega))
              (succAbove_last_of_lt _ (by simp; omega)) g r
          else 0))).Finite :=
      fun k hk => (fin'' k hk).subset (Function.support_mul_subset_right _ _)
    refine Eq.trans (Finset.sum_congr rfl fun k _ => mul_finsum _ _
      (fin (clampFin (m + 1) k))) ?_
    refine Eq.trans ?_ (Finset.sum_congr rfl fun k hk =>
      ((congrArg ((-1 : R) ^ k * ·) (right k hk)).trans (mul_finsum _ _ (fin'' k hk))).symm)
    rw [sum_finsum_comm _ _ fin1, sum_finsum_comm _ _ fin']
    refine finsum_congr fun g => ?_
    refine Eq.trans (Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _) ?_
    refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine congrArg _ ?_
    rw [Finset.sum_range (fun k => (-1 : R) ^ k *
      matComp (Lm ρ (clampFin (m + 1) k)) (Rm ρ (clampFin (m + 1) k)) g r)]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (relation_succ ρ g r)
    have : clampFin (m + 1) k.val = k :=
      Fin.ext (min_eq_left (Nat.le_of_lt_succ k.isLt))
    rw [this]

end Diagram

/-- **Definition 7.7.3 and (7.6.1)** (Pardon §7.7): the twisted resolution maps. -/
theorem twistedResolutionMaps (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type)
    [Group H] (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (Γ : GradedActionGroup H)
    (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) (_ : Nonempty (X.cell 0))
    (F : ResolutionFaceData E A ω R) (S : Type) [Ring S] (G : GradedRingStr S)
    (obj : (resolutionSemiBase F).cell 0 → GradedModule.{0, 0} S G)
    (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
      (obj v).carrier ≃ novikovSubmodule R (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (topStdSimplex 0)))) :
    TwistedResolutionMapStatement E A ω R Γ hΓ F S G obj carrierEquiv := by
  refine ⟨?_, ?_⟩
  · intro n ρ Ptilde σ v0 vn gr0 a0 grn an f
    have hg := good_at ρ (topStdSimplex n)
    refine ⟨fun x hx => hg.mem hx, fun x hx y hy => hg.add hx hy, fun r x hx => hg.smul r hx,
      fun d x hx => hg.piece hx, hg.filtration, ?_⟩
    letI := pullbackGenAction ρ ((SemiBase.stdSimplex n).vertex (topStdSimplex n))
    letI := pullbackGenAction ρ ((SemiBase.stdSimplex n).lastVertex (topStdSimplex n))
    intro c hc x hx
    obtain ⟨pid⟩ := ρ.pullback_pinned
    refine hg.novikovAct_comm Γ.a (fun g p => ?_) (fun g p q => at_act ρ _ g p q) hc.2 hx
    rw [hΓ.2, ← pid.gen_a]
    exact ρ.pullbackDiagram.gen.action_act _ g p
  · rintro ⟨act, hpres⟩
    refine ⟨{ obj := obj
              map := fun {_} τ => resMap F hΓ obj carrierEquiv act hpres τ
              relation := fun {_} τ => resRelation F hΓ obj carrierEquiv act hpres τ }, rfl, ?_⟩
    intro m τ x q
    exact congrFun (coord_resFun F obj carrierEquiv τ x) q

end ImplicitAtlas.Full.FA.TwistedRelations
end
