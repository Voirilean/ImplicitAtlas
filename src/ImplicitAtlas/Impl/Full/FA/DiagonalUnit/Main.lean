import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.DegenerateDescent.Diagonal
import ImplicitAtlas.Impl.Full.FA.TwistedRelations.Main
import ImplicitAtlas.Impl.Full.FA.DiagonalUnit.Unit

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes*, arXiv:1309.2370v6,
Definition 7.7.6 (i) and Proposition 7.7.4: the diagonal twisted coefficient of a resolution loop
over a degenerate edge is `1`.

Boundary lifting fills the completely degenerate 2-simplex with all edges equal to the loop. The
diagonal entry of (7.6.1) for this simplex reads `c = c² - (off-diagonal and vertex terms)`, which
vanish by the action filtration, so `c` is idempotent; it is a unit by `isUnit_diag`.
-/

noncomputable section

open scoped Classical

set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.DiagonalUnit

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA.TwistedRelations

variable {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram X.toSemiBase P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]

theorem app_const {n : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex n) X.toSemiBase) (v : X.cell 0)
    (hf : f.app (topStdSimplex n) = degenerateSimplex X v n) {m : ℕ}
    (σ : (SemiBase.stdSimplex n).cell m) : f.app σ = degenerateSimplex X v m := by
  have e : σ = (SemiBase.stdSimplex n).face (topStdSimplex n) σ.1 σ.2 := Subtype.ext rfl
  refine (congrArg (fun s => f.app s) e).trans ((f.comm _ _ _).trans ?_)
  rw [hf]
  show X.map (X.map v (fun _ => 0) monotone_const) σ.1 σ.2.monotone =
    X.map v (fun _ => 0) monotone_const
  rw [X.map_comp]
  rfl

theorem face_const (v : X.cell 0) {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (hf : StrictMono f) :
    X.toSemiBase.face (degenerateSimplex X v n) f hf = degenerateSimplex X v m := by
  show X.map (X.map v (fun _ => 0) monotone_const) f hf.monotone =
    X.map v (fun _ => 0) monotone_const
  rw [X.map_comp]
  rfl

/-- Resolution data over the completely degenerate simplex at `v`. -/
def IsConst {n : ℕ} (ρ : ResolutionData E A ω R n) (v : X.cell 0) : Prop :=
  ρ.toSemiMap.toHom.app (topStdSimplex n) = degenerateSimplex X v n

theorem vert {n : ℕ} (ρ : ResolutionData E A ω R n) {v : X.cell 0} (hρ : IsConst ρ v)
    (y : (SemiBase.stdSimplex n).cell 0) : ρ.toSemiMap.toHom.app y = v :=
  (app_const ρ.toSemiMap.toHom v hρ y).trans (deg_zero v)

/-- The coefficient matrix on the generators over `v`. -/
def Mx {n : ℕ} (ρ : ResolutionData E A ω R n) {v : X.cell 0} (hρ : IsConst ρ v) {m : ℕ}
    (σ : (SemiBase.stdSimplex n).cell m) (a b : P.gen v) : R :=
  twistedCoefficientAt ρ σ (cast (congrArg P.gen (vert ρ hρ _).symm) a)
    (cast (congrArg P.gen (vert ρ hρ _).symm) b)

theorem coefAt_congr {n m : ℕ} (ρ : ResolutionData E A ω R n) (σ : (SemiBase.stdSimplex n).cell m)
    {p p' : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ)}
    {q q' : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ)}
    (hp : p = p') (hq : q = q') : twistedCoefficientAt ρ σ p q = twistedCoefficientAt ρ σ p' q' := by
  rw [hp, hq]

theorem Mx_face (F : ResolutionFaceData E A ω R) {n m : ℕ} (τ : ResolutionData E A ω R n)
    {v : X.cell 0} (hτ : IsConst τ v) (σ : (SemiBase.stdSimplex n).cell m)
    (ρ' : ResolutionData E A ω R m) (hρ' : F.face τ σ.1 σ.2 = ρ') (hc : IsConst ρ' v)
    (a b : P.gen v) : Mx τ hτ σ a b = Mx ρ' hc (topStdSimplex m) a b := by
  subst hρ'
  unfold Mx
  rw [F.twistedCoefficientAt_face]
  exact coefAt_congr τ σ
    (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm))
    (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm))

/-- A nonzero coefficient forces a nonempty flow space over the vertex. -/
theorem Mx_ne {n m : ℕ} (ρ : ResolutionData E A ω R n) {v : X.cell 0} (hρ : IsConst ρ v)
    (σ : (SemiBase.stdSimplex n).cell m) (a b : P.gen v) (h : Mx ρ hρ σ a b ≠ 0) :
    Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) m a b) := by
  unfold Mx twistedCoefficientAt at h
  split_ifs at h with hadm
  · have hadm' : 0 < m ∨
        P.action (X.toSemiBase.vertex (degenerateSimplex X v m))
          (cast (congrArg P.gen (degenerateSimplex_vertex X v m).symm) a) <
        P.action (X.toSemiBase.lastVertex (degenerateSimplex X v m))
          (cast (congrArg P.gen (degenerateSimplex_lastVertex X v m).symm) b) := by
      refine hadm.imp id (fun hlt => ?_)
      have e1 := action_cast (P := P) (vert ρ hρ ((SemiBase.stdSimplex n).vertex σ)).symm a
      have e2 := action_cast (P := P) (vert ρ hρ ((SemiBase.stdSimplex n).lastVertex σ)).symm b
      have e3 := action_cast (P := P) (degenerateSimplex_vertex X v m).symm a
      have e4 := action_cast (P := P) (degenerateSimplex_lastVertex X v m).symm b
      rw [e3, e4]
      exact lt_of_eq_of_lt e1.symm (lt_of_lt_of_eq hlt e2)
    unfold degenerateFlowSpace FModule.space
    rw [dif_pos hadm']
    by_contra hne
    refine h (twistedCoefficient_eq_zero_of_isEmpty ρ _ ⟨fun x => hne ⟨?_⟩⟩)
    refine cast ?_ x
    refine congrArg (fun T : TopCat => ↥T) ?_
    rw [ρ.pullback_fmodule]
    refine congrArg E.toFlowCategoryDiagram.X.obj ?_
    refine flowTriple_ext (P := P) rfl (heq_of_eq (app_const ρ.toSemiMap.toHom v hρ σ)) ?_ ?_
    · exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
    · exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
  · exact absurd rfl h

/-- The boundary of the degenerate 2-simplex: all vertices `w`, all edges `ρ`. -/
def bdPart (ρ : ResolutionData E A ω R 1) (w : ResolutionData E A ω R 0) :
    ∀ m : ℕ, m + 1 ≤ 2 → ResolutionData E A ω R m
  | 0, _ => w
  | 1, _ => ρ
  | _ + 2, h => absurd h (by omega)

theorem strictMono_three (f : Fin 3 → Fin 3) (hf : StrictMono f) : f = id := by
  revert hf
  revert f
  unfold StrictMono
  decide

theorem degenerateDiagonalUnit (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type)
    [Group H] (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (Γ : GradedActionGroup H)
    (_hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) (_hne : Nonempty (X.cell 0))
    (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
    (hπ : ∀ {n : ℕ} (ρ : (resolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n))
    (hb : boundaryLifting π) (_hh : hornLifting π)
    (hreg : DegenerateDiagonalRegular E A ω) : DegenerateDiagonalUnit F := by
  intro v ρ hv hf p q hpq
  have hρ : IsConst ρ v := hf
  obtain ⟨w, hw⟩ : ∃ w : ResolutionData E A ω R 0,
      w = (resolutionSemiBase F).vertex (n := 1) ρ := ⟨_, rfl⟩
  have hface : ∀ (g : Fin 1 → Fin 2) (hg : StrictMono g), F.face ρ g hg = w := by
    intro g hg
    have two : ∀ x : Fin 2, x = 0 ∨ x = Fin.last 1 := by decide
    rcases two (g 0) with h | h
    · have e : g = fun _ => 0 := funext fun i => by rw [Fin.eq_zero i]; exact h
      subst e
      exact hw.symm
    · have e : g = fun _ => Fin.last 1 := funext fun i => by rw [Fin.eq_zero i]; exact h
      subst e
      exact (hv.symm.trans hw.symm)
  have hwc : IsConst w v := by
    unfold IsConst
    rw [← hface (fun _ => 0) (strictMono_fin_one _)]
    exact (F.toSemiMap_face ρ (fun _ => 0) (strictMono_fin_one _) (topStdSimplex 0)).trans
      (app_const ρ.toSemiMap.toHom v hρ _)
  let lift : LiftBoundary π (degenerateSimplex X v 2) :=
    { part := fun m h _ _ => bdPart ρ w m h
      part_app := fun m h f hf => by
        rw [hπ, face_const]
        match m, h with
        | 0, _ => exact hwc
        | 1, _ => exact hρ
        | k + 2, h => omega
      part_face := fun {m k} h hk hmk f hf g hg => by
        have hk1 : k = 1 := by omega
        have hm0 : m = 0 := by omega
        subst hk1 hm0
        exact hface g hg }
  obtain ⟨τ, hτ1, hτ2⟩ := hb 2 (degenerateSimplex X v 2) lift
  have hτ : IsConst τ v := (hπ τ).symm.trans hτ1
  have hedgeF : ∀ (f : Fin 2 → Fin 3) (hf : StrictMono f), F.face τ f hf = ρ :=
    fun f hf => hτ2 1 (by omega) f hf
  have hvtxF : ∀ (f : Fin 1 → Fin 3) (hf : StrictMono f), F.face τ f hf = w :=
    fun f hf => hτ2 0 (by omega) f hf
  obtain ⟨c, hcd⟩ : ∃ c : P.gen v → P.gen v → R, c = Mx ρ hρ (topStdSimplex 1) := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : P.gen v → P.gen v → R, d = Mx w hwc (topStdSimplex 0) := ⟨_, rfl⟩
  obtain ⟨hm2, hhd⟩ : ∃ h : P.gen v → P.gen v → R, h = Mx τ hτ (topStdSimplex 2) := ⟨_, rfl⟩
  have hedge : ∀ (σ : (SemiBase.stdSimplex 2).cell 1) (a b : P.gen v),
      Mx τ hτ σ a b = c a b := fun σ a b => by
    rw [hcd]; exact Mx_face F τ hτ σ ρ (hedgeF σ.1 σ.2) hρ a b
  have hvtx : ∀ (σ : (SemiBase.stdSimplex 2).cell 0) (a b : P.gen v),
      Mx τ hτ σ a b = d a b := fun σ a b => by
    rw [hdd]; exact Mx_face F τ hτ σ w (hvtxF σ.1 σ.2) hwc a b
  have htop : ∀ (σ : (SemiBase.stdSimplex 2).cell 2) (a b : P.gen v),
      Mx τ hτ σ a b = hm2 a b := fun σ a b => by
    have e : σ = topStdSimplex 2 := Subtype.ext (strictMono_three σ.1 σ.2)
    rw [hhd, e]
  obtain ⟨eG, heG⟩ : ∃ eG : ∀ i : Fin 3, P.gen v → Gv τ i,
      eG = fun i a => cast (congrArg P.gen (vert τ hτ (vtx i)).symm) a := ⟨_, rfl⟩
  have eG_heq : ∀ (i : Fin 3) (a : P.gen v), HEq (eG i a) a := fun i a => by
    rw [heG]; exact cast_heq _ _
  have CM : ∀ {m : ℕ} (σ : (SemiBase.stdSimplex 2).cell m) (i j : Fin 3) (hi : σ.1 0 = i)
      (hj : σ.1 (Fin.last m) = j) (a b : P.gen v),
      FA.TwistedRelations.C τ σ i j hi hj (eG i a) (eG j b) = Mx τ hτ σ a b := by
    intro m σ i j hi hj a b
    unfold FA.TwistedRelations.C Mx
    exact coefAt_congr τ σ
      (eq_of_heq ((cast_heq _ _).trans ((eG_heq _ _).trans (cast_heq _ _).symm)))
      (eq_of_heq ((cast_heq _ _).trans ((eG_heq _ _).trans (cast_heq _ _).symm)))
  have hrel : ∀ a b : P.gen v,
      (∑ᶠ q, d a q * hm2 q b) - (∑ᶠ q, c a q * c q b) + (∑ᶠ q, hm2 a q * d q b) = - c a b := by
    intro a b
    have hm : ∀ k : Fin 3, matComp (Lm τ k) (Rm τ k) (eG 0 a) (eG (Fin.last 2) b) =
        ∑ᶠ x : P.gen v, Lm τ k (eG 0 a) (eG k x) * Rm τ k (eG k x) (eG (Fin.last 2) b) := by
      intro k
      rw [heG]
      exact (finsum_comp_equiv (Equiv.cast (congrArg P.gen (vert τ hτ (vtx k)).symm))
        (f := fun y => Lm τ k (cast (congrArg P.gen (vert τ hτ (vtx 0)).symm) a) y *
          Rm τ k y (cast (congrArg P.gen (vert τ hτ (vtx (Fin.last 2))).symm) b))).symm
    have L0 : ∀ x, Lm τ 0 (eG 0 a) (eG 0 x) = d a x := fun x =>
      (CM _ _ _ _ _ a x).trans (hvtx ⟨intervalEmb (0 : Fin 3) 0, intervalEmb_strictMono _ _⟩ a x)
    have R0 : ∀ x, Rm τ 0 (eG 0 x) (eG (Fin.last 2) b) = hm2 x b := fun x =>
      (CM _ _ _ _ _ x b).trans
        (htop ⟨intervalEmb (0 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b)
    have L1 : ∀ x, Lm τ 1 (eG 0 a) (eG 1 x) = c a x := fun x =>
      (CM _ _ _ _ _ a x).trans (hedge ⟨intervalEmb (0 : Fin 3) 1, intervalEmb_strictMono _ _⟩ a x)
    have R1 : ∀ x, Rm τ 1 (eG 1 x) (eG (Fin.last 2) b) = c x b := fun x =>
      (CM _ _ _ _ _ x b).trans
        (hedge ⟨intervalEmb (1 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b)
    have L2 : ∀ x, Lm τ 2 (eG 0 a) (eG 2 x) = hm2 a x := fun x =>
      (CM _ _ _ _ _ a x).trans (htop ⟨intervalEmb (0 : Fin 3) 2, intervalEmb_strictMono _ _⟩ a x)
    have R2 : ∀ x, Rm τ 2 (eG 2 x) (eG (Fin.last 2) b) = d x b := fun x =>
      (CM _ _ _ _ _ x b).trans
        (hvtx ⟨intervalEmb (2 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b)
    have hr := relation_succ (m := 1) τ (eG 0 a) (eG (Fin.last 2) b)
    rw [show Finset.Ico 1 (1 + 1) = {1} from rfl, Finset.sum_singleton,
      dif_pos (show 1 ≤ 1 ∧ 1 < 1 + 1 by omega)] at hr
    have C1 : ∀ (σ : (SemiBase.stdSimplex 2).cell 1) (hi : σ.1 0 = 0)
        (hj : σ.1 (Fin.last 1) = Fin.last 2),
        FA.TwistedRelations.C τ σ 0 (Fin.last 2) hi hj (eG 0 a) (eG (Fin.last 2) b) = c a b :=
      fun σ hi hj => (CM σ _ _ hi hj a b).trans (hedge σ a b)
    rw [Fin.sum_univ_three, hm 0, hm 1, hm 2] at hr
    simp only [L0, R0, L1, R1, L2, R2] at hr
    refine (?_ : _ = _)
    have hr' := hr.trans (congrArg (fun z => (-1 : R) ^ 1 * z) (C1 _ _ _))
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hr'
    linear_combination hr'
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : P.gen v,
      p₀ = cast (congrArg P.gen (vert ρ hρ ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)))) p :=
    ⟨_, rfl⟩
  have hp₀p : HEq p₀ p := by rw [hp₀]; exact cast_heq _ _
  have hc1 : c p₀ p₀ = twistedCoefficientAt ρ (topStdSimplex 1) p q := by
    rw [hcd]
    exact coefAt_congr ρ _ (eq_of_heq ((cast_heq _ _).trans hp₀p))
      (eq_of_heq ((cast_heq _ _).trans (hp₀p.trans hpq)))
  have hc2 : twistedCoefficientAt ρ (topStdSimplex 1) p q =
      twistedCoefficient ρ (diagT ρ.toSemiMap.toHom p q) := by
    unfold twistedCoefficientAt
    rw [dif_pos (Or.inl Nat.one_pos)]
    rfl
  have hunit : IsUnit (c p₀ p₀) := by
    rw [hc1, hc2]
    exact isUnit_diag ρ v hf hreg p q hpq
  rw [← hc1]
  have hV : ∀ x y : P.gen v, Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 0 x y) →
      P.action v x < P.action v y := by
    intro x y hne
    by_cases hadm : 0 < 0 ∨
        P.action (X.toSemiBase.vertex (degenerateSimplex X v 0))
          (cast (congrArg P.gen (degenerateSimplex_vertex X v 0).symm) x) <
        P.action (X.toSemiBase.lastVertex (degenerateSimplex X v 0))
          (cast (congrArg P.gen (degenerateSimplex_lastVertex X v 0).symm) y)
    · rcases hadm with h | h
      · exact absurd h (lt_irrefl 0)
      · have e3 := action_cast (P := P) (degenerateSimplex_vertex X v 0).symm x
        have e4 := action_cast (P := P) (degenerateSimplex_lastVertex X v 0).symm y
        rw [e3, e4] at h
        exact h
    · unfold degenerateFlowSpace FModule.space at hne
      rw [dif_neg hadm] at hne
      obtain ⟨z⟩ := hne
      exact z.elim
  have hstep : ∀ (i : ℕ) (x y : P.gen v), x ≠ y →
      Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) i x y) →
      Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 0 x y) := by
    intro i x y hxy hne
    by_contra h0
    exact not_isEmpty_of_nonempty _ (hreg.1 v x y hxy (not_nonempty_iff.mp h0) i)
  refine diagonal_coefficient_eq_one (P.action v) _ _ _ c hm2 d hV (hstep 1) (hstep 2)
    (fun x y h => ?_) (fun x y h => ?_) (fun x y h => ?_) p₀ (-1) (-1) ?_ hunit
  · rw [hcd] at h
    exact Mx_ne ρ hρ _ x y h
  · rw [hhd] at h
    exact Mx_ne τ hτ _ x y h
  · rw [hdd] at h
    exact Mx_ne w hwc _ x y h
  · linear_combination hrel p₀ p₀

end ImplicitAtlas.Full.FA.DiagonalUnit

end
