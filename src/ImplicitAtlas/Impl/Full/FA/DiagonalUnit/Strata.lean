import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.DegenerateDescent.Diagonal

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes*, arXiv:1309.2370v6, §7.7:
the diagonal flow triple of a resolution loop over a degenerate edge. Under Definition 7.7.6
(i)--(ii) its only stratum is the top one, and the data of (ii) pull back to it.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Classical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.DiagonalUnit

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

variable {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram X.toSemiBase P H}

theorem action_cast {A B : X.toSemiBase.cell 0} (h : A = B) (x : P.gen A) :
    P.action B (cast (congrArg P.gen h) x) = P.action A x := by
  subst h; rfl

theorem deg_zero (v : X.cell 0) : degenerateSimplex X v 0 = v := by
  unfold degenerateSimplex
  have h : X.map v (fun _ : Fin 1 => (0 : Fin 1)) monotone_const = X.map v id monotone_id := by
    congr 1
    exact funext fun j => (Fin.eq_zero j).symm
  rw [h]
  exact X.map_id v

theorem app_deg (f : SemiBase.Hom (SemiBase.stdSimplex 1) X.toSemiBase) (v : X.cell 0)
    (hf : f.app (topStdSimplex 1) = degenerateSimplex X v 1) {n : ℕ}
    (σ : (SemiBase.stdSimplex 1).cell n) : f.app σ = degenerateSimplex X v n := by
  have e : σ = (SemiBase.stdSimplex 1).face (topStdSimplex 1) σ.1 σ.2 := Subtype.ext rfl
  refine (congrArg (fun s => f.app s) e).trans ((f.comm _ _ _).trans ?_)
  rw [hf]
  show X.map (X.map v (fun _ => 0) monotone_const) σ.1 σ.2.monotone =
    X.map v (fun _ => 0) monotone_const
  rw [X.map_comp]
  rfl

theorem app_vertex (f : SemiBase.Hom (SemiBase.stdSimplex 1) X.toSemiBase) (v : X.cell 0)
    (hf : f.app (topStdSimplex 1) = degenerateSimplex X v 1)
    (y : (SemiBase.stdSimplex 1).cell 0) : f.app y = v :=
  (app_deg f v hf y).trans (deg_zero v)

theorem total_heq {α : Type*} {β : α → Type*} {a b : (z : α) × β z} (h : a = b) : HEq a.2 b.2 := by
  subst h; rfl

theorem flowTriple_ext {t t' : FlowTriple P} (hn : t.n = t'.n) (hσ : HEq t.σ t'.σ)
    (hp : HEq t.p t'.p) (hq : HEq t.q t'.q) : t = t' := by
  obtain ⟨n, σ, p, q, h⟩ := t
  obtain ⟨n', σ', p', q', h'⟩ := t'
  dsimp only at hn hσ hp hq
  subst hn
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  rfl

/-- A nonempty flow space over a degenerate simplex forces `a(p) ≤ a(q)` (Def. 7.7.6 (i)). -/
theorem action_le_of_flow {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A}
    (hreg : DegenerateDiagonalRegular E A ω) (v : X.cell 0) (r : FlowTriple P) (a b : P.gen v)
    (hσ : r.σ = degenerateSimplex X v r.n) (hp : HEq r.p a) (hq : HEq r.q b)
    (hne : Nonempty (E.X.obj r)) : P.action v a ≤ P.action v b := by
  obtain ⟨n, σ, p, q, hal⟩ := r
  dsimp only at hσ hp hq
  subst hσ
  have ep : p = cast (congrArg P.gen (degenerateSimplex_vertex X v n).symm) a :=
    eq_of_heq (hp.trans (cast_heq _ _).symm)
  have eq : q = cast (congrArg P.gen (degenerateSimplex_lastVertex X v n).symm) b :=
    eq_of_heq (hq.trans (cast_heq _ _).symm)
  subst ep eq
  by_cases hab : a = b
  · rw [hab]
  have hfn : Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) n a b) := by
    unfold degenerateFlowSpace FModule.space
    rw [dif_pos hal]
    exact hne
  have h0 : Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 0 a b) := by
    rw [← not_isEmpty_iff]
    intro he
    exact (not_isEmpty_iff.mpr hfn) (hreg.1 v a b hab he n)
  unfold degenerateFlowSpace FModule.space at h0
  split at h0
  · next hc =>
    rcases hc with hc | hc
    · omega
    · have e1 := action_cast (P := P) (degenerateSimplex_vertex X v 0).symm a
      have e2 := action_cast (P := P) (degenerateSimplex_lastVertex X v 0).symm b
      exact le_of_lt (e1 ▸ e2 ▸ hc)
  · exact h0.elim fun x => x.elim

section Pullback

variable (f : SemiBase.Hom (SemiBase.stdSimplex 1) X.toSemiBase) (v : X.cell 0)
  (hf : f.app (topStdSimplex 1) = degenerateSimplex X v 1)
  (p : (Generators.pullback f P).gen ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)))
  (q : (Generators.pullback f P).gen ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1)))

/-- The diagonal triple over the top edge of `Δ¹`. -/
def diagT : FlowTriple (Generators.pullback f P) :=
  ⟨1, topStdSimplex 1, p, q, Or.inl Nat.one_pos⟩

/-- The generator of `P_v` underlying `p`. -/
def p₀ : P.gen v := cast (congrArg P.gen (app_vertex f v hf _)) p

theorem along_diag (hpq : HEq p q) :
    (diagT f p q).along f = diagTriple v (p₀ f v hf p) := by
  have hp : HEq ((diagT f p q).along f).p p := cast_heq _ _
  have hq : HEq ((diagT f p q).along f).q q := cast_heq _ _
  have h0 : HEq (p₀ f v hf p) p := cast_heq _ _
  refine flowTriple_ext rfl (heq_of_eq hf) ?_ ?_
  · exact hp.trans (h0.symm.trans (cast_heq _ _).symm)
  · exact hq.trans (hpq.symm.trans (h0.symm.trans (cast_heq _ _).symm))

variable {A : EquivariantCornerAtlas E} {ω : CornerAtlas.EquivariantCoherentOrientation E A}
  (hreg : DegenerateDiagonalRegular E A ω)
  (W : FModule TopCat (Generators.pullback f P)) (hW : W = E.X.pullback f)

include hf hreg hW in
/-- Every factorization of the diagonal triple with factors in the support is trivial. -/
theorem codim_diag (hpq : HEq p q) (u : FlowFactors (diagT f p q))
    (hs : ∀ i, W.Supp (u.factor i)) : u.codim = 0 := by
  have hvtx : ∀ y : (SemiBase.stdSimplex 1).cell 0, f.app y = v := app_vertex f v hf
  have hell : u.ell = 1 := by
    have h1 : u.ell + 1 ≤ 1 + 1 := by
      have := Fintype.card_le_of_injective u.j u.j_mono.injective
      rw [Fintype.card_fin, Fintype.card_fin] at this
      exact this
    have h2 : u.ell ≠ 0 := by
      intro h0
      have hl := u.j_last
      have e : Fin.last u.ell = 0 := by ext; simp [h0]
      rw [e, u.j_first] at hl
      have := congrArg Fin.val hl
      rw [Fin.val_zero, Fin.val_last] at this
      exact Nat.zero_ne_one this
    omega
  have hm0 : u.m ≠ 0 := by
    intro h0
    have hl := u.a_last
    have e : Fin.last u.m = 0 := by ext; simp [h0]
    rw [e, u.a_first] at hl
    have := congrArg Fin.val hl
    rw [Fin.val_zero, Fin.val_last] at this
    omega
  have hm : u.m = 1 := by
    by_contra hm1
    have h2 : 2 ≤ u.m := by omega
    let lab : Fin (u.m + 1) → P.gen v := fun k => cast (congrArg P.gen (hvtx _)) (u.label k)
    let act : Fin (u.m + 1) → ℝ := fun k => P.action v (lab k)
    have hact : ∀ k, act k = (Generators.pullback f P).action _ (u.label k) :=
      fun k => action_cast (hvtx _) _
    have hstep : ∀ i : Fin u.m, act i.castSucc ≤ act i.succ ∧
        (u.a i.castSucc = u.a i.succ → act i.castSucc < act i.succ) := by
      intro i
      rcases u.admissible i with hlt | hlt
      · refine ⟨?_, fun h => absurd h (ne_of_lt hlt)⟩
        have hne := FModule.nonempty_of_supp W (u.factor i) (hs i)
        rw [hW] at hne
        change Nonempty (E.X.obj ((u.factor i).along f)) at hne
        refine action_le_of_flow hreg v ((u.factor i).along f) (lab i.castSucc) (lab i.succ)
          (app_deg f v hf _) ?_ ?_ hne
        · have h1 : HEq ((u.factor i).along f).p (u.factor i).p := cast_heq _ _
          have h3 := total_heq (u.factor_p_total i)
          exact h1.trans (h3.trans (cast_heq _ _).symm)
        · have h1 : HEq ((u.factor i).along f).q (u.factor i).q := cast_heq _ _
          have h3 := total_heq (u.factor_q_total i)
          exact h1.trans (h3.trans (cast_heq _ _).symm)
      · have h' : act i.castSucc < act i.succ := by
          rw [hact, hact]
          exact hlt
        exact ⟨le_of_lt h', fun _ => h'⟩
    have hmono : Monotone act := Fin.monotone_iff_le_succ.mpr fun i => (hstep i).1
    have hex : ∃ i : Fin u.m, u.a i.castSucc = u.a i.succ := by
      let i0 : Fin u.m := ⟨0, by omega⟩
      let i1 : Fin u.m := ⟨1, by omega⟩
      by_cases h : u.a i0.castSucc = u.a i0.succ
      · exact ⟨i0, h⟩
      refine ⟨i1, ?_⟩
      have e0 : i0.castSucc = 0 := Fin.ext rfl
      have e1 : i1.castSucc = i0.succ := Fin.ext rfl
      have a0 : (u.a i0.castSucc).val = 0 := by rw [e0, u.a_first]; rfl
      have b1 := (u.a i0.succ).isLt
      have b2 := (u.a i1.succ).isLt
      have mo := Fin.le_def.1 (u.a_mono (Fin.castSucc_le_succ i1))
      rw [e1] at mo ⊢
      have ne0 : (u.a i0.succ).val ≠ 0 := fun hz => h (Fin.ext (by rw [a0, hz]))
      apply Fin.ext
      omega
    obtain ⟨i, hi⟩ := hex
    have hlt := (hstep i).2 hi
    have h0 : act 0 = act (Fin.last u.m) := by
      rw [hact, hact]
      have e1 := congrArg (fun z : (Generators.pullback f P).total =>
        (Generators.pullback f P).action z.1 z.2) u.label_first
      have e2 := congrArg (fun z : (Generators.pullback f P).total =>
        (Generators.pullback f P).action z.1 z.2) u.label_last
      refine e1.trans (Eq.trans ?_ e2.symm)
      change (Generators.pullback f P).action _ p = (Generators.pullback f P).action _ q
      have hp' := action_cast (P := P) (hvtx ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1))) p
      have hq' := action_cast (P := P)
        (hvtx ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1))) q
      refine hp'.symm.trans (Eq.trans ?_ hq')
      exact congrArg (P.action v)
        (eq_of_heq ((cast_heq _ _).trans (hpq.trans (cast_heq _ _).symm)))
    have h3 := lt_of_le_of_lt (hmono (Fin.zero_le i.castSucc))
      (lt_of_lt_of_le hlt (hmono (Fin.le_last i.succ)))
    exact absurd h0 (ne_of_lt h3)
  show (u.m - 1) + (1 - u.ell) = 0
  omega

include hf hreg hW in
theorem subsingleton_strata (hpq : HEq p q) : Subsingleton (FModule.Strata W (diagT f p q)) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  rw [(FlowFactors.codim_eq_zero_iff a.1).mp (codim_diag f v hf p q hreg W hW hpq a.1 a.2),
    (FlowFactors.codim_eq_zero_iff b.1).mp (codim_diag f v hf p q hreg W hW hpq b.1 b.2)]

end Pullback

/-! ### The data of Def. 7.7.6 (ii) on a triple equal to the diagonal one -/

section Data

variable {A : EquivariantCornerAtlas E} {ω : CornerAtlas.EquivariantCoherentOrientation E A}
  (hreg : DegenerateDiagonalRegular E A ω) (v : X.cell 0) (a : P.gen v) (r : FlowTriple P)
  (hr : r = diagTriple v a)

include hreg hr in
theorem obj_nonempty : Nonempty (E.X.obj r) := by
  subst hr; exact (hreg.2 v a).1

include hreg hr in
theorem obj_subsingleton : Subsingleton (E.X.obj r) := by
  subst hr; exact (hreg.2 v a).2.1

include hreg hr in
theorem all_reg (s : E.X.Strata r)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index r s))
    (y : (A.atlas r s).atlas.charts.space I) : y ∈ (A.atlas r s).atlas.charts.reg I := by
  subst hr; exact (hreg.2 v a).2.2.1 s I y

include hreg hr in
theorem omega_generates (h : E.X.Supp r)
    (x : CornerSpace E.toFlowCategoryDiagram r (FModule.Strata.top E.X r h)) :
    ∃ φ : ↥((ω.O r (FModule.Strata.top E.X r h)).fiber x) ≃ₗ[ℤ] ℤ, φ (ω.ω r h x) = 1 := by
  subst hr; exact (hreg.2 v a).2.2.2 h x

end Data

end ImplicitAtlas.Full.FA.DiagonalUnit

end
