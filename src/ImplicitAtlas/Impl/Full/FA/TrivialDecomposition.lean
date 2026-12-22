import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Impl.Full.FA.CoarseningOrder

/-!
# The unique top decomposition (Pardon, Definition 7.1.7)

Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6), §7.1,
pp. 53–54, (7.1.1)–(7.1.6) and Definition 7.1.7.  Only the combinatorial data of (7.1.3)–(7.1.5)
is used (`FlowFactors`); the support condition on the factors is left to the F-module level.

The trivial decomposition `top t` (`ℓ = n`, `m = 1`, `j = id`, the labels `p`, `q`) has codimension
zero and every decomposition is a refinement of it: the chain `ιj = u.j` and the two endpoints of
the breakpoint chain give a coarsening `u ⟶ top t`.  A decomposition of codimension zero has
`m = 1` and `ℓ = n`, hence equals `top t`; its single factor is `t` itself.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

/-- Two flow triples with equal dimension and heterogeneously equal simplex and generators are
equal (the `allowed` field is a proposition). -/
theorem FlowTriple.ext_heq {Z : SemiBase} {P : Generators Z} {t t' : FlowTriple P}
    (hn : t.n = t'.n) (hσ : HEq t.σ t'.σ) (hp : HEq t.p t'.p) (hq : HEq t.q t'.q) :
    t = t' := by
  obtain ⟨n, σ, p, q, h⟩ := t
  obtain ⟨n', σ', p', q', h'⟩ := t'
  dsimp only at hn hσ hp hq
  subst hn
  cases hσ
  cases hp
  cases hq
  rfl

/-- The face of a simplex at a position equal to the identity is the simplex itself. -/
theorem FactorPos.face_heq_self {Z : SemiBase} {n : ℕ} (pos : FactorPos n) (σ : Z.cell n)
    (hm : pos.m = n) (h : ∀ k, (pos.emb k).val = k.val) : HEq (pos.face σ) σ := by
  obtain ⟨m, emb, strict⟩ := pos
  dsimp only at hm h
  subst hm
  have e : emb = id := funext fun k => Fin.ext (h k)
  subst e
  exact heq_of_eq (Z.face_id σ)

namespace FlowFactors

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

theorem top_m (t : FlowTriple P) : (top t).m = 1 := rfl

theorem top_ell (t : FlowTriple P) : (top t).ell = t.n := rfl

/-- The single factor index of `top t` has left breakpoint index `0`. -/
theorem top_castSucc (t : FlowTriple P) (i : Fin (top t).m) : i.castSucc = 0 := by
  have h : i.val < 1 := i.isLt
  apply Fin.ext
  simp only [Fin.coe_castSucc, Fin.val_zero]
  omega

theorem top_a_castSucc (t : FlowTriple P) (i : Fin (top t).m) : (top t).a i.castSucc = 0 :=
  (congrArg (top t).a (top_castSucc t i)).trans rfl

theorem top_a_succ (t : FlowTriple P) (i : Fin (top t).m) :
    (top t).a i.succ = Fin.last t.n := rfl

/-- The coarsening map on breakpoints: the two ends of the breakpoint chain. -/
def toTopA (u : FlowFactors t) : Fin ((top t).m + 1) → Fin (u.m + 1) :=
  Fin.cases (motive := fun _ => Fin (u.m + 1)) 0 (fun _ => Fin.last u.m)

theorem toTopA_zero (u : FlowFactors t) : toTopA u 0 = 0 := rfl

theorem toTopA_succ (u : FlowFactors t) (i : Fin (top t).m) :
    toTopA u i.succ = Fin.last u.m := rfl

theorem toTopA_strictMono (u : FlowFactors t) : StrictMono (toTopA u) := by
  intro x y hxy
  have hm : (top t).m = 1 := rfl
  induction x using Fin.cases with
  | zero =>
    induction y using Fin.cases with
    | zero => exact absurd hxy (lt_irrefl _)
    | succ y' =>
      rw [toTopA_zero, toTopA_succ, Fin.lt_def]
      simpa using u.m_pos
  | succ x' =>
    induction y using Fin.cases with
    | zero => exact absurd hxy (by rw [Fin.lt_def]; simp)
    | succ y' =>
      exfalso
      have h1 := x'.isLt
      have h2 := y'.isLt
      have h3 := Fin.lt_def.1 hxy
      simp only [Fin.val_succ] at h3
      omega

/-- Every decomposition is a refinement of the trivial one. -/
def toTop (u : FlowFactors t) : Coarsens u (top t) where
  ιa := toTopA u
  ιa_mono := toTopA_strictMono u
  ιa_first := rfl
  ιa_last := rfl
  ιj := u.j
  ιj_mono := u.j_mono
  j_comp _ := rfl
  a_comp k := by
    refine Fin.cases ?_ (fun k' => ?_) k
    · show (0 : Fin (t.n + 1)) = u.j (u.a 0)
      rw [u.a_first, u.j_first]
    · show Fin.last t.n = u.j (u.a (Fin.last u.m))
      rw [u.a_last, u.j_last]
  label_comp k := by
    refine Fin.cases ?_ (fun k' => ?_) k
    · exact u.label_first.symm
    · exact u.label_last.symm

/-- Every decomposition coarsens to the trivial one. -/
theorem le_top (u : FlowFactors t) : u ≤ top t := ⟨toTop u⟩

/-- The trivial decomposition has codimension zero. -/
theorem codim_top (t : FlowTriple P) : (top t).codim = 0 := by
  show (1 - 1) + (t.n - t.n) = 0
  omega

/-- Codimension zero characterises the trivial decomposition. -/
theorem codim_eq_zero_iff (u : FlowFactors t) : u.codim = 0 ↔ u = top t := by
  constructor
  · intro h
    have hm := u.m_pos
    have hl := u.ell_le
    unfold codim at h
    obtain ⟨c⟩ := (le_def u (top t)).mp (le_top u)
    exact c.eq_of_lengths (by show u.m = 1; omega) (by show u.ell = t.n; omega)
  · rintro rfl
    exact codim_top t

/-- The unique factor of the trivial decomposition is `t`. -/
theorem top_factor (t : FlowTriple P) (i : Fin (top t).m) : (top t).factor i = t := by
  have hpos : ((top t).pos i).m = t.n := by
    show (((top t).a i.succ).val - ((top t).a i.castSucc).val) = t.n
    rw [top_a_succ, top_a_castSucc]
    simp
  have hemb : ∀ k, (((top t).pos i).emb k).val = k.val := by
    intro k
    show ((top t).a i.castSucc).val + k.val = k.val
    rw [top_a_castSucc]
    simp
  have hs : i.succ = Fin.last (top t).m := by
    have hm : (top t).m = 1 := rfl
    have h : i.val < 1 := i.isLt
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_last]
    omega
  have hp := ((top t).factor_p_total i).trans
    ((congrArg (fun k : Fin ((top t).m + 1) =>
      (⟨Z.vertexAt t.σ ((top t).j ((top t).a k)), (top t).label k⟩ : P.total))
      (top_castSucc t i)).trans (top t).label_first)
  have hq := ((top t).factor_q_total i).trans
    ((congrArg (fun k : Fin ((top t).m + 1) =>
      (⟨Z.vertexAt t.σ ((top t).j ((top t).a k)), (top t).label k⟩ : P.total)) hs).trans
      (top t).label_last)
  refine FlowTriple.ext_heq hpos ?_ ?_ ?_
  · exact FactorPos.face_heq_self _ t.σ hpos hemb
  · exact (Sigma.mk.inj_iff.mp hp).2
  · exact (Sigma.mk.inj_iff.mp hq).2

end FlowFactors
end ImplicitAtlas.Full.FA
end
