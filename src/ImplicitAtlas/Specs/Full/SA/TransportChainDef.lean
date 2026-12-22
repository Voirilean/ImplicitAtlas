import ImplicitAtlas.Specs.Full.SA.NerveOperators

/-!
# Chains of one partition nerve with local coefficients

Pardon, Defs. A.9.9–11, (A.9.9). The coefficient of a face lives at its
first vertex. An oriented deletion transports it to the first vertex of the
remaining face. The common point used for triangle coherence can be chosen
separately for each initial simplex.
-/

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA

variable {X : Type} [TopologicalSpace X] {P : Pieces X} {p : ℕ}

instance nerveFacesDecidableEq : DecidableEq (nerveFaces P p) := Classical.typeDecidableEq _

def transportMin (S : nerveFaces P p) : ↥P.parts :=
  letI := nerveOrder P
  S.val.min' (Finset.card_pos.mp (by rw [S.2.1]; omega))

theorem transportMin_mem (S : nerveFaces P p) : transportMin S ∈ S.val := by
  letI := nerveOrder P
  exact Finset.min'_mem _ _

variable (R : Type) [CommRing R] (F : NerveTransport R P)

def transportEdge (v w : ↥P.parts) (h : (closure v.val ∩ closure w.val).Nonempty) :
    ↥(F.fiber v) →ₗ[R] ↥(F.fiber w) :=
  (F.edge v w h).hom.hom

theorem transportEdge_irrel (v w : ↥P.parts)
    (h h' : (closure v.val ∩ closure w.val).Nonempty) :
    transportEdge R F v w h = transportEdge R F v w h' := rfl

theorem transportEdge_refl (v : ↥P.parts) (h : (closure v.val ∩ closure v.val).Nonempty)
    (z : ↥(F.fiber v)) : transportEdge R F v v h z = z := by
  rw [transportEdge, F.unit]
  rfl

theorem transportEdge_triangle (a b c : ↥P.parts) (x : X) (ha : x ∈ closure a.val)
    (hb : x ∈ closure b.val) (hc : x ∈ closure c.val) (z : ↥(F.fiber a)) :
    transportEdge R F a c ⟨x, ha, hc⟩ z =
      transportEdge R F b c ⟨x, hb, hc⟩ (transportEdge R F a b ⟨x, ha, hb⟩ z) := by
  unfold transportEdge
  rw [← F.triangle a b c x ha hb hc]
  rfl

abbrev transportGroup (p : ℕ) :=
  DirectSum (nerveFaces P p) fun S => ↥(F.fiber (transportMin S))

theorem transportMin_delete_mem (S : nerveFaces P (p+1)) (a : ↥S.val) :
    transportMin (nerveDelete S a) ∈ S.val := by
  letI := nerveOrder P
  exact Finset.mem_of_mem_erase (a := a.val) (transportMin_mem (nerveDelete S a))

def transportFaceEdge (S : nerveFaces P (p+1)) (a : ↥S.val) :
    ↥(F.fiber (transportMin S)) →ₗ[R] ↥(F.fiber (transportMin (nerveDelete S a))) :=
  transportEdge R F _ _ (by
    obtain ⟨x,hx⟩ := S.2.2
    exact ⟨x, hx _ (transportMin_mem S), hx _ (transportMin_delete_mem S a)⟩)

theorem transportFaceEdge_eq (S : nerveFaces P (p+1)) (a : ↥S.val) (x : X)
    (h1 : x ∈ closure (transportMin S).val)
    (h2 : x ∈ closure (transportMin (nerveDelete S a)).val) :
    transportFaceEdge R F S a =
      transportEdge R F (transportMin S) (transportMin (nerveDelete S a)) ⟨x, h1, h2⟩ := rfl

def transportBoundary (p : ℕ) : transportGroup R F (p+1) →ₗ[R] transportGroup R F p :=
  letI := nerveOrder P
  DirectSum.toModule R _ _ fun S : nerveFaces P (p+1) =>
    ∑ a : ↥S.val, faceSign R S.val a.val •
      (DirectSum.lof R _ (fun T : nerveFaces P p => ↥(F.fiber (transportMin T)))
        (nerveDelete S a)).comp (transportFaceEdge R F S a)

theorem transportBoundary_lof (p : ℕ) (S : nerveFaces P (p+1))
    (x : ↥(F.fiber (transportMin S))) :
    letI := nerveOrder P
    transportBoundary R F p (DirectSum.lof R _ _ S x) =
      ∑ a : ↥S.val, faceSign R S.val a.val •
        DirectSum.lof R _ _ (nerveDelete S a) (transportFaceEdge R F S a x) := by
  letI := nerveOrder P
  simp only [transportBoundary, DirectSum.toModule_lof, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply]

namespace TransportChains
/- Pair the two orders of deletion as in NerveComplex. -/
variable {I : Type} [LinearOrder I]

-- Use the same deletion involution as in FaceHorizontal, now on generators.
private theorem faceSign_lt (R : Type) [CommRing R] {T : Finset I} {a b : I} (ha : a ∈ T) (h : a < b) :
    faceSign R T a * faceSign R (T.erase a) b + faceSign R T b * faceSign R (T.erase b) a = 0 := by
  have e := Finset.card_erase_add_one
    (show a ∈ T.filter (fun c => c < b) from Finset.mem_filter.mpr ⟨ha, h⟩)
  have h' : b ∉ T.filter (fun c => c < a) :=
    fun hb => (not_lt_of_gt h) (Finset.mem_filter.mp hb).2
  unfold faceSign
  rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_not_mem h', ← e, pow_succ]
  ring

private theorem faceSign_cancel (R : Type) [CommRing R] {T : Finset I} {a b : I} (ha : a ∈ T)
    (hb : b ∈ T.erase a) :
    faceSign R T a * faceSign R (T.erase a) b + faceSign R T b * faceSign R (T.erase b) a = 0 := by
  obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
  rcases lt_or_gt_of_ne hne with h | h
  · rw [add_comm]
    exact faceSign_lt R hb' h
  · exact faceSign_lt R ha h

private abbrev PairOfFaces (T : Finset I) := (a : ↥T) × ↥(T.erase a.val)

private def swapFaces {T : Finset I} (ab : PairOfFaces T) : PairOfFaces T :=
  ⟨⟨ab.2.val, (Finset.mem_erase.mp ab.2.property).2⟩,
   ⟨ab.1.val, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ab.2.property).1.symm,
    ab.1.property⟩⟩⟩

private theorem pair_cancel {T : Finset I} {M : Type} [AddCommMonoid M]
    (f : (a : ↥T) → ↥(T.erase a.val) → M)
    (cancel : ∀ ab : PairOfFaces T, f ab.1 ab.2 + f (swapFaces ab).1 (swapFaces ab).2 = 0) :
    ∑ a : ↥T, ∑ b : ↥(T.erase a.val), f a b = 0 := by
  rw [Finset.sum_sigma' Finset.univ (fun a : ↥T => (Finset.univ : Finset ↥(T.erase a.val))) f]
  apply Finset.sum_involution (fun ab _ => swapFaces ab)
  · exact fun ab _ => cancel ab
  · intro ab _ _ he
    exact (Finset.mem_erase.mp ab.2.property).1
      (congrArg (fun u : PairOfFaces T => u.1.val) he)
  · intro ab _
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · intros
    rfl

private theorem two_steps (S : nerveFaces P (p+2)) (z : ↥(F.fiber (transportMin S)))
    (a : ↥S.val) (b : ↥(nerveDelete S a).val)
    (T : nerveFaces P p) (e : nerveDelete (nerveDelete S a) b = T)
    (x : X) (h : ∀ v ∈ S.val, x ∈ closure v.val) (ht : x ∈ closure (transportMin T).val) :
    DirectSum.lof R (nerveFaces P p) (fun U => ↥(F.fiber (transportMin U)))
      (nerveDelete (nerveDelete S a) b)
      (transportFaceEdge R F (nerveDelete S a) b (transportFaceEdge R F S a z)) =
    DirectSum.lof R (nerveFaces P p) (fun U => ↥(F.fiber (transportMin U))) T
      (transportEdge R F (transportMin S) (transportMin T)
        ⟨x, h _ (transportMin_mem S), ht⟩ z) := by
  subst T
  exact congrArg _ (transportEdge_triangle R F _ (transportMin (nerveDelete S a)) _
    x (h _ (transportMin_mem S)) (h _ (transportMin_delete_mem S a)) ht z).symm

private theorem on_generator (p : ℕ) (S : nerveFaces P (p+2))
    (z : ↥(F.fiber (transportMin S))) :
    transportBoundary R F p (transportBoundary R F (p+1) (DirectSum.lof R _ _ S z)) = 0 := by
  letI := nerveOrder P
  obtain ⟨x,hx⟩ := S.2.2
  simp only [transportBoundary_lof, map_sum, map_smul, Finset.smul_sum, smul_smul]
  apply pair_cancel (T := S.val)
  intro ab
  let T := nerveDelete (nerveDelete S ab.1) ab.2
  have e : nerveDelete (nerveDelete S (swapFaces ab).1) (swapFaces ab).2 = T :=
    Subtype.ext Finset.erase_right_comm
  have ht : x ∈ closure (transportMin T).val :=
    hx _ (Finset.mem_of_mem_erase (a := ab.1.val)
      (transportMin_delete_mem (nerveDelete S ab.1) ab.2))
  rw [two_steps R F S z ab.1 ab.2 T rfl x hx ht,
      two_steps R F S z _ _ T e x hx ht, ← add_smul]
  change (faceSign R S.val ab.1.val * faceSign R (S.val.erase ab.1.val) ab.2.val +
    faceSign R S.val ab.2.val * faceSign R (S.val.erase ab.2.val) ab.1.val) • _ = _
  rw [faceSign_cancel R ab.1.property ab.2.property, zero_smul]
end TransportChains

theorem transportBoundary_sq (p : ℕ) (x : transportGroup R F (p+2)) :
    transportBoundary R F p (transportBoundary R F (p+1) x) = 0 := by
  have h : (transportBoundary R F p).comp (transportBoundary R F (p+1)) = 0 := by
    apply DirectSum.linearMap_ext R
    intro S
    exact LinearMap.ext (TransportChains.on_generator R F p S)
  exact DFunLike.congr_fun h x

namespace TransportChains
def obj : ℤ → ModuleCat.{0} R
  | .ofNat 0 => ModuleCat.of R (transportGroup R F 0)
  | .ofNat (_+1) => ModuleCat.of R (Fin 0 → R)
  | .negSucc p => ModuleCat.of R (transportGroup R F (p+1))

def step : (n : ℤ) → obj R F n ⟶ obj R F (n+1)
  | .ofNat _ => 0
  | .negSucc 0 => ModuleCat.ofHom (transportBoundary R F 0)
  | .negSucc (p+1) => ModuleCat.ofHom (transportBoundary R F (p+1))

theorem step_sq : ∀ n : ℤ, step R F n ≫ step R F (n+1) = 0
  | .ofNat n => by rw [step, Limits.zero_comp]
  | .negSucc 0 => by
    change _ ≫ (0 : obj R F 0 ⟶ obj R F 1) = 0
    rw [Limits.comp_zero]
  | .negSucc (p+1) => by
    ext x
    cases p with
    | zero => exact transportBoundary_sq R F 0 x
    | succ p => exact transportBoundary_sq R F (p+1) x
end TransportChains

def transportComplex : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (TransportChains.obj R F) (TransportChains.step R F) (TransportChains.step_sq R F)

theorem transportComplex_positive (n : ℤ) (h : 0 < n) :
    Subsingleton ((transportComplex R F).X n) := by
  match n with
  | .ofNat (k+1) => exact inferInstanceAs (Subsingleton (Fin 0 → R))
  | .ofNat 0 => exact (lt_irrefl (0 : ℤ) h).elim
  | .negSucc k => exact (not_lt_of_ge (Int.negSucc_le_zero k) h).elim

theorem transportComplex_X_negSucc (p : ℕ) :
    (transportComplex R F).X (Int.negSucc p) = ModuleCat.of R (transportGroup R F (p+1)) := rfl

theorem transportComplex_d_zero :
    (transportComplex R F).d (Int.negSucc 0) (Int.negSucc 0 + 1) =
      ModuleCat.ofHom (transportBoundary R F 0) := CochainComplex.of_d _ _ _ _

theorem transportComplex_d_succ (p : ℕ) :
    (transportComplex R F).d (Int.negSucc (p+1)) (Int.negSucc (p+1) + 1) =
      ModuleCat.ofHom (transportBoundary R F (p+1)) := CochainComplex.of_d _ _ _ _

theorem transportComplex_d_nonneg (n : ℕ) :
    (transportComplex R F).d (Int.ofNat n) (Int.ofNat n + 1) = 0 :=
  CochainComplex.of_d (TransportChains.obj R F) (TransportChains.step R F)
    (TransportChains.step_sq R F) (Int.ofNat n)

end ImplicitAtlas.Full.SA
end
