import ImplicitAtlas.Specs.Full.HA.GradedCoefficients

/-!
# Homotopy descent on compacta
Pardon, A.2.5–13 and A.5.1–5. All definitions work over a commutative ring.
The assertions are separate from the predicates defining descent and purity.
-/
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- A.2.5, first condition. -/
def emptyDescent (F : KComplex R X) : Prop :=
  Acyclic (F.obj ⟨∅, isCompact_empty⟩)

/-- A.2.5 (hShK2). Every cocycle in the three-column total complex
is a boundary. The internal differentials have signs +, −, +. -/
def mvDescent (F : KComplex R X) : Prop :=
  ∀ (A B U I : KSet X) (_ : U.1 = A.1 ∪ B.1) (_ : I.1 = A.1 ∩ B.1)
    (ha : A.1 ⊆ U.1) (hb : B.1 ⊆ U.1) (ia : I.1 ⊆ A.1) (ib : I.1 ⊆ B.1)
    (n : ℤ) (z : (F.obj U).X n) (a : (F.obj A).X (n-1))
    (b : (F.obj B).X (n-1)) (t : (F.obj I).X (n-2)),
    (F.obj U).d n (n+1) z = 0 →
    (F.res U A ha).f n z = (F.obj A).d (n-1) n a →
    (F.res U B hb).f n z = (F.obj B).d (n-1) n b →
    (F.res A I ia).f (n-1) a - (F.res B I ib).f (n-1) b +
      (F.obj I).d (n-2) (n-1) t = 0 →
    ∃ (y : (F.obj U).X (n-1)) (u : (F.obj A).X (n-2))
      (v : (F.obj B).X (n-2)) (w : (F.obj I).X (n-3)),
      (F.obj U).d (n-1) n y = z ∧
      (F.res U A ha).f (n-1) y - (F.obj A).d (n-2) (n-1) u = a ∧
      (F.res U B hb).f (n-1) y - (F.obj B).d (n-2) (n-1) v = b ∧
      (F.res A I ia).f (n-2) u - (F.res B I ib).f (n-2) v +
        (F.obj I).d (n-3) (n-2) w = t


/-- Restriction on actual cohomology modules, in any degree. -/
def resH (F : KComplex R X) (i : ℤ) (K L : KSet X) (h : L.1 ⊆ K.1) :
    (F.obj K).homology i ⟶ (F.obj L).homology i :=
  HomologicalComplex.homologyMap (F.res K L h) i

/-- For a filtered family of compact supersets of K, the comparison on H^i
is onto and has trivial kernel. The family is described by its range.
Filtered colimits of modules are exact. -/
def classComparison (F : KComplex R X) (K : KSet X) (S : Set (KSet X)) (i : ℤ) : Prop :=
  (∀ a : (F.obj K).homology i, ∃ (L : KSet X) (_ : L ∈ S) (h : K.1 ⊆ L.1)
    (b : (F.obj L).homology i), resH F i L K h b = a) ∧
  (∀ (L : KSet X), L ∈ S → ∀ (h : K.1 ⊆ L.1) (b : (F.obj L).homology i),
    resH F i L K h b = 0 →
    ∃ (M : KSet X) (_ : M ∈ S) (g : M.1 ⊆ L.1), resH F i L M g b = 0)

/-- A.2.5, third condition. Compact neighbourhoods are cofinal on the
locally compact Hausdorff spaces of Convention A.0.1. -/
def compactContinuity (F : KComplex R X) : Prop :=
  ∀ (K : KSet X) (i : ℤ), classComparison F K {L | K.1 ⊆ interior L.1} i

/-- A.2.5. No stalk criterion or derived adjunction is assumed. -/
def homK (F : KComplex R X) : Prop :=
  emptyDescent F ∧ mvDescent F ∧ compactContinuity F

/-- A.5.1(ii). The same bound works throughout a neighbourhood of x. -/
def weakLower (F : KComplex R X) : Prop :=
  ∀ x : X, ∃ (U : Set X) (N : ℤ), IsOpen U ∧ x ∈ U ∧
    ∀ K : KSet X, K.1 ⊆ U → ∀ i : ℤ, i ≤ N → Subsingleton ↥((F.obj K).homology i)

/-- A.5.1. Weak vanishing is an independent hypothesis (A.5.2). -/
def pureK (F : KComplex R X) : Prop :=
  homK F ∧ (∀ (x : X) (i : ℤ), i ≠ 0 → Subsingleton ↥((pointValue F x).homology i)) ∧
    weakLower F

/-- Image of a compactum under inclusion of a subspace. -/
def ambientK (S : Set X) (K : KSet S) : KSet X :=
  ⟨Subtype.val '' K.1, K.2.image continuous_subtype_val⟩

/-- Restriction to a subspace, the inclusion case of A.3. -/
def restrictK (F : KComplex R X) (S : Set X) : KComplex R S where
  obj K := F.obj (ambientK S K)
  res K L h := F.res (ambientK S K) (ambientK S L) (Set.image_mono h)
  res_id _ := F.res_id _
  res_comp _ _ _ h g := F.res_comp _ _ _ (Set.image_mono h) (Set.image_mono g)

/-- The cone map on a naturality square, in the shifted convention of HA01. -/
def coneRestriction {F G : KComplex R X} (u : KArrow F G)
    (K L : KSet X) (h : L.1 ⊆ K.1) : cone (u.app K) ⟶ cone (u.app L) where
  f i := ModuleCat.ofHom (LinearMap.prodMap ((F.res K L h).f (i+1)).hom ((G.res K L h).f i).hom)
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a,b⟩
    rw [cone_d, cone_d]
    have hc := congrArg (fun f : F.obj K ⟶ G.obj L => f.f (i+1)) (u.naturality K L h)
    simp only [HomologicalComplex.comp_f] at hc
    have hn := congrArg (fun f : (F.obj K).X (i+1) ⟶ (G.obj L).X (i+1) => f a) hc
    have hf := congrArg (fun f : (F.obj K).X (i+1) ⟶ (F.obj L).X (i+1+1) => f a)
      ((F.res K L h).comm (i+1) (i+1+1))
    have hg := congrArg (fun f : (G.obj K).X i ⟶ (G.obj L).X (i+1) => f b)
      ((G.res K L h).comm i (i+1))
    simp only [ModuleCat.comp_apply] at hn hf hg
    change coneD (u.app L) i ((F.res K L h).f (i+1) a, (G.res K L h).f i b) =
      ((F.res K L h).f (i+1+1) (coneD (u.app K) i (a,b)).1,
       (G.res K L h).f (i+1) (coneD (u.app K) i (a,b)).2)
    rw [coneD_apply, coneD_apply, map_smul, map_add, hf, hg, hn]

/-- Objectwise mapping cone with actual restriction maps. -/
def kCone {F G : KComplex R X} (u : KArrow F G) : KComplex R X where
  obj K := cone (u.app K)
  res := coneRestriction u
  res_id K := by
    apply HomologicalComplex.hom_ext
    intro i
    simp only [coneRestriction, F.res_id, G.res_id, HomologicalComplex.id_f]
    rfl
  res_comp K L M h g := by
    apply HomologicalComplex.hom_ext
    intro i
    simp only [HomologicalComplex.comp_f, coneRestriction]
    rw [← F.res_comp K L M h g, ← G.res_comp K L M h g]
    rfl

/-- A.1.4 applied to the cohomology presheaf in degree i. The second
condition is the equalizer property, with no surjectivity on intersections. -/
def sheafH (F : KComplex R X) (i : ℤ) : Prop :=
  Subsingleton ↥((F.obj ⟨∅, isCompact_empty⟩).homology i) ∧
  (∀ (A B U I : KSet X), U.1 = A.1 ∪ B.1 → I.1 = A.1 ∩ B.1 →
    ∀ (ha : A.1 ⊆ U.1) (hb : B.1 ⊆ U.1) (ia : I.1 ⊆ A.1) (ib : I.1 ⊆ B.1)
      (a : (F.obj A).homology i) (b : (F.obj B).homology i),
      resH F i A I ia a = resH F i B I ib b →
      ∃! z : (F.obj U).homology i, resH F i U A ha z = a ∧ resH F i U B hb z = b) ∧
  (∀ K : KSet X, classComparison F K {L | K.1 ⊆ interior L.1} i)

/-- Short exactness of a filtration step, sectionwise in each degree. -/
def kShortExact {A B C : KComplex R X} (u : KArrow A B) (v : KArrow B C) : Prop :=
  ∀ (K : KSet X) (i : ℤ),
    Function.Injective ((u.app K).f i) ∧
    Function.Exact ((u.app K).f i) ((v.app K).f i) ∧
    Function.Surjective ((v.app K).f i)

/-- A finite filtration with explicit quotient complexes. No splitting is assumed. -/
structure KFiltration (F : KComplex R X) (n : ℕ) where
  stage : Fin (n+1) → KComplex R X
  start : ∀ (K : KSet X) (i : ℤ), Subsingleton ↥(((stage 0).obj K).X i)
  finish : stage (Fin.last n) = F
  graded : Fin n → KComplex R X
  inc : ∀ j : Fin n, KArrow (stage j.castSucc) (stage j.succ)
  proj : ∀ j : Fin n, KArrow (stage j.succ) (graded j)
  exactStep : ∀ j : Fin n, kShortExact (inc j) (proj j)

/-- A.5.3(i), stronger than the local lower bound. -/
def strongLower (F : KComplex R X) : Prop :=
  ∀ (K : KSet X) (i : ℤ), i < 0 → Subsingleton ↥((F.obj K).homology i)

namespace DescentStatement
/-- A.2.10, each of the three conditions separately. -/
def quasiIso [T2Space X] [LocallyCompactSpace X] {F G : KComplex R X} (u : KArrow F G) : Prop :=
  objectwiseIso u →
  (emptyDescent F ↔ emptyDescent G) ∧ (mvDescent F ↔ mvDescent G) ∧
    (compactContinuity F ↔ compactContinuity G)

/-- A.2.10–11: the cone has a two-step filtration by a complex and a shift. -/
def coneClosed [T2Space X] [LocallyCompactSpace X] {F G : KComplex R X} (u : KArrow F G) : Prop :=
  homK F → homK G → homK (kCone u)

/-- A.2.11 for a filtration with n graded pieces. -/
def extension [T2Space X] [LocallyCompactSpace X] {F : KComplex R X} {n : ℕ} (P : KFiltration F n) : Prop :=
  (∀ j, homK (P.graded j)) → homK F

/-- A.2.12 and its shifts, requiring only the preceding degree to vanish. -/
def lowest [T2Space X] [LocallyCompactSpace X] (F : KComplex R X) (i : ℤ) : Prop :=
  homK F → (∀ K, Subsingleton ↥((F.obj K).homology (i-1))) → sheafH F i

/-- A.2.13, using only the continuity condition. The compact intersection
is specified extensionally. The nonempty family is directed by shrinking. -/
def filteredIntersection [T2Space X] [LocallyCompactSpace X] (F : KComplex R X) : Prop :=
  compactContinuity F → ∀ S : Set (KSet X), S.Nonempty →
    (∀ A ∈ S, ∀ B ∈ S, ∃ C ∈ S, C.1 ⊆ A.1 ∩ B.1) →
    ∀ K : KSet X, K.1 = ⋂ L ∈ S, L.1 → ∀ i : ℤ, classComparison F K S i

/-- Restriction to a locally compact subspace, A.3 and the proof of A.5.3. -/
def restriction [T2Space X] [LocallyCompactSpace X] (F : KComplex R X) (S : Set X) [LocallyCompactSpace S] : Prop :=
  (homK F → homK (restrictK F S)) ∧ (pureK F → pureK (restrictK F S))

/-- A.5.3. The two conclusions are not fields of purity. -/
def strongVanishing [T2Space X] [LocallyCompactSpace X] (F : KComplex R X) : Prop :=
  pureK F → strongLower F ∧ sheafH F 0

/-- A.5.5. No disjointness is required. -/
def openClosed [T2Space X] [LocallyCompactSpace X] (F : KComplex R X) : Prop :=
  homK F → ∀ U Z : Set X, IsOpen U → IsClosed Z → U ∪ Z = Set.univ →
    pureK (restrictK F U) → pureK (restrictK F Z) → pureK F

end DescentStatement

end ImplicitAtlas.Full.HA
end
