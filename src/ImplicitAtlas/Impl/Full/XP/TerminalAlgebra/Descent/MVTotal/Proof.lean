import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Total
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Continuity

/-!
# Pardon A.2.10–11

Each of the three clauses of a homotopy K-sheaf is the acyclicity of a system
of complexes built functorially from the presheaf: its value on the empty set,
the three-column total complex of (hShK2), and the restriction cones over
compact neighbourhoods. These constructions preserve sectionwise short exact
sequences, commute with shifts and are acyclic on objectwise acyclic
presheaves. Invariance under quasi-isomorphism, closure under cones and closure
under finite filtrations then follow uniformly.
-/

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- The inclusion of the target into the objectwise mapping cone. -/
def kConeIncl {F G : KComplex R X} (u : KArrow F G) : KArrow G (kCone u) where
  app K := coneIncl (u.app K)
  naturality K L h := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change (((0 : (F.obj L).X (n+1)), (G.res K L h).f n y) : (F.obj L).X (n+1) × (G.obj L).X n) =
      ((F.res K L h).f (n+1) 0, (G.res K L h).f n y)
    rw [map_zero]

/-- The projection of the objectwise mapping cone to the shifted source. -/
def kConeProj {F G : KComplex R X} (u : KArrow F G) : KArrow (kCone u) (objectwiseShift F 1) where
  app K := coneProj (u.app K)
  naturality K L h := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    rfl

theorem kCone_shortExact {F G : KComplex R X} (u : KArrow F G) :
    kShortExact (kConeIncl u) (kConeProj u) := by
  intro K n
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    exact congrArg (fun p : (F.obj K).X (n+1) × (G.obj K).X n => p.2) h
  · rintro ⟨a, b⟩
    change a = 0 ↔ ∃ y : (G.obj K).X n,
      (((0 : (F.obj K).X (n+1)), y) : (F.obj K).X (n+1) × (G.obj K).X n) = (a, b)
    constructor
    · intro h
      exact ⟨b, by rw [h]⟩
    · rintro ⟨y, e⟩
      exact (congrArg Prod.fst e).symm
  · intro a
    exact ⟨((a, 0) : (F.obj K).X (n+1) × (G.obj K).X n), rfl⟩

/-- A functorial system of complexes detecting one clause of the sheaf property. -/
structure KTest (R X : Type) [CommRing R] [TopologicalSpace X] (ι : Type) [Preorder ι] where
  sys : KComplex R X → CSystem R ι
  map : ∀ {F G : KComplex R X}, KArrow F G → CSystem.Hom (sys F) (sys G)
  short : ∀ {A B C : KComplex R X} (u : KArrow A B) (v : KArrow B C), kShortExact u v →
    CSystem.ShortExact (map u) (map v)
  shift : ∀ F, CSystem.Shift (sys (objectwiseShift F 1)) (sys F)
  acyclic : ∀ F, (∀ K, Acyclic (F.obj K)) → (sys F).Acyclic

namespace KTest
variable {ι : Type} [Preorder ι] (τ : KTest R X ι)

/-- A.2.11: closure under finite filtrations. -/
theorem of_filtration {F : KComplex R X} {n : ℕ} (P : KFiltration F n)
    (h : ∀ j, (τ.sys (P.graded j)).Acyclic) : (τ.sys F).Acyclic := by
  have key : ∀ k : Fin (n+1), (τ.sys (P.stage k)).Acyclic := by
    intro k
    induction k using Fin.induction with
    | zero =>
      refine τ.acyclic _ fun K q z _ => ?_
      have := P.start K q
      exact ⟨0, Subsingleton.elim _ _⟩
    | succ j ih => exact CSystem.acyclic_middle (τ.short _ _ (P.exactStep j)) ih (h j)
  have e := key (Fin.last n)
  rwa [P.finish] at e

/-- A.2.10–11: the cone is an extension of the shifted source by the target. -/
theorem of_cone {F G : KComplex R X} (u : KArrow F G) (hF : (τ.sys F).Acyclic)
    (hG : (τ.sys G).Acyclic) : (τ.sys (kCone u)).Acyclic :=
  CSystem.acyclic_middle (τ.short _ _ (kCone_shortExact u)) hG ((τ.shift F).acyclic_iff.mpr hF)

/-- A.2.10: invariance under objectwise quasi-isomorphisms. -/
theorem iff_of_quasiIso {F G : KComplex R X} (u : KArrow F G) (hu : objectwiseIso u) :
    (τ.sys F).Acyclic ↔ (τ.sys G).Acyclic := by
  have hc : (τ.sys (kCone u)).Acyclic :=
    τ.acyclic _ fun K => (cone_acyclic_proof (u.app K)).mp (hu K)
  have hx := τ.short _ _ (kCone_shortExact u)
  constructor
  · intro hF
    exact CSystem.acyclic_sub hx hc ((τ.shift F).acyclic_iff.mpr hF)
  · intro hG
    exact (τ.shift F).acyclic_iff.mp (CSystem.acyclic_quotient hx hG hc)

end KTest

/-- The value on the empty set. -/
def emptyTest : KTest R X Unit where
  sys F := CSystem.const (F.obj ⟨∅, isCompact_empty⟩)
  map u := CSystem.constHom (u.app ⟨∅, isCompact_empty⟩)
  short _ _ h := CSystem.const_shortExact (h ⟨∅, isCompact_empty⟩)
  shift F := CSystem.constShift (F.obj ⟨∅, isCompact_empty⟩)
  acyclic _ h := (CSystem.const_acyclic_iff _).mpr (h _)

/-- The data of one Mayer–Vietoris square of compacta. -/
structure MVData (X : Type) [TopologicalSpace X] where
  A : KSet X
  B : KSet X
  U : KSet X
  I : KSet X
  hU : U.1 = A.1 ∪ B.1
  hI : I.1 = A.1 ∩ B.1
  ha : A.1 ⊆ U.1
  hb : B.1 ⊆ U.1
  ia : I.1 ⊆ A.1
  ib : I.1 ⊆ B.1

/-- The restriction square of a Mayer–Vietoris datum. -/
def mvSquare (q : MVData X) (F : KComplex R X) : CSquare R where
  P := F.obj q.U
  Q := F.obj q.A
  Q' := F.obj q.B
  S := F.obj q.I
  α := F.res q.U q.A q.ha
  β := F.res q.U q.B q.hb
  γ := F.res q.A q.I q.ia
  δ := F.res q.B q.I q.ib
  comm n x := (res_res_apply F q.U q.A q.I q.ha q.ia n x).trans
    (res_res_apply F q.U q.B q.I q.hb q.ib n x).symm

def mvMap (q : MVData X) {F G : KComplex R X} (u : KArrow F G) :
    CSquare.Hom (mvSquare q F) (mvSquare q G) where
  φP := u.app q.U
  φQ := u.app q.A
  φQ' := u.app q.B
  φS := u.app q.I
  α n x := arrow_res_apply u q.U q.A q.ha n x
  β n x := arrow_res_apply u q.U q.B q.hb n x
  γ n x := arrow_res_apply u q.A q.I q.ia n x
  δ n x := arrow_res_apply u q.B q.I q.ib n x

/-- The three-column total complex of one square. -/
def mvTest (q : MVData X) : KTest R X Unit where
  sys F := CSystem.const (mvSquare q F).tot
  map u := CSystem.constHom (mvMap q u).totMap
  short u v h := CSystem.const_shortExact
    (CSquare.Hom.totMap_degExact (mvMap q u) (mvMap q v) (h q.U) (h q.A) (h q.B) (h q.I))
  shift F := CSquare.totShift (mvSquare q F)
  acyclic F h := (CSystem.const_acyclic_iff _).mpr
    ((mvSquare q F).tot_acyclic_of_corners (h q.U) (h q.A) (h q.B) (h q.I))

/-- The sign on the compactum component identifying shifted restriction cones. -/
def contTwist (F : KComplex R X) (K : KSet X) (L : Nbhd K) (n : ℤ) :
    ((contSys (objectwiseShift F 1) K).obj L).X n ≃+ ((contSys F K).obj L).X (n+1) :=
  AddEquiv.prodCongr (AddEquiv.refl ((F.obj L.1).X (n+1+1))) (AddEquiv.neg ((F.obj K).X (n+1)))

/-- The restriction cones at one compactum. -/
def contTest (K : KSet X) : KTest R X (Nbhd K) where
  sys F := contSys F K
  map {F G} u :=
    { app := fun L => coneMapC _ _ (u.app L.1) (u.app K)
        (fun n x => arrow_res_apply u L.1 K (L.2.trans interior_subset) n x)
      naturality := fun {L M} h n x => by
        obtain ⟨a, b⟩ := x
        exact Prod.ext (arrow_res_apply u L.1 M.1 h (n+1) a).symm rfl }
  short u v h L := coneMapC_degExact
    (fun n x => arrow_res_apply u L.1 K (L.2.trans interior_subset) n x)
    (fun n x => arrow_res_apply v L.1 K (L.2.trans interior_subset) n x) (h L.1) (h K)
  shift F :=
    { e := contTwist F K
      d_e := fun L n x => by
        obtain ⟨a, b⟩ := x
        have h1 := cone_d_pair (F.res L.1 K (L.2.trans interior_subset)) (n+1) a (-b)
        have h2 := cone_d_pair ((objectwiseShift F 1).res L.1 K (L.2.trans interior_subset)) n a b
        refine h1.trans (Eq.trans ?_
          (congrArg (fun y => -(contTwist F K L (n+1) y)) h2).symm)
        refine Prod.ext ?_ ?_
        · change -((F.obj L.1).d (n+1+1) (n+1+1+1) a) =
            -(-((shiftComplex (F.obj L.1) 1).d (n+1) (n+1+1) a))
          rw [neg_neg, CSystem.shiftComplex_one_d]
        · change (F.res L.1 K (L.2.trans interior_subset)).f (n+1+1) a +
              (F.obj K).d (n+1) (n+1+1) (-b) =
            -(-((shiftMap (F.res L.1 K (L.2.trans interior_subset)) 1).f (n+1) a +
              (shiftComplex (F.obj K) 1).d n (n+1) b))
          rw [neg_neg, CSystem.shiftComplex_one_d, map_neg]
          rfl
      res_e := fun _ _ x => by
        obtain ⟨a, b⟩ := x
        rfl }
  acyclic F h := by
    rw [contSys_acyclic_iff]
    intro m L a b ha hab
    obtain ⟨a', ha'⟩ := (acyclic_step_iff _).mp (h L.1) (m+1) a ha
    have hb : (F.obj K).d (m+1) (m+1+1)
        ((F.res L.1 K (L.2.trans interior_subset)).f (m+1) a' + b) = 0 := by
      rw [map_add, differential_map_int, ha']
      exact hab
    obtain ⟨y2, hy2⟩ := (acyclic_step_iff _).mp (h K) m _ hb
    refine ⟨L, Set.Subset.refl _, -a', y2, ?_, ?_⟩
    · rw [map_neg, neg_neg, ha', res_self_apply]
    · rw [map_neg, hy2]
      abel

theorem emptyDescent_iff (F : KComplex R X) :
    emptyDescent F ↔ (emptyTest.sys F).Acyclic :=
  (CSystem.const_acyclic_iff _).symm

theorem mvDescent_iff (F : KComplex R X) :
    mvDescent F ↔ ∀ q : MVData X, ((mvTest q).sys F).Acyclic := by
  have h : ∀ q : MVData X, ((mvTest q : KTest R X Unit).sys F).Acyclic ↔
      ∀ n : ℤ, (mvSquare q F).MVAt (n-3) (n-2) (n-1) n := fun q =>
    (CSystem.const_acyclic_iff _).trans (mvSquare q F).mvAt_iff_acyclic.symm
  simp only [h]
  constructor
  · intro hm q n
    exact hm q.A q.B q.U q.I q.hU q.hI q.ha q.hb q.ia q.ib n
  · intro hm A B U I hU hI ha hb ia ib n
    exact hm ⟨A, B, U, I, hU, hI, ha, hb, ia, ib⟩ n

theorem homK_iff_tests [T2Space X] [LocallyCompactSpace X] (F : KComplex R X) :
    homK F ↔ (emptyTest.sys F).Acyclic ∧ (∀ q : MVData X, ((mvTest q).sys F).Acyclic) ∧
      ∀ K : KSet X, ((contTest K).sys F).Acyclic := by
  unfold homK
  rw [emptyDescent_iff, mvDescent_iff, compactContinuity_iff]
  rfl

end ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP
open HA

/-- A.2.10–11: quasi-isomorphism invariance of each of the three clauses,
closure under cones, and closure under finite filtrations. -/
theorem mv_proved :
  ∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
  (∀ {F G : KComplex R X} (u : KArrow F G), DescentStatement.quasiIso u) ∧
  (∀ {F G : KComplex R X} (u : KArrow F G), DescentStatement.coneClosed u) ∧
  (∀ {F : KComplex R X} {n : ℕ} (P : KFiltration F n), DescentStatement.extension P) := by
  intro R X _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro F G u hu
    refine ⟨?_, ?_, ?_⟩
    · rw [emptyDescent_iff, emptyDescent_iff]
      exact emptyTest.iff_of_quasiIso u hu
    · rw [mvDescent_iff, mvDescent_iff]
      exact forall_congr' fun q => (mvTest q).iff_of_quasiIso u hu
    · rw [compactContinuity_iff, compactContinuity_iff]
      exact forall_congr' fun K => (contTest K).iff_of_quasiIso u hu
  · intro F G u hF hG
    rw [homK_iff_tests] at hF hG ⊢
    exact ⟨emptyTest.of_cone u hF.1 hG.1, fun q => (mvTest q).of_cone u (hF.2.1 q) (hG.2.1 q),
      fun K => (contTest K).of_cone u (hF.2.2 K) (hG.2.2 K)⟩
  · intro F n P h
    have hg : ∀ j, (emptyTest.sys (P.graded j)).Acyclic ∧
        (∀ q : MVData X, ((mvTest q).sys (P.graded j)).Acyclic) ∧
        ∀ K : KSet X, ((contTest K).sys (P.graded j)).Acyclic := fun j =>
      (homK_iff_tests _).mp (h j)
    rw [homK_iff_tests]
    exact ⟨emptyTest.of_filtration P fun j => (hg j).1,
      fun q => (mvTest q).of_filtration P fun j => (hg j).2.1 q,
      fun K => (contTest K).of_filtration P fun j => (hg j).2.2 K⟩

end ImplicitAtlas.Full.XP
end
