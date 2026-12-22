import ImplicitAtlas.Specs.Full.HA.HomotopyDescent

/-! The cone of a commutative square of complexes on compacta.
The left term is shifted by exactly one, using HA.coneD throughout. -/
open CategoryTheory
open ImplicitAtlas.Full.HA
noncomputable section
namespace ImplicitAtlas.Full.VA.BoundaryPartial

variable {R X : Type} [CommRing R] [TopologicalSpace X]
  {F G H L M N : KComplex R X}

def incl (u : KArrow F G) : KArrow G (kCone u) where
  app K := coneIncl (u.app K)
  naturality K L h := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    simp [kCone, coneRestriction, coneIncl_apply]
    exact Prod.ext (map_zero (ModuleCat.Hom.hom ((F.res K L h).f (m + 1)))).symm rfl

def square (u : KArrow F G) (v : KArrow H L) (a : KArrow F H) (b : KArrow G L)
    (h : ∀ K, (a.app K) ≫ (v.app K) = (u.app K) ≫ (b.app K)) :
    KArrow (kCone u) (kCone v) where
  app K := {
    f i := ModuleCat.ofHom (LinearMap.prodMap ((a.app K).f (i+1)).hom ((b.app K).f i).hom)
    comm' := by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨x,y⟩
      dsimp only [kCone]
      rw [cone_d, cone_d]
      have hc := congrArg (fun f : F.obj K ⟶ L.obj K => f.f (i+1)) (h K)
      simp only [HomologicalComplex.comp_f] at hc
      have hn := congrArg (fun f : (F.obj K).X (i+1) ⟶ (L.obj K).X (i+1) => f x) hc
      have hf := congrArg (fun f : (F.obj K).X (i+1) ⟶ (H.obj K).X (i+1+1) => f x)
        ((a.app K).comm (i+1) (i+1+1))
      have hg := congrArg (fun f : (G.obj K).X i ⟶ (L.obj K).X (i+1) => f y)
        ((b.app K).comm i (i+1))
      simp only [ModuleCat.comp_apply] at hn hf hg
      change coneD (v.app K) i ((a.app K).f (i+1) x, (b.app K).f i y) =
        ((a.app K).f (i+1+1) (coneD (u.app K) i (x,y)).1,
         (b.app K).f (i+1) (coneD (u.app K) i (x,y)).2)
      rw [coneD_apply, coneD_apply, map_smul, map_add, hf, hg, hn] }
  naturality K T s := by
    apply HomologicalComplex.hom_ext
    intro i
    have ha := congrArg (fun f : F.obj K ⟶ H.obj T => f.f (i+1)) (a.naturality K T s)
    have hb := congrArg (fun f : G.obj K ⟶ L.obj T => f.f i) (b.naturality K T s)
    simp only [HomologicalComplex.comp_f] at ha hb
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x,y⟩
    exact Prod.ext (congrArg (fun f : (F.obj K).X (i+1) ⟶ (H.obj T).X (i+1) => f x) ha)
      (congrArg (fun f : (G.obj K).X i ⟶ (L.obj T).X i => f y) hb)

theorem incl_square (u : KArrow F G) (v : KArrow H L) (a : KArrow F H) (b : KArrow G L)
    (h : ∀ K, (a.app K) ≫ (v.app K) = (u.app K) ≫ (b.app K)) (K : KSet X) :
    (incl u).app K ≫ (square u v a b h).app K = b.app K ≫ (incl v).app K := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  exact Prod.ext (map_zero ((a.app K).f (i+1)).hom) rfl

theorem square_id (u : KArrow F G) (a : KArrow F F) (b : KArrow G G)
    (h : ∀ K, (a.app K) ≫ (u.app K) = (u.app K) ≫ (b.app K))
    (ha : a = KArrow.id F) (hb : b = KArrow.id G) :
    square u u a b h = KArrow.id (kCone u) := by
  subst a b
  apply KArrow.ext
  intro K
  apply HomologicalComplex.hom_ext
  intro i
  rfl

theorem square_comp (u : KArrow F G) (v : KArrow H L) (w : KArrow M N)
    (a : KArrow F H) (b : KArrow G L) (a' : KArrow H M) (b' : KArrow L N)
    (a'' : KArrow F M) (b'' : KArrow G N)
    (h : ∀ K, (a.app K) ≫ (v.app K) = (u.app K) ≫ (b.app K))
    (h' : ∀ K, (a'.app K) ≫ (w.app K) = (v.app K) ≫ (b'.app K))
    (h'' : ∀ K, (a''.app K) ≫ (w.app K) = (u.app K) ≫ (b''.app K))
    (ha : KArrow.comp a a' = a'') (hb : KArrow.comp b b' = b'') :
    KArrow.comp (square u v a b h) (square v w a' b' h') = square u w a'' b'' h'' := by
  subst a'' b''
  apply KArrow.ext
  intro K
  apply HomologicalComplex.hom_ext
  intro i
  rfl

end ImplicitAtlas.Full.VA.BoundaryPartial
end
