import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedHyperSpectral.EOne
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedHyperSpectral.Conv

/-!
# The hypercohomology spectral sequence of compact Čech cohomology (Pardon, Lemma A.4.13)

The pages are the directed colimits, over finite compact covers, of the pages of the Čech total
complex filtered by the internal degree.
-/

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical DirectSum

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.HyperSS

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-! ## The directed set of covers -/

/-- Refinement maps from one cover to another. -/
abbrev Rf (a b : CoverIndex X) : Type := {f : Fin b.1 → Fin a.1 // a.2.Refines b.2 f}

/-- The common refinement by pairwise intersections. -/
def meetCover (a b : CoverIndex X) : CoverIndex X :=
  ⟨a.1 * b.1,
    { piece := fun k =>
        ⟨(a.2.piece (finProdFinEquiv.symm k).1).1 ∩ (b.2.piece (finProdFinEquiv.symm k).2).1,
          (a.2.piece _).2.inter (b.2.piece _).2⟩
      cover := fun x => by
        obtain ⟨i, hi⟩ := a.2.cover x
        obtain ⟨j, hj⟩ := b.2.cover x
        refine ⟨finProdFinEquiv (i, j), ?_⟩
        simp only [Equiv.symm_apply_apply]
        exact ⟨hi, hj⟩ }⟩

theorem meet_dir (a b : CoverIndex X) : ∃ c, Nonempty (Rf a c) ∧ Nonempty (Rf b c) :=
  ⟨meetCover a b, ⟨⟨fun k => (finProdFinEquiv.symm k).1, fun _ _ h => h.1⟩⟩,
    ⟨⟨fun k => (finProdFinEquiv.symm k).2, fun _ _ h => h.2⟩⟩⟩

theorem cover_ne : Nonempty (CoverIndex X) :=
  ⟨⟨1, { piece := fun _ => ⟨Set.univ, isCompact_univ⟩
         cover := fun x => ⟨0, Set.mem_univ x⟩ }⟩⟩

def rfComp {a b c : CoverIndex X} (f : Rf a b) (g : Rf b c) : Rf a c :=
  ⟨f.1 ∘ g.1, fun j => (g.2 j).trans (f.2 (g.1 j))⟩

def rfId (a : CoverIndex X) : Rf a a := ⟨id, fun _ => Set.Subset.refl _⟩

variable (F : KComplex R X)

theorem ref_app_comp {a b c : CoverIndex X} (f : Rf a b) (g : Rf b c) (m : ℤ)
    (z : (coverFC a.2 F).K.X m) :
    (refMor a.2 c.2 (rfComp f g).1 (rfComp f g).2 F).app m z =
      (refMor b.2 c.2 g.1 g.2 F).app m ((refMor a.2 b.2 f.1 f.2 F).app m z) := by
  have h : (refMor a.2 c.2 (rfComp f g).1 (rfComp f g).2 F).f =
      (refMor a.2 b.2 f.1 f.2 F).f ≫ (refMor b.2 c.2 g.1 g.2 F).f :=
    refMor_comp a.2 b.2 c.2 f.1 g.1 f.2 g.2 _ F
  exact LinearMap.congr_fun (congrArg (fun ψ : (coverFC a.2 F).K ⟶ (coverFC c.2 F).K =>
    (ψ.f m).hom) h) z

theorem ref_app_id (a : CoverIndex X) (m : ℤ) (z : (coverFC a.2 F).K.X m) :
    (refMor a.2 a.2 (rfId a).1 (rfId a).2 F).app m z = z := by
  have h : (refMor a.2 a.2 (rfId a).1 (rfId a).2 F).f = 𝟙 (coverFC a.2 F).K :=
    refMor_id a.2 _ F
  exact LinearMap.congr_fun (congrArg (fun ψ : (coverFC a.2 F).K ⟶ (coverFC a.2 F).K =>
    (ψ.f m).hom) h) z

/-- The filtered total complexes of all covers. -/
def coverSys : FSys R (CoverIndex X) Rf where
  A a := coverFC a.2 F
  φ a b f := refMor a.2 b.2 f.1 f.2 F
  ne := cover_ne
  dir := meet_dir
  htp a b f g := ⟨refHtp a.2 b.2 f.1 g.1 f.2 g.2 F⟩
  comp _ _ _ f g := ⟨rfComp f g, fun m z => ref_app_comp F f g m z⟩
  idn a := ⟨rfId a, fun m z => ref_app_id F a m z⟩

/-! ## The abutment -/

/-- The summand of a cover, for whichever decidable equality of covers is in use. -/
theorem coverIn_lof (n : ℤ) (a : CoverIndex X) (x : ((compactTotal a.2 F).homology n : Type))
    (d : DecidableEq (CoverIndex X)) :
    coverIn F n a.2 x =
      @DirectSum.lof R _ (CoverIndex X) (fun i : CoverIndex X => ((compactTotal i.2 F).homology n : Type)) _ _ d a x := by
  have : ∀ d' : DecidableEq (CoverIndex X),
      @DirectSum.lof R _ (CoverIndex X) (fun i : CoverIndex X => ((compactTotal i.2 F).homology n : Type)) _ _ d' a x =
        @DirectSum.lof R _ (CoverIndex X) (fun i : CoverIndex X => ((compactTotal i.2 F).homology n : Type)) _ _ d a x := by
    intro d'
    rw [Subsingleton.elim d' d]
  exact this _

/-- Compact Čech cohomology is the colimit over covers. -/
def eqvH (n : ℤ) : compactCechH F n ≃ₗ[R] ((coverSys F).HS n).Colim :=
  Submodule.quotEquivOfEq (R := R) (M := sumCovers F n) (refinementRelations F n)
    ((coverSys F).HS n).rel
    (by
      refine congrArg (Submodule.span R) (Set.ext fun v => ?_)
      constructor
      · rintro ⟨k, l, C, D, f, h, x, rfl⟩
        refine ⟨⟨k, C⟩, ⟨l, D⟩, ⟨f, h⟩, x, ?_⟩
        exact congrArg₂ (· - ·) (coverIn_lof F n ⟨k, C⟩ x _) (coverIn_lof F n ⟨l, D⟩ _ _)
      · rintro ⟨i, j, f, x, rfl⟩
        refine ⟨i.1, j.1, i.2, j.2, f.1, f.2, x, ?_⟩
        exact (congrArg₂ (· - ·) (coverIn_lof F n i x _) (coverIn_lof F n j _ _)).symm)

theorem eqvH_symm_ι (n : ℤ) (a : CoverIndex X) (h : ((compactTotal a.2 F).homology n : Type)) :
    (eqvH F n).symm (((coverSys F).HS n).ι a h) =
      (refinementRelations F n).mkQ (coverIn F n a.2 h) :=
  congrArg (refinementRelations F n).mkQ (coverIn_lof F n a h _).symm

/-! ## The first page -/

attribute [local irreducible] Sys.ι Sys.lift Sys.map Sys.congr FC.cl FC.dE FC.Mor.mapE FSys.dSys
  phiE

def phiK {n : ℕ} (C : CompactCover X n) (p k q a : ℤ) (hk : k = 1) (ha : a = p + q) :
    (coverFC C F).Ek k p a ≃ₗ[R] (coverFC C (modC F p)).K.homology q := by
  subst hk
  exact phiE C F p q a ha

theorem phiK_refine {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (hf : C.Refines D f) (p k q a : ℤ) (hk : k = 1) (ha : a = p + q)
    (e : (coverFC C F).Ek k p a) :
    (HomologicalComplex.homologyMap (refMor C D f hf (modC F p)).f q).hom
        (phiK F C p k q a hk ha e) =
      phiK F D p k q a hk ha ((refMor C D f hf F).mapE k p a e) := by
  subst hk
  exact phiE_refine C F p D f hf q a ha e

theorem phiK_d {n : ℕ} (C : CompactCover X n) (p k q a a' : ℤ) (hk : k = 1) (ha : a = p + q)
    (ha' : a' = p + 1 + q) (hs : p + 1 = p + k) (hm : a' = a + 1) (e : (coverFC C F).Ek k p a) :
    phiK F C (p + 1) k q a' hk ha' ((coverFC C F).dE k p a (p + 1) a' hs hm e) =
      (HomologicalComplex.homologyMap (cechCoeffMap C (moduleKArrow (stupidDiff F p))) q).hom
        (phiK F C p k q a hk ha e) := by
  subst hk
  exact phiE_d C F p q a a' ha ha' e hs hm

theorem one_le0 : (1 : ℤ) ≤ ((0 : ℕ) : ℤ) + 1 := by simp

theorem zero_one : ((0 : ℕ) : ℤ) + 1 = 1 := by simp

def e1 (p q : ℤ) : ((coverSys F).ES (((0 : ℕ) : ℤ) + 1) p (p + q) one_le0).Colim ≃ₗ[R]
    compactCechH (modC F p) q :=
  (((coverSys F).ES (((0 : ℕ) : ℤ) + 1) p (p + q) one_le0).congr ((coverSys (modC F p)).HS q)
    (fun a => phiK F a.2 p _ q (p + q) zero_one rfl)
    (fun a b f x => phiK_refine F a.2 b.2 f.1 f.2 p _ q (p + q) zero_one rfl x)).trans
    (eqvH (modC F p) q).symm

theorem e1_ι (p q : ℤ) (a : CoverIndex X)
    (y : (coverFC a.2 F).Ek (((0 : ℕ) : ℤ) + 1) p (p + q)) :
    e1 F p q (((coverSys F).ES (((0 : ℕ) : ℤ) + 1) p (p + q) one_le0).ι a y) =
      (refinementRelations (modC F p) q).mkQ (coverIn (modC F p) q a.2
        (phiK F a.2 p _ q (p + q) zero_one rfl y)) := by
  rw [e1, LinearEquiv.trans_apply, Sys.congr_ι]
  exact eqvH_symm_ι (modC F p) q a _

theorem e1_d (p q m' : ℤ) (hm' : m' = p + 1 + q) (hs : p + 1 = p + (((0 : ℕ) : ℤ) + 1))
    (hm : m' = p + q + 1) (x : ((coverSys F).ES (((0 : ℕ) : ℤ) + 1) p (p + q) one_le0).Colim) :
    (refinementRelations (modC F (p + 1)) q).mkQ 0 = 0 ∧
      ∀ (a : CoverIndex X) (y : (coverFC a.2 F).Ek (((0 : ℕ) : ℤ) + 1) p (p + q)),
        (refinementRelations (modC F (p + 1)) q).mkQ (coverIn (modC F (p + 1)) q a.2
          (phiK F a.2 (p + 1) _ q m' zero_one hm'
            ((coverFC a.2 F).dE (((0 : ℕ) : ℤ) + 1) p (p + q) (p + 1) m' hs hm y))) =
        coefficient (moduleKArrow (stupidDiff F p)) q ((refinementRelations (modC F p) q).mkQ
          (coverIn (modC F p) q a.2 (phiK F a.2 p _ q (p + q) zero_one rfl y))) := by
  refine ⟨map_zero _, fun a y => ?_⟩
  refine Eq.trans ?_ (cechHMap_in (moduleKArrow (stupidDiff F p)) a.2 q _).symm
  exact congrArg (fun t => (refinementRelations (modC F (p + 1)) q).mkQ
    (coverIn (modC F (p + 1)) q a.2 t))
    (phiK_d F a.2 p _ q (p + q) m' zero_one rfl hm' hs hm y)

theorem fil_top {N : ℤ} (hN : ∀ (K : KSet X) (i : ℤ), i < N → Subsingleton ↥((F.obj K).X i))
    {n : ℕ} (C : CompactCover X n) (s m : ℤ) (h : s ≤ N) : (coverFC C F).Fil s m = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  show ∀ p : ℕ, m - (p : ℤ) < s → (x : CechGraded C F m) p = 0
  intro p hp
  funext T
  have := hN (C.overlap T.1) (m - (p : ℤ)) (by omega)
  exact this.elim _ _

theorem fil_bot {n : ℕ} (C : CompactCover X n) (s m : ℤ) (h : m < s) :
    (coverFC C F).Fil s m = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have hx' : ∀ p : ℕ, m - (p : ℤ) < s → (x : CechGraded C F m) p = 0 := hx
  rw [Submodule.mem_bot]
  exact (funext fun p => hx' p (by omega) : (x : CechGraded C F m) = 0)

theorem main_aux (hF : boundedBelowK F) :
    ∃ S : SpectralSequence R,
      (∃ e1 : ∀ p q : ℤ, S.E 0 p q ≃ₗ[R] compactCechH (moduleKComplex (stupidColumn F p)) q,
        ∀ (p q : ℤ) (x : S.E 0 p q),
          e1 (p + 1) q (S.d 0 p q (p + 1) q (by simp) (by simp) x) =
            coefficient (moduleKArrow (stupidDiff F p)) q (e1 p q x)) ∧
      S.ConvergesTo (fun n => compactCechH F n) := by
  obtain ⟨N, hN⟩ := hF
  refine ⟨(coverSys F).SS, ⟨fun p q => e1 F p q, fun p q x => ?_⟩, ?_⟩
  · obtain ⟨a, y, rfl⟩ :=
      ((coverSys F).ES (((0 : ℕ) : ℤ) + 1) p (p + q) one_le0).exists_rep x
    have hs : p + 1 = p + (((0 : ℕ) : ℤ) + 1) := by simp
    have hm : p + 1 + q = p + q + 1 := by ring
    have hd : (coverSys F).SS.d 0 p q (p + 1) q (by simp) (by simp)
        (((coverSys F).ES (((0 : ℕ) : ℤ) + 1) p (p + q) one_le0).ι a y) =
          ((coverSys F).ES (((0 : ℕ) : ℤ) + 1) (p + 1) (p + 1 + q) one_le0).ι a
            ((coverFC a.2 F).dE (((0 : ℕ) : ℤ) + 1) p (p + q) (p + 1) (p + 1 + q) hs hm y) :=
      (coverSys F).dSys_ι _ _ _ _ _ _ _ _ _ _
    rw [hd]
    refine (e1_ι F (p + 1) q a _).trans ?_
    refine Eq.trans ?_ (congrArg (coefficient (moduleKArrow (stupidDiff F p)) q)
      (e1_ι F p q a y)).symm
    exact (e1_d F p q (p + 1 + q) rfl hs hm 0).2 a y
  · exact (coverSys F).converges (fun n => compactCechH F n) (eqvH F) (N := N)
      (fun a s m h => fil_top F hN a.2 s m h) (fun a s m h => fil_bot F a.2 s m h)

end ImplicitAtlas.Full.HA.CompactCech.HyperSS

namespace ImplicitAtlas.Full.XP

/-- **Pardon, Lemma A.4.13**: the hypercohomology spectral sequence of compact Čech
cohomology. -/
theorem cech_norm_spectral (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    ImplicitAtlas.Full.HA.CompactCech.HypercohomologySpectralSequenceStatement R X :=
  fun F hF => ImplicitAtlas.Full.HA.CompactCech.HyperSS.main_aux F hF

end ImplicitAtlas.Full.XP
end
