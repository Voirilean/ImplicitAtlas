import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.FilteredProof

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace ImplicitAtlas.Full.HA
set_option maxHeartbeats 1000000
variable {R X : Type} [CommRing R] [TopologicalSpace X]

private def MVAt (F : KComplex R X) (A B U I : KSet X)
    (ha : A.1 ⊆ U.1) (hb : B.1 ⊆ U.1) (ia : I.1 ⊆ A.1) (ib : I.1 ⊆ B.1)
    (n p q r : ℤ) : Prop :=
    ∀ (z : (F.obj U).X n) (a : (F.obj A).X p)
    (b : (F.obj B).X p) (t : (F.obj I).X q),
    (F.obj U).d n (n+1) z = 0 →
    (F.res U A ha).f n z = (F.obj A).d p n a →
    (F.res U B hb).f n z = (F.obj B).d p n b →
    (F.res A I ia).f p a - (F.res B I ib).f p b +
      (F.obj I).d q p t = 0 →
    ∃ (y : (F.obj U).X p) (u : (F.obj A).X q)
      (v : (F.obj B).X q) (w : (F.obj I).X r),
      (F.obj U).d p n y = z ∧
      (F.res U A ha).f p y - (F.obj A).d q p u = a ∧
      (F.res U B hb).f p y - (F.obj B).d q p v = b ∧
      (F.res A I ia).f q u - (F.res B I ib).f q v +
        (F.obj I).d r q w = t

private theorem mv_at (F : KComplex R X) (h : mvDescent F)
    (A B U I : KSet X) (hu : U.1 = A.1 ∪ B.1) (hi : I.1 = A.1 ∩ B.1)
    (ha : A.1 ⊆ U.1) (hb : B.1 ⊆ U.1) (ia : I.1 ⊆ A.1) (ib : I.1 ⊆ B.1)
    (n p q r : ℤ) (hp : p=n-1) (hq : q=n-2) (hr : r=n-3) :
    MVAt F A B U I ha hb ia ib n p q r := by
  subst p; subst q; subst r
  exact h A B U I hu hi ha hb ia ib n

private theorem boundary_at (C : ComplexOf R) (n p : ℤ) (hp : p=n-1)
    (z : C.cycles n) (h : C.homologyπ n z = 0) :
    ∃ t : C.X p, C.d p n t = C.iCycles n z := by
  subst p
  exact (DR.HomProduct.kernel_iff C n z).mp h

private theorem class_eq_of_boundary (C : ComplexOf R) (n : ℤ) (z w : C.cycles n)
    (t : C.X (n-1)) (ht : C.d (n-1) n t = C.iCycles n z - C.iCycles n w) :
    C.homologyπ n z = C.homologyπ n w := by
  have hz : C.homologyπ n (z-w) = 0 :=
    (DR.HomProduct.kernel_iff C n (z-w)).mpr ⟨t,by simpa only [map_sub] using ht⟩
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

private theorem res_comp_apply_chain (F : KComplex R X) (n : ℤ) (A B C : KSet X)
    (h : B.1 ⊆ A.1) (g : C.1 ⊆ B.1) (z : (F.obj A).X n) :
    (F.res B C g).f n ((F.res A B h).f n z) = (F.res A C (g.trans h)).f n z := by
  have he := congrArg (fun u : F.obj A ⟶ F.obj C => u.f n) (F.res_comp A B C h g)
  exact congrArg (fun u : (F.obj A).X n ⟶ (F.obj C).X n => u z) he

private theorem mv_class_exists (F : KComplex R X) (hm : mvDescent F)
    (A B U I : KSet X) (hu : U.1 = A.1 ∪ B.1) (hi : I.1 = A.1 ∩ B.1)
    (ha : A.1 ⊆ U.1) (hb : B.1 ⊆ U.1) (ia : I.1 ⊆ A.1) (ib : I.1 ⊆ B.1)
    (i : ℤ) (a : (F.obj A).homology i) (b : (F.obj B).homology i)
    (hab : resH F i A I ia a = resH F i B I ib b) :
    ∃ z : (F.obj U).homology i, resH F i U A ha z = a ∧ resH F i U B hb z = b := by
  obtain ⟨α,hα⟩ := class_surj_int (F.obj A) i a
  obtain ⟨β,hβ⟩ := class_surj_int (F.obj B) i b
  have hw : (F.obj I).homologyπ i
      (cyclesMap (F.res A I ia) i α - cyclesMap (F.res B I ib) i β) = 0 := by
    rw [map_sub, ← map_class_int, ← map_class_int, hα, hβ]
    exact sub_eq_zero.mpr hab
  obtain ⟨t,ht⟩ := boundary_at (F.obj I) i (i-1) rfl _ hw
  have hd : (F.res A I ia).f i ((F.obj A).iCycles i α) -
      (F.res B I ib).f i ((F.obj B).iCycles i β) +
        (F.obj I).d (i-1) i (-t) = 0 := by
    rw [map_neg,ht,map_sub,map_cycle_int,map_cycle_int]
    abel
  obtain ⟨y,u,v,w,hy,hu',hv',hw'⟩ := mv_at F hm A B U I hu hi ha hb ia ib
    (i+1) i (i-1) (i-2) (by omega) (by omega) (by omega)
    0 ((F.obj A).iCycles i α) ((F.obj B).iCycles i β) (-t)
    (map_zero _) (by rw [map_zero,cycle_closed_int]) (by rw [map_zero,cycle_closed_int]) hd
  obtain ⟨γ,hγ⟩ := DR.HomProduct.lift_exists (F.obj U) i y hy
  refine ⟨(F.obj U).homologyπ i γ, ?_, ?_⟩
  · rw [resH,map_class_int,← hα]
    apply class_eq_of_boundary (F.obj A) i _ _ u
    rw [map_cycle_int,hγ]
    calc
      (F.obj A).d (i-1) i u = (F.res U A ha).f i y - ((F.res U A ha).f i y - (F.obj A).d (i-1) i u) := by abel
      _ = _ := by rw [hu']
  · rw [resH,map_class_int,← hβ]
    apply class_eq_of_boundary (F.obj B) i _ _ v
    rw [map_cycle_int,hγ]
    calc
      (F.obj B).d (i-1) i v = (F.res U B hb).f i y - ((F.res U B hb).f i y - (F.obj B).d (i-1) i v) := by abel
      _ = _ := by rw [hv']

private theorem mv_class_kernel (F : KComplex R X) (hm : mvDescent F)
    (A B U I : KSet X) (hu : U.1 = A.1 ∪ B.1) (hi : I.1 = A.1 ∩ B.1)
    (ha : A.1 ⊆ U.1) (hb : B.1 ⊆ U.1) (ia : I.1 ⊆ A.1) (ib : I.1 ⊆ B.1)
    (i : ℤ) (hprev : Subsingleton ↥((F.obj I).homology (i-1)))
    (z : (F.obj U).homology i)
    (hzA : resH F i U A ha z = 0) (hzB : resH F i U B hb z = 0) :
    z = 0 := by
  obtain ⟨γ,hγ⟩ := class_surj_int (F.obj U) i z
  rw [← hγ,resH,map_class_int] at hzA hzB
  obtain ⟨a,ha'⟩ := boundary_at (F.obj A) i (i-1) rfl _ hzA
  obtain ⟨b,hb'⟩ := boundary_at (F.obj B) i (i-1) rfl _ hzB
  rw [map_cycle_int] at ha' hb'
  let c := (F.res A I ia).f (i-1) a - (F.res B I ib).f (i-1) b
  have hc : (F.obj I).d (i-1) (i-1+1) c = 0 := by
    have hn : i-1+1=i := by omega
    change (F.obj I).d (i-1) (i-1+1)
      ((F.res A I ia).f (i-1) a - (F.res B I ib).f (i-1) b) = 0
    -- Reindex the target degree before naturality, avoiding rewriting dependent binders.
    generalize i-1+1 = j at hn ⊢
    subst j
    rw [map_sub,differential_map_int,differential_map_int,ha',hb',
      res_comp_apply_chain,res_comp_apply_chain,sub_self]
  obtain ⟨δ,hδ⟩ := DR.HomProduct.lift_exists (F.obj I) (i-1) c hc
  obtain ⟨t,ht⟩ := boundary_at (F.obj I) (i-1) (i-2) (by omega) δ (hprev.elim _ _)
  have hd : (F.res A I ia).f (i-1) a - (F.res B I ib).f (i-1) b +
      (F.obj I).d (i-2) (i-1) (-t) = 0 := by
    rw [map_neg,ht,hδ]
    exact add_neg_cancel c
  obtain ⟨y,u,v,w,hy,_,_,_⟩ := mv_at F hm A B U I hu hi ha hb ia ib
    i (i-1) (i-2) (i-3) rfl rfl rfl ((F.obj U).iCycles i γ) a b (-t)
    (cycle_closed_int _ _ _) ha'.symm hb'.symm hd
  rw [← hγ]
  exact (DR.HomProduct.kernel_iff (F.obj U) i γ).mpr ⟨y,hy⟩

theorem lowest_sheaf_proof [T2Space X] [LocallyCompactSpace X] (F : KComplex R X) (i : ℤ) :
    DescentStatement.lowest F i := by
  intro h hv
  refine ⟨?_,?_,fun K => h.2.2 K i⟩
  · let E : KSet X := ⟨∅,isCompact_empty⟩
    have hz : IsZero ((F.obj E).homology i) := (acyclicAt_iff_zero _ _).mp (h.1 i)
    have he : (𝟙 ((F.obj E).homology i)) = 0 := hz.eq_of_src _ _
    refine ⟨fun a b => ?_⟩
    have hzero (x : (F.obj E).homology i) : x = 0 :=
      congrArg (fun f : (F.obj E).homology i ⟶ (F.obj E).homology i => f x) he
    exact (hzero a).trans (hzero b).symm
  · intro A B U I hu hi ha hb ia ib a b hab
    obtain ⟨z,hza,hzb⟩ := mv_class_exists F h.2.1 A B U I hu hi ha hb ia ib i a b hab
    refine ⟨z,⟨hza,hzb⟩,?_⟩
    intro y hy
    apply sub_eq_zero.mp
    apply mv_class_kernel F h.2.1 A B U I hu hi ha hb ia ib i (hv I)
    · rw [map_sub,hy.1,hza,sub_self]
    · rw [map_sub,hy.2,hzb,sub_self]

end ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP
open HA
theorem lowest_proved :
    ∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
    ∀ (F : KComplex R X) (i : ℤ), DescentStatement.lowest F i :=
  fun F i => lowest_sheaf_proof F i
end ImplicitAtlas.Full.XP
end
