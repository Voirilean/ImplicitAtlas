import ImplicitAtlas.Specs.Full.EQ.MFPLTriCoreFlags
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Cells.SimplexCube
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.PL
import ImplicitAtlas.Impl.Full.EQ.MFPLHullTests.Main
import ImplicitAtlas.Impl.Full.EQ.MFPLRayExit.Main
import ImplicitAtlas.Impl.Full.EQ.MFPLFlagGeometry.Main
import ImplicitAtlas.Impl.Full.EQ.MFPLFlagPartition.Main

open Set
open scoped Classical
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFSimplex.Cells

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFPLTriCore

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {a : ℕ}

lemma prof_mono {H K : Tests a} (h : H ⊆ K) {x y : Euc a}
    (e : profile K x ⊆ profile K y) : profile H x ⊆ profile H y := by
  rintro ⟨⟨l, hl⟩, i⟩ hi
  exact @e (⟨l, h hl⟩, i) hi

lemma polyTests (ht : HullTests) {P : Set (Euc a)} (hP : IsCompactPolyhedron P) :
    ∃ H : Tests a, Respects H P := by
  obtain ⟨S, rfl⟩ := hP
  choose K hk using ht a
  refine ⟨S.biUnion K, ?_⟩
  intro x hx y hy
  simp only [mem_iUnion] at hx ⊢
  obtain ⟨A, hA, h⟩ := hx
  exact ⟨A, hA, hk A x h y (prof_mono (fun _ hl => Finset.mem_biUnion.mpr ⟨A, hA, hl⟩) hy)⟩

lemma selectCentres (H : Tests a) (P : Set (Euc a)) : ∃ C, Centres H P C := by
  let S := profile H '' P
  have ht : ∀ t : S, ∃ x ∈ P, profile H x = t.val := fun t => t.property
  choose c hc he using ht
  refine ⟨range c, finite_range c, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hc t
  · intro x hx
    let t : S := ⟨profile H x, x, hx, rfl⟩
    refine ⟨c t, ⟨mem_range_self t, he t⟩, ?_⟩
    rintro _ ⟨⟨s, rfl⟩, hs⟩
    exact congrArg c (Subtype.ext ((he s).symm.trans hs))

abbrev Param (M : PLCellsData) := (n : ℕ) × (Simplex n → M.space)

def Adapted (M : PLCellsData) (H : Tests M.amb) (q : Param M) : Prop :=
  ∀ x ∈ range q.2, ∃ R : Euc M.amb →ᵃ[ℝ] Euc (q.1 + 1),
    ∀ y, profile H (M.emb x) ⊆ profile H (M.emb y) →
      ∃ w, q.2 w = y ∧ w.val = R (M.emb y)

lemma adapt_one (ht : HullTests) (M : PLCellsData) (hi : Function.Injective M.emb)
    (q : Param M)
    (hf : IsPLMap (simplexCells q.1).emb (fun v => M.emb (q.2 v)))
    (g : M.space → Simplex q.1) (hg : ∀ v, g (q.2 v) = v)
    (hr : IsPLMap (fun x : Set.range q.2 => M.emb x.val)
          (fun x => (simplexCells q.1).emb (g x.val))) :
    ∃ H : Tests M.amb, Adapted M H q := by
  have hP : IsCompactPolyhedron (range (fun v => M.emb (q.2 v))) :=
    isCompactPolyhedron_range (isCompactPolyhedron_stdSimplex q.1) hf
  obtain ⟨H, hH⟩ := polyTests ht hP
  obtain ⟨S, hs, hL⟩ := hr
  choose K hk using ht M.amb
  refine ⟨H ∪ S.biUnion K, ?_⟩
  intro x hx
  have hc := hs (mem_range_self (⟨x,hx⟩ : range q.2))
  simp only [mem_iUnion] at hc
  obtain ⟨A, hA, ha⟩ := hc
  obtain ⟨R, hR⟩ := hL A hA
  refine ⟨R, ?_⟩
  intro y hy
  have hm : M.emb x ∈ range (fun v => M.emb (q.2 v)) := by
    obtain ⟨v,rfl⟩ := hx
    exact ⟨v,rfl⟩
  obtain ⟨w, hw⟩ := hH _ hm _ (prof_mono Finset.subset_union_left hy)
  have hwy : q.2 w = y := hi hw
  have hay := hk A (M.emb x) ha (M.emb y) (prof_mono
    (fun _ hl => Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨A, hA, hl⟩))) hy)
  refine ⟨w, hwy, ?_⟩
  have hgy : g y = w := hwy ▸ hg w
  exact (congrArg Subtype.val hgy.symm).trans (hR ⟨y,w,hwy⟩ hay)

lemma flagFace (p : Flag a) (s : (simplexCells p.1).S)
    (v : Simplex (simplexFaceIndex.child p.1 s)) :
    point p (simplexFaceIndex.incl p.1 s v) =
      point (⟨simplexFaceIndex.child p.1 s, p.2 ∘ simplexFaceEmb p.1 s⟩ : Flag a) v := by
  change (∑ j, (∑ i, if simplexFaceEmb p.1 s i = j then v.val i else 0) • p.2 j) = _
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

lemma affinePL {X : Type} {b : ℕ} (e : X → Euc a) (f : X → Euc b)
    {P : Set (Euc a)} (hp : IsCompactPolyhedron P) (he : range e ⊆ P)
    (L : Euc a →ᵃ[ℝ] Euc b) (h : ∀ x, f x = L (e x)) : IsPLMap e f := by
  obtain ⟨S,rfl⟩ := hp
  exact ⟨S,he,fun _ _ => ⟨L,fun x _ => h x⟩⟩

lemma inversePL (M : PLCellsData) (hP : IsCompactPolyhedron (range M.emb))
    {n : ℕ} (f : Simplex n → M.space) (R : Euc M.amb →ᵃ[ℝ] Euc (n+1))
    (he : ∀ v, R (M.emb (f v)) = v.val) :
    Function.Injective f ∧ ∃ g : M.space → Simplex n,
      (∀ v, g (f v) = v) ∧ IsPLMap (fun x : range f => M.emb x.val)
          (fun x => (simplexCells n).emb (g x.val)) := by
  let z : Simplex n := ⟨fun j => if j = 0 then 1 else 0,
    fun j => by by_cases hj : j = 0 <;> simp [hj], by simp⟩
  let g : M.space → Simplex n := fun x =>
    if h : R (M.emb x) ∈ stdSimplex ℝ (Fin (n+1)) then ⟨_,h⟩ else z
  have hg : Function.LeftInverse g f := by
    intro v
    have hm : R (M.emb (f v)) ∈ stdSimplex ℝ (Fin (n+1)) := (he v).symm ▸ v.property
    apply Subtype.ext
    dsimp [g]
    rw [dif_pos hm]
    exact he v
  refine ⟨hg.injective, g, hg, affinePL _ _ hP ?_ R ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact mem_range_self x.val
  · rintro ⟨_,v,rfl⟩
    exact (congrArg Subtype.val (hg v)).trans (he v).symm

theorem reduction (ht : HullTests) (hr : RayExit) (hf : FlagGeometry)
    (ho : RayExit → FlagGeometry → OpenPartition) :
  let Tri := fun (M : PLCellsData) (B : Set M.space)
      (T : Set ((n : ℕ) × ((simplexCells n).space → M.space))) =>
    T.Finite ∧
    (∀ p ∈ T, Function.Injective p.2 ∧ Set.range p.2 ⊆ B ∧
      IsPLMap (simplexCells p.1).emb (fun v => M.emb (p.2 v)) ∧
      (∃ g : M.space → (simplexCells p.1).space,
        (∀ v, g (p.2 v) = v) ∧
        IsPLMap (fun x : Set.range p.2 => M.emb x.val)
          (fun x => (simplexCells p.1).emb (g x.val))) ∧
      ∀ s : (simplexCells p.1).S,
        (⟨simplexFaceIndex.child p.1 s, p.2 ∘ simplexFaceIndex.incl p.1 s⟩ ∈ T)) ∧
    ∀ x ∈ B, ∃! p, p ∈ T ∧ ∃ v : (simplexCells p.1).space,
      (∀ j, 0 < v.val j) ∧ p.2 v = x
  ∀ (M : PLCellsData), M.IsPLCells →
    let B : Set M.space := {x | M.strat x ≠ M.top}
    ∀ T, Tri M B T → ∃ U, Tri M Set.univ U ∧
      (∀ p ∈ U, ∃ L : Euc (p.1 + 1) →ᵃ[ℝ] Euc M.amb,
        ∀ v, M.emb (p.2 v) = L v.val) ∧
      ∀ q ∈ T, ∀ p ∈ U,
        (∃ v : (simplexCells p.1).space, (∀ j, 0 < v.val j) ∧ p.2 v ∈ Set.range q.2) →
        ∃ L : Euc (p.1 + 1) →ᵃ[ℝ] Euc (q.1 + 1),
          ∀ v, ∃ w, q.2 w = p.2 v ∧ w.val = L v.val := by
  intro Tri M hM B T hT
  have hP : IsCompactPolyhedron (range M.emb) := by
    have e : M.emb '' M.closedFace M.top = range M.emb := by
      ext y
      constructor
      · rintro ⟨x,_,rfl⟩
        exact mem_range_self x
      · rintro ⟨x,rfl⟩
        exact ⟨x,hM.2.2.2.1 (M.strat x),rfl⟩
    rw [← e]
    exact (hM.2.2.2.2 M.top).2.2.1.1
  have hPc : IsCompact (range M.emb) := by
    obtain ⟨S,hS⟩ := hP
    rw [hS]
    exact S.finite_toSet.isCompact_biUnion (fun A _ => A.finite_toSet.isCompact_convexHull)
  have htq : ∀ q : ↥T, ∃ H, Adapted M H q.val := by
    intro q
    obtain ⟨_, _, hfwd, ⟨g,hg,hrev⟩,_⟩ := hT.2.1 q.val q.property
    exact adapt_one ht M hM.1 q.val hfwd g hg hrev
  choose K hK using htq
  obtain ⟨J,hJ⟩ := polyTests ht hP
  letI : Fintype ↥T := hT.1.fintype
  let H := J ∪ Finset.univ.biUnion K
  have hp : Respects H (range M.emb) :=
    fun x hx y hy => hJ x hx y (prof_mono Finset.subset_union_left hy)
  have ha : ∀ q ∈ T, Adapted M H q := by
    intro q hq x hx
    obtain ⟨R,hR⟩ := hK ⟨q,hq⟩ x hx
    exact ⟨R, fun y hy => hR y (prof_mono (fun _ hl =>
      Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨⟨q,hq⟩,Finset.mem_univ _,hl⟩))) hy)⟩
  obtain ⟨C, hc⟩ := selectCentres H (range M.emb)
  obtain ⟨hfin, hgeom⟩ := hf _ H C hc.1
  have hop := ho hr hf _ H _ _ hPc hp hc
  let F := flags H C
  have hlift : ∀ p : ↥F, ∀ v : Simplex p.val.1, ∃ y, M.emb y = point p.val v := by
    intro p v
    exact hp _ (hc.2.1 (p.property.1 0)) _ ((hgeom p.val p.property).1 v)
  choose f hEmb using hlift
  let u : ↥F → Param M := fun p => ⟨p.val.1,f p⟩
  letI : Fintype ↥F := hfin.fintype
  refine ⟨range u, ⟨finite_range u, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨p,rfl⟩
    obtain ⟨_,_,L,R,hLR⟩ := hgeom p.val p.property
    obtain ⟨hi,hg⟩ := inversePL M hP (f p) R (fun v => by rw [hEmb]; exact (hLR v).2)
    refine ⟨hi,subset_univ _,?_,hg,?_⟩
    · exact affinePL _ _ (isCompactPolyhedron_stdSimplex p.val.1)
        (by rintro _ ⟨v,rfl⟩; exact v.property) L
        (fun v => (hEmb p v).trans (hLR v).1)
    · intro s
      let r : Flag M.amb :=
        ⟨simplexFaceIndex.child p.val.1 s, p.val.2 ∘ simplexFaceEmb p.val.1 s⟩
      have er : r ∈ F :=
        ⟨fun i => p.property.1 _, p.property.2.comp (simplexFaceEmb p.val.1 s).strictMono⟩
      refine ⟨⟨r,er⟩,?_⟩
      change (Sigma.mk r.1 (f ⟨r,er⟩) : Param M) =
        Sigma.mk r.1 (f p ∘ simplexFaceIndex.incl p.val.1 s)
      apply congrArg (Sigma.mk r.1)
      funext v
      apply hM.1
      exact (hEmb ⟨r,er⟩ v).trans ((flagFace p.val s v).symm.trans
        (hEmb p (simplexFaceIndex.incl p.val.1 s v)).symm)
  · intro x _
    obtain ⟨p,⟨ep,v,hv,he⟩,huniq⟩ := hop _ (mem_range_self x)
    refine ⟨u ⟨p,ep⟩, ⟨mem_range_self _, v, hv, hM.1 ((hEmb ⟨p,ep⟩ v).trans he)⟩,?_⟩
    rintro _ ⟨⟨q,rfl⟩,w,hw,hwx⟩
    apply congrArg u
    apply Subtype.ext
    exact huniq q.val ⟨q.property,w,hw,(hEmb q w).symm.trans (congrArg M.emb hwx)⟩
  · rintro _ ⟨p,rfl⟩
    obtain ⟨_,_,L,_,hL⟩ := hgeom p.val p.property
    exact ⟨L, fun v => (hEmb p v).trans (hL v).1⟩
  · rintro q hq _ ⟨p,rfl⟩ ⟨v,hv,hx⟩
    obtain ⟨R,hR⟩ := ha q hq (f p v) hx
    obtain ⟨hs,ho',L,_,hL⟩ := hgeom p.val p.property
    refine ⟨R.comp L, ?_⟩
    intro w
    have hprof : profile H (M.emb (f p v)) ⊆ profile H (M.emb (f p w)) := by
      rw [hEmb,hEmb,ho' v hv]
      exact hs w
    obtain ⟨z,hz,ez⟩ := hR (f p w) hprof
    exact ⟨z,hz,ez.trans (congrArg R ((hEmb p w).trans (hL w).1))⟩

theorem proved :
  let Tri := fun (M : PLCellsData) (B : Set M.space)
      (T : Set ((n : ℕ) × ((simplexCells n).space → M.space))) =>
    T.Finite ∧
    (∀ p ∈ T, Function.Injective p.2 ∧ Set.range p.2 ⊆ B ∧
      IsPLMap (simplexCells p.1).emb (fun v => M.emb (p.2 v)) ∧
      (∃ g : M.space → (simplexCells p.1).space,
        (∀ v, g (p.2 v) = v) ∧
        IsPLMap (fun x : Set.range p.2 => M.emb x.val)
          (fun x => (simplexCells p.1).emb (g x.val))) ∧
      ∀ s : (simplexCells p.1).S,
        (⟨simplexFaceIndex.child p.1 s, p.2 ∘ simplexFaceIndex.incl p.1 s⟩ ∈ T)) ∧
    ∀ x ∈ B, ∃! p, p ∈ T ∧ ∃ v : (simplexCells p.1).space,
      (∀ j, 0 < v.val j) ∧ p.2 v = x
  ∀ (M : PLCellsData), M.IsPLCells →
    let B : Set M.space := {x | M.strat x ≠ M.top}
    ∀ T, Tri M B T → ∃ U, Tri M Set.univ U ∧
      (∀ p ∈ U, ∃ L : Euc (p.1 + 1) →ᵃ[ℝ] Euc M.amb,
        ∀ v, M.emb (p.2 v) = L v.val) ∧
      ∀ q ∈ T, ∀ p ∈ U,
        (∃ v : (simplexCells p.1).space, (∀ j, 0 < v.val j) ∧ p.2 v ∈ Set.range q.2) →
        ∃ L : Euc (p.1 + 1) →ᵃ[ℝ] Euc (q.1 + 1),
          ∀ v, ∃ w, q.2 w = p.2 v ∧ w.val = L v.val :=
  @reduction MFPLHullTests.proved MFPLRayExit.proved MFPLFlagGeometry.proved MFPLFlagPartition.proved

end ImplicitAtlas.Full.EQ.MFPLTriCore
