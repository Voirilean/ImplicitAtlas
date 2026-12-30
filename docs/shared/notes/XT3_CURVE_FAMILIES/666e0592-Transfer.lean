import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Variation

/-! Transport an unordered classification into the prescribed versal
chart, with the specified central isomorphism. -/
noncomputable section
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label
variable {g n ℓ r : ℕ} {P : CurvePatch g (n+ℓ)} {Q R : CurvePatch g (n+r)}
local notation "Y" => PatchLabels P r
local instance : TopologicalSpace Y := labelTop P r
local notation "L" => LabelLift (n := n) (ℓ := ℓ) (r := r) P Q

theorem construct (a : L) (U : Set Y) (c : Y → Q.B) (f : Y × P.T → Q.T)
    (hu : IsOpen U) (ha : param a ∈ U) (hc : ContinuousOn c U)
    (hf : ContinuousOn f (domain U)) (hcentre : c (param a) = a.c)
    (hcentral : ∀ x, f (param a,(P.realise a.b x).val) = (Q.realise a.c (a.iso.hom x)).val)
    (hi : ∀ y ∈ U, ∃ h : valid y, ∃ i : MarkedCurve.Iso (marked y h)
      (reindex (Q.obj (c y)).val a.order),
        ∀ x, f (y,(P.realise y.1 x).val) = (Q.realise (c y) (i.hom x)).val) :
    ∃ s : Y → L, sectionOn U s a.order ∧ s (param a) = a := by
  classical
  have h : ∀ y ∈ U, ∃ t : L, param t = y ∧ t.order = a.order ∧ t.c = c y ∧
      ∀ p, P.F.proj p = y.1 → ev t p = f (y,p) := by
    intro y hy
    obtain ⟨h,i,he⟩ := hi y hy
    let t : L := ⟨y.1,y.2,h,c y,a.order,i⟩
    refine ⟨t,rfl,rfl,rfl,?_⟩
    intro p hp
    obtain ⟨x,hx⟩ := (P.realise y.1).surjective ⟨p,hp⟩
    have e : (P.realise y.1 x).val = p := congrArg Subtype.val hx
    rw [← e,ev_realise]
    exact (he x).symm
  let s : Y → L := fun y => if hy : y ∈ U then (h y hy).choose else a
  have hs : ∀ y ∈ U, param (s y) = y ∧ (s y).order = a.order ∧ (s y).c = c y ∧
      ∀ p, P.F.proj p = y.1 → ev (s y) p = f (y,p) := by
    intro y hy
    dsimp only [s]
    rw [dif_pos hy]
    exact (h y hy).choose_spec
  refine ⟨s,⟨hu,fun y hy => (hs y hy).1, fun y hy => (hs y hy).2.1,
    hc.congr (fun y hy => (hs y hy).2.2.1),
    hf.congr (fun z hz => (hs _ hz.1).2.2.2 z.2 hz.2)⟩,?_⟩
  obtain ⟨hy,ho,hb,hf'⟩ := hs _ ha
  apply eq_of_one _ _ hy ho
  refine ⟨by rw [one_smul,hb,hcentre],?_⟩
  intro p hp
  have hp' : P.F.proj p = a.b := hp.trans (congrArg Sigma.fst hy)
  obtain ⟨x,hx⟩ := (P.realise a.b).surjective ⟨p,hp'⟩
  have e : (P.realise a.b x).val = p := congrArg Subtype.val hx
  rw [one_smul,hf' p hp',← e,hcentral,ev_realise]

theorem shifted_stable (a : L) :
    IsStable (markedRelation g (n+r))
      (marked (shifted a.order (param a)) (shift_valid a.order (y := param a) a.legal)) := by
  have hs := (IsStable.congr_iff (markedRelation g (n+r))
    (markedIso_iff_nonemptyIso.mpr ⟨a.iso⟩)).mpr (stable_reindex _ _ (Q.obj a.c).property)
  have he : marked (shifted a.order (param a)) (shift_valid a.order (y := param a) a.legal) =
      reindex (marked (param a) a.legal) a.order⁻¹ := by
    unfold marked remarkCurve reindex
    congr 1
    exact label_shift (n := n) (ℓ := ℓ) (P := P) a.order (param a)
  rw [he]
  exact stable_reindex _ _ hs

theorem reverse_change {R Q : CurvePatch g r} (h : Q.compatible R) :
    R.compatible Q := by
  intro b c e
  obtain ⟨f,u,hc,he,hs,ht,hf,hf',hu,hu',hm,hi⟩ := h c b e.symm
  refine ⟨f.symm,u.symm,he ▸ f.map_source hc,by rw [← he,f.left_inv hc],ht,hs,
    hf',hf,hu',hu,?_,?_⟩
  · intro x
    have hx := hm (e.hom x)
    change u (Q.realise c (e.hom x)).val =
      (R.realise b (e.hom.symm (e.hom x))).val at hx
    rw [Equiv.symm_apply_apply] at hx
    exact (u.left_inv (show (Q.realise c (e.hom x)).val ∈ u.source by
      rw [hs,mem_preimage,show Q.F.proj (Q.realise c (e.hom x)).val = c from
        (Q.realise c (e.hom x)).property]
      exact hc)).symm.trans (congrArg u.symm hx) |>.symm
  intro z hz
  obtain ⟨a,ha,rfl⟩ : ∃ a ∈ f.source, f a = z := ⟨f.symm z,f.map_target hz,f.right_inv hz⟩
  rw [f.left_inv ha]
  obtain ⟨i,hh⟩ := hi a ha
  refine ⟨i.symm,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := i.hom.surjective x
  change u.symm (R.realise (f a) (i.hom y)).val =
    (Q.realise a (i.hom.symm (i.hom y))).val
  rw [Equiv.symm_apply_apply,← hh]
  apply u.left_inv
  rw [hs,mem_preimage,show Q.F.proj (Q.realise a y).val = a from (Q.realise a y).property]
  exact ha

def unperm {A B : MarkedCurve g (n+r)} {σ : Equiv.Perm (Fin r)}
    (i : MarkedCurve.Iso (reindex A σ) (reindex B σ)) : MarkedCurve.Iso A B where
  hom := i.hom
  lift := i.lift
  hom_ν := i.hom_ν
  hom_mark k := by
    obtain ⟨j,rfl⟩ := (auxIndex n σ).surjective k
    exact i.hom_mark j

theorem transfer (hv : variation (n := n) (ℓ := ℓ) P r) (hq : VersalPatch Q) (a : L) :
    ∃ U s, sectionOn (n := n) (ℓ := ℓ) (r := r) (P := P) (Q := Q) U s a.order ∧
      param a ∈ U ∧ s (param a) = a := by
  let σ := a.order
  let T : Y → Y := shifted σ
  have hT : Continuous T := shift_cont σ
  obtain ⟨R,hR,U,c,f,ho,ha,hc,hf,hi⟩ :=
    hv (T (param a)) (shift_valid σ (y := param a) a.legal) (shifted_stable a)
  obtain ⟨ha',i,hi'⟩ := hi _ ha
  let j := undo_iso σ (y := param a) (h := ha') i
  let e : MarkedCurve.Iso (R.obj (c (T (param a)))).val (Q.obj a.c).val :=
    unperm (j.symm.trans a.iso)
  obtain ⟨b,u,hb,hb',hsrc,_,hbC,_,huC,_,hmid,hend⟩ :=
    reverse_change (hq.2 R hR) _ _ e
  let V := T ⁻¹' (U ∩ c ⁻¹' b.source)
  have hV : IsOpen V := (hc.isOpen_inter_preimage ho b.open_source).preimage hT
  have hy : param a ∈ V := ⟨ha,hb⟩
  have hbase : ContinuousOn (fun y => b (c (T y))) V :=
    hbC.continuousOn.comp (hc.comp hT.continuousOn (fun _ h => h.1)) (fun _ h => h.2)
  let S : Y × P.T → Y × P.T := fun z => (T z.1,z.2)
  have hS : Continuous S := (hT.comp continuous_fst).prod_mk continuous_snd
  have ht : ContinuousOn (fun z => u (f (S z))) (domain V) := by
    refine huC.continuousOn.comp (hf.comp hS.continuousOn
      (fun z hz => ⟨hz.1.1,hz.2⟩)) ?_
    rintro ⟨y,p⟩ ⟨hY,hp⟩
    change P.F.proj p = y.1 at hp
    obtain ⟨x,hx⟩ := (P.realise y.1).surjective ⟨p,hp⟩
    have hxp : (P.realise y.1 x).val = p := congrArg Subtype.val hx
    obtain ⟨h,k,hk⟩ := hi (T y) hY.1
    change f (T y,p) ∈ u.source
    rw [← hxp]
    change f (T y,(P.realise (T y).1 x).val) ∈ u.source
    rw [hk x,hsrc,mem_preimage]
    have hp' : R.F.proj (R.realise (c (T y)) (k.hom x)).val = c (T y) :=
      (R.realise _ _).property
    rw [hp']
    exact hY.2
  refine ⟨V,?_⟩
  suffices h : ∃ s : Y → L, sectionOn V s a.order ∧ s (param a) = a by
    obtain ⟨s,hs,he⟩ := h
    exact ⟨s,hs,hy,he⟩
  refine construct a V _ _ hV hy hbase ht hb' ?_ ?_
  · intro x
    change u (f (T (param a),(P.realise (T (param a)).1 x).val)) = _
    rw [hi' x,hmid]
    change (Q.realise a.c (a.iso.hom (i.hom.symm (i.hom x)))).val = _
    rw [Equiv.symm_apply_apply]
  intro y hY
  obtain ⟨h,k,hk⟩ := hi (T y) hY.1
  obtain ⟨l,hl⟩ := hend (c (T y)) hY.2
  refine ⟨undo_valid σ y h, (undo_iso σ (y := y) (h := h) k).trans (reindexIso σ l),?_⟩
  intro x
  change u (f (T y,(P.realise (T y).1 x).val)) = _
  rw [hk x,hl]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label
