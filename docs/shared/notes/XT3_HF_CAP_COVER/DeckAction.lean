import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover.Topology
import ImplicitAtlas.Impl.Full.HF.CappedOrbits.Recapping

/-!
# Deck transformation action of `sphereGroup D x` on `CappedLoop D M x`

Constructs `deckAction : sphereGroup D x → CappedLoop D M x → CappedLoop D M x` and verifies all
axioms of `CoverStatement M`:
- Characterization `deckAction a p = q ↔ Recaps D a p q`,
- Continuity `Continuous (deckAction a)` via local trivializations `coverTriv`,
- Group action laws `deckAction 0 p = p` and `deckAction (a + b) p = deckAction a (deckAction b p)`,
- Freeness `deckAction a p = p → a = 0`,
- Fiber transitivity `p.base = q.base ↔ ∃! a, deckAction a p = q`,
- Preservation of `orbitODE`.
-/

noncomputable section

open scoped Classical Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HF

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

/-- Radial segment from `turn 0` to `0` inside `CappingDisk`. -/
private def radialToZero (t : unitInterval) : CappingDisk :=
  ⟨Complex.ofReal (1 - (t : ℝ)) * (turn 0).val, by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
      (turn 0).property, mul_one]
    linarith [t.2.1]⟩

/-- Build a continuous path from `x` to `u.val 0` for any cap `u` of `l : NullLoop M x`. -/
private def pathToCenter {x : X} (l : NullLoop M x) (u : Cap l.loop) :
    Path x (u.val ⟨0, by simp⟩) :=
  let α : Path x (l.loop (turn 0)) := l.component.somePath
  let β : Path (l.loop (turn 0)) (u.val ⟨0, by simp⟩) :=
    { toFun := fun t => u.val (radialToZero t)
      continuous_toFun := by
        refine u.val.continuous.comp (Continuous.subtype_mk ?_ _)
        exact (Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_subtype_val)).mul continuous_const
      source' := by
        have heq : radialToZero 0 = boundaryPoint (turn 0) := by
          apply Subtype.ext
          change Complex.ofReal (1 - ((0 : unitInterval) : ℝ)) * (turn 0).val = (turn 0).val
          simp only [Set.Icc.coe_zero, sub_zero, Complex.ofReal_one, one_mul]
        change u.val (radialToZero 0) = l.loop (turn 0)
        rw [heq, u.property]
      target' := by
        change u.val (radialToZero 1) = u.val ⟨0, _⟩
        congr 1; apply Subtype.ext
        change Complex.ofReal (1 - ((1 : unitInterval) : ℝ)) * (turn 0).val = 0
        simp only [Set.Icc.coe_one, sub_self, Complex.ofReal_zero, zero_mul] }
  α.trans β

theorem recaps_iff_gluedClass {D : DiskChain} {x : X} (a : sphereGroup D x)
    (l : NullLoop M x) (u v : Cap l.loop) :
    Recaps D a ⟨l, capClass D u⟩ ⟨l, capClass D v⟩ ↔ gluedClass D v u = a.val := by
  constructor
  · rintro ⟨l', u', v', hp, hq, hg⟩
    have hl : l = l' := congrArg CappedLoop.base hp
    subst l'
    have hu : capClass D u = capClass D u' := eq_of_heq (CappedLoop.mk.inj hp).2
    have hv : capClass D v = capClass D v' := eq_of_heq (CappedLoop.mk.inj hq).2
    exact (gluedClass_eq_of_capClass_eq D hv hu).trans hg
  · intro h
    exact ⟨l, u, v, rfl, rfl, h⟩

theorem recaps_unique {D : DiskChain} {x : X} {a : sphereGroup D x} {p q₁ q₂ : CappedLoop D M x}
    (h1 : Recaps D a p q₁) (h2 : Recaps D a p q₂) : q₁ = q₂ := by
  rcases h1 with ⟨l, u₁, v₁, rfl, rfl, hg1⟩
  have hb : q₂.base = l := (recaps_forget h2).symm
  cases q₂ with
  | mk l₂ c₂ =>
    dsimp only at hb
    subst l₂
    obtain ⟨v₂, rfl⟩ := Quotient.exists_rep c₂
    have hg2 : gluedClass D v₂ u₁ = a.val := (recaps_iff_gluedClass a l u₁ v₂).mp h2
    congr 1
    change capClass D v₁ = capClass D v₂
    rw [sameCap_iff]
    calc
      gluedClass D v₁ v₂ = gluedClass D v₁ u₁ + gluedClass D u₁ v₂ := (gluedClass_add D v₁ u₁ v₂).symm
      _ = gluedClass D v₁ u₁ - gluedClass D v₂ u₁ := by rw [gluedClass_neg D u₁ v₂, sub_eq_add_neg]
      _ = a.val - a.val := by rw [hg1, hg2]
      _ = 0 := sub_self _

theorem exists_unique_recaps (hSI : SphereImageStatement X) {D : DiskChain} {x : X}
    (a : sphereGroup D x) (p : CappedLoop D M x) :
    ∃! q : CappedLoop D M x, Recaps D a p q := by
  have ha_sph : a.val ∈ spherical D x := by
    have hset : (sphereGroup D x : Set (GW.H₂ X)) = spherical D x := (hSI.2 D x).2.1
    rw [← hset]
    exact a.property
  rcases ha_sph with ⟨s, w, _, hw_eq⟩
  cases p with
  | mk l c =>
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c
    let β : Path x (u.val ⟨0, by simp⟩) := pathToCenter l u
    let w₀ : BasedDisk (u.val ⟨0, by simp⟩) := conjSphere β w
    let v : Cap l.loop := graftSphere u w₀
    have hgv : gluedClass D v u = a.val := by
      rw [gluedClass_graftSphere hSI D u w₀, gluedClass_conjSphere hSI D β w, hw_eq]
    refine ⟨⟨l, capClass D v⟩, ⟨l, u, v, rfl, rfl, hgv⟩, ?_⟩
    intro q hq
    exact recaps_unique hq ⟨l, u, v, rfl, rfl, hgv⟩

theorem gluedClass_mem_sphereGroup (hSI : SphereImageStatement X) {D : DiskChain} {x : X}
    (l : NullLoop M x) (u v : Cap l.loop) :
    gluedClass D v u ∈ sphereGroup D x := by
  have hset : (sphereGroup D x : Set (GW.H₂ X)) = spherical D x := (hSI.2 D x).2.1
  change gluedClass D v u ∈ (sphereGroup D x : Set (GW.H₂ X))
  rw [hset]
  let β : Path x (u.val ⟨0, by simp⟩) := pathToCenter l u
  let w : BasedDisk x := conjSphere β.symm (diffSphere v u)
  refine ⟨Quot.mk _ w, w, rfl, ?_⟩
  rw [gluedClass_conjSphere hSI D β.symm (diffSphere v u), gluedClass_diffSphere hSI D v u]

/-- The deck transformation action of `sphereGroup D x` on `CappedLoop D M x`. -/
def deckAction (hSI : SphereImageStatement X) (D : DiskChain) (x : X)
    (a : sphereGroup D x) (p : CappedLoop D M x) : CappedLoop D M x :=
  Classical.choose (exists_unique_recaps (M := M) hSI a p).exists

theorem deckAction_recaps (hSI : SphereImageStatement X) (D : DiskChain) (x : X)
    (a : sphereGroup D x) (p : CappedLoop D M x) :
    Recaps D a p (deckAction hSI D x a p) :=
  Classical.choose_spec (exists_unique_recaps (M := M) hSI a p).exists

theorem deckAction_eq_iff (hSI : SphereImageStatement X) (D : DiskChain) (x : X)
    (a : sphereGroup D x) (p q : CappedLoop D M x) :
    deckAction hSI D x a p = q ↔ Recaps D a p q := by
  constructor
  · rintro rfl
    exact deckAction_recaps hSI D x a p
  · intro hq
    exact recaps_unique (deckAction_recaps hSI D x a p) hq

theorem deckAction_base (hSI : SphereImageStatement X) (D : DiskChain) (x : X)
    (a : sphereGroup D x) (p : CappedLoop D M x) :
    (deckAction hSI D x a p).base = p.base :=
  (recaps_forget (deckAction_recaps hSI D x a p)).symm

theorem deckAction_zero (hSI : SphereImageStatement X) (D : DiskChain) (x : X)
    (p : CappedLoop D M x) :
    deckAction hSI D x 0 p = p :=
  (deckAction_eq_iff hSI D x 0 p p).mpr ((recaps_zero_iff p p).mpr rfl)

theorem deckAction_add (hSI : SphereImageStatement X) (D : DiskChain) (x : X)
    (a b : sphereGroup D x) (p : CappedLoop D M x) :
    deckAction hSI D x (a + b) p = deckAction hSI D x a (deckAction hSI D x b p) := by
  rw [deckAction_eq_iff]
  have hb := deckAction_recaps hSI D x b p
  have ha := deckAction_recaps hSI D x a (deckAction hSI D x b p)
  rcases hb with ⟨l, u, v, rfl, hq, hgb⟩
  have hbase : (deckAction hSI D x a (deckAction hSI D x b ⟨l, capClass D u⟩)).base = l := by
    rw [deckAction_base, hq]
  cases hr : deckAction hSI D x a (deckAction hSI D x b ⟨l, capClass D u⟩) with
  | mk l' c' =>
    rw [hr] at hbase ha
    dsimp only at hbase
    subst l'
    obtain ⟨w, rfl⟩ := Quotient.exists_rep c'
    rw [hq] at ha
    have hga : gluedClass D w v = a.val := (recaps_iff_gluedClass a l v w).mp ha
    refine ⟨l, u, w, rfl, rfl, ?_⟩
    calc
      gluedClass D w u = gluedClass D w v + gluedClass D v u := (gluedClass_add D w v u).symm
      _ = a.val + b.val := by rw [hga, hgb]
      _ = (a + b).val := rfl

theorem deckAction_free (hSI : SphereImageStatement X) (D : DiskChain) (x : X)
    (a : sphereGroup D x) (p : CappedLoop D M x) (h : deckAction hSI D x a p = p) :
    a = 0 := by
  have hr : Recaps D a p p := (deckAction_eq_iff hSI D x a p p).mp h
  cases p with
  | mk l c =>
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c
    have hg : gluedClass D u u = a.val := (recaps_iff_gluedClass a l u u).mp hr
    apply Subtype.ext
    rw [← hg, gluedClass_self]
    rfl

theorem deckAction_transitive (hSI : SphereImageStatement X) (D : DiskChain) (x : X)
    (p q : CappedLoop D M x) :
    p.base = q.base ↔ ∃! a : sphereGroup D x, deckAction hSI D x a p = q := by
  constructor
  · intro hb
    cases p with
    | mk l cp =>
      cases q with
      | mk l' cq =>
        dsimp only at hb
        subst hb
        obtain ⟨u, rfl⟩ := Quotient.exists_rep cp
        obtain ⟨v, rfl⟩ := Quotient.exists_rep cq
        let a : sphereGroup D x := ⟨gluedClass D v u, gluedClass_mem_sphereGroup hSI l u v⟩
        refine ⟨a, (deckAction_eq_iff hSI D x a _ _).mpr ⟨l, u, v, rfl, rfl, rfl⟩, ?_⟩
        intro b hb_eq
        have hrec := (deckAction_eq_iff hSI D x b _ _).mp hb_eq
        have hgb : gluedClass D v u = b.val := (recaps_iff_gluedClass b l u v).mp hrec
        exact Subtype.ext hgb.symm
  · rintro ⟨a, ha, _⟩
    rw [← ha, deckAction_base]

theorem deckAction_orbitODE (hSI : SphereImageStatement X) (D : DiskChain) (x : X)
    (H : Hamiltonian M) (a : sphereGroup D x) (p : CappedLoop D M x) :
    orbitODE H (deckAction hSI D x a p).base.loop ↔ orbitODE H p.base.loop := by
  rw [deckAction_base]

/-- Induced action of `sphereGroup D x` on the discrete fiber `DiscreteCap D l₀.loop`. -/
private def fiberAction (hSI : SphereImageStatement X) (D : DiskChain) (x : X)
    (l₀ : NullLoop M x) (a : sphereGroup D x) (c : DiscreteCap D l₀.loop) :
    DiscreteCap D l₀.loop :=
  ⟨congrArg NullLoop.loop (deckAction_base hSI D x a ⟨l₀, c.val⟩) ▸
    (deckAction hSI D x a ⟨l₀, c.val⟩).cap⟩

private lemma deckAction_comm_triv (hSI : SphereImageStatement X) (D : DiskChain) (x : X)
    (R : DiagonalRetractData X) (l₀ : NullLoop M x) (a : sphereGroup D x)
    (p : CappedLoop D M x) (hp : p.base ∈ loopNbhd R l₀) :
    deckAction hSI D x a p =
      (coverTriv hSI D R l₀).invFun
        ((coverTriv hSI D R l₀ p).1, fiberAction hSI D x l₀ a (coverTriv hSI D R l₀ p).2) := by
  cases p with
  | mk l c =>
    have hl : l ∈ loopNbhd R l₀ := hp
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    let u₀ : Cap l₀.loop := retractCap (loopCollar R l₀ hl) v
    have hrec0 := deckAction_recaps hSI D x a ⟨l₀, capClass D u₀⟩
    have hbase0 : (deckAction hSI D x a ⟨l₀, capClass D u₀⟩).base = l₀ :=
      deckAction_base hSI D x a ⟨l₀, capClass D u₀⟩
    cases hq0 : deckAction hSI D x a ⟨l₀, capClass D u₀⟩ with
    | mk l₁ c₁ =>
      rw [hq0] at hbase0 hrec0
      dsimp only at hbase0
      subst l₁
      obtain ⟨w₀, rfl⟩ := Quotient.exists_rep c₁
      have hgw : gluedClass D w₀ u₀ = a.val := (recaps_iff_gluedClass a l₀ u₀ w₀).mp hrec0
      have hrhs : (coverTriv hSI D R l₀).invFun
          ((coverTriv hSI D R l₀ ⟨l, ⟦v⟧⟩).1,
            fiberAction hSI D x l₀ a (coverTriv hSI D R l₀ ⟨l, ⟦v⟧⟩).2) =
          ⟨l, capClass D (extendCap (loopCollar R l₀ hl) w₀)⟩ := by
        have ht2 : (coverTriv hSI D R l₀ ⟨l, ⟦v⟧⟩).2 = ⟨capClass D u₀⟩ := by
          change (if h' : l ∈ loopNbhd R l₀ then
            DiscreteCap.mk (capClassRetract hSI D R l₀ h' (capClass D v))
            else ⟨capClass D (Classical.choice l₀.bounds)⟩) = ⟨capClass D u₀⟩
          rw [dif_pos hl]
          rfl
        have ht1 : (coverTriv hSI D R l₀ ⟨l, ⟦v⟧⟩).1 = l := rfl
        rw [ht1, ht2]
        have hfib : (fiberAction hSI D x l₀ a ⟨capClass D u₀⟩).val = capClass D w₀ := by
          have hcast : ∀ (p : CappedLoop D M x) (hb : p.base = l₀), p = ⟨l₀, ⟦w₀⟧⟩ →
              congrArg NullLoop.loop hb ▸ p.cap = capClass D w₀ := by
            rintro _ hb rfl
            rfl
          exact hcast _ (deckAction_base hSI D x a ⟨l₀, capClass D u₀⟩) hq0
        change (if h : l ∈ loopNbhd R l₀ then
            (⟨l, capClassExtend hSI D R l₀ h (fiberAction hSI D x l₀ a ⟨capClass D u₀⟩).val⟩ :
              CappedLoop D M x)
          else ⟨l₀, (fiberAction hSI D x l₀ a ⟨capClass D u₀⟩).val⟩) =
          ⟨l, capClass D (extendCap (loopCollar R l₀ hl) w₀)⟩
        rw [dif_pos hl, hfib]
        rfl
      rw [hrhs, deckAction_eq_iff]
      have hv_eq : capClass D (extendCap (loopCollar R l₀ hl) u₀) = capClass D v :=
        capClass_extendCap_retractCap D (loopCollar R l₀ hl) v
      have hge : gluedClass D (extendCap (loopCollar R l₀ hl) w₀)
          (extendCap (loopCollar R l₀ hl) u₀) = a.val := by
        rw [gluedClass_extendCap hSI D (loopCollar R l₀ hl) w₀ u₀, hgw]
      refine ⟨l, extendCap (loopCollar R l₀ hl) u₀, extendCap (loopCollar R l₀ hl) w₀, ?_, rfl, hge⟩
      rw [hv_eq]
      rfl

theorem continuous_deckAction (hSI : SphereImageStatement X) (D : DiskChain) (x : X)
    (R : DiagonalRetractData X) (a : sphereGroup D x) :
    Continuous (deckAction (M := M) hSI D x a) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let l₀ := p₀.base
  let t := coverTriv (M := M) (x := x) hSI D R l₀
  have hp₀_src : p₀ ∈ t.source := mem_loopNbhd_self R l₀
  let F : CappedLoop D M x → CappedLoop D M x :=
    fun p => t.invFun ((t p).1, fiberAction hSI D x l₀ a (t p).2)
  have hF_at : ContinuousAt F p₀ := by
    have ht_at : ContinuousAt t p₀ :=
      t.continuousOn_toFun.continuousAt (t.open_source.mem_nhds hp₀_src)
    have hmap_cont : Continuous (fun q : NullLoop M x × DiscreteCap D l₀.loop =>
        (q.1, fiberAction hSI D x l₀ a q.2)) :=
      continuous_fst.prod_mk
        ((continuous_of_discreteTopology (f := fiberAction hSI D x l₀ a)).comp continuous_snd)
    have hmid_mem : ((t p₀).1, fiberAction hSI D x l₀ a (t p₀).2) ∈ t.target :=
      ⟨mem_loopNbhd_self R l₀, Set.mem_univ _⟩
    have hinv_at : ContinuousAt t.invFun ((t p₀).1, fiberAction hSI D x l₀ a (t p₀).2) :=
      t.continuousOn_invFun.continuousAt (t.open_target.mem_nhds hmid_mem)
    have hcomp_mid : ContinuousAt
        (fun p : CappedLoop D M x => ((t p).1, fiberAction hSI D x l₀ a (t p).2)) p₀ :=
      ContinuousAt.comp (g := fun q : NullLoop M x × DiscreteCap D l₀.loop =>
        (q.1, fiberAction hSI D x l₀ a q.2)) hmap_cont.continuousAt ht_at
    exact ContinuousAt.comp (g := t.invFun) hinv_at hcomp_mid
  refine hF_at.congr ?_
  filter_upwards [t.open_source.mem_nhds hp₀_src] with p hp
  exact (deckAction_comm_triv hSI D x R l₀ a p hp).symm

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover
end
