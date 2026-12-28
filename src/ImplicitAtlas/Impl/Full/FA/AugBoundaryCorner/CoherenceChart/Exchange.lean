import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart.Germ
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Decomp
import ImplicitAtlas.Impl.Full.HA.PointCrossAssoc.Basic

/-!
Point products under maps: naturality, exchange of the last two factors, associativity, chart
transport of a product chart, transfer of the normal cycle (Pardon, arXiv:1309.2370v6, A.6,
Remark 4.2.2).
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh (pointTransport_pointMap)
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart

/-! ## Point maps -/

section Maps

variable (R : Type) [CommRing R] {U V W : Type} [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace W]

theorem point_map_map (x : U) (y : V) (z : W) (f : C(U, V)) (g : C(V, W))
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {y}ᶜ {z}ᶜ) (h : C(U, W))
    (hh : ∀ u, h u = g (f u)) (hm : Set.MapsTo h {x}ᶜ {z}ᶜ) (n : ℕ) (a : pointH R x n) :
    pointMap R y z n g hg (pointMap R x y n f hf a) = pointMap R x z n h hm a := by
  rw [ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.pointMap_comp]
  exact ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.pointMap_congr R _ _
    (fun u => (hh u).symm) _ _ n a

theorem point_map_id (x : U) (f : C(U, U)) (hf : ∀ u, f u = u) (hm : Set.MapsTo f {x}ᶜ {x}ᶜ)
    (n : ℕ) (a : pointH R x n) : pointMap R x x n f hm a = a := by
  obtain rfl : f = ContinuousMap.id U := ContinuousMap.ext hf
  exact ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.castPt_rfl R x n a

theorem point_map_heq (x : U) (y : V) (f : C(U, V)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) {n n' : ℕ}
    (hn : n = n') (a : pointH R x n) (a' : pointH R x n') (ha : HEq a a') :
    HEq (pointMap R x y n f hf a) (pointMap R x y n' f hf a') := by
  subst hn
  obtain rfl := eq_of_heq ha
  rfl

theorem point_map_target (x : U) {y y' : V} (h : y = y') (f : C(U, V))
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hf' : Set.MapsTo f {x}ᶜ {y'}ᶜ) (n : ℕ) (a : pointH R x n) :
    HEq (pointMap R x y n f hf a) (pointMap R x y' n f hf' a) := by
  subst h
  rfl

theorem transport_heq [T2Space U] [T2Space V] (hexc : PointExcision R) (c : PartialHomeomorph U V)
    (u : U) (hu : u ∈ c.source) {n n' : ℕ} (hn : n = n') (a : pointH R u n) (a' : pointH R u n')
    (ha : HEq a a') :
    HEq (pointTransport R hexc c u hu n a) (pointTransport R hexc c u hu n' a') := by
  subst hn
  obtain rfl := eq_of_heq ha
  rfl

theorem transport_heq_inj [T2Space U] [T2Space V] (hexc : PointExcision R)
    (c : PartialHomeomorph U V) (u : U) (hu : u ∈ c.source) {n n' : ℕ} (hn : n = n')
    (a : pointH R u n) (a' : pointH R u n')
    (ha : HEq (pointTransport R hexc c u hu n a) (pointTransport R hexc c u hu n' a')) :
    HEq a a' := by
  subst hn
  exact heq_of_eq ((pointTransport R hexc c u hu n).injective (eq_of_heq ha))

theorem transport_smul_heq [T2Space U] [T2Space V] (hexc : PointExcision R)
    (c : PartialHomeomorph U V) (u : U) (hu : u ∈ c.source) {n n' : ℕ} (hn : n = n') (r : ℤ)
    (a : pointH R u n) (a' : pointH R u n') (ha : HEq a a') :
    HEq (pointTransport R hexc c u hu n (r • a)) (r • pointTransport R hexc c u hu n' a') := by
  subst hn
  obtain rfl := eq_of_heq ha
  exact heq_of_eq (map_zsmul _ _ _)

end Maps

/-! ## Point products under maps -/

section Cross

variable (R : Type) [CommRing R] (l : RelativeShuffleLeibniz R) {U V U' V' : Type}
  [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace U'] [TopologicalSpace V']

theorem cross_natural (x : U) (y : V) (x' : U') (y' : V') (f : C(U, U')) (g : C(V, V'))
    (hf : Set.MapsTo f {x}ᶜ {x'}ᶜ) (hg : Set.MapsTo g {y}ᶜ {y'}ᶜ) (M : C(U × V, U' × V'))
    (hM : ∀ w, M w = (f w.1, g w.2)) (hm : Set.MapsTo M {(x, y)}ᶜ {(x', y')}ᶜ) (p q : ℕ)
    (a : pointH R x p) (b : pointH R y q) :
    pointMap R (x, y) (x', y') (p + q) M hm (pointCrossBilinear R l x y p q a b) =
      pointCrossBilinear R l x' y' p q (pointMap R x x' p f hf a) (pointMap R y y' q g hg b) := by
  obtain rfl : M = f.prodMap g := ContinuousMap.ext hM
  exact ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R l x y x' y' f g hf hg hm p q a b

theorem cross_heq (x : U) (y : V) {p p' q q' : ℕ} (hp : p = p') (hq : q = q') (a : pointH R x p)
    (a' : pointH R x p') (ha : HEq a a') (b : pointH R y q) (b' : pointH R y q') (hb : HEq b b') :
    HEq (pointCrossBilinear R l x y p q a b) (pointCrossBilinear R l x y p' q' a' b') := by
  subst hp hq
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  rfl

theorem cross_point_heq {x x' : U} {y y' : V} (hx : x = x') (hy : y = y') (p q : ℕ)
    (a : pointH R x p) (a' : pointH R x' p) (ha : HEq a a') (b : pointH R y q) (b' : pointH R y' q)
    (hb : HEq b b') :
    HEq (pointCrossBilinear R l x y p q a b) (pointCrossBilinear R l x' y' p q a' b') := by
  subst hx hy
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  rfl

end Cross

theorem relCast_heq' {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (h : M = N) (x : M) :
    HEq (relCast R h x) x := by
  subst h
  rfl

theorem negPow_heq {Z : Type} [TopologicalSpace Z] (R : Type) [CommRing R] (z : Z) {n n' : ℕ}
    (hn : n = n') (k : ℕ) (a : pointH R z n) (a' : pointH R z n') (ha : HEq a a') :
    HEq (negPow k a) (negPow k a') := by
  subst hn
  obtain rfl := eq_of_heq ha
  rfl

/-- `M((a,t),b) = (f(a,b), g t)` applied to `(α × η) × β`. -/
theorem exchange_left (l : RelativeShuffleLeibniz ℤ) {Q T P Q' T' : Type} [TopologicalSpace Q]
    [TopologicalSpace T] [TopologicalSpace P] [TopologicalSpace Q'] [TopologicalSpace T']
    (f : C(Q × P, Q')) (g : C(T, T')) (M : C((Q × T) × P, Q' × T'))
    (hMf : ∀ x, M x = (f (x.1.1, x.2), g x.1.2)) (q : Q) (t : T) (p : P) (q' : Q') (t' : T')
    (hf : Set.MapsTo f {(q, p)}ᶜ {q'}ᶜ) (hg : Set.MapsTo g {t}ᶜ {t'}ᶜ)
    (hM : Set.MapsTo M {((q, t), p)}ᶜ {(q', t')}ᶜ) (a m b : ℕ) (α : pointH ℤ q a)
    (η : pointH ℤ t m) (β : pointH ℤ p b) :
    HEq (pointMap ℤ ((q, t), p) (q', t') (a + m + b) M hM
        (pointCrossBilinear ℤ l (q, t) p (a + m) b (pointCrossBilinear ℤ l q t a m α η) β))
      (pointCrossBilinear ℤ l q' t' (a + b) m
        (pointMap ℤ (q, p) q' (a + b) f hf (pointCrossBilinear ℤ l q p a b α β))
        (negPow (m * b) (pointMap ℤ t t' m g hg η))) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : C((Q × T) × P, (Q × P) × T), ∀ w, τ w = ((w.1.1, w.2), w.1.2) :=
    ⟨⟨fun w => ((w.1.1, w.2), w.1.2),
      ((continuous_fst.comp continuous_fst).prod_mk continuous_snd).prod_mk
        (continuous_snd.comp continuous_fst)⟩, fun _ => rfl⟩
  have hτm : Set.MapsTo τ {((q, t), p)}ᶜ {((q, p), t)}ᶜ := by
    intro w hw e
    apply hw
    rw [Set.mem_singleton_iff, hτ] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e3, e4⟩ := Prod.mk.inj e1
    exact Prod.ext (Prod.ext e3 e2) e4
  have hfg : Set.MapsTo (f.prodMap g) {((q, p), t)}ᶜ {(q', t')}ᶜ := by
    intro w hw
    have h1 : ((w.1.1, w.2), w.1.2) ∈ ({((q, t), p)} : Set ((Q × T) × P))ᶜ := by
      intro e
      apply hw
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp e)
      obtain ⟨e3, e4⟩ := Prod.mk.inj e1
      exact Prod.ext (Prod.ext e3 e2) e4
    have h2 := hM h1
    rw [hMf] at h2
    exact h2
  have S := pointCross_middle l q t p a m b α η β τ hτ hτm
  rw [← point_map_map ℤ ((q, t), p) ((q, p), t) (q', t') τ (f.prodMap g) hτm hfg M
    (fun u => by rw [hMf, hτ]; rfl) hM]
  refine (point_map_heq ℤ _ _ (f.prodMap g) hfg (show a + m + b = a + b + m by omega) _ _ S).trans
    (heq_of_eq ?_)
  unfold negPow
  rw [map_zsmul, map_zsmul]
  congr 1
  exact cross_natural ℤ l (q, p) t q' t' f g hf hg (f.prodMap g) (fun _ => rfl) hfg (a + b) m _ η

/-- `M(a,(b,t)) = (f(a,b), g t)` applied to `α × (β × η)`. -/
theorem exchange_right (l : RelativeShuffleLeibniz ℤ) {P Q T Q' T' : Type} [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace T] [TopologicalSpace Q'] [TopologicalSpace T']
    (f : C(P × Q, Q')) (g : C(T, T')) (M : C(P × (Q × T), Q' × T'))
    (hMf : ∀ x, M x = (f (x.1, x.2.1), g x.2.2)) (p : P) (q : Q) (t : T) (q' : Q') (t' : T')
    (hf : Set.MapsTo f {(p, q)}ᶜ {q'}ᶜ) (hg : Set.MapsTo g {t}ᶜ {t'}ᶜ)
    (hM : Set.MapsTo M {(p, (q, t))}ᶜ {(q', t')}ᶜ) (a b m : ℕ) (α : pointH ℤ p a)
    (β : pointH ℤ q b) (η : pointH ℤ t m) :
    HEq (pointMap ℤ (p, (q, t)) (q', t') (a + (b + m)) M hM
        (pointCrossBilinear ℤ l p (q, t) a (b + m) α (pointCrossBilinear ℤ l q t b m β η)))
      (pointCrossBilinear ℤ l q' t' (a + b) m
        (pointMap ℤ (p, q) q' (a + b) f hf (pointCrossBilinear ℤ l p q a b α β))
        (pointMap ℤ t t' m g hg η)) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : C((P × Q) × T, P × (Q × T)), ∀ w, τ w = (w.1.1, (w.1.2, w.2)) :=
    ⟨⟨fun w => (w.1.1, (w.1.2, w.2)),
      (continuous_fst.comp continuous_fst).prod_mk
        ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)⟩, fun _ => rfl⟩
  have hτm : Set.MapsTo τ {((p, q), t)}ᶜ {(p, (q, t))}ᶜ := by
    intro w hw e
    apply hw
    rw [Set.mem_singleton_iff, hτ] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e3, e4⟩ := Prod.mk.inj e2
    exact Prod.ext (Prod.ext e1 e3) e4
  have hfg : Set.MapsTo (f.prodMap g) {((p, q), t)}ᶜ {(q', t')}ᶜ := by
    intro w hw
    have h2 := hM (hτm hw)
    rw [hMf, hτ] at h2
    exact h2
  have A : HEq (pointMap ℤ ((p, q), t) (p, (q, t)) (a + b + m) τ hτm
      (pointCrossBilinear ℤ l (p, q) t (a + b) m (pointCrossBilinear ℤ l p q a b α β) η))
      (pointCrossBilinear ℤ l p (q, t) a (b + m) α (pointCrossBilinear ℤ l q t b m β η)) :=
    (heq_of_eq (ImplicitAtlas.Full.HA.Impl.PointCrossAssoc.pointCross_assoc ℤ l p q t a b m α β η τ hτ hτm)).trans
      (relCast_heq' _ _)
  have B := point_map_heq ℤ (p, (q, t)) (q', t') M hM (show a + (b + m) = a + b + m by omega) _ _
    A.symm
  refine B.trans (heq_of_eq ?_)
  rw [point_map_map ℤ ((p, q), t) (p, (q, t)) (q', t') τ M hτm hM (f.prodMap g)
    (fun u => by rw [hMf, hτ]; rfl) hfg]
  exact cross_natural ℤ l (p, q) t q' t' f g hf hg (f.prodMap g) (fun _ => rfl) hfg (a + b) m _ η

/-! ## Chart transport of a product chart -/

section Charts

variable (R : Type) [CommRing R] (hexc : PointExcision R) (l : RelativeShuffleLeibniz R)
  {U U' W Z Y : Type} [TopologicalSpace U] [TopologicalSpace U'] [TopologicalSpace W]
  [TopologicalSpace Z] [TopologicalSpace Y] [T2Space U] [T2Space U'] [T2Space Z] [T2Space Y]

theorem transport_left (c : PartialHomeomorph U U') (e : PartialHomeomorph Z Y) (r : C(U × W, Z))
    (hr : ∀ u w, u ∈ c.source → r (u, w) ∈ e.source) (M : C(U' × W, Y))
    (hM : ∀ u ∈ c.source, ∀ w, e (r (u, w)) = M (c u, w))
    (u : U) (hu : u ∈ c.source) (w : W) (p q : ℕ) (a : pointH R u p) (b : pointH R w q)
    (u' : U') (hu' : c u = u') (y : Y) (hy : M (u', w) = y) (z : Z) (hz : r (u, w) = z)
    (hrm : Set.MapsTo r {(u, w)}ᶜ {z}ᶜ) (hMm : Set.MapsTo M {(u', w)}ᶜ {y}ᶜ) (hze : z ∈ e.source)
    (a' : pointH R u' p) (ha : HEq (pointTransport R hexc c u hu p a) a') :
    HEq (pointTransport R hexc e z hze (p + q)
        (pointMap R (u, w) z (p + q) r hrm (pointCrossBilinear R l u w p q a b)))
      (pointMap R (u', w) y (p + q) M hMm (pointCrossBilinear R l u' w p q a' b)) := by
  subst hu' hz
  obtain rfl : y = e (r (u, w)) := by rw [← hy, hM u hu]
  obtain rfl := eq_of_heq ha
  apply heq_of_eq
  obtain ⟨as, has⟩ := (hexc U c.source c.open_source u hu p).2 a
  obtain ⟨incl, hincl⟩ : ∃ incl : C(c.source, U), ∀ v : c.source, incl v = v.1 :=
    ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ => rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : C(c.source, U'), ∀ v : c.source, cs v = c v.1 :=
    ⟨⟨c.source.restrict c, c.continuousOn.restrict⟩, fun _ => rfl⟩
  have hinj : Function.Injective incl := fun x y h => Subtype.ext (by rw [← hincl, ← hincl, h])
  have hinclm : Set.MapsTo incl {(⟨u, hu⟩ : c.source)}ᶜ {u}ᶜ := by
    intro v hv h
    exact hv (hinj (by rw [hincl ⟨u, hu⟩]; exact h))
  have hcsm : Set.MapsTo cs {(⟨u, hu⟩ : c.source)}ᶜ {c u}ᶜ := by
    intro v hv h
    refine hv (Subtype.ext (c.injOn v.2 hu ?_))
    rw [hcs] at h
    exact h
  have has' : pointMap R (⟨u, hu⟩ : c.source) u p incl hinclm as = a := by
    rw [← has]
    unfold pointInclusion
    exact ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.pointMap_congr R _ _
      hincl _ _ p as
  have h1 : Set.MapsTo (incl.prodMap (ContinuousMap.id W))
      {((⟨u, hu⟩ : c.source), w)}ᶜ {(u, w)}ᶜ := by
    intro v hv h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact hv (Prod.ext (hinj (by rw [hincl ⟨u, hu⟩]; exact h1)) h2)
  have h2 : Set.MapsTo (cs.prodMap (ContinuousMap.id W))
      {((⟨u, hu⟩ : c.source), w)}ᶜ {(c u, w)}ᶜ := by
    intro v hv h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine hv (Prod.ext (Subtype.ext (c.injOn v.1.2 hu ?_)) h2)
    change cs v.1 = c u at h1
    rw [hcs] at h1
    exact h1
  have E1 : pointCrossBilinear R l u w p q a b =
      pointMap R ((⟨u, hu⟩ : c.source), w) (u, w) (p + q) (incl.prodMap (ContinuousMap.id W)) h1
        (pointCrossBilinear R l (⟨u, hu⟩ : c.source) w p q as b) := by
    rw [cross_natural R l (⟨u, hu⟩ : c.source) w u w incl (ContinuousMap.id W) hinclm
      (fun _ h => h) (incl.prodMap (ContinuousMap.id W)) (fun _ => rfl) h1 p q as b, has',
      point_map_id R w (ContinuousMap.id W) (fun _ => rfl)]
  have hf : Set.MapsTo (r.comp (incl.prodMap (ContinuousMap.id W)))
      {((⟨u, hu⟩ : c.source), w)}ᶜ {r (u, w)}ᶜ := hrm.comp h1
  have hgm : Set.MapsTo (M.comp (cs.prodMap (ContinuousMap.id W)))
      {((⟨u, hu⟩ : c.source), w)}ᶜ {e (r (u, w))}ᶜ := hMm.comp h2
  rw [E1, point_map_map R ((⟨u, hu⟩ : c.source), w) (u, w) (r (u, w)) _ r h1 hrm _
    (fun _ => rfl) hf]
  rw [pointTransport_pointMap R hexc e (r (u, w)) hze (W := c.source × W) (⟨u, hu⟩, w)
    (r.comp (incl.prodMap (ContinuousMap.id W)))
    (fun v => by
      change r (incl v.1, v.2) ∈ e.source
      rw [hincl]
      exact hr _ _ v.1.2)
    (M.comp (cs.prodMap (ContinuousMap.id W)))
    (fun v => by
      change M (cs v.1, v.2) = e (r (incl v.1, v.2))
      rw [hincl, hcs]
      exact (hM _ v.1.2 v.2).symm) hf hgm]
  rw [← point_map_map R ((⟨u, hu⟩ : c.source), w) (c u, w) (e (r (u, w)))
    (cs.prodMap (ContinuousMap.id W)) M h2 hMm _ (fun _ => rfl) hgm]
  rw [cross_natural R l (⟨u, hu⟩ : c.source) w (c u) w cs (ContinuousMap.id W) hcsm
    (fun _ h => h) (cs.prodMap (ContinuousMap.id W)) (fun _ => rfl) h2 p q as b,
    point_map_id R w (ContinuousMap.id W) (fun _ => rfl)]
  have hT : pointTransport R hexc c u hu p a = pointMap R (⟨u, hu⟩ : c.source) (c u) p cs hcsm as := by
    rw [← has']
    exact pointTransport_pointMap R hexc c u hu (W := c.source) ⟨u, hu⟩ incl
      (fun v => by rw [hincl]; exact v.2) cs (fun v => by rw [hincl, hcs]) hinclm hcsm p as
  rw [hT]

theorem transport_right (c : PartialHomeomorph U U') (e : PartialHomeomorph Z Y) (r : C(W × U, Z))
    (hr : ∀ w u, u ∈ c.source → r (w, u) ∈ e.source) (M : C(W × U', Y))
    (hM : ∀ u ∈ c.source, ∀ w, e (r (w, u)) = M (w, c u))
    (u : U) (hu : u ∈ c.source) (w : W) (q p : ℕ) (b : pointH R w q) (a : pointH R u p)
    (u' : U') (hu' : c u = u') (y : Y) (hy : M (w, u') = y) (z : Z) (hz : r (w, u) = z)
    (hrm : Set.MapsTo r {(w, u)}ᶜ {z}ᶜ) (hMm : Set.MapsTo M {(w, u')}ᶜ {y}ᶜ) (hze : z ∈ e.source)
    (a' : pointH R u' p) (ha : HEq (pointTransport R hexc c u hu p a) a') :
    HEq (pointTransport R hexc e z hze (q + p)
        (pointMap R (w, u) z (q + p) r hrm (pointCrossBilinear R l w u q p b a)))
      (pointMap R (w, u') y (q + p) M hMm (pointCrossBilinear R l w u' q p b a')) := by
  subst hu' hz
  obtain rfl : y = e (r (w, u)) := by rw [← hy, hM u hu]
  obtain rfl := eq_of_heq ha
  apply heq_of_eq
  obtain ⟨as, has⟩ := (hexc U c.source c.open_source u hu p).2 a
  obtain ⟨incl, hincl⟩ : ∃ incl : C(c.source, U), ∀ v : c.source, incl v = v.1 :=
    ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ => rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : C(c.source, U'), ∀ v : c.source, cs v = c v.1 :=
    ⟨⟨c.source.restrict c, c.continuousOn.restrict⟩, fun _ => rfl⟩
  have hinj : Function.Injective incl := fun x y h => Subtype.ext (by rw [← hincl, ← hincl, h])
  have hinclm : Set.MapsTo incl {(⟨u, hu⟩ : c.source)}ᶜ {u}ᶜ := by
    intro v hv h
    exact hv (hinj (by rw [hincl ⟨u, hu⟩]; exact h))
  have hcsm : Set.MapsTo cs {(⟨u, hu⟩ : c.source)}ᶜ {c u}ᶜ := by
    intro v hv h
    refine hv (Subtype.ext (c.injOn v.2 hu ?_))
    rw [hcs] at h
    exact h
  have has' : pointMap R (⟨u, hu⟩ : c.source) u p incl hinclm as = a := by
    rw [← has]
    unfold pointInclusion
    exact ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.pointMap_congr R _ _
      hincl _ _ p as
  have h1 : Set.MapsTo ((ContinuousMap.id W).prodMap incl)
      {(w, (⟨u, hu⟩ : c.source))}ᶜ {(w, u)}ᶜ := by
    intro v hv h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact hv (Prod.ext h1 (hinj (by rw [hincl ⟨u, hu⟩]; exact h2)))
  have h2 : Set.MapsTo ((ContinuousMap.id W).prodMap cs)
      {(w, (⟨u, hu⟩ : c.source))}ᶜ {(w, c u)}ᶜ := by
    intro v hv h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine hv (Prod.ext h1 (Subtype.ext (c.injOn v.2.2 hu ?_)))
    change cs v.2 = c u at h2
    rw [hcs] at h2
    exact h2
  have E1 : pointCrossBilinear R l w u q p b a =
      pointMap R (w, (⟨u, hu⟩ : c.source)) (w, u) (q + p) ((ContinuousMap.id W).prodMap incl) h1
        (pointCrossBilinear R l w (⟨u, hu⟩ : c.source) q p b as) := by
    rw [cross_natural R l w (⟨u, hu⟩ : c.source) w u (ContinuousMap.id W) incl (fun _ h => h)
      hinclm ((ContinuousMap.id W).prodMap incl) (fun _ => rfl) h1 q p b as, has',
      point_map_id R w (ContinuousMap.id W) (fun _ => rfl)]
  have hf : Set.MapsTo (r.comp ((ContinuousMap.id W).prodMap incl))
      {(w, (⟨u, hu⟩ : c.source))}ᶜ {r (w, u)}ᶜ := hrm.comp h1
  have hgm : Set.MapsTo (M.comp ((ContinuousMap.id W).prodMap cs))
      {(w, (⟨u, hu⟩ : c.source))}ᶜ {e (r (w, u))}ᶜ := hMm.comp h2
  rw [E1, point_map_map R (w, (⟨u, hu⟩ : c.source)) (w, u) (r (w, u)) _ r h1 hrm _
    (fun _ => rfl) hf]
  rw [pointTransport_pointMap R hexc e (r (w, u)) hze (W := W × c.source) (w, ⟨u, hu⟩)
    (r.comp ((ContinuousMap.id W).prodMap incl))
    (fun v => by
      change r (v.1, incl v.2) ∈ e.source
      rw [hincl]
      exact hr _ _ v.2.2)
    (M.comp ((ContinuousMap.id W).prodMap cs))
    (fun v => by
      change M (v.1, cs v.2) = e (r (v.1, incl v.2))
      rw [hincl, hcs]
      exact (hM _ v.2.2 v.1).symm) hf hgm]
  rw [← point_map_map R (w, (⟨u, hu⟩ : c.source)) (w, c u) (e (r (w, u)))
    ((ContinuousMap.id W).prodMap cs) M h2 hMm _ (fun _ => rfl) hgm]
  rw [cross_natural R l w (⟨u, hu⟩ : c.source) w (c u) (ContinuousMap.id W) cs (fun _ h => h)
    hcsm ((ContinuousMap.id W).prodMap cs) (fun _ => rfl) h2 q p b as,
    point_map_id R w (ContinuousMap.id W) (fun _ => rfl)]
  have hT : pointTransport R hexc c u hu p a = pointMap R (⟨u, hu⟩ : c.source) (c u) p cs hcsm as := by
    rw [← has']
    exact pointTransport_pointMap R hexc c u hu (W := c.source) ⟨u, hu⟩ incl
      (fun v => by rw [hincl]; exact v.2) cs (fun v => by rw [hincl, hcs]) hinclm hcsm p as
  rw [hT]

end Charts

/-! ## Generators of the normal line -/

theorem tmul_generator_eq_zero (R : Type) [CommRing R] {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : N) (h : Function.Bijective fun r : R => r • n) (x : M)
    (hx : x ⊗ₜ[R] n = 0) : x = 0 := by
  obtain ⟨e, he⟩ : ∃ e : R ≃ₗ[R] N, ∀ r, e r = r • n :=
    ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton R N n) h, fun _ => rfl⟩
  have := congrArg ((TensorProduct.rid R M).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id e.symm.toLinearMap) hx
  have e1 : e.symm n = 1 := e.symm_apply_eq.mpr (by rw [he, one_smul])
  simpa [e1] using this

theorem exists_eq_tmul (R : Type) [CommRing R] {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : N) (h : Function.Bijective fun r : R => r • n)
    (t : M ⊗[R] N) : ∃ m : M, t = m ⊗ₜ[R] n := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, (TensorProduct.zero_tmul M n).symm⟩
  | tmul a b =>
    obtain ⟨r, hr⟩ := h.2 b
    exact ⟨r • a, by rw [← hr, TensorProduct.smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [ha, hb, TensorProduct.add_tmul]⟩

/-- A generating normal cycle pushed along a homeomorphism fixing the origin, with a sign. -/
theorem transfer_normal_cycle (R : Type) [CommRing R] {E F : Type} [TopologicalSpace E]
    [TopologicalSpace F] [Zero E] [Zero F] (ψ : E ≃ₜ F) (hψ0 : ψ 0 = 0) (m m' : ℕ) (hm : m = m')
    (ε : R) (hε : ε * ε = 1) (D : Set E) (e : singularChain R E m) (heD : RelC R Dᶜ m e)
    (he0 : RelC R ({0}ᶜ : Set E) m e)
    (hbij : Function.Bijective fun r : R => r • cl R ({0}ᶜ : Set E) m e) :
    ∃ e' : singularChain R F m', RelC R (ψ '' D)ᶜ m' e' ∧ RelC R ({0}ᶜ : Set F) m' e' ∧
      Function.Bijective (fun r : R => r • cl R ({0}ᶜ : Set F) m' e') ∧
      ∀ (t : E), RelC R ({t}ᶜ : Set E) m e → ∀ (g : C(E, F)), (∀ x, g x = ψ x) →
        ∀ (t' : F), ψ t = t' → ∀ hg : Set.MapsTo g {t}ᶜ {t'}ᶜ,
          HEq (cl R ({t'}ᶜ : Set F) m' e') (ε • pointMap R t t' m g hg (cl R ({t}ᶜ : Set E) m e)) := by
  subst hm
  obtain ⟨g0, hg0⟩ : ∃ g0 : C(E, F), ∀ x, g0 x = ψ x := ⟨⟨ψ, ψ.continuous⟩, fun _ => rfl⟩
  have hmap : ∀ (g : C(E, F)), (∀ x, g x = ψ x) → ∀ (A : Set E) (B : Set F),
      (∀ x ∈ A, ψ x ∈ B) → Set.MapsTo g A B := fun g hg A B h x hx => by
    rw [hg]
    exact h x hx
  have hD : Set.MapsTo g0 Dᶜ (ψ '' D)ᶜ := hmap g0 hg0 _ _ (fun x hx ⟨y, hy, hxy⟩ => by
    exact hx (ψ.injective hxy ▸ hy))
  have h0 : Set.MapsTo g0 ({0}ᶜ : Set E) ({0}ᶜ : Set F) := hmap g0 hg0 _ _ (fun x hx h => by
    exact hx (ψ.injective (h.trans hψ0.symm)))
  have r1 := (pm_cl (R := R) g0 hD heD).1
  have r2 := pm_cl (R := R) g0 h0 he0
  refine ⟨ε • push R m g0 e, ?_, ?_, ?_, ?_⟩
  · have key : ∀ {B : Set F} {c : singularChain R F m}, RelC R B m c → RelC R B m (ε • c) :=
      fun h => rel_smul ε h
    exact key r1
  · exact rel_smul ε r2.1
  · have e1 : cl R ({0}ᶜ : Set F) m (ε • push R m g0 e) = ε • cl R ({0}ᶜ : Set F) m (push R m g0 e) :=
      cl_smul (R := R) ε r2.1
    have e2 : pointMap R (0 : E) (0 : F) m g0 h0 (cl R ({0}ᶜ : Set E) m e) =
        cl R ({0}ᶜ : Set F) m (push R m g0 e) := r2.2
    have hinv : Function.Bijective (pointMap R (0 : E) (0 : F) m g0 h0) := by
      have hsymm : Set.MapsTo (⟨ψ.symm, ψ.symm.continuous⟩ : C(F, E)) {0}ᶜ {0}ᶜ := by
        intro y hy h
        apply hy
        rw [Set.mem_singleton_iff, ← ψ.apply_symm_apply y]
        change ψ (ψ.symm y) = 0
        rw [show ψ.symm y = 0 from h, hψ0]
      refine Function.bijective_iff_has_inverse.mpr
        ⟨pointMap R (0 : F) (0 : E) m ⟨ψ.symm, ψ.symm.continuous⟩ hsymm, fun a => ?_, fun b => ?_⟩
      · rw [point_map_map R (0 : E) (0 : F) (0 : E) g0 _ h0 hsymm (ContinuousMap.id E)
          (fun u => by
            change u = ψ.symm (g0 u)
            rw [hg0, ψ.symm_apply_apply]) (fun _ h => h)]
        exact point_map_id R (0 : E) (ContinuousMap.id E) (fun _ => rfl) _ m a
      · rw [point_map_map R (0 : F) (0 : E) (0 : F) _ g0 hsymm h0 (ContinuousMap.id F)
          (fun u => by
            change u = g0 (ψ.symm u)
            rw [hg0, ψ.apply_symm_apply]) (fun _ h => h)]
        exact point_map_id R (0 : F) (ContinuousMap.id F) (fun _ => rfl) _ m b
    have e3 : (fun r : R => r • cl R ({0}ᶜ : Set F) m (ε • push R m g0 e)) =
        (pointMap R (0 : E) (0 : F) m g0 h0) ∘ (fun r : R => r • cl R ({0}ᶜ : Set E) m e) ∘
          (fun r : R => r * ε) := by
      funext r
      change _ = pointMap R (0 : E) (0 : F) m g0 h0 ((r * ε) • cl R ({0}ᶜ : Set E) m e)
      rw [e1, map_smul, mul_smul]
      exact congrArg (fun z => r • ε • z) e2.symm
    rw [e3]
    refine hinv.comp (hbij.comp ?_)
    refine Function.bijective_iff_has_inverse.mpr ⟨fun r => r * ε, fun a => ?_, fun a => ?_⟩
    · change a * ε * ε = a
      rw [mul_assoc, hε, mul_one]
    · change a * ε * ε = a
      rw [mul_assoc, hε, mul_one]
  · intro t ht g hg t' ht' hgm
    have h1 : Set.MapsTo g ({t}ᶜ : Set E) ({t'}ᶜ : Set F) := hgm
    have r3 := pm_cl (R := R) g h1 ht
    have eg : push R m g e = push R m g0 e := by
      congr 1
      rw [ContinuousMap.ext fun x => (hg x).trans (hg0 x).symm]
    rw [eg] at r3
    have e1 : cl R ({t'}ᶜ : Set F) m (ε • push R m g0 e) =
        ε • cl R ({t'}ᶜ : Set F) m (push R m g0 e) := cl_smul (R := R) ε r3.1
    apply heq_of_eq
    rw [e1]
    exact congrArg (fun z => ε • z) r3.2.symm

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart

end
