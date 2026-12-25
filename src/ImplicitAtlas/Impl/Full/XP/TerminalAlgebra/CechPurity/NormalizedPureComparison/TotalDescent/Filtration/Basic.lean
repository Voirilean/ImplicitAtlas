import ImplicitAtlas.Specs.Full.XP.ProjectStatement
noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
namespace ImplicitAtlas.Full.XP.TotalTail
variable {R X : Type} [CommRing R] [TopologicalSpace X]
variable (A : KColumns R X) (n : ℕ)

private theorem cast_zero_degree (C : ComplexOf R) {i j : ℤ} (e : i = j) :
    cast (congrArg (fun k => ↥(C.X k)) e) (0 : C.X i) = (0 : C.X j) := by
  subst j
  rfl

/-- The actual degree product, with all coordinates below cutoff c zero. -/
def tailModule (c : ℕ) (K : KSet X) (m : ℤ) : Submodule R ↥((A.totalAt n K).X m) where
  carrier := {x | ∀ p : Fin (n+1), p.val < c → x p = 0}
  zero_mem' := by intro p hp; rfl
  add_mem' := by
    intro x y hx hy p hp
    change x p + y p = 0
    rw [hx p hp,hy p hp,add_zero]
  smul_mem' := by
    intro a x hx p hp
    change a • x p = 0
    rw [hx p hp,smul_zero]

theorem tail_d_mem (c : ℕ) (K : KSet X) (m : ℤ)
    (x : (A.totalAt n K).X m) (hx : x ∈ tailModule A n c K m) :
    (A.totalAt n K).d m (m+1) x ∈ tailModule A n c K (m+1) := by
  intro p hp
  rcases p with ⟨p,hpn⟩
  cases p with
  | zero =>
    rw [KColumns.totalAt_d_apply_zero]
    rw [hx ⟨0,hpn⟩ hp,map_zero]
  | succ q =>
    change q+1 < c at hp
    rw [KColumns.totalAt_d_apply_succ]
    rw [hx ⟨q+1,hpn⟩ hp,map_zero,smul_zero,zero_add]
    rw [hx ⟨q,by omega⟩ (show q < c by omega),map_zero,cast_zero_degree] <;> omega

theorem tail_res_mem (c : ℕ) (K L : KSet X) (h : L.1 ⊆ K.1) (m : ℤ)
    (x : (A.totalAt n K).X m) (hx : x ∈ tailModule A n c K m) :
    ((A.total n).res K L h).f m x ∈ tailModule A n c L m := by
  intro p hp
  rw [KColumns.total_res_apply, hx p hp, map_zero]

def tailDiff (c : ℕ) (K : KSet X) (m : ℤ) :
    tailModule A n c K m →ₗ[R] tailModule A n c K (m+1) where
  toFun x := ⟨(A.totalAt n K).d m (m+1) x.val, tail_d_mem A n c K m x.val x.property⟩
  map_add' x y := Subtype.ext (map_add ((A.totalAt n K).d m (m+1)).hom x.val y.val)
  map_smul' a x := Subtype.ext (map_smul ((A.totalAt n K).d m (m+1)).hom a x.val)

def tailAt (c : ℕ) (K : KSet X) : ComplexOf R :=
  CochainComplex.of (fun m => ModuleCat.of R (tailModule A n c K m))
    (fun m => ModuleCat.ofHom (tailDiff A n c K m)) (fun m => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (A.totalAt n K).d (m+1) (m+1+1) ((A.totalAt n K).d m (m+1) x.val) = 0
      exact congrArg (fun u : (A.totalAt n K).X m ⟶ (A.totalAt n K).X (m+1+1) => u x.val)
        ((A.totalAt n K).d_comp_d m (m+1) (m+1+1)))

theorem tailAt_d (c : ℕ) (K : KSet X) (m : ℤ) :
    (tailAt A n c K).d m (m+1) = ModuleCat.ofHom (tailDiff A n c K m) := CochainComplex.of_d _ _ _ m

def tailResLin (c : ℕ) (K L : KSet X) (h : L.1 ⊆ K.1) (m : ℤ) :
    tailModule A n c K m →ₗ[R] tailModule A n c L m where
  toFun x := ⟨((A.total n).res K L h).f m x.val,tail_res_mem A n c K L h m x.val x.property⟩
  map_add' x y := Subtype.ext (map_add (((A.total n).res K L h).f m).hom x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (((A.total n).res K L h).f m).hom a x.val)

def tailRes (c : ℕ) (K L : KSet X) (h : L.1 ⊆ K.1) :
    tailAt A n c K ⟶ tailAt A n c L where
  f m := ModuleCat.ofHom (tailResLin A n c K L h m)
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst j
    rw [tailAt_d,tailAt_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun u : (A.totalAt n K).X i ⟶ (A.totalAt n L).X (i+1) => u x.val)
      (((A.total n).res K L h).comm i (i+1))

def tail (c : ℕ) : KComplex R X where
  obj K := tailAt A n c K
  res K L h := tailRes A n c K L h
  res_id K := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun u : (A.totalAt n K).X m ⟶ (A.totalAt n K).X m => u x.val)
      (congrArg (fun u : A.totalAt n K ⟶ A.totalAt n K => u.f m) ((A.total n).res_id K))
  res_comp K L M h g := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun u : (A.totalAt n K).X m ⟶ (A.totalAt n M).X m => u x.val)
      (congrArg (fun u : A.totalAt n K ⟶ A.totalAt n M => u.f m) ((A.total n).res_comp K L M h g))

/-- Inclusion of the deeper tail into a shallower tail, using the same tuple. -/
def inclLin (c d : ℕ) (h : d ≤ c) (K : KSet X) (m : ℤ) :
    tailModule A n c K m →ₗ[R] tailModule A n d K m where
  toFun x := ⟨x.val, fun p hp => x.property p (lt_of_lt_of_le hp h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tailIncl (c d : ℕ) (h : d ≤ c) : KArrow (tail A n c) (tail A n d) where
  app K := {
    f m := ModuleCat.ofHom (inclLin A n c d h K m)
    comm' := by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst j
      change _ ≫ (tailAt A n d K).d i (i+1) = (tailAt A n c K).d i (i+1) ≫ _
      rw [tailAt_d,tailAt_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rfl }
  naturality K L hKL := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

/-- Inclusion into the actual unmodified total. -/
def toTotal (c : ℕ) : KArrow (tail A n c) (A.total n) where
  app K := {
    f m := ModuleCat.ofHom (tailModule A n c K m).subtype
    comm' := by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst j
      change _ ≫ (A.totalAt n K).d i (i+1) = (tailAt A n c K).d i (i+1) ≫ _
      rw [tailAt_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl }
  naturality K L hKL := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private theorem neg_shiftSign (p : ℕ) : shiftSign R (-((p : ℕ) : ℤ)) = (-1 : R)^p := by
  induction p with
  | zero => simp [shiftSign,parityOf]
  | succ p ih =>
    rw [show -((p+1 : ℕ) : ℤ) = -(p:ℤ)+(-1) by omega,
      ← ImplicitAtlas.Full.GA.shiftSign_mul, ih, shiftSign_neg_one, pow_succ]

theorem cut_d (c : ℕ) (hc : c < n+1) (K : KSet X) (m : ℤ)
    (x : tailModule A n c K m) :
    ((A.totalAt n K).d m (m+1) x.val) ⟨c,hc⟩ =
      ((-1 : R)^c) • ((A.col c).obj K).d (m-(c:ℤ)) (m+1-(c:ℤ)) (x.val ⟨c,hc⟩) := by
  cases c with
  | zero => rw [KColumns.totalAt_d_apply_zero,pow_zero,one_smul]
  | succ c =>
    rw [KColumns.totalAt_d_apply_succ]
    rw [x.property ⟨c,by omega⟩ (show c < c+1 by omega),map_zero,cast_zero_degree,add_zero] <;> omega

def projLin (c : ℕ) (hc : c < n+1) (K : KSet X) (m : ℤ) :
    tailModule A n c K m →ₗ[R] ↥(((objectwiseShift (A.col c) (-(c:ℤ))).obj K).X m) where
  toFun x := x.val ⟨c,hc⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The quotient coordinate, in the actual signed shifted column. -/
def tailProj (c : ℕ) (hc : c < n+1) :
    KArrow (tail A n c) (objectwiseShift (A.col c) (-(c:ℤ))) where
  app K := {
    f m := ModuleCat.ofHom (projLin A n c hc K m)
    comm' := by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst j
      change _ ≫ (shiftComplex ((A.col c).obj K) (-(c:ℤ))).d i (i+1) =
        (tailAt A n c K).d i (i+1) ≫ _
      rw [shiftComplex_d,tailAt_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change shiftSign R (-(c:ℤ)) • ((A.col c).obj K).d (i-(c:ℤ)) (i+1-(c:ℤ)) (x.val ⟨c,hc⟩) =
        ((A.totalAt n K).d i (i+1) x.val) ⟨c,hc⟩
      rw [cut_d,neg_shiftSign] }
  naturality K L hKL := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((A.col c).res K L hKL).f (m-(c:ℤ)) (x.val ⟨c,hc⟩) =
      (((A.total n).res K L hKL).f m x.val) ⟨c,hc⟩
    rw [KColumns.total_res_apply]

theorem exactTail (c : ℕ) (hc : c < n+1) :
    kShortExact (tailIncl A n (c+1) c (Nat.le_succ c)) (tailProj A n c hc) := by
  intro K m
  refine ⟨?_,?_,?_⟩
  · intro x y h
    apply Subtype.ext
    exact congrArg (fun z : tailModule A n c K m => z.val) h
  · intro x
    change x.val ⟨c,hc⟩ = 0 ↔ ∃ y : tailModule A n (c+1) K m,
      (inclLin A n (c+1) c (Nat.le_succ c) K m y) = x
    constructor
    · intro hx
      refine ⟨⟨x.val, ?_⟩, rfl⟩
      intro p hp
      change p.val < c+1 at hp
      by_cases hpc : p.val < c
      · exact x.property p hpc
      · have he : p = ⟨c,hc⟩ := Fin.ext (show p.val = c by omega)
        rw [he,hx]
    · rintro ⟨y, rfl⟩
      exact y.property ⟨c,hc⟩ (by simp)
  · intro z
    let y : (A.totalAt n K).X m := fun p => if h : p = ⟨c,hc⟩ then
      cast (congrArg (fun q : Fin (n+1) => ↥(((A.col q).obj K).X (m-(q.val:ℤ)))) h.symm) z else 0
    have hy : y ∈ tailModule A n c K m := by
      intro p hp
      unfold y
      rw [dif_neg]
      intro e
      rw [e] at hp
      exact (lt_irrefl c) hp
    refine ⟨⟨y,hy⟩, ?_⟩
    change y ⟨c,hc⟩ = z
    simp [y]

/-- The zero cutoff has no omitted coordinate, so every actual total tuple lifts. -/
def zeroLiftLin (K : KSet X) (m : ℤ) :
    ↥((A.totalAt n K).X m) →ₗ[R] tailModule A n 0 K m where
  toFun x := ⟨x, fun _ hp => (Nat.not_lt_zero _ hp).elim⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fromTotal : KArrow (A.total n) (tail A n 0) where
  app K := {
    f m := ModuleCat.ofHom (zeroLiftLin A n K m)
    comm' := by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst j
      change _ ≫ (tailAt A n 0 K).d i (i+1) = (A.totalAt n K).d i (i+1) ≫ _
      rw [tailAt_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rfl }
  naturality K L h := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

def lastProj : KArrow (A.total n) (objectwiseShift (A.col 0) (-((0 : ℕ) : ℤ))) :=
  KArrow.comp (fromTotal A n) (tailProj A n 0 (Nat.zero_lt_succ n))

theorem exactLast : kShortExact (toTotal A n 1) (lastProj A n) := by
  intro K m
  have he := exactTail A n 0 (Nat.zero_lt_succ n) K m
  refine ⟨?_,?_,?_⟩
  · intro x y h
    exact Subtype.ext h
  · intro x
    change (zeroLiftLin A n K m x).val ⟨0,Nat.zero_lt_succ n⟩ = 0 ↔
      ∃ y : tailModule A n 1 K m, y.val = x
    constructor
    · intro hx
      have hx' : ((tailProj A n 0 (Nat.zero_lt_succ n)).app K).f m (zeroLiftLin A n K m x) = 0 := hx
      obtain ⟨y,hy⟩ := (he.2.1 (zeroLiftLin A n K m x)).mp hx'
      exact ⟨y,congrArg (fun z : tailModule A n 0 K m => z.val) hy⟩
    · rintro ⟨y,rfl⟩
      exact y.property ⟨0,Nat.zero_lt_succ n⟩ (by simp)
  · intro z
    obtain ⟨x,hx⟩ := he.2.2 z
    exact ⟨x.val,hx⟩

/-- All finite stages except the last are the supported tail; at the last
we use the original total definition, not a replacement up to isomorphism. -/
def stage (k : Fin (n+2)) : KComplex R X :=
  if k.val = n+1 then A.total n else tail A n (n+1-k.val)

def graded (j : Fin (n+1)) : KComplex R X :=
  objectwiseShift (A.col (n-j.val)) (-((n-j.val : ℕ) : ℤ))

private theorem step_of_eq {F G H F' G' H' : KComplex R X}
    (hF : F = F') (hG : G = G') (hH : H = H')
    (h : ∃ u : KArrow F' G', ∃ v : KArrow G' H', kShortExact u v) :
    ∃ u : KArrow F G, ∃ v : KArrow G H, kShortExact u v := by
  cases hF
  cases hG
  cases hH
  exact h

theorem stage_step (j : Fin (n+1)) :
    ∃ u : KArrow (stage A n j.castSucc) (stage A n j.succ),
      ∃ v : KArrow (stage A n j.succ) (graded A n j), kShortExact u v := by
  have hj : j.val < n+1 := j.isLt
  have h0 : j.castSucc.val ≠ n+1 := by change j.val ≠ n+1; omega
  by_cases h : j.val = n
  · have h1 : j.succ.val = n+1 := by change j.val+1 = n+1; omega
    have hn : n+1-j.castSucc.val = 1 := by change n+1-j.val = 1; omega
    have hg : n-j.val = 0 := by omega
    have e0 : stage A n j.castSucc = tail A n 1 := by rw [stage,if_neg h0,hn]
    have e1 : stage A n j.succ = A.total n := by rw [stage,if_pos h1]
    have e2 : graded A n j = objectwiseShift (A.col 0) (-((0 : ℕ) : ℤ)) := by rw [graded,hg]
    exact step_of_eq e0 e1 e2 ⟨toTotal A n 1,lastProj A n,exactLast A n⟩
  · have h1 : j.succ.val ≠ n+1 := by change j.val+1 ≠ n+1; omega
    have hc : n-j.val < n+1 := by omega
    have hdeep : n+1-j.castSucc.val = (n-j.val)+1 := by change n+1-j.val = (n-j.val)+1; omega
    have hsh : n+1-j.succ.val = n-j.val := by change n+1-(j.val+1) = n-j.val; omega
    have e0 : stage A n j.castSucc = tail A n ((n-j.val)+1) := by rw [stage,if_neg h0,hdeep]
    have e1 : stage A n j.succ = tail A n (n-j.val) := by rw [stage,if_neg h1,hsh]
    exact step_of_eq e0 e1 rfl ⟨tailIncl A n _ _ (Nat.le_succ _), tailProj A n _ hc, exactTail A n _ hc⟩

theorem stage_zero (K : KSet X) (m : ℤ) :
    Subsingleton ↥(((stage A n 0).obj K).X m) := by
  have hz : (0 : Fin (n+2)).val ≠ n+1 := by simp
  simp only [stage,hz,if_false,Fin.val_zero, Nat.sub_zero]
  change Subsingleton (tailModule A n (n+1) K m)
  refine ⟨fun x y => Subtype.ext (funext fun p => ?_)⟩
  exact (x.property p p.isLt).trans (y.property p p.isLt).symm

def actualFiltration : KFiltration (A.total n) (n+1) where
  stage := stage A n
  start := stage_zero A n
  finish := by simp [stage]
  graded := graded A n
  inc j := (stage_step A n j).choose
  proj j := (stage_step A n j).choose_spec.choose
  exactStep j := (stage_step A n j).choose_spec.choose_spec

end ImplicitAtlas.Full.XP.TotalTail
namespace ImplicitAtlas.Full.XP

theorem pureTotalFiltration :
    ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ (A : KColumns R X) (n : ℕ),
      ∃ P : KFiltration (A.total n) (n+1), ∀ j : Fin (n+1),
        P.graded j = objectwiseShift (A.col (n - j.val)) (-((n - j.val : ℕ) : ℤ)) := by
  intro R X _ _ _ _ A n
  exact ⟨TotalTail.actualFiltration A n,fun _ => rfl⟩

end ImplicitAtlas.Full.XP
