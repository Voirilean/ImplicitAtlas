import ImplicitAtlas.Specs.KPresheaf

/-! Rigid covers and their faces, Pardon A.9.1–4. -/
noncomputable section
namespace ImplicitAtlas.Full.SA
open TopologicalSpace
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The index set remains X even when several indices give the same open. -/
structure RigidCover (X : Type) [TopologicalSpace X] where
  U : X → Set X
  isOpen : ∀ x, IsOpen (U x)
  finite_values : (Set.range U).Finite
  closedFiber : ∀ W, closure {x | U x = W} ⊆ W

namespace RigidCover

theorem mem_U (V : RigidCover X) (x : X) : x ∈ V.U x :=
  V.closedFiber (V.U x) (subset_closure (show x ∈ {t | V.U t = V.U x} from rfl))

instance : Preorder (RigidCover X) where
  le V W := ∀ x, W.U x ⊆ V.U x
  le_refl _ _ := Set.Subset.rfl
  le_trans _ _ _ h k x := (k x).trans (h x)

theorem le_def {V W : RigidCover X} : V ≤ W ↔ ∀ x, W.U x ⊆ V.U x := Iff.rfl

def whole : RigidCover X where
  U _ := Set.univ
  isOpen _ := isOpen_univ
  finite_values := Set.finite_range_const
  closedFiber W := by
    intro x hx
    by_cases h : (Set.univ : Set X) = W
    · rw [← h]
      exact Set.mem_univ _
    · simp [h] at hx

instance : Nonempty (RigidCover X) := ⟨whole⟩

/-- Group finitely many labels with coincident open values. The closure of
each resulting fiber is controlled by the closures of the label fibers. -/
private theorem groupFiber {ι : Type} (g : X → ι) (A : ι → Set X)
    {s : Set ι} (hs : s.Finite) (hg : ∀ x, g x ∈ s)
    (ha : ∀ i, closure {x | g x = i} ⊆ A i) (W : Set X) :
    closure {x | A (g x) = W} ⊆ W := by
  have h : {x | A (g x) = W} ⊆ ⋃ i ∈ s ∩ {i | A i = W}, {x | g x = i} := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨g x, ⟨hg x, hx⟩, rfl⟩
  refine (closure_mono h).trans ?_
  rw [(hs.inter_of_left _).closure_biUnion]
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
  rw [← (show A i = W from hi.2)]
  exact ha i hxi

/-- Common refinement by pointwise intersection. -/
def common (V W : RigidCover X) : RigidCover X where
  U x := V.U x ∩ W.U x
  isOpen x := (V.isOpen x).inter (W.isOpen x)
  finite_values := by
    refine ((V.finite_values.prod W.finite_values).image
      (fun i : Set X × Set X => i.1 ∩ i.2)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(V.U x, W.U x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩
  closedFiber := by
    refine groupFiber (fun x => (V.U x, W.U x)) (fun i => i.1 ∩ i.2)
      (V.finite_values.prod W.finite_values) (fun x => ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩) ?_
    intro i x hx
    exact ⟨V.closedFiber i.1 (closure_mono (fun _ h => congrArg Prod.fst h) hx),
      W.closedFiber i.2 (closure_mono (fun _ h => congrArg Prod.snd h) hx)⟩

theorem le_common_left (V W : RigidCover X) : V ≤ V.common W :=
  fun _ => Set.inter_subset_left

theorem le_common_right (V W : RigidCover X) : W ≤ V.common W :=
  fun _ => Set.inter_subset_right

instance : IsDirected (RigidCover X) (· ≤ ·) where
  directed V W := ⟨V.common W, V.le_common_left W, V.le_common_right W⟩

end RigidCover

/-- Pullback from A.9.4, with a separate index for each source point. -/
def rigidPull (f : C(X,Y)) (V : RigidCover Y) : RigidCover X where
  U x := f ⁻¹' V.U (f x)
  isOpen x := (V.isOpen (f x)).preimage f.continuous
  finite_values := by
    refine (V.finite_values.image (fun W => f ⁻¹' W)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨V.U (f x), ⟨f x, rfl⟩, rfl⟩
  closedFiber := by
    refine RigidCover.groupFiber (fun x => V.U (f x)) (fun W => f ⁻¹' W)
      V.finite_values (fun x => ⟨f x, rfl⟩) ?_
    intro W x hx
    exact V.closedFiber W (f.continuous.closure_preimage_subset {y | V.U y = W} hx)

theorem rigidPull_mono (f : C(X,Y)) {V W : RigidCover Y} (h : V ≤ W) :
    rigidPull f V ≤ rigidPull f W :=
  fun x => Set.preimage_mono (h (f x))

theorem rigidPull_id (V : RigidCover X) : rigidPull (ContinuousMap.id X) V = V := rfl

theorem rigidPull_comp (f : C(X,Y)) (g : C(Y,Z)) (V : RigidCover Z) :
    rigidPull (g.comp f) V = rigidPull f (rigidPull g V) := rfl

/-- The open intersection for sheaf coefficients in (A.9.1). -/
def rigidOpenFace (V : RigidCover X) (T : Finset X) : Opens X :=
  ⟨⋂ i ∈ T, V.U i, isOpen_biInter_finset (fun i _ => V.isOpen i)⟩

theorem mem_rigidOpenFace (V : RigidCover X) (T : Finset X) (x : X) :
    x ∈ rigidOpenFace V T ↔ ∀ i ∈ T, x ∈ V.U i := by
  change x ∈ ⋂ i ∈ T, V.U i ↔ _
  simp only [Set.mem_iInter]

/-- The intersection of closures for K-presheaves in (A.9.2). -/
def rigidCompactFace (V : RigidCover X) (T : Finset X) : Set X :=
  {x | ∀ i ∈ T, x ∈ closure (V.U i)}

theorem rigidCompactFace_isClosed (V : RigidCover X) (T : Finset X) :
    IsClosed (rigidCompactFace V T) := by
  have e : rigidCompactFace V T = ⋂ i ∈ T, closure (V.U i) := by
    ext
    simp only [rigidCompactFace, Set.mem_setOf_eq, Set.mem_iInter]
  rw [e]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure

def rigidFace [CompactSpace X] (V : RigidCover X) (T : Finset X) : KSet X :=
  ⟨rigidCompactFace V T, (rigidCompactFace_isClosed V T).isCompact⟩

theorem rigidOpenFace_antitone (V : RigidCover X) {S T : Finset X} (h : S ⊆ T) :
    rigidOpenFace V T ≤ rigidOpenFace V S := by
  intro x hx
  exact (mem_rigidOpenFace V S x).mpr fun i hi => (mem_rigidOpenFace V T x).mp hx i (h hi)

theorem rigidCompactFace_antitone (V : RigidCover X) {S T : Finset X} (h : S ⊆ T) :
    rigidCompactFace V T ⊆ rigidCompactFace V S :=
  fun _ hx i hi => hx i (h hi)

theorem rigidOpenFace_refine {V W : RigidCover X} (h : V ≤ W) (T : Finset X) :
    rigidOpenFace W T ≤ rigidOpenFace V T := by
  intro x hx
  exact (mem_rigidOpenFace V T x).mpr fun i hi => h i ((mem_rigidOpenFace W T x).mp hx i hi)

theorem rigidCompactFace_refine {V W : RigidCover X} (h : V ≤ W) (T : Finset X) :
    rigidCompactFace W T ⊆ rigidCompactFace V T :=
  fun _ hx i hi => closure_mono (h i) (hx i hi)

theorem rigidOpenFace_subset_compactFace (V : RigidCover X) (T : Finset X) :
    (rigidOpenFace V T : Set X) ⊆ rigidCompactFace V T :=
  fun x hx i hi => subset_closure ((mem_rigidOpenFace V T x).mp hx i hi)

theorem rigidOpenFace_pull [DecidableEq Y] (f : C(X,Y)) (V : RigidCover Y) (S : Finset X) :
    (rigidOpenFace (rigidPull f V) S : Set X) = f ⁻¹' (rigidOpenFace V (S.image f) : Set Y) := by
  ext x
  change x ∈ rigidOpenFace (rigidPull f V) S ↔ f x ∈ rigidOpenFace V (S.image f)
  rw [mem_rigidOpenFace, mem_rigidOpenFace]
  constructor
  · intro hx i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hx j hj
  · exact fun hx i hi => hx (f i) (Finset.mem_image_of_mem f hi)

theorem rigidCompactFace_pull_subset [DecidableEq Y] (f : C(X,Y)) (V : RigidCover Y)
    (S : Finset X) :
    rigidCompactFace (rigidPull f V) S ⊆ f ⁻¹' rigidCompactFace V (S.image f) := by
  intro x hx i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  exact f.continuous.closure_preimage_subset (V.U (f j)) (hx j hj)

end ImplicitAtlas.Full.SA
end
