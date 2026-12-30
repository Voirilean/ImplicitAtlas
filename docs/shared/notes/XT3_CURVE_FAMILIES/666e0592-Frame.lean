import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Plane
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BlowProjection

/-! The exceptional charts lie entirely in the region where the cutoff is one. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {A : Window X}

def Window.inner (A : Window X) : Set X := A.D ∩ interior {x | A.c x = 1}

theorem Window.inner_open (A : Window X) : IsOpen A.inner := A.opened.inter isOpen_interior

theorem Window.centre_inner (A : Window X) : A.centre ⊆ A.inner :=
  fun x hx => ⟨hx.1,mem_interior_iff_mem_nhds.mpr (A.inside x hx.1 hx.2.1)⟩

structure Frame (A : Window X) (E : Type) [TopologicalSpace E] where
  φ : PartialHomeomorph X (Plane E)
  domain : A.D ⊆ φ.source
  first : ∀ x ∈ A.D, (φ x).2.1 = A.z x
  second : ∀ x ∈ A.D, (φ x).2.2 = A.w x

namespace Frame
variable (B : Frame A E) (j : Bool)

def near (A : Window X) (j : Bool) : Set A.T :=
  A.down ⁻¹' A.inner ∩ A.line ⁻¹' (sphere j).source

theorem near_open (A : Window X) : IsOpen (near A j) :=
  (A.inner_open.preimage A.down_cont).inter ((sphere j).open_source.preimage A.line_cont)

def region : Set (Plane E) :=
  decode j ⁻¹' (B.φ.target ∩ B.φ.symm ⁻¹' A.inner)

theorem region_open : IsOpen (B.region j) :=
  (B.φ.continuousOn_symm.isOpen_inter_preimage B.φ.open_target A.inner_open).preimage (decode_cont j)

def read (p : A.T) : Plane E := encode j (B.φ (A.down p)) (A.line p)

theorem inc_at {p : A.T} (hp : A.down p ∈ A.inner) :
    inc (B.φ (A.down p)).2.1 (B.φ (A.down p)).2.2 (A.line p) := by
  rw [B.first _ hp.1,B.second _ hp.1]
  have hc := interior_subset hp.2
  exact (A.near_centre hp.1 hc _).mp (A.eqn p)

theorem read_eq {p : A.T} (hp : p ∈ near A j) :
    decode j (B.read j p) = B.φ (A.down p) :=
  decode_encode j _ _ hp.2 (B.inc_at hp.1)

theorem read_target {p : A.T} (hp : p ∈ near A j) : B.read j p ∈ B.region j := by
  have hd := B.domain (show A.down p ∈ A.inner from hp.1).1
  change decode j (B.read j p) ∈ B.φ.target ∩ B.φ.symm ⁻¹' A.inner
  rw [B.read_eq j hp]
  exact ⟨B.φ.map_source hd, by rw [mem_preimage,B.φ.left_inv hd];exact hp.1⟩

def pair (u : Plane E) : X × RiemannSphere :=
  (B.φ.symm (decode j u),(sphere j).symm u.2.2)

theorem in_graph {u : Plane E} (h : u ∈ B.region j) : B.pair j u ∈ A.graph := by
  have hi : B.φ.symm (decode j u) ∈ A.inner := h.2
  have hc := interior_subset hi.2
  apply (A.near_centre hi.1 hc ((sphere j).symm u.2.2)).mpr
  rw [← B.first _ hi.1,← B.second _ hi.1,B.φ.right_inv h.1]
  exact decode_inc j u

open scoped Classical in
def make (u : Plane E) : A.T :=
  if h : u ∈ B.region j then ⟨B.pair j u,B.in_graph j h⟩ else A.lift (B.pair j u).1

theorem made {u : Plane E} (h : u ∈ B.region j) : (B.make j u).val = B.pair j u := by
  rw [make,dif_pos h]

theorem made_down {u : Plane E} (h : u ∈ B.region j) :
    A.down (B.make j u) = B.φ.symm (decode j u) :=
  congrArg Prod.fst (B.made j h)

theorem made_line {u : Plane E} (h : u ∈ B.region j) :
    A.line (B.make j u) = (sphere j).symm u.2.2 :=
  congrArg Prod.snd (B.made j h)

theorem make_source {u : Plane E} (h : u ∈ B.region j) : B.make j u ∈ near A j := by
  rw [near,mem_inter_iff,mem_preimage,mem_preimage,B.made_down j h,B.made_line j h]
  exact ⟨h.2,(sphere j).map_target (sphere_target j _)⟩

theorem make_read {p : A.T} (h : p ∈ near A j) : B.make j (B.read j p) = p := by
  have hs := B.domain (show A.down p ∈ A.inner from h.1).1
  apply Subtype.ext
  rw [B.made j (B.read_target j h)]
  apply Prod.ext
  · change B.φ.symm (decode j (B.read j p)) = A.down p
    rw [B.read_eq j h,B.φ.left_inv hs]
  exact (sphere j).left_inv h.2

theorem read_make {u : Plane E} (h : u ∈ B.region j) : B.read j (B.make j u) = u := by
  rw [read,B.made_down j h,B.made_line j h,B.φ.right_inv h.1]
  exact encode_decode j u

end Frame
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
