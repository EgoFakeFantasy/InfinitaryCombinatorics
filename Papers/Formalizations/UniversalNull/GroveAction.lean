import Formalizations.UniversalNull.PrefixBase
import Formalizations.UniversalNull.CategoryAction

/-! Saturation inside a common fibre. In particular the fixed algebra
of the unpinned relative forest is exactly the prefix. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)

def Grove.motion : SpaceAction (Grove f) where
  run g x := ⟨x.root,g • x.tree,fun y => x.agree (g⁻¹ • y)⟩
  one := by intro x; simp
  mul := by intro g h x; simp [mul_smul]
  cont g := by
    apply continuous_def.mpr
    intro U h x hx
    obtain ⟨r,q,⟨a,b⟩,l⟩ := h _ hx
    obtain ⟨p,hp,s⟩ := (q.isOpen.preimage (continuous_move g)) x.tree b
    exact ⟨r,p,⟨a,hp⟩,fun _ e => l ⟨e.1,s e.2⟩⟩

theorem Grove.fixed (g : Move) (r : R) :
    (Grove.motion f).act.map g (Grove.base f r) = Grove.base f r := rfl

abbrev LabelFibre (r : Point R) := {z : Point T // rootOf f z = r}

instance labelCompact (r : Point R) : CompactSpace (LabelFibre f r) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (rootOf_cont f) continuous_const).isCompact

def Grove.atRoot (r : Point R) (w : World (LabelFibre f r)) : Grove f :=
  ⟨r,forestMap Subtype.val w,fun y => (w.val y).property⟩

theorem Grove.at_cont (r : Point R) : Continuous (Grove.atRoot f r) := by
  apply continuous_def.mpr
  intro U h x hx
  obtain ⟨s,q,⟨a,b⟩,l⟩ := h _ hx
  exact ⟨boxBack Subtype.val continuous_subtype_val q,b,fun _ e => l ⟨a,e⟩⟩

theorem Grove.at_surj (x : Grove f) {r : Point R} (e : x.root = r) :
    ∃ w, Grove.atRoot f r w = x := by
  subst r
  exact ⟨⟨fun y => ⟨_,x.agree y⟩⟩,rfl⟩

theorem Grove.join_orbit {U V : Set (Grove f)} (h : IsOpen U) (k : IsOpen V)
    (x : Grove f) (hx : x ∈ U) (z : Grove f) (hz : z ∈ V) (eq : x.root = z.root) :
    ∃ g, ∃ w ∈ V, (Grove.motion f).run g w ∈ U := by
  let r := z.root
  letI : Nonempty (LabelFibre f r) := ⟨⟨_,z.agree (0,fun _ => false)⟩⟩
  obtain ⟨a,ha⟩ := Grove.at_surj f x eq
  obtain ⟨b,hb⟩ := Grove.at_surj f z rfl
  let u : Birth.OpenPart (LabelFibre f r) :=
    ⟨_,h.preimage (Grove.at_cont f r)⟩
  have hu : a ∈ u.val := show Grove.atRoot f z.root a ∈ U by rwa [ha]
  have hv : b ∈ Grove.atRoot f r ⁻¹' V := show Grove.atRoot f z.root b ∈ V by rwa [hb]
  obtain ⟨w,m,hw⟩ := (dense_of_mem_residual (Birth.orbit_open u ⟨a,hu⟩)).inter_open_nonempty
    _ (k.preimage (Grove.at_cont f r)) ⟨b,hv⟩
  obtain ⟨g,hg⟩ := mem_iUnion.mp hw
  exact ⟨g,_,m,hg⟩

theorem Grove.orbit (v : GroveBA f) :
    (⨆ g, (Grove.motion f).act.map g v) = Grove.base f (project (Grove.base f) v) := by
  obtain ⟨U,h,rfl⟩ := region_rep v
  have eq : Grove.base f (project (Grove.base f) (region h)) =
      region ((Grove.root_open f U h).preimage (Grove.root_cont (f := f))) := by
    change (Grove.down f).up (catStone R _) = _
    rw [Grove.base_project]
    rfl
  rw [eq]
  apply region_ext
  intro V k
  rw [iSup_disjoint_iff,region_disjoint]
  constructor
  · intro sep
    apply disjoint_left.mpr
    rintro z ⟨x,hx,e⟩ hz
    obtain ⟨g,w,l,m⟩ := Grove.join_orbit f h k x hx z hz e
    have s := sep g⁻¹
    rw [SpaceAction.map_open,inv_inv,region_disjoint] at s
    exact disjoint_left.mp s m l
  intro sep g
  rw [SpaceAction.map_open,region_disjoint]
  apply disjoint_left.mpr
  intro z hz hV
  exact disjoint_left.mp sep (show Grove.root z ∈ Grove.root '' U from ⟨(Grove.motion f).run g⁻¹ z,hz,rfl⟩) hV

theorem Grove.fixed_iff (x : GroveBA f) :
    x ∈ range (Grove.base f) ↔ ∀ g, (Grove.motion f).act.map g x = x := by
  constructor
  · rintro ⟨r,rfl⟩ g
    exact Grove.fixed f g r
  intro h
  exact ⟨_,(Grove.orbit f x).symm.trans (by simp [h])⟩



variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

include hb ha in
theorem Grove.compress : Compresses (law b a) (Grove.motion f).act := by
  apply compresses_of_boxes (Z := Point T) b a hb ha
  intro v ne
  obtain ⟨U,h,⟨x,hx⟩,rfl⟩ := region_dense v ne
  obtain ⟨r,q,hq,sub⟩ := h x hx
  have k := Grove.patch_open (f := f) r q
  refine ⟨q,region k,(region_ne k).mpr ⟨_,hq⟩,region_mono k h sub,?_⟩
  intro g hg
  rw [SpaceAction.map_open]
  apply region_eq
  ext z
  exact and_congr_right fun _ =>
    Set.ext_iff.mp (preserves_box q g hg) z.tree


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
