import Formalizations.UniversalNull.CategoryEvent
import Formalizations.UniversalNull.ForestStrictCharge

/-! All labels of a forest lie over one and the same prefix point.
The common point is a coordinate even when we test no labels. -/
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

def rootOf : Point T → Point R := stonePull f.toBoundedLatticeHom

theorem rootOf_cont : Continuous (rootOf f) := continuous_pull _

theorem rootOf_open : IsOpenMap (rootOf f) := open_pull _ (project f) (proj_gc f)

theorem rootOf_trace (t : T) : rootOf f '' traceSet t = traceSet (project f t) :=
  trace_image f.toBoundedLatticeHom _ (proj_gc f) t

theorem rootOf_onto (hi : Function.Injective f) : Function.Surjective (rootOf f) := by
  intro x
  have m : x ∈ rootOf f '' traceSet (f ⊤) := by
    rw [rootOf_trace,project_map f hi]
    simp [traceSet]
  obtain ⟨z,_,e⟩ := m
  exact ⟨z,e⟩

structure Grove (f : CompleteLatticeHom R T) where
  root : Point R
  tree : World (Point T)
  agree : ∀ y, rootOf f (tree.val y) = root

variable {f}

def Grove.patch (r : R) (q : Box (Point T)) : Set (Grove f) :=
  {x | x.root r ∧ x.tree ∈ q.region}

instance groveTop : TopologicalSpace (Grove f) where
  IsOpen U := ∀ x ∈ U, ∃ r q, x ∈ Grove.patch r q ∧ Grove.patch r q ⊆ U
  isOpen_univ x _ := ⟨⊤,Box.full,⟨by simp,fun _ => trivial⟩,subset_univ _⟩
  isOpen_inter _ _ h k x hx := by
    obtain ⟨r,p,⟨hr,hp⟩,s⟩ := h x hx.1
    obtain ⟨t,q,⟨ht,hq⟩,u⟩ := k x hx.2
    refine ⟨r ⊓ t,p.meet q,⟨by simp [hr,ht],fun y => ⟨hp y,hq y⟩⟩,?_⟩
    rintro z ⟨a,b⟩
    rw [InfHomClass.map_inf] at a
    exact ⟨s ⟨a.1,fun y => (b y).1⟩,u ⟨a.2,fun y => (b y).2⟩⟩
  isOpen_sUnion _ h x hx := by
    obtain ⟨V,hv,hV⟩ := mem_sUnion.mp hx
    obtain ⟨r,p,hp,s⟩ := h V hv x hV
    exact ⟨r,p,hp,s.trans (subset_sUnion_of_mem hv)⟩

instance groveMeas : MeasurableSpace (Grove f) := borel _
instance groveBorel : BorelSpace (Grove f) := ⟨rfl⟩

theorem Grove.patch_open (r : R) (q : Box (Point T)) :
    IsOpen (Grove.patch (f := f) r q) := fun _ h => ⟨r,q,h,Subset.rfl⟩

theorem Grove.root_cont : Continuous (Grove.root (f := f)) := by
  apply continuous_def.mpr
  intro U h x hx
  obtain ⟨r,k,s⟩ := h _ hx
  exact ⟨r,Box.full,⟨k,fun _ => trivial⟩,fun _ a => s a.1⟩

theorem Grove.tree_cont : Continuous (Grove.tree (f := f)) := by
  apply continuous_def.mpr
  intro U h x hx
  obtain ⟨q,k,s⟩ := h _ hx
  exact ⟨⊤,q,⟨by simp,k⟩,fun _ a => s a.2⟩

def Grove.small (f : CompleteLatticeHom R T) :=
  {U : Set (Grove f) | ∃ r q, U = Grove.patch r q ∧ U.Nonempty}

theorem Grove.small_open {U : Set (Grove f)} (h : U ∈ Grove.small f) : IsOpen U := by
  obtain ⟨r,q,rfl,_⟩ := h
  exact patch_open _ _

theorem Grove.small_dense {U : Set (Grove f)} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ q ∈ Grove.small f, q ⊆ U := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨r,p,hp,inc⟩ := op x hx
  exact ⟨_,⟨r,p,rfl,x,hp⟩,inc⟩

def Grove.codePoint (x : Grove f) : Point R × (Input → Point T) := (x.root,x.tree.val)

theorem Grove.compact_patch {U : Set (Grove f)} (h : U ∈ Grove.small f) :
    IsClosed (Grove.codePoint '' U) := by
  obtain ⟨r,q,rfl,_⟩ := h
  have eq : Grove.codePoint '' (Grove.patch (f := f) r q) =
      (Prod.fst ⁻¹' traceSet r) ∩ ⋂ y : Input, {p : Point R × (Input → Point T) |
        rootOf f (p.2 y) = p.1} ∩ (fun p => p.2 y) ⁻¹' q.row y := by
    ext p
    constructor
    · rintro ⟨x,⟨u,v⟩,rfl⟩
      exact ⟨u,mem_iInter.mpr fun y => ⟨x.agree y,v y⟩⟩
    rintro ⟨a,b⟩
    exact ⟨⟨p.1,⟨p.2⟩,fun y => (mem_iInter.mp b y).1⟩,
      ⟨a,fun y => (mem_iInter.mp b y).2⟩,rfl⟩
  rw [eq]
  apply IsClosed.inter ((stoneLabel r).property.1.preimage continuous_fst)
  refine isClosed_iInter fun y => ?_
  have h : Continuous (fun p : Point R × (Input → Point T) => p.2 y) :=
    (continuous_apply y).comp continuous_snd
  exact (isClosed_eq ((rootOf_cont f).comp h) continuous_fst).inter ((q.cl y).1.preimage h)

theorem Grove.code_inj : Function.Injective (Grove.codePoint (f := f)) := by
  rintro ⟨x,⟨y⟩,_⟩ ⟨z,⟨w⟩,_⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (x,y) = (z,w) from h)
  rfl

instance groveBaire : BaireSpace (Grove f) where
  baire_property E op dense := by
    rw [dense_iff_inter_open]
    intro U ho ne
    obtain ⟨q,hq,sub⟩ := Grove.small_dense ho ne
    have step (n : ℕ) (p : ↥(Grove.small f)) :
        ∃ r : ↥(Grove.small f), r.val ⊆ p.val ∩ E n := by
      have hit := (dense n).inter_open_nonempty _ (Grove.small_open p.property)
        (by obtain ⟨_,_,_,h⟩ := p.property; exact h)
      obtain ⟨r,hr,inc⟩ := Grove.small_dense ((Grove.small_open p.property).inter (op n)) hit
      exact ⟨⟨r,hr⟩,inc⟩
    choose nextBox hnext using step
    let seq : ℕ → ↥(Grove.small f) := Nat.rec ⟨q,hq⟩ nextBox
    have dec (i : ℕ) : (seq (i+1)).val ⊆ (seq i).val ∩ E i := hnext i (seq i)
    let K (i : ℕ) := Grove.codePoint '' (seq i).val
    have cl (i : ℕ) : IsClosed (K i) := Grove.compact_patch (seq i).property
    have pos (i : ℕ) : (K i).Nonempty := by
      obtain ⟨_,_,_,h⟩ := (seq i).property
      exact h.image _
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun i => image_mono ((dec i).trans inter_subset_left)) pos (cl 0).isCompact cl
    obtain ⟨x,_,rfl⟩ := mem_iInter.mp hp 0
    have hit (i : ℕ) : x ∈ (seq i).val := by
      obtain ⟨z,h,e⟩ := mem_iInter.mp hp i
      exact Grove.code_inj e ▸ h
    exact ⟨x,sub (hit 0),mem_iInter.mpr fun i => (dec i (hit (i+1))).2⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
