import InfinitaryCombinatorics.Constructible.Ordinals
import InfinitaryCombinatorics.Principles.SimplifiedMorass
import MorassCriterion

/-! # Reading the graphs in a coded morass

A chart specifies the widths and the domains of the graphs. No
factorization, coherence or splitting law is assumed here. Its native
maps ignore values outside the source, as in MorassDiagram.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square

universe u v
variable {M : Structure.{v}} {H θ : Ordinal.{u}} {D : M.Domain}
variable {E : Ordinals.{u,v} M}

structure Chart (E : Ordinals.{u,v} M) (D : M.Domain) (H θ : Ordinal.{u}) where
  width : H.ToType → M.Domain
  incoming : H.ToType → M.Domain
  table : Table_d D (E.val H)
  cell : ∀ i, Cell_d D (E.point i) (width i) (incoming i)
  ord : ∀ i, M.IsOrdinal (width i)
  sub : ∀ i, M.MemberSubset (width i) (E.val θ)
  functions : ∀ {i j : H.ToType} {g}, i < j → Rd_entry_d (E.point i) g (incoming j) →
    Fn0_d (width i) (width j) g

namespace Chart
variable (C : Chart E D H θ)
variable {i j k : H.ToType} {x y z : θ.ToType} {g t r : M.Domain}
variable {f l m : θ.ToType → θ.ToType}

def L (i : H.ToType) : Set θ.ToType := {x | M.mem (E.point x) (C.width i)}

def Rep (i : H.ToType) (g : M.Domain) (f : θ.ToType → θ.ToType) : Prop :=
  ∀ x ∈ C.L i, Rd_entry_d (E.point x) (E.point (f x)) g

def Member (i j : H.ToType) (g : M.Domain) : Prop :=
  i < j ∧ Rd_entry_d (E.point i) g (C.incoming j)

def F (i j : H.ToType) : Set (θ.ToType → θ.ToType) :=
  {f | ∃ g, C.Member i j g ∧ C.Rep i g f}

theorem lower (i : H.ToType) : IsLowerSet (C.L i) :=
  fun _ _ xy hx => xy.eq_or_lt.elim (fun e => e.symm ▸ hx)
    (fun l => (C.ord i).transitive _ hx _ (E.point_lt.mpr l))

theorem labels {a : M.Domain} (ha : M.mem a (C.width i)) :
    ∃ x ∈ C.L i, a = E.point x := by
  obtain ⟨x,rfl⟩ := E.points (C.sub _ _ ha)
  exact ⟨x,ha,rfl⟩

theorem fn (m : C.Member i j g) : Fn0_d (C.width i) (C.width j) g :=
  C.functions m.1 m.2

theorem decode (m : C.Member i j g) : ∃ f, C.Rep i g f := by
  classical
  have total (x : θ.ToType) : ∃ y : θ.ToType, x ∈ C.L i →
      Rd_entry_d (E.point x) (E.point y) g := by
    by_cases h : x ∈ C.L i
    · obtain ⟨_,a,b⟩ := (C.fn m).2.1 _ h
      obtain ⟨y,_,rfl⟩ := C.labels a
      exact ⟨y,fun _ => b⟩
    exact ⟨x,fun a => (h a).elim⟩
  choose f hf using total
  exact ⟨f,hf⟩

theorem maps (mf : f ∈ C.F i j) : MapsTo f (C.L i) (C.L j) := by
  obtain ⟨_,m,p⟩ := mf
  exact fun x hx => ((C.fn m).bound_l (p x hx)).2

theorem value (m : C.Member i j g) (p : C.Rep i g f)
    (e : Rd_entry_d (E.point x) (E.point y) g) : f x = y :=
  E.point_inj (Transitions.value_unique (C.fn m) (p x ((C.fn m).bound_l e).1) e)

theorem pair (m : C.Member i j g) (p : C.Rep i g f) {a b : M.Domain}
    (e : Rd_entry_d a b g) : ∃ x ∈ C.L i, a = E.point x ∧ b = E.point (f x) := by
  obtain ⟨x,hx,rfl⟩ := C.labels ((C.fn m).bound_l e).1
  exact ⟨x,hx,rfl,Transitions.value_unique (C.fn m) e (p x hx)⟩

theorem product_iff (mg : C.Member i j g) (mt : C.Member j k t) (mr : C.Member i k r)
    (pf : C.Rep i g f) (pl : C.Rep j t l) (pm : C.Rep i r m) :
    Product_d g t r ↔ EqOn m (l ∘ f) (C.L i) := by
  constructor
  · intro c x hx
    have a := pf x hx
    exact C.value mr pm (c _ _ _ a (pl _ ((C.fn mg).bound_l a).2))
  intro e a b d ab bd
  obtain ⟨x,hx,rfl,rfl⟩ := C.pair mg pf ab
  have de := Transitions.value_unique (C.fn mt) bd (pl _ ((C.fn mg).bound_l ab).2)
  rw [de,show l (f x) = m x from (e hx).symm]
  exact pm x hx

theorem arrow_iff (mg : C.Member i j g) (pf : C.Rep i g f) :
    Arrow_d (C.width i) (C.width j) g ↔ StrictMonoOn f (C.L i) := by
  constructor
  · exact fun a x hx y hy l =>
      E.point_lt.mp ((a.strict (pf x hx) (pf y hy)).mp (E.point_lt.mpr l))
  intro mono
  refine ⟨C.fn mg,?_⟩
  intro a b c d ac bd
  obtain ⟨x,hx,rfl,rfl⟩ := C.pair mg pf ac
  obtain ⟨y,hy,rfl,rfl⟩ := C.pair mg pf bd
  exact E.point_lt.trans ((mono.lt_iff_lt hx hy).symm.trans E.point_lt.symm)

end Chart

end InfinitaryCombinatorics.Constructible
