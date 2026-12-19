import InfinitaryCombinatorics.Constructible.MorassEmbeddings
import MorassBoundedCharts

/-! # Native ordinal charts in L

For each endpoint the set of rows is unbounded and closed at
strict limit points. Every chosen chart is backed by its own graph
in the common internal family. All cardinal bounds are computed in L.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square

universe u v

namespace Universe
variable {α θ : Ordinal.{u}} {R F : L.{u}.Domain}

def LabelFamily (α θ : Ordinal.{u}) (R : L.{u}.Domain) : Prop :=
  OrdinalFamily_d (inner.val α) (inner.val θ) R

theorem label_family (h : RegularInL α) (t : SuccessorInL α θ) :
    ∃ R, LabelFamily α θ R := by
  let f := fun _ : FreeVarId => inner.val α
  let ρ : Env L 0 := ⟨Fin.elim0,f⟩
  have rows := (ordinalRows_sat_l (pairs innerZF) innerZF.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (ordinalRows_models zfl) f)
  exact rows _ _ _ inner.omega (inner.into h.1) h.2 ((successor_iff _ _).mpr t)

theorem LabelFamily.read (r : LabelFamily α θ R)
    {i : α.ToType} (m : Rd_entry_d (inner.point i) F R) :
    ∃ δ < α, ∃ f : δ.ToType ↪o θ.ToType, inner.Represents F f ∧
      F.val = injection f.toEmbedding := by
  obtain ⟨_,_,_,_,b,a,_⟩ := r.2.2 _ _ m
  obtain ⟨δ,l,rfl⟩ := (inner.members α _).mp b
  obtain ⟨f,p⟩ := Ordinals.represents_iff.mpr a
  exact ⟨δ,l,f,p,injection_eq p.1 f.toEmbedding p.2⟩

/-- Each row has one ordinal bound, independent of the graph and endpoint. -/
def BoundedDomains (α θ : Ordinal.{u}) (R : L.{u}.Domain) : Prop :=
  ∀ i : α.ToType, ∃ d < α, ∀ F, Rd_entry_d (inner.point i) F R →
    ∀ {δ : Ordinal.{u}} (f : δ.ToType ↪o θ.ToType), inner.Represents F f → δ ≤ d

theorem LabelFamily.bounded_iff (r : LabelFamily α θ R) :
    BoundedDomains α θ R ↔
      ∀ i, L.mem i (inner.val α) → ∃ d, L.mem d (inner.val α) ∧
        ∀ F, Rd_entry_d i F R → ∀ x y, Rd_entry_d x y F → L.mem x d := by
  constructor
  · intro rows i m
    obtain ⟨i,rfl⟩ := inner.points m
    obtain ⟨d,l,cap⟩ := rows i
    refine ⟨_,inner.into l,?_⟩
    intro F e x y p
    obtain ⟨δ,_,f,a,_⟩ := r.read e
    exact inner.le.mpr (cap F e f a) x (a.1.bound_l p).1
  intro rows i
  obtain ⟨d,m,cap⟩ := rows _ (inner.point_mem i)
  obtain ⟨d,l,rfl⟩ := (inner.members α _).mp m
  refine ⟨d,l,?_⟩
  intro F e δ f a
  apply inner.le.mp
  intro x m
  obtain ⟨_,_,p⟩ := a.1.2.1 x m
  exact cap F e x _ p

theorem bounded_label_family (h : RegularInL α) (t : SuccessorInL α θ) :
    ∃ R, LabelFamily α θ R ∧ BoundedDomains α θ R := by
  let f := fun _ : FreeVarId => inner.val α
  let ρ : Env L 0 := ⟨Fin.elim0,f⟩
  have rows := (boundedCharts_sat_l (pairs innerZF) innerZF.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (boundedCharts_models zfl) f)
  obtain ⟨R,r,b⟩ := rows _ _ _ inner.omega (inner.into h.1) h.2 ((successor_iff _ _).mpr t)
  exact ⟨R,r,(LabelFamily.bounded_iff r).mpr b⟩

/-- Compare positions by their ordinal indices even when the domains differ. -/
def CommonPrefixes (α θ : Ordinal.{u}) (R : L.{u}.Domain) : Prop :=
  ∀ (i : α.ToType) F G, Rd_entry_d (inner.point i) F R → Rd_entry_d (inner.point i) G R →
    ∀ {δ ε : Ordinal.{u}} (f : δ.ToType ↪o θ.ToType) (g : ε.ToType ↪o θ.ToType),
      inner.Represents F f → inner.Represents G g → ∀ x y, f x = g y →
        typein (α := δ.ToType) (· < ·) x = typein (α := ε.ToType) (· < ·) y ∧
          ∀ a < x, ∃ b < y, typein (α := δ.ToType) (· < ·) a = typein (α := ε.ToType) (· < ·) b ∧ f a = g b

theorem LabelFamily.prefix_iff (r : LabelFamily α θ R) :
    CommonPrefixes α θ R ↔ ∀ i, Agree_d i R := by
  constructor
  · intro rows i F G x y z m n e d
    obtain ⟨i,rfl⟩ := inner.points (r.2.2 _ _ m).1
    obtain ⟨_,_,f,p,_⟩ := r.read m
    obtain ⟨_,_,g,q,_⟩ := r.read n
    obtain ⟨x,rfl,rfl⟩ := p.pair e
    obtain ⟨y,rfl,l⟩ := q.pair d
    obtain ⟨eq,prior⟩ := rows i F G m n f g p q x y (inner.point_inj l)
    refine ⟨congrArg inner.val eq,?_⟩
    intro t tx s ts
    obtain ⟨a,ax,rfl⟩ := inner.below tx
    obtain ⟨b,_,ab,v⟩ := prior a ax
    have pos : inner.point a = inner.point b := congrArg inner.val ab
    rw [p.arrow.eq ts (p.2 a),pos,v]
    exact q.2 b
  intro agree i F G m n δ ε f g p q x y eq
  have e := p.2 x
  rw [eq] at e
  obtain ⟨l,prior⟩ := agree _ _ _ _ _ _ m n e (q.2 y)
  refine ⟨inner.injective l,?_⟩
  intro a ax
  have lt := inner.point_lt.mpr ax
  obtain ⟨b,ab,v⟩ := q.pair (prior _ lt _ (p.2 a))
  rw [ab,l] at lt
  exact ⟨b,inner.point_lt.mp lt,inner.injective ab,inner.point_inj v⟩

theorem prefix_label_family (h : RegularInL α) (t : SuccessorInL α θ) :
    ∃ R, LabelFamily α θ R ∧ CommonPrefixes α θ R ∧ BoundedDomains α θ R := by
  let f := fun _ : FreeVarId => inner.val α
  let ρ : Env L 0 := ⟨Fin.elim0,f⟩
  have rows := (prefixCharts_sat_l (pairs innerZF) innerZF.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (prefixCharts_models zfl) f)
  obtain ⟨R,r,a,b⟩ := rows _ _ _ inner.omega (inner.into h.1) h.2 ((successor_iff _ _).mpr t)
  exact ⟨R,r,(LabelFamily.prefix_iff r).mpr a,(LabelFamily.bounded_iff r).mpr b⟩

theorem LabelFamily.at_endpoint (r : LabelFamily α θ R) (β : θ.ToType) :
    ∃ C : Set α.ToType, (∀ i, ∃ j ∈ C, i < j) ∧ PcfProject.StrictLimitPoints C ⊆ C ∧
      ∀ i ∈ C, ∃ δ < α, ∃ f : δ.ToType ↪o θ.ToType,
        IsGreatest (Set.range f) β ∧ ∃ F, Rd_entry_d (inner.point i) F R ∧
          inner.Represents F f ∧ F.val = injection f.toEmbedding := by
  obtain ⟨A,c,d⟩ := r.1 _ (inner.point_mem β)
  obtain ⟨_,cof,cl⟩ := Square.club_iff.mpr c
  refine ⟨inner.row α A,?_,?_,?_⟩
  · intro i
    obtain ⟨_,m,a,l⟩ := cof _ (inner.point_mem i)
    obtain ⟨j,rfl⟩ := inner.points m
    exact ⟨j,a,inner.point_lt.mp l⟩
  · intro i m
    obtain ⟨n,u⟩ := inner.limit_iff.mp m
    exact cl _ (inner.point_mem i) n u
  intro i m
  obtain ⟨G,e,a⟩ := d (inner.point i) m
  obtain ⟨δ,l,f,p,b⟩ := r.read e
  exact ⟨δ,l,f,(p.greatest_iff _).mpr a,G,e,p,b⟩

theorem LabelFamily.captures (r : LabelFamily α θ R) {a b : θ.ToType} (ab : a < b) :
    ∃ i : α.ToType, ∀ j > i, ∀ F, Rd_entry_d (inner.point j) F R →
      ∀ {δ : Ordinal.{u}} (f : δ.ToType ↪o θ.ToType), inner.Represents F f →
        IsGreatest (Set.range f) b → a ∈ Set.range f := by
  obtain ⟨_,m,d⟩ := r.2.1 _ (inner.point_mem b) _ (inner.point_lt.mpr ab)
  obtain ⟨i,rfl⟩ := inner.points m
  exact ⟨i,fun _ l _ n _ _ p g =>
    (p.range_iff _).mpr (d _ _ (inner.point_lt.mpr l) n ((p.greatest_iff _).mp g))⟩

theorem native_of_pair_maps (h : RegularInL α) (t : SuccessorInL α θ)
    (r : LabelFamily α θ R) {D Q : L.{u}.Domain} (b : NativeLower inner α D)
    (keep : Retains_d (inner.val α) (inner.val θ) R Q)
    (p : PairMaps_d (inner.val α) (inner.val θ) D Q) :
    NativeMorass inner α θ := by
  obtain ⟨d,w⟩ := lower_iff.mp b
  obtain ⟨B,_,_,a⟩ := OrdinalFamily_d.extend r h.base ((successor_iff _ _).mpr t) d w keep p
  exact native_iff_realized.mpr ((morass_iff h t).mpr ⟨B,a⟩)

end Universe
end InfinitaryCombinatorics.Constructible
