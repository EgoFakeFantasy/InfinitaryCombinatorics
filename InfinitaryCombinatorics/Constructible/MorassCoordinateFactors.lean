import InfinitaryCombinatorics.Constructible.MorassInitialFactors

/-! # Agreement of comparison maps with different target charts

The source of a factor may be any initial segment. Positions from
different ordinal types are compared by their ordinal indices. Both
comparison graphs and both terminal charts have codes in L.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square

universe u
namespace Universe
variable {α θ δ ε : Ordinal.{u}} {R : L.{u}.Domain}

/-- A restriction of an earlier chart read through a later one. -/
def ChartFactor (θ : Ordinal.{u}) (R : L.{u}.Domain) (i j : α.ToType)
    (f : δ.ToType ↪o ε.ToType) : Prop :=
  δ < α ∧ ε < α ∧ ∃ F H K, Rd_entry_d (inner.point i) F R ∧
    Rd_entry_d (inner.point j) H R ∧ inner.Represents K f ∧
    ∃ h : ε.ToType ↪o θ.ToType, inner.Represents H h ∧
      ∀ x, Rd_entry_d (inner.point x) (inner.point (h (f x))) F

private theorem factor_product {F H K : L.{u}.Domain} {f : δ.ToType ↪o ε.ToType}
    {h : ε.ToType ↪o θ.ToType} (p : inner.Represents K f) (q : inner.Represents H h) :
    Product_d K H F ↔ ∀ x, Rd_entry_d (inner.point x) (inner.point (h (f x))) F := by
  constructor
  · exact fun c x => c _ _ _ (p.2 x) (q.2 (f x))
  intro m a b t e d
  obtain ⟨x,rfl,rfl⟩ := p.pair e
  rw [q.arrow.eq d (q.2 (f x))]
  exact m x

abbrev indexOfPoint {ν : Ordinal.{u}} (x : ν.ToType) :=
  typein (α := ν.ToType) (· < ·) x

def CoordinateFactors (α θ : Ordinal.{u}) (R : L.{u}.Domain) : Prop :=
  ∀ i j : α.ToType, ∀ {δ ε δ' ε' : Ordinal.{u}}
    (f : δ.ToType ↪o ε.ToType) (g : δ'.ToType ↪o ε'.ToType),
    ChartFactor θ R i j f → ChartFactor θ R i j g → ∀ x y,
    indexOfPoint (f x) = indexOfPoint (g y) →
      indexOfPoint x = indexOfPoint y ∧
      ∀ a < x, ∃ b < y, indexOfPoint a = indexOfPoint b ∧
        indexOfPoint (f a) = indexOfPoint (g b)

theorem LabelFamily.coordinate_iff (r : LabelFamily α θ R) :
    CoordinateFactors α θ R ↔ CoordinateAgreement_d (inner.val α) (inner.val θ) R := by
  constructor
  · intro rows i j F G H T u v b w k l x y z m n p q uk vk bk wk h t a c e d xz yz
    obtain ⟨i,rfl⟩ := inner.points (r.2.2 _ _ m).1
    obtain ⟨j,rfl⟩ := inner.points (r.2.2 _ _ p).1
    obtain ⟨δ,da,rfl⟩ := (inner.members _ _).mp uk
    obtain ⟨ε,ea,rfl⟩ := (inner.members _ _).mp bk
    obtain ⟨δ',da',rfl⟩ := (inner.members _ _).mp vk
    obtain ⟨ε',ea',rfl⟩ := (inner.members _ _).mp wk
    obtain ⟨f,s⟩ := Ordinals.represents_iff.mpr a
    obtain ⟨g,s'⟩ := Ordinals.represents_iff.mpr c
    obtain ⟨h',v⟩ := Ordinals.represents_iff.mpr h
    obtain ⟨t',v'⟩ := Ordinals.represents_iff.mpr t
    obtain ⟨x,rfl,rfl⟩ := s.pair xz
    obtain ⟨y,rfl,eq⟩ := s'.pair yz
    obtain ⟨l,prior⟩ := rows i j f g
      ⟨da,ea,F,H,k,m,p,s,h',v,(factor_product s v).mp e⟩
      ⟨da',ea',G,T,_,n,q,s',t',v',(factor_product s' v').mp d⟩
      x y (inner.injective eq)
    refine ⟨congrArg inner.val l,?_⟩
    intro u ux w uw
    obtain ⟨a,ax,rfl⟩ := inner.below ux
    obtain ⟨b,_,ab,ab'⟩ := prior a ax
    have pos : inner.point a = inner.point b := congrArg inner.val ab
    have val : inner.point (f a) = inner.point (g b) := congrArg inner.val ab'
    rw [s.arrow.eq uw (s.2 a),pos,val]
    exact s'.2 b
  rintro agree i j δ ε δ' ε' f g
    ⟨da,ea,F,H,k,m,p,s,h,v,e⟩ ⟨da',ea',G,T,l,n,q,s',t,v',d⟩ x y eq
  have same : inner.point (f x) = inner.point (g y) := congrArg inner.val eq
  have xz := s.2 x
  rw [same] at xz
  obtain ⟨l,prior⟩ := agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m n p q
    (inner.into da) (inner.into da') (inner.into ea) (inner.into ea') v.arrow v'.arrow
    s.arrow s'.arrow ((factor_product s v).mpr e) ((factor_product s' v').mpr d) xz (s'.2 y)
  refine ⟨inner.injective l,?_⟩
  intro a ax
  have lt := inner.point_lt.mpr ax
  obtain ⟨b,ab,fg⟩ := s'.pair (prior _ lt _ (s.2 a))
  rw [ab,l] at lt
  exact ⟨b,inner.point_lt.mp lt,inner.injective ab,inner.injective fg⟩

theorem coordinate_label_family (h : RegularInL α) (t : SuccessorInL α θ) :
    ∃ R, LabelFamily α θ R ∧ CommonPrefixes α θ R ∧ BoundedDomains α θ R ∧
      InitialFactors α θ R ∧ CoordinateFactors α θ R := by
  let f := fun _ : FreeVarId => inner.val α
  let ρ : Env L 0 := ⟨Fin.elim0,f⟩
  have rows := (canonicalCharts_sat_l (pairs innerZF) innerZF.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (canonicalCharts_models zfl) f)
  obtain ⟨R,r,a,_,e,c,_,b⟩ := rows _ _ _ inner.omega (inner.into h.1) h.2
    ((successor_iff _ _).mpr t)
  exact ⟨R,r,(LabelFamily.prefix_iff r).mpr a,(LabelFamily.bounded_iff r).mpr b,
    (LabelFamily.initial_iff r).mpr c,(LabelFamily.coordinate_iff r).mpr e⟩

end Universe
end InfinitaryCombinatorics.Constructible
