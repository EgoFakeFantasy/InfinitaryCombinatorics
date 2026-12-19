import InfinitaryCombinatorics.Constructible.MorassLower
import MorassOrdinalExtension

/-! # Increasing ordinal charts with a single internal graph

The domain of a chart is its actual ordinal width. The representation
uses every point of that domain and fixes the entire function graph.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square

universe u v

namespace Ordinals
variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {α β θ : Ordinal.{u}}
variable {F G H : M.Domain}

def Represents (E : Ordinals.{u,v} M) (F : M.Domain) (f : α.ToType ↪o β.ToType) : Prop :=
  Fn0_d (E.val α) (E.val β) F ∧ ∀ x, Rd_entry_d (E.point x) (E.point (f x)) F

variable {f : α.ToType ↪o β.ToType} {g : β.ToType ↪o θ.ToType} {h : α.ToType ↪o θ.ToType}

theorem Represents.pair (p : E.Represents F f) {a b : M.Domain}
    (m : Rd_entry_d a b F) : ∃ x, a = E.point x ∧ b = E.point (f x) := by
  obtain ⟨x,rfl⟩ := E.points (p.1.bound_l m).1
  exact ⟨x,rfl,Transitions.value_unique p.1 m (p.2 x)⟩

theorem Represents.arrow (p : E.Represents F f) : Arrow_d (E.val α) (E.val β) F := by
  refine ⟨p.1,?_⟩
  intro a b x y m n
  obtain ⟨i,rfl,rfl⟩ := p.pair m
  obtain ⟨j,rfl,rfl⟩ := p.pair n
  exact E.point_lt.trans (f.lt_iff_lt.symm.trans E.point_lt.symm)

theorem represents_iff :
    (∃ f : α.ToType ↪o β.ToType, E.Represents F f) ↔ Arrow_d (E.val α) (E.val β) F := by
  refine ⟨fun ⟨_,p⟩ => p.arrow,?_⟩
  intro a
  have get (x : α.ToType) : ∃ y : β.ToType, Rd_entry_d (E.point x) (E.point y) F := by
    obtain ⟨_,m,e⟩ := a.fn.2.1 _ (E.point_mem x)
    obtain ⟨y,rfl⟩ := E.points m
    exact ⟨y,e⟩
  choose k r using get
  have mono : StrictMono k := fun i j l =>
    E.point_lt.mp ((a.strict (r i) (r j)).mp (E.point_lt.mpr l))
  exact ⟨OrderEmbedding.ofStrictMono k mono,a.fn,r⟩

theorem Represents.range_iff (p : E.Represents F f) (b : β.ToType) :
    b ∈ Set.range f ↔ ∃ x, Rd_entry_d x (E.point b) F := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,p.2 x⟩
  rintro ⟨_,m⟩
  obtain ⟨x,_,e⟩ := p.pair m
  exact ⟨x,E.point_inj e.symm⟩

theorem Represents.greatest_iff (p : E.Represents F f) (b : β.ToType) :
    IsGreatest (Set.range f) b ↔ EndsAt_d F (E.point b) := by
  refine and_congr (p.range_iff b) ⟨?_,?_⟩
  · intro ub x t m
    obtain ⟨i,_,rfl⟩ := p.pair m
    rcases (ub (show f i ∈ Set.range f from ⟨i,rfl⟩)).eq_or_lt with e|l
    · exact .inl (congrArg E.point e)
    exact .inr (E.point_lt.mpr l)
  rintro d _ ⟨i,rfl⟩
  rcases d _ _ (p.2 i) with eq|l
  · exact (E.point_inj eq).le
  exact (E.point_lt.mp l).le

theorem Represents.product_iff (p : E.Represents F f) (q : E.Represents G g)
    (r : E.Represents H h) : Product_d F G H ↔ ∀ x, g (f x) = h x := by
  constructor
  · exact fun d x => E.point_inj (r.arrow.eq (d _ _ _ (p.2 x) (q.2 _)) (r.2 x))
  intro eq a b c m n
  obtain ⟨x,rfl,rfl⟩ := p.pair m
  rw [q.arrow.eq n (q.2 _),eq]
  exact r.2 x

end Ordinals
end InfinitaryCombinatorics.Constructible
