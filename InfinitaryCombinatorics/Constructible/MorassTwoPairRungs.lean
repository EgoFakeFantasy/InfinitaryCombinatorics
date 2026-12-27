import InfinitaryCombinatorics.Constructible.MorassTwoNativeRail

/-! # The first occurrence of each terminal map on native indices

A terminal arrow occurs on an entire final segment, with a unique
representative at each of its sites. The history is a single entry
of the internal table shared by all terminal arrows.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
open InfinitaryCombinatorics.Jensen.Thinning

namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ τ δ β ν α κ θ γ ξ η μ : Ordinal.{u}}
variable {D U i j k x y z w f g p q t s m n e d a b r u' v' l : M.Domain}

variable {P R : M.Domain}

def HorizontalLimit (E : Ordinals.{u,v} M) (κ : Ordinal.{u}) (D U P k y w R : M.Domain) : Prop :=
  (∀ r, Leg_d D y w r ↔ ∃ Q, Rd_entry_d r Q R ∧ ∃ h : κ.ToType,
    (∀ j : κ.ToType, h ≤ j ↔ ∃ e, Rd_entry_d (E.point j) e Q) ∧
    ∀ j : κ.ToType, ∀ D' U' i x f z p e, PairAt_d P (E.point j) D' U' i x f z p →
      (Rd_entry_d (E.point j) e Q ↔ Rung_d D U i x z e k y w r)) ∧
  ∀ j : κ.ToType, ∀ D' U' i x f z p e, PairAt_d P (E.point j) D' U' i x f z p →
    Leg_d D x z e → ∃! r, Rung_d D U i x z e k y w r

theorem reads_horizontal_limit {Γ N H : M.Domain}
    (ctx : UpperDiagram E.zf D N U H) (kh : M.mem k H)
    (seq : M.IsSequenceOfLength (pairs E.zf) P Γ)
    (book : RungBook_d D U P (E.val κ) k y w R) :
    E.HorizontalLimit κ D U P k y w R := by
  have read {r Q} (rq : Rd_entry_d r Q R) {j : κ.ToType}
      {D' U' i x f z p e} (site : PairAt_d P (E.point j) D' U' i x f z p) :
      Rd_entry_d (E.point j) e Q ↔ Rung_d D U i x z e k y w r := by
    obtain ⟨_,_,hist⟩ := (book.2.1 _ _).mp rq
    rw [hist.2.2.1 _ _]
    constructor
    · rintro ⟨_,_,_,_,_,_,_,_,v,u⟩
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := site.eq v seq
      exact u
    exact fun a => ⟨E.point_mem j,_,_,_,_,_,_,_,site,a⟩
  constructor
  · intro r
    constructor
    · intro leg
      obtain ⟨_,_,fn,dom⟩ := book.1
      obtain ⟨Q,_,rq⟩ := fn.2.1 _ ((dom _).mpr leg)
      obtain ⟨_,_,hist⟩ := (book.2.1 _ _).mp rq
      obtain ⟨h,rfl⟩ := E.points hist.1
      refine ⟨Q,rq,h,?_,fun _ _ _ _ _ _ _ _ _ => read rq⟩
      intro j
      rw [hist.index]
      constructor
      · intro hj
        refine ⟨E.point_mem j,?_⟩
        rcases lt_or_eq_of_le hj with l|rfl
        · exact .inr (E.point_lt.mpr l)
        exact .inl rfl
      rintro ⟨_,eq|lt⟩
      · exact le_of_eq (E.point_inj eq)
      exact le_of_lt (E.point_lt.mp lt)
    rintro ⟨_,rq,_⟩
    exact ((book.2.1 _ _).mp rq).1
  intro j D' U' i x f z p e site leg
  obtain ⟨r,_,rq,he⟩ := book.2.2.2 _ (E.point_mem j) _ _ _ _ _ _ _ _ site leg
  have u := (read rq site).mp he
  exact ⟨r,u,fun _ v => v.unique ctx kh u⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
