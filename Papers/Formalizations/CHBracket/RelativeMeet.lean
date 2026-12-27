import Formalizations.CHBracket.RelativeSource

/-!
# External completeness for sequences in the ambient model

The input sequence need not be postulated to be an element of the source.
Its entries belong to the source and its length is below the critical
point, so source closure applies.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

theorem sequence {a b f : S.Domain} (h : Fn0_d a b f) :
    Sequence_d S a f ∧ Into_d S a f b := by
  refine ⟨⟨?_,?_⟩,fun _ _ _ e => (h.bound_l (link.mp e)).2⟩
  · intro t m
    obtain ⟨x,k,y,_,p⟩ := h.1 _ m
    exact ⟨_,k,_,p⟩
  intro x hx
  obtain ⟨y,k,t⟩ := h.2.1 _ hx
  exact ⟨_,link.mpr t,fun _ r => h.2.2 _ hx _ k _ (h.bound_l (link.mp r)).2 t (link.mp r)⟩

namespace Frame
variable (W : Frame (S := S) κ)

theorem down {a b} (m : S.mem a W.U) (t : S.mem b a) : S.mem b W.U := W.tr _ m _ t
theorem small {a} (h : S.mem a κ) : S.mem a W.U := W.down W.mem h

end Frame

namespace Source
variable (W : Source (S := S) κ)

theorem closed {a b f} (m : S.mem a κ) (h : Fn0_d a b f) (s : S.MemberSubset b W.U) :
    S.mem f W.U :=
  W.short _ m _ (sequence h).1 (fun x hx y u => s y ((sequence h).2 x hx y u))

theorem meet {a f} (m : S.mem a κ) (h : Fn0_d a W.D f) :
    ∃ C, S.mem C W.D ∧ ∀ x, S.mem x C ↔ S.mem x κ ∧
      ∀ i, S.mem i a → ∀ A, Rd_entry_d i A f → S.mem x A := by
  have k := W.closed m h (fun _ t => (W.internal _ t).1)
  obtain ⟨C,t,q⟩ := W.complete _ m _ k (sequence h).1 (sequence h).2
  exact ⟨C,t,fun x => (q x).trans (and_congr_right fun _ =>
    forall_congr' fun _ => imp_congr_right fun _ =>
      forall_congr' fun _ => imp_congr link Iff.rfl)⟩

end Source

namespace Frame
variable (W : Frame (S := S) κ)

theorem positive {A} (t : S.mem A W.D) : ∃ x, S.mem x A :=
  (W.ultrafilter.2.1 _ t).imp fun _ p => p.1

theorem intersect {A B} (a : S.mem A W.D) (b : S.mem B W.D) :
    ∃ C, S.mem C W.D ∧ ∀ x, S.mem x C ↔ S.mem x A ∧ S.mem x B :=
  W.ultrafilter.2.2.2.1 _ a _ b

theorem decides {A} (a : S.mem A W.U) (b : S.MemberSubset A κ) :
    S.mem A W.D ∨ ∃ B, S.mem B W.D ∧ ∀ x, S.mem x B ↔ S.mem x κ ∧ ¬ S.mem x A :=
  W.ultrafilter.2.2.2.2.1 _ a b

theorem omit_point {i} (m : S.mem i κ) :
    ∃ A, S.mem A W.D ∧ ∀ x, S.mem x A ↔ S.mem x κ ∧ x ≠ i := by
  let a : W.X.Domain := ⟨_,W.small m⟩
  obtain ⟨s,r⟩ := KP.exists_pair W.base a a
  have t (x : S.Domain) : S.mem x s.val ↔ x = i := by
    constructor
    · intro b
      have c := ((r ⟨_,W.down s.property b⟩).mp b).elim id id
      exact congrArg Subtype.val c
    rintro rfl
    exact (r a).mpr (.inl rfl)
  rcases W.decides s.property (fun x b => (t x).mp b ▸ m) with p|⟨A,u,q⟩
  · exact False.elim (W.ultrafilter.2.2.2.2.2 i m _ p t)
  exact ⟨A,u,fun x => (q x).trans (and_congr Iff.rfl (not_congr (t x)))⟩

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
