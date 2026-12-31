import Formalizations.CHBracket.ObjectStatement
import Formalizations.CHBracket.World

/-!
# The internal set of unordered pairs

An edge is a subset with precisely two distinct members. The object
language describes the whole domain by a biconditional. Existence of
that domain follows by separation from the power set.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Unordered
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Pair_d / pair_m (u x y) in M using I :=
  ⟪∀ z, z ∈ u ↔ Formula.satisfies_extensionalEq_iff_eq(z,x) ∨
    Formula.satisfies_extensionalEq_iff_eq(z,y)⟫

set_predicate InPairs_d / inPairs_m (u c) in M using I :=
  ⟪∃ x ∈ c, ∃ y ∈ c, ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧ pair_sat_l(u,x,y)⟫

set_predicate Space_d / space_m (E c) in M using I :=
  ⟪∀ u, u ∈ E ↔ inPairs_sat_l(u,c)⟫

variable {u v x y a b E c A : M.Domain}

theorem swap (p : Pair_d u x y) : Pair_d u y x := fun _ => (p _).trans or_comm

theorem sub_iff (p : Pair_d u x y) : M.MemberSubset u A ↔ M.mem x A ∧ M.mem y A := by
  refine ⟨fun s => ⟨s x ((p x).mpr (.inl rfl)),s y ((p y).mpr (.inr rfl))⟩,?_⟩
  rintro ⟨hx,hy⟩ z hz
  rcases (p _).mp hz with rfl|rfl
  · exact hx
  exact hy

theorem sides (p : Pair_d u x y) (q : Pair_d u a b) (ne : x ≠ y) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hx := (q x).mp ((p x).mpr (.inl rfl))
  have hy := (q y).mp ((p y).mpr (.inr rfl))
  rcases hx with l|l <;> rcases hy with r|r
  · exact (ne (l.trans r.symm)).elim
  · exact .inl ⟨l,r⟩
  · exact .inr ⟨l,r⟩
  exact (ne (l.trans r.symm)).elim

theorem space (zf : M.Models ZF) (c : M.Domain) : ∃ E, Space_d E c := by
  have hExt := zf.1
  obtain ⟨P,pow⟩ := ZF.exists_powerSet zf c
  obtainₛ E, hE := ⟪u ∈ P | inPairs_sat_l(u,c)⟫
  refine ⟨E,fun u => (hE u).trans ⟨And.right,fun t => ⟨?_,t⟩⟩⟩
  obtain ⟨x,hx,y,hy,_,p⟩ := t
  exact (pow _).mpr ((sub_iff p).mpr ⟨hx,hy⟩)

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
