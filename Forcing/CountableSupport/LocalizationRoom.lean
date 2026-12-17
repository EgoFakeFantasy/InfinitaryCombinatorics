import SlotOrders
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace

/-! Two families with two reservations per promise fit in a single
slot of the common stem length. After filling new slots we can again
reserve two places per promise by going to a larger finite length. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Stem
variable {ω n F G H : M.Domain}

/-- Tag members of the larger family by zero and the remaining ones
by one, using the injection into the larger family. -/
theoremₛ tagged_bound (room : Room_d pairs n F) (le : M.CardinalLessOrEqual pairs G F)
    (un : M.IsUnionOfTwo H F G) : M.CardinalLessOrEqual pairs H n := by
  obtain_dep ⟨j, hj⟩ := le
  rcases room with empty | ⟨o,i,B,D,eo,si,sB,prod,k,hk⟩
  · apply ZF.exists_inclusionInjection zf pairs
    intro x hx
    rcases (un x).mp hx with h | h
    · exact (empty x h).elim
    obtain_dep ⟨y,hy,_⟩ := hj.1.2.2 x h
    exact (empty y hy).elim
  have oi : o ≠ i := fun eq => eo o (eq.symm ▸ si.predecessor_mem)
  obtainₛ f, fn, read := ⟪x ∈ H ↦ p ∈ D |
    (x ∈ F ∧ kpair_sat_l(p,o,x)) ∨
    (x ∉ F ∧ ∃ y, entry_sat_l(x,y,j) ∧ kpair_sat_l(p,i,y))⟫ using pairs
  case total =>
    intro x hx
    by_cases h : M.mem x F
    · obtain_dep ⟨p,hp⟩ := (pairs).total o x
      exact ⟨p,Or.inl ⟨h,hp⟩⟩
    obtain_dep ⟨y,_,xy⟩ := hj.1.2.2 x (((un x).mp hx).resolve_left h)
    obtain_dep ⟨p,hp⟩ := (pairs).total i y
    exact ⟨p,Or.inr ⟨h,y,xy,hp⟩⟩
  case unique =>
    rintro x _ p q (⟨a,b⟩ | ⟨a,y,u,b⟩) (⟨c,d⟩ | ⟨c,z,v,d⟩)
    · exact kpair_unique_l M Z.1 b d
    · exact (c a).elim
    · exact (a c).elim
    have eq := hj.1.1.2 x y z u v
    subst z
    exact kpair_unique_l M Z.1 b d
  case bound =>
    rintro x p _ (⟨h,hp⟩ | ⟨_,y,xy,hp⟩)
    · exact (prod p).mpr ⟨o,(sB o).mpr (Or.inl si.predecessor_mem),x,h,hp⟩
    exact (prod p).mpr ⟨i,sB.predecessor_mem,y,hj.1.output_mem_of_pairMember xy,hp⟩
  refine ZF.exists_compositionInjection zf pairs (first := f) ⟨fn,?_⟩ hk
  intro x y p a b
  rcases (read x p).mp a with ⟨_,⟨_,u⟩ | ⟨_,s,xs,u⟩⟩ <;>
    rcases (read y p).mp b with ⟨_,⟨_,v⟩ | ⟨_,t,yt,v⟩⟩
  · exact (kpair_injective_l M u v).2
  · exact (oi (kpair_injective_l M u v).1).elim
  · exact (oi (kpair_injective_l M v u).1).elim
  exact hj.2 x y s xs ((kpair_injective_l M v u).2 ▸ yt)

theoremₛ room_union (hw : M.IsOmega ω) (hf : Finite_d pairs ω F) (hg : Finite_d pairs ω G)
    (a : Room_d pairs n F) (b : Room_d pairs n G) (un : M.IsUnionOfTwo H F G) :
    M.CardinalLessOrEqual pairs H n := by
  rcases ZF.bounded_compare_l pairs zf (hw.isOrdinal kp)
      (ZF.finite_countable_l pairs zf hw hf) (ZF.finite_countable_l pairs zf hw hg) with le | le
  · exact tagged_bound Z b le (fun x => (un x).trans or_comm)
  exact tagged_bound Z a le un

theoremₛ enlarge (hw : M.IsOmega ω) (hn : M.mem n ω) (small : Finite_d pairs ω H) :
    ∃ m, M.mem m ω ∧ M.MemberSubset n m ∧ Room_d pairs m H := by
  obtain_dep ⟨o,eo,ho⟩ := hw.1.1
  obtain_dep ⟨i,si,hi⟩ := hw.1.2 o ho
  obtain_dep ⟨B,sb,hb⟩ := hw.1.2 i hi
  obtainₛ D, prod := ⟪B × H⟫ using pairs
  have fin : Finite_d pairs ω B := ⟨B,hb,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
  obtain_dep ⟨k,hk,f,hf⟩ := ZF.finite_product_l pairs zf hw fin small prod
  have aux (m) (hm : M.mem m ω) (nm : M.MemberSubset n m) (km : M.MemberSubset k m) :
      M.mem m ω ∧ M.MemberSubset n m ∧ Room_d pairs m H := by
    obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs km
    exact ⟨hm,nm,Or.inr ⟨o,i,B,D,eo,si,sb,prod,ZF.exists_compositionInjection zf pairs hf hj⟩⟩
  have ord := hw.isOrdinal kp
  rcases KP.ordinal_trichotomy_l kp (ord.mem hn) (ord.mem hk) with eq | lt | gt
  · subst k
    exact ⟨n,aux n hn (fun _ h => h) (fun _ h => h)⟩
  · exact ⟨k,aux k hk ((ord.mem hk).transitive.memberSubset lt) (fun _ h => h)⟩
  exact ⟨n,aux n hn (fun _ h => h) ((ord.mem hn).transitive.memberSubset gt)⟩

end Stem
end InfinitaryCombinatorics.CountableSupport
