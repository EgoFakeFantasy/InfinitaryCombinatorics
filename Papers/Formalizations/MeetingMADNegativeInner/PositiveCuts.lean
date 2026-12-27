import Formalizations.MeetingMADNegativeInner.PositiveSupport
import CountableTower

/-! Native ideal closure and positive thinning of a subset decision. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {w A X Y V : M.Domain}

theoremₛ ideal_small_of_tail (hw : M.IsOmega w) (sx : M.MemberSubset X w)
    (tail : TailSub_d M w X Y) (h : Mad.IdealSmall_d pairs w A Y) :
    Mad.IdealSmall_d pairs w A X := by
  obtain_dep ⟨_,L,la,fin,t,ht,cover⟩ := h
  obtain_dep ⟨s,hs,fit⟩ := tail
  obtain_dep ⟨b,hb,sb,tb⟩ := above_two Z hw hs ht
  refine ⟨sx,L,la,fin,b,hb,fun x hx bx => ?_⟩
  have tr := ((hw.isOrdinal kp).mem (sx x hx)).transitive b bx
  exact cover x (fit x hx (tr s sb)) (tr t tb)

theoremₛ ideal_small_union (hw : M.IsOmega w)
    (hX : Mad.IdealSmall_d pairs w A X) (hY : Mad.IdealSmall_d pairs w A Y)
    (union : ∀ x, M.mem x V ↔ M.mem x X ∨ M.mem x Y) :
    Mad.IdealSmall_d pairs w A V := by
  obtain_dep ⟨sx,L,la,fl,t,ht,coverX⟩ := hX
  obtain_dep ⟨sy,K,ka,fk,s,hs,coverY⟩ := hY
  obtain_dep ⟨J,join⟩ := KP.exists_unionOfTwo kp L K
  obtain_dep ⟨b,hb,tb,sb⟩ := above_two Z hw ht hs
  have sub : M.MemberSubset V w := fun x hx => ((union x).mp hx).elim (sx x) (sy x)
  refine ⟨sub,J,fun a ha => ((join a).mp ha).elim (la a) (ka a),
    ZF.finite_union_l pairs zf hw fl fk join,b,hb,fun x hx bx => ?_⟩
  have tr := ((hw.isOrdinal kp).mem (sub x hx)).transitive b bx
  rcases (union x).mp hx with xx | xy
  · obtain_dep ⟨a,ha,xa⟩ := coverX x xx (tr t tb)
    exact ⟨a,(join a).mpr (Or.inl ha),xa⟩
  obtain_dep ⟨a,ha,xa⟩ := coverY x xy (tr s sb)
  exact ⟨a,(join a).mpr (Or.inr ha),xa⟩

/-- Either half of a literal partition of a positive real can be
retained, and one of them is necessarily positive. -/
theoremₛ positive_partition (hw : M.IsOmega w)
    (pos : Positive_d pairs w A V)
    (sx : M.MemberSubset X V) (sy : M.MemberSubset Y V)
    (union : ∀ x, M.mem x V ↔ M.mem x X ∨ M.mem x Y) :
    Positive_d pairs w A X ∨ Positive_d pairs w A Y := by
  have sxw := fun x hx => pos.1 x (sx x hx)
  have syw := fun x hy => pos.1 x (sy x hy)
  by_cases h : Mad.IdealSmall_d pairs w A X
  · exact Or.inr ⟨syw,fun hy => pos.2 (ideal_small_union Z hw h hy union)⟩
  exact Or.inl ⟨sxw,h⟩

theoremₛ positive_modfinite (hw : M.IsOmega w)
    (pos : Positive_d pairs w A X) (sy : M.MemberSubset Y w)
    (tail : TailSub_d M w X Y) :
    Positive_d pairs w A Y := ⟨sy,fun hy => pos.2 (ideal_small_of_tail Z hw pos.1 tail hy)⟩

/-- Every native positive real is unbounded in the model's own omega. -/
theoremₛ positive_infinite (hw : M.IsOmega w) (pos : Positive_d pairs w A X) :
    InfiniteReal_d M w X := by
  refine ⟨pos.1,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  exact pos.2 ⟨pos.1,o,fun a ha => (empty a ha).elim,
    ZF.finite_empty_l pairs zf hw empty,i,hi,fun m hm im => (no ⟨m,hm,im⟩).elim⟩

#print axioms positive_partition
#print axioms positive_modfinite
end Formalizations.MeetingMADNegativeInner
