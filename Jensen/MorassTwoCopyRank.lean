import MorassTwoSlotOrder

/-! # From pairs of ordinals to an actual row

Rank the generated pairs once. Later arguments read the same
enumeration through its graph, including the labels at the first
translated level. The size estimate only uses a product of small sets.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate AtSlot_d / morassTwoAtSlot_m (R c y x) in M :=
  ⟪∃ p, kpair_sat_l(p,c,y) ∧ rd_entry0_sat_l(p,x,R)⟫

set_predicate CopyRank_d / morassTwoCopyRank_m (D i t V j R w) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(w) ∧
    (∀ c y x, AtSlot_d(R,c,y,x) → CopyPoint_d(D,i,t,V,j,c,y) ∧ x ∈ w) ∧
    (∀ c y, CopyPoint_d(D,i,t,V,j,c,y) → ∃ x, AtSlot_d(R,c,y,x)) ∧
    (∀ x ∈ w, ∃ c y, AtSlot_d(R,c,y,x)) ∧
    ∀ c y d z x u, AtSlot_d(R,c,y,x) → AtSlot_d(R,d,z,u) →
      (SlotLt_d(c,y,d,z) ↔ x ∈ u)⟫

namespace CopyRank_d
variable (rank : CopyRank_d D i t V j R w)
include rank

theoremₛ read (p : AtSlot_d R c y x) : CopyPoint_d D i t V j c y := (rank.2.1 _ _ _ p).1

theoremₛ mem (p : AtSlot_d R c y x) : M.mem x w := (rank.2.1 _ _ _ p).2

theoremₛ get (p : CopyPoint_d D i t V j c y) : ∃ x, AtSlot_d R c y x := rank.2.2.1 _ _ p

theoremₛ from_rank (m : M.mem x w) : ∃ c y, AtSlot_d R c y x := rank.2.2.2.1 _ m

theoremₛ lt (p : AtSlot_d R c y x) (q : AtSlot_d R d z u) :
    SlotLt_d c y d z ↔ M.mem x u := rank.2.2.2.2 _ _ _ _ _ _ p q

theoremₛ unique (Z : M.Models ZF) (p : AtSlot_d R c y x) (q : AtSlot_d R c y u) :
    x = u := by
  rcases rank.1.compare_eq_l Z.1 (rank.mem p) (rank.mem q) with e|l|l
  · exact e
  · exact (SlotLt_d.irr Z _ _ ((rank.lt p q).mpr l)).elim
  exact (SlotLt_d.irr Z _ _ ((rank.lt q p).mpr l)).elim

end CopyRank_d

namespace Insertion
variable (ins : Insertion Z D H i a t V)
include ins

theoremₛ slot_compare (jh : M.mem j H) (p : CopyPoint_d D i t V j c y)
    (q : CopyPoint_d D i t V j d z) :
    (c = d ∧ y = z) ∨ SlotLt_d c y d z ∨ SlotLt_d d z c y := by
  obtain ⟨_,_,cj⟩ := ins.cell jh
  have o := (ins.row jh cj).1
  exact SlotLt_d.compare Z ((ins.bound jh cj p).ord o) ((ins.bound jh cj q).ord o)
    (ins.final_ord.mem p.1) (ins.final_ord.mem q.1)

theoremₛ slot_unique (jh : M.mem j H) (rank : CopyRank_d D i t V j R w)
    (p : AtSlot_d R c y x) (q : AtSlot_d R d z x) : c = d ∧ y = z := by
  rcases ins.slot_compare jh (rank.read p) (rank.read q) with h|l|l
  · exact h
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) x ((rank.lt p q).mp l)).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) x ((rank.lt q p).mp l)).elim

theoremₛ enumerate (base : Base Z ω κ) (jh : M.mem j H) (cj : Cell_d D j u A)
    (uk : M.mem u κ) (vk : M.mem V κ) :
    ∃ R w, CopyRank_d D i t V j R w ∧ M.mem w κ := by
  let I := pairs Z
  have ou := (ins.row jh cj).1
  obtain ⟨s,os,step⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ou
  have sk : M.mem s κ := by
    obtain ⟨b,bk,ub⟩ := base.lim.2.2 _ uk
    have sub : M.MemberSubset s b := fun _ m => ((Le_d.pred Z step).mp m).inside (base.ord.mem bk) ub
    exact (Le_d.of_sub Z os (base.ord.mem bk) sub).inside base.ord bk
  obtainₛ X, cart := ⟪s × V⟫ using I
  obtainₛ P, read := ⟪p ∈ X | ∃ c y, kpair_sat_l(p,c,y) ∧ CopyPoint_d(D,i,t,V,j,c,y)⟫
  have sub : M.MemberSubset P X := fun _ p => ((read _).mp p).1
  obtain ⟨W,o,test⟩ := slot_order Z os ins.final_ord cart sub
  obtain ⟨w,R,ow,bij,ord⟩ := o.rank Z
  have fn := bij.1.1
  refine ⟨R,w,⟨ow,?_,?_,?_,?_⟩,?_⟩
  · rintro c y x ⟨p,pc,px⟩
    obtain ⟨_,_,_,e,h⟩ := (read p).mp (fn.input_mem_of_pairMember px)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pc e
    exact ⟨h,fn.output_mem_of_pairMember px⟩
  · intro c y h
    obtain ⟨p,pc⟩ := I.total c y
    have xp := (cart p).mpr ⟨c,(Le_d.pred Z step).mpr (ins.bound jh cj h),y,h.1,pc⟩
    obtain ⟨x,_,px⟩ := fn.2.2 _ ((read p).mpr ⟨xp,c,y,pc,h⟩)
    exact ⟨x,p,pc,px⟩
  · intro x xw
    obtain ⟨p,h,px⟩ := bij.2 _ xw
    obtain ⟨_,c,y,pc,_⟩ := (read p).mp h
    exact ⟨c,y,p,pc,px⟩
  · rintro c y d z x r ⟨p,pc,px⟩ ⟨q,qd,qr⟩
    rw [← ord _ _ _ _ px qr,test p q, and_iff_right (fn.input_mem_of_pairMember px),
      and_iff_right (fn.input_mem_of_pairMember qr)]
    exact (BeforePair_d.read pc qd).symm
  obtain ⟨l,lk,inf,sl,vl⟩ := ZF.common_cardinal_l I Z base.ord base.wk sk vk
  have few : Few_d I κ X := ⟨l,lk,ZF.infinite_product_l I Z base.hw inf sl vl cart⟩
  exact ((few.sub sub).subsize (ZFC.surjection_bound_l I base.choice fn bij.2)).below
    base.reg.isCardinal ow

end Insertion

end InfinitaryCombinatorics.Jensen.MorassTwo
