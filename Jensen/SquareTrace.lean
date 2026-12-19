import SquarePullback

/-! # Compatibility with initial segments

At an accumulation point a of the pulled-back row the rank of a is
the order type used by the recursion at a. This identifies precisely
which earlier trace equation is needed. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {b B τ r a i A σ s C D E F : M.Domain}

theoremₛ rank_unique (Z : M.Models ZF) (bo : M.IsOrdinal b) (sub : M.MemberSubset B b)
    (left : Or_subset_rank_d (pairs Z) B τ r) (right : Or_subset_rank_d (pairs Z) B σ s) :
    τ = σ ∧ r = s := by
  have idcut : Trace B b B := fun x => ⟨fun h => ⟨h,sub x h⟩,And.left⟩
  have eq x j k (xj : Rd_entry_d x j r) (xk : Rd_entry_d x k s) :=
    or_subset_rank_restrict_l (pairs Z) Z bo idcut left right xj xk
  let lf := left.2.1.1.1
  let rf := right.2.1.1.1
  constructor
  · apply Z.1.eq_of_same_members
    intro j
    constructor
    · intro jt
      obtain ⟨x,xb,xj⟩ := left.2.1.2 j jt
      obtain ⟨k,ks,xk⟩ := rf.2.2 x xb
      exact (eq x j k xj xk).symm ▸ ks
    · intro js
      obtain ⟨x,xb,xj⟩ := right.2.1.2 j js
      obtain ⟨k,kt,xk⟩ := lf.2.2 x xb
      exact eq x k j xk xj ▸ kt
  · apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pr
      obtain ⟨x,j,hp⟩ := lf.1.1 p pr
      have xj : Rd_entry_d x j r := ⟨p,hp,pr⟩
      obtain ⟨k,_,xk⟩ := rf.2.2 x (lf.input_mem_of_pairMember xj)
      obtain rfl := eq x j k xj xk
      obtain ⟨q,hq,qs⟩ := xk
      exact kpair_unique_l M Z.1 hq hp ▸ qs
    · intro ps
      obtain ⟨x,j,hp⟩ := rf.1.1 p ps
      have xj : Rd_entry_d x j s := ⟨p,hp,ps⟩
      obtain ⟨k,_,xk⟩ := lf.2.2 x (rf.input_mem_of_pairMember xj)
      obtain rfl := eq x k j xk xj
      obtain ⟨q,hq,qr⟩ := xk
      exact kpair_unique_l M Z.1 hq hp ▸ qr

theoremₛ rank_trace (Z : M.Models ZF) (ao : M.IsOrdinal a)
    (large : Or_subset_rank_d (pairs Z) B τ r) (small : Or_subset_rank_d (pairs Z) A σ s)
    (cut : Trace B a A) (ai : Rd_entry_d a i r) : σ = i := by
  apply Z.1.eq_of_same_members
  intro j
  constructor
  · intro js
    obtain ⟨x,xa,xj⟩ := small.2.1.2 j js
    obtain ⟨xb,lt⟩ := (cut x).mp xa
    obtain ⟨k,_,xk⟩ := large.2.1.1.1.2.2 x xb
    obtain rfl := or_subset_rank_restrict_l (pairs Z) Z ao cut large small xk xj
    exact (rank_lt_iff Z large ai xk).mp lt
  · intro ji
    obtain ⟨x,xb,lt,xj⟩ := (large.2.2 a i ai j).mp ji
    obtain ⟨k,ks,xk⟩ := small.2.1.1.1.2.2 x ((cut x).mpr ⟨xb,lt⟩)
    exact (or_subset_rank_restrict_l (pairs Z) Z ao cut large small xj xk).symm ▸ ks

theoremₛ pull_trace (Z : M.Models ZF) (ao : M.IsOrdinal a)
    (large : Or_subset_rank_d (pairs Z) B τ r) (small : Or_subset_rank_d (pairs Z) A i s)
    (cut : Trace B a A) (ai : Rd_entry_d a i r) (inner : Trace C i E)
    (upper : Pull_d B r C D) (lower : Pull_d A s E F) :
    Trace D a F := by
  intro x
  constructor
  · intro xf
    obtain ⟨xa,j,je,xj⟩ := (lower x).mp xf
    obtain ⟨xb,lt⟩ := (cut x).mp xa
    obtain ⟨k,_,xk⟩ := large.2.1.1.1.2.2 x xb
    obtain rfl := or_subset_rank_restrict_l (pairs Z) Z ao cut large small xk xj
    exact ⟨(pull_mark Z large upper xk).mpr ((inner _).mp je).1,lt⟩
  · rintro ⟨xd,lt⟩
    obtain ⟨xb,j,jc,xj⟩ := (upper x).mp xd
    have xa := (cut x).mpr ⟨xb,lt⟩
    obtain ⟨k,_,xk⟩ := small.2.1.1.1.2.2 x xa
    obtain rfl := or_subset_rank_restrict_l (pairs Z) Z ao cut large small xj xk
    exact (pull_mark Z small lower xk).mpr
      ((inner _).mpr ⟨jc,(rank_lt_iff Z large ai xj).mp lt⟩)

end InfinitaryCombinatorics.Jensen.Square
