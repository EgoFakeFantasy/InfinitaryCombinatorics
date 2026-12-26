import StrongGuessPress

/-! # Club intersections at points of uncountable cofinality

The cofinality bound refers to any ordinal z, not only cardinals.
We will use it again when a cofinal set of answers is obtained
from one of the trials.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


open InfinitaryCombinatorics.Jensen.Morass (Few_d)

theoremₛ cf_lim (cf : M.IsCofinality (pairs Z) ν z) : M.IsLimitOrdinal z := by
  obtain ⟨_,s⟩ := cf.hasCofinalSequence
  exact s.isLimitOrdinal

theoremₛ small_not_acc (cf : M.IsCofinality (pairs Z) ν z)
    (sub : M.MemberSubset A z) (small : Few_d (pairs Z) ν A) : ¬ Oc_acc_d A z := by
  obtain ⟨_,m,b⟩ := small
  obtain ⟨x,k,h⟩ := (ZF.small_subset_bounded_l (pairs Z) Z cf sub m b).exists_bound
  intro a
  obtain ⟨y,n,l,e⟩ := a.2 _ k
  rcases h _ e with eq|p
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) x (eq ▸ l)
  exact KP.mem_irrefl_d (ZF.modelsKP Z) y (((cf_lim cf).1.mem n).transitive _ l _ p)

theoremₛ cf_le_rank (cf : M.IsCofinality (pairs Z) ν z)
    (sub : M.MemberSubset A z) (a : Oc_acc_d A z)
    (rank : Or_subset_rank_d (pairs Z) A τ r) : M.MemberSubset ν τ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) cf.isCardinal.1 rank.1 with e|l|l
  · exact fun _ k => e ▸ k
  · exact rank.1.transitive _ l
  exact (small_not_acc cf sub ⟨τ,l,r,rank.2.1.1⟩ a).elim

theoremₛ cf_long (cf : M.IsCofinality (pairs Z) ν z)
    (sub : M.MemberSubset A z) (a : Oc_acc_d A z) (m : M.mem i ν) :
    Long_d (pairs Z) i A :=
  fun _ _ k x n => cf_le_rank cf sub a k x (cf.isCardinal.1.transitive _ m _ n)

theoremₛ high_inter (hw : M.IsOmega ω) (m : M.mem ω ν)
    (cf : M.IsCofinality (pairs Z) ν z) (o : M.IsOrdinal θ) (k : M.mem z θ)
    (c : Oc_club_d z C) (e : Oc_club_d θ E) (a : Oc_acc_d E z) (t : Trace C E A) :
    Oc_acc_d A z := by
  obtainₛ V, v := ⟪x ∈ z | x ∈ E⟫
  have b : M.MemberSubset V z := fun x n => ((v x).mp n).1
  have u : Oc_unbounded_d z V := fun _ n =>
    (a.2 _ n).imp fun _ h => ⟨(v _).mpr ⟨h.1,h.2.2⟩,h.2.1⟩
  have s (x) (n : M.mem x z) : ∃ y, M.mem y z ∧ M.mem x y ∧ M.mem y A := by
    obtain ⟨y,l,p,g,h⟩ := oc_common_acc_l (pairs Z) Z hw m cf c.1.1 b c.2 u n
    exact ⟨y,l,p,(t _).mpr ⟨c.1.2 _ l g,e.1.2 _ (o.transitive _ k _ l)
      (acc_mono (fun _ r => ((v _).mp r).2) h)⟩⟩
  obtain ⟨x,n⟩ := (cf_lim cf).2.1
  exact ⟨(s _ n).imp fun _ h => ⟨h.1,h.2.2⟩,s⟩

theoremₛ acc_above (hw : M.IsOmega ω) (m : M.mem ω ν)
    (cf : M.IsCofinality (pairs Z) ν z) (sub : M.MemberSubset A z)
    (a : Oc_acc_d A z) (k : M.mem x z) :
    ∃ y, M.mem y z ∧ M.mem x y ∧ Oc_acc_d A y := by
  have u : Oc_unbounded_d z A := fun _ n => (a.2 _ n).imp fun _ h => ⟨h.2.2,h.2.1⟩
  obtain ⟨y,l,p,g,_⟩ := oc_common_acc_l (pairs Z) Z hw m cf sub sub u u k
  exact ⟨y,l,p,g⟩

theoremₛ Rows.small_trace (rows : Rows Z κ θ S F) (f : Rd_entry_d z C F)
    (m : M.mem y z) (a : Oc_acc_d C y) (g : Rd_entry_d y B F) :
    Few_d (pairs Z) κ B := by
  obtain ⟨_,_,sub,r⟩ := rows.rank f
  obtain ⟨_,_,_,s⟩ := rows.rank g
  obtain ⟨i,l,e⟩ := r.2.1.1.1.2.2 y ((rows.club f).1.2 y m a)
  obtain rfl := rank_trace Z (rows.ord g) r s (rows.trace f m a g) e
  exact ⟨_,sub _ l,_,s.2.1.1⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
