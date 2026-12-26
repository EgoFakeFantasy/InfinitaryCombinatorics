import StrongGuessOffers

/-! # Locality of a response

The candidate responses to a fixed question below a cutting point
are unchanged. The two steps and the rank in the preceding
thinned row are all preserved by the original cuts.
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


theoremₛ Step_d.previous (Z : M.Models ZF) (s : Step_d C x y) (t : Step_d C w y)
    (o : M.IsOrdinal y) : x = w := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (o.mem s.2.2.1) (o.mem t.2.2.1)
    with e|l|l
  · exact e
  · exact (s.2.2.2 _ t.1 l t.2.2.1).elim
  exact (t.2.2.2 _ s.1 l s.2.2.1).elim

theoremₛ answer_trace (Z : M.Models ZF) (o : M.IsOrdinal z) (sub : M.MemberSubset C z)
    (az : M.mem a z) (ac : Oc_acc_d C a) (t : Trace C a B) (l : Trace D a E)
    (top : Or_subset_rank_d (pairs Z) D τ r) (low : Or_subset_rank_d (pairs Z) E σ s)
    (xa : M.mem x a) :
    Answer_d P C D r x v ↔ Answer_d P B E s x v := by
  have ao := o.mem az
  constructor
  · rintro ⟨w,y,i,m,n,k,q,b,d⟩
    have cut := m.cut ao l xa
    obtain ⟨j,_,g⟩ := low.2.1.1.1.2.2 _ cut.1
    obtain rfl := or_subset_rank_restrict_l (pairs Z) Z ao l top low k g
    exact ⟨w,y,i,cut,n.cut ao t (n.below Z o sub az ac xa),g,q,b,d⟩
  rintro ⟨w,y,i,m,n,k,q,b,d⟩
  have old := m.of_cut ao l
  obtain ⟨j,_,g⟩ := top.2.1.1.1.2.2 _ old.1
  have eq := or_subset_rank_restrict_l (pairs Z) Z ao l top low g k
  exact ⟨w,y,i,old,n.of_cut ao t,eq ▸ g,q,b,d⟩

theoremₛ move_trace (Z : M.Models ZF) (o : M.IsOrdinal z) (sub : M.MemberSubset C z)
    (az : M.mem a z) (ac : Oc_acc_d C a) (t : Trace C a B) (l : Trace D a E)
    (top : Or_subset_rank_d (pairs Z) D τ r) (low : Or_subset_rank_d (pairs Z) E σ s)
    (xa : M.mem x a) (h : Move_d P C D r x v) : Move_d P B E s x v := by
  have same (u) := answer_trace (P := P) (v := u) Z o sub az ac t l top low xa
  rcases h with ⟨q,b⟩|⟨q,b⟩
  · exact .inl ⟨(same _).mp q,fun w m k => b w m ((same _).mpr k)⟩
  exact .inr ⟨q,fun ⟨u,k⟩ => b ⟨u,(same _).mpr k⟩⟩

theoremₛ shift_of_move (Z : M.Models ZF) (o : M.IsOrdinal z) (cz : M.MemberSubset C z)
    (club : Oc_club_d z D) (sub : M.MemberSubset D C)
    (fn : M.IsSetFunctionFromTo (pairs Z) f D z) (ran : M.IsRangeOf (pairs Z) V f)
    (moves : ∀ x u, Rd_entry_d x u f → Move_d P C D r x u) : Shift Z z C D f V := by
  refine ⟨o,club,sub,fn,ran,?_,?_,?_⟩
  · intro x u e
    rcases moves x u e with ⟨⟨_,_,_,_,_,_,_,l,_⟩,_⟩|⟨k,_⟩
    · exact .inr l
    exact .inl k.symm
  · intro x u y e m l
    rcases moves _ _ e with ⟨⟨_,w,_,_,s,_,_,_,p⟩,_⟩|⟨k,_⟩
    · rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (o.mem (cz _ s.2.1)) (o.mem (cz _ m))
        with eq|k|k
      · exact eq ▸ p
      · exact (o.mem (cz _ m)).transitive _ k _ p
      exact (s.2.2.2 _ m l k).elim
    exact k.symm ▸ l
  intro x u e a
  rcases moves _ _ e with ⟨⟨_,_,_,s,_⟩,_⟩|⟨k,_⟩
  · exact (s.isolated a).elim
  exact k.symm

end InfinitaryCombinatorics.Jensen.StrongGuessing
