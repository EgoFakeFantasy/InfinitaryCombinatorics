import StrongGuessSteps

/-! # Cutting one long successful row to the requested length

Coherence transports both the row and the rank map. A successful
row of order type at least δ suffices when δ is a nonzero limit.
The output uses exactly the same square graph.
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


theoremₛ Hits_d.trace (Z : M.Models ZF) (hits : Hits_d A D C r) (ao : M.IsOrdinal a)
    (top : Or_subset_rank_d (pairs Z) C τ r) (low : Or_subset_rank_d (pairs Z) B δ s)
    (t : Trace C a B) : Hits_d A D B s := by
  intro x y h
  have g := hits x y (h.of_cut ao t)
  refine ⟨?_,g.2⟩
  intro i xi
  obtain ⟨j,_,xj⟩ := top.2.1.1.1.2.2 x ((t _).mp h.1).1
  have e := or_subset_rank_restrict_l (pairs Z) Z ao t top low xj xi
  exact g.1 i (e ▸ xj)

theoremₛ realize (Z : M.Models ZF) (to' : M.IsOrdinal θ)
    (sq : Oc_card_square_d (pairs Z) κ θ F)
    (zt : M.mem z θ) (zl : M.IsLimitOrdinal z) (e : Rd_entry_d z C F)
    (top : Or_subset_rank_d (pairs Z) C τ r) (hits : Hits_d A D C r)
    (le : M.MemberSubset δ τ) (lim : M.IsLimitOrdinal δ) :
    Realizes_d (pairs Z) θ F A D δ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) lim.1 top.1 with eq|l|l
  · exact ⟨z,zt,zl,C,r,e,eq.symm ▸ top,hits⟩
  · obtain ⟨a,ac,ai⟩ := top.2.1.2 δ l
    have club := (sq.2.2.1 z C e).1
    have az := club.1.1 _ ac
    have acc := rank_acc Z zl.1 (club_iff.mpr club) top ai lim
    have al : M.IsLimitOrdinal a :=
      ⟨zl.1.mem az,acc.1.imp fun _ h => h.1,fun x m => (acc.2 x m).imp fun _ h => ⟨h.1,h.2.1⟩⟩
    obtain ⟨B,g,t⟩ := sq.2.2.2 z zt C e a az acc
    obtain ⟨_,_,s,_,low⟩ := sq.2.2.1 a B g
    have eq := rank_trace Z al.1 top low t ai
    exact ⟨a,to'.transitive z zt a az,al,B,s,g,eq ▸ low,hits.trace Z al.1 top low t⟩
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (le _ l)).elim

theoremₛ realizes_of_long (Z : M.Models ZF) (to' : M.IsOrdinal θ)
    (sq : Oc_card_square_d (pairs Z) κ θ F)
    (long : ∀ A D, Target_d κ θ A D → ∀ δ, M.mem δ κ → M.IsLimitOrdinal δ →
      ∃ z C τ r, M.mem z θ ∧ M.IsLimitOrdinal z ∧ Rd_entry_d z C F ∧
        Or_subset_rank_d (pairs Z) C τ r ∧ Hits_d A D C r ∧ M.MemberSubset δ τ) :
    Exists_d (pairs Z) κ θ := by
  refine ⟨F,sq,?_⟩
  intro A D d δ l lim
  obtain ⟨_,_,_,_,m,k,e,p,h,u⟩ := long A D d δ l lim
  exact realize Z to' sq m k e p h u lim

end InfinitaryCombinatorics.Jensen.StrongGuessing
