import StrongGuessMoved

/-! # Successful answers give the desired hits

A mark which becomes a right endpoint has an actual offer. The
candidate chosen there uses the rank of the preceding retained
point. The old right endpoint itself witnesses the open-interval
condition for the target club.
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


theoremₛ hit_move (Z : M.Models ZF) (o : M.IsOrdinal z) (sub : M.MemberSubset C z)
    (m : Mark_d P C A) (trim : Trim_d z C A D) (co : Oc_acc_d A z)
    (rank : Or_subset_rank_d (pairs Z) D τ r) (le : M.MemberSubset τ κ)
    (good : Good_d κ P C T) (s : Step_d D x y) (move : Move_d P C D r y v) :
    M.mem y v ∧ ∀ i, Rd_entry_d x i r → Rd_entry_d i v T := by
  have a := (trim.closed_case co s.2.1).resolve_right
    (fun p => s.isolated (acc_mono (trim.include_marks (fun u k => ((m u).mp k).1) co) p))
  obtain ⟨yc,w,h,b⟩ := (m y).mp a
  have f := rank.2.1.1.1
  obtain ⟨i,it,xi⟩ := f.2.2 _ s.1
  have ik := le _ it
  obtain ⟨u,k⟩ := (good y w h b i ik).1
  have yes : Answer_d P C D r y u := ⟨x,w,i,s,h,xi,k,((good y w h b i ik).2 _ k).2⟩
  obtain ⟨⟨t,e,j,p,q,g,a',l,_⟩,_⟩ := move.resolve_right (fun n => n.2 ⟨u,yes⟩)
  obtain rfl := s.previous Z p (o.mem (sub _ yc))
  obtain rfl := h.unique Z o sub q
  refine ⟨l,?_⟩
  intro j' g'
  obtain rfl := f.1.2 _ _ _ g g'
  exact ((good y w h b j (le _ (f.output_mem_of_pairMember g))).2 _ a').1

theoremₛ Moved_d.hits (Z : M.Models ZF) (h : Moved_d (pairs Z) P z C D V)
    (o : M.IsOrdinal z) (cz : M.MemberSubset C z) (club : Oc_club_d z D)
    (short : Short κ D) (ko : M.IsOrdinal κ)
    (m : Mark_d P C A) (trim : Trim_d z C A D) (co : Oc_acc_d A z)
    (good : Good_d κ P C T) (inc : M.MemberSubset C E) :
    ∃ τ r, Or_subset_rank_d (pairs Z) V τ r ∧ Hits_d T E V r ∧ Short τ A := by
  obtain ⟨τ,r,f,rnk,fn,ran,moves⟩ := h
  have sh := shift_of_move Z o cz club trim.sub fn ran moves
  obtain ⟨s,k,b⟩ := sh.carry_rank rnk
  have ad := trim.include_marks (fun u a => ((m u).mp a).1) co
  refine ⟨τ,s,k,?_,short_subset Z (short_of_rank Z (fun _ t => t) rnk) ad⟩
  intro u v st
  obtain ⟨x,e⟩ := (ran _).mp st.1
  obtain ⟨y,g⟩ := (ran _).mp st.2.1
  have p := sh.source_step e g st
  obtain ⟨l,t⟩ := hit_move Z o cz m trim co rnk (rank_le Z ko short rnk) good p (moves _ _ g)
  exact ⟨fun i a => t i ((b _ _ _ e).mp a),y,inc _ (trim.sub _ p.2.1),
    sh.upper e (trim.sub _ p.2.1) p.2.2.1,l⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
