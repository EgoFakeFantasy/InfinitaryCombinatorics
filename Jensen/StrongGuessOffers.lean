import StrongGuessShiftRank

/-! # Offers in a gap

A trial P is an internal relation. Its arguments are ordered
pairs (x,y) of consecutive points of an old row. A response
(i,v) proposes v for coordinate i. Marks are computed before
trimming. The coordinate used at an isolated retained point is
computed afterwards, from the rank of its immediate predecessor.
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


set_predicate Offer_d / offerGuess_m (P x y i v) in M :=
  ⟪∃ p q, kpair0_sat_l(p,x,y) ∧ kpair0_sat_l(q,i,v) ∧ rd_entry0_sat_l(p,q,P)⟫

set_predicate Open_d / openGuess_m (P x y) in M :=
  ⟪∃ i v, Offer_d(P,x,y,i,v)⟫

set_predicate Mark_d / markGuess_m (P C A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ C ∧ ∃ y, Step_d(C,x,y) ∧ Open_d(P,x,y)⟫

set_predicate Good_d / goodGuess_m (κ P C T) in M :=
  ⟪∀ x y, Step_d(C,x,y) → Open_d(P,x,y) → ∀ i ∈ κ,
    (∃ v, Offer_d(P,x,y,i,v)) ∧
    ∀ v, Offer_d(P,x,y,i,v) → rd_entry0_sat_l(i,v,T) ∧ x ∈ v ∧ v ∈ y⟫

set_predicate Answer_d / answerGuess_m (P C D r x v) in M :=
  ⟪∃ t y i, Step_d(D,t,x) ∧ Step_d(C,x,y) ∧ rd_entry0_sat_l(t,i,r) ∧
    Offer_d(P,x,y,i,v) ∧ x ∈ v ∧ v ∈ y⟫

set_predicate Move_d / moveGuess_m (P C D r x v) in M :=
  ⟪(Answer_d(P,C,D,r,x,v) ∧ ∀ u ∈ v, ¬ Answer_d(P,C,D,r,x,u)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(v,x) ∧ ¬ ∃ u, Answer_d(P,C,D,r,x,u))⟫

theoremₛ mark_exists (Z : M.Models ZF) (P C : M.Domain) : ∃ A, Mark_d P C A := by
  obtainₛ A, t := ⟪x ∈ C | ∃ y, Step_d(C,x,y) ∧ Open_d(P,x,y)⟫
  exact ⟨A,t⟩

theoremₛ Mark_d.unique (Z : M.Models ZF) (h : Mark_d P C A) (g : Mark_d P C B) :
    A = B := Z.1.eq_of_same_members _ _ fun x => (h x).trans (g x).symm

theoremₛ Step_d.below (Z : M.Models ZF) (s : Step_d C x y) (o : M.IsOrdinal z)
    (sub : M.MemberSubset C z) (az : M.mem a z) (ac : Oc_acc_d C a) (xa : M.mem x a) :
    M.mem y a := by
  obtain ⟨w,wa,xw,wc⟩ := ac.2 _ xa
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (o.mem (sub _ s.2.1)) (o.mem (sub _ wc))
    with e|l|l
  · exact e.symm ▸ wa
  · exact (o.mem az).transitive _ wa _ l
  exact (s.2.2.2 _ wc xw l).elim

theoremₛ Mark_d.trace (Z : M.Models ZF) (h : Mark_d P C A) (g : Mark_d P B E)
    (o : M.IsOrdinal z) (sub : M.MemberSubset C z) (az : M.mem a z)
    (ac : Oc_acc_d C a) (t : Trace C a B) : Trace A a E := by
  intro x
  have ao := o.mem az
  constructor
  · intro m
    obtain ⟨b,y,s,p⟩ := (g x).mp m
    exact ⟨(h x).mpr ⟨((t _).mp b).1,y,s.of_cut ao t,p⟩,((t _).mp b).2⟩
  rintro ⟨m,l⟩
  obtain ⟨n,y,s,p⟩ := (h x).mp m
  exact (g x).mpr ⟨(t _).mpr ⟨n,l⟩,y,s.cut ao t (s.below Z o sub az ac l),p⟩

theoremₛ Answer_d.bound (h : Answer_d P C D r x v) (o : M.IsOrdinal z)
    (s : M.MemberSubset C z) : M.mem v z := by
  obtain ⟨_,_,_,_,k,_,_,_,l⟩ := h
  exact o.transitive _ (s _ k.2.1) _ l

theoremₛ Move_d.bound (h : Move_d P C D r x v) (o : M.IsOrdinal z)
    (s : M.MemberSubset C z) (xz : M.mem x z) : M.mem v z :=
  h.elim (fun k => k.1.bound o s) (fun k => k.1.symm ▸ xz)

theoremₛ move_exists (Z : M.Models ZF) (P D r x : M.Domain) (o : M.IsOrdinal z)
    (s : M.MemberSubset C z) : ∃ v, Move_d P C D r x v := by
  by_cases ex : ∃ u, Answer_d P C D r x u
  · obtainₛ B, read := ⟪u ∈ z | Answer_d(P,C,D,r,x,u)⟫
    obtain ⟨u,h⟩ := ex
    have m := (read _).mpr ⟨h.bound o s,h⟩
    obtain ⟨v,k,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨u,m⟩
    exact ⟨v,.inl ⟨((read _).mp k).2,fun t l a => least _ ((read _).mpr ⟨a.bound o s,a⟩) l⟩⟩
  exact ⟨x,.inr ⟨rfl,ex⟩⟩

theoremₛ Move_d.unique (Z : M.Models ZF) (h : Move_d P C D r x u) (g : Move_d P C D r x v)
    (o : M.IsOrdinal z) (s : M.MemberSubset C z) : u = v := by
  rcases h with ⟨p,n⟩|⟨e,n⟩ <;> rcases g with ⟨q,m⟩|⟨f,m⟩
  · rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (o.mem (p.bound o s)) (o.mem (q.bound o s))
      with e|l|l
    · exact e
    · exact (m _ l p).elim
    exact (n _ l q).elim
  · exact (m ⟨_,p⟩).elim
  · exact (n ⟨_,q⟩).elim
  exact e.trans f.symm

end InfinitaryCombinatorics.Jensen.StrongGuessing
