import StrongGuessBook

/-! # The internal trial for a capacity and a test stage

The set K contains triples (x,y,w) that are still eligible after
earlier tests. A trial reads the words of those triples whose slot
is below j. Tests refer to the original gaps, before the trim.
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


set_predicate Bid_d / bidGuess_m (V Q j t K x y i v) in M :=
  ⟪∃ w, Pool_d(V,j,y,w) ∧ (∃ a ∈ K, rd_triple0_sat_l(a,x,y,w)) ∧ Word_d(Q,w,j,t,i,v)⟫

set_predicate Trial_d / trialGuess_m (κ θ V Q j t K P) in M :=
  ⟪∀ x y i v, Offer_d(P,x,y,i,v) ↔ x ∈ θ ∧ y ∈ θ ∧ i ∈ κ ∧ v ∈ θ ∧
    Bid_d(V,Q,j,t,K,x,y,i,v)⟫

theoremₛ trial_exists (Z : M.Models ZF) (κ θ V Q j t K : M.Domain) :
    ∃ P, Trial_d κ θ V Q j t K P := by
  let I := pairs Z
  obtainₛ A, a := ⟪θ × θ⟫ using I
  obtainₛ B, b := ⟪κ × θ⟫ using I
  obtainₛ W, u := ⟪A × B⟫ using I
  obtainₛ P, read := ⟪s ∈ W | ∃ p q x y i v, kpair0_sat_l(s,p,q) ∧
    kpair0_sat_l(p,x,y) ∧ kpair0_sat_l(q,i,v) ∧ Bid_d(V,Q,j,t,K,x,y,i,v)⟫
  refine ⟨P,?_⟩
  intro x y i v
  constructor
  · rintro ⟨p,q,h,k,s,e,m⟩
    obtain ⟨sw,p',q',x',y',i',v',e',h',k',d⟩ := (read _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M e e'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h h'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k k'
    obtain ⟨_,pa,_,qb,r⟩ := (u _).mp sw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M e r
    obtain ⟨_,xt,_,yt,l⟩ := (a _).mp pa
    obtain ⟨_,ik,_,vt,n⟩ := (b _).mp qb
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h l
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k n
    exact ⟨xt,yt,ik,vt,d⟩
  rintro ⟨xt,yt,ik,vt,d⟩
  obtain ⟨p,h⟩ := I.total x y
  obtain ⟨q,k⟩ := I.total i v
  obtain ⟨s,e⟩ := I.total p q
  have pa := (a _).mpr ⟨_,xt,_,yt,h⟩
  have qb := (b _).mpr ⟨_,ik,_,vt,k⟩
  exact ⟨p,q,h,k,s,e,(read _).mpr ⟨(u _).mpr ⟨p,pa,q,qb,e⟩,p,q,x,y,i,v,e,h,k,d⟩⟩

set_predicate Correct_d / correctGuess_m (κ θ Q j t T a) in M :=
  ⟪∃ x y w, rd_triple0_sat_l(a,x,y,w) ∧ ∀ i ∈ κ,
    ∃ v ∈ θ, Word_d(Q,w,j,t,i,v) ∧ rd_entry0_sat_l(i,v,T) ∧ x ∈ v ∧ v ∈ y⟫

theoremₛ Trial_d.good (trial : Trial_d κ θ V Q j t K P) (book : Book Z κ θ B Q)
    (stop : ∀ a, M.mem a K → Key_d V j C a → Correct_d κ θ Q j t T a) :
    Good_d κ P C T := by
  have yes {x y w a} (step : Step_d C x y) (pool : Pool_d V j y w)
      (m : M.mem a K) (p : Rd_triple_d a x y w) :
      ∀ i, M.mem i κ → ∃ v, M.mem v θ ∧ Word_d Q w j t i v ∧ Rd_entry_d i v T ∧
        M.mem x v ∧ M.mem v y := by
    obtain ⟨_,_,_,q,h⟩ := stop a m ⟨x,y,w,p,step,pool⟩
    obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l p q
    exact h
  rintro x y step ⟨l,u,o⟩ i ik
  obtain ⟨xt,yt,_,_,w,pool,⟨a,m,p⟩,_⟩ := (trial _ _ _ _).mp o
  obtain ⟨v,vt,g,_⟩ := yes step pool m p i ik
  refine ⟨⟨v,(trial _ _ _ _).mpr ⟨xt,yt,ik,vt,w,pool,⟨a,m,p⟩,g⟩⟩,?_⟩
  intro v' h
  obtain ⟨_,_,_,_,w',s,⟨a',m',p'⟩,e⟩ := (trial _ _ _ _).mp h
  obtain ⟨_,_,b,n⟩ := yes step s m' p' i ik
  obtain rfl := book.unique b e
  exact n

end InfinitaryCombinatorics.Jensen.StrongGuessing
