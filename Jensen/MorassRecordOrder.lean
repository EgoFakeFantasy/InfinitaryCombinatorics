import MorassRowRecord

/-! # Order and isolated sites of the recorded placements

Two successive physical levels fit strictly below the next limit.
This determines the order of the locations without imposing any
extra comparison requirements on the records.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ below_limit (Z : M.Models ZF) (lim : M.IsLimitOrdinal j)
    (ij : M.mem i j) (s : M.SuccessorOf k i) : M.mem k j := by
  obtain ⟨l,lj,il⟩ := lim.2.2 _ ij
  apply ordinal_down_l (ZF.modelsKP Z) (KP.successor_isOrdinal (ZF.modelsKP Z) (lim.1.mem ij) s)
    lim.1 _ lj
  intro x xk
  rcases pred_cases Z s xk with rfl|xi
  · exact il
  exact (lim.1.mem lj).transitive _ il _ xi

theoremₛ RowRecord_d.lt (rec' : RowRecord_d G B D S i r k z H w)
    (o : M.IsOrdinal k) : M.mem i k :=
  o.transitive _ rec'.2.1.predecessor_mem _ rec'.1.predecessor_mem

theoremₛ Ledger_d.separate (book : Ledger_d G B D S n)
    (Z : M.Models ZF) (o : M.IsOrdinal n) (in' : M.mem i n) (jn : M.mem j n)
    (ka : Located_d S i x k a) (lb : Located_d S j y l b)
    (ij : M.mem i j) : M.mem k l := by
  obtain ⟨_,_,_,_,_,_,c,_⟩ := book.lookup in' ka
  obtain ⟨lim,ln,_,_,_,_,d,_⟩ := book.lookup jn lb
  exact (o.mem ln).transitive _ (RowRecord_d.lt d (o.mem ln)) _
    (below_limit Z lim (below_limit Z lim ij c.1) c.2.1)

theoremₛ Ledger_d.addresses (book : Ledger_d G B D S n)
    (Z : M.Models ZF) (o : M.IsOrdinal n) : Addresses_d D n S := by
  refine ⟨?_,?_,?_⟩
  · intro i x k a ih ka
    obtain ⟨_,kn,_,_,_,w,c,xa⟩ := book.lookup ih ka
    have ik := c.lt (o.mem kn)
    obtain ⟨_,_,_,_,_,⟨A,cell⟩,rank,_⟩ := c
    exact ⟨kn,.inr ik,w,A,cell,(rank.fn.bound_l xa).2⟩
  · intro i x k a j y l b ih jh ka lb
    have irr := KP.mem_irrefl_d (ZF.modelsKP Z)
    rcases o.compare_eq_l Z.1 ih jh with rfl|ij|ji
    · obtain ⟨_,_,_,_,_,_,c,_⟩ := book.lookup ih ka
      obtain rfl := ((c.2.2.2.2.1 _ _ _).mp lb).1
      exact ⟨iff_of_false (irr _) (irr _),iff_of_true rfl rfl⟩
    · have kl := book.separate Z o ih jh ka lb ij
      exact ⟨iff_of_true ij kl,iff_of_false (fun e => irr _ (e ▸ ij)) (fun e => irr _ (e ▸ kl))⟩
    have lk := book.separate Z o jh ih lb ka ji
    have kn := (book.lookup ih ka).2.1
    exact ⟨iff_of_false (fun ij => irr _ ((o.mem ih).transitive _ ji _ ij))
      (fun kl => irr _ ((o.mem kn).transitive _ lk _ kl)),
      iff_of_false (fun e => irr _ (e ▸ ji)) (fun e => irr _ (e ▸ lk))⟩
  intro i x k a y b ih ka kb
  obtain ⟨_,_,_,_,_,_,c,xa⟩ := book.lookup ih ka
  obtain ⟨_,_,_,zo,pos,_,rank,_⟩ := c
  have yb := ((pos _ _ _).mp kb).2
  refine ⟨rank.strict xa yb,?_,?_⟩
  · rintro rfl
    exact rank.eq xa yb
  rintro rfl
  exact rank.inj Z zo xa yb

theoremₛ Built_d.sites (b : Built_d κ G B D S n) (Z : M.Models ZF) :
    SplitSites_d G D n S ∧ RigidSites_d G D n S := by
  constructor
  · intro i ih x k a ka no
    obtain ⟨_,_,_,_,_,_,c,xa⟩ := b.book.lookup ih ka
    obtain ⟨_,_,_,_,_,_,_,_,_,jump,_⟩ := c
    exact jump _ _ xa no
  intro i ih x k a ka _ r kr u A cell
  obtain ⟨_,kn,r',_,_,_,c,_⟩ := b.book.lookup ih ka
  obtain rfl := kr.predecessor_eq Z.1 ((b.1.mem kn).mem kr.predecessor_mem) c.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,v,C,d,p⟩ := c
  obtain ⟨rfl,_⟩ := b.2.1.1.eq ih d cell
  exact p

end InfinitaryCombinatorics.Jensen.Morass
