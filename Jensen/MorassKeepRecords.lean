import MorassRecordLifts

/-! # Keeping recorded rows under an extension

Diagrams and sets of locations are compared by their entries.
This allows both the final union and the one-row extension to use
the same transport argument.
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

set_predicate Unchanged_d / unchangedMorass_m (D S E T n) in M :=
  ⟪(∀ i ∈ n, ∀ u A, Cell_d(E,i,u,A) ↔ Cell_d(D,i,u,A)) ∧
    ∀ i ∈ n, ∀ x k a, Located_d(T,i,x,k,a) ↔ Located_d(S,i,x,k,a)⟫

namespace Unchanged_d

theoremₛ cells (c : Unchanged_d D S E T n) : Copies D E n := c.1

theoremₛ comp (c : Unchanged_d D S E T n) (b : Unchanged_d E T F U m)
    (sub : M.MemberSubset n m) : Unchanged_d D S F U n :=
  ⟨fun i l _ _ => (b.1 i (sub _ l) _ _).trans (c.1 i l _ _),
    fun i l _ _ _ => (b.2 i (sub _ l) _ _ _).trans (c.2 i l _ _ _)⟩

theoremₛ lifts (c : Copies D E n)
    (same : ∀ j, M.mem j i → ∀ x l a, Located_d T j x l a ↔ Located_d S j x l a)
    (kn : M.mem k n)
    (l : LiftsInto_d G D S i k H) : LiftsInto_d G E T i k H := by
  intro j ji g x y o a b m xy oa yb
  have at' := same j ji
  obtain ⟨f,mf,ab,read,gaps⟩ := l _ ji _ _ _ _ _ _ m xy ((at' _ _ _).mp oa) yb
  exact ⟨f,c.map kn mf,ab,
    fun _ tx _ _ tz od => read _ tx _ _ tz ((at' _ _ _).mp od),gaps⟩

theoremₛ stall (c : Copies D E n)
    (same : ∀ j, M.mem j i → ∀ x l a, Located_d T j x l a ↔ Located_d S j x l a)
    (sub : M.MemberSubset i n) (kn : M.mem k n)
    (l : StallInto_d G D i S k H) : StallInto_d G E i T k H := by
  rintro j ji g x y t z o a d b m xy tx tz oa od yb s si os no f v mf av ⟨r,mr,vb⟩
  have at' := same j ji
  exact l _ ji _ _ _ _ _ _ _ _ _ m xy tx tz ((at' _ _ _).mp oa) ((at' _ _ _).mp od) yb
    _ si os no _ _ (c.back (sub _ si) mf) av ⟨r,c.back kn mr,vb⟩

theoremₛ record (c : Unchanged_d D S E T n)
    (o : M.IsOrdinal n) (kn : M.mem k n)
    (row : RowRecord_d G B D S i r k z H w) : RowRecord_d G B E T i r k z H w := by
  obtain ⟨p,q,b,zo,pos,⟨C,cell⟩,rank,l,s,sites,u,A,old,rig⟩ := row
  have rn := o.transitive _ kn _ q.predecessor_mem
  have ih := o.transitive _ rn _ p.predecessor_mem
  have sub := o.transitive _ ih
  refine ⟨p,q,b,zo,fun _ _ _ => (c.2 _ ih _ _ _).trans (pos _ _ _),
    ⟨C,(c.1 _ kn _ _).mpr cell⟩,rank,
    lifts c.cells (fun _ ij => c.2 _ (sub _ ij)) kn l,
    stall c.cells (fun _ ij => c.2 _ (sub _ ij)) sub kn s,?_,
    u,A,(c.1 _ ih _ _).mpr old,?_⟩
  · intro x a xa no
    obtain ⟨v,t,iv,_,d,_,j,e,f,g,jd,_,m,ja⟩ := sites _ _ xa no
    have vn := o.transitive _ kn _ t.predecessor_mem
    exact ⟨v,t,iv,_,d,_,j,(c.1 _ vn _ _).mpr e,(c.1 _ ih _ _).mpr f,
      c.cells.point vn g,jd,_,c.cells.map kn m,ja⟩
  intro f x mf xx
  exact rig _ _ (c.cells.back rn mf) xx

theoremₛ keep (c : Unchanged_d D S E T n) (o : M.IsOrdinal n)
    (book : Ledger_d G B D S n) (ih : M.mem i n) (sub : M.MemberSubset n m) :
    (M.IsLimitOrdinal i → ∃ r k z H w, M.mem k m ∧ RowRecord_d G B E T i r k z H w) ∧
    ∀ x k a, Located_d T i x k a → M.IsLimitOrdinal i := by
  refine ⟨?_,fun _ _ _ ka => (book _ ih).2 _ _ _ ((c.2 _ ih _ _ _).mp ka)⟩
  intro lim
  obtain ⟨r,k,z,H,w,kn,row⟩ := (book _ ih).1 lim
  exact ⟨r,k,z,H,w,sub _ kn,c.record o kn row⟩

end Unchanged_d

end InfinitaryCombinatorics.Jensen.Morass
