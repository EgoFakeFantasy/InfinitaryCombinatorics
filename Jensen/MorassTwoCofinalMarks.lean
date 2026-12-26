import MorassTwoScheduledRun

/-! # Cofinal marking and resets at all limit stages

Include the last limit in the reset assertion. The initial diagram
will itself be a protected segment of the construction at the next
cardinal, where that limit becomes a proper row.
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

set_predicate OftenMarked_d / morassTwoOftenMarked_m (D θ) in M :=
  ⟪∀ x ∈ θ, ∀ u, Label_d(D,x,u) → ∀ b ∈ θ,
    ∃ k ∈ θ, b ∈ k ∧ ∃ v, Critical_d(D,k,v) ∧ Edge_d(D,x,u,k,v)⟫

set_predicate ResetsThrough_d / morassTwoResetsThrough_m (D θ) in M :=
  ⟪∀ j, Le_d(j,θ) → Formula.satisfies_isLimitOrdinal_iff(j) →
    ∀ i ∈ j, ∃ k ∈ j, i ∈ k ∧ ∃ r ∈ j, Reset_d(D,k,r)⟫

theoremₛ OftenMarked_d.marked (a : OftenMarked_d D θ) : Marked_d D θ := by
  intro i it u h
  obtain ⟨j,jt,_,b⟩ := a _ it _ h _ it
  exact ⟨j,jt,b⟩

theoremₛ ResetsThrough_d.resets (a : ResetsThrough_d D θ) : Resets_d D θ :=
  fun _ jt => a _ (.inr jt)

theoremₛ Copies_d.often (c : Copies_d θ D E) (Z : M.Models ZF) (lim : M.IsLimitOrdinal θ)
    (a : OftenMarked_d D θ) : OftenMarked_d E θ := by
  rintro x xt u ⟨_,_,l,m⟩ b bt
  obtain ⟨k,kt,bk,v,d,g,q,r⟩ := a _ xt _ ⟨_,_,(c _ xt _ _).mp l,m⟩ _ bt
  obtain ⟨j,_,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (lim.1.mem kt)
  exact ⟨k,kt,bk,v,c.critical Z kt (below_limit Z lim kt s) s d,g,c.leg kt q,r⟩

theoremₛ Copies_d.pauses (c : Copies_d θ D E) (o : M.IsOrdinal θ)
    (a : ResetsThrough_d D θ) : ResetsThrough_d E θ := by
  intro j jt lim i ij
  obtain ⟨k,kj,ik,m,mj,r⟩ := a _ jt lim _ ij
  exact ⟨k,kj,ik,m,mj,c.reset (jt.below o kj) (jt.below o mj) r⟩

private theoremₛ higher (Z : M.Models ZF) (lim : M.IsLimitOrdinal θ)
    (it : M.mem i θ) (jt : M.mem j θ) :
    ∃ b, M.mem b θ ∧ M.mem i b ∧ M.mem j b := by
  rcases lim.1.compare_eq_l Z.1 it jt with rfl|m|m
  · obtain ⟨b,l,n⟩ := lim.2.2 _ it
    exact ⟨b,l,n,n⟩
  · obtain ⟨b,l,n⟩ := lim.2.2 _ jt
    exact ⟨b,l,(lim.1.mem l).transitive _ n _ m,n⟩
  obtain ⟨b,l,n⟩ := lim.2.2 _ it
  exact ⟨b,l,n,(lim.1.mem l).transitive _ n _ m⟩

structure Fulfilled (θ T κ D : M.Domain) : Prop where
  cut : M.mem κ θ
  serve : ∀ h, M.mem h θ → ¬ M.mem h κ → Served_d T D h

theoremₛ Fulfilled.marks (a : Fulfilled θ T κ D) (Z : M.Models ZF) (lim : M.IsLimitOrdinal θ)
    (jobs : Requests θ T) (width : NarrowLevels_d D θ θ) : OftenMarked_d D θ := by
  intro x xt u l b bt
  have ut : M.mem u θ := by
    obtain ⟨_,_,c,h⟩ := l
    exact lim.1.transitive _ (width _ xt _ _ c) _ h
  obtain ⟨r,rt,xr,br⟩ := higher Z lim xt bt
  obtain ⟨y,yt,ry,ky⟩ := higher Z lim rt a.cut
  obtain ⟨i,it,li,yi,req⟩ := jobs.often xt ut yt
  obtain ⟨h,ho,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) li.1
  obtain ⟨k,ko,t⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ho
  obtain ⟨m,_,v⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ko
  have ht := below_limit Z lim it s
  have kt := below_limit Z lim ht t
  have yh := ho.transitive _ s.predecessor_mem _ yi
  have no : ¬ M.mem h κ := fun hk => KP.mem_irrefl_d (ZF.modelsKP Z) _
    (ho.transitive _ (ho.transitive _ yh _ ky) _ hk)
  have rk := ko.transitive _ t.predecessor_mem _ (ho.transitive _ yh _ ry)
  exact ⟨k,kt,ko.transitive _ rk _ br,(a.serve _ ht no _ _ _ s t v).1 li _ _ req
    (ko.transitive _ rk _ xr) l⟩

theoremₛ Fulfilled.pauses (a : Fulfilled θ T κ D) (Z : M.Models ZF) (o : M.IsOrdinal θ)
    (old : ResetsThrough_d D κ) : ResetsThrough_d D θ := by
  intro j jt lm
  by_cases small : Le_d j κ
  · exact old _ small lm
  have kj : M.mem κ j := by
    rcases jt with rfl|jt
    · exact a.cut
    rcases o.compare_eq_l Z.1 jt a.cut with m|m|m
    · exact (small (.inl m)).elim
    · exact (small (.inr m)).elim
    exact m
  intro x xj
  obtain ⟨b,bj,xb,kb⟩ := higher Z lm xj kj
  obtain ⟨i,io,r⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (lm.1.mem bj)
  obtain ⟨h,ho,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) io
  obtain ⟨k,ko,t⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ho
  obtain ⟨m,_,v⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ko
  have hj := below_limit Z lm (below_limit Z lm bj r) s
  have k' := below_limit Z lm hj t
  have bh := ho.transitive _ s.predecessor_mem _ r.predecessor_mem
  have no : ¬ M.mem h κ := fun hk => KP.mem_irrefl_d (ZF.modelsKP Z) _
    (ho.transitive _ (ho.transitive _ bh _ kb) _ hk)
  exact ⟨k,k',ko.transitive _ t.predecessor_mem _ (ho.transitive _ bh _ xb),
    m,below_limit Z lm k' v,(a.serve _ (jt.below o hj) no _ _ _ s t v).2 (succ_nonlimit Z r)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
