import MorassTwoTowerRules

/-! # Advancing from a nonempty tower history

Successors read the request in the last pair of tables. At every
limit use the exact union of the earlier cells and seal it with
a direct row. Both operations give an invariant of the new row
that remains true at all later stages.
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


theoremₛ TowerStep_d.respects (q : TowerStep_d (pairs Z) κ D N U H j a i t E K T L b m)
    (base : Base Z ω κ) (s : Tower_d (pairs Z) κ D N U H j a)
    (p : Preferred_d P D j a i t) : Respects_d P E T H := by
  have r := q.entranceAt base.ord s p
  obtain ⟨_,_,_,_,oh,hj,_,⟨_,c⟩,_⟩ := s
  obtain ⟨_,lh,⟨_,add,_⟩,⟨_,_,_,_,ol,_,old,_⟩⟩ := q
  intro _ _ cell
  obtain ⟨rfl,_⟩ := (add.2 _ _).mp cell
  refine ⟨?_,fun lim => (succ_nonlimit Z hj lim).elim⟩
  intro k kh h x X ck
  obtain rfl := hj.predecessor_eq Z.1 (oh.mem hj.predecessor_mem) h
  obtain ⟨rfl,_⟩ := old.1.eq (ol.transitive _ lh.predecessor_mem _ kh) ck
    ((add.1 _ kh _ _).mpr c)
  exact r

theoremₛ Continuous_d.respects (q : Continuous_d (pairs Z) κ D θ U H E N T L)
    (p : OpenTower_d (pairs Z) κ D θ U H) (P : M.Domain) : Respects_d P E T H := by
  obtain ⟨_,lim,_,lt,_,_,_,_,cof,_⟩ := p
  obtain ⟨low,⟨_,add⟩,endp,_⟩ := q
  intro _ _ c
  obtain ⟨rfl,_⟩ := (add.2 _ _).mp c
  exact ⟨fun _ _ s => (succ_nonlimit Z s lim).elim,fun _ =>
    ⟨cof.copy add.1,endp.reindex lim.1 add.1,fun _ _ e => low.old Z lt.1 e⟩⟩

namespace TowerChain
variable (ctx : TowerChain Z κ R H)
include ctx

theoremₛ next (base : Base Z ω κ) (P : M.Domain) (succ : M.SuccessorOf H j) :
    ∃ E T, TowerAt_d (pairs Z) κ E T H ∧ KeepsPast_d R H E T ∧ Respects_d P E T H := by
  have jh := succ.predecessor_mem
  obtain ⟨D,U,c,N,_,a,s,sp⟩ := ctx.state _ jh
  obtain rfl := same_successor Z s.2.2.2.2.2.1 succ
  obtain ⟨_,_,p⟩ := s.preferred base.ord P
  obtain ⟨E,_,T,_,_,_,q⟩ := s.step base p.1
  refine ⟨E,T,q.towerAt base s sp,?_,q.respects base s p⟩
  intro i ih V W v
  have ij := (Le_d.pred Z succ).mp ih
  exact (ctx.before v c ij jh).compose (q.keeps s) ⟨_,_,_,s,sp⟩ ij

theoremₛ direct (base : Base Z ω κ) (P : M.Domain)
    (lim : M.IsLimitOrdinal H) (hk : M.mem H κ) :
    ∃ D U, TowerAt_d (pairs Z) κ D U H ∧ KeepsPast_d R H D U ∧ Respects_d P D U H := by
  obtain ⟨E,T,past⟩ := ctx.gather
  have u : TowerUnion Z κ R H E T := ⟨ctx,past,lim⟩
  obtain ⟨θ,p⟩ := u.proper_limit base hk
  obtain ⟨D,N,U,L,q⟩ := p.close base
  have rule := q.respects p P
  obtain ⟨low,⟨_,add⟩,_,sp,t⟩ := q
  obtain ⟨_,_,_,lt,_,_,_,_,cof,_⟩ := p
  exact ⟨D,U,⟨N,L,θ,t,sp⟩,u.keep_after cof lt.1 low add,rule⟩

theoremₛ advance (base : Base Z ω κ) (P : M.Domain) (jh : M.mem j H) (hk : M.mem H κ) :
    ∃ D U, TowerAt_d (pairs Z) κ D U H ∧ KeepsPast_d R H D U ∧ Respects_d P D U H := by
  rcases limit_or_next Z (base.ord.mem hk) jh with lim|⟨_,v⟩
  · exact ctx.direct base P lim hk
  exact ctx.next base P v

end TowerChain

end InfinitaryCombinatorics.Jensen.MorassTwo
