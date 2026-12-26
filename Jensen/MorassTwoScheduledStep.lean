import MorassTwoServe

/-! # Keeping scheduled splits in unions of histories

The obligation at h only inspects cells strictly before h+3.
It survives restriction to that domain and every later extension.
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

theoremₛ Copies_d.leg (copy : Copies_d n D E) (jn : M.mem j n)
    (leg : Map_d D i j g) : Map_d E i j g := by
  obtain ⟨ij,w,A,c,e⟩ := leg
  exact ⟨ij,w,A,(copy _ jn _ _).mpr c,e⟩

theoremₛ Copies_d.back (copy : Copies_d n D E) : Copies_d n E D :=
  fun _ m _ _ => (copy _ m _ _).symm

theoremₛ Copies_d.reset (copy : Copies_d n D E) (kn : M.mem k n) (mn : M.mem m n)
    (s : Reset_d D k m) : Reset_d E k m := by
  obtain ⟨r,w,A,c,f⟩ := s
  exact ⟨r,w,A,(copy _ kn _ _).mpr c,fun _ _ l => f _ _ (copy.back.leg mn l)⟩

theoremₛ Copies_d.critical (copy : Copies_d n D E) (Z : M.Models ZF)
    (kn : M.mem k n) (mn : M.mem m n) (s : M.SuccessorOf m k)
    (crit : Critical_d D k v) : Critical_d E k v := by
  obtain ⟨j,w,A,g,y,s',c,l,map,fix,e,o⟩ := crit
  obtain rfl := same_successor Z s s'
  exact ⟨_,w,A,g,y,s,(copy _ kn _ _).mpr c,l,copy.leg mn map,fix,e,o⟩

theoremₛ Served_d.copy (served : Served_d T D h) (Z : M.Models ZF)
    (dep : Depth_d h n) (o : M.IsOrdinal n) (copy : Copies_d n D E) : Served_d T E h := by
  intro i k m a b c
  obtain ⟨k',m',b',c',t⟩ := dep
  obtain rfl := same_successor Z b b'
  obtain rfl := same_successor Z c c'
  have mn := t.predecessor_mem
  have kn := o.transitive _ mn _ c.predecessor_mem
  obtain ⟨hit,stop⟩ := served _ _ _ a b c
  refine ⟨?_,fun no => copy.reset kn mn (stop no)⟩
  rintro lim x u req xk ⟨_,_,l,ux⟩
  have label : Label_d D x u :=
    ⟨_,_,(copy _ (o.transitive _ kn _ xk) _ _).mp l,ux⟩
  obtain ⟨v,d,g,map,y⟩ := hit lim _ _ req xk label
  exact ⟨v,copy.critical Z kn mn c d,g,copy.leg kn map,y⟩

theoremₛ advance_served (jobs : Requests θ T) (hist : History Z θ G B R h)
    (base : Base Z ω θ) (sys : ComparisonSystem_d θ μ B G) (ht : M.mem h θ) :
    ∃ n E V, Depth_d h n ∧ Built_d θ G B E V n ∧ Continues_d R h E V ∧ Served_d T E h := by
  by_cases next : ∃ i, M.SuccessorOf h i
  · obtain ⟨i,s⟩ := next
    obtain ⟨D,S,m,ci,⟨r,k,p,q,t⟩,b⟩ := hist.states _ s.predecessor_mem
    obtain rfl := same_successor Z s p
    obtain ⟨n,_,l⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) b.1
    obtain ⟨E,V,step,old,done⟩ := serve jobs b base s q t l
    refine ⟨n,E,V,⟨k,m,q,t,l⟩,step,?_,done⟩
    intro j jh F U o c d
    rcases pred_cases Z s jh with rfl|ji
    · obtain ⟨z,iz,a⟩ := ci
      obtain ⟨y,iy,e⟩ := c
      obtain rfl := hist.seq.2.1.2 _ _ _ iz iy
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M a e
      exact (d.eq ⟨h,k,s,q,t⟩ Z).symm ▸ old
    have sub := b.1.transitive _ (d.strict ⟨h,k,s,q,t⟩ Z b.1 ji)
    exact (hist.link _ _ ji s.predecessor_mem _ _ _ _ _ c ci d).comp old sub
  obtain ⟨n,E,V,d,b,c⟩ := hist.advance base sys ht
  exact ⟨n,E,V,d,b,c,fun i _ _ s => (next ⟨i,s⟩).elim⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
