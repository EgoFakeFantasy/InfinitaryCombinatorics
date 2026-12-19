import MorassHistory

/-! # The union of an internal history at a limit ordinal

Each row and all its earlier cells can be checked inside one state.
The same locality applies to straightening and the placement record.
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

theoremₛ History.at_limit (hist : History Z κ G B R h) (lim : M.IsLimitOrdinal h) :
    ∃ D S, Built_d κ G B D S h ∧ Continues_d R h D S := by
  obtain ⟨D,S,d⟩ := gather Z hist.seq.2.1 h
  have past := hist.continues lim d
  have localize (j) (jh : M.mem j h) :
      ∃ E T n, Built_d κ G B E T n ∧ M.mem j n ∧ M.mem n h ∧ Unchanged_d E T D S n := by
    obtain ⟨E,T,n,c,e,b⟩ := hist.states _ jh
    exact ⟨E,T,n,b,e.above b.1,e.below Z lim jh,past _ jh _ _ _ c e⟩
  refine ⟨D,S,⟨lim.1,⟨⟨?_,?_⟩,?_⟩,?_,?_,?_⟩,past⟩
  · intro j jh
    obtain ⟨_,_,_,b,jn,_,u⟩ := localize _ jh
    obtain ⟨w,A,c⟩ := b.2.1.1.cell jn
    exact ⟨w,A,(u.1 _ jn _ _).mpr c⟩
  · intro j jh _ _ _ _ a c
    obtain ⟨_,_,_,b,jn,_,u⟩ := localize _ jh
    exact b.2.1.1.eq jn ((u.1 _ jn _ _).mp a) ((u.1 _ jn _ _).mp c)
  · intro j jh _ _ a
    obtain ⟨_,_,_,b,jn,_,u⟩ := localize _ jh
    exact (b.2.1.row jn ((u.1 _ jn _ _).mp a)).change
      (fun _ ij => u.1 _ (b.1.transitive _ jn _ ij))
  · intro j jh _ _ a
    obtain ⟨_,_,_,b,jn,_,u⟩ := localize _ jh
    exact b.2.2.1 _ jn _ _ ((u.1 _ jn _ _).mp a)
  · rintro j jh i x y ⟨f,m,xy⟩
    obtain ⟨_,_,_,b,jn,_,u⟩ := localize _ jh
    obtain ⟨g,d',e⟩ := b.2.2.2.1 _ jn i x y ⟨f,u.cells.back jn m,xy⟩
    exact ⟨g,u.cells.map jn d',e⟩
  intro i ih
  obtain ⟨_,_,_,b,member,nh,u⟩ := localize _ ih
  exact u.keep b.1 b.book member (lim.1.transitive _ nh)

theoremₛ Depth_d.strict (d : Depth_d i m) (e : Depth_d j n)
    (Z : M.Models ZF) (o : M.IsOrdinal n) (ij : M.mem i j) : M.mem m n := by
  have advance {a b c l} (ab : M.mem a b) (p : M.SuccessorOf c a)
      (q : M.SuccessorOf l b) (ol : M.IsOrdinal l) : M.mem c l := by
    have ob := ol.mem q.predecessor_mem
    apply ordinal_down_l (ZF.modelsKP Z) (KP.successor_isOrdinal (ZF.modelsKP Z)
      (ob.mem ab) p) ol _ q.predecessor_mem
    intro x xc
    rcases pred_cases Z p xc with rfl|xa
    · exact ab
    exact ob.transitive _ ab _ xa
  obtain ⟨_,_,p,s,t⟩ := d
  obtain ⟨_,_,p',s',t'⟩ := e
  have v := o.mem t'.predecessor_mem
  exact advance (advance (advance ij p p' (v.mem s'.predecessor_mem)) s s' v) t t' o

theoremₛ History.next (hist : History Z κ G B R h)
    (base : Base Z ω κ) (s : M.SuccessorOf h i) :
    ∃ n E T, Depth_d h n ∧ Built_d κ G B E T n ∧ Continues_d R h E T := by
  obtain ⟨D,S,m,ci,⟨r,k,p,q,t⟩,b⟩ := hist.states _ s.predecessor_mem
  have rh := same_successor Z p s
  subst r
  obtain ⟨n,_,l⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) b.1
  obtain ⟨E,T,step,old⟩ := b.extend base t l
  refine ⟨n,E,T,⟨k,m,q,t,l⟩,step,?_⟩
  intro j jh F U o c d
  rcases pred_cases Z s jh with rfl|ji
  · obtain ⟨z,iz,a⟩ := ci
    obtain ⟨y,iy,e⟩ := c
    obtain rfl := hist.seq.2.1.2 _ _ _ iz iy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M a e
    have eq := d.eq ⟨h,k,s,q,t⟩ Z
    exact eq.symm ▸ old
  have sub := b.1.transitive _ (d.strict ⟨h,k,s,q,t⟩ Z b.1 ji)
  exact (hist.link _ _ ji s.predecessor_mem _ _ _ _ _ c ci d).comp old sub

end InfinitaryCombinatorics.Jensen.Morass
