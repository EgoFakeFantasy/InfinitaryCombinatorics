import MorassTwoRequests
import MorassTwoExtension
import MorassTwoPauses

/-! # Splitting a prescribed branch at a free successor

At index i+1 the comparison construction has already finished the row
i+2. It allows an arbitrary cut for the split to i+3. If i is a limit,
lift the requested point to i+2 and use its image as the cut. Otherwise
choose the minimum so the step is a rigid pause.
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

set_predicate Served_d / morassTwoServed_m (T D h) in M :=
  ⟪∀ i k m, Formula.satisfies_isSuccessor_iff(h,i) →
    Formula.satisfies_isSuccessor_iff(k,h) → Formula.satisfies_isSuccessor_iff(m,k) →
    (Formula.satisfies_isLimitOrdinal_iff(i) →
      ∀ x u, Cell_d(T,i,x,u) → x ∈ k → Label_d(D,x,u) →
        ∃ v, Critical_d(D,k,v) ∧ Edge_d(D,x,u,k,v)) ∧
    (¬ Formula.satisfies_isLimitOrdinal_iff(i) → Reset_d(D,k,m))⟫

theoremₛ match_pred (Z : M.Models ZF) (o : M.IsOrdinal h) (p : M.SuccessorOf h i)
    (q : M.SuccessorOf h j) : i = j := by
  rcases pred_cases Z q p.predecessor_mem with rfl|ij
  · rfl
  rcases pred_cases Z p q.predecessor_mem with rfl|ji
  · rfl
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((o.mem p.predecessor_mem).transitive _ ji _ ij)).elim

private theoremₛ choose_cut (jobs : Requests θ T) (st : Stage Z D m) (km : M.mem k m)
    (c : Cell_d D k w A) (i : M.Domain) :
    ∃ v, M.mem v w ∧
      (M.IsLimitOrdinal i → ∀ x u, Cell_d T i x u → M.mem x k →
        Label_d D x u → Edge_d D x u k v) ∧
      (¬ M.IsLimitOrdinal i → ∀ z, M.mem z w → ¬ M.mem z v) := by
  obtain ⟨a,aw,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) (st.row km c).2.1
  by_cases yes : M.IsLimitOrdinal i ∧
      ∃ x u, Cell_d T i x u ∧ M.mem x k ∧ Label_d D x u
  · obtain ⟨lim,x,u,r,xk,l⟩ := yes
    obtain ⟨_,g,m',_⟩ := st.reaches km _ xk _ ⟨_,_,c,aw⟩
    obtain ⟨v,uv⟩ := st.get km m' l
    obtain ⟨_,_,e,vw⟩ := (st.bounds km m' uv).2
    obtain ⟨rfl,rfl⟩ := st.diag.1.eq km e c
    refine ⟨v,vw,?_,fun no => (no lim).elim⟩
    intro _ y z s _ _
    obtain ⟨rfl,rfl⟩ := jobs.unique r s
    exact ⟨g,m',uv⟩
  exact ⟨a,aw,fun lim x u r xk l => (yes ⟨lim,x,u,r,xk,l⟩).elim,fun _ => min⟩

theoremₛ serve (jobs : Requests θ T) (b : Built_d θ G B D S m)
    (base : Base Z ω θ) (p : M.SuccessorOf h i) (q : M.SuccessorOf k h)
    (s : M.SuccessorOf m k) (t : M.SuccessorOf n m) :
    ∃ E V, Built_d θ G B E V n ∧ Unchanged_d D S E V m ∧ Served_d T E h := by
  have st := b.stage Z
  have km := s.predecessor_mem
  obtain ⟨w,A,c⟩ := st.cell km
  obtain ⟨d,dw,hit,min⟩ := choose_cut jobs st km c i
  obtain ⟨E,_,_,g,app,stage,width,straight,map,fix,jump,_⟩ :=
    st.successor base s t b.2.2.1 c dw
  obtain ⟨V,read⟩ := clip_positions Z S m
  have same : Unchanged_d D S E V m :=
    ⟨app.1,fun _ l _ _ _ => (read _ _ _ _).trans (and_iff_right l)⟩
  have old := (app.1 _ km _ _).mpr c
  refine ⟨E,V,⟨stage.ord,stage.diag,width,straight b.2.2.2.1,?_⟩,same,?_⟩
  · intro j jn
    rcases pred_cases Z t jn with rfl|jm
    · exact ⟨fun h => (succ_nonlimit Z s h).elim,fun _ _ _ e =>
        (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((read _ _ _ _).mp e).1).elim⟩
    exact same.keep b.1 b.book jm (stage.ord.transitive _ t.predecessor_mem)
  intro j l r p' q' s'
  obtain rfl := match_pred Z ((b.1.mem km).mem q.predecessor_mem) p p'
  obtain rfl := same_successor Z q q'
  obtain rfl := same_successor Z s s'
  refine ⟨?_,fun no => ⟨s,w,A,old,stage.rigid_pause t.predecessor_mem s old dw
    (min no) map jump⟩⟩
  rintro lim x u req xk ⟨_,_,a,y⟩
  have l : Label_d D x u :=
    ⟨_,_,(app.1 _ (st.down km xk) _ _).mp a,y⟩
  obtain ⟨f,⟨_,_,_,cell,e⟩,uv⟩ := hit lim _ _ req xk l
  exact ⟨d,⟨m,w,A,g,w,s,old,dw,map,fix,jump,KP.mem_irrefl_d (ZF.modelsKP Z) _⟩,
    f,⟨xk,_,_,(app.1 _ km _ _).mpr cell,e⟩,uv⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
