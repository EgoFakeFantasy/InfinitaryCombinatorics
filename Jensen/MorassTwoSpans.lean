import MorassTwoProlong
import MorassTwoInitialMaps

/-! # All left branches between old stages

Keep explicit track of strict growth and availability of each left
branch. Both requirements hold at the start and are preserved by
a simultaneous successor. At a limit they give the inclusions used
to move witnesses to a common earlier row.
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


set_predicate Lefts_d / morassTwoLefts_m (D U i j a b) in M :=
  ⟪a ∈ b ∧ ∀ e, Leg_d(D,a,b,e) → ∃ m, Leg_d(U,i,j,m) ∧ Left_d(D,a,b,e,m)⟫

set_predicate Spans_d / morassTwoSpans_m (D U H) in M :=
  ⟪∀ j ∈ H, ∀ i ∈ j, ∀ a A b B, Cell_d(U,i,a,A) → Cell_d(U,j,b,B) → Lefts_d(D,U,i,j,a,b)⟫

theoremₛ Left_d.multiply (p : Left_d D a b f m) (q : Left_d D b c g n)
    (em : Embedding_d D a b m) (v : Vertical_d D a m n r)
    (st : Stage Z D N) (cn : M.mem c N)
    (e : Leg_d D a c h) (pr : Product_d f g h) : Left_d D a c h r := by
  have ob := st.ord.mem (st.down cn q.1.1)
  have oa := st.ord.mem (st.down cn e.1)
  have sub : M.MemberSubset a b := ob.transitive _ p.1.1
  refine ⟨e,⟨?_,?_,?_⟩,?_⟩
  · exact fun _ l => v.1 _ _ _ (.inr l) (p.2.1.1 _ l) (q.2.1.1 _ (sub _ l))
  · intro i ia x lab
    exact v.2.1 _ _ _ _ _ (.inr ia) lab (p.2.1.1 _ ia)
      (p.2.1.2.1 _ ia _ lab) (q.2.1.2.1 _ (sub _ ia) _ lab)
  · intro j ja i t' leg
    exact v.2.2 _ _ _ _ _ _ _ (.inr ja) leg
      (p.2.1.1 _ (oa.transitive _ ja _ leg.1)) (p.2.1.1 _ ja)
      (p.2.1.2.2 _ ja _ _ leg) (q.2.1.2.2 _ (sub _ ja) _ _ leg)
  intro x z lab xz
  obtain ⟨y,xy,yz⟩ := st.mid cn p.1 q.1 e pr xz
  exact v.2.1 _ _ _ _ _ (.inl rfl) lab em.2.1.1 (p.2.2 _ _ lab xy)
    (q.2.2 _ _ (st.bounds cn q.1 yz).1 yz)

theoremₛ Lefts_d.compose (p : Lefts_d D U i j a b) (q : Lefts_d D U j k b c)
    (st : Stage Z D N) (cn : M.mem c N) (before : Transition_d D U j b)
    (ci : Cell_d U i a A) (tr : Triple_d D U i j k a) : Lefts_d D U i k a c := by
  refine ⟨(st.ord.mem cn).transitive _ q.1 _ p.1,?_⟩
  intro h e
  obtain ⟨f,g,l,m,pr⟩ := st.factor cn p.1 q.1 e
  obtain ⟨x,u,p'⟩ := p.2 f l
  obtain ⟨y,v,q'⟩ := q.2 g m
  obtain ⟨z,r,w⟩ := tr.1 _ _ u v
  exact ⟨z,r,p'.multiply q' (before.map ci u) w st cn e pr⟩

theoremₛ Lefts_d.inclusion (p : Lefts_d D U i j a b)
    (st : Stage Z D N) (bn : M.mem b N)
    (row : Transition_d D U j b) (ci : Cell_d U i a A) :
    ∃ m, Leg_d U i j m ∧ Inclusion_d D a b m := by
  have an' := st.down bn p.1
  obtain ⟨_,_,ca⟩ := st.cell an'
  obtain ⟨e,h,fix⟩ := st.fixed_map (Initial.inclusions st) bn p.1 ca
  obtain ⟨m,r,t'⟩ := p.2 e h
  exact ⟨m,r,t'.inclusion (row.map ci r) st bn fun _ lab => fix _ (st.point an' ca lab)⟩

theoremₛ LowerCopy.spans (cp : LowerCopy Z D E N)
    (oh : M.IsOrdinal H) (n : NarrowLevels_d U H N) (sp : Spans_d D U H) : Spans_d E U H := by
  intro j jh i ij a A b B ci cj
  have an' := n _ (oh.transitive _ jh _ ij) _ _ ci
  have bn := n _ jh _ _ cj
  have pair := sp _ jh _ ij _ _ _ _ ci cj
  refine ⟨pair.1,?_⟩
  intro e leg
  obtain ⟨m,r,t'⟩ := pair.2 e (cp.back.leg bn leg)
  exact ⟨m,r,cp.left an' bn t'⟩

theoremₛ Spans_d.before (sp : Spans_d D U H) (oh : M.IsOrdinal H)
    (add : Append_d U H T b F) (jh : M.mem j H)
    (ij : M.mem i j) (ci : Cell_d T i x A) (cj : Cell_d T j y B) :
    Lefts_d D T i j x y := by
  have left := sp _ jh _ ij _ _ _ _ ((add.1 _ (oh.transitive _ jh _ ij) _ _).mp ci)
    ((add.1 _ jh _ _).mp cj)
  refine ⟨left.1,?_⟩
  intro f e
  obtain ⟨m,r,q⟩ := left.2 _ e
  exact ⟨m,(UpperAppend.before add jh).mpr r,q⟩

theoremₛ Spans_d.successor (sp : Spans_d D U H) (st : Stage Z D N) (bn : M.mem b N)
    (oh : M.IsOrdinal H) (hj : M.SuccessorOf H j) (last : Cell_d U j a A)
    (up : UpperSuccessor_d (pairs Z) κ D U H j a b m L T F)
    (next : M.SuccessorOf L H) (ab : M.mem a b) : Spans_d D T L := by
  obtain ⟨add,s,_,all,_⟩ := up
  have jh := hj.predecessor_mem
  have cj := (add.1 _ jh _ _).mpr last
  have row := s.row next.predecessor_mem add.last
  have pair : Lefts_d D T j H a b := ⟨ab,all⟩
  intro k kl i ik x B y C ci ck
  rcases pred_cases Z next kl with rfl|kh
  · obtain ⟨rfl,rfl⟩ := (add.2 _ _).mp ck
    rcases pred_cases Z hj ik with rfl|ij
    · obtain ⟨rfl,_⟩ := s.1.eq ((KP.successor_isOrdinal (ZF.modelsKP Z) oh next).transitive _
        next.predecessor_mem _ jh) ci cj
      exact pair
    have jl := (KP.successor_isOrdinal (ZF.modelsKP Z) oh next).transitive _ next.predecessor_mem _ jh
    exact (sp.before oh add jh ij ci cj).compose pair st bn (s.row jl cj) ci (row.triple ij jh ci)
  exact sp.before oh add kh ik ci ck

theoremₛ TowerStep_d.spans (step : TowerStep_d (pairs Z) κ D N U H j a i t E K T L b m)
    (old : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ) (sp : Spans_d D U H) :
    Spans_d E T L := by
  obtain ⟨ak,na,_,_,oh,hj,_,⟨_,last⟩,below,_⟩ := old
  obtain ⟨⟨ab,_,kb,ok,d,cp,_⟩,next,⟨_,up⟩,_⟩ := step
  have copy : LowerCopy Z D E N :=
    ⟨KP.successor_isOrdinal (ZF.modelsKP Z) (base.ord.mem ak) na,cp⟩
  exact (copy.spans oh below sp).successor ⟨ok,d⟩ kb.predecessor_mem oh hj last up next ab

end InfinitaryCombinatorics.Jensen.MorassTwo
