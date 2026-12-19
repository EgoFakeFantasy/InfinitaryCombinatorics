import MorassVirtualGaps
import MorassPad

/-! # Synchronized pauses at isolated visits

A comparison below the projected endpoint is fixed at each of its
isolated visits. The first step of the padding then fixes the entire
source, including the higher path.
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

set_predicate RigidSites_d / rigidSites_m (G D h S) in M :=
  ⟪∀ i ∈ h, ∀ x k a, Located_d(S,i,x,k,a) → ¬ CofinalNode_d(G,i,x) →
    ∀ r, Formula.satisfies_isSuccessor_iff(k,r) →
      ∀ v C, Cell_d(D,i,v,C) → RigidPause_d(D,i,r,v)⟫

theoremₛ JumpSite_d.pair_pause (b : JumpSite_d D i k a) (ctx : Stage Z D h)
    (inc : Inclusions_d D h) (hq : Path_d D h q) (hp : Path_d D h p)
    (ka : Rd_entry_d k a q) (e : Ray_d D q p i x y)
    (rigid : ∀ r, M.SuccessorOf k r → ∀ v C, Cell_d D i v C → RigidPause_d D i r v) :
    ∃ r, M.mem r h ∧ M.mem i r ∧ ∃ v C,
      Cell_d D i v C ∧ Pt_d D r v ∧ Rd_entry_d r y p := by
  obtain ⟨r,s,ir,_,v,C,d,_,c,t,dv,u⟩ := b
  have kh := hq.idx ka
  have rk := s.predecessor_mem
  have rh := ctx.down kh rk
  obtain ⟨b,rb⟩ := hq.get rh
  obtain rfl := ctx.uniq kh (hq.edge rk rb ka) u
  obtain ⟨g,m,fix⟩ := ctx.fixed_map inc rh ir c
  have ix := e.1
  obtain rfl := ctx.uniq rh (hq.edge ir ix rb) ⟨g,m,fix _ dv⟩
  obtain ⟨z,rz⟩ := hp.get rh
  obtain ⟨f,mf,xx,yz⟩ := e.2.2.2 _ _ _ ir rb rz
  have yv := ctx.point (ctx.down rh ir) c (ctx.bounds rh mf yz).1
  have zy := ctx.value rh mf yz (rigid _ s _ _ c _ _ mf xx _ yv)
  exact ⟨r,rh,ir,v,C,c,t,zy ▸ rz⟩

theoremₛ ThreadLine.higher_pauses (line : ThreadLine Z G D h S y Q)
    (lim : M.IsLimitOrdinal h) (law : NodeLaws_d G h)
    (sites : SplitSites_d G D h S) (rigid : RigidSites_d G D h S)
    (inc : Inclusions_d D h) (hp : Path_d D h p)
    (mq : M.mem q Q) (qp : Below_d D q p) : Pauses_d D h p := by
  obtain ⟨z,zy,q₀⟩ := line.read mq
  obtain ⟨j,_,_,ray⟩ := qp
  intro t th
  obtain ⟨s,sh,ts,js⟩ := higher Z lim th (q₀.1.idx ray.1)
  obtain ⟨i,ih,si,x,e,iso⟩ := (line.nodes.2.2 _ zy).1.isolated Z law line.ord sh
  obtain ⟨k,a,v⟩ := line.prep.2.2.2 _ ih _ _ e
  have ka := q₀.2 _ _ ⟨i,ih,x,e,v⟩
  obtain ⟨_,ib⟩ := q₀.1.get ih
  obtain ⟨d,id⟩ := hp.get ih
  have u := ray.later line.toStage q₀.1 hp (line.earlier ih si js) ib id
  obtain ⟨r,rh,ir,w,C,c,b,rd⟩ := (sites _ ih _ _ _ v iso).pair_pause line.toStage
    inc q₀.1 hp ka u (rigid _ ih _ _ _ v iso)
  exact ⟨i,ih,line.earlier ih si ts,r,rh,ir,w,C,d,c,b,id,rd⟩

end InfinitaryCombinatorics.Jensen.Morass
