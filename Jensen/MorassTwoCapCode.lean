import MorassTwoCap

/-! # Canonical codes for lifted arrows

Use a common space of keys and values for the whole construction.
Specify the three graphs exactly, including keys away from the
source diagram. There is only one code per pair (f,t), which is
needed when bounding the number of arrows on a proper level.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate CapImage_d / morassTwoCapImage_m (a f t i e q) in M :=
  ⟪∃ z u v, Tip_d(i,z,e) ∧ rd_entry0_sat_l(i,u,f) ∧ CapValue_d(a,f,t,z,v) ∧ Tip_d(u,v,q)⟫

open Fine (Graph_d) in
set_predicate CapCode_d / morassTwoCapCode_m (W a b f t m) in M :=
  ⟪∃ L P T, Parts_d(m,L,P,T) ∧ Graph_d(L) ∧ Graph_d(P) ∧ Graph_d(T) ∧
    (∀ i j, rd_entry0_sat_l(i,j,L) ↔ i ∈ W ∧ j ∈ W ∧ CapValue_d(a,f,b,i,j)) ∧
    (∀ z y, rd_entry0_sat_l(z,y,P) ↔ z ∈ W ∧ y ∈ W ∧
      ∃ i x, kpair_sat_l(z,i,x) ∧ CapValue_d(a,f,t,x,y)) ∧
    (∀ z q, rd_entry0_sat_l(z,q,T) ↔ z ∈ W ∧ q ∈ W ∧
      ∃ i j e, Rd_triple_d(z,i,j,e) ∧ CapImage_d(a,f,t,i,e,q))⟫

theoremₛ Space.cap_code (bound : Space D H W K) (Z : M.Models ZF) (a b f t : M.Domain) :
    ∃ m, M.mem m K ∧ CapCode_d W a b f t m := by
  let I := pairs Z
  obtainₛ L, gl, l := ⟪i, j ∈ W | CapValue_d(a,f,b,i,j)⟫ using I
  obtainₛ P, gp, p := ⟪z, y ∈ W | ∃ i x, kpair_sat_l(z,i,x) ∧ CapValue_d(a,f,t,x,y)⟫ using I
  obtainₛ T, gt, q := ⟪z, r ∈ W | ∃ i j e, Rd_triple_d(z,i,j,e) ∧
    CapImage_d(a,f,t,i,e,r)⟫ using I
  obtain ⟨_,mk,h⟩ := bound.pack L P T
    ⟨gl.1,fun _ _ e => ⟨((l _ _).mp e).1,((l _ _).mp e).2.1⟩⟩
    ⟨gp.1,fun _ _ e => ⟨((p _ _).mp e).1,((p _ _).mp e).2.1⟩⟩
    ⟨gt.1,fun _ _ e => ⟨((q _ _).mp e).1,((q _ _).mp e).2.1⟩⟩
  exact ⟨_,mk,L,P,T,h,gl.1,gp.1,gt.1,l,p,q⟩

theoremₛ cap_graph_ext (Z : M.Models ZF) (g : Fine.Graph_d A) (h : Fine.Graph_d B)
    (e : ∀ i j, Rd_entry_d i j A ↔ Rd_entry_d i j B) : A = B :=
  Z.1.eq_of_same_members _ _ fun z =>
    ⟨relation_subset Z g (fun _ _ => (e _ _).mp) z,relation_subset Z h (fun _ _ => (e _ _).mpr) z⟩

theoremₛ CapCode_d.unique (c₀ : CapCode_d W a b f t m) (Z : M.Models ZF)
    (d : CapCode_d W a b f t n) : m = n := by
  obtain ⟨_,_,_,⟨_,e,g⟩,gl,gp,gt,l,p,q⟩ := c₀
  obtain ⟨_,_,_,⟨_,e',g'⟩,hl,hp,ht,l',p',q'⟩ := d
  obtain rfl := cap_graph_ext Z gl hl fun i j => (l i j).trans (l' i j).symm
  obtain rfl := cap_graph_ext Z gp hp fun i j => (p i j).trans (p' i j).symm
  obtain rfl := cap_graph_ext Z gt ht fun i j => (q i j).trans (q' i j).symm
  obtain rfl := kpair_unique_l M Z.1 g g'
  exact kpair_unique_l M Z.1 e e'

theoremₛ CapCode_d.picture (c₀ : CapCode_d W a b f t m) (Z : M.Models ZF)
    (oh : M.IsOrdinal H) (bound : Space D H W K) :
    Picture D H W m (CapValue_d a f b) (fun _ => CapValue_d a f t)
      (fun i _ => CapImage_d a f t i) := by
  obtain ⟨_,_,_,c,_,_,_,l,p,q⟩ := c₀
  let I := pairs Z
  constructor
  · exact fun i j ih => c.level.trans ((l i j).trans
      ⟨fun e => e.2,fun e => ⟨bound.level _ ih,e⟩⟩)
  · intro i x y ih a₀
    obtain ⟨z,d⟩ := I.total i x
    apply (c.point Z d).trans
    apply (p z y).trans
    refine ⟨?_,fun e => ⟨bound.pair _ _ _ ih a₀ d,e.1,i,x,d,e.2⟩⟩
    rintro ⟨_,yw,_,_,d',e⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M d d'
    exact ⟨yw,e⟩
  intro i j e u jh a₀
  obtain ⟨w,w'⟩ := I.total j e
  obtain ⟨z,z'⟩ := I.total i w
  have d : Rd_triple_d z i j e := ⟨w,w',z'⟩
  apply (c.image Z d).trans
  apply (q z u).trans
  refine ⟨?_,fun r => ⟨bound.triple _ _ _ _ (oh.transitive _ jh _ a₀.1) jh a₀ d,
    r.1,i,j,e,d,r.2⟩⟩
  rintro ⟨_,uw,_,_,_,d',r⟩
  obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l d d'
  exact ⟨uw,r⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
