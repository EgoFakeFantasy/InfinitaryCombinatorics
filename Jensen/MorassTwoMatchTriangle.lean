import MorassTwoMatchFork

/-! # Assembling the successor projection across every earlier row

Exactness is stable under concatenation. We use both directions of the
triangle laws, so for each strict graph in the prescribed diagram there
is a realization even when its source is far below the new row.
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


theoremₛ graph_product_unique (Z : M.Models ZF)
    (p : Arrow_d a b f) (q : Arrow_d b c g) (r : Arrow_d a c h) (r' : Arrow_d a c t)
    (u : Product_d f g h) (v : Product_d f g t) : h = t := by
  refine graph_eq Z r.fn r'.fn ?_
  intro x y y' xy xy'
  obtain ⟨_,e⟩ := p.get (r.fn.bound_l xy).1
  obtain ⟨_,d⟩ := q.get (p.fn.bound_l e).2
  exact (r.eq xy (u _ _ _ e d)).trans (r'.eq (v _ _ _ e d) xy')

theoremₛ Matches.triangle (left : Matches M T V i j a b) (right : Matches M T V j k b c)
    (st : Stage Z V J) (kj : M.mem k J) (vi : Cell_d V i a A) (vk : Cell_d V k c C)
    (ij : M.mem i j) (jk : M.mem j k) (ci : Cell_d T i a X) (cj : Cell_d T j b Y)
    (ri : Transition_d E T j b) (rk : Transition_d E T k c)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (oc : M.IsOrdinal c) :
    Matches M T V i k a c := by
  have tri := rk.triple ij jk ci
  intro h
  constructor
  · intro mh
    obtain ⟨f,g,p,q,r⟩ := st.factor kj ij jk mh
    obtain ⟨l,u,x⟩ := (left _).mp p
    obtain ⟨m,v,y⟩ := (right _).mp q
    obtain ⟨n,w,t⟩ := tri.1 _ _ u v
    have em := rk.map ci w
    obtain ⟨_,z⟩ := em.level_map Z oa oc
    obtain rfl := graph_product_unique Z x.arrow y.arrow (st.arrow kj vi vk mh) z.arrow r
      (x.product y z em t)
    exact ⟨_,w,z⟩
  rintro ⟨n,w,z⟩
  obtain ⟨l,m,u,v,t⟩ := tri.2 _ w
  obtain ⟨_,x⟩ := (ri.map ci u).level_map Z oa ob
  obtain ⟨_,y⟩ := (rk.map cj v).level_map Z ob oc
  obtain ⟨_,mh,r⟩ := st.compose kj ((left _).mpr ⟨_,u,x⟩) ((right _).mpr ⟨_,v,y⟩)
  obtain rfl := graph_product_unique Z x.arrow y.arrow (st.arrow kj vi vk mh) z.arrow r
    (x.product y z (rk.map ci w) t)
  exact mh

theoremₛ Projects_d.before_append (v : Projects_d U V H) (oh : M.IsOrdinal H)
    (add : Append_d U H T b F) (jh : M.mem j H) (ij : M.mem i j)
    (ci : Cell_d T i u B) (cj : Cell_d T j a A) : Matches M T V i j u a := by
  intro f
  have ih := oh.transitive _ jh _ ij
  rw [v.2.2 _ jh _ ij _ _ _ _ ((add.1 _ ih _ _).mp ci) ((add.1 _ jh _ _).mp cj) f]
  exact ⟨fun ⟨_,m,l⟩ => ⟨_,(UpperAppend.before add jh).mpr m,l⟩,
    fun ⟨_,m,l⟩ => ⟨_,(UpperAppend.before add jh).mp m,l⟩⟩

theoremₛ Matches.append (last : Matches M T V j H a b) (st : Stage Z V J)
    (hj : M.SuccessorOf H j) (hl : M.mem H J) (vh : Cell_d V H b B)
    (next : M.SuccessorOf L H) (src : Cell_d U j a C)
    (view : Projects_d U V H) (add : Append_d U H T b F) (s : Stages_d E T L) :
    Projects_d T V L := by
  have oh := st.ord.mem hl
  have jh := hj.predecessor_mem
  have tl := next.predecessor_mem
  have jl := (KP.successor_isOrdinal (ZF.modelsKP Z) oh next).transitive _ tl _ jh
  have cj := (add.1 _ jh _ _).mpr src
  have sub : M.MemberSubset L J := by
    intro i il
    rcases pred_cases Z next il with rfl|ih
    · exact hl
    exact st.down hl ih
  refine ⟨⟨fun _ il => st.cell (sub _ il),fun _ il => st.diag.1.2 _ (sub _ il)⟩,?_,?_⟩
  · intro k kl u A ck
    rcases pred_cases Z next kl with rfl|kh
    · obtain ⟨rfl,_⟩ := (add.2 _ _).mp ck
      exact ⟨_,vh⟩
    exact view.2.1 _ kh _ _ ((add.1 _ kh _ _).mp ck)
  intro k kl i ik u A v X ci ck
  rcases pred_cases Z next kl with rfl|kh
  · obtain ⟨rfl,_⟩ := (add.2 _ _).mp ck
    rcases pred_cases Z hj ik with rfl|ij
    · obtain ⟨rfl,_⟩ := s.1.eq jl ci cj
      exact last
    obtain ⟨_,vi⟩ := view.2.1 _ ik _ _ ((add.1 _ ik _ _).mp ci)
    have il := (KP.successor_isOrdinal (ZF.modelsKP Z) oh next).transitive _ tl _ ik
    exact (view.before_append oh add jh ij ci cj).triangle last st hl vi vh ij jh ci cj
      (s.row jl cj) (s.row tl add.last) (s.ord il ci) (s.ord jl cj) (s.ord tl add.last)
  exact view.before_append oh add kh ik ci ck

end InfinitaryCombinatorics.Jensen.MorassTwo
