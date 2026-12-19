import TowerPairBounds
import TowerBalanced

/-! A high color contradicts simultaneous overshooting. This closes the asymmetric cut. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w
local_alias "sub" => M.MemberSubset

open Pairs

private theoremₛ collision (hw : M.IsOmega w) (ht : inf t) (tu : fe t u) (us : fe u s)
    (px : Paths M H X) (paths : Paths M H R) (color : Colors pairs p κ C)
    (down : Down pairs w s p R κ e) (limit : Bounded pairs w u p X C e R)
    (hj : M.mem j p) (ij : M.mem i j) (cl : Seen_d M C j i l) (kl : sub k l)
    (ka : ent k a e) (first : Over_d pairs w t X R i a) (second : Over_d pairs w t X R j a) :
    False := by
  change along t (fun n => ∃ x r, Node_d M X i n x ∧ Node_d M R a n r ∧ M.mem r x) at first
  change along t (fun n => ∃ y r, Node_d M X j n y ∧ Node_d M R a n r ∧ M.mem r y) at second
  obtain_dep ⟨l',hl',cl'⟩ := color.label i j hj ij
  have eq := color.single j i l' l cl' cl
  subst l'
  obtain_dep ⟨b,_,lb⟩ := down.fn.2.2 l hl'
  have le : Under pairs w s (Node_d M R b) (Node_d M R a) := down.le k l a b kl ka lb
  have high := Under.restrict Z hw le (fe_subset_trans_l pairs zf hw tu us)
  have low := Along.restrict Z hw (limit i j hj ij) tu
  obtain_dep ⟨n,_,⟨⟨x,r,xi,ra,rx⟩,y,r',yj,r'a,ry⟩,⟨c,d,cb,da,cd⟩,
    x',y',z,xi',yj',price,small⟩ := Along.live Z ht
      (Along.both Z hw (Along.both Z hw first second) (Along.both Z hw high low))
  have ez := price_single Z color down paths price (show Price_d M C e R i j n c from ⟨l,b,cl,lb,cb⟩)
  have ex := px.unique i n x' x xi' xi
  have ey := px.unique j n y' y yj' yj
  have er := paths.unique a n r' r r'a ra
  have ed := paths.unique a n d r da ra
  subst z x' y' r' d
  exact KP.mem_irrefl_d kp r (cd r (small.elim (fun xc => xc r rx) (fun yc => yc r ry)))

/-- If none of the paths interpolates, every vertex overshoots an
endpoint on the coinitial sequence. The relation of all such witnesses
is internal. No external choice of a function on p enters the coloring. -/
theoremₛ asymmetric (hw : M.IsOmega w) (pn : PAt_d pairs w p) (closed : Closed pairs w p)
    (hs : inf s) (mark : Markers pairs w p A H) (paths : Paths M H R)
    (cross : Cross pairs w s p A R) (big : M.IsInfiniteCardinal pairs w κ)
    (lt : M.mem κ p) (down : Down pairs w s p R κ e) : Interpolates pairs w s p A R := by
  obtain_dep ⟨C,color⟩ := colors Z hw pn.1 big lt
  obtain_dep ⟨u,X,hu,us,px,above,limit⟩ :=
    Pairs.bounds Z hw pn closed hs mark paths color down cross
  obtain_dep ⟨t,ht,tu,compare⟩ := compare_paths Z hw pn closed hu mark.width px paths above
    (Cross.restrict Z hw cross us)
  have ts := fe_subset_trans_l pairs zf hw tu us
  apply Classical.byContradiction
  intro no
  obtainₛ Y,box := ⟪p × κ⟫ using pairs
  obtainₛ T,cut := ⟪z ∈ Y | ∃ i k a, kpair_sat_l(z,i,k) ∧ entry_sat_l(k,a,e) ∧
    over_sat_l(w,t,X,R,i,a)⟫ using pairs
  have hit i (hi : M.mem i p) : ∃ k, M.mem k κ ∧ ent i k T := by
    apply Classical.byContradiction
    intro miss
    apply no
    apply Interpolates.of_refinement Z hw ts
    apply use_path Z hw ht mark.width px (i := i)
      (fun j hj => Under.restrict Z hw (above j i hj hi) tu)
    intro j hj
    obtain_dep ⟨k,a,ka,aj⟩ := down.co j hj
    have le : Under pairs w s (Node_d M R a) (Node_d M R j) := aj
    apply le_trans Z hw paths (j := a) _ (Under.restrict Z hw le ts)
    apply (compare i a hi (down.fn.output_mem_of_pairMember ka)).resolve_right
    intro over
    have hk := down.fn.input_mem_of_pairMember ka
    obtain_dep ⟨z,ik⟩ := (pairs).total i k
    exact miss ⟨k,hk,z,ik,(cut z).mpr ⟨(box z).mpr ⟨i,hi,k,hk,ik⟩,i,k,a,ik,ka,over⟩⟩
  have read i k (ik : ent i k T) : ∃ a, ent k a e ∧ Over_d pairs w t X R i a := by
    obtain_dep ⟨z,pr,hz⟩ := ik
    obtain_dep ⟨_,j,b,a,pr',ba,over⟩ := (cut z).mp hz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
    exact ⟨a,ba,over⟩
  obtain_dep ⟨i,j,k,l,_,hj,ij,_,ik,jk,cl,kl⟩ := color.collide T hit
  obtain_dep ⟨a,ka,first⟩ := read i k ik
  obtain_dep ⟨b,kb,second⟩ := read j k jk
  have eq := down.fn.1.2 k b a kb ka
  subst b
  exact collision Z hw ht tu us px paths color down limit hj ij cl kl ka first second

theoremₛ interpolate (hw : M.IsOmega w) (pn : PAt_d pairs w p) (closed : Closed pairs w p)
    (hs : inf s) (mark : Markers pairs w p A H) (paths : Paths M H R)
    (cross : Cross pairs w s p A R) : Interpolates pairs w s p A R := by
  obtain_dep ⟨t,ht,ts,total⟩ := linearly_order Z hw pn closed hs mark.width paths cross
  have above := Cross.restrict Z hw cross ts
  apply Interpolates.of_refinement Z hw ts
  obtain_dep ⟨κ,e,kc,small,down⟩ := descending Z hw pn paths total
  rcases small with eq | lt
  · subst κ
    exact balanced Z hw pn closed ht mark paths above down
  rcases KP.ordinal_trichotomy_l kp kc.1 (hw.isOrdinal kp) with eq | kw | wk
  · subst κ
    exact asymmetric Z hw pn closed ht mark paths above ⟨kc,self_card Z w⟩ lt down
  · exact finite_end Z hw pn ht mark paths above kw down
  exact asymmetric Z hw pn closed ht mark paths above
    ⟨kc,ZF.exists_inclusionInjection zf pairs (kc.1.transitive.memberSubset wk)⟩ lt down

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
