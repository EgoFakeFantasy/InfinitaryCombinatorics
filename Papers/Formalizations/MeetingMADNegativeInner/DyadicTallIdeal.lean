import Formalizations.MeetingMADNegativeInner.DyadicRowSplit
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w K W X : M.Domain}

/-- The literal canonical grid is an actual countably infinite set. -/
theorem dyadic_grid_countably_infinite (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W) :
    M.Equinumerous pairs w W := by
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct zf pairs w w
  have wp : M.MemberSubset W P := by
    intro p hp
    obtain ⟨i,a,iw,aw,pa⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p hp
    exact (prod p).mpr ⟨i,iw,a,aw,pa⟩
  have Ww := CantorMass.trans Z (CantorMass.inc Z wp)
    (ZF.countable_product_l pairs zf hw (CantorMass.refl Z w) (CantorMass.refl Z w) prod)
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  -- The zero point of every finite row exists because its powerset is
  -- nonempty, including the zero-th row.
  have nonzero i k (ik : Entry_d M i k K) : M.mem o k := by
    obtain ⟨Q,pow,c⟩ := grid.2.1 i k ik
    obtain ⟨F,b⟩ := c.2
    obtain ⟨a,ak,_⟩ := b.2 o ((pow o).mpr (fun x hx => (empty x hx).elim))
    rcases KP.ordinal_trichotomy_l kp (hw.members_areOrdinals kp o ho) c.1.1 with e | h | h
    · exact (empty a (e.symm ▸ ak)).elim
    · exact h
    · exact (empty k h).elim
  obtainₛ F,fn,law := ⟪i ∈ w ↦ p ∈ W | kpair_sat_l(p,i,o)⟫ using pairs
  case total => exact fun i _ => pairs.total i o
  case unique => exact fun _ _ _ _ h h' => kpair_unique_l M Z.1 h h'
  case bound =>
    intro i p iw pa
    obtain_dep ⟨k,_,ik⟩ := grid.1.2.2 i iw
    exact (grid.2.2 p).mpr ⟨i,iw,k,o,ik,nonzero i k ik,pa⟩
  have wW : M.CardinalLessOrEqual pairs w W := ⟨F,fn,fun i j p ip jp =>
    (kpair_injective_l M ((law i p).mp ip).2 ((law j p).mp jp).2).1⟩
  exact ZF.equinumerous_of_cardinalLessOrEqual zf pairs wW Ww

variable (M : Structure.{u}) in
set_predicate LeastGridPoint_d / leastGridPoint_m (X p) in M :=
  ⟪∃ i a, kpair_sat_l(p,i,a) ∧ ∀ q ∈ X, ∀ b, kpair_sat_l(q,i,b) → ¬ b ∈ a⟫

/-- The small subset selecting the least point in each nonempty row
is still infinite whenever the source subset is infinite. -/
theorem dyadic_grid_tall (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (sub : M.MemberSubset X W) (inf : ¬ Finite_d pairs w X) :
    ∃ Y, M.MemberSubset Y X ∧ ¬ Finite_d pairs w Y ∧ DyadicSmall_d pairs w K W Y := by
  classical
  obtainₛ Y,hY := ⟪p ∈ X | leastGridPoint_sat_l(X,p)⟫
  have yx : M.MemberSubset Y X := fun p hp => ((hY p).mp hp).1
  have yw : M.MemberSubset Y W := fun p hp => sub p (yx p hp)
  have everyRow {p i a} (px : M.mem p X) (pa : KPair_d M p i a) :
      ∃ q b, M.mem q Y ∧ KPair_d M q i b := by
    obtain ⟨j,jw,k,a',jk,ak,pa'⟩ := (grid.2.2 p).mp (sub p px)
    obtain ⟨ej,ea⟩ := kpair_injective_l M pa' pa
    subst j
    subst a'
    obtain ⟨R,hR⟩ := dyadic_section_exists Z X i k
    let ord := hw.members_areOrdinals kp k (grid.1.output_mem_of_pairMember jk)
    obtain ⟨b,br,least⟩ := ord.wellOrder.least R (fun a ha => ((hR a).mp ha).1)
      ⟨a,(hR a).mpr ⟨ak,p,px,pa⟩⟩
    obtain ⟨bk,q,qx,qb⟩ := (hR b).mp br
    refine ⟨q,b,(hY q).mpr ⟨qx,i,b,qb,fun z zx c zc => ?_⟩,qb⟩
    obtain ⟨j,jw,k',c',jk',ck,zc'⟩ := (grid.2.2 z).mp (sub z zx)
    obtain ⟨ej,ec⟩ := kpair_injective_l M zc' zc
    subst j
    subst c'
    have ek := grid.1.1.2 i k' k jk' jk
    subst k'
    intro cb
    rcases least c ((hR c).mpr ⟨ck,z,zx,zc⟩) with eq | bc
    · exact KP.mem_irrefl_d kp b ((Z.1.eq_of_same_members b c eq).symm ▸ cb)
    · exact KP.mem_irrefl_d kp b ((ord.mem bk).transitive c cb b bc)
  have small : DyadicSmall_d pairs w K W Y := by
    apply dyadic_small_one_per_row Z hw yw
    intro i a b p q py qy pa qb
    obtain ⟨_,j,a',pa',minp⟩ := (hY p).mp py
    obtain ⟨_,j',b',qb',minq⟩ := (hY q).mp qy
    obtain ⟨ej,ea⟩ := kpair_injective_l M pa' pa
    obtain ⟨ej',eb⟩ := kpair_injective_l M qb' qb
    subst j
    subst a'
    subst j'
    subst b'
    obtain ⟨_,_,_,aw,pCode⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p (yw p py)
    obtain ⟨_,_,_,bw,qCode⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 q (yw q qy)
    have aw' := (kpair_injective_l M pCode pa).2 ▸ aw
    have bw' := (kpair_injective_l M qCode qb).2 ▸ bw
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 aw' bw' with eq | ab | ba
    · exact eq
    · exact (minq p (yx p py) a pa ab).elim
    · exact (minp q (yx q qy) b qb ba).elim
  refine ⟨Y,yx,fun fin => ?_,small⟩
  obtainₛ R,hR := ⟪i ∈ w | ∃ p ∈ Y, ∃ a, kpair_sat_l(p,i,a)⟫
  obtainₛ F,fn,law := ⟪p ∈ Y ↦ i ∈ R | ∃ a, kpair_sat_l(p,i,a)⟫ using pairs
  case total =>
    intro p py
    obtain ⟨i,a,_,_,pa⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p (yw p py)
    exact ⟨i,a,pa⟩
  case unique =>
    rintro p _ i j ⟨a,pa⟩ ⟨b,pb⟩
    exact (kpair_injective_l M pa pb).1
  case bound =>
    rintro p i py ⟨a,pa⟩
    obtain ⟨j,b,jw,_,pb⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p (yw p py)
    exact (hR i).mpr ⟨(kpair_injective_l M pb pa).1 ▸ jw,p,py,a,pa⟩
  have onto : M.IsSetSurjectiveOnto pairs F Y R := by
    intro i ir
    obtain ⟨_,p,py,a,pa⟩ := (hR i).mp ir
    exact ⟨p,py,(law p i).mpr ⟨py,a,pa⟩⟩
  have Rfin := ZF.finite_image_l pairs zf hw fin fn onto
  obtain ⟨t,ht,Rt⟩ := ZF.finite_nat_bound_l pairs zf hw Rfin (fun i ir => ((hR i).mp ir).1)
  exact inf (dyadic_bounded_rows_finite Z hw ht grid sub (by
    intro p i a px pa
    obtain ⟨q,b,qy,qb⟩ := everyRow px pa
    obtain ⟨j,b',jw,_,qb'⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 q (yw q qy)
    have iw := (kpair_injective_l M qb' qb).1 ▸ jw
    exact Rt i ((hR i).mpr ⟨iw,q,qy,b,qb⟩)))

/-- The small subsets form an actual nonprincipal ideal base. Properness
is proved separately by the uniform mass lower bound. -/
theorem dyadic_ideal_base (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W) :
    ∃ J, Id_base_d W J ∧ Id_nonprincipal_d W J ∧
      (∀ X, M.mem X J ↔ DyadicSmall_d pairs w K W X) ∧
      ∀ X, M.MemberSubset X W → ¬ Finite_d pairs w X → ∃ Y, M.MemberSubset Y X ∧
        ¬ Finite_d pairs w Y ∧ M.mem Y J := by
  obtainₛ J,hJ := ⟪X ∈ 𝒫(W) | dyadicSmall_sat_l(w,K,W,X)⟫ using pairs
  have law X : M.mem X J ↔ DyadicSmall_d pairs w K W X := by
    exact ⟨fun h => ((hJ X).mp h).2,fun h => (hJ X).mpr ⟨h.1,h⟩⟩
  refine ⟨J,⟨fun X hx => ((law X).mp hx).1,?_,?_,?_⟩,?_,law,?_⟩
  · obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
    exact ⟨o,empty,(law o).mpr (dyadic_small_finite Z hw (fun x hx => (empty x hx).elim)
      (ZF.finite_empty_l pairs zf hw empty))⟩
  · intro X Y hx sub
    exact (law Y).mpr (dyadic_small_downward Z X Y ((law X).mp hx) sub)
  · intro X Y hx hy
    obtain_dep ⟨U,hu⟩ := KP.exists_unionOfTwo kp X Y
    exact ⟨U,(law U).mpr (dyadic_small_union Z hw grid hu ((law X).mp hx) ((law Y).mp hy)),hu⟩
  · intro p pw
    obtainₛ S,hS := ⟪{p}⟫
    obtain_dep ⟨o,empty,ho⟩ := hw.1.1
    obtain_dep ⟨s,succ,hs⟩ := hw.1.2 o ho
    have fin : Finite_d pairs w S := ⟨s,hs,by
      obtainₛ F,fn,read := ⟪x ∈ S ↦ y ∈ s | y = o⟫ using pairs
      case bound => exact fun _ _ _ e => e.symm ▸ succ.predecessor_mem
      exact ⟨F,fn,fun a b v av bv => ((hS a).mp (fn.input_mem_of_pairMember av)).trans
        ((hS b).mp (fn.input_mem_of_pairMember bv)).symm⟩⟩
    exact ⟨S,(law S).mpr (dyadic_small_finite Z hw
      (fun x hx => ((hS x).mp hx).symm ▸ pw) fin),hS⟩
  · intro X sub inf
    obtain ⟨Y,ys,inf',small⟩ := dyadic_grid_tall Z hw grid sub inf
    exact ⟨Y,ys,inf',(law Y).mpr small⟩

end Formalizations.MeetingMADNegativeInner
