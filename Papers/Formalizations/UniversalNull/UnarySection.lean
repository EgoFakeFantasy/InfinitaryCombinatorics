import Formalizations.UniversalNull.UnaryAdmissible
import Formalizations.UniversalNull.RelativeDensity
import Formalizations.UniversalNull.PrefixSections

/-! Passing between a measurable subset of the coded input and its
individual key sections, including the exceptional null singleton. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w

theoremₛ pull_member (hw : M.IsOmega w) (py : pow P w) (hn : M.mem n w)
    (sub : M.MemberSubset Y P) (pull : Pull_d pairs w P n a Y X)
    (hx : M.mem x P) (hy : M.mem y P) (xy : Attach_d pairs w n a x y) :
    M.mem x X ↔ M.mem y Y := by
  refine ⟨?_,fun h => (pull x).mpr ⟨hx,y,h,xy⟩⟩
  intro h
  obtain_dep ⟨_,v,hv,xv⟩ := (pull x).mp h
  exact unique Z hw py hn (sub v hv) hy xv xy ▸ hv

theoremₛ pull_meas (hw : M.IsOmega w) (py : pow P w) (hn : M.mem n w)
    (meas : Meas_d pairs w P Y) (pull : Pull_d pairs w P n a Y X) :
    Meas_d pairs w P X := by
  refine ⟨fun x h => ((pull x).mp h).1,?_⟩
  intro r hr
  obtain_dep ⟨l,nr,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n ((hw.isOrdinal kp).mem hr)
  obtain_dep ⟨U,C,err,cl,out⟩ := meas.2 l (ZF.ordinalAddition_mem_omega zf pairs hw hn hr nr)
  obtain_dep ⟨V,pv⟩ := pull_exists Z w P n a U
  obtain_dep ⟨D,pd⟩ := pull_exists Z w P n a C
  refine ⟨V,D,⟨pull_open Z hw py hn pv err.1,pull_light Z hw py hn hr nr err.1.1 pv err.2⟩,
    pull_clopen Z hw py hn pd cl,?_⟩
  intro x no
  by_cases hx : M.mem x P
  · obtain_dep ⟨y,hy,xy⟩ := attach Z hw py hn a x
    exact (pull_member Z hw py hn meas.1 pull hx hy xy).trans
      ((out y (fun h => no ((pv x).mpr ⟨hx,y,h,xy⟩))).trans
        (pull_member Z hw py hn cl.1 pd hx hy xy).symm)
  exact ⟨fun h => (hx ((pull x).mp h).1).elim,fun h => (hx ((pd x).mp h).1).elim⟩

theoremₛ pull_null (hw : M.IsOmega w) (py : pow P w) (hn : M.mem n w)
    (nul : Null_d pairs w P Y) (pull : Pull_d pairs w P n a Y X) :
    Null_d pairs w P X := by
  obtain_dep ⟨B,slice⟩ := slice_exists Z w P n a X
  apply (null_slice Z hw py hn (fun x h => ((pull x).mp h).1) slice).mpr
  refine null_sub Z nul ?_
  intro y hy
  obtain_dep ⟨yp,x,hx,xy⟩ := (slice y).mp hy
  exact (pull_member Z hw py hn nul.1 pull ((pull x).mp hx).1 yp xy).mp hx

theoremₛ positive_key (hw : M.IsOmega w) (py : pow P w)
    (sub : M.MemberSubset A P) (pos : ¬ Null_d pairs w P A) :
    ∃ k, M.mem k w ∧ ∃ n, M.mem n w ∧ M.SuccessorOf n k ∧
      ∃ X, Pull_d pairs w P n k A X ∧ ¬ Null_d pairs w P X := by
  apply Classical.byContradiction
  intro all
  obtainₛ Q,pq := ⟪𝒫(A)⟫
  obtainₛ f,ff,read := ⟪k ∈ w ↦ B ∈ Q | ∀ y, y ∈ B ↔ y ∈ A ∧
    ∃ x ∈ P, unary_sat_l(w,k,x,y)⟫ using pairs
  case total =>
    intro k _
    obtainₛ B,cut := ⟪y ∈ A | ∃ x ∈ P, unary_sat_l(w,k,x,y)⟫ using pairs
    exact ⟨B,cut⟩
  case unique => exact fun _ _ B C h g => Z.1.eq_of_same_members B C (fun i => (h i).trans (g i).symm)
  case bound => exact fun _ B _ h => (pq B).mpr (fun y hy => ((h y).mp hy).1)
  obtainₛ I,ran := ⟪ranₛ(f)⟫
  obtainₛ Y,diff := ⟪y ∈ A | y ≠ w⟫
  have ny : Null_d pairs w P Y := by
    apply countable_union Z hw py (family_size Z ff ran)
    · intro B bi
      obtain_dep ⟨k,kb⟩ := (ran B).mp bi
      obtain ⟨hk,cut⟩ := (read k B).mp kb
      obtain_dep ⟨n,s,hn⟩ := hw.1.2 k hk
      obtain_dep ⟨X,pull⟩ := pull_exists Z w P n k A
      have nx : Null_d pairs w P X := Classical.byContradiction fun no =>
        all ⟨k,hk,n,hn,s,X,pull,no⟩
      obtain_dep ⟨C,slice⟩ := slice_exists Z w P n k X
      refine null_sub Z ((null_slice Z hw py hn nx.1 slice).mp nx) ?_
      intro y hy
      obtain_dep ⟨ya,x,hx,m,_,s',xy⟩ := (cut y).mp hy
      have eq := Z.1.eq_of_same_members m n (fun i => (s' i).trans (s i).symm)
      subst m
      exact (slice y).mpr ⟨sub y ya,x,(pull x).mpr ⟨hx,y,ya,xy⟩,xy⟩
    intro y hy
    obtain ⟨ya,ne⟩ := (diff y).mp hy
    obtain_dep ⟨k,hk,x,hx,code⟩ := decode_input Z hw py (sub y ya) ne
    obtain_dep ⟨B,_,kb⟩ := ff.2.2 k hk
    exact ⟨B,(ran B).mpr ⟨k,kb⟩,(((read k B).mp kb).2 y).mpr ⟨ya,x,hx,code⟩⟩
  obtainₛ S,one := ⟪{w}⟫
  have ns := CantorMass.singleton Z hw py ((py w).mpr (fun _ h => h)) (fun y h => (one y).mp h)
  refine pos ⟨sub,?_⟩
  intro i hi
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨U,ou,lu,yu⟩ := ny.2 j hj
  obtain_dep ⟨V,ov,lv,sv⟩ := ns.2 j hj
  obtain_dep ⟨W,err,un⟩ := error_add Z hw py hj s.predecessor_mem ⟨ou,lu⟩ ⟨ov,lv⟩
  refine ⟨W,err.1,err.2,?_⟩
  intro x hx
  by_cases e : x = w
  · exact (un x).mpr (.inr (sv x ((one x).mpr e)))
  exact (un x).mpr (.inl (yu x ((diff x).mpr ⟨hx,e⟩)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
