import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Projection
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Board
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalAgreement

/-! # A projected cut fits the row reserved for it

The comparison row contains a surjection onto the cut. If its level
were at or below the collapsed level, elementarity would turn the
surjection into an unbounded map forbidden by regularity at the target.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}

variable {O f : M.Domain}

theoremₛ collapse_below (ob : M.IsOrdinal b) (lv : Ja_value_d P b N)
    (map : Ra_delta_map_d k N X j) (cut : RegularCut (M := M) X β) (cb : M.mem χ β)
    (cc : Rd_entry_d χ χ j) (xb : Rd_entry_d ξ β j)
    (ot : M.IsOrdinal t) (lt : Ja_value_d P t T) (ft : M.mem f T)
    (fn : M.IsSetFunctionFromTo I f χ ξ) (onto : M.IsSetSurjectiveOnto I f χ ξ) :
    M.mem b t := by
  apply Classical.byContradiction
  intro h
  have sub : M.MemberSubset t b := by
    rcases KP.ordinal_trichotomy_l k ot ob with eq | tb | bt
    · subst t; exact fun _ e => e
    · exact ob.transitive _ tb
    exact (h bt).elim
  haveₛ⟨g,gx,fg⟩ := map.inject.1.2.2 f (ja_value_mono_l K₀ sub lt lv _ ft)
  have small := fn0_of_function_l k fn
  have sur : Ra_onto_part_d χ ξ f := onto
  have total : Fn0_d χ β g := by
    transferₛ from small via map.delta using [cc,xb,fg,fn0_delta_l] reading fn0_sat_l
  have covers : Ra_onto_part_d χ β g := by
    transferₛ from sur via map.delta using [cc,xb,fg,ra_onto_part_delta_l] reading ra_onto_part_sat_l
  haveₛ⟨i,ib,bound⟩ := cut.2 χ cb g gx
    (fun x y z xy xz _ => by rw [(fn0_function_l k total).1.2 _ _ _ xy xz])
  haveₛ⟨x,xc,xi⟩ := covers i ib
  exact KP.mem_irrefl_d k i (bound _ xc _ ib xi)

theoremₛ ClubCollapse.below (col : ClubCollapse k P μ X A U N B b j)
    (tx : M.TransitiveSet X) (cut : RegularCut (M := M) X β) (cb : M.mem χ β)
    (cc : Rd_entry_d χ χ j) (xb : Rd_entry_d ξ β j)
    (ot : M.IsOrdinal t) (lt : Ja_value_d P t T) (ft : M.mem f T)
    (fn : M.IsSetFunctionFromTo I f χ ξ) (onto : M.IsSetSurjectiveOnto I f χ ξ) :
    M.mem b t :=
  collapse_below Z col.ordinal col.level (col.emb.bounded_l k (ja_value_trans_l K₀ col.level) tx)
    cut cb cc xb ot lt ft fn onto

theoremₛ AdjacentGrades.code (hw : M.IsOmega w)
    (pair : AdjacentGrades k w P μ X A L n m G H F)
    (px : M.mem p X) (read : ClubTrace (M := M) X G F s μ p ξ l Y)
    (ob : M.IsOrdinal b) (lx : Ja_value_d P b X)
    (ot : M.IsOrdinal t) (lt : Ja_value_d P t T) (bt : M.mem b t) :
    ∃ z, M.mem z T ∧ TraceCode (M := M) s μ ξ l Y z := by
  haveₛ⟨W,step⟩ := ja_step_exists_l K₀ P X
  have inc : M.MemberSubset W T := fun x h =>
    (ja_value_equation_l K₀ lt x).mpr ⟨b,bt,X,lx,W,step,h⟩
  have xt := ja_value_mem_l K₀ bt lx lt
  have tr := ja_value_trans_l K₀ lt
  haveₛ⟨gw,_,fw⟩ := pair.store Z hw step
  haveₛ⟨z,zt,pack⟩ := pack_window Z (ja_value_closed_l K₀ ot lt).1 xt (inc _ gw)
    (inc _ fw) (tr _ xt _ px)
  haveₛ⟨_,high⟩ := pair.high
  exact ⟨z,zt,X,G,F,p,pack,(ja_value_closed_l K₀ ob lx).1,(ja_value_trans_l K₀ lx) _ pair.top,
    px,fn0_of_function_l k pair.low.functions_l.1,fn0_of_function_l k high.functions_l.1,read⟩

theoremₛ ClubCollapse.accept (hw : M.IsOmega w) (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (dst : AdjacentGrades k w P μ X A L n m G H F)
    (u : WindowHull (M := M) X G F s D p l U) (col : ClubCollapse k P μ X A U N B b j)
    (cut : RegularCut (M := M) X β) (cb : M.mem χ β) (bu : M.mem β U)
    (os : M.IsOrdinal s) (cs : M.mem χ s) (sm : M.MemberSubset s μ)
    (ol : M.IsOrdinal l) (lc : M.mem l χ) (ox : M.IsOrdinal ξ)
    (seg : ∀ x, M.mem x ξ ↔ M.mem x β ∧ M.mem x U)
    (row : Accepts I χ μ P s ξ O) (trace : ClubTrace (M := M) X G F s μ p ξ l Y) :
    M.mem Y O := by
  haveₛ⟨t,T,ot,lt,⟨f,ft,fn,onto⟩,accept⟩ := row
  haveₛ⟨V,hi,low⟩ := u
  have cc := col.fixed s os.transitive low.1 _ cs
  have xb := col.segment β ξ ox.transitive bu seg
  have bt := col.below Z (dst.order.trans_l Z) cut cb cc xb ot lt ft fn onto
  have lm : M.MemberSubset l μ := fun _ h => sm _ (os.transitive _ cs _ ((os.mem cs).transitive _ lc _ h))
  haveₛ⟨_,_,_,_,q,src,qn,read⟩ := col.project Z hw dst ⟨V,hi,low⟩ wm reg os ol sm lm
    ox (fun _ h => ((seg _).mp h).2) trace
  haveₛ⟨z,zt,code⟩ := src.code Z hw qn read col.ordinal col.level ot lt bt
  exact accept Y (fun y hy => ((trace y).mp hy).1) l lc z zt code

end InfinitaryCombinatorics.DoddJensen.Guessing
