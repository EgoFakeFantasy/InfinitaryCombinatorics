import InfinitaryCombinatorics.InnerModel.Guessing.Arithmetic

/-! # The club of multiples of internal infinite initial ordinals

Below a cardinal μ the product |a| · a has cardinality |a|. At a
non-initial limit δ, sufficiently late elements of the club below δ
have the same cardinality as δ. Division by that cardinal then has no
room for a nonzero remainder. This does not use regularity of μ.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w ρ a δ μ E : M.Domain}

theoremₛ multiple_above (hw : M.IsOmega w) (cm : M.IsUncountableCardinal I w μ)
    (am : M.mem a μ) : ∃ j, M.mem j μ ∧ M.mem a j ∧ Multiple I w j := by
  have lim := inf_limit C hw (show M.IsInfiniteCardinal I w μ from
    ⟨cm.1,subset_le C (cm.1.1.transitive w cm.2)⟩)
  obtain_dep ⟨b,bm,ab⟩ := lim.2.2 a am
  obtain_dep ⟨x,xm,bx,wx⟩ := max2 C lim.1 bm cm.2
  have xo := lim.1.mem xm
  obtain_dep ⟨ρ,cr,e⟩ := ZFC.cardinal_rep_l I C x
  have xr := equi_le C (e.symm Z I)
  have ir : M.IsInfiniteCardinal I w ρ := ⟨cr,transLE C (subset_le C wx) xr⟩
  obtain_dep ⟨j,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ρ xo
  have jo := ZF.ordinalMultiplication_isOrdinal Z I cr.1 xo mul
  have xj : M.MemberSubset x j := by
    rcases ZF.ordinalMultiplication_right_eq_or_mem Z I cr.1
      (inf_limit C hw ir).2.1 xo mul with eq | h
    · exact eq ▸ fun _ m => m
    exact jo.transitive x h
  obtainₛ W, cart := ⟪ρ × x⟫ using I via Z
  have wj := ZF.equinumerous_cartesianProduct_ordinalMultiplication Z I cr.1 xo cart mul
  have wr := ZF.infinite_product_l I Z hw ir (subset_le C (fun _ h => h)) xr cart
  have jr := transLE C (equi_le C (wj.symm Z I)) wr
  have rj := transLE C (equi_le C e) (subset_le C xj)
  exact ⟨j,lt_bound C cm.1 jo xm (transLE C jr (equi_le C e)),xj a (bx a ab),
    ρ,x,ir,ZF.equinumerous_of_cardinalLessOrEqual Z I jr rj,xo,mul⟩

/-- No multiple lies between the quotient block and the dividend. -/
theoremₛ no_multiple_between (ro : M.IsOrdinal ρ) (ne : ∃ x, M.mem x ρ)
    (do' : M.IsOrdinal δ) {q r b y ξ : M.Domain}
    (qo : M.IsOrdinal q) (rr : M.mem r ρ) (mul : M.IsOrdinalMultiplication I b ρ q)
    (add : M.IsOrdinalAddition I δ b r) (by' : M.mem b y) (yd : M.mem y δ)
    (xo : M.IsOrdinal ξ) (prod : M.IsOrdinalMultiplication I y ρ ξ) : False := by
  rcases KP.ordinal_trichotomy_l k qo xo with e | h | h
  · subst ξ
    obtain_dep ⟨_,_,unique⟩ := ZF.ordinalMultiplication_existsUnique Z I ρ qo
    have eq := (unique b mul).trans (unique y prod).symm
    exact KP.mem_irrefl_d k y (eq ▸ by')
  · have dy := (ZF.ordinalMultiplication_mem_iff Z I ro xo prod).mpr ⟨q,h,b,mul,r,rr,add⟩
    exact KP.mem_irrefl_d k δ (do'.transitive y yd δ dy)
  have yb := ZF.ordinalMultiplication_isIncreasingOnOrdinals Z I ro ne ξ q xo qo h y b prod mul
  exact KP.mem_irrefl_d k y ((do'.mem yd).transitive b by' y yb)

theoremₛ multiple_limit (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (good : ∀ j, M.mem j E → Multiple I w j) (acc : Oc_acc_d E δ) : Multiple I w δ := by
  obtain_dep ⟨ρ,cr,e⟩ := ZFC.cardinal_rep_l I C δ
  have dr := equi_le C (e.symm Z I)
  have ir : M.IsInfiniteCardinal I w ρ := by
    obtain_dep ⟨x,xd,xe⟩ := acc.1
    obtain_dep ⟨σ,_,is',ex,_⟩ := good x xe
    have wx := transLE C is'.2 (equi_le C (ex.symm Z I))
    exact ⟨cr,transLE C (transLE C wx (subset_le C (od.transitive x xd))) dr⟩
  rcases KP.ordinal_trichotomy_l k cr.1 od with eq | rd | rd
  · subst ρ
    obtain_dep ⟨one,u,uw⟩ := hw.exists_ordinalOne_mem
    have uo := (hw.isOrdinal k).mem uw
    obtain_dep ⟨p,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I δ uo
    exact ⟨δ,one,ir,e.symm Z I,uo,ZF.ordinalMultiplication_one_right Z I od u mul ▸ mul⟩
  · have ne := (inf_limit C hw ir).2.1
    obtain_dep ⟨q,r,⟨qo,rr,b,mul,add⟩,_⟩ := ZF.ordinalDivision_existsUnique_pair Z I od cr.1 ne
    rcases ZF.ordinalAddition_left_eq_or_mem Z I (cr.1.mem rr) add with eq | bd
    · exact ⟨ρ,q,ir,e.symm Z I,qo,eq ▸ mul⟩
    obtain_dep ⟨y,yd,by',ry,ye⟩ := above_two C od acc bd rd
    obtain_dep ⟨σ,ξ,is',ey,xo,prod⟩ := good y ye
    have rs := transLE C (subset_le C ((od.mem yd).transitive ρ ry)) (equi_le C ey)
    have sr := transLE C (equi_le C (ey.symm Z I))
      (transLE C (subset_le C (od.transitive y yd)) dr)
    have same := card_eq C is'.1 cr sr rs
    subst σ
    exact (no_multiple_between C cr.1 ne od qo rr mul add by' yd xo prod).elim
  exact (ZF.cardinal_not_le_member_l I Z cr rd (equi_le C e)).elim

theoremₛ multiples_club (hw : M.IsOmega w) (cm : M.IsUncountableCardinal I w μ) :
    ∃ E, Oc_club_d μ E ∧ ∀ j, M.mem j E → Multiple I w j := by
  obtainₛ E, spec := ⟪j ∈ μ | Multiple(w,j)⟫ via Z using I
  have good j (h : M.mem j E) := ((spec j).mp h).2
  refine ⟨E,⟨⟨fun j h => ((spec j).mp h).1,?_⟩,?_⟩,good⟩
  · intro δ dm acc
    exact (spec δ).mpr ⟨dm,multiple_limit C hw (cm.1.1.mem dm) good acc⟩
  intro a am
  obtain_dep ⟨j,jm,aj,mul⟩ := multiple_above C hw cm am
  exact ⟨j,(spec j).mpr ⟨jm,mul⟩,aj⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
