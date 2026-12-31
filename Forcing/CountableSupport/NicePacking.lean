import NiceRows
import NiceNames

/-! Construct a small name and verify that it always reads a subset. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
variable (M : Structure.{u}) in
set_predicate Packed_d / packed_m (b N F r) in M :=
  ⟪∀ s p, entry_sat_l(s,p,r) ↔
    ∃ i ∈ N, ∃ A, check_sat_l(b,i,s) ∧ entry_sat_l(i,A,F) ∧ p ∈ A⟫

/-- Form a single small name from the signed decisions. A
condition appears with the checked element, without any dependence
on which generic will be used to read the name. -/
theoremₛ pack_in (hw : M.IsOmega w) (O : order D V D) (hb : M.mem b D)
    (dense : Dense_set_d M D V D E)
    (inf : M.IsInfiniteCardinal pairs w ν) (cc : Ccc_d M pairs ν D V D)
    (size : card N ν) (t : M.Domain) :
    ∃ F r, Table_d M b D V N t F ∧ Packed_d M b N F r ∧ Nice_d pairs ν b E N r := by
  obtain_dep ⟨F,S,tab,sub,sm,all⟩ := table_in Z hw O dense inf cc size b t
  obtain_dep ⟨C,hc,_⟩ := check_image_l zf hb N
  obtainₛ W,prod := ⟪C × S⟫ using pairs
  obtainₛ r,cut := ⟪u ∈ W | ∃ s p, kpair_sat_l(u,s,p) ∧ ∃ i ∈ N, ∃ A,
    check_sat_l(b,i,s) ∧ entry_sat_l(i,A,F) ∧ p ∈ A⟫
  refine ⟨F,r,tab,?_,?_,?_⟩
  · intro s p
    constructor
    · rintro ⟨u,key,hu⟩
      obtain_dep ⟨_,s',p',tag,yes⟩ := (cut u).mp hu
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
      exact yes
    rintro ⟨i,hi,A,cs,ia,pa⟩
    obtain_dep ⟨u,key⟩ := pairs.total s p
    exact ⟨u,key,(cut u).mpr ⟨(prod u).mpr ⟨s,(hc s).mpr ⟨i,hi,cs⟩,p,all i A ia p pa,key⟩,
      s,p,key,i,hi,A,cs,ia,pa⟩⟩
  · intro u hu
    obtain_dep ⟨_,s,p,key,i,hi,A,cs,ia,pa⟩ := (cut u).mp hu
    exact ⟨s,p,sub p (all i A ia p pa),key,i,hi,cs⟩
  obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset r W from fun u hu => ((cut u).mp hu).1)
  obtain_dep ⟨u,hu⟩ := Matrix.checks_small Z hc
  obtain_dep ⟨v,hv⟩ := size
  obtain_dep ⟨g,hg⟩ := ZF.infinite_product_l pairs zf hw inf
    (ZF.exists_compositionInjection zf pairs hu hv) sm prod
  exact ZF.exists_compositionInjection zf pairs hf hg

theoremₛ pack (hw : M.IsOmega w) (O : order D V D) (hb : M.mem b D)
    (inf : M.IsInfiniteCardinal pairs w ν) (cc : Ccc_d M pairs ν D V D)
    (size : card N ν) (t : M.Domain) :
    ∃ F r, Table_d M b D V N t F ∧ Packed_d M b N F r ∧ Nice_d pairs ν b D N r :=
  pack_in Z hw O hb (dense_self Z O) inf cc size t

include Z in
theoremₛ simple_value (O : order D V D) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (h : Simple_d M b D N t) {x : (large).Domain} (v : Qval_d M D V D Ω t x) :
    (large).MemberSubset x (e N) := by
  intro y hy
  obtain_dep ⟨s,p,sp,_,vy⟩ := (qval_mem_l O zf gen v).mp hy
  obtain_dep ⟨_,i,hi,c⟩ := simple_entry h sp
  exact (full N y).mpr ⟨i,hi,qval_unique_l (chk i s c) vy⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
