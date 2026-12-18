import SubmatrixRestriction

/-! Evaluate a family indexed by a ground set without external enumeration. -/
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
variable (M : Structure.{u}) (hE : Extensional M) in
set_predicate ListName_d / listName_m (b D S f t) in M using hE :=
  ⟪name_sat_l(D,t) ∧ ∀ u p, entry_sat_l(u,p,t) ↔
    Formula.satisfies_extensionalEq_iff_eq(p,b) ∧ ∃ i ∈ S, ∃ s c, entry_sat_l(i,s,f) ∧
      check_sat_l(b,i,c) ∧ nkpair_sat_l(D,c,s,u)⟫

/-- A ground function listing names, evaluated pointwise, gives
one name for the whole indexed family. -/
theoremₛ list_name (hb : M.mem b D) (fn : func f S Q) (names : ∀ s, M.mem s Q → Name_d M D s) :
    ∃ t, ListName_d M b D S f t := by
  obtainₛ Y,law := ⟪i ∈ S ↦ u | ∃ s c, entry_sat_l(i,s,f) ∧
    check_sat_l(b,i,c) ∧ nkpair_sat_l(D,c,s,u)⟫
  case total =>
    intro i hi
    obtain_dep ⟨s,_,ix⟩ := fn.2.2 i hi
    obtain_dep ⟨c,cs,_⟩ := zf_check_l M zf hb i
    obtain_dep ⟨u,key⟩ := nkpair_l M zf D c s
    exact ⟨u,s,c,ix,cs,key⟩
  case unique =>
    rintro i _ u v ⟨s,c,ix,cs,key⟩ ⟨s',c',is',cs',key'⟩
    have eq := fn.1.2 i s s' ix is'
    have e := check_unique_l M Z.1 (check_ind_l M zf) b i c c' cs cs'
    subst s' c'
    exact nkpair_unique_l M Z.1 key key'
  obtainₛ U,one := ⟪{b,b}⟫
  obtainₛ t,prod := ⟪Y × U⟫ using pairs
  refine ⟨t,(name_unfold_l M (name_ops_l M zf) D t).mpr ?_,fun u p => ?_⟩
  · intro z hz
    obtain_dep ⟨u,hu,p,hp,key⟩ := (prod z).mp hz
    obtain_dep ⟨i,_,s,c,ix,cs,tag⟩ := (law u).mp hu
    have eq := ((one p).mp hp).elim id id
    exact ⟨u,p,key,eq.symm ▸ hb,nkpair_name_l M zf
      (check_name_l M (check_range_l M zf) hb cs) (names s (fn.output_mem_of_pairMember ix)) tag⟩
  constructor
  · rintro ⟨z,key,hz⟩
    obtain_dep ⟨a,ha,q,hq,tag⟩ := (prod z).mp hz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    exact ⟨((one p).mp hq).elim id id,(law u).mp ha⟩
  rintro ⟨eq,yes⟩
  obtain_dep ⟨z,key⟩ := pairs.total u p
  exact ⟨z,key,(prod z).mpr ⟨u,(law u).mpr yes,p,(one p).mpr (.inl eq),key⟩⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
