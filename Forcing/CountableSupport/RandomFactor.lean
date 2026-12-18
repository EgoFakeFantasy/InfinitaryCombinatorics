import RandomSuffix

/-! The suffix map is onto the actual factor and preserves the order on active conditions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable {π : M.Domain}

section
variable (row : Row_stage_d M α B R b) (two : Two_step_d M B R B b A T L C S)
    (repr : Row_repr_d M α t C S D V) (link : Row_link_d pairs α B R D V)
    (gen : Generic_d M B R B Ω)
    {Q J : (later).Domain} (va : Qval_d M B R B Ω A Q) (vt : Qval_d M B R B Ω T J)

include row gen in
theoremₛ suffix_unique {u v : (later).Domain}
    (hu : Suffix Z α B R t D Ω p u) (hv : Suffix Z α B R t D Ω p v) : u = v := by
  obtain_dep ⟨_,a,s,ga,app,vs⟩ := hu
  obtain_dep ⟨_,c,r,gc,app',vr⟩ := hv
  obtain ⟨rfl,rfl⟩ := row_append_injective_l Z.1 (KP.mem_irrefl_d kp α)
    (row.rows a (gen.proper a ga).1) (row.rows c (gen.proper c gc).1) app app'
  exact qval_unique_l vs vr

include row two repr gen

include va in
theoremₛ suffix_member {u : (later).Domain} (hu : Suffix Z α B R t D Ω p u) : u ∈ Q := by
  obtain_dep ⟨hp,a,s,ga,app,vs⟩ := hu
  have mem := (row_repr_decode_l zf row two repr hp (gen.proper a ga).1 app).2.1
  exact (qval_mem_forcing_l row.order zf gen vs va).mp ⟨a,ga,mem⟩

include link in
theoremₛ suffix_active (hp : Active M B D V Ω p) :
    ∃ v, Suffix Z α B R t D Ω p v := by
  obtain_dep ⟨c,hc,a,s,key,app⟩ := (repr.conditions p).mp hp.1
  have coord := (two_step_mem_l two key).mp hc
  have ha := coord.2.1.1
  have ga := (active_iff Z link gen hp.1 ha ⟨(row.rows a ha).graph,
    row_append_prefix_l (KP.mem_irrefl_d kp α) (row.rows a ha) app⟩).mp hp
  obtain_dep ⟨v,vs⟩ := name_value_l (R := R) (z := B) (U := Ω)
    (show Name_d M B s from ⟨L,coord.1,two.closed⟩)
  exact ⟨v,hp.1,a,s,ga,app,vs⟩

include link va in
theoremₛ suffix_onto (gb : Ω b) {v : (later).Domain} (hv : v ∈ Q) :
    ∃ p, Active M B D V Ω p ∧ Suffix Z α B R t D Ω p v := by
  obtain_dep ⟨c,a,s,hc,ga,key,vs⟩ := (two_step_fiber_l row.order zf gen two gb va v).mp hv
  obtain_dep ⟨p,app⟩ := row_append_exists_l M kp α t a s
  have hp := (repr.conditions p).mpr ⟨c,hc,a,s,key,app⟩
  have ha := (gen.proper a ga).1
  exact ⟨p,(active_iff Z link gen hp ha ⟨(row.rows a ha).graph,
    row_append_prefix_l (KP.mem_irrefl_d kp α) (row.rows a ha) app⟩).mpr ga,hp,a,s,ga,app,vs⟩

include vt in
theoremₛ suffix_le {u v : (later).Domain} (hp : Suffix Z α B R t D Ω p u)
    (hq : Suffix Z α B R t D Ω q v) (pq : ent p q V) : Entry_d (later) u v J := by
  obtain_dep ⟨hd,a,s,ga,app,vs⟩ := hp
  obtain_dep ⟨hd',c,r,gc,app',vr⟩ := hq
  obtain_dep ⟨_,_,i,hi,key⟩ := row_repr_decode_l zf row two repr hd (gen.proper a ga).1 app
  obtain_dep ⟨_,_,j,hj,key'⟩ := row_repr_decode_l zf row two repr hd' (gen.proper c gc).1 app'
  obtain_dep ⟨_,_,edge,ord⟩ := row_repr_map_l zf two row.rows repr
  have le := (ord i j p q ((edge i p).mpr ⟨hi,a,s,key,app⟩)
    ((edge j q).mpr ⟨hj,c,r,key',app'⟩)).mp pq
  exact (rel_force_truth_l row.order zf gen vs vr vt).mp
    ⟨a,ga,((two_step_le_l two hi hj key key').mp le).2⟩
end

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
