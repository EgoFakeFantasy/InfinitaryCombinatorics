import RandomChartTable

/-! From full successor tables to actual factor tables in the prefix extension. -/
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

/-- Every old table induces a table on the entire factor. Density
uses the old quotient table, and compatibility comes from the
two-step common extension lemma. -/
theoremₛ send_table (row : Row_stage_d M α B R b)
    (two : Two_step_d M B R B b A T L C S) (repr : Row_repr_d M α t C S D V)
    (link : Row_link_d pairs α B R D V) (O : Cond_order_d M D V D)
    (gen : Generic_d M B R B Ω) (gb : Ω b)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M B R B Ω c (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ p, M.mem p a ∧ e p = y) (inj : Function.Injective e)
    {P J π : (later).Domain} (va : Qval_d M B R B Ω A P) (vt : Qval_d M B R B Ω T J)
    (order : Cond_order_d (later) P J P) (chart : Diagram Z α B R t D Ω e P π)
    (dec : Decisions_d M w D V H) :
    ∃ K, Decisions_d (later) (e w) P J K ∧ Retains_d (later) (e D) π (e H) K := by
  have ez := preserves_zfc_l row.order Z gen
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj all
  obtain_dep ⟨Y,active,tab⟩ := Bounding.quotient_table Z row O link gen e chk all inj (dec.table O)
  apply inherited ez order
  · intro d hd v dv
    obtain ⟨p,hp,rfl⟩ := (all D d).mp hd
    refine ⟨suffix_member Z row two repr gen va ((chart.2 p hp v).mp dv),?_⟩
    intro i x hit
    obtain ⟨n,r,nr,rfl,rfl⟩ := Bounding.mark_pull Z ez e inj all hit
    obtain ⟨hn,hr,_⟩ := coordinates dec.1 nr
    exact ⟨mem.mpr hn,mem.mpr hr⟩
  · intro r hr i hi
    obtain_dep ⟨p,hp,pr⟩ := suffix_onto Z row two repr link gen va gb hr
    obtain_dep ⟨u,hu,up,x,hx,hit⟩ := tab.total _ ((active _).mpr ⟨p,hp,rfl⟩) i hi
    obtain ⟨q,hq,rfl⟩ := (active u).mp hu
    obtain_dep ⟨v,qv⟩ := suffix_active Z row two repr link gen hq
    have qp := (image_entry_iff_l e inj all (KP.exists_pair kp) ez.1 q p V).mpr up
    exact ⟨e q,v,x,mem.mpr hq.1,(chart.2 q hq.1 v).mpr qv,
      suffix_le Z row two repr gen vt qv pr qp,hx,hit⟩
  intro a d u v ha hd au dv cmp i x y hx hy
  obtain ⟨p,hp,rfl⟩ := (all D a).mp ha
  obtain ⟨q,hq,rfl⟩ := (all D d).mp hd
  obtain_dep ⟨_,c,s,gc,app,vs⟩ := (chart.2 p hp u).mp au
  obtain_dep ⟨_,f,l,gf,app',vl⟩ := (chart.2 q hq v).mp dv
  obtain_dep ⟨r,rp,rq⟩ := trace_common Z row two repr O gen va vt hp hq app app' gc gf vs vl cmp
  obtain ⟨n,x',px,rfl,rfl⟩ := Bounding.mark_pull Z ez e inj all hx
  obtain ⟨j,y',qy,eq,rfl⟩ := Bounding.mark_pull Z ez e inj all hy
  have same := inj eq
  subst j
  exact congrArg e (dec.2.2.2 r rp.1 n x' y' (dec.2.2.1 p hp r rp.1 rp.2.2 n x' px)
    (dec.2.2.1 q hq r rp.1 rq n y' qy))

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
