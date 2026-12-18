import MatrixProducts

/-! Replacing a mixed suffix by an entry of a common iterand name. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

/-- An actual entry in the carrier name is a uniform choice of
suffix across all rows using that name. -/
theoremₛ root_entry (h : Two_step_d M D V D b A T W C J) (key : ent s c A) :
    M.mem s W ∧ M.mem c D := by
  obtain_dep ⟨v,tag,hv⟩ := key
  obtain_dep ⟨x,p,pair,hx,hp⟩ := h.closed A h.root v hv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag pair
  exact ⟨hx,hp⟩

include Z in
theoremₛ entry_step (row : Row_stage_d M i D V b) (h : Two_step_d M D V D b A T W C J)
    (key : ent s c A) (hr : M.mem r D) (rc : ent r c V) (tag : KPair_d M u r s) :
    M.mem u C := by
  obtain ⟨hs,hc⟩ := root_entry h key
  have ns : Name_d M D s := ⟨W,hs,h.closed⟩
  exact (two_step_mem_l h tag).mpr ⟨hs,⟨hr,nz Z hr,row.top _ hr⟩,
    mem_force_entry_l row.order zf hr ns hc key rc⟩

include Z in
theoremₛ entry_row (row : Row_stage_d M i B R b) (next : Row_next_d M i B R b A T t X Y)
    (key : ent s c A) (hr : M.mem r B) (rc : ent r c R)
    (tag : KPair_d M u r s) (code : Row_code_d M i t u y) : M.mem y X := by
  obtain_dep ⟨_,_,_,_,step,repr⟩ := next
  exact (repr.conditions y).mpr ⟨u,entry_step Z row step key hr rc tag,code⟩

include Z in
/-- Decide an arbitrary mixed suffix to an actual entry in the
iterand name. All stronger prefix conditions give a refinement
with this same entry. This is why the vertical limit below needs
density, not literal equality of the raw name pools. -/
theoremₛ decide_entry (row : Row_stage_d M i D V b) (named : Named_d M D V b A T t)
    (next : Row_next_d M i D V b A T t E I) (hx : M.mem x E) :
    ∃ q s c, M.mem q D ∧ ent s c A ∧ ent q c V ∧ ∀ r, M.mem r D → ent r q V →
      ∃ u y, KPair_d M u r s ∧ Row_code_d M i t u y ∧ M.mem y E ∧ ent y x I := by
  obtain_dep ⟨W,C,J,_,step,repr⟩ := next
  obtain_dep ⟨a,ha,code⟩ := (repr.conditions x).mp hx
  obtain_dep ⟨p,v,pair,hv,pb,mem⟩ := (step.conditions a).mp ha
  have O := row.order
  have nt := named.2.1
  have pre := two_step_order_l O zf step nt named.2.2.2.1
  have refl := ((two_step_le_l step ha ha pair pair).mp (pre.refl _ ha)).2
  have nv : Name_d M D v := ⟨W,hv,step.closed⟩
  obtain_dep ⟨q,s,c,qp,key,qc,eq⟩ := mem.2 p (below_refl_l O pb.1 pb.2.1)
  obtain ⟨sw,hc⟩ := root_entry step key
  have ns : Name_d M D s := ⟨W,sw,step.closed⟩
  have sv : Rel_force_d M D V D T q s v :=
    (rel_force_congr_l O zf nt nv nv ns nv qp.1 qp.2.1 eq
      (eq_force_refl_l O zf qp.1 nv)).mp ((rel_force_regular_l O zf nt nv nv).1 p q pb.1 qp refl)
  refine ⟨q,s,c,qp.1,key,qc,?_⟩
  intro r hr rq
  obtain_dep ⟨u,tag⟩ := pairs.total r s
  have hu := entry_step Z row step key hr (O.trans r q c hr qp.1 hc rq qc) tag
  have ua := (two_step_le_l step hu ha tag pair).mpr
    ⟨⟨hr,nz Z hr,O.trans r q p hr qp.1 pb.1 rq qp.2.2⟩,
     (rel_force_regular_l O zf nt ns nv).1 q r qp.1 ⟨hr,nz Z hr,rq⟩ sv⟩
  obtain_dep ⟨F,bij,graph,edge⟩ := row_repr_map_l zf step row.rows repr
  obtain_dep ⟨y,hy,uy⟩ := bij.1.1.2.2 u hu
  exact ⟨u,y,tag,((graph u y).mp uy).2,hy,(edge u a y x uy ((graph a x).mpr ⟨ha,code⟩)).mpr ua⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
