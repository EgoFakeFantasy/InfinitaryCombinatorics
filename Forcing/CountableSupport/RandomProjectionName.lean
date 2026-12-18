import RandomReindexName

/-! Transporting a mixed upper bound and all the trials below it through the same projection. -/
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
theoremₛ active_restrict (O : Cond_order_d M D V D)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (hp : Active M B D V Ω p) (hc : M.mem c C)
    (rest : M.IsRestrictionOf pairs c p β) : Active M B C S Ω c := by
  refine ⟨hc,?_⟩
  intro a ha ca
  have ac := first.mem a ha
  exact hp.2 a ha (O.trans p c a hp.1 (last.mem c hc) (last.mem a ac)
    (last.below p c hp.1 rest) ((last.order c a hc ac).mpr ca))

theoremₛ read_projection (row : Row_stage_d M α B R b)
    (proj : Row_proj_d pairs β D C g) (cg : Check_d M b g G)
    (rel : Rel_force_d M B R B G m τ σ)
    (gen : Generic_d M B R B Ω) (gm : Ω m)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M B R B Ω c (e a))
    (vr : Qval_d M B R B Ω τ (e r)) (vs : Qval_d M B R B Ω σ (e s)) :
    M.IsRestrictionOf pairs s r β := by
  have gb := gen.upward m b gm row.base (row.top m (gen.proper m gm).1)
  obtain ⟨all,inj⟩ := check_info Z row gen gb e chk
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) (extension_ext_l row.order zf gen)
  have rs := (rel_force_truth_l row.order zf gen vr vs (chk g G cg)).mp ⟨m,gm,rel⟩
  exact ((proj.2 r s).mp ((edge r s g).mpr rs)).2

/-- Projection preserves the upper bound even when both it and the
sequence mix names of different members of the hull. -/
theoremₛ project_valid (hull : Hsub_d pairs w χ I N) (wn : M.mem w N)
    (row : Row_stage_d M α B R b) (O : Cond_order_d M D V D)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (link : Row_link_d pairs α B R D V)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K)
    (proj : Row_proj_d pairs β D C g) (cg : Check_d M b g G)
    (rel : Rel_force_d M B R B G m τ σ)
    (tr : Transport Z w b J N β C S D V Q U i Y f)
    (bank : Stock_d M w C S P)
    (valid : Valid Z w b B R D V Q N m τ θ)
    (mapF : Reindexed Z w b B R N f m θ ψ) : Valid Z w b B R C S P N m σ ψ := by
  refine ⟨mapF.1,?_⟩
  intro A gen gm L ez e chk s vs X vx
  obtain_dep ⟨r,_,hr,vr⟩ := read_quotient Z row link quot name hit gen gm e chk
  have rs := read_projection Z row proj cg rel gen gm e chk vr vs
  obtain_dep ⟨F,vF⟩ := name_value_l (R := R) (z := B) (U := A) valid.1
  obtain_dep ⟨_,⟨W,seq⟩,input⟩ := valid.2 A gen gm ez e chk r vr F vF
  obtain ⟨xn,move⟩ := mapF.2 A gen gm ez e chk F X vF vx
  obtain ⟨all,inj⟩ := check_info Z row gen (gen.upward m b gm row.base (row.top m hit.1)) e chk
  refine ⟨xn,move.1,?_⟩
  intro n hn
  obtain_dep ⟨p,H,l,hp,pn,pr,hq,hN,hl,trial⟩ := input n hn
  obtain_dep ⟨c,T,j,_,_,_,t,hc,cn,cp,tn,dec,hj,_⟩ :=
    pass_trial Z ez e inj all hull wn tr hn seq.1 move trial hp.1 pn hq hN hl
  exact ⟨c,T,j,active_restrict Z O first last hp hc cp,cn,last.mono p r c s hp.1 hr.1 cp rs pr,
    (bank T).mpr dec,tn,hj,t⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
