import RandomUniform
import RandomMatching
import RandomCarry

/-! Reading transitions at a common later row and propagating arbitrary cutoffs. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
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
theoremₛ relay_up {L L' : Structure.{u}} (z : L.Models ZFC) (z' : L'.Models ZFC)
    (e₀ : M.Domain → L.Domain) (e₁ : M.Domain → L'.Domain) (ι : L.Domain → L'.Domain)
    (inj : Function.Injective ι)
    (all : ∀ a y, L'.mem y (ι a) ↔ ∃ u, L.mem u a ∧ ι u = y)
    (eq : ∀ a, ι (e₀ a) = e₁ a) {X F : L.Domain}
    (rel : Relay Z e₀ w D V Q E J x i Y U X F) :
    Relay Z e₁ w D V Q E J x i Y U (ι X) (ι F) := by
  obtain_dep ⟨n,p,H,l,j,T,r,hn,hp,hq,hl,trial,hj,succ,ht,mix,hr,ry,rp,slots⟩ := rel
  refine ⟨n,p,H,l,j,T,r,hn,hp,hq,hl,trial_up z z' e₀ e₁ ι inj all eq trial,
    hj,succ,ht,mix,hr,ry,rp,?_⟩
  intro k hk
  obtain_dep ⟨q,hq,qr,ki,t,ok⟩ := slots k hk
  exact ⟨q,hq,qr,ki,trial_up z z' e₀ e₁ ι inj all eq t,ok⟩

local_alias "finalExt" => extension_l M zf D V D Ω

/-- Reveal the same transition in the final extension by the
prefix map. This uses member-fullness and value transport only. -/
theoremₛ final_relay (row : Row_stage_d M α B R b) (O : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (nt : Name_d M B θ)
    (valid : Valid Z w b B R D V Q N m τ ψ)
    (transit : Transit Z w b B R D V Q E J x i Y U m θ ψ)
    (gen : Generic_d M D V D Ω) (gm : Ω m)
    (ez : (finalExt).Models ZFC) (e : M.Domain → (finalExt).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M D V D Ω c (e a))
    {X F : (finalExt).Domain} (vx : Qval_d M D V D Ω θ X) (vf : Qval_d M D V D Ω ψ F) :
    (finalExt).IsSetFunction (pairing ez) F ∧ Relay Z e w D V Q E J x i Y U X F := by
  obtain_dep ⟨ι,pr⟩ := prefix_model Z row.order O link gen
  let P := fun p => M.mem p B ∧ Ω p
  have pm : P m := ⟨hit.1,gm⟩
  obtain_dep ⟨a,val,all,inj⟩ := check_map_l row.order zf pr.generic
    (pr.generic.upward m b pm row.base (row.top m hit.1))
  obtain_dep ⟨r,_,_,vr⟩ := read_quotient Z row link quot name hit pr.generic pm a val
  obtain_dep ⟨X',vx'⟩ := name_value_l (R := R) (z := B) (U := P) nt
  obtain_dep ⟨F',vf'⟩ := name_value_l (R := R) (z := B) (U := P) valid.1
  have ex := qval_unique_l (pr.names X' θ vx') vx
  have ef := qval_unique_l (pr.names F' ψ vf') vf
  subst X F
  obtain_dep ⟨_,seq⟩ := (valid.2 P pr.generic pm pr.zfc a val r vr F' vf').2.1
  exact ⟨(image_function_l ι pr.injective pr.full seq).1,
    relay_up Z pr.zfc ez a e ι pr.injective pr.full (fixes_checks Z row pr a val e chk)
      (transit P pr.generic pm a val X' F' vx' vf')⟩

theoremₛ success_before (part : Partition_d pairs w J)
    (row : Row_stage_d M α B R b) (O : Cond_order_d M D V D)
    (link : Row_link_d pairs α B R D V)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) (nt : Name_d M B θ)
    (bank : Stock_d M w D V Q) (valid : Valid Z w b B R D V Q N m τ ψ)
    (transit : Transit Z w b B R D V Q E J x i Y U m θ ψ)
    (qm : ent q m V) (good : Succeeds Z w b D V Q E J x k q ψ) :
    Succeeds Z w b D V Q E J x k q θ := by
  intro A gen gq L e chk X vx
  have gm := gen.upward q m gq (link.mem m hit.1) qm
  obtain_dep ⟨F,vf⟩ := name_value_l (R := V) (z := D) (U := A) (row_name_l link valid.1)
  have ez := preserves_zfc_l O Z gen
  obtain ⟨fn,rel⟩ := final_relay Z row O link quot name hit nt valid transit gen gm ez e chk vx vf
  have gb := gen.upward m b gm (link.mem b row.base)
    ((link.order m b hit.1 row.base).mpr (row.top m hit.1))
  obtain_dep ⟨e',val,_,inj⟩ := check_map_l O zf gen gb
  have eq : e' = e := by
    funext a
    obtain_dep ⟨v,cv,_⟩ := zf_check_l M zf row.base a
    exact qval_unique_l (val a v cv) (chk a v cv)
  subst e'
  exact outcome_before Z ez e inj part O bank gen fn rel (good A gen gq e chk F vf)

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
