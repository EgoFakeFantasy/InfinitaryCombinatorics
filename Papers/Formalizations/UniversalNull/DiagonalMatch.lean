import Formalizations.UniversalNull.DiagonalPool

/-! The first action moves names, then the second acts in the target
extension. Work with all representatives of the transformed conditions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B

variable (M : Structure.{u}) in
set_predicate Match_d / matchStep_m (B R C g H x y) in M :=
  ⟪x ∈ C ∧ y ∈ C ∧ ∃ p s q u v, kpair_sat_l(x,p,s) ∧ kpair_sat_l(y,q,u) ∧
    entry_sat_l(p,q,g) ∧ nmap_sat_l(g,s,v) ∧ rel_force_sat_l(B,R,B,H,q,v,u)⟫

variable (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
    (pool : Name_pool_d M B A t W) (step : Two_step_d M B R B b A T W C S)
    (aut : Aut_d M B R B g) (motion : FibreAut_d M B R A T H)

include Z enum onto ord names top step pool aut motion

theoremₛ match_forward (hx : M.mem x C) : ∃ y, M.mem y C ∧ Match_d M B R C g H x y := by
  obtain_dep ⟨p,s,xp,hs,hp,mem⟩ := (step.conditions x).mp hx
  obtain_dep ⟨q,pq⟩ := aut.total p hp.1
  obtain_dep ⟨v,sv⟩ := nmap_exists_l M zf g s
  have nv := nmap_name_l M zf (fun a b e => (aut.domain a b e).2) sv
  have mv := (move_member Z enum onto ord names aut pq ⟨W,hs,step.closed⟩ sv).mp mem
  obtain_dep ⟨u,y,yq,hy,vu⟩ := image_in_pool Z enum onto ord top names pool step motion
    (aut.domain p q pq).2 nv mv
  exact ⟨y,hy,hx,hy,p,s,q,u,v,xp,yq,pq,sv,vu⟩

theoremₛ match_backward (hy : M.mem y C) : ∃ x, Match_d M B R C g H x y := by
  obtain_dep ⟨q,u,yq,hu,hq,mem⟩ := (step.conditions y).mp hy
  obtain_dep ⟨p,pq⟩ := aut.onto q hq.1
  have hp := (aut.domain p q pq).1
  have nu : Name_d M B u := ⟨W,hu,step.closed⟩
  obtain_dep ⟨v,d,dq,hd,vu⟩ := preimage_in_pool Z enum onto ord top names pool step motion hq.1 nu mem
  obtain ⟨hv,_,mv⟩ := (two_step_mem_l step dq).mp hd
  have nv : Name_d M B v := ⟨W,hv,step.closed⟩
  obtain_dep ⟨s,ns,sv⟩ := aut_nmap_onto_l zf aut nv
  have ms := (move_member Z enum onto ord names aut pq ns sv).mpr mv
  obtain_dep ⟨r,x,hr,xp,hx,eq⟩ := two_step_represent_l ord zf step pool ns
    ⟨hp,Insertion.proper Z hp,top p hp⟩ ms
  obtain_dep ⟨a,ra⟩ := nmap_exists_l M zf g r
  have na := nmap_name_l M zf (fun i j ij => (aut.domain i j ij).2) ra
  have av := (aut_eq_force_l zf aut ⟨W,hr,step.closed⟩ ns ra sv pq).mp eq
  exact ⟨x,hx,hy,p,r,q,u,a,xp,yq,pq,ra,(rel_force_congr_l ord zf motion.1 na nu nv nu
    hq.1 hq.2.1 av (eq_force_refl_l ord zf hq.1 nu)).mpr vu⟩

omit top pool in
theoremₛ match_order (xy : Match_d M B R C g H x y) (ab : Match_d M B R C g H a d) :
    ent x a S ↔ ent y d S := by
  obtain_dep ⟨hx,hy,p,s,q,u,v,xp,yq,pq,sv,vu⟩ := xy
  obtain_dep ⟨ha,hd,i,l,j,k,m,ai,dj,ij,lm,mk⟩ := ab
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step xp).mp hx).1,step.closed⟩
  have nl : Name_d M B l := ⟨W,((two_step_mem_l step ai).mp ha).1,step.closed⟩
  have nu : Name_d M B u := ⟨W,((two_step_mem_l step yq).mp hy).1,step.closed⟩
  have nk : Name_d M B k := ⟨W,((two_step_mem_l step dj).mp hd).1,step.closed⟩
  have valid r t (rt : ent r t g) := (aut.domain r t rt).2
  have nv := nmap_name_l M zf valid sv
  have nm := nmap_name_l M zf valid lm
  rw [two_step_le_l step hx ha xp ai,two_step_le_l step hy hd yq dj,aut_below_l aut ij pq]
  apply and_congr_right
  intro qj
  have mk' := (rel_force_regular_l ord zf motion.1 nm nk).1 j q (valid i j ij) qj mk
  exact (move_order Z enum onto ord names aut pq ns nl sv lm).trans
    (aut_order Z enum onto ord names motion qj.1 nv nm nu nk vu mk')

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
