import Formalizations.CHBracket.RowFactorization
import Formalizations.CHBracket.AlternatingCollapse

/-!
# A factor is either Sacks or countably closed
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

def Factor (Z : S.Models ZFC) (w : S.Domain) (η : Env S 3) :=
  Formula.satisfies η Sacks.formula.code.erase ∨
    (Cond_order_d S (η.bound 1) (η.bound 2) (η.bound 1) ∧
      Top_d (η.bound 1) (η.bound 2) (η.bound 0) ∧
      Closed_d (pairing Z) (η.bound 1) (η.bound 2) (η.bound 1) w)

theorem Factor.top {w η} (h : Factor Z w η) :
    Top_d (η.bound 1) (η.bound 2) (η.bound 0) :=
  h.elim (fun a => (Sacks.ordered.valid S Z η a).2) (fun a => a.2.1)



namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

variable {γ α β B R C T D V : S.Domain} {U : S.Domain → Prop}
local notation "cut" => (fun p => S.mem p B ∧ U p)
local notation "early" => P.ext B R (fun p => S.mem p B ∧ U p)
local notation "late" => P.ext D V U
variable {W X Y : S.Domain}

theorem factors (s : S.SuccessorOf β α) (h : P.Row α B R) (l : P.Row β D V)
    (gen : Generic_d S D V D U) :
    ∃ (e : S.Domain → (early).Domain) (m : P.Ground B R cut e) (η : Env early 3)
      (H : (early).Domain → Prop), Factor m.zfc (e P.ω) η ∧
      Generic_d early (η.bound 1) (η.bound 2) (η.bound 1) H ∧
      Miso_over_d late
        (extension_l early (ZFC.models_zf_l m.zfc) (η.bound 1) (η.bound 2) (η.bound 1) H)
        (Gval_d S D V D U)
        (fun x => Gval_d early (η.bound 1) (η.bound 2) (η.bound 1) H (e x)) := by
  have O := (P.stable h).1.order
  rcases P.alternative s h l with t | ⟨Y,t⟩
  · obtain ⟨A,L,u,r,p,a⟩ := P.tree_names h t
    obtain ⟨nt,_,nu,_,_,_,_,_,force⟩ := (Definable.decode P.z Sacks.formula _ _ _ _ _ _ _).mp a
    obtain ⟨g,e,m,Q,J,H,vq,vj,hg,over⟩ := P.decompose s h l r nt p gen
    obtain ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := cut) nu
    let η : Env early 3 := (((Definable.nilEnv Q).push J).push Q).push y
    let σ := (((Definable.nilEnv B).push L).push A).push u
    have vals : ∀ i, Qval_d S B R B cut (σ.bound i) (η.bound i) :=
      Fin.cases vy (Fin.cases vq (Fin.cases vj (fun i => Fin.elim0 i)))
    have gb := P.base h g
    have sat := (forcing_closed_truth_l (ZFC.models_zf_l P.z) O g
      Sacks.formula.code.erase Sacks.formula.code.closed σ η vals).mp
        ⟨P.b,gb,force P.b gb.1 (g.proper P.b gb).2⟩
    exact ⟨e,m,η,H,.inl sat,hg,over⟩
  obtain ⟨w,x,y,A,L,u,hw,hx,hy,hn,r⟩ := t
  have row := (P.stable h).1
  have b := row.base
  have p := (collapse_names_closed_l O P.z P.hw b hw
    (below_refl_l O b (fun a => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) B (a ▸ b))) hn).1
  obtain ⟨g,e,m,Q,J,H,vq,vj,hg,over⟩ := P.decompose s h l r hn.1.2.1 p gen
  have spec := P.collapse_value h g m hw hx hy hn vq vj
  obtain ⟨o,empty,_⟩ := m.nat.1.1
  obtain ⟨ord,top⟩ := coll_spec_top_l (pairing m.zfc) spec empty
  have co : Cond_order_d early Q J Q := ⟨ord.1,ord.2,fun p _ l =>
    (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l m.zfc)) Q ((spec.2.2 p Q).mp l).2.1).elim⟩
  let η : Env early 3 := (((Definable.nilEnv Q).push J).push Q).push o
  exact ⟨e,m,η,H,.inr ⟨co,top,coll_spec_closed_l m.zfc m.nat spec⟩,hg,over⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
