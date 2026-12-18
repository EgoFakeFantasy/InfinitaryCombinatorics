import ConeStock

/-! Cones on a common trace of the forcing, with a shared order code. -/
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
/-- Require a property of a common H by adding one closure rule.
Conjunction does not require any definability of the properties. -/
def Controls (w : M.Domain) (P₀ : M.Domain → Prop) : Prop :=
  ∃ F, Rule_d pairs w F ∧ ∀ H, Stable_d pairs w F H → P₀ H

variable {P₀ Q₀ : M.Domain → Prop}

theoremₛ Controls.and (hw : M.IsOmega w) (u : Controls Z w P₀) (v : Controls Z w Q₀) :
    Controls Z w (fun H => P₀ H ∧ Q₀ H) := by
  obtain_dep ⟨A,r,p⟩ := u
  obtain_dep ⟨B,s,q⟩ := v
  obtain_dep ⟨F,ok,split⟩ := combine Z hw (omega_size Z hw) r s
  refine ⟨F,ok,fun H st => ?_⟩
  obtain ⟨a,h⟩ := (split H).mp st
  exact ⟨p H a,q H h⟩

theoremₛ Controls.map (u : Controls Z w P₀) (f : ∀ H, P₀ H → Q₀ H) :
    Controls Z w Q₀ := by
  obtain_dep ⟨A,r,p⟩ := u
  exact ⟨A,r,fun H st => f H (p H st)⟩

def Retains (ψ : BinarySchema 1) (w D V b c N L S E H : M.Domain) : Prop :=
  ∀ B R X, Trace_d M D H B → RegularPart_d pairs w D V B R → M.mem b B →
    Trace_d M S H X → On_d (M := M) ψ B R b c N L X E

variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (hw : M.IsOmega w) (O : order D V D) (cc : Ccc_d M pairs w D V D)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
include enum surj hw O cc hb top

/-- The order relation R can be chosen *after* combining the
rules. Its behaviour off the suborder is immaterial. -/
theoremₛ control {ψ : BinarySchema 1} (abs : Absolute.{u} ψ.code.erase)
    (sn : card N w) (sl : card L w) (pre : Preord_d M S E) (dir : Strong_d pairs w S E)
    (forced : On_d (M := M) ψ D V b c N L S E) :
    Controls Z w (Retains Z ψ w D V b c N L S E) := by
  obtain_dep ⟨a,P,Q,T,ca,p,q,code,cone⟩ :=
    stock_cone Z ψ hw O cc hb top sn sl pre dir forced
  obtain_dep ⟨F,r,part⟩ := part_rule Z hw (omega_size Z hw) O cc hb sn sl p q cone
  refine ⟨F,r,fun H st B R X db reg bb sx => ?_⟩
  obtain_dep ⟨_,U,W,_,pp,qq,u,v,sm⟩ := part H st B X db sx
  have bt i (hi : M.mem i B) := (reg.1.2 i b).mpr ⟨hi,bb,top i (reg.1.1 i hi)⟩
  have na := check_name_l M (check_range_l M zf) bb ca
  have read : Test_d M ψ B R a U W T :=
    restrict_test Z enum surj reg.2.1 O reg.2.2.2 abs na
      (fun x hx => ⟨((pp x).mp hx).1,simple_name Z bb ((u x).mp hx).1⟩)
      (fun y hy => ⟨((qq y).mp hy).1,simple_name Z bb ((v y).mp hy).1⟩) code
  obtain_dep ⟨n,cn,_⟩ := zf_check_l M zf bb N
  obtain_dep ⟨l,cl,_⟩ := zf_check_l M zf bb L
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf bb X
  obtain_dep ⟨t,ct,_⟩ := zf_check_l M zf bb E
  have lift := FirstOrderSemantics.sound_l Z (derives_realization ψ)
  rw [Structure.satisfiesSentence_iff] at lift
  refine ⟨a,n,l,s,t,ca,cn,cl,cs,ct,?_⟩
  exact (realizationLaw_sat_l ψ (pairing Z) Z.1 (Definable.nilEnv w)).mp (lift (fun _ => w))
    w w B R b N L c a U W T X E n l s t hw (omega_size Z hw) reg.2.1 reg.2.2.1 bb bt sn
    u v read sm ca cn cl cs ct

end Submatrix
end InfinitaryCombinatorics.CountableSupport
