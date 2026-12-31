import PredictionImage
import CenteredReading
import PredictionTransfer
import PredictionCompact

/-! Finite choices suffice to predict arbitrarily long binary prefixes. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
open Matrix Submatrix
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
open DiagramCodes InternalRelation
theoremₛ difference_tail (hw : M.IsOmega w) (target : Target_d pairs w κ)
    (law : MatchAll_d M w A) (victory : Victory_d pairs w κ A) :
    Tail pairs (WidthCoding.functions pairs w (fun x y => ¬ Stem.Matches_d M w x y)) κ := by
  obtain_dep ⟨f,rows,ok⟩ := victory
  refine ⟨f,rows.1,rows.2,fun y fy => ?_⟩
  change func y w w at fy
  obtain_dep ⟨a,ha,after⟩ := tail_matches Z hw target ok fy (by
    intro n x nx
    exact ⟨w,law n (fy.input_mem_of_pairMember nx),fy.output_mem_of_pairMember nx⟩)
  exact ⟨a,ha,fun i hi ai v iv no => no (after i hi ai v iv)⟩

/-- Data chosen before forcing. Only the opponent to be coded can be new. -/
def Prefixes (I₀ : kpair_convention_l.Interpretation M) (w A : M.Domain) : Prop :=
  ∃ B E h a, Mad.Blocks.Space I₀ w B ∧ M.IsSetInjectionFromTo I₀ E B w ∧
    M.IsSetFunctionFromTo I₀ h w w ∧ (∀ i m, Entry_d M i m h → M.SuccessorOf m i) ∧
    Narrow.Positive_d I₀ w a ∧ (∀ i b, Entry_d M i b a → CantorMass.Alphabet_d M h E i b) ∧
    MatchBelow_d M w A a

theoremₛ prefixes (hw : M.IsOmega w) : ∃ A, Prefixes pairs w A := by
  obtain_dep ⟨B,blocks,⟨E,names⟩⟩ := Mad.Blocks.space Z hw
  obtain_dep ⟨h,width,step⟩ := Narrow.successor_width Z hw
  obtain_dep ⟨a,pos,bound⟩ := CantorMass.alphabets Z hw blocks names width.1.1
  obtain_dep ⟨A,ok⟩ := bounded_matches Z hw pos
  exact ⟨A,B,E,h,a,blocks,names,width.1.1,step,pos,bound,ok⟩

theoremₛ prefix_tests (code : Prefixes pairs w A) :
    Alphabet_d M w A ∧ Compact_d pairs w A := by
  obtain_dep ⟨_,_,_,a,_,_,_,_,pos,_,ok⟩ := code
  refine ⟨match_alphabet Z (fun n hn => ?_),compact_matches Z pos.1 ok⟩
  obtain_dep ⟨b,_,nb⟩ := pos.1.2.2 n hn
  exact ⟨b,ok n hn b nb⟩

theoremₛ image_prefixes {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC)
    (e₀ : M.Domain → K₀.Domain) (inj : Function.Injective e₀)
    (full : ∀ a y, K₀.mem y (e₀ a) ↔ ∃ t, M.mem t a ∧ e₀ t = y)
    (hw : M.IsOmega w) (code : Prefixes pairs w A) :
    Prefixes (pairing C₀) (e₀ w) (e₀ A) := by
  obtain_dep ⟨B,E,h,a,blocks,names,fh,step,pos,alpha,ok⟩ := code
  have nat := image_omega_kp_l e₀ inj full zf (ZF.modelsKP (ZFC.models_zf_l C₀)) hw
  refine ⟨e₀ B,e₀ E,e₀ h,e₀ a,Mad.Blocks.image_space Z C₀ e₀ inj full hw nat blocks,
    image_injection_l e₀ inj full names,image_function_l e₀ inj full fh,?_,
    Narrow.image_positive Z C₀ e₀ inj full pos,CantorMass.image_alphabet Z C₀ e₀ inj full alpha,
    image_below Z C₀ e₀ inj full ok⟩
  intro i m im
  obtain_dep ⟨j,l,jl,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 e₀ inj full im
  exact (image_successor_iff_l kp C₀.1 e₀ inj full).mp (step j l jl)

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
