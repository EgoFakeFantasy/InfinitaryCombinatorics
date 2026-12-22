import Formalizations.UniversalNull.OpenPart
import Formalizations.UniversalNull.PositiveGround
import Formalizations.UniversalNull.GenericBoolean
import YesMetaZFC.Model.Forcing.Ground.OrderCongruence

/-! Pass between a stage and the positive part of its regular-open completion, preserving the ground embedding even with the restricted order relation. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Birth
variable (alg : BooleanZF.Cba_d pairs D V z) (part : PositivePart_d M D V z I J)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)

theoremₛ part_edges (part : PositivePart_d M D V z I J) (px : M.mem x I) (py : M.mem y I) :
    ent x y V ↔ ent x y J :=
  ⟨fun e => (part.2 x y).mpr ⟨px,py,e⟩,fun e => ((part.2 x y).mp e).2.2⟩

include Z part in
theoremₛ part_filter {Ξ : M.Domain → Prop} (gg : Generic_d M D V z Ξ) :
    Generic_d M I J I Ξ := by
  apply (generic_order_l (fun _ _ h k => part_edges part h k) Ξ).mp
  have mem p (gp : Ξ p) := (part.1 p).mpr (gg.proper _ gp)
  refine ⟨fun p gp => ⟨mem p gp,proper Z (mem p gp)⟩,gg.inhabited,?_,gg.directed,?_⟩
  · exact fun p q gp hq pq => gg.upward p q gp ((part.1 q).mp hq).1 pq
  intro p gp E dense
  refine gg.meets _ gp E ?_
  intro q qp
  have hq := (part.1 _).mpr ⟨qp.1,qp.2.1⟩
  obtain_dep ⟨r,rq,re⟩ := dense q ⟨hq,proper Z hq,qp.2.2⟩
  exact ⟨r,⟨((part.1 _).mp rq.1).1,((part.1 _).mp rq.1).2,rq.2.2⟩,re⟩

include Z big reg part in
theoremₛ completed_filter {Ω : M.Domain → Prop} (gc : Generic_d M C S C Ω) :
    Generic_d M I J I (fun Y => M.mem Y D ∧ ∃ p, Ω p ∧ M.mem p Y) :=
  part_filter Z part (generic_completion Z big reg gc)

include alg part big reg in
theoremₛ open_stage_ground (hc : M.mem c C) (top : ∀ x, M.mem x C → ent x c S)
    {Ξ : M.Domain → Prop} (gg : Generic_d M I J I Ξ) (ga : Ξ a)
    (ι : M.Domain → (extension_l M zf I J I Ξ).Domain)
    (chk : ∀ x t, Check_d M a x t → Qval_d M I J I Ξ t (ι x)) :
    ∃ Ω, Generic_d M C S C Ω ∧ (∀ Y, Ξ Y ↔ M.mem Y D ∧ ∃ p, Ω p ∧ M.mem p Y) ∧
      Miso_over_d (extension_l M zf C S C Ω) (extension_l M zf I J I Ξ)
        (Gval_d M C S C Ω) (fun x y => ι x = y) := by
  have rel x y (hx : M.mem x I) (hy : M.mem y I) := part_edges part hx hy
  have raw := (positive_opens Z hc reg alg part.1).1
  have gen := (generic_order_l rel Ξ).mpr gg
  obtain_dep ⟨F,ff,map,great,law⟩ := completion_principal Z big hc top reg
  have dense := principal_dense Z reg part.1 ff map law
  obtain ⟨small,eq⟩ := recover_completion Z big reg alg ff map great law (positive_generic Z alg part.1 gen)
  have iso := (dense.ground_l zf big raw gen).trans_l (extension_order_congr_l zf rel)
  obtain_dep ⟨m,vals,mi,mo,over⟩ := iso
  have ord := part_order Z alg (fun _ h => h) part
  exact ⟨_,small,fun Y => Iff.of_eq (congrFun eq Y),m,vals,mi,mo,fun x y =>
    (over x y).trans (gval_check_map_l ord zf gg ga ι chk _ _)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
