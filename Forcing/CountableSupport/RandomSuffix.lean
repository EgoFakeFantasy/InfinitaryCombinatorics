import RandomFusion
import ChartGeneric
import TraceCommon

/-! A single chart name for the active successor rows and their factor values. -/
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

variable (M : Structure.{u}) in
set_predicate Wire_d / wire_m (α B b t D h) in M :=
  ⟪∃ H, RowQuotient.chartName_sat_l(D,α,B,b,t,D,H,h) ∧
    ∀ d ∈ D, ∀ p ∈ D, RowQuotient.rowHit_sat_l(H,b,d,p) ↔ Formula.satisfies_extensionalEq_iff_eq(d,p)⟫

include Z in
/-- Use the existing table name on the diagonal of D. The value
of the resulting name pairs each active row with its last coordinate. -/
theoremₛ wire (row : Row_stage_d M α B R b)
    (two : Two_step_d M B R B b A T L C S) (repr : Row_repr_d M α t C S D V) :
    ∃ h, Wire_d M α B b t D h := by
  obtainₛ W,wd := ⟪B × D⟫ using pairs
  obtainₛ P,pd := ⟪W × D⟫ using pairs
  obtainₛ H,cut := ⟪y ∈ P | ∃ a d, kpair_sat_l(y,a,d) ∧ kpair_sat_l(a,b,d)⟫
  obtain_dep ⟨h,chart⟩ := chart_name Z row two repr D H
  refine ⟨h,H,chart,?_⟩
  intro d hd p hp
  constructor
  · rintro ⟨a,bd,y,ap,hy⟩
    obtain_dep ⟨_,a',d',tag,tag'⟩ := (cut y).mp hy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ap tag
    exact (kpair_injective_l M bd tag').2
  rintro rfl
  obtain_dep ⟨a,ba⟩ := (pairs).total b d
  obtain_dep ⟨y,ad⟩ := (pairs).total a d
  exact ⟨a,ba,y,ad,(cut y).mpr ⟨(pd y).mpr ⟨a,(wd a).mpr ⟨b,row.base,d,hd,ba⟩,d,hd,ad⟩,a,d,ad,ba⟩⟩

def Suffix (α B R t D : M.Domain) (Ω : M.Domain → Prop)
    (p : M.Domain) (v : (later).Domain) : Prop :=
  M.mem p D ∧ ∃ a s, Ω a ∧ Row_append_d M α t a s p ∧ Qval_d M B R B Ω s v

def Diagram (α B R t D : M.Domain) (Ω : M.Domain → Prop)
    (e : M.Domain → (later).Domain) (Q π : (later).Domain) : Prop :=
  Laver.Chart_d (later) (e D) Q π ∧
  ∀ d, M.mem d D → ∀ v, Entry_d (later) (e d) v π ↔ Suffix Z α B R t D Ω d v

theoremₛ wire_value (row : Row_stage_d M α B R b)
    (two : Two_step_d M B R B b A T L C S) (repr : Row_repr_d M α t C S D V)
    (name : Wire_d M α B b t D h)
    (gen : Generic_d M B R B Ω) (e : M.Domain → (later).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M B R B Ω c (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ p, M.mem p a ∧ e p = y) (inj : Function.Injective e)
    {Q π : (later).Domain} (va : Qval_d M B R B Ω A Q) (vh : Qval_d M B R B Ω h π) :
    Diagram Z α B R t D Ω e Q π := by
  obtain_dep ⟨H,chart,diag⟩ := name
  obtain ⟨fn,law⟩ := chart_value Z row two repr chart gen e chk all inj va vh
  refine ⟨fn,?_⟩
  intro d hd v
  rw [law d hd]
  constructor
  · rintro ⟨p,a,s,hp,ga,app,vs,hit⟩
    have same := (diag d hd p hp).mp hit
    subst p
    exact ⟨hd,a,s,ga,app,vs⟩
  rintro ⟨_,a,s,ga,app,vs⟩
  exact ⟨d,a,s,hd,ga,app,vs,(diag d hd d hd).mpr rfl⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
