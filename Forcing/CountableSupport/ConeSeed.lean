import ConeChain
import ConeControl

/-! Keep a long sequence of escaping names inside the suborder. -/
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
variable (I : kpair_convention_l.Interpretation M) (ψ : BinarySchema 1) in
/-- A list of names, each later value escaping every earlier one. -/
set_predicate Climb_d / climb_m (w D V b c N γ) in M using I :=
  ⟪∃ a P f, check_sat_l(b,c,a) ∧ Pool_d(w,b,D,N,P) ∧
    Formula.satisfies_isFunctionFromTo_iff(f,γ,P) ∧ ∀ i j x y, i ∈ j →
      entry_sat_l(i,x,f) → entry_sat_l(j,y,f) → Forced_d[opposite ψ] (D,V,a,x,y)⟫

variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (hw : M.IsOmega w) (O : order D V D) (cc : Ccc_d M pairs w D V D)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
include enum surj hw O cc hb top

omit enum surj in
theoremₛ climb {ψ : BinarySchema 1} (sz : card N w) (o : ord γ)
    (inf : card w γ) (pre : Preord_d M S E) (dir : Strong_d pairs γ S E)
    (onSet : On_d (M := M) (opposite ψ) D V b c N N S E) :
    Climb_d pairs ψ w D V b c N γ := by
  obtain_dep ⟨a,P,Q,T,ca,p,q,code,h⟩ :=
    stock_cone Z (opposite ψ) hw O cc hb top sz sz pre
      (fun A sub size => dir A sub (compose_size Z size inf)) onSet
  have eq := Z.1.eq_of_same_members Q P fun t => (q t).trans (p t).symm
  subst Q
  obtain_dep ⟨f,fn,edges⟩ := build_chain Z hw o (strong_cone Z o dir h)
  exact ⟨a,P,f,ca,p,fn,fun i j x y ij ix jy =>
    (code x (fn.output_mem_of_pairMember ix) y (fn.output_mem_of_pairMember jy)).mp
      (edges i j x y ij ix jy)⟩

omit cc top in
theoremₛ seed {ψ : BinarySchema 1} (abs : Absolute.{u} ψ.code.erase)
    (sz : card N w) (inf : M.IsInfiniteCardinal pairs w γ)
    (start : Climb_d pairs ψ w D V b c N γ) :
    ∃ A, card A γ ∧ M.mem b A ∧ Controls Z w (fun H => M.MemberSubset A H →
      ∀ B R, Trace_d M D H B → RegularPart_d pairs w D V B R →
        Climb_d pairs ψ w B R b c N γ) := by
  obtain_dep ⟨a,P,f,ca,p,fn,edges⟩ := start
  obtainₛ U,ran := ⟪ranₛ(f)⟫
  have sm := small_range Z inf.1.1 (reflexive_size Z γ) fn.1 fn.2.1 ran
  obtain_dep ⟨A,sa,un⟩ := marker Z hw inf sm b
  obtain_dep ⟨F,r,rule⟩ := pool_rule Z hw (omega_size Z hw) hb sz p
  have ba := (un b).mpr (.inr rfl)
  refine ⟨A,sa,ba,F,r,fun H st sub B R tr reg => ?_⟩
  obtain_dep ⟨W,pw⟩ := pool Z ((tr b).mpr ⟨hb,sub b ba⟩) w N
  have bb := (tr b).mpr ⟨hb,sub b ba⟩
  have na := check_name_l M (check_range_l M zf) bb ca
  have nice {i x} (h : ent i x f) :=
    (rule H st B tr x).mpr ⟨fn.output_mem_of_pairMember h,
      sub x ((un x).mpr (.inl ((ran x).mpr ⟨i,h⟩)))⟩
  refine ⟨a,W,f,ca,pw,⟨fn.1,fn.2.1,?_⟩,fun i j x y ij ix jy => ?_⟩
  · intro i hi
    obtain_dep ⟨x,_,ix⟩ := fn.2.2 i hi
    exact ⟨x,(pw x).mpr (nice ix),ix⟩
  exact (forced_suborder Z enum surj reg.2.1 O reg.2.2.2 (absolute_opposite ψ abs)
    na (simple_name Z bb (nice ix).1) (simple_name Z bb (nice jy).1)).mp (edges i j x y ij ix jy)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
