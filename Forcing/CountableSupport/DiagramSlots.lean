import DiagramBaire
import CantorCross
import RandomComparison
import HullOneRound
import ConeReductionLaw

/-! Absolute localization widths, including internally finite slots. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
open WidthCoding

variable (I : kpair_convention_l.Interpretation M) in
/-- A finite upper bound for each row. The relation is tested
only on subsets of ω × ω in the application. -/
set_predicate Rows_d / rows_m (w h s) in M using I :=
  ⟪∀ i ∈ w, ∃ k ∈ w, entry_sat_l(i,k,h) ∧
    ∃ A, A ⊆ w ∧ Formula.satisfies_cardinalLessOrEqual_iff(A,k) ∧
      ∀ a ∈ w, entry_sat_l(i,a,s) → a ∈ A⟫

theoremₛ rows_iff : Rows_d pairs w h s ↔ Bounded pairs w h s := by
  constructor
  · intro ok i hi
    obtain_dep ⟨k,hk,ik,A,_,cap,read⟩ := ok i hi
    exact ⟨k,hk,ik,A,cap,read⟩
  intro ok i hi
  obtain_dep ⟨k,hk,ik,A,cap,read⟩ := ok i hi
  obtain_dep ⟨B,tr⟩ := trace Z A w
  exact ⟨k,hk,ik,B,fun a ha => ((tr a).mp ha).2,
    subset_size Z (fun a ha => ((tr a).mp ha).1) cap,
    fun a ha ia => (tr a).mpr ⟨read a ha ia,ha⟩⟩

variable {K : Structure.{u}} (C : K.Models ZFC)
    (e : M.Domain → K.Domain) (inj : Function.Injective e)
    (full : ∀ a y, K.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include Z C inj full

/-- Pull a possibly nonstandard finite slot back from the larger
model before reflecting the comparison with its width. -/
theoremₛ image_rows (hw : M.IsOmega w) (nat : K.IsOmega (e w)) :
    Rows_d (pairing C) (e w) (e h) (e s) ↔ Rows_d pairs w h s := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  have mem {a b} : K.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  constructor
  · intro ok i hi
    obtain_dep ⟨n,hn,en,U,sub,cap,hit⟩ := ok (e i) (mem.mpr hi)
    obtain ⟨k,hk,rfl⟩ := (full w n).mp hn
    obtain_dep ⟨A,aw,fa,rfl⟩ := Mad.Blocks.finite_pull Z C e inj full hw nat sub ⟨e k,hn,cap⟩
    exact ⟨k,hk,(edge _ _ _).mpr en,A,aw,(RandomCode.finite_le Z C e inj full hw nat fa).mp cap,
      fun a ha ia => mem.mp (hit (e a) (mem.mpr ha) ((edge _ _ _).mp ia))⟩
  intro ok n hn
  obtain ⟨i,hi,rfl⟩ := (full w n).mp hn
  obtain_dep ⟨k,hk,ik,A,aw,⟨f,ff⟩,hit⟩ := ok i hi
  refine ⟨e k,mem.mpr hk,(edge _ _ _).mp ik,e A,?_,⟨e f,image_injection_l e inj full ff⟩,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := (full A x).mp hx
    exact mem.mpr (aw a ha)
  intro x hx ix
  obtain ⟨a,ha,rfl⟩ := (full w x).mp hx
  exact mem.mpr (hit a ha ((edge _ _ _).mpr ix))

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
