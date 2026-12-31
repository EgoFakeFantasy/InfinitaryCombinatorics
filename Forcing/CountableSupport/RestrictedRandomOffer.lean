import PredictionFamily
import RestrictedRandomDense

/-! Install a restricted random factor with size bounded by the requested list length, independently of the palette size. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Random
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
open Prediction
open DiagramCodes InternalRelation
open CantorMass
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Offer_d / offer_m (w a u) in M using I₀ :=
  ⟪∃ E μ S R I V T, Matrix.Triple_d(a,E,μ,S) ∧ Matrix.Triple_d(u,I,V,T) ∧
    (∀ y, y ∈ R ↔ ∃ i, entry_sat_l(i,y,S)) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(I,μ) ∧ Order_d(w,E,R,I,V,T)⟫

noncomputable def request : BinarySchema 1 :=
  ⟨.of_open (offer_m (.bound 2) (.bound 1) .newest)
    (offer_m_freeClosed _ _ _ rfl rfl rfl)⟩

theoremₛ offer_iff : FormulaAt_d M request w a u ↔ Offer_d pairs w a u := by
  let η : Env M 1 := ⟨Surface.sp_cons w Fin.elim0,fun _ => w⟩
  exact (BinarySchema.read_open _ _ η a u).trans
    (offer_sat_l pairs Z.1 ((η.push a).push u) (.bound 2) (.bound 1) .newest)

theoremₛ candidate (hw : M.IsOmega w) (alpha : RandomCode.Alphabet_d pairs w E)
    (inf : M.IsInfiniteCardinal pairs w μ) (le : M.MemberSubset μ θ)
    (rows : BaireRows_d pairs w μ S) (tag : key a E μ S) :
    Small.Candidate_d pairs request w θ a := by
  obtain_dep ⟨_,fn⟩ := rows.1
  obtainₛ R,ran := ⟪ranₛ(S)⟫
  have size := small_range Z inf.1.1 (reflexive_size Z μ) fn.1 fn.2.1 ran
  obtain_dep ⟨I,V,T,si,spec⟩ := construct Z hw alpha inf size
    (fun y hy => ((ran y).mp hy).elim fun i iy => rows.2 i y iy)
  obtain_dep ⟨u,code⟩ := Matrix.triple Z I V T
  obtain ⟨pr,tp⟩ := positive_preorder Z spec.1
  exact ⟨I,V,T,pr,tp,positive_ccc Z hw spec.1,compose_size Z si (inc Z le),
    u,code,(offer_iff Z).mpr ⟨E,μ,S,R,I,V,T,tag,code,ran,si,spec⟩⟩

variable (tag : key a E μ S) (result : Small.Solution_d pairs request w θ P o A a Q)
include tag result

theoremₛ solution (hw : M.IsOmega w) :
    Measured_d pairs w P Q ∧ ∃ C, Dense_set_d M P Q P C ∧ card C μ := by
  obtain_dep ⟨I,V,T,f,⟨_,_,_,_,u,key',test⟩,pr,⟨C,dense,sz⟩,_⟩ := result
  obtain_dep ⟨_,_,_,_,_,_,_,tag',key'',_,si,spec⟩ := (offer_iff Z).mp test
  obtain ⟨rfl,rfl,rfl⟩ := triple_unique tag tag'
  obtain ⟨rfl,rfl,rfl⟩ := triple_unique key' key''
  exact ⟨measured_pullback Z hw spec.1 pr,C,dense,compose_size Z sz si⟩

end Guardrail.Random
end InfinitaryCombinatorics.CountableSupport
