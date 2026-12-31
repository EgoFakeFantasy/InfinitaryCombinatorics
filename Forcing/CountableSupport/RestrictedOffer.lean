import RestrictedCentered
import RestrictedDomination
import RestrictedCapture
import SmallOffer

/-! The same guardrail request covers both restrictions. The parameter records the original list, including repeated entries. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Restricted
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
open CantorMass Stem Localization
variable {φ χ₀ : BinarySchema 1}
variable (I₀ : kpair_convention_l.Interpretation M) (φ χ₀ : BinarySchema 1) in
set_predicate Offer_d / offer_m (w a u) in M using I₀ :=
  ⟪∃ μ S R D T B V t, Matrix.Triple_d(a,w,μ,S) ∧ Matrix.Triple_d(u,B,V,t) ∧
    (∀ y, y ∈ R ↔ ∃ i, entry_sat_l(i,y,S)) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(B,μ) ∧
    Stem.order_sat_l[φ,χ₀] (w,D,T,t) ∧ Slice_d(R,D,T,B,V)⟫

noncomputable def request (φ χ₀ : BinarySchema 1) : BinarySchema 1 :=
  ⟨.of_open (offer_m φ χ₀ (.bound 2) (.bound 1) .newest)
    (offer_m_freeClosed φ χ₀ _ _ _ rfl rfl rfl)⟩

theoremₛ offer_iff : FormulaAt_d M (request φ χ₀) w a u ↔ Offer_d pairs φ χ₀ w a u := by
  let η : Env M 1 := ⟨Surface.sp_cons w Fin.elim0,fun _ => w⟩
  exact (BinarySchema.read_open _ _ η a u).trans
    (offer_sat_l pairs φ χ₀ Z.1 ((η.push a).push u) (.bound 2) (.bound 1) .newest)

theoremₛ candidate (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (le : M.MemberSubset μ θ) (rows : BaireRows_d pairs w μ S) (tag : key a w μ S)
    (base : Stem.Base.{u} φ) (down : Hereditary M φ w) (sx : card X w)
    (info : ∀ s F, Admits (M := M) φ w s F → M.mem s X ∧ fin w F)
    (ccc : ∀ D T t, Stem.Order_d φ χ₀ pairs w D T t → Ccc_d M pairs w D T D) :
    Small.Candidate_d pairs (request φ χ₀) w θ a := by
  obtain_dep ⟨_,fn⟩ := rows.1
  obtainₛ R,ran := ⟪ranₛ(S)⟫
  have sz := small_range Z inf.1.1 (reflexive_size Z μ) fn.1 fn.2.1 ran
  obtain_dep ⟨D,T,t,pos⟩ := Stem.make Z φ χ₀ w
  obtain_dep ⟨B,V,part⟩ := slice Z R D T
  obtain ⟨pre,top'⟩ := valid Z hw base pos part
  obtain_dep ⟨u,code⟩ := Matrix.triple Z B V t
  have small' := size Z hw inf sz pos part sx info
  exact ⟨B,V,t,pre,top',chain Z down pos part (ccc D T t pos),compose_size Z small' (inc Z le),
    u,code,(offer_iff Z).mpr ⟨μ,S,R,D,T,B,V,t,tag,code,ran,small',pos,part⟩⟩

end Guardrail.Restricted
end InfinitaryCombinatorics.CountableSupport
