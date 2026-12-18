import PredictionEstimate

/-! Preserve localization prediction across a measured factor by one uniform finite amplification. -/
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
open CantorMass
theoremₛ measured_good (hw : M.IsOmega w) (target : Target_d pairs w κ)
    (pre : Preord_d M P Q) (mass : Measured_d pairs w P Q)
    (fr : func r w w) (width : Widths_d pairs w r A) :
    Good_d M w κ A P Q := by
  intro L H ok h flood d hd k hk respond
  obtain_dep ⟨T,I,f,data⟩ := mass
  obtain_dep ⟨a,S,c,R,ha,co,ri,heavy,cell,attach⟩ := uniform_mass Z hw target pre data flood
  obtain_dep ⟨l,step,hl⟩ := hw.1.2 a ha
  obtainₛ D,pd := ⟪𝒫(l)⟫
  obtainₛ K,dd := ⟪D × d⟫ using pairs
  have fd : fin w d := ⟨d,hd,reflexive_size Z d⟩
  obtain_dep ⟨j,hj,kj⟩ := ZF.finite_product_l pairs zf hw (small_words Z hw hl pd) fd dd
  apply defeat Z co ok hj hk
  intro n hn kn
  obtain_dep ⟨m,hm,nm⟩ := fr.2.2 n hn
  obtainₛ X,cut := ⟪x ∈ w | ∃ i ∈ S, Matrix.ReadDigit_d(L,H,i,n,x)⟫
  obtainₛ W,dm := ⟪d × m⟫ using pairs
  obtainₛ V,dw := ⟪D × W⟫ using pairs
  obtainₛ B,km := ⟪K × m⟫ using pairs
  obtainₛ Y,jm := ⟪j × m⟫ using pairs
  have fm : fin w m := ⟨m,hm,reflexive_size Z m⟩
  have fv := ZF.finite_product_l pairs zf hw (small_words Z hw hl pd)
    (ZF.finite_product_l pairs zf hw fd fm dm) dw
  have xw : M.MemberSubset X w := fun x hx => ((cut x).mp hx).1
  refine ⟨X,(width n hn m nm j hj X).mpr ⟨xw,Y,jm,?_⟩,
    fun i hi x hx val => (cut x).mpr ⟨hx,i,hi,val⟩⟩
  refine CantorMass.trans Z ?_ (CantorMass.trans Z (unassoc Z dd km dm dw)
    (product Z km jm kj (reflexive_size Z m)))
  apply CantorMass.finite_test Z hw fv
  intro F fx ff
  obtain_dep ⟨g,fn,lab⟩ := labels Z (L := L) (H := H) (n := n) (F := F) attach
    (fun x hx => ((cut x).mp (fx x hx)).2)
  exact estimate Z hw pre data hl step.predecessor_mem pd ri heavy cell co.1 hd respond
    width hn kn nm dm dw ff (fun x hx => xw x (fx x hx)) fn lab

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RandomLaw_d / randomLaw_m () in M using I₀ :=
  ⟪∀ w κ h A P Q, Formula.satisfies_isOmega_iff(w) → Submatrix.target_sat_l(w,κ) →
    preord_sat_l(P,Q) → Measured_d(w,P,Q) →
    Formula.satisfies_isFunctionFromTo_iff(h,w,w) → Widths_d(w,h,A) → Good_d(w,κ,A,P,Q)⟫

noncomputable def randomLaw : Sentence := ⟨randomLaw_m,randomLaw_m_freeClosed⟩

theoremₛ derives_randomLaw : Derives ZFC randomLaw := by
  apply Values.derive_on_countable_grounds
  intro M Z _ _ η
  exact (randomLaw_sat_l (pairing Z) Z.1 η).mpr fun _ _ _ _ _ _ hw t p a b c =>
    measured_good Z hw t p a b c

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
