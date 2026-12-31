import GuardrailDecode
import HullClosure

/-! A small family of total guardrails covering all small partial assignments. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Family_d / family_m (ν I X H) in M using I₀ :=
  ⟪(∀ h ∈ H, Formula.satisfies_isFunctionFromTo_iff(h,I,X)) ∧
    ∀ A, A ⊆ I → Formula.satisfies_cardinalLessOrEqual_iff(A,ν) →
      ∀ f, Formula.satisfies_isFunctionFromTo_iff(f,A,X) →
        ∃ h ∈ H, ∀ i y, entry_sat_l(i,y,f) → entry_sat_l(i,y,h)⟫

/-- Use one total function for each code, including codes which
do not describe a function. Only the size of the code set is used. -/
theoremₛ readers (I g : M.Domain) (base : M.mem x X) (o : ord μ) (sz : card C μ) :
    ∃ H, card H μ ∧ (∀ h, M.mem h H → func h I X) ∧
      ∀ c, M.mem c C → ∃ h, M.mem h H ∧ Decodes_d M I X g c h := by
  obtainₛ Y,space := ⟪I ⟶ X⟫ using pairs
  let ρ := (((Definable.nilEnv I).push I).push X).push g
  let φ : BinarySchema 3 := {
    code := closedₛ decodes_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel c h : φ.denote ρ c h ↔ Decodes_d M I X g c h :=
    readₛ decodes_sat_l M Z.1 ((ρ.push c).push h)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := C) (Y := Y) (by
    intro c _
    obtain_dep ⟨h,fh,ok⟩ := decode Z I g c base
    exact ⟨h,(space h).mpr fh,(rel c h).mpr ok⟩)
  obtainₛ H,ran := ⟪ranₛ(f)⟫
  refine ⟨H,small_range Z o sz fn.1 fn.2.1 ran,?_,?_⟩
  · intro h hh
    obtain_dep ⟨_,ch⟩ := (ran h).mp hh
    exact (space h).mp (fn.output_mem_of_pairMember ch)
  intro c hc
  obtain_dep ⟨h,_,ch⟩ := fn.2.2 c hc
  exact ⟨h,(ran h).mpr ⟨c,ch⟩,(rel c h).mp (law c h ch)⟩

/-- Engelking–Karłowicz with a bound on the partial domains.
The set of coordinates embeds into the power set of μ. -/
theoremₛ family (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (big : M.IsInfiniteCardinal pairs w μ) (cap : Capacity_d pairs ν μ)
    (py : M.IsPowerSetOf P μ) (index : card I P) (sx : card X μ) (base : M.mem x X) :
    ∃ H, card H μ ∧ Family_d pairs ν I X H := by
  obtain_dep ⟨g,inj⟩ := index
  obtain_dep ⟨S,stock⟩ := subsets Z ν μ
  have ss := subsets_size Z hw inf big cap (reflexive_size Z μ) stock
  obtainₛ W,rect := ⟪S × X⟫ using pairs
  obtain_dep ⟨Y,tables⟩ := subsets Z ν W
  have sw := ZF.infinite_product_l pairs zf hw big ss sx rect
  have sy := subsets_size Z hw inf big cap sw tables
  obtainₛ C,keys := ⟪S × Y⟫ using pairs
  obtain_dep ⟨H,size,full,read⟩ := readers Z I g base big.1.1
    (ZF.infinite_product_l pairs zf hw big ss sy keys)
  refine ⟨H,size,full,fun A sub sz f fn => ?_⟩
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨_,j⟩ := big.2
  obtain_dep ⟨m,hm,_⟩ := j.1.2.2 o ho
  obtain_dep ⟨D,dm,ds,sep⟩ := distinguish Z hw inf hm py inj sub sz
  obtain_dep ⟨F,ff,ok⟩ := paint Z inj.1 py fn sub ds stock rect
  obtainₛ T,ran := ⟪ranₛ(F)⟫
  have ht : M.mem T Y := by
    refine (tables T).mpr ⟨?_,small_range Z inf.1.1 sz ff.1 ff.2.1 ran⟩
    intro v hv
    obtain_dep ⟨_,iv⟩ := (ran v).mp hv
    exact ff.output_mem_of_pairMember iv
  obtain_dep ⟨c,key⟩ := (pairs).total D T
  obtain_dep ⟨h,hh,r⟩ := read c ((keys c).mpr ⟨D,(stock D).mpr ⟨dm,ds⟩,T,ht,key⟩)
  exact ⟨h,hh,recover Z fn sub sep ff ok ran key (full h hh) r⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
