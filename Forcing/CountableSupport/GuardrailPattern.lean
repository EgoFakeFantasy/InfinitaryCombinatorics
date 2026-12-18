import GuardrailPullback

/-! Extract a cofinal family of conditions with a common root and countable guardrail coverage. -/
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
variable (J₀ : kpair_convention_l.Interpretation M) in
/-- Every countable part of P has a single guardrail in H.
Different parts may require different guardrails. -/
set_predicate Pattern_d / pattern_m (w E H T Q P R) in M using J₀ :=
  ⟪P ⊆ E ∧ finite_sat_l(w,R) ∧ (∀ p ∈ P, ∀ x ∈ R, entry_sat_l(p,x,T)) ∧ Packed_d(R,T,P) ∧
    ∀ J, J ⊆ P → Formula.satisfies_cardinalLessOrEqual_iff(J,w) →
      ∃ h ∈ H, ∀ p ∈ J, Fits_d(T,Q,p,h)⟫

theoremₛ section_small (o : ord w) (size : card J w)
    (some : ∀ p, M.mem p J → ∃ i, M.mem i B ∧ ent i p f) :
    ∃ K, M.MemberSubset K B ∧ card K w ∧ ∀ p, M.mem p J → ∃ i, M.mem i K ∧ ent i p f := by
  let ρ := (Definable.nilEnv B).push f
  let φ : BinarySchema 1 := {code := closedₛ entry_m .newest (.bound 1) (.bound 2)}
  have rel p i : φ.denote ρ p i ↔ ent i p f :=
    readₛ entry_sat_l M Z.1 ((ρ.push p).push i) .newest (.bound 1) (.bound 2)
  obtain_dep ⟨s,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := J) (Y := B) (by
    intro p hp
    obtain_dep ⟨i,hi,ip⟩ := some p hp
    exact ⟨i,hi,(rel p i).mpr ip⟩)
  obtainₛ K,ran := ⟪ranₛ(s)⟫
  refine ⟨K,?_,small_range Z o size fn.1 fn.2.1 ran,?_⟩
  · intro i hi
    obtain_dep ⟨_,pi⟩ := (ran i).mp hi
    exact fn.output_mem_of_pairMember pi
  intro p hp
  obtain_dep ⟨i,_,pi⟩ := fn.2.2 p hp
  exact ⟨i,(ran i).mpr ⟨p,pi⟩,(rel p i).mp (law p i pi)⟩

theoremₛ pattern (hw : M.IsOmega w) (reg : M.IsRegularCardinal pairs κ) (big : M.mem w κ)
    (inf : M.IsInfiniteCardinal pairs w μ) (lt : M.mem μ κ) (sx : card X μ)
    (family : Family_d pairs w I X H)
    (rows : FiniteRows_d pairs w E T) (colors : Colored_d M I X E T Q)
    (co : Often_d M κ A) (fn : func f A E) :
    ∃ B P R, M.MemberSubset B A ∧ Often_d M κ B ∧ Pattern_d pairs w E H T Q P R ∧
      ∀ i, M.mem i B → ∀ p, ent i p f → M.mem p P := by
  obtain_dep ⟨S,U,finite,col,edge⟩ := pull Z fn rows colors
  obtain_dep ⟨B,R,g,d,fg,ok⟩ := thin Z hw reg big inf lt sx co finite col
  obtainₛ P,cut := ⟪p ∈ E | ∃ i ∈ B, entry_sat_l(i,p,f)⟫
  have found p hp := ((cut p).mp hp).2
  refine ⟨B,P,R,d.1,d.2.1,⟨fun p hp => ((cut p).mp hp).1,d.2.2.1,?_,?_,?_⟩,
    fun i hi p ip => (cut p).mpr ⟨fn.output_mem_of_pairMember ip,i,hi,ip⟩⟩
  · intro p hp x hx
    obtain_dep ⟨i,hi,ip⟩ := found p hp
    exact ((edge i p ip).1 x).mp (d.2.2.2.1 i hi x hx)
  · intro p hp q hq ne x px qx
    obtain_dep ⟨i,hi,ip⟩ := found p hp
    obtain_dep ⟨j,hj,jq⟩ := found q hq
    exact d.2.2.2.2 i hi j hj (fun eq => ne (fn.1.2 i p q ip (eq.symm ▸ jq)))
      x (((edge i p ip).1 x).mpr px) (((edge j q jq).1 x).mpr qx)
  intro J sub sz
  obtain_dep ⟨K,kb,smallK,lift⟩ := section_small Z (hw.isOrdinal kp) sz
    (fun p hp => found p (sub p hp))
  obtain_dep ⟨h,hh,hit⟩ := follow Z hw ⟨ZF.omega_cardinal_l pairs zf hw,reflexive_size Z w⟩
    finite col family d fg ok kb smallK
  refine ⟨h,hh,fun p hp => ?_⟩
  obtain_dep ⟨i,hi,ip⟩ := lift p hp
  exact (edge i p ip).2 h (hit i hi)

end Guardrail
end InfinitaryCombinatorics.CountableSupport
