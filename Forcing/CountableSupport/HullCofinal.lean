import HullRefine

/-! Cofinal subsets after intersecting a cover with the last tower. -/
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
variable (I : kpair_convention_l.Interpretation M) in
set_predicate CofinalPart_d / cofinalPart_m (δ E H U C) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(C,δ) ∧
    ∃ B, Trace_d(U,H,B) ∧ Cones.cofinal_sat_l(B,E,C)⟫

/-- Once every piece can bound θ many points, the jumps in
the last tower give a small cofinal subset on each trace. -/
theoremₛ finish_pieces (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ρ)
    (reg : M.IsRegularCardinal pairs δ) (len : card δ ρ)
    (p : Pieces_d pairs S E Y θ β) (size : card β ρ)
    (thin : Thinning_d pairs A μ θ δ J R f H) (cut : Trace_d M S H X)
    (listed : ∀ U, M.mem U Y → ent U E J) :
    Cones.Dominates_d pairs X X E ρ := by
  obtain_dep ⟨⟨G,h⟩,_⟩ := thin
  let env₀ := (((Definable.nilEnv δ).push δ).push E).push H
  let φ : BinarySchema 3 := {
    code := closedₛ cofinalPart_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel U C : φ.denote env₀ U C ↔ CofinalPart_d pairs δ E H U C :=
    readₛ cofinalPart_sat_l pairs Z.1 ((env₀.push U).push C)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,g,fn,pick⟩ := ZFC.collect_choice_l pairs Z φ env₀ Y (by
    intro U hu
    obtain_dep ⟨B,tr⟩ := trace Z U H
    obtain_dep ⟨C,sc,sub,cof⟩ := (trace_index Z reg h (listed U hu) tr).2
    exact ⟨C,(rel U C).mpr ⟨sc,B,tr,sub,cof⟩⟩)
  obtainₛ W,ran := ⟪ranₛ(g)⟫
  obtainₛ L,un := ⟪⋃W⟫
  refine ⟨L,?_,?_,?_⟩
  · have sm := small_range Z inf.1.1 (compose_size Z p.1 size) fn.1 fn.2.1 ran
    apply ZFC.infinite_union_l pairs Z hw inf sm un
    intro C hc
    obtain_dep ⟨U,uc⟩ := (ran C).mp hc
    exact compose_size Z ((rel U C).mp (pick U C uc)).1 len
  · intro y hy
    obtain_dep ⟨C,hc,yc⟩ := (un y).mp hy
    obtain_dep ⟨U,uc⟩ := (ran C).mp hc
    obtain_dep ⟨_,B,tr,sub,_⟩ := (rel U C).mp (pick U C uc)
    obtain ⟨yu,yh⟩ := (tr y).mp (sub y yc)
    exact (cut y).mpr ⟨(p.2.1 y).mpr ⟨U,fn.input_mem_of_pairMember uc,yu⟩,yh⟩
  intro x hx
  obtain ⟨xs,xh⟩ := (cut x).mp hx
  obtain_dep ⟨U,hu,xu⟩ := (p.2.1 x).mp xs
  obtain_dep ⟨C,_,uc⟩ := fn.2.2 U hu
  obtain_dep ⟨_,B,tr,_,cof⟩ := (rel U C).mp (pick U C uc)
  obtain_dep ⟨y,yc,xy⟩ := cof x ((tr x).mpr ⟨xu,xh⟩)
  exact ⟨y,(un y).mpr ⟨C,(ran C).mpr ⟨U,uc⟩,yc⟩,xy⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
