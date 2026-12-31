import GuardrailResponses
import GuardrailDisplay

/-! Each recorded root fits the support of the first row, and only one response is assigned there. -/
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
open FilterZF Stem.Limit
variable (I₀ : kpair_convention_l.Interpretation M) in
/-- Keep the actual sequence f and the choice recorded in W.
The extension need not have the same function space. -/
set_predicate Graded_d / graded_m (w X R S P A c W h) in M using I₀ :=
  ⟪∀ y ∈ X, (∀ k ∈ w, ∀ z ∈ P, Bounding.mark_sat_l(S,y,k,z) → entry_sat_l(z,c,A)) ∧
    (Fades_d(w,P,S,y) ∨ ∃ z ∈ P, entry_sat_l(y,z,R) ∧ entry_sat_l(z,c,A) ∧
      ∃ f, Formula.satisfies_isFunctionFromTo_iff(f,w,P) ∧ Bounding.mark_sat_l(W,h,f,z) ∧
        ∀ k ∈ w, ∀ u ∈ P, entry_sat_l(k,u,f) → Bounding.mark_sat_l(S,y,k,u))⟫

variable (rows : Rows_d pairs w b P δ E) (paint : Tint_d M b P E Y C T Q)
    (static : Static_d M δ P A C) (cat : Catalog_d pairs w E T Q h X)
    (family : Family_d pairs w δ Y H) (hh : M.mem h H)
    (sel : Selector_d pairs w H P Y A W)
include rows paint static cat family hh sel

theoremₛ line_choice (hi : M.mem i δ) (ic : ent i c h)
    (hy : M.mem y X) (l : Line_d pairs w P b y i f) :
    ∃ z, M.mem z P ∧ Bounding.Mark_d M W h f z ∧ ent z c A ∧
      ∀ u, M.mem u P → Bounding.Mark_d M W h f u → z = u := by
  have fh := family.1 h hh
  refine sel h hh f l.1 c (fh.output_mem_of_pairMember ic) ?_
  intro k z kz
  exact label_color Z rows paint static cat fh hi ic hy (l.1.output_mem_of_pairMember kz) (l.2 k z kz)

theoremₛ graded (hi : M.mem i δ) (ic : ent i c h)
    (ans : Response_d pairs w b P W h X i R) (sheet : Sheet_d M w b P X i S) :
    Graded_d pairs w X R S P A c W h := by
  intro y hy
  refine ⟨fun _ hk _ hz val => label_color Z rows paint static cat (family.1 h hh) hi ic hy hz
    ((sheet_iff Z sheet hy hk hz).mp val),?_⟩
  rcases dichotomy Z rows paint cat hy sheet with tail | ⟨f,l⟩
  · exact Or.inl tail
  obtain_dep ⟨z,hz,out,zc,_⟩ := line_choice Z rows paint static cat family hh sel hi ic hy l
  exact Or.inr ⟨z,hz,(ans y z).mpr ⟨hy,hz,f,l,out⟩,zc,f,l.1,out,
    fun k hk u hu ku => (sheet_iff Z sheet hy hk hu).mpr (l.2 k u ku)⟩

theoremₛ rooted (hw : M.IsOmega w) (ans : Answers_d pairs w b P W h X δ K) :
    Rooted_d pairs w δ X K P := by
  intro y hy
  have fy := ((cat y).mp hy).1
  constructor
  · obtain_dep ⟨o,_,ho⟩ := hw.1.1
    obtain_dep ⟨p,hp,op⟩ := fy.2.2 o ho
    obtain_dep ⟨U,fu,dom⟩ := finite_rows Z hw rows paint p hp
    refine ⟨U,fu,fun i hi z _ iz => ?_⟩
    obtain_dep ⟨R,sec,row⟩ := ans i hi
    obtain_dep ⟨_,_,f,l,_⟩ := (row y z).mp ((sec y z).mp iz)
    obtain_dep ⟨u,_,ou⟩ := l.1.2.2 o ho
    obtain_dep ⟨q,s,oq,is',_⟩ := l.2 o u ou
    have eq := fy.1.2 o q p oq op
    subst q
    exact (dom i).mpr ((paint.1 p hp i).mpr ⟨s,is'⟩)
  intro i hi z hz u hu iz iu
  obtain_dep ⟨R,sec,row⟩ := ans i hi
  obtain_dep ⟨_,_,f,l,mz⟩ := (row y z).mp ((sec y z).mp iz)
  obtain_dep ⟨_,_,g,r,mu⟩ := (row y u).mp ((sec y u).mp iu)
  have same := line_unique Z rows fy l r
  subst g
  obtain_dep ⟨c,_,ic⟩ := (family.1 h hh).2.2 i hi
  obtain_dep ⟨v,_,_,_,uniq⟩ := line_choice Z rows paint static cat family hh sel hi ic hy l
  exact (uniq z hz mz).symm.trans (uniq u hu mu)

end Guardrail
end InfinitaryCombinatorics.CountableSupport
