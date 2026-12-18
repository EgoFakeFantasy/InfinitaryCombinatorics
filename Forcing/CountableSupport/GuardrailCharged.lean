import GuardrailMarks

/-! The internal ultrafilter obligation at a successor of an iteration. -/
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
section
variable (M : Structure.{u})

/-- Only the requests whose limits have entered the generic
impose a constraint on the next ultrafilter. -/
set_predicate Keeps_d / keeps_m (X L T G U) in M :=
  ⟪∀ y ∈ X, (∃ p ∈ G, entry_sat_l(y,p,L)) →
    ∃ E ∈ U, ∀ k ∈ E, ∃ q ∈ G, Bounding.mark_sat_l(T,y,k,q)⟫

set_predicate Many_d / many_m (w T G A) in M :=
  ⟪∀ n ∈ w, ∃ k ∈ w, n ∈ k ∧
    ∀ y ∈ A, ∃ q ∈ G, Bounding.mark_sat_l(T,y,k,q)⟫
end

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Charged_d / charged_m (w X L T G U) in M using I₀ :=
  ⟪maximal_sat_d(w,U) ∧ (∀ E ∈ U, ¬ finite_sat_l(w,E)) ∧ Keeps_d(X,L,T,G,U)⟫
end

theoremₛ charged_iff : Charged_d pairs w X L T G U ↔ Free pairs w U ∧ Keeps_d M X L T G U :=
  ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.ultra,h.1.infinite,h.2⟩⟩

theoremₛ charge (hw : M.IsOmega w)
    (hit : ∀ A, M.MemberSubset A X → fin w A →
      (∀ y, M.mem y A → ∃ p, M.mem p G ∧ ent y p L) → Many_d M w T G A) :
    ∃ U, Charged_d pairs w X L T G U := by
  obtainₛ Y,cut := ⟪y ∈ X | ∃ p ∈ G, entry_sat_l(y,p,L)⟫
  obtainₛ W,join := ⟪Y ∪ w⟫
  obtainₛ S,_rel,law := ⟪y, k ∈ W | ∃ q ∈ G, Bounding.mark_sat_l(T,y,k,q)⟫ using pairs
  have many : Frequent_d pairs w Y S := by
    intro A ay fa n hn
    obtain_dep ⟨k,hk,nk,found⟩ := hit A (fun y hy => ((cut y).mp (ay y hy)).1) fa
      (fun y hy => ((cut y).mp (ay y hy)).2) n hn
    exact ⟨k,hk,nk,fun y hy => (law y k).mpr ⟨(join y).mpr (Or.inl (ay y hy)),
      (join k).mpr (Or.inr hk),found y hy⟩⟩
  obtain_dep ⟨U,free,all⟩ := extend_rows Z hw many
  refine ⟨U,(charged_iff Z).mpr ⟨free,fun y hy active => ?_⟩⟩
  obtain_dep ⟨E,he,row⟩ := all y ((cut y).mpr ⟨hy,active⟩)
  exact ⟨E,he,fun k hk => ((law y k).mp (row k hk)).2.2⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
