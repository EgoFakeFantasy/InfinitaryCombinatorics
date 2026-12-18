import GuardrailPreservation
import PromiseFilter

/-! Extend a centered family of indexed rows to an internal free ultrafilter. -/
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
variable (I₀ : kpair_convention_l.Interpretation M)

/-- Every finite collection of rows has unboundedly many common hits. -/
set_predicate Frequent_d / frequent_m (w X S) in M using I₀ :=
  ⟪∀ A, A ⊆ X → finite_sat_l(w,A) → ∀ n ∈ w,
    ∃ k ∈ w, n ∈ k ∧ ∀ y ∈ A, entry_sat_l(y,k,S)⟫

set_predicate Broad_d / broad_m (w X S E) in M using I₀ :=
  ⟪∃ A F, A ⊆ X ∧ finite_sat_l(w,A) ∧ finite_sat_l(w,F) ∧
    ∀ k ∈ w, (∀ y ∈ A, entry_sat_l(y,k,S)) → k ∈ E ∨ k ∈ F⟫
end

variable (M : Structure.{u}) in
set_predicate Contains_d / contains_m (w X S U) in M :=
  ⟪∀ y ∈ X, ∃ E ∈ U, ∀ k ∈ E, entry_sat_l(y,k,S)⟫

theoremₛ extend_rows (hw : M.IsOmega w) (many : Frequent_d pairs w X S) :
    ∃ U, Free pairs w U ∧ Contains_d M w X S U := by
  obtainₛ P,pow := ⟪𝒫(w)⟫
  obtainₛ O,emp := ⟪∅[M]⟫
  have fo := ZF.finite_empty_l pairs zf hw emp
  have sub : M.MemberSubset O X := fun x h => (emp x h).elim
  obtainₛ T,cut := ⟪E ∈ P | Broad_d(w,X,S,E)⟫ using pairs
  have law E : M.mem E T ↔ M.MemberSubset E w ∧ Broad_d pairs w X S E :=
    (cut E).trans (and_congr (pow E) Iff.rfl)
  have filter : IsFilter_d (ℳ := M) w T := by
    refine ⟨fun E he => ((law E).mp he).1,(law w).mpr
      ⟨fun _ => id,O,O,sub,fo,fo,fun _ hk _ => Or.inl hk⟩,?_,?_⟩
    · intro E B he eb bw
      obtain_dep ⟨A,F,ax,fa,ff,ok⟩ := ((law E).mp he).2
      exact (law B).mpr ⟨bw,A,F,ax,fa,ff,fun k hk h => (ok k hk h).imp (eb k) id⟩
    intro E B he hb
    obtain_dep ⟨A,F,ax,fa,ff,h⟩ := ((law E).mp he).2
    obtain_dep ⟨C,G,cx,fc,fg,g⟩ := ((law B).mp hb).2
    obtainₛ L,ac := ⟪A ∪ C⟫
    obtainₛ J,fg' := ⟪F ∪ G⟫
    obtainₛ D,db := ⟪k ∈ E | k ∈ B⟫
    refine ⟨D,(law D).mpr ⟨fun k hk => ((law E).mp he).1 k ((db k).mp hk).1,
      L,J,fun y hy => ((ac y).mp hy).elim (ax y) (cx y),ZF.finite_union_l pairs zf hw fa fc ac,
      ZF.finite_union_l pairs zf hw ff fg fg',?_⟩,fun k hk => ((db k).mp hk).1,
      fun k hk => ((db k).mp hk).2⟩
    intro k hk all
    rcases h k hk (fun y hy => all y ((ac y).mpr (Or.inl hy))) with ke | kf
    · exact (g k hk (fun y hy => all y ((ac y).mpr (Or.inr hy)))).imp
        (fun kb => (db k).mpr ⟨ke,kb⟩) (fun kg => (fg' k).mpr (Or.inr kg))
    exact Or.inr ((fg' k).mpr (Or.inl kf))
  have proper : Proper_d (ℳ := M) T := by
    intro E he
    obtain_dep ⟨A,F,ax,fa,ff,ok⟩ := ((law E).mp he).2
    obtainₛ B,cut' := ⟪k ∈ w | k ∈ F⟫
    have small := ZF.finite_subset_l pairs zf ff (fun k hk => ((cut' k).mp hk).2)
    apply Classical.byContradiction
    intro no
    apply (Characteristics.infinite_iff Z hw (fun k hk => ((cut' k).mp hk).1)).mpr _ small
    intro n hn
    obtain_dep ⟨k,hk,nk,all⟩ := many A ax fa n hn
    exact ⟨k,(cut' k).mpr ⟨hk,(ok k hk all).resolve_left (fun h => no ⟨k,h⟩)⟩,nk⟩
  obtain_dep ⟨U,ultra,tu⟩ := uf_extend_l Z hw filter proper
  refine ⟨U,⟨ultra,?_⟩,?_⟩
  · intro E he ef
    obtainₛ D,neg := ⟪k ∈ w | k ∉ E⟫
    have hd := tu D ((law D).mpr ⟨fun k hk => ((neg k).mp hk).1,O,E,sub,fo,ef,
      fun k hk _ => (Classical.em (M.mem k E)).elim Or.inr (fun h => Or.inl ((neg k).mpr ⟨hk,h⟩))⟩)
    obtain_dep ⟨A,ha,ae,ad⟩ := ultra.1.2.2.2 E D he hd
    obtain_dep ⟨k,hk⟩ := ultra.2.1 A ha
    exact ((neg k).mp (ad k hk)).2 (ae k hk)
  intro y hy
  obtainₛ A,one := ⟪{y}⟫
  obtainₛ E,row := ⟪k ∈ w | entry_sat_l(y,k,S)⟫
  have fa : fin w A := ZF.finite_insert_l pairs zf hw fo
    (fun x => (one x).trans ⟨Or.inr,fun h => h.elim (fun hx => (emp x hx).elim) id⟩)
  exact ⟨E,tu E ((law E).mpr ⟨fun k hk => ((row k).mp hk).1,A,O,
    fun x hx => ((one x).mp hx).symm ▸ hy,fa,fo,
    fun k hk all => Or.inl ((row k).mpr ⟨hk,all y ((one y).mpr rfl)⟩)⟩),
    fun k hk => ((row k).mp hk).2⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
