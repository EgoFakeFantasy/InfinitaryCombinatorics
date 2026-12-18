import CantorIdeal
import FiniteCharacter

/-! Maximal disjoint subfamilies and uniform finite bounds. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

/-- A fixed finite cardinal bound can be tested on finite subsets.
The subsets tested here are internally finite. -/
theoremₛ finite_test (hw : M.IsOmega w) (fd : fin D)
    (test : ∀ B, M.MemberSubset B A → fin B → card B D) :
    card A D := by
  obtain_dep ⟨k,hk,dk⟩ := fd
  obtain_dep ⟨m,s,hm⟩ := hw.1.2 k hk
  rcases total Z A m with le | ⟨f,hf⟩
  · exact test A (fun _ h => h) ⟨m,hm,le⟩
  obtainₛ B,ran := ⟪ranₛ(f)⟫
  have sub : M.MemberSubset B A :=
    fun y h => ((ran y).mp h).elim fun _ e => hf.1.output_mem_of_pairMember e
  have bij : M.IsSetBijectionFromTo pairs f m B := by
    refine ⟨⟨⟨hf.1.1,hf.1.2.1,?_⟩,hf.2⟩,?_⟩
    · intro i hi
      obtain_dep ⟨y,_,e⟩ := hf.1.2.2 i hi
      exact ⟨y,(ran y).mpr ⟨i,e⟩,e⟩
    intro y hy
    obtain_dep ⟨i,e⟩ := (ran y).mp hy
    exact ⟨i,hf.1.input_mem_of_pairMember e,e⟩
  have fb := ZF.finite_image_l pairs zf hw ⟨m,hm,refl Z m⟩ bij.1.1 bij.2
  exact (ZF.finite_ordinal_not_le_l pairs zf hw m hm k s.predecessor_mem
    (trans Z ⟨f,bij.1⟩ (trans Z (test B sub fb) dk))).elim

variable (M : Structure.{u}) in
set_predicate Separated_d / separated_m (I) in M :=
  ⟪∀ A ∈ I, ∀ B ∈ I, ∀ x ∈ A, x ∈ B → Formula.satisfies_extensionalEq_iff_eq(A,B)⟫

include Z in
/-- Extract a maximal disjoint subfamily using finite character. -/
theoremₛ disjoint (hw : M.IsOmega w) (I : M.Domain) :
    ∃ J, M.MemberSubset J I ∧ Separated_d M J ∧
      ∀ A, M.mem A I → (∃ x, M.mem x A) → ∃ B, M.mem B J ∧ ∃ x, M.mem x A ∧ M.mem x B := by
  obtainₛ T,powI := ⟪𝒫(I)⟫
  obtainₛ E,read := ⟪J ∈ T | separated_sat_l(J)⟫
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have ok J : M.mem J E ↔ M.MemberSubset J I ∧ Separated_d M J :=
    (read J).trans (and_congr (powI J) Iff.rfl)
  obtain_dep ⟨J,hj,max⟩ := FiniteCharacter.maximal Z hw (D := I) (E := E)
    (fun G hg => ((ok G).mp hg).1) ⟨o,(ok o).mpr
      ⟨fun x h => (empty x h).elim,fun x h => (empty x h).elim⟩⟩ (by
      intro G sub locally
      refine ⟨G,(ok G).mpr ⟨sub,?_⟩,fun _ h => h⟩
      intro A ha B hb x xa xb
      obtainₛ p,hp := ⟪{A,B}⟫
      obtainₛ q,hq := ⟪{A,A}⟫
      have fq := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty)
        (a := A) (Y := q) (fun y => (hq y).trans ⟨fun h => .inr (h.elim id id),
          fun h => .inl (h.resolve_left (empty y))⟩)
      have fp := ZF.finite_insert_l pairs zf hw fq (a := B) (Y := p) (fun y =>
        (hp y).trans (or_congr ((hq y).trans ⟨fun h => h.elim id id,Or.inl⟩).symm Iff.rfl))
      obtain_dep ⟨H,hH,ph⟩ := locally p (fun y h =>
        ((hp y).mp h).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)) fp
      exact ((ok H).mp hH).2 A (ph A ((hp A).mpr (.inl rfl))) B
        (ph B ((hp B).mpr (.inr rfl))) x xa xb)
  obtain ⟨ji,sep⟩ := (ok J).mp hj
  refine ⟨J,ji,sep,?_⟩
  rintro A ha ⟨x,hx⟩
  apply Classical.byContradiction
  intro miss
  obtainₛ p,hp := ⟪{A,A}⟫
  obtainₛ K,un := ⟪J ∪ p⟫
  have add y : M.mem y K ↔ M.mem y J ∨ y = A :=
    (un y).trans (or_congr Iff.rfl ((hp y).trans ⟨fun h => h.elim id id,Or.inl⟩))
  have hK : M.mem K E := by
    refine (ok K).mpr ⟨fun y h => ((add y).mp h).elim (ji y) (fun e => e.symm ▸ ha),?_⟩
    intro B hb C hc y yb yc
    rcases (add B).mp hb with bj | rfl <;> rcases (add C).mp hc with cj | rfl
    · exact sep B bj C cj y yb yc
    · exact (miss ⟨B,bj,y,yc,yb⟩).elim
    · exact (miss ⟨C,cj,y,yb,yc⟩).elim
    exact rfl
  exact miss ⟨A,max K hK (fun y h => (add y).mpr (.inl h)) A ((add A).mpr (.inr rfl)),x,hx,hx⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
