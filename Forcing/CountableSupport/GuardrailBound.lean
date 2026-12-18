import GuardrailPacking

/-! A bounded subfamily uses only a small union of petals. -/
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
include Z in
theoremₛ bounded (lim : M.IsLimitOrdinal κ) (sub : M.MemberSubset B κ)
    (no : ¬ Often_d M κ B) : ∃ j, M.mem j κ ∧ M.MemberSubset B j := by
  apply Classical.byContradiction
  intro all
  refine no ⟨sub,fun i hi => ?_⟩
  apply Classical.byContradiction
  intro none
  obtain_dep ⟨k,hk,ik⟩ := lim.2.2 i hi
  refine all ⟨k,hk,fun j hj => ?_⟩
  rcases KP.ordinal_trichotomy_l kp (lim.1.mem hi) (lim.1.mem (sub j hj)) with eq | ij | ji
  · exact eq ▸ ik
  · exact (none ⟨j,hj,ij⟩).elim
  exact (lim.1.mem hk).transitive i ik j ji

theoremₛ high (reg : M.IsRegularCardinal pairs κ) (co : Often_d M κ B)
    (a : M.mem i κ) (b : M.mem j κ) :
    ∃ k, M.mem k B ∧ M.mem i k ∧ M.mem j k := by
  rcases KP.ordinal_trichotomy_l kp (reg.1.1.mem a) (reg.1.1.mem b) with e | ij | ji
  · obtain_dep ⟨k,hk,ik⟩ := co.2 i a
    exact ⟨k,hk,ik,e ▸ ik⟩
  · obtain_dep ⟨k,hk,jk⟩ := co.2 j b
    exact ⟨k,hk,(reg.1.1.mem (co.1 k hk)).transitive j jk i ij,jk⟩
  obtain_dep ⟨k,hk,ik⟩ := co.2 i a
  exact ⟨k,hk,ik,(reg.1.1.mem (co.1 k hk)).transitive i ik j ji⟩

theoremₛ petals (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
    (size : card U μ) (hn : M.mem n w)
    (part : ∀ i, M.mem i U → ∃ X, Petal_d pairs R T n i X) :
    ∃ W, card W μ ∧ ∀ x, M.mem x W ↔ (¬ M.mem x R ∧ ∃ i, M.mem i U ∧ ent i x T) := by
  let ρ := (((Definable.nilEnv R).push R).push T).push n
  let φ : BinarySchema 3 := {
    code := closedₛ petal_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i X : φ.denote ρ i X ↔ Petal_d pairs R T n i X :=
    readₛ petal_sat_l pairs Z.1 ((ρ.push i).push X)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,f,fn,pick⟩ := ZFC.collect_choice_l pairs Z φ ρ U (by
    intro i hi
    obtain_dep ⟨X,h⟩ := part i hi
    exact ⟨X,(rel i X).mpr h⟩)
  obtainₛ F,ran := ⟪ranₛ(f)⟫
  obtainₛ W,un := ⟪⋃F⟫
  refine ⟨W,?_,fun x => ?_⟩
  · apply ZFC.infinite_union_l pairs Z hw inf (small_range Z inf.1.1 size fn.1 fn.2.1 ran) un
    intro X hx
    obtain_dep ⟨i,ix⟩ := (ran X).mp hx
    have le := subset_size Z ((hw.isOrdinal kp).transitive.memberSubset hn) inf.2
    exact compose_size Z ((rel i X).mp (pick i X ix)).1 le
  constructor
  · intro hx
    obtain_dep ⟨X,hX,h⟩ := (un x).mp hx
    obtain_dep ⟨i,ix⟩ := (ran X).mp hX
    obtain ⟨hit,out⟩ := (((rel i X).mp (pick i X ix)).2 x).mp h
    exact ⟨out,i,fn.input_mem_of_pairMember ix,hit⟩
  rintro ⟨out,i,hi,hit⟩
  obtain_dep ⟨X,_,ix⟩ := fn.2.2 i hi
  exact (un x).mpr ⟨X,(ran X).mpr ⟨i,ix⟩,(((rel i X).mp (pick i X ix)).2 x).mpr ⟨hit,out⟩⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
