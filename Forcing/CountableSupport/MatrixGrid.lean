import MatrixRun

/-! An internal family of iterations, coherent for inclusion of schedules. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable (M : Structure.{u}) in
set_predicate Cell_d / cell_m (L S F G) in M :=
  ⟪∃ c, entry_sat_l(S,c,L) ∧ kpair_sat_l(c,F,G)⟫

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Grid_d / grid_m (w b δ X L) in M using I, hE :=
  ⟪(∀ v ∈ L, ∃ S c F G, kpair_sat_l(v,S,c) ∧ kpair_sat_l(c,F,G)) ∧
    (∀ S ∈ X, Plan_d(S) ∧ ∃ F G, Cell_d(L,S,F,G)) ∧
    (∀ S F G, Cell_d(L,S,F,G) ↔ S ∈ X ∧ run_sat_l(w,b,δ,S,F,G)) ∧
    ∀ S U F G H K, Cell_d(L,S,F,G) → Cell_d(L,U,H,K) → S ⊆ U →
      ∀ i ∈ δ, Column_d(F,G,H,K,i)⟫

/-- Replacement is over the schedules themselves. The resulting
set codes the whole matrix, including all rows at once, independently
of whether the ordering of the schedules is linear. -/
theoremₛ grid (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x b) (hd : ord δ)
    (plans : ∀ S, M.mem S X → Plan_d M S) : ∃ L, Grid_d pairs w b δ X L := by
  obtainₛ Y,_rng,L,fn,law := ⟪S ∈ X ↦ c | ∃ F G, kpair_sat_l(c,F,G) ∧
    run_sat_l(w,b,δ,S,F,G)⟫ using pairs
  case total =>
    intro S hs
    obtain_dep ⟨F,G,it,_⟩ := build Z hw empty hd (plans S hs)
    obtain_dep ⟨c,key⟩ := pairs.total F G
    exact ⟨c,F,G,key,it⟩
  case unique =>
    rintro S hs c d ⟨F,G,key,it⟩ ⟨H,K,tag,jt⟩
    obtain ⟨rfl,rfl⟩ := row_iteration_unique_l zf hw (rule Z hw (plans S hs)) it jt
    exact kpair_unique_l M Z.1 key tag
  have cells S F G : Cell_d M L S F G ↔ M.mem S X ∧ Run pairs w b δ S F G := by
    constructor
    · rintro ⟨c,sc,key⟩
      obtain_dep ⟨hs,H,K,tag,it⟩ := (law S c).mp sc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
      exact ⟨hs,it⟩
    rintro ⟨hs,it⟩
    obtain_dep ⟨c,key⟩ := pairs.total F G
    exact ⟨c,(law S c).mpr ⟨hs,F,G,key,it⟩,key⟩
  refine ⟨L,?_,?_,cells,?_⟩
  · intro v hv
    obtain_dep ⟨S,c,key⟩ := fn.1.1 v hv
    obtain_dep ⟨_,F,G,tag,_⟩ := (law S c).mp ⟨v,key,hv⟩
    exact ⟨S,c,F,G,key,tag⟩
  · intro S hs
    obtain_dep ⟨F,G,it,_⟩ := build Z hw empty hd (plans S hs)
    exact ⟨plans S hs,F,G,(cells S F G).mpr ⟨hs,it⟩⟩
  intro S U F G H K lo hi sub i hi'
  obtain ⟨hs,it⟩ := (cells S F G).mp lo
  obtain ⟨hu,jt⟩ := (cells U H K).mp hi
  exact run_complete Z hw (plans S hs) (plans U hu) sub it jt hi'

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Grids_d / grids_m () in M using I, hE :=
  ⟪∀ γ X, Formula.satisfies_isOrdinal_iff(γ) → (∀ S ∈ X, Plan_d(S)) →
    ∃ w b δ L, Formula.satisfies_isOmega_iff(w) ∧ (∀ x, ¬ x ∈ b) ∧
      Formula.satisfies_isSuccessor_iff(δ,γ) ∧ Grid_d(w,b,δ,X,L) ∧
      ∀ S ∈ X, ∃ F G D V, Cell_d(L,S,F,G) ∧ entry_sat_l(γ,D,F) ∧ entry_sat_l(γ,V,G) ∧
        row_stage_sat_l(γ,D,V,b)⟫

noncomputable def grids : Sentence := ⟨grids_m,grids_m_freeClosed⟩

include Z in
theoremₛ realizes_grids : M.SatisfiesSentence grids := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (grids_sat_l pairs Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro γ X og plans
  obtainₛ w,hw := ⟪ωₛ[M]⟫
  obtainₛ b,empty := ⟪∅[M]⟫
  obtainₛ δ,succ := ⟪succₛ(γ)⟫
  obtain_dep ⟨L,h⟩ := grid Z hw empty (KP.successor_isOrdinal kp og succ) plans
  refine ⟨w,b,δ,L,hw,empty,succ,h,?_⟩
  intro S hs
  obtain_dep ⟨F,G,c⟩ := (h.2.1 S hs).2
  have sys := ((h.2.2.1 S F G).mp c).2.1
  obtain_dep ⟨D,hd⟩ := (sys.conditions.2.2 γ).mp succ.predecessor_mem
  obtain_dep ⟨V,hv⟩ := (sys.relations.2.2 γ).mp succ.predecessor_mem
  exact ⟨F,G,D,V,c,hd,hv,sys.stages γ D V hd hv⟩

theoremₛ derives_grids : Derives ZFC grids :=
  FirstOrderSemantics.complete_l Values.extensionality (fun _ z => realizes_grids z)

end Matrix
end InfinitaryCombinatorics.CountableSupport
