import BookkeepingSections

/-! A single preassigned schedule handles all terminal names over any appropriate ccc run. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Bookkeeping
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
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
local_alias "times" => M.IsOrdinalMultiplication pairs
local_alias "plus" => M.IsOrdinalAddition pairs
variable (I₀ : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Law_d / law_m () in M using I₀,hE :=
  ⟪∀ w α μ ν, Formula.satisfies_isOmega_iff(w) →
    Target_d(w,μ) → Formula.satisfies_isInfiniteCardinal_iff(w,α) → μ ⊆ α →
    Formula.satisfies_isInfiniteCardinal_iff(w,ν) → ν ∈ μ → Capacity_d(ν,α) →
    ∃ π δ, Length_d(w,α,μ,π,δ) ∧
    ∀ b P E N, Formula.satisfies_cardinalLessOrEqual_iff(P,α) →
      Guardrail.Rows_d(w,b,P,δ,E) → Formula.satisfies_cardinalLessOrEqual_iff(N,ν) →
    ∃ J g, Book_d(b,α,μ,ν,π,E,N,J,g) ∧
    ∀ S F G D V U, run_sat_l(w,b,δ,S,F,G) → entry_sat_l(π,D,F) → entry_sat_l(π,V,G) →
      ccc_sat_l(w,D,V,D) → dense_set_sat_l(D,V,D,U) → U ⊆ E →
    ∀ ξ ∈ μ, ∀ t, name_sat_l(D,t) →
    ∃ k B r, k ∈ π ∧ entry_sat_l(k,B,F) ∧ Task_d(J,k,ξ,r) ∧
      Submatrix.Nice_d(ν,b,B,N,r) ∧ Submatrix.Same_d(b,D,V,N,t,r)⟫

noncomputable def law : Sentence := ⟨law_m,law_m_freeClosed⟩

/-- The schedule is fixed before the finite support run. For each
terminal name one task agrees on every checked member of N at every
condition, including conditions outside the scheduled dense set. -/
theoremₛ derives_law : Derives ZFC law := by
  apply Values.derive_on_countable_grounds
  intro M C _ _ η
  apply (law_sat_l (pairing C) C.1 η).mpr
  intro w α μ ν hw target big ma inf lt cap
  obtain_dep ⟨π,δ,len⟩ := length C hw target big ma
  refine ⟨π,δ,len,?_⟩
  intro b P E N sp rows sn
  have z := ZFC.models_zf_l C
  have na : M.MemberSubset ν α := fun i hi => ma i (target.1.1.1.transitive ν lt i hi)
  obtain_dep ⟨J,g,plan⟩ := book C hw big target.1 (ZF.exists_inclusionInjection z (pairing C) ma)
    inf cap len sp rows (compose_size C sn (ZF.exists_inclusionInjection z (pairing C) na))
  refine ⟨J,g,plan,?_⟩
  intro S F G D V U it hd hv cc dense ue ξ idx t nt
  have st := it.1.stages π D V hd hv
  have c : Ccc_d M (pairing C) ν D V D := fun A ha => compose_size C (cc A ha) inf.2
  obtain_dep ⟨K,r,tab,read,h⟩ := pack_in C hw st.order st.base dense inf c sn t
  have nice := enlarge C (show M.MemberSubset U D from fun p hp => (dense.1 p hp).1) h
  obtain_dep ⟨i,hi,tail⟩ := localize C hw it.1 it.2.1 len.2.1 lt hd hv nice
  obtain_dep ⟨k,hk,ik,task⟩ := plan.2.2.2.2 ξ idx r (enlarge C ue h) i hi
  obtain_dep ⟨B,_,hb,_⟩ := prefix_rows C it.1 hd hk
  exact ⟨k,B,r,hk,hb,task,⟨tail k hk ik B hb,h.2⟩,same C st.order st.base nt tab read⟩

end Guardrail.Bookkeeping
end InfinitaryCombinatorics.CountableSupport
