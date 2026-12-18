import GuardrailCluster

/-! Fréchet–Knaster thinning from guardrail limits. -/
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
section
variable (I₀ : kpair_convention_l.Interpretation M)

/-- Keep the index set cofinal, even for a list with repetitions. The
pieces need only cover a dense part E of the forcing. -/
set_predicate Knaster_d / knaster_m (w κ D V E) in M using I₀ :=
  ⟪∀ A f, Often_d(κ,A) → Formula.satisfies_isFunctionFromTo_iff(f,A,E) →
    ∃ B P, B ⊆ A ∧ Often_d(κ,B) ∧ Frechet.Linked_d(w,D,V,P) ∧
      ∀ i ∈ B, ∀ p, entry_sat_l(i,p,f) → p ∈ P⟫

set_predicate KnasterLaw_d / knasterLaw_m () in M using I₀ :=
  ⟪∀ w κ μ D V E I X H T Q, Formula.satisfies_isOmega_iff(w) →
    Target_d(w,κ) → Formula.satisfies_isInfiniteCardinal_iff(w,μ) → μ ∈ κ →
    Formula.satisfies_cardinalLessOrEqual_iff(X,μ) → cond_order_sat_l(D,V,D) →
    E ⊆ D → Family_d(w,I,X,H) → FiniteRows_d(w,E,T) → Colored_d(I,X,E,T,Q) →
    Limits_d(w,D,V,E,H,T,Q) → Knaster_d(w,κ,D,V,E)⟫
end

theoremₛ linked (hw : M.IsOmega w) (O : order D V D) (ed : M.MemberSubset E D)
    (pat : Pattern_d pairs w E H T Q P R) (lim : Limits_d pairs w D V E H T Q) :
    Frechet.Linked_d pairs w D V P := by
  refine ⟨fun p hp => ed p (pat.1 p hp),fun J fn => ?_⟩
  rcases drift_or_cluster Z hw O ed pat fn with dr | done
  · obtainₛ W,ran := ⟪ranₛ(J)⟫
    have wp : M.MemberSubset W P := by
      intro p hp
      obtain_dep ⟨_,ip⟩ := (ran p).mp hp
      exact fn.output_mem_of_pairMember ip
    obtain_dep ⟨h,hh,fits⟩ := pat.2.2.2.2 W wp
      (small_range Z (hw.isOrdinal kp) (reflexive_size Z w) fn.1 fn.2.1 ran)
    refine lim h hh J R ⟨fn.1,fn.2.1,?_⟩ pat.2.1 dr
      (fun k _ p kp => fits p ((ran p).mpr ⟨k,kp⟩))
    intro i hi
    obtain_dep ⟨p,hp,ip⟩ := fn.2.2 i hi
    exact ⟨p,pat.1 p hp,ip⟩
  exact done

theoremₛ knaster (hw : M.IsOmega w) (t : Target_d pairs w κ)
    (inf : M.IsInfiniteCardinal pairs w μ) (lt : M.mem μ κ) (sx : card X μ)
    (O : order D V D) (ed : M.MemberSubset E D) (family : Family_d pairs w I X H)
    (rows : FiniteRows_d pairs w E T) (colors : Colored_d M I X E T Q)
    (lim : Limits_d pairs w D V E H T Q) : Knaster_d pairs w κ D V E := by
  intro A f co fn
  obtain_dep ⟨B,P,_,ba,cb,pat,hit⟩ := pattern Z hw t.1 t.2 inf lt sx family rows colors co fn
  exact ⟨B,P,ba,cb,linked Z hw O ed pat lim,hit⟩

noncomputable def knasterLaw : Sentence := ⟨knasterLaw_m,knasterLaw_m_freeClosed⟩

theoremₛ derives_knaster : Derives ZFC knasterLaw := by
  apply Values.derive_on_countable_grounds
  intro M C _ _ η
  exact (knasterLaw_sat_l (pairing C) C.1 η).mpr fun _ _ _ _ _ _ _ _ _ _ _ => knaster C

end Guardrail
end InfinitaryCombinatorics.CountableSupport
