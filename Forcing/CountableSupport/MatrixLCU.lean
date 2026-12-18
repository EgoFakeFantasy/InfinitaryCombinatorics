import MatrixTail

/-! Two simultaneous LCU relations from countable exceptions. -/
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

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
section
variable (I : kpair_convention_l.Interpretation M)

/-- The same sequence is linearly cofinally unbounded for both
eventual difference and eventual domination along every indicated
initial segment. The cutoff may depend on the test real. -/
set_predicate LCU_d / lcu_m (w γ f) in M using I :=
  ⟪∀ α ν, α ⊆ γ → Formula.satisfies_isCofinality_iff(ν,α) → w ∈ ν →
    ∀ y, Formula.satisfies_isFunctionFromTo_iff(y,w,w) →
      ∃ a ∈ α, ∀ i ∈ α, a ∈ i → ∀ g, entry_sat_l(i,g,f) →
        Stem.matches_sat_l(w,g,y) ∧ ¬ Values.eventually_sat_l(w,g,y)⟫

set_predicate Witness_d / witness_m (w γ) in M using I :=
  ⟪∃ f, BaireRows_d(w,γ,f) ∧ LCU_d(w,γ,f) ∧ StrongMatches_d(w,γ,f,w) ∧
     ∀ μ ∈ γ, Formula.satisfies_isCardinal_iff(μ) → w ⊆ μ → StrongMatches_d(w,γ,f,μ)⟫
end

theoremₛ lcu (hw : M.IsOmega w) (strong : StrongMatches_d pairs w γ f w) :
    LCU_d pairs w γ f := by
  intro α ν sub cf lt y fy
  obtain_dep ⟨z,fz,high⟩ := higher Z hw fy
  obtain_dep ⟨Y,mem,size⟩ := two_small Z hw y z
  have fam x (hx : M.mem x Y) : func x w w := by
    rcases (mem x).mp hx with e | e
    · exact e ▸ fy
    exact e ▸ fz
  obtain_dep ⟨a,ha,good⟩ := tail Z strong sub cf lt size fam
  refine ⟨a,ha,?_⟩
  intro i hi ai g ig
  have hit := good i hi ai g ig
  exact ⟨hit y ((mem y).mpr (.inl rfl)),high g (hit z ((mem z).mpr (.inr rfl)))⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
