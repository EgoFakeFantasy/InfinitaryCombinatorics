import MixedBuild

/-! The mixed iteration and its two Cohen blocks exist in ZFC, with uniform guardrail estimates at every stage. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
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
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Mixture_d / mixture_m () in M using I₀ :=
  ⟪∀ w α μ ν θ₂ θ θ₄ ρ θ₆ ℓ c N, DiagramCodes.Levels_d(w,α,μ,ν,θ₂,θ,θ₄,ρ,θ₆,ℓ) →
    RandomCode.alphabet_sat_l(w,c) → Formula.satisfies_isCartesianProduct_iff(N,w,w) →
    ∃ b π δ L P E A J g R t K Q₀ L₀ S F G,
      Formula.satisfies_isCartesianProduct_iff(L,ν,N) ∧ Length_d(w,α,μ,π,δ) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(P,μ) ∧ Book_d(b,α,μ,ν,π,E,L,J,g) ∧
      Prediction.Mixed_d(w,b,t,P,R,δ,S,F,G) ∧ Prediction.First_d(w,α,b,t,P,R,S,L₀,Q₀) ∧
      check_sat_l(b,Q₀,K) ∧ (∀ j i, entry_sat_l(j,i,g) → Pick_d(S,i,R,K,t)) ∧
      History_d(w,b,μ,ν,θ,ρ,ℓ,c,A,R,t,K,J,π,S,F,G) ∧
      ∀ i D V, entry_sat_l(i,D,F) → entry_sat_l(i,V,G) →
        ∃ U, U ⊆ E ∧ dense_set_sat_l(D,V,D,U) ∧
          ∀ κ, Target_d(w,κ) → θ ∈ κ → Knaster_d(w,κ,D,V,U)⟫

noncomputable def mixture : Sentence := ⟨mixture_m,mixture_m_freeClosed⟩

variable (row : Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G)
include row

theoremₛ Frame.density (hd : ent i D F) (hv : ent i V G) :
    ∃ U, M.MemberSubset U E ∧ Dense_set_d M D V D U ∧
      ∀ κ, Target_d pairs w κ → M.mem θ κ → Knaster_d pairs w κ D V U := by
  obtain_dep ⟨U,vis⟩ := visible Z b t E D V
  obtain_dep ⟨_,_,palette,tint'⟩ := row.fixed₀.2.2.2.1
  have rows := row.fixed₀.2.2.1
  exact ⟨U,fun _ hu => ((vis _).mp hu).2.1,
    row_dense Z row.scale.hw row.sys row.fs rows tint' row.fixed₀.1 row.along hd hv vis,
    fun _ target lt => row_knaster Z row.scale.hw row.sys row.fs rows tint' row.fixed₀.1
      row.along hd hv vis palette target row.scale.it lt row.sy⟩

theoremₛ Frame.cofinal (ji : ent j i g) : Pick_d M S i R K t :=
  history_free Z row.sys row.len.2.2.1 row.hist
    (row.plan.2.2.1.2.2.2 j
      ((row.plan.2.2.1.2.1.1.1.2.2 j).mpr ⟨i,ji⟩) i ji) (row.plan.2.2.2.1 j i ji)

omit row in
theoremₛ derives_mixture : Derives ZFC mixture := by
  apply Values.derive_on_countable_grounds
  intro M C enum onto η
  apply (mixture_sat_l (pairing C) C.1 η).mpr
  intro w α μ ν θ₂ θ θ₄ ρ θ₆ ℓ c N lvl alpha box
  obtain_dep ⟨b,π,δ,L,P,o,Y,A,H,W,E,T,Q,B,J,g,R,t,K,Q₀,L₀,S,F,G,row⟩ :=
    build_frame C enum onto (sizes C lvl) alpha box
  exact ⟨b,π,δ,L,P,E,A,J,g,R,t,K,Q₀,L₀,S,F,G,row.rect,row.len,row.sp,row.plan,
    Frame.mix C row,Frame.first C row (fun _ h => h),row.ck,fun _ _ => Frame.cofinal C row,
    row.hist,fun _ _ _ => Frame.density C row⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
