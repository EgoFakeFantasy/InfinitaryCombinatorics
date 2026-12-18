import MixedAction

/-! Code the parameters once for the guardrail recursion. Decode the rule at a given history. -/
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
variable (M : Structure.{u}) in
set_predicate Parameters_d / parameters_m (a w b μ ν θ ρ ℓ c A R t K J) in M :=
  ⟪∃ u v x y z, Matrix.Triple_d(u,w,b,μ) ∧ Matrix.Triple_d(v,ν,θ,ρ) ∧
    Matrix.Triple_d(x,ℓ,c,A) ∧ Matrix.Triple_d(y,R,t,K) ∧ Matrix.Triple_d(z,x,y,J) ∧
    Matrix.Triple_d(a,u,v,z)⟫

include Z in
theoremₛ parameters (w b μ ν θ ρ ℓ c A R t K J : M.Domain) :
    ∃ a, Parameters_d M a w b μ ν θ ρ ℓ c A R t K J := by
  obtain_dep ⟨u,hu⟩ := Matrix.triple Z w b μ
  obtain_dep ⟨v,hv⟩ := Matrix.triple Z ν θ ρ
  obtain_dep ⟨x,hx⟩ := Matrix.triple Z ℓ c A
  obtain_dep ⟨y,hy⟩ := Matrix.triple Z R t K
  obtain_dep ⟨z,hz⟩ := Matrix.triple Z x y J
  obtain_dep ⟨a,ha⟩ := Matrix.triple Z u v z
  exact ⟨a,u,v,x,y,z,hu,hv,hx,hy,hz,ha⟩

variable (I₀ : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Recipe_d / recipe_m (a S x) in M using I₀,hE :=
  ⟪∃ w b μ ν θ ρ ℓ c A R t K J i D V N, Parameters_d(a,w,b,μ,ν,θ,ρ,ℓ,c,A,R,t,K,J) ∧
    Formula.satisfies_isSequenceOfLength_iff(S,i) ∧ Terminal_d(w,b,S,i,D,V) ∧
    Matrix.Triple_d(x,R,N,t) ∧ Action_d(w,b,μ,ν,θ,ρ,ℓ,c,A,R,t,K,J,i,D,V,N)⟫

noncomputable def recipe : BinarySchema 1 :=
  ⟨.of_open (recipe_m (.bound 2) (.bound 1) .newest)
    (recipe_m_freeClosed _ _ _ rfl rfl rfl)⟩

theoremₛ recipe_iff : FormulaAt_d M recipe a S x ↔ Recipe_d pairs a S x := by
  let η : Env M 1 := ⟨Surface.sp_cons a Fin.elim0,fun _ => a⟩
  exact (BinarySchema.read_open _ _ η S x).trans
    (recipe_sat_l pairs Z.1 ((η.push S).push x) (.bound 2) (.bound 1) .newest)

theoremₛ unpack (params : Parameters_d M a w b μ ν θ ρ ℓ c A R t K J)
    (value : FormulaAt_d M recipe a S x) :
    ∃ i D V N, M.IsSequenceOfLength pairs S i ∧ Terminal_d pairs w b S i D V ∧
      key x R N t ∧ Action_d M w b μ ν θ ρ ℓ c A R t K J i D V N := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,i,D,V,N,data,seq,term,tag',op⟩ :=
    (recipe_iff Z).mp value
  obtain_dep ⟨u,v,p,q,z,hu,hv,hp,hq,hz,ha⟩ := params
  obtain_dep ⟨_,_,_,_,_,hu',hv',hp',hq',hz',ha'⟩ := data
  obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique ha ha'
  obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique hz hz'
  obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique hu hu'
  obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique hv hv'
  obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique hp hp'
  obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique hq hq'
  exact ⟨i,D,V,N,seq,term,tag',op⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
