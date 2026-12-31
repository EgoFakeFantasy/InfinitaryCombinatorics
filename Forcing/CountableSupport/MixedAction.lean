import BookkeepingTasks
import RestrictedSolution
import RestrictedRandomOffer
import MixedTag

/-! Define the mixed iteration rule on partial histories and identify the free coordinates. -/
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
section
variable (M : Structure.{u})

set_predicate Ready_d / ready_m (J i D ξ) in M :=
  ⟪∃ r, Bookkeeping.Task_d(J,i,ξ,r) ∧ name_sat_l(D,r)⟫

set_predicate LargeStep_d / largeStep_m (w b μ ν R J i D V N) in M :=
  ⟪∃ r k l m d, Bookkeeping.Task_d(J,i,ν,r) ∧ check_sat_l(b,w,k) ∧
    check_sat_l(b,ν,l) ∧ check_sat_l(b,μ,m) ∧ Stock_d(D,V,k,l,r,d) ∧
    Eventual.Stage_d(D,V,k,m,R,d,N)⟫

variable (ψ₀ : BinarySchema 1) in
set_predicate SmallStep_d / smallStep_m (w b θ ξ c A R t J i D V N) in M using ψ₀ :=
  ⟪∃ r k l m d a y z, Bookkeeping.Task_d(J,i,ξ,r) ∧ check_sat_l(b,w,k) ∧
    check_sat_l(b,ξ,l) ∧ check_sat_l(b,θ,m) ∧ check_sat_l(b,A,y) ∧ check_sat_l(b,c,z) ∧
    Stock_d(D,V,k,l,r,d) ∧ Tag_d(D,z,l,d,a) ∧ Small.Stage_d(D,V,k,m,R,t,y,a,N)⟫

/-- The four sizes select distinct tasks. A code not yet a name at
this prefix leaves the position available for the Cohen factor. -/
set_predicate Action_d / action_m (w b μ ν θ ρ ℓ c A R t K J i D V N) in M :=
  ⟪LargeStep_d(w,b,μ,ν,R,J,i,D,V,N) ∨
    smallStep_sat_l[Restricted.hechler] (w,b,θ,θ,w,A,R,t,J,i,D,V,N) ∨
    smallStep_sat_l[Random.request] (w,b,θ,ρ,c,A,R,t,J,i,D,V,N) ∨
    smallStep_sat_l[Restricted.localization] (w,b,θ,ℓ,w,A,R,t,J,i,D,V,N) ∨
    (¬ Ready_d(J,i,D,ν) ∧ ¬ Ready_d(J,i,D,θ) ∧ ¬ Ready_d(J,i,D,ρ) ∧
     ¬ Ready_d(J,i,D,ℓ) ∧ Formula.satisfies_extensionalEq_iff_eq(N,K))⟫
end

theoremₛ LargeStep_d.ready (h : LargeStep_d M w b μ ν R J i D V N) :
    Ready_d M J i D ν := by
  obtain_dep ⟨r,_,_,_,_,task,_,_,_,data,_⟩ := h
  exact ⟨r,task,data.1⟩

theoremₛ SmallStep_d.ready {ψ₀ : BinarySchema 1}
    (h : SmallStep_d M ψ₀ w b θ ξ c A R t J i D V N) : Ready_d M J i D ξ := by
  obtain_dep ⟨r,_,_,_,_,_,_,_,task,_,_,_,_,_,data,_,_⟩ := h
  exact ⟨r,task,data.1⟩

theoremₛ Action_d.free (h : Action_d M w b μ ν θ ρ ℓ c A R t K J i D V N)
    (idle : Bookkeeping.Free_d M J i) : N = K := by
  have no {ξ} (h : Ready_d M J i D ξ) : False := by
    obtain_dep ⟨r,task,_⟩ := h
    exact idle ξ r task
  rcases h with ed | dom | rand | loc | h
  · exact (no (LargeStep_d.ready ed)).elim
  · exact (no (SmallStep_d.ready dom)).elim
  · exact (no (SmallStep_d.ready rand)).elim
  · exact (no (SmallStep_d.ready loc)).elim
  exact h.2.2.2.2

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
