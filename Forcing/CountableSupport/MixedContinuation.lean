import MixedRecipe
import MixedInput

/-! Continue any valid history. The next forcing is selected over the actual prefix, preserving all guardrail requests. -/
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
theoremₛ extend (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (om : ord μ) (sub : M.MemberSubset ν μ)
    (it₀ : M.IsInfiniteCardinal pairs w θ)
    (ir : M.IsInfiniteCardinal pairs w ρ) (il : M.IsInfiniteCardinal pairs w ℓ)
    (rt : M.MemberSubset ρ θ) (lt : M.MemberSubset ℓ θ)
    (alpha : RandomCode.Alphabet_d pairs w c)
    (kit : Eventual.Kit_d pairs w ν μ θ P o Y A H W)
    (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B)
    (cp : Check_d M b P R) (ct : Check_d M b o t)
    (pr : Small.Coded_d pairs P Q₀ o A X₀ V₀ u f)
    (pre : Preord_d M X₀ V₀) (top' : Top_d (M := M) X₀ V₀ u)
    (linked : Linked_d pairs w X₀ V₀) (cj : Check_d M b Q₀ K)
    (params : Parameters_d M a w b μ ν θ ρ ℓ c A R t K J)
    (succ : M.SuccessorOf δ π) : Continue_d pairs recipe w b t P H B a π := by
  intro i hi S j F G D V L info
  obtain ⟨rec',sj,it,hd,hv,cc,_,debts,req⟩ := info
  have hi' := (succ i).mpr (.inl hi)
  have row := it.1.stages i D V hd hv
  have term : Terminal_d pairs w b S i D V := ⟨j,F,G,sj,it,hd,hv⟩
  have done {x N} (ins : Install_d pairs w b t P H B S x) (tag' : key x R N t)
      (op : Action_d M w b μ ν θ ρ ℓ c A R t K J i D V N) :
      ∃ x, Judgment_d pairs recipe w b t P H B a S x :=
    ⟨x,ins,(recipe_iff Z).mpr
      ⟨w,b,μ,ν,θ,ρ,ℓ,c,A,R,t,K,J,i,D,V,N,params,rec'.1,term,tag',op⟩⟩
  obtain_dep ⟨k,ck,_,_⟩ := zf_check_l M zf row.base w
  by_cases ed : Ready_d M J i D ν
  · obtain_dep ⟨r,task,nr⟩ := ed
    obtain_dep ⟨l,cl,_,_⟩ := zf_check_l M zf row.base ν
    obtain_dep ⟨m,cm,_,_⟩ := zf_check_l M zf row.base μ
    obtain_dep ⟨d,st⟩ := stock Z enum onto row ck cl nr
    obtain_dep ⟨x,N,ins,tag',op⟩ := Eventual.select_factor Z enum onto hw om sub kit fixed₀ hi'
      rec'.2.1 rec'.1 term cp ct debts req ck cl cm (seed Z enum onto row ck cl st)
    exact done ins tag' (.inl ⟨r,k,l,m,d,task,ck,cl,cm,st,op⟩)
  have next {ψ₀ : BinarySchema 1} {ξ v : M.Domain} (inf : M.IsInfiniteCardinal pairs w ξ)
      (le : M.MemberSubset ξ θ) (supply : Supplies M ψ₀ w v) (ok : Ready_d M J i D ξ) :
      ∃ x N, Install_d pairs w b t P H B S x ∧ key x R N t ∧
        SmallStep_d M ψ₀ w b θ ξ v A R t J i D V N := by
    obtain_dep ⟨r,task,nr⟩ := ok
    obtain_dep ⟨l,cl,_,_⟩ := zf_check_l M zf row.base ξ
    obtain_dep ⟨m,cm,_,_⟩ := zf_check_l M zf row.base θ
    obtain_dep ⟨y,cy,_,_⟩ := zf_check_l M zf row.base A
    obtain_dep ⟨z,cz,_,_⟩ := zf_check_l M zf row.base v
    obtain_dep ⟨d,a',st,code,data⟩ := input Z enum onto row hw (cc i D V hd hv) inf le ck cl cm cz nr supply
    obtain_dep ⟨x,N,ins,tag',op⟩ := Small.select_factor Z enum onto hw kit fixed₀ hi' rec'.2.1
      rec'.1 term cp ct debts req ck cm cy data
    exact ⟨x,N,ins,tag',r,k,l,m,d,a',y,z,task,ck,cl,cm,cy,cz,st,code,op⟩
  by_cases dom : Ready_d M J i D θ
  · obtain_dep ⟨_,_,ins,tag',op⟩ := next it₀ (fun _ h => h) dom_supply dom
    exact done ins tag' (.inr (.inl op))
  by_cases rand : Ready_d M J i D ρ
  · obtain_dep ⟨_,_,ins,tag',op⟩ := next ir rt (rand_supply Z hw alpha) rand
    exact done ins tag' (.inr (.inr (.inl op)))
  by_cases loc : Ready_d M J i D ℓ
  · obtain_dep ⟨_,_,ins,tag',op⟩ := next il lt loc_supply loc
    exact done ins tag' (.inr (.inr (.inr (.inl op))))
  obtain_dep ⟨x,tag'⟩ := Matrix.triple Z R K t
  have ins := Small.checked Z enum onto hw fixed₀ hi' rec'.1 term cp ct debts req
    pr pre top' linked cj tag'
  exact done ins tag' (.inr (.inr (.inr (.inr ⟨ed,dom,rand,loc,rfl⟩))))

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
