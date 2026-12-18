import EDAllocation

/-! Index all ground sequences separately for all guardrails, preserving a free initial interval. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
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
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
variable (I₀ : kpair_convention_l.Interpretation M) in
/-- F may be a proper stock of sequences in a later extension. -/
set_predicate Indices_d / indices_m (w γ μ H F R) in M using I₀ :=
  ⟪(∀ f ∈ F, Formula.satisfies_isFunctionFromTo_iff(f,w,μ)) ∧
    (∃ X, Formula.satisfies_isCartesianProduct_iff(X,H,F) ∧
      Formula.satisfies_isInjectionFromTo_iff(R,X,μ)) ∧
    ∀ h f j, Bounding.mark_sat_l(R,h,f,j) → γ ⊆ j ∧
      ∀ k n, entry_sat_l(k,n,f) → n ∈ j⟫

theoremₛ allocate (hw : M.IsOmega w) (reg : M.IsRegularCardinal pairs μ)
    (lt : M.mem w μ) (hg : M.mem γ μ) (size : card H μ) (cap : Capacity_d pairs w μ) :
    ∃ F R, M.IsFunctionSpace pairs F w μ ∧ Indices_d pairs w γ μ H F R := by
  have big : M.IsInfiniteCardinal pairs w μ := ⟨reg.1,
    ZF.exists_inclusionInjection zf pairs (reg.1.1.transitive.memberSubset lt)⟩
  obtain_dep ⟨F,space,sz⟩ := cap
  obtainₛ X,prod' := ⟪H × F⟫ using pairs
  obtainₛ B,box := ⟪X × μ⟫ using pairs
  obtain_dep ⟨I,code⟩ := ZF.infinite_product_l pairs zf hw big
    (ZF.infinite_product_l pairs zf hw big size sz prod') (reflexive_size Z μ) box
  let ρ := (((Definable.nilEnv μ).push μ).push γ).push I
  let φ : BinarySchema 3 := {
    code := closedₛ room_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x j : φ.denote ρ x j ↔ Room_d M μ γ I x j :=
    readₛ room_sat_l M Z.1 ((ρ.push x).push j)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨R,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := μ) (by
    intro x hx
    obtain_dep ⟨h,_,f,hf,key⟩ := (prod' x).mp hx
    obtain_dep ⟨j,hj,pick⟩ := fresh Z reg lt hg box code hx key ((space f).mp hf)
    exact ⟨j,hj,(rel x j).mpr pick⟩)
  refine ⟨F,R,space,fun f hf => (space f).mp hf,⟨X,prod',fn,?_⟩,?_⟩
  · intro x y j xj yj
    obtain_dep ⟨_,_,v,tag,vj⟩ := ((rel x j).mp (law x j xj)).1
    obtain_dep ⟨_,_,u,key,uj⟩ := ((rel y j).mp (law y j yj)).1
    have eq := code.2 v u j vj uj
    subst u
    exact (kpair_injective_l M tag key).1
  rintro h f j ⟨x,key,xj⟩
  have p := (rel x j).mp (law x j xj)
  exact ⟨p.2.1,p.2.2 h f key⟩

variable (idx : Indices_d pairs w γ μ H F R)
include idx

theoremₛ decode (e : mark R h f j) :
    M.mem h H ∧ M.mem f F ∧ M.mem j μ := by
  obtain_dep ⟨X,box,inj⟩ := idx.2.1
  obtain_dep ⟨x,key,xj⟩ := e
  obtain_dep ⟨a,ha,b,hb,tag⟩ := (box x).mp (inj.1.input_mem_of_pairMember xj)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
  exact ⟨ha,hb,inj.1.output_mem_of_pairMember xj⟩

theoremₛ encode (hh : M.mem h H) (hf : M.mem f F) :
    ∃ j, M.mem j μ ∧ mark R h f j := by
  obtain_dep ⟨X,box,inj⟩ := idx.2.1
  obtain_dep ⟨x,key⟩ := (pairs).total h f
  obtain_dep ⟨j,hj,xj⟩ := inj.1.2.2 x ((box x).mpr ⟨h,hh,f,hf,key⟩)
  exact ⟨j,hj,x,key,xj⟩

theoremₛ injective (e : mark R h f j) (d : mark R a g j) : h = a ∧ f = g := by
  obtain_dep ⟨_,_,inj⟩ := idx.2.1
  obtain_dep ⟨x,key,xj⟩ := e
  obtain_dep ⟨y,tag,yj⟩ := d
  have eq := inj.2 x y j xj yj
  subst y
  exact kpair_injective_l M key tag

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
