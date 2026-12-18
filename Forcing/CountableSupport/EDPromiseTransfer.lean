import EDPromiseClosure

/-! Transport only the dependencies on old sequences. There is no requirement to code newly added countable sequences by old ordinals. -/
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
variable {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC) (j₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective j₀)
    (full : ∀ a y, K₀.mem y (j₀ a) ↔ ∃ x, M.mem x a ∧ j₀ x = y)
include Z C₀ inj full

theoremₛ pull_mark {x y z : K₀.Domain} (v : Bounding.Mark_d K₀ (j₀ R) x y z) :
    ∃ a b c, mark R a b c ∧ j₀ a = x ∧ j₀ b = y ∧ j₀ c = z := by
  obtain_dep ⟨u,key,uz⟩ := v
  obtain_dep ⟨p,c,pc,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 j₀ inj full uz
  obtain_dep ⟨a,b,tag,rfl,rfl⟩ := image_kpair_pull_l kp C₀.1 j₀ inj full key
  exact ⟨a,b,c,⟨p,tag,pc⟩,rfl,rfl,rfl⟩

theoremₛ image_indices (idx : Indices_d pairs w γ μ H F R) :
    Indices_d (pairing C₀) (j₀ w) (j₀ γ) (j₀ μ) (j₀ H) (j₀ F) (j₀ R) := by
  obtain_dep ⟨X,prod',code⟩ := idx.2.1
  refine ⟨?_,⟨j₀ X,image_product_l j₀ inj full prod',image_injection_l j₀ inj full code⟩,?_⟩
  · intro y hy
    obtain_dep ⟨f,hf,rfl⟩ := (full F y).mp hy
    exact image_function_l j₀ inj full (idx.1 f hf)
  intro a b c v
  obtain_dep ⟨h,f,j,m,rfl,rfl,rfl⟩ := pull_mark Z C₀ j₀ inj full v
  obtain ⟨gj,bound⟩ := idx.2.2 h f j m
  constructor
  · intro x hx
    obtain_dep ⟨i,hi,rfl⟩ := (full γ x).mp hx
    exact (image_member_l j₀ inj full).mpr (gj i hi)
  intro x y xy
  obtain_dep ⟨k,n,kn,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 j₀ inj full xy
  exact (image_member_l j₀ inj full).mpr (bound k n kn)

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
