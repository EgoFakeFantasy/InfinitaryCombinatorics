import GuardrailGrading

/-! Transport individual chosen sequences across a full embedding, without asserting fullness of the function space. -/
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
open FilterZF Stem.Limit
variable {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC) (j₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective j₀)
    (full : ∀ a y, K₀.mem y (j₀ a) ↔ ∃ x, M.mem x a ∧ j₀ x = y)
include Z C₀ inj full

theoremₛ image_single (s : Single_d M w X P S) :
    Single_d K₀ (j₀ w) (j₀ X) (j₀ P) (j₀ S) := by
  intro a ha b hb p hp q hq l r
  obtain_dep ⟨y,hy,rfl⟩ := (full X a).mp ha
  obtain_dep ⟨k,hk,rfl⟩ := (full w b).mp hb
  obtain_dep ⟨u,hu,rfl⟩ := (full P p).mp hp
  obtain_dep ⟨v,hv,rfl⟩ := (full P q).mp hq
  exact congrArg j₀ (s y hy k hk u hu v hv
    ((image_mark Z C₀ j₀ inj full).mp l) ((image_mark Z C₀ j₀ inj full).mp r))

theoremₛ image_graded (g : Graded_d pairs w X R S P A c W h) :
    Graded_d (pairing C₀) (j₀ w) (j₀ X) (j₀ R) (j₀ S) (j₀ P) (j₀ A) (j₀ c) (j₀ W) (j₀ h) := by
  have mem {x y} : K₀.mem (j₀ x) (j₀ y) ↔ M.mem x y := image_member_l j₀ inj full
  have edge := image_entry_iff_l j₀ inj full (KP.exists_pair kp) C₀.1
  intro a ha
  obtain_dep ⟨y,hy,rfl⟩ := (full X a).mp ha
  obtain ⟨col,d⟩ := g y hy
  constructor
  · intro k hk z hz val
    obtain_dep ⟨u,hu,rfl⟩ := (full w k).mp hk
    obtain_dep ⟨p,hp,rfl⟩ := (full P z).mp hz
    exact (edge p c A).symm.mpr (col u hu p hp ((image_mark Z C₀ j₀ inj full).mp val))
  rcases d with ⟨n,hn,tail⟩ | ⟨z,hz,yz,zc,f,fn,out,read⟩
  · refine .inl ⟨j₀ n,mem.mpr hn,?_⟩
    intro k hk nk z hz val
    obtain_dep ⟨u,hu,rfl⟩ := (full w k).mp hk
    obtain_dep ⟨p,hp,rfl⟩ := (full P z).mp hz
    exact tail u hu (mem.mp nk) p hp ((image_mark Z C₀ j₀ inj full).mp val)
  refine .inr ⟨j₀ z,mem.mpr hz,(edge y z R).symm.mpr yz,(edge z c A).symm.mpr zc,
    j₀ f,image_function_l j₀ inj full fn,(image_mark Z C₀ j₀ inj full).mpr out,?_⟩
  intro k hk r hr kr
  obtain_dep ⟨u,hu,rfl⟩ := (full w k).mp hk
  obtain_dep ⟨p,hp,rfl⟩ := (full P r).mp hr
  exact (image_mark Z C₀ j₀ inj full).mpr (read u hu p hp ((edge u p f).symm.mp kr))

end Guardrail
end InfinitaryCombinatorics.CountableSupport
