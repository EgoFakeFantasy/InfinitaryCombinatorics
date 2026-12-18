import HullRequirements

/-! Propagating covers and retaining cofinal indices in subsequent rounds. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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
variable (a₀ : Level Z w ν)

theoremₛ maintain_cover (inf : M.IsInfiniteCardinal pairs w ρ)
    (p : Pieces_d pairs S E Y τ ρ) (size : card ρ a₀.size)
    (len : card a₀.length ρ) (wide : card τ a₀.width) :
    Ensures Z a₀ (fun H => ∀ X, Trace_d M S H X → ∃ W, Pieces_d pairs X E W τ ρ) := by
  have hw := Level.omega Z a₀
  obtain_dep ⟨J,sj⟩ := empty_orders Z a₀.size
  obtain_dep ⟨R,sr,law⟩ := list_orders Z hw (Level.infinite Z a₀) (compose_size Z p.1 size) E
  exact ⟨J,J,R,sj.1,sj,sr,fun _ _ _ _ _ _ _ sub thin _ tr =>
    refine_pieces Z hw inf (Level.regular Z a₀) len p (reflexive_size Z ρ) thin tr
      (fun U hu => edge_mono sub ((law U E).mpr ⟨hu,rfl⟩)) (reflexive_size Z τ) wide⟩

theoremₛ shrink_cover (inf : M.IsInfiniteCardinal pairs w ρ)
    (p : Pieces_d pairs S E Y a₀.size ρ) (size : card ρ a₀.size)
    (len : card a₀.length ρ) :
    Ensures Z a₀ (fun H => ∀ X, Trace_d M S H X → Cones.Dominates_d pairs X X E ρ) := by
  have hw := Level.omega Z a₀
  obtain_dep ⟨J,sj,all⟩ := piece_orders Z hw (Level.infinite Z a₀) p size
  exact ⟨J,J,J,sj.1,sj,sj.1,fun _ _ _ _ _ _ sub _ thin _ tr =>
    finish_pieces Z hw inf (Level.regular Z a₀) len p (reflexive_size Z ρ) thin tr
      (fun U hu => edge_mono sub (all U hu))⟩

theoremₛ keep_index (pre : Preord_d M D E) (idx : Cones.Index_d pairs D E κ β)
    (le : card β a₀.size) :
    Ensures Z a₀ (fun H => ∀ X, Trace_d M D H X → Cones.Index_d pairs X E κ β) := by
  obtain_dep ⟨directed,C,size,sub,cof⟩ := idx
  apply Ensures.map Z (keep_seed Z a₀ (compose_size Z size le))
  intro H ch X tr
  have cx : M.MemberSubset C X := fun i hi => (tr i).mpr ⟨sub i hi,ch i hi⟩
  have xd : M.MemberSubset X D := fun i hi => ((tr i).mp hi).1
  refine ⟨?_,C,size,cx,fun x hx => cof x (xd x hx)⟩
  intro α ha B bx sm
  have bd : M.MemberSubset B D := fun x hx => xd x (bx x hx)
  obtain_dep ⟨y,hy,upper⟩ := directed α ha B bd sm
  obtain_dep ⟨z,hz,yz⟩ := cof y hy
  exact ⟨z,cx z hz,fun i hi => pre.2 i y z (bd i hi) hy (sub z hz) (upper i hi) yz⟩

theoremₛ pre_trace (pre : Preord_d M D E) (tr : Trace_d M D H X) : Preord_d M X E := by
  have sub : M.MemberSubset X D := fun i hi => ((tr i).mp hi).1
  exact ⟨fun i hi => pre.1 i (sub i hi),
    fun i j k hi hj hk => pre.2 i j k (sub i hi) (sub j hj) (sub k hk)⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
