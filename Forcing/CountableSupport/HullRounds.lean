import HullCoverBounds

/-! Finitely many rounds with adaptive choices in each round. -/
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
/-- The choices at a later round may depend on all earlier
unions. Only the number of intersections is external. -/
def Across : List (Level Z w ν) → (List M.Domain → Prop) → Prop
  | [], P => P []
  | t :: ts, P => Ensures Z t (fun H => Across ts (fun hs => P (H :: hs)))

variable {ts : List (Level Z w ν)} {P₀ Q₀ : List M.Domain → Prop}

theoremₛ Across.map (p : Across Z ts P₀) (g : ∀ hs, P₀ hs → Q₀ hs) : Across Z ts Q₀ := by
  induction ts generalizing P₀ Q₀ with
  | nil => exact g [] p
  | cons t ts ih =>
    rw [Across] at p ⊢
    exact Ensures.map Z (a₀ := t) p fun H h =>
      ih (P₀ := fun hs => P₀ (H :: hs)) (Q₀ := fun hs => Q₀ (H :: hs)) h fun hs => g (H :: hs)

theoremₛ Across.and (p : Across Z ts P₀) (q : Across Z ts Q₀) :
    Across Z ts (fun hs => P₀ hs ∧ Q₀ hs) := by
  induction ts generalizing P₀ Q₀ with
  | nil => exact ⟨p,q⟩
  | cons t ts ih =>
    rw [Across] at p q ⊢
    exact Ensures.map Z (Ensures.and Z p q) fun H h =>
      ih (P₀ := fun hs => P₀ (H :: hs)) (Q₀ := fun hs => Q₀ (H :: hs)) h.1 h.2

theoremₛ Across.realize (p : Across Z ts P₀) (r : Rule_d pairs ν F) :
    ∃ hs, P₀ hs ∧ ∀ H, H ∈ hs → Stable_d pairs ν F H := by
  induction ts generalizing P₀ with
  | nil => exact ⟨[],p,fun _ h => (List.not_mem_nil h).elim⟩
  | cons t ts ih =>
    rw [Across] at p
    obtain_dep ⟨H,h,st,_⟩ := Ensures.realize Z p r
    obtain_dep ⟨hs,ok,all⟩ := ih (P₀ := fun hs => P₀ (H :: hs)) h
    refine ⟨H :: hs,ok,fun U hu => ?_⟩
    rcases List.mem_cons.mp hu with e | h
    · exact e.symm ▸ st
    exact all U h

theoremₛ Across.seed (size : ∀ t, t ∈ ts → card A t.size) :
    Across Z ts (fun hs => ∀ H, H ∈ hs → M.MemberSubset A H) := by
  induction ts with
  | nil => exact fun _ h => (List.not_mem_nil h).elim
  | cons t ts ih =>
    rw [Across]
    apply Ensures.map Z (keep_seed Z t (size t List.mem_cons_self))
    intro H ah
    apply Across.map Z (ih (fun s hs => size s (List.mem_cons_of_mem _ hs)))
    intro hs all U hu
    rcases List.mem_cons.mp hu with e | h
    · exact e.symm ▸ ah
    exact all U h

theoremₛ Across.small (t : Level Z w ν) (ts : List (Level Z w ν)) :
    Across Z (ts ++ [t]) (fun hs => ∃ H, H ∈ hs ∧ card H t.size) := by
  induction ts with
  | nil =>
    obtain_dep ⟨J,sj⟩ := empty_orders Z t.size
    refine ⟨J,J,J,sj.1,sj,sj.1,fun _ _ _ _ H _ _ _ thin => ?_⟩
    obtain_dep ⟨G,h⟩ := thin.1
    exact ⟨H,List.mem_cons_self,h.2.2.2.1⟩
  | cons a ts ih =>
    rw [List.cons_append,Across]
    apply Ensures.map Z (keep_seed Z a (reflexive_size Z a.size))
    intro H _
    apply Across.map Z ih
    rintro hs ⟨U,hu,sm⟩
    exact ⟨U,List.mem_cons_of_mem H hu,sm⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
