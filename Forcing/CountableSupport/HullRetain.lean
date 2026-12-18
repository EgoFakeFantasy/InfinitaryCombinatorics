import HullIntersection

/-! Retaining small cofinal subsets and choosing when to shrink a large order. -/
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
/-- The two bounds on the final trace of D. -/
def AtIndex (D E κ β : M.Domain) (hs : List M.Domain) : Prop :=
  Reaches (M := M) hs D (fun X => Cones.Index_d pairs X E κ β)

variable {ts : List (Level Z w ν)}

theoremₛ preserve_index (pre : Preord_d M D E) (idx : Cones.Index_d pairs D E κ β)
    (fit : ∀ t, t ∈ ts → card β t.size) : Across Z ts (AtIndex Z D E κ β) := by
  induction ts generalizing D with
  | nil => exact ⟨D,through_nil D,idx⟩
  | cons t ts ih =>
    rw [Across]
    apply Ensures.map Z (keep_index Z t pre idx (fit t List.mem_cons_self))
    intro H ok
    obtain_dep ⟨X,tr⟩ := trace Z D H
    apply Across.map Z (ih (pre_trace pre tr) (ok X tr)
      (fun u h => fit u (List.mem_cons_of_mem _ h)))
    exact fun _ h => Reaches.prepend tr h

/-- A large order is shrunk once, while its small cofinal
subset is included in all subsequent rounds. -/
theoremₛ lower_index (t : Level Z w ν) (pre : Preord_d M D E)
    (big : Strong_d pairs t.size D E) (fit : ∀ u, u ∈ ts → card t.length u.size) :
    Across Z (t :: ts) (AtIndex Z D E t.length t.length) := by
  rw [Across]
  apply Ensures.map Z (shrink_order Z t big)
  intro H ok
  obtain_dep ⟨X,tr⟩ := trace Z D H
  apply Across.map Z (preserve_index Z (pre_trace pre tr) (ok X tr) fit)
  exact fun _ h => Reaches.prepend tr h

/-- Keep a whole order until its designated round. -/
theoremₛ delay (first : List (Level Z w ν)) (fit : ∀ u, u ∈ first → card D u.size)
    (p : Across Z ts (AtIndex Z D E κ β)) :
    Across Z (first ++ ts) (AtIndex Z D E κ β) := by
  induction first with
  | nil => exact p
  | cons t first ih =>
    rw [List.cons_append,Across]
    apply Ensures.map Z (keep_seed Z t (fit t List.mem_cons_self))
    intro H dh
    have tr : Trace_d M D H D := fun x => ⟨fun h => ⟨h,dh x h⟩,And.left⟩
    apply Across.map Z (ih (fun u h => fit u (List.mem_cons_of_mem _ h)))
    exact fun _ h => Reaches.prepend tr h

end Submatrix
end InfinitaryCombinatorics.CountableSupport
