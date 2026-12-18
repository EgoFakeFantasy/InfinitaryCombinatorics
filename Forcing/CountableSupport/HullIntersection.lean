import HullRounds

/-! The single stable intersection realizing all finite requirements. -/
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
def Through (hs : List M.Domain) (D X : M.Domain) : Prop :=
  ∀ x, M.mem x X ↔ M.mem x D ∧ ∀ H, H ∈ hs → M.mem x H

def Meets (hs : List M.Domain) (H : M.Domain) : Prop :=
  ∀ x, M.mem x H ↔ ∀ U, U ∈ hs → M.mem x U

def Reaches (hs : List M.Domain) (D : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ X, Through (M := M) hs D X ∧ P X

variable {hs : List M.Domain} {P₀ : M.Domain → Prop}

theoremₛ through_nil (D : M.Domain) : Through (M := M) [] D D :=
  fun x => ⟨fun hx => ⟨hx,fun _ h => (List.not_mem_nil h).elim⟩,And.left⟩

theoremₛ prepend (tr : Trace_d M D H X) (ok : Through (M := M) hs X Y) :
    Through (M := M) (H :: hs) D Y := by
  intro x
  constructor
  · intro xy
    obtain ⟨xx,all⟩ := (ok x).mp xy
    obtain ⟨xd,xh⟩ := (tr x).mp xx
    refine ⟨xd,fun U hu => ?_⟩
    rcases List.mem_cons.mp hu with e | h
    · exact e.symm ▸ xh
    exact all U h
  rintro ⟨xd,all⟩
  exact (ok x).mpr ⟨(tr x).mpr ⟨xd,all H List.mem_cons_self⟩,
    fun U hu => all U (List.mem_cons_of_mem H hu)⟩

theoremₛ Reaches.prepend (tr : Trace_d M D H X) (ok : Reaches (M := M) hs X P₀) :
    Reaches (M := M) (H :: hs) D P₀ := by
  obtain_dep ⟨Y,ty,p⟩ := ok
  exact ⟨Y,Submatrix.prepend tr ty,p⟩

theoremₛ Meets.trace (meet : Meets (M := M) hs H) (ok : Through (M := M) hs D X) :
    Trace_d M D H X := fun x => (ok x).trans (and_congr Iff.rfl (meet x).symm)

include Z in
theoremₛ through (hs : List M.Domain) (D : M.Domain) :
    ∃ X, Through (M := M) hs D X := by
  induction hs generalizing D with
  | nil => exact ⟨D,through_nil D⟩
  | cons H hs ih =>
    obtain_dep ⟨U,tr⟩ := trace Z D H
    obtain_dep ⟨X,ok⟩ := ih U
    exact ⟨X,prepend tr ok⟩

/-- Obtain a single stable set. Its size is bounded by that of
the last round, even when other rounds are much larger. -/
theoremₛ realize_rounds (ts : List (Level Z w ν)) (a₀ : Level Z w ν)
    {P₀ : List M.Domain → Prop} (p : Across Z (ts ++ [a₀]) P₀)
    (r : Rule_d pairs ν F) :
    ∃ hs H, P₀ hs ∧ Meets (M := M) hs H ∧ Stable_d pairs ν F H ∧ card H a₀.size := by
  obtain_dep ⟨hs,⟨ok,K,hk,sk⟩,all⟩ := Across.realize Z
    (Across.and Z p (Across.small Z a₀ ts)) r
  obtain_dep ⟨H,tr⟩ := through Z hs K
  have meet : Meets (M := M) hs H := fun x => (tr x).trans
    ⟨And.right,fun g => ⟨g K hk,g⟩⟩
  exact ⟨hs,H,ok,meet,fun A sub sm y ay => (meet y).mpr
    (fun U hu => all U hu A (fun x hx => (meet x).mp (sub x hx) U hu) sm y ay),
    subset_size Z (fun x hx => ((tr x).mp hx).1) sk⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
