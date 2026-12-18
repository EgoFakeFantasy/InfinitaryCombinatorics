import HullPosition

/-! The interleaving of earlier lengths and later closure widths. -/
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
/-- Every earlier round is long enough for the lower target
and short enough for the upper one. Its width covers the
current large cardinal. -/
def Earlier (ts : List (Level Z w w)) (α τ κ ρ : M.Domain) : Prop :=
  ∀ s, s ∈ ts → card α s.size ∧ card τ s.width ∧ M.MemberSubset κ s.length ∧ card s.length ρ

theoremₛ Level.width_le (t : Level Z w w) : card t.width t.size :=
  ZF.exists_inclusionInjection zf pairs
    ((Level.infinite Z t).1.1.transitive.memberSubset (Level.width_lt Z t))

theoremₛ Level.length_infinite (t : Level Z w w) :
    M.IsInfiniteCardinal pairs w t.length :=
  ⟨(Level.regular Z t).1,ZF.exists_inclusionInjection zf pairs
    ((Level.regular Z t).1.1.transitive.memberSubset t.config.2.2.2.2.2.2.2.1)⟩

theoremₛ precede {first : List (Level Z w w)} (t u : Level Z w w)
    (wide : card u.size t.width) (inside : M.MemberSubset u.length t.length)
    (lower : M.MemberSubset κ u.length) (upper : M.MemberSubset t.length ρ)
    (past : Earlier Z first α t.size u.length t.length) :
    Earlier Z (first ++ [t,u]) u.size u.width κ ρ := by
  have mid := ZF.exists_inclusionInjection zf pairs inside
  have hi := ZF.exists_inclusionInjection zf pairs upper
  have ut := compose_size Z wide (Level.width_le Z t)
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨_,ts,lo,le⟩ := past s h
    have us := compose_size Z ut ts
    exact ⟨compose_size Z us (Level.width_le Z s),compose_size Z (Level.width_le Z u) us,
      fun x hx => lo x (lower x hx),compose_size Z le hi⟩
  rcases List.mem_cons.mp h with e | h
  · subst s
    exact ⟨ut,compose_size Z (Level.width_le Z u) wide,fun x hx => inside x (lower x hx),hi⟩
  have e := List.mem_singleton.mp h
  subst s
  exact ⟨reflexive_size Z _,reflexive_size Z _,lower,compose_size Z mid hi⟩

theoremₛ slot {first last : List (Level Z w w)} (t u : Level Z w w)
    (wide : card u.size t.width) (inside : M.MemberSubset u.length t.length)
    (past : Earlier Z first α t.size u.length t.length) (hi : card t.length γ)
    (enough : card γ u.width) (fit : ∀ s, s ∈ last → card γ s.size) :
    Position Z (first ++ t :: u :: last) α t.size u.size u.length t.length := by
  have lo := ZF.exists_inclusionInjection zf pairs inside
  have tw := compose_size Z hi enough
  refine ⟨first,t,u,last,rfl,rfl,rfl,rfl,rfl,Level.length_infinite Z t,inside,
    compose_size Z tw (Level.width_le Z u),compose_size Z lo tw,wide,?_,
    fun s hs => compose_size Z hi (fit s hs)⟩
  intro s hs
  obtain ⟨sa,ts,low,up⟩ := past s hs
  exact ⟨sa,compose_size Z ts (Level.width_le Z s),low,up,
    compose_size Z (compose_size Z wide (Level.width_le Z t)) ts⟩

theoremₛ fit_cons {ts : List (Level Z w w)} (t : Level Z w w)
    (head : card γ t.size) (more : ∀ s, s ∈ ts → card γ s.size) :
    ∀ s, s ∈ t :: ts → card γ s.size := by
  intro s hs
  rcases List.mem_cons.mp hs with e | h
  · exact e.symm ▸ head
  exact more s h

end Submatrix
end InfinitaryCombinatorics.CountableSupport
