import HullSplit

/-! Two designated rounds for the two ends of a relational system. -/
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
section
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)

/-- The COB order D and the two orders carrying dual cones.
In the linear application Q is the order on α and R on τ. -/
set_predicate Triple_d / triple_m (α τ β D E Q R) in M using I, hE :=
  ⟪preord_sat_l(D,E) ∧ Strong_d(β,D,E) ∧
    preord_sat_l(α,Q) ∧ Strong_d(τ,α,Q) ∧ preord_sat_l(τ,R) ∧ Strong_d(β,τ,R)⟫
end

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Marks_d / marks_m (α τ κ ρ D E Q R H) in M using I :=
  ⟪∃ X Y U, Trace_d(D,H,X) ∧ Cones.index_sat_l(X,E,κ,ρ) ∧
    Trace_d(α,H,Y) ∧ Cones.index_sat_l(Y,Q,ρ,ρ) ∧ Trace_d(τ,H,U) ∧ Cones.index_sat_l(U,R,κ,κ)⟫

/-- Two consecutive rounds. The first sets the upper target
ρ and the second the lower target κ. Earlier lengths lie in
[κ,ρ] and later sizes still accommodate the cofinal sets. -/
def Position (ts : List (Level Z w ν)) (α τ β κ ρ : M.Domain) : Prop :=
  ∃ (first : List (Level Z w ν)) (t u : Level Z w ν) (last : List (Level Z w ν)),
    ts = first ++ t :: u :: last ∧
    τ = t.size ∧ β = u.size ∧ κ = u.length ∧ ρ = t.length ∧
    M.IsInfiniteCardinal pairs w ρ ∧ M.MemberSubset κ ρ ∧ card ρ β ∧
    card κ u.width ∧ card β t.width ∧
    (∀ s, s ∈ first → card α s.size ∧ card τ s.size ∧
      M.MemberSubset κ s.length ∧ card s.length ρ ∧ card β s.width) ∧
    (∀ s, s ∈ last → card ρ s.size)

def Reached (α τ κ ρ D E Q R : M.Domain) (hs : List M.Domain) : Prop :=
  AtIndex Z D E κ ρ hs ∧ AtIndex Z α Q ρ ρ hs ∧ AtIndex Z τ R κ κ hs

theoremₛ read_marks {hs : List M.Domain} (h : Reached Z α τ κ ρ D E Q R hs)
    (meet : Meets (M := M) hs H) : Marks_d pairs α τ κ ρ D E Q R H := by
  obtain_dep ⟨⟨X,dx,ix⟩,⟨Y,ay,iy⟩,⟨U,tu,iu⟩⟩ := h
  exact ⟨X,Y,U,meet.trace dx,ix,meet.trace ay,iy,meet.trace tu,iu⟩

theoremₛ reached {ts : List (Level Z w ν)}
    (pos : Position Z ts α τ β κ ρ) (h : Triple_d pairs α τ β D E Q R) :
    Across Z ts (Reached Z α τ κ ρ D E Q R) := by
  obtain_dep ⟨first,t,u,last,rfl,rfl,rfl,rfl,rfl,inf,sub,le,wide,width,early,late⟩ := pos
  obtain ⟨pd,sd,pa,sa,pt,st⟩ := h
  have lo := ZF.exists_inclusionInjection zf pairs sub
  have c := split_index Z (first ++ [t]) u (last := last) inf pd sd wide le lo (by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact (early s hs).2.2
    have eq := List.mem_singleton.mp hs
    subst s
    exact ⟨sub,reflexive_size Z t.length,width⟩) late
  have upper := lower_index Z t (ts := u :: last) pa sa (by
    intro s hs
    rcases List.mem_cons.mp hs with e | hs
    · exact e.symm ▸ le
    exact late s hs)
  have high := delay Z first (fun s hs => (early s hs).1) upper
  have lower := lower_index Z u (ts := last) pt st
    (fun s hs => compose_size Z lo (late s hs))
  have low := delay Z (first ++ [t]) (D := t.size) (by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact (early s hs).2.1
    have eq := List.mem_singleton.mp hs
    subst s
    exact reflexive_size Z t.size) lower
  rw [List.append_assoc] at c low
  exact Across.and Z c (Across.and Z high low)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
