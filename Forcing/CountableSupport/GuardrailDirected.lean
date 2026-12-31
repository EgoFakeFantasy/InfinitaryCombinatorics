import GuardrailFilter
import CenteredPieces
import CantorSplitting
import GuardrailPreservation

/-! Internal finite directedness of the generic filter. -/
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
theoremₛ finite_lower (hw : M.IsOmega w) (O : order D V D) (sub : M.MemberSubset G D)
    (hb : M.mem b G)
    (join : ∀ p, M.mem p G → ∀ q, M.mem q G → ∃ r, M.mem r G ∧ ent r p V ∧ ent r q V)
    (ag : M.MemberSubset A G) (fa : fin w A) :
    ∃ s, M.mem s G ∧ ∀ p, M.mem p A → ent s p V := by
  obtain_dep ⟨R,r⟩ := Submatrix.restrict Z sub V
  have piece : Centered.Piece_d pairs w G R G := by
    apply Centered.piece_of_directed Z hw (order_of Z O r) (fun _ => id) hb
    intro p hp q hq
    obtain_dep ⟨s,hs,sp,sq⟩ := join p hp q hq
    exact ⟨s,hs,(r.2 s p).mpr ⟨hs,hp,sp⟩,(r.2 s q).mpr ⟨hs,hq,sq⟩⟩
  obtain_dep ⟨s,hs,all⟩ := piece.2 A ag fa
  exact ⟨s,hs,fun p hp => ((r.2 s p).mp (all p hp)).2.2⟩

/-- Choose a witness in a directed set for each of the finitely
many requests, then find a single refinement in that same set. -/
theoremₛ choose_lower (hw : M.IsOmega w) (O : order D V D) (sub : M.MemberSubset G D)
    (hb : M.mem b G)
    (join : ∀ p, M.mem p G → ∀ q, M.mem q G → ∃ r, M.mem r G ∧ ent r p V ∧ ent r q V)
    (fa : fin w A) {n} (φ : BinarySchema n) (ρ : Env M n)
    (each : ∀ y, M.mem y A → ∃ p, M.mem p G ∧ φ.denote ρ y p) :
    ∃ s, M.mem s G ∧ ∀ y, M.mem y A → ∃ p, M.mem p G ∧ φ.denote ρ y p ∧ ent s p V := by
  obtain_dep ⟨f,fn,choice⟩ := ZFC.uniformize_formula_l pairs Z φ ρ each
  obtainₛ F,ran := ⟪ranₛ(f)⟫
  obtain_dep ⟨k,hk,sz⟩ := fa
  have small : fin w F :=
    ⟨k,hk,small_range Z ((hw.isOrdinal kp).mem hk) sz fn.1 fn.2.1 ran⟩
  have fg : M.MemberSubset F G := fun p hp =>
    ((ran p).mp hp).elim fun _ yp => fn.output_mem_of_pairMember yp
  obtain_dep ⟨s,hs,lower⟩ := finite_lower Z hw O sub hb join fg small
  refine ⟨s,hs,fun y hy => ?_⟩
  obtain_dep ⟨p,hp,yp⟩ := fn.2.2 y hy
  exact ⟨p,hp,choice y p yp,lower p ((ran p).mpr ⟨y,yp⟩)⟩

section
variable {K₀ : Structure.{u}} (zK : K₀.Models ZFC) (e₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective e₀)
    (full : ∀ a y, K₀.mem y (e₀ a) ↔ ∃ x, M.mem x a ∧ e₀ x = y)
    (gen : Generic_d M D V D Ω)
    {G₀ : K₀.Domain} (read : ∀ x, K₀.mem x G₀ ↔ ∃ p, Ω p ∧ e₀ p = x)

include Z zK inj full gen read in
theoremₛ filter_directed :
    K₀.MemberSubset G₀ (e₀ D) ∧ (∃ b, K₀.mem b G₀) ∧
    ∀ p, K₀.mem p G₀ → ∀ q, K₀.mem q G₀ → ∃ r, K₀.mem r G₀ ∧
      Entry_d K₀ r p (e₀ V) ∧ Entry_d K₀ r q (e₀ V) := by
  obtain_dep ⟨b,gb⟩ := gen.inhabited
  refine ⟨?_,⟨e₀ b,(read _).mpr ⟨b,gb,rfl⟩⟩,?_⟩
  · intro p hp
    obtain_dep ⟨x,gx,rfl⟩ := (read p).mp hp
    exact (image_member_l e₀ inj full).mpr (gen.proper x gx).1
  intro p hp q hq
  obtain_dep ⟨x,gx,rfl⟩ := (read p).mp hp
  obtain_dep ⟨y,gy,rfl⟩ := (read q).mp hq
  obtain_dep ⟨r,gr,rx,ry⟩ := gen.directed x y gx gy
  have edge := image_entry_iff_l e₀ inj full (KP.exists_pair kp) zK.1
  exact ⟨e₀ r,(read _).mpr ⟨r,gr,rfl⟩,(edge _ _ _).mp rx,(edge _ _ _).mp ry⟩
end

end Guardrail
end InfinitaryCombinatorics.CountableSupport
