import GuardrailInduction
import MatrixPure

/-! Read exact conditions via one-coordinate comparisons, using the row splice meet. -/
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
section
variable (M : Structure.{u})

/-- A pure condition is determined from above by its checked
one-coordinate requirements. This predicate only mentions its
actual entries, so omitted top labels are immaterial. -/
set_predicate Exact_d / exact_m (b t D V p) in M :=
  ⟪∀ q ∈ D, (∀ i s, entry_sat_l(i,s,p) → ∀ z, check_sat_l(b,z,s) →
    ∀ u ∈ D, Matrix.slotAt_sat_l(i,b,t,b,z,u) → entry_sat_l(q,u,V)) → entry_sat_l(q,p,V)⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Display_d / display_m (w b t P D V) in M using I₀ :=
  ⟪∀ x ∈ D, ∃ p ∈ D, entry_sat_l(p,x,V) ∧ Pure_d(w,b,P,p) ∧ Exact_d(b,t,D,V,p)⟫

theoremₛ exact_before (link : Row_link_d pairs i D V B R)
    (ex : Exact_d M b t D V p)
    (hq : M.mem q B)
    (rest : M.IsRestrictionOf pairs r q i)
    (h : ∀ j s, ent j s p → ∀ z, Check_d M b z s →
      ∀ u, M.mem u B → Matrix.Slot_d M j b t b z u → ent q u R) : ent r p V := by
  obtain_dep ⟨v,hv,res⟩ := link.restrict q hq
  have hr : M.mem r D := res.eq Z.1 rest ▸ hv
  apply ex r hr
  intro j s js z cz u hu tag
  have self : M.IsRestrictionOf pairs u u i := ⟨(link.rows u hu).graph,fun a c =>
    ⟨fun ac => ⟨(link.rows u hu).domain a c ac,ac⟩,And.right⟩⟩
  exact link.mono q u r u hq (link.mem _ hu) rest self (h j s js z cz u (link.mem _ hu) tag)

variable (ext : Extension pairs i j b t P D V B R W)
include ext

/-- Splicing at the last coordinate gives the greatest lower
bound of the prefix and the singleton for the last label. -/
theoremₛ Extension.exact_slot (hr : M.mem r D) (ex : Exact_d M b t D V r)
    (hp : M.mem p P) (tag : Matrix.Slot_d M i b t r p x) : Exact_d M b t B R x := by
  obtain_dep ⟨N,ca,_,next⟩ := ext.factor
  obtain_dep ⟨s,cs,app⟩ := tag
  intro q hq all
  obtain_dep ⟨a,ha,rest⟩ := ext.link.restrict q hq
  have ar := exact_before Z ext.link ex hq rest (fun l u lu =>
    all l u ((row_append_entry_l M app _ _).mpr (Or.inl lu)))
  have qr := ext.ran.order.trans q a r hq (ext.link.mem _ ha) (ext.link.mem _ hr)
    (ext.link.below q a hq rest) ((ext.link.order _ _ ha hr).mpr ar)
  by_cases eq : s = t
  · rw [row_append_unique_l M Z.1 app (show Row_append_d M i t r s r from Or.inl ⟨eq,rfl⟩)]
    exact qr
  obtain_dep ⟨u,single⟩ := row_append_exists_l M kp i t b s
  have hu := slot_mem Z ext.row ca next ext.row.base hp (show Matrix.Slot_d M i b t b p u from
    ⟨s,cs,single⟩)
  have bot := ext.row.rows b ext.row.base
  have pre : M.IsRestrictionOf pairs b u i := ⟨bot.graph,
    row_append_prefix_l (KP.mem_irrefl_d kp i) bot single⟩
  exact ext.link.splice_glb u b r x q hu pre hr (ext.row.top _ hr)
    (row_append_splice_l Z.1 (KP.mem_irrefl_d kp i) bot single app) hq
    (all i s ((row_append_entry_l M app _ _).mpr (Or.inr ⟨eq,rfl,rfl⟩)) p cs u hu ⟨s,cs,single⟩) qr

end Guardrail
end InfinitaryCombinatorics.CountableSupport
