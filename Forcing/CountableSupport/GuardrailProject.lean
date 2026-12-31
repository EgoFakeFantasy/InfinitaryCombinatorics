import GuardrailStamps
import GuardrailLetters

/-! Project a simultaneous request and read its successor clause at a checked label. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF
theoremₛ project (link : Row_link_d pairs α D V B R) (le : M.MemberSubset α β)
    (hp : M.mem p B) (rest : M.IsRestrictionOf pairs r p α)
    (covered : Covers_d M β b t P B R C a p) : Covers_d M α b t P D V C a r := by
  intro i hi z hz az u hu tag
  have self : M.IsRestrictionOf pairs u u α := ⟨(link.rows u hu).graph,fun j s =>
    ⟨fun h => ⟨(link.rows u hu).domain j s h,h⟩,And.right⟩⟩
  exact link.mono p u r u hp (link.mem _ hu) rest self
    (covered i (le i hi) z hz az u (link.mem _ hu) tag)

theoremₛ before (link : Row_link_d pairs α D V B R) (seat : Seated_d M α b t P D)
    (hr : M.mem r D) (covered : Covers_d M α b t P D V C a r)
    (hi : M.mem i α) (hz : M.mem z P) (az : Letter_d M C i a z)
    (tag : Matrix.Slot_d M i b t b z u) :
    M.mem u D ∧ ent r u R := by
  obtain_dep ⟨v,hv,s⟩ := seat i hi z hz
  have hu : M.mem u D := slot_unique Z s tag ▸ hv
  exact ⟨hu,(link.order r u hr hu).mpr (covered i hi z hz az u hu tag)⟩

structure Extension (I₀ : kpair_convention_l.Interpretation M)
    (i j b t P D V B R W : M.Domain) : Prop where
  succ : M.SuccessorOf j i
  row : Row_stage_d M i D V b
  ran : Row_stage_d M j B R b
  link : Row_link_d I₀ i D V B R
  seat : Seated_d M i b t P D
  factor : ∃ N, Check_d M b P N ∧ Named_d M D V b N W t ∧ Row_next_d M i D V b N W t B R

variable (ext : Extension pairs i j b t P D V B R W)
include ext

theoremₛ Extension.edge (hr : M.mem r D) (ha : M.mem a D)
    (hp : M.mem p P) (hq : M.mem q P)
    (left : Matrix.Slot_d M i b t r p x) (right : Matrix.Slot_d M i b t a q y) :
    ent x y R ↔ ent r a V ∧ Press_d M D V b W r p q := by
  obtain_dep ⟨_,ca,_,next⟩ := ext.factor
  exact slot_iff Z ext.row ca next hr ha hp hq left right

theoremₛ Extension.cover (sect : Section_d M C i S)
    (hr : M.mem r D) (hp : M.mem p P) (slot' : Matrix.Slot_d M i b t r p x) :
    Covers_d M j b t P B R C a x ↔
      Covers_d M i b t P D V C a r ∧
      ∀ z, M.mem z P → ent a z S → Press_d M D V b W r p z := by
  obtain_dep ⟨_,ca,_,next⟩ := ext.factor
  have hx := slot_mem Z ext.row ca next hr hp slot'
  obtain_dep ⟨s,_,app⟩ := (show Matrix.Slot_d M i b t r p x from slot')
  have rest : M.IsRestrictionOf pairs r x i := ⟨(ext.row.rows _ hr).graph,
    row_append_prefix_l (KP.mem_irrefl_d kp i) (ext.row.rows _ hr) app⟩
  constructor
  · intro cv
    refine ⟨project Z ext.link (fun k hk => (ext.succ k).mpr (Or.inl hk)) hx rest cv,
      fun z hz az => ?_⟩
    obtain_dep ⟨u,hu,tag⟩ := slot Z ext.row ca next ext.row.base hz
    exact ((ext.edge Z hr ext.row.base hp hz slot' tag).mp
      (cv i ext.succ.predecessor_mem z hz ((sect a z).mpr az) u hu tag)).2
  rintro ⟨cv,active⟩ k hk z hz az u hu tag
  rcases (ext.succ k).mp hk with ki | eq
  · exact ext.ran.order.trans x r u hx (ext.link.mem r hr) hu (ext.link.below x r hx rest)
      (before Z ext.link ext.seat hr cv ki hz az tag).2
  have same := Z.1.eq_of_same_members k i eq
  subst k
  exact (ext.edge Z hr ext.row.base hp hz slot' tag).mpr
    ⟨ext.row.top r hr,active z hz ((sect a z).mp az)⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
