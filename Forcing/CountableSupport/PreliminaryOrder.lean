import DiagramSuborder

/-! Inclusion on the old small subfamilies of a stock of names. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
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
variable (M : Structure.{u}) in
set_predicate Inclusion_d / inclusion_m (S E) in M :=
  ⟪∀ A ∈ S, ∀ B ∈ S, entry_sat_l(A,B,E) ↔ A ⊆ B⟫

include Z in
theoremₛ inclusion (S : M.Domain) : ∃ E, Inclusion_d M S E := by
  obtainₛ E,_rel,law := ⟪A, B ∈ S | A ⊆ B⟫ using pairs
  exact ⟨E,fun A ha B hb => (law A B).trans
    ⟨fun h => h.2.2,fun sub => ⟨ha,hb,sub⟩⟩⟩

theoremₛ directed_subsets (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w β)
    (p : Subsets_d pairs β P S) (e : Inclusion_d M S E) :
    Preord_d M S E ∧ Strong_d pairs β S E := by
  refine ⟨⟨fun A ha => (e A ha A ha).mpr (fun _ h => h),?_⟩,?_⟩
  · intro A B C ha hb hc ab bc
    exact (e A ha C hc).mpr fun i hi => (e B hb C hc).mp bc i ((e A ha B hb).mp ab i hi)
  intro X sub sz
  obtainₛ U,un := ⟪⋃X⟫
  have hu : M.mem U S := by
    apply (p U).mpr
    constructor
    · intro i hi
      obtain_dep ⟨A,ha,ia⟩ := (un i).mp hi
      exact ((p A).mp (sub A ha)).1 i ia
    exact ZFC.infinite_union_l pairs Z hw inf sz un fun A ha => ((p A).mp (sub A ha)).2
  exact ⟨U,hu,fun A ha => (e A (sub A ha) U hu).mpr fun i hi => (un i).mpr ⟨A,ha,hi⟩⟩

variable {K : Structure.{u}} (C₀ : K.Models ZFC)
    (e : M.Domain → K.Domain) (inj : Function.Injective e)
    (full : ∀ a y, K.mem y (e a) ↔ ∃ z, M.mem z a ∧ e z = y)
include Z C₀ inj full in
theoremₛ image_inclusion (law : Inclusion_d M S E) : Inclusion_d K (e S) (e E) := by
  intro x hx y hy
  obtain ⟨A,ha,rfl⟩ := (full S x).mp hx
  obtain ⟨B,hb,rfl⟩ := (full S y).mp hy
  refine (image_entry_iff_l e inj full (KP.exists_pair kp) C₀.1 A B E).symm.trans
    ((law A ha B hb).trans ?_)
  constructor
  · intro sub i hi
    obtain ⟨z,hz,rfl⟩ := (full A i).mp hi
    exact (image_member_l e inj full).mpr (sub z hz)
  exact fun sub i hi => (image_member_l e inj full).mp (sub (e i) ((image_member_l e inj full).mpr hi))

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
