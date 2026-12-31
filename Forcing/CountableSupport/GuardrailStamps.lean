import RectangleSlot
import GuardrailRequests

/-! Read requests as comparisons with one-coordinate conditions of an actual row. -/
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
section
variable (M : Structure.{u})

/-- A book C has a table at each coordinate. An address a is
either a request y (for a root) or the pair (y,k) for a trial. -/
set_predicate Letter_d / letter_m (C i a z) in M :=
  ⟪∃ R, entry_sat_l(i,R,C) ∧ entry_sat_l(a,z,R)⟫

set_predicate Section_d / section_m (C i R) in M :=
  ⟪∀ a z, Letter_d(C,i,a,z) ↔ entry_sat_l(a,z,R)⟫

set_predicate Seated_d / seated_m (α b t P D) in M :=
  ⟪∀ i ∈ α, ∀ z ∈ P, ∃ u ∈ D, Matrix.slotAt_sat_l(i,b,t,b,z,u)⟫

set_predicate Covers_d / covers_m (α b t P D V C a p) in M :=
  ⟪∀ i ∈ α, ∀ z ∈ P, Letter_d(C,i,a,z) →
    ∀ u ∈ D, Matrix.slotAt_sat_l(i,b,t,b,z,u) → entry_sat_l(p,u,V)⟫

set_predicate Stamp_d / stamp_m (α b t P D V C I L) in M :=
  ⟪∀ a p, entry_sat_l(a,p,L) ↔ a ∈ I ∧ p ∈ D ∧ Covers_d(α,b,t,P,D,V,C,a,p)⟫
end

include Z in
theoremₛ stamp (α b t P D V C I : M.Domain) :
    ∃ L, Stamp_d M α b t P D V C I L := by
  obtainₛ Y,un := ⟪I ∪ D⟫
  obtainₛ L,_rel,law := ⟪a, p ∈ Y | a ∈ I ∧ p ∈ D ∧ Covers_d(α,b,t,P,D,V,C,a,p)⟫ using pairs
  exact ⟨L,fun a p => (law a p).trans ⟨fun h => h.2.2,
    fun h => ⟨(un a).mpr (Or.inl h.1),(un p).mpr (Or.inr h.2.1),h⟩⟩⟩

theoremₛ cover_down (O : order D V D) (hp : M.mem p D) (hq : M.mem q D)
    (qp : ent q p V) (c : Covers_d M α b t P D V C a p) :
    Covers_d M α b t P D V C a q :=
  fun i hi z hz az u hu tag => O.trans q p u hq hp hu qp (c i hi z hz az u hu tag)

theoremₛ persistent (O : order D V D) (l : Stamp_d M α b t P D V C I L) :
    Persistent_d M D V L := by
  intro p hp q hq qp a ap
  obtain ⟨ha,_,c⟩ := (l a p).mp ap
  exact (l a q).mpr ⟨ha,hq,cover_down O hp hq qp c⟩

theoremₛ read_trial (dom : prod I X w) (s : Stamp_d M α b t P D V C I T)
    (hy : M.mem y X) (hk : M.mem k w) (hp : M.mem p D) (tag : KPair_d M a y k) :
    Bounding.Mark_d M T y k p ↔ Covers_d M α b t P D V C a p := by
  constructor
  · rintro ⟨u,key,up⟩
    exact ((s a p).mp (kpair_unique_l M Z.1 tag key ▸ up)).2.2
  exact fun h => ⟨a,tag,(s a p).mpr ⟨(dom a).mpr ⟨y,hy,k,hk,tag⟩,hp,h⟩⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
