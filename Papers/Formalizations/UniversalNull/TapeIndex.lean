import Formalizations.UniversalNull.LaneUniform
import Formalizations.UniversalNull.UnaryAdmissible

/-! A bijection between bits and pairs (input, position). The tag w
uses the existing tape notation. Every address belongs to a tape,
and every tape contains a single unary key followed by the full tail. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}

variable (M : Structure.{u}) in
set_predicate TapeIndex_d / tapeIndex_m (w E J) in M :=
  ⟪(∀ c ∈ E, ∀ i ∈ w, ∃ k ∈ w, bit_sat_l(J,c,i,w,k)) ∧
    (∀ c i j k, bit_sat_l(J,c,i,w,j) → bit_sat_l(J,c,i,w,k) →
      Formula.satisfies_extensionalEq_iff_eq(j,k)) ∧
    (∀ c i d j k, bit_sat_l(J,c,i,w,k) → bit_sat_l(J,d,j,w,k) →
      Formula.satisfies_extensionalEq_iff_eq(c,d) ∧ Formula.satisfies_extensionalEq_iff_eq(i,j)) ∧
    ∀ k ∈ w, ∃ c ∈ E, ∃ i ∈ w, bit_sat_l(J,c,i,w,k)⟫

theoremₛ tape_index (hw : M.IsOmega w) (cnt : card E w) (hc : M.mem c E) :
    ∃ J, TapeIndex_d M w E J := by
  obtainₛ D,one := ⟪{w,w}⟫
  obtainₛ I,wi := ⟪w × D⟫ using pairs
  obtainₛ A,ai := ⟪E × I⟫ using pairs
  have inA {x i a} (hx : M.mem x E) (hi : M.mem i w) (tile : Tile_d M a x i w) : M.mem a A := by
    obtain_dep ⟨r,ar,ri⟩ := tile
    exact (ai a).mpr ⟨x,hx,r,(wi r).mpr ⟨i,hi,w,(one w).mpr (.inl rfl),ri⟩,ar⟩
  have small := ZF.countable_product_l pairs zf hw cnt (ZF.countable_product_l pairs zf hw
    (CantorMass.refl Z w) (ZF.finite_countable_l pairs zf hw (Guardrail.finite_pair Z hw one)) wi) ai
  obtainₛ f,ff,read := ⟪i ∈ w ↦ a ∈ A | tile_sat_l(a,c,i,w)⟫ using pairs
  case total =>
    intro i _
    obtain_dep ⟨r,ri⟩ := (pairs).total i w
    obtain_dep ⟨a,ar⟩ := (pairs).total c r
    exact ⟨a,r,ar,ri⟩
  case unique => exact fun _ _ _ _ => tile_eq Z
  case bound => exact fun _ _ hi tile => inA hc hi tile
  have le : card w A := ⟨f,ff,fun i j a ia ja =>
    (tile_unique ((read i a).mp ia).2 ((read j a).mp ja).2).2.1⟩
  obtain_dep ⟨J,bij⟩ := ZF.equinumerous_of_cardinalLessOrEqual zf pairs small le
  refine ⟨J,?_,?_,?_,?_⟩
  · intro x hx i hi
    obtain_dep ⟨r,ri⟩ := (pairs).total i w
    obtain_dep ⟨a,ar⟩ := (pairs).total x r
    have tile : Tile_d M a x i w := ⟨r,ar,ri⟩
    obtain_dep ⟨k,hk,ak⟩ := bij.1.1.2.2 a (inA hx hi tile)
    exact ⟨k,hk,a,tile,ak⟩
  · rintro x i j k ⟨a,at',aj⟩ ⟨b,bt,bk⟩
    exact bij.1.1.1.2 a j k aj (tile_eq Z bt at' ▸ bk)
  · rintro x i y j k ⟨a,at',ak⟩ ⟨b,bt,bk⟩
    have eq := bij.1.2 a b k ak bk
    subst b
    exact ⟨(tile_unique at' bt).1,(tile_unique at' bt).2.1⟩
  intro k hk
  obtain_dep ⟨a,ha,ak⟩ := bij.2 k hk
  obtain_dep ⟨x,hx,r,hr,ar⟩ := (ai a).mp ha
  obtain_dep ⟨i,hi,v,hv,ri⟩ := (wi r).mp hr
  have eq := ((one v).mp hv).elim id id
  subst v
  exact ⟨x,hx,i,hi,a,⟨r,ar,ri⟩,ak⟩

variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)

include Z py index in
theoremₛ read_track (c u : M.Domain) : ∃ a, M.mem a P ∧ Tape_d M w J c w u a :=
  read_tape_at Z py (index.2.1 c) u

include Z hw py index in
theoremₛ track_eq (hc : M.mem c E) (ha : M.mem a P) (hb : M.mem b P)
    (ta : Tape_d M w J c w u a) (tb : Tape_d M w J c w u b) : a = b :=
  tape_ext Z hw py (index.1 c hc) ha hb ta tb

include Z hw fe index in
theoremₛ tracks_bound (hm : M.mem m w) :
    ∃ l, M.mem l w ∧ ∀ c, M.mem c E → ∀ i, M.mem i m → ∀ k, Bit_d M J c i w k → M.mem k l :=
  addresses_bound Z hw fe hm w index.1 index.2.1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
