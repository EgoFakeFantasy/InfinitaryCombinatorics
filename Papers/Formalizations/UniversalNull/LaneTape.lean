import Formalizations.UniversalNull.LaneModulus
import Formalizations.UniversalNull.DiagonalLimit

/-! Read two disjoint bit streams per coordinate of an arbitrary finite
layout. Unused bit addresses are part of the ambient Cantor real. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}


open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
variable {a' b' x' y' i' j' u' v' : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (prod : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (pieces : Pieces_d pairs w P X N f)
variable (grid : Bits_d M w C J o e)

section
variable (M : Structure.{u})
set_predicate Tape_d / tape_m (w J c p u a) in M :=
  ⟪∀ i ∈ w, ∀ k, bit_sat_l(J,c,i,p,k) → (k ∈ u ↔ i ∈ a)⟫

set_predicate Tapes_d / tapes_m (w P J o e c u a x) in M :=
  ⟪a ∈ P ∧ x ∈ P ∧ Tape_d(w,J,c,o,u,a) ∧ Tape_d(w,J,c,e,u,x)⟫

set_predicate Slot_d / slot_m (w C J o e k) in M :=
  ⟪∃ c ∈ C, ∃ i ∈ w, bit_sat_l(J,c,i,o,k) ∨ bit_sat_l(J,c,i,e,k)⟫
end

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate AtSlot_d / atSlot_m (w P J o e N f c u b y) in M using K₀ :=
  ⟪b ∈ P ∧ y ∈ P ∧ ∃ a x, tapes_sat_l(w,P,J,o,e,c,u,a,x) ∧ stream_sat_l(w,P,N,f,a,x,b,y)⟫

set_predicate Writes_d / writes_m (w P C J o e N f u k) in M using K₀ :=
  ⟪(∃ c ∈ C, ∃ i ∈ w, ∃ b y, AtSlot_d(w,P,J,o,e,N,f,c,u,b,y) ∧
      ((bit_sat_l(J,c,i,o,k) ∧ i ∈ b) ∨ (bit_sat_l(J,c,i,e,k) ∧ i ∈ y))) ∨
    (¬ slot_sat_l(w,C,J,o,e,k) ∧ k ∈ u)⟫

set_predicate Shift_d / shift_m (w P C J o e N f u v) in M using K₀ :=
  ⟪(∀ k ∈ w, ¬ slot_sat_l(w,C,J,o,e,k) → (k ∈ u ↔ k ∈ v)) ∧
    ∀ c ∈ C, ∀ a x b y, tapes_sat_l(w,P,J,o,e,c,u,a,x) → tapes_sat_l(w,P,J,o,e,c,v,b,y) →
      stream_sat_l(w,P,N,f,a,x,b,y)⟫
end

include py grid

omit grid in
include Z in
theoremₛ read_tape_at (unique : ∀ i j k, Bit_d M J c i p j → Bit_d M J c i p k → j = k) (u : M.Domain) :
    ∃ a, M.mem a P ∧ Tape_d M w J c p u a := by
  obtainₛ a,cut := ⟪i ∈ w | ∃ k, bit_sat_l(J,c,i,p,k) ∧ k ∈ u⟫
  refine ⟨a,(py a).mpr (fun _ h => ((cut _).mp h).1),?_⟩
  intro i hi k bit
  refine ⟨fun ku => (cut i).mpr ⟨hi,k,bit,ku⟩,?_⟩
  intro ia
  obtain_dep ⟨_,j,bj,ju⟩ := (cut i).mp ia
  exact (unique i j k bj bit) ▸ ju

include Z in
theoremₛ read_tape (_hc : M.mem c C) (_hp : M.mem p w) (u : M.Domain) :
    ∃ a, M.mem a P ∧ Tape_d M w J c p u a :=
  read_tape_at Z py (fun i => grid.2.2.2.2.1 c i p) u

include Z in
theoremₛ tapes (hc : M.mem c C) (u : M.Domain) :
    ∃ a x, Tapes_d M w P J o e c u a x := by
  obtain_dep ⟨a,ha,ta⟩ := read_tape Z py grid hc grid.1 u
  obtain_dep ⟨x,hx,tx⟩ := read_tape Z py grid hc grid.2.1 u
  exact ⟨a,x,ha,hx,ta,tx⟩

include Z hw
omit grid in
theoremₛ tape_ext (total : ∀ i, M.mem i w → ∃ k, M.mem k w ∧ Bit_d M J c i p k)
    (ha : M.mem a P) (hb : M.mem b P)
    (ta : Tape_d M w J c p u a) (tb : Tape_d M w J c p u b) : a = b := by
  apply all_bits Z hw py ha hb
  intro n hn i hi
  have iw := (hw.isOrdinal kp).transitive n hn i hi
  obtain_dep ⟨k,_,bit⟩ := total i iw
  exact (ta i iw k bit).symm.trans (tb i iw k bit)

theoremₛ tape_unique (hc : M.mem c C) (hp : M.mem p w) (ha : M.mem a P) (hb : M.mem b P)
    (ta : Tape_d M w J c p u a) (tb : Tape_d M w J c p u b) : a = b :=
  tape_ext Z hw py (fun i hi => grid.2.2.2.1 c hc i hi p hp) ha hb ta tb

theoremₛ tapes_unique (hc : M.mem c C) (one : Tapes_d M w P J o e c u a x)
    (two : Tapes_d M w P J o e c u b y) : a = b ∧ x = y :=
  ⟨tape_unique Z hw py grid hc grid.1 one.1 two.1 one.2.2.1 two.2.2.1,
    tape_unique Z hw py grid hc grid.2.1 one.2.1 two.2.1 one.2.2.2 two.2.2.2⟩

include hN pieces in
theoremₛ slot_unique (hc : M.mem c C) (one : AtSlot_d pairs w P J o e N f c u b y)
    (two : AtSlot_d pairs w P J o e N f c u b' y') : b = b' ∧ y = y' := by
  obtain_dep ⟨hb,_,a,x,ta,s⟩ := one
  obtain_dep ⟨hb',_,a',x',ta',s'⟩ := two
  obtain ⟨rfl,rfl⟩ := tapes_unique Z hw py grid hc ta ta'
  exact stream_unique Z hw py hN pieces hb hb' s s'

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
