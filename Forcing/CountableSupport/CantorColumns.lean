import CantorCharacterization
import CantorLocal

/-! Internal columns and independent cells of specified dyadic measure. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

/-- A single injection ω × ω → ω supplies all bit positions. At
fixed k the first k bits of distinct columns are disjoint. -/
def Grid (J : kpair_convention_l.Interpretation M) (w E : M.Domain) : Prop :=
  ∃ W, M.IsCartesianProduct J W w w ∧ M.IsSetInjectionFromTo J E W w

theoremₛ grid (hw : M.IsOmega w) : ∃ E, Grid pairs w E := by
  obtainₛ W,sq := ⟪w × w⟫ using pairs
  obtain_dep ⟨E,inj⟩ := ZF.countable_product_l pairs zf hw (refl Z w) (refl Z w) sq
  exact ⟨E,W,sq,inj⟩

section
variable (M : Structure.{u})

set_predicate Column_d / column_m (E k j a) in M :=
  ⟪∃ t ∈ k, ∃ v, kpair_sat_l(v,j,t) ∧ entry_sat_l(v,a,E)⟫

set_predicate Vacant_d / vacant_m (E k j x) in M :=
  ⟪∀ a, Column_d(E,k,j,a) → a ∉ x⟫

set_predicate Cell_d / cell_m (P E k j C) in M :=
  ⟪∀ x, x ∈ C ↔ x ∈ P ∧ Vacant_d(E,k,j,x)⟫
end

theoremₛ disjoint_columns (g : Grid pairs w E)
    (p : Column_d M E k i a) (q : Column_d M E l j a) : i = j := by
  obtain_dep ⟨_,_,inj⟩ := g
  obtain_dep ⟨_,_,u,iu,ua⟩ := p
  obtain_dep ⟨_,_,v,jv,va⟩ := q
  have eq := inj.2 u v a ua va
  subst v
  exact (kpair_injective_l M iu jv).1

theoremₛ column (hw : M.IsOmega w) (g : Grid pairs w E) (hk : M.mem k w) (hj : M.mem j w) :
    ∃ D, (∀ a, M.mem a D ↔ Column_d M E k j a) ∧ M.MemberSubset D w ∧
      card k D ∧ card D k := by
  obtain_dep ⟨W,sq,inj⟩ := g
  obtainₛ f,fn,read := ⟪t ∈ k ↦ a ∈ w | ∃ v, kpair_sat_l(v,j,t) ∧ entry_sat_l(v,a,E)⟫ using pairs
  case total =>
    intro t ht
    obtain_dep ⟨v,jt⟩ := (pairs).total j t
    obtain_dep ⟨a,_,va⟩ := inj.1.2.2 v ((sq v).mpr ⟨j,hj,t,
      (hw.isOrdinal kp).transitive k hk t ht,jt⟩)
    exact ⟨a,v,jt,va⟩
  case unique =>
    rintro t _ a b ⟨u,ju,ua⟩ ⟨v,jv,vb⟩
    have eq := kpair_unique_l M Z.1 ju jv
    subst v
    exact inj.1.1.2 u a b ua vb
  case bound =>
    rintro t a _ ⟨_,_,va⟩
    exact inj.1.output_mem_of_pairMember va
  obtainₛ D,ran := ⟪ranₛ(f)⟫
  have fd : M.IsSetFunctionFromTo pairs f k D := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro t ht
    obtain_dep ⟨a,_,ta⟩ := fn.2.2 t ht
    exact ⟨a,(ran a).mpr ⟨t,ta⟩,ta⟩
  refine ⟨D,?_,?_,⟨f,fd,?_⟩,ZFC.surjection_bound_l pairs Z fd ?_⟩
  · intro a
    refine (ran a).trans ⟨?_,?_⟩
    · rintro ⟨t,ta⟩
      exact ⟨t,(read t a).mp ta⟩
    rintro ⟨t,ht,h⟩
    exact ⟨t,(read t a).mpr ⟨ht,h⟩⟩
  · intro a ha
    obtain_dep ⟨_,ta⟩ := (ran a).mp ha
    exact fn.output_mem_of_pairMember ta
  · intro r s a ra sa
    obtain_dep ⟨_,u,ju,ua⟩ := (read r a).mp ra
    obtain_dep ⟨_,v,jv,va⟩ := (read s a).mp sa
    have eq := inj.2 u v a ua va
    subst v
    exact (kpair_injective_l M ju jv).2
  intro a ha
  obtain_dep ⟨t,ta⟩ := (ran a).mp ha
  exact ⟨t,fn.input_mem_of_pairMember ta,ta⟩

include Z in
theoremₛ cell (P E k j : M.Domain) : ∃ C, Cell_d M P E k j C := by
  obtainₛ C,cut := ⟪x ∈ P | vacant_sat_l(E,k,j,x)⟫
  exact ⟨C,cut⟩

theoremₛ cell_cost (hw : M.IsOmega w) (power : pow P w) (g : Grid pairs w E)
    (hk : M.mem k w) (hj : M.mem j w) (read : Cell_d M P E k j C) :
    Clopen_d M w P C ∧ Tiny_d pairs w k C := by
  obtain_dep ⟨D,col,sub,kd,dk⟩ := column Z hw g hk hj
  obtain_dep ⟨m,hm,dm⟩ := ZF.finite_nat_bound_l pairs zf hw ⟨k,hk,dk⟩ sub
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have cyl : Tube_d M P D o C := by
    intro x
    refine (read x).trans (and_congr Iff.rfl ⟨?_,?_⟩)
    · exact fun h a ha => iff_of_false (empty a) (h a ((col a).mp ha))
    exact fun h a ca ax => empty a ((h a ((col a).mpr ca)).mpr ax)
  refine ⟨⟨fun x hx => ((read x).mp hx).1,m,hm,?_⟩,tube_bits Z hw power hm dm kd cyl⟩
  exact fun x hx y hy e => (cyl y).mpr ⟨hy,link ((cyl x).mp hx).2 (trim dm e)⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
