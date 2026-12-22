import Formalizations.UniversalNull.PrefixUniformForest
import Formalizations.UniversalNull.FullRandom

/-! Disjoint columns of a single full random input. At each source
one column reads a unary key and a second reads the Cantor coordinate. -/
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

section
variable (M : Structure.{u})
set_predicate Bit_d / bit_m (J c i o u) in M :=
  ⟪∃ r, tile_sat_l(r,c,i,o) ∧ entry_sat_l(r,u,J)⟫

set_predicate Bits_d / bits_m (w C J o e) in M :=
  ⟪o ∈ w ∧ e ∈ w ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(o,e) ∧
    (∀ c ∈ C, ∀ i ∈ w, ∀ b ∈ w, ∃ u ∈ w, Bit_d(J,c,i,b,u)) ∧
    (∀ c i b u v, Bit_d(J,c,i,b,u) → Bit_d(J,c,i,b,v) → Formula.satisfies_extensionalEq_iff_eq(u,v)) ∧
    (∀ c i b d j a u, Bit_d(J,c,i,b,u) → Bit_d(J,d,j,a,u) →
      Formula.satisfies_extensionalEq_iff_eq(c,d) ∧ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧
      Formula.satisfies_extensionalEq_iff_eq(b,a))⟫
end

theoremₛ bits (hw : M.IsOmega w) (fin : Finite_d pairs w C) :
    ∃ J o e, Bits_d M w C J o e := by
  obtain_dep ⟨n,hn,le⟩ := fin
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨e,suc,he⟩ := hw.1.2 o ho
  obtainₛ I,ww := ⟪w × w⟫ using pairs
  obtainₛ K,ci := ⟪C × I⟫ using pairs
  have small := CantorMass.trans Z le (CantorMass.inc Z ((hw.isOrdinal kp).transitive.memberSubset hn))
  obtain_dep ⟨J,inj⟩ := ZF.countable_product_l pairs zf hw small
    (ZF.countable_product_l pairs zf hw (CantorMass.refl Z w) (CantorMass.refl Z w) ww) ci
  refine ⟨J,o,e,ho,he,fun eq => empty o (eq.symm ▸ suc.predecessor_mem),?_,?_,?_⟩
  · intro c hc i hi b hb
    obtain_dep ⟨v,vb⟩ := (pairs).total i b
    obtain_dep ⟨r,rv⟩ := (pairs).total c v
    obtain_dep ⟨u,hu,ru⟩ := inj.1.2.2 r ((ci r).mpr ⟨c,hc,v,(ww v).mpr ⟨i,hi,b,hb,vb⟩,rv⟩)
    exact ⟨u,hu,r,⟨v,rv,vb⟩,ru⟩
  · rintro c i b u v ⟨r,rt,ru⟩ ⟨s,st,sv⟩
    exact inj.1.1.2 r u v ru (tile_eq Z st rt ▸ sv)
  rintro c i b d j a u ⟨r,rt,ru⟩ ⟨s,st,su⟩
  exact tile_unique rt ((inj.2 s r u su ru) ▸ st)

theoremₛ addresses_bound (hw : M.IsOmega w) (fin : Finite_d pairs w C)
    (hm : M.mem m w) (b : M.Domain)
    (total : ∀ c, M.mem c C → ∀ i, M.mem i w → ∃ u, M.mem u w ∧ Bit_d M J c i b u)
    (unique : ∀ c i u v, Bit_d M J c i b u → Bit_d M J c i b v → u = v) :
    ∃ l, M.mem l w ∧ ∀ c, M.mem c C → ∀ i, M.mem i m → ∀ u, Bit_d M J c i b u → M.mem u l := by
  obtainₛ K,cm := ⟪C × m⟫ using pairs
  have fk := ZF.finite_product_l pairs zf hw fin ⟨m,hm,CantorMass.refl Z m⟩ cm
  obtainₛ d,fn,graph := ⟪r ∈ K ↦ u ∈ w | u ∈ w ∧ ∃ c i, kpair_sat_l(r,c,i) ∧ bit_sat_l(J,c,i,b,u)⟫ using pairs
  case total =>
    intro r hr
    obtain_dep ⟨c,hc,i,hi,ri⟩ := (cm r).mp hr
    obtain_dep ⟨u,hu,bit⟩ := total c hc i ((hw.isOrdinal kp).transitive m hm i hi)
    exact ⟨u,hu,c,i,ri,bit⟩
  case unique =>
    rintro r _ u v ⟨_,c,i,ri,bu⟩ ⟨_,d,j,rj,bv⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ri rj
    exact unique c i u v bu bv
  obtainₛ A,ran := ⟪ranₛ(d)⟫
  obtain_dep ⟨n,hn,le⟩ := fk
  have small : Finite_d pairs w A := ⟨n,hn,small_range Z ((hw.isOrdinal kp).mem hn) le fn.1 fn.2.1 ran⟩
  have sub a (ha : M.mem a A) := ((ran a).mp ha).elim fun _ h => fn.output_mem_of_pairMember h
  obtain_dep ⟨l,hl,bound⟩ := ZF.finite_nat_bound_l pairs zf hw small sub
  refine ⟨l,hl,?_⟩
  intro c hc i hi u bit
  obtain_dep ⟨r,ri⟩ := (pairs).total c i
  obtain_dep ⟨v,hv,bv⟩ := total c hc i ((hw.isOrdinal kp).transitive m hm i hi)
  have eq := unique c i v u bv bit
  subst v
  exact bound u ((ran u).mpr ⟨r,(graph r u).mpr ⟨(cm r).mpr ⟨c,hc,i,hi,ri⟩,hv,c,i,ri,bit⟩⟩)

theoremₛ bit_bound (hw : M.IsOmega w) (fin : Finite_d pairs w C)
    (grid : Bits_d M w C J o e) (hm : M.mem m w) (b : M.Domain) (hb : M.mem b w) :
    ∃ l, M.mem l w ∧ ∀ c, M.mem c C → ∀ i, M.mem i m → ∀ u, Bit_d M J c i b u → M.mem u l :=
  addresses_bound Z hw fin hm b (fun c hc i hi => grid.2.2.2.1 c hc i hi b hb)
    (fun c i => grid.2.2.2.2.1 c i b)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
