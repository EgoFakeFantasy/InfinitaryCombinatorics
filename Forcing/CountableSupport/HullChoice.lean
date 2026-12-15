import ContinuationTail
import PPointMaster

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω χ H N : M.Domain}

/-- Bounded and functional on its first coordinate, with no restriction
on the size of the witnesses. -/
def Selects (I : kpair_convention_l.Interpretation M) (P F : M.Domain)
    (rel : M.Domain → M.Domain → Prop) : Prop :=
  M.IsSetFunction I F ∧ ∀ x, M.mem x P → ∃ y, Entry_d M x y F ∧ rel x y

theorem select_class {n} (φ : BinarySchema n) (ρ : Env M n)
    (rel : M.Domain → M.Domain → Prop) (law : ∀ x y, φ.denote ρ x y ↔ rel x y)
    (P : M.Domain) (total : ∀ x, M.mem x P → ∃ y, rel x y) :
    ∃ F, Selects pairs P F rel := by
  obtain_dep ⟨Y, cover⟩ := ZF.collection_exists_d zf φ ρ P (fun x hx => by
    obtain_dep ⟨y, hy⟩ := total x hx
    exact ⟨y, (law x y).mpr hy⟩)
  obtain_dep ⟨F, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := P) (Y := Y) cover
  refine ⟨F, fn.1, fun x hx => ?_⟩
  obtain_dep ⟨y, _, xy⟩ := fn.2.2 x hx
  exact ⟨y, xy, (law x y).mp (pick x y xy)⟩

theorem hull_lookup (hull : Hsub_d pairs ω χ H N) {F x y}
    (fn : M.IsSetFunction pairs F) (hf : M.mem F N) (hx : M.mem x N)
    (xy : Entry_d M x y F) : M.mem y N := by
  obtain_dep ⟨hw, _, _, hh, _, _, _, _, _, m, s, el⟩ := hull
  exact selem_entry_value_l pairs m.2 (ZF.h_transitive_l pairs zf hh) zf hw s el hf hx fn.2 xy

theorem hull_pair (hull : Hsub_d pairs ω χ H N) {a b p}
    (ha : M.mem a N) (hb : M.mem b N) (pair : KPair_d M p a b) : M.mem p N := by
  obtain_dep ⟨hw, reg, lt, hh, _, _, _, _, _, m, s, el⟩ := hull
  exact selem_kpair_closed_l Z hw reg lt hh m.2 s el ha hb pair

theorem hull_coords (hull : Hsub_d pairs ω χ H N) {a b p}
    (hp : M.mem p N) (pair : KPair_d M p a b) : M.mem a N ∧ M.mem b N := by
  obtain_dep ⟨hw, _, _, hh, _, _, _, _, _, m, s, el⟩ := hull
  exact selem_kpair_coords_l pairs zf hw (ZF.h_transitive_l pairs zf hh) m.2 s el hp pair

theorem hull_nat (hull : Hsub_d pairs ω χ H N) (wn : M.mem ω N) : M.MemberSubset ω N := by
  obtain_dep ⟨hw, _, _, hh, _, _, _, _, _, m, s, el⟩ := hull
  exact selem_omega_subset_l pairs m.2 (ZF.h_transitive_l pairs zf hh) zf hw s el wn

theorem Selects.lookup {P F rel} (sel : Selects pairs P F rel)
    (hull : Hsub_d pairs ω χ H N) (hf : M.mem F N) {x} (hx : M.mem x N) (xp : M.mem x P) :
    ∃ y, M.mem y N ∧ rel x y := by
  obtain_dep ⟨y, xy, good⟩ := sel.2 x xp
  exact ⟨y, hull_lookup Z hull sel.1 hf hx xy, good⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
