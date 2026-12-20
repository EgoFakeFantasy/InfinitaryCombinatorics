import MathiasMadForced

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mad

open RowQuotient
variable {w A J a f : M.Domain}

/-- Overlap bounds transport along a transitive image. The displayed
function need not be chosen canonically, and the embedding need not be
elementary. In particular the ground proof can choose the bound. -/
theorem image_overlap {N : Structure.{u}} (nz : N.Models ZFC) (j : M.Domain → N.Domain)
    (inj : Function.Injective j) (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    (seq : M.IsSetFunctionFromTo pairs J w A) (bound : OverlapGraph_d pairs w J a f) :
    OverlapGraph_d (pairing nz) (j w) (j J) (j a) (j f) := by
  have mem {x y} : N.mem (j x) (j y) ↔ M.mem x y := image_member_l j inj full
  have edge := image_entry_iff_l j inj full (KP.exists_pair kp) nz.1
  have seq' : N.IsSetFunctionFromTo (pairing nz) (j J) (j w) (j A) :=
    image_function_l j inj full seq
  have fn : N.IsSetFunctionFromTo (pairing nz) (j f) (j w) (j w) :=
    image_function_l j inj full bound.1
  refine ⟨fn, ?_⟩
  intro i t it b ib ne m ma mb tm
  obtain_dep ⟨u, _, rfl⟩ := (full w i).mp (fn.input_mem_of_pairMember it)
  obtain_dep ⟨v, _, rfl⟩ := (full w t).mp (fn.output_mem_of_pairMember it)
  obtain_dep ⟨c, _, rfl⟩ := (full A b).mp (seq'.output_mem_of_pairMember ib)
  obtain_dep ⟨r, ra, rfl⟩ := (full a m).mp ma
  exact bound.2 u v ((edge u v f).mpr it) c ((edge u c J).mpr ib)
    (fun eq => ne (congrArg j eq)) r ra (mem.mp mb) (mem.mp tm)

/-- Chodounský–Guzmán, *Indestructibility of ideals and MAD families*,
Proposition 33, in the transitive-image formulation for quotient models.
The range witnessing destruction is formed in N and avoids all of j A. -/
theorem loses_of_dominating {N : Structure.{u}} (nz : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    (nat : N.IsOmega (j w)) {g} (fg : N.IsSetFunctionFromTo (pairing nz) g (j w) (j w))
    (dom : ∀ f, M.IsSetFunctionFromTo pairs f w w → LeStar N (j w) (j f) g)
    (mad : MadFamily_d pairs w A) : LosesMad_d N (j w) (j A) := by
  obtain_dep ⟨J, seq⟩ := mad.1
  have rows : ∀ b, N.mem b (j A) → InfiniteReal_d N (j w) b := by
    intro b hb
    obtain_dep ⟨x, hx, rfl⟩ := (full A b).mp hb
    exact (infinite_iff j inj full).mpr (mad.2.1 x hx)
  have lift : N.IsSetInjectionFromTo (pairing nz) (j J) (j w) (j A) :=
    image_injection_l j inj full seq
  obtain_dep ⟨Y, big, escape⟩ := escaping_range nz nat rows lift fg
  refine ⟨Y, big, fun x hx hits => ?_⟩
  obtain_dep ⟨a, ha, rfl⟩ := (full A x).mp hx
  obtain_dep ⟨f, bound⟩ := overlap_graph Z mad seq.1 ha
  exact escape (j a) hx hits (j f) (image_overlap Z nz j inj full seq.1 bound) (dom f bound.1)

end Mad

end InfinitaryCombinatorics.CountableSupport
