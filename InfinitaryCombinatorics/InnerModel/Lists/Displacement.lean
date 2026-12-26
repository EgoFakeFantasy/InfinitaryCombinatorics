import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShiftLayer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # A moved ordinal cannot be indexed by a fixed initial segment

Only bounded elementarity is needed. Even a partial graph in the
source cannot distinguish all points below the critical point with
parameters in the fixed segment. The graph need not belong to a model
of separation or collection.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (E : Extensional M)

private set_predicate Separates / separates_m (d χ f) in M using E :=
  ⟪∀ x ∈ d, ∃ y ∈ χ, rd_entry0_sat_l(x,y,f) ∧
    ∀ z ∈ d, rd_entry0_sat_l(z,y,f) → z = x⟫

private set_predicate ListsAll / listsAll_m (d χ f) in M using E :=
  ⟪∀ x ∈ d, ∃ y ∈ χ, rd_entry0_sat_l(y,x,f) ∧
    ∀ z ∈ d, rd_entry0_sat_l(y,z,f) → z = x⟫

private set_predicate HasInput / hasInput_m (d y f) in M using E :=
  ⟪∃ x ∈ d, rd_entry0_sat_l(x,y,f)⟫

private set_predicate HasValue / hasValue_m (d y f) in M using E :=
  ⟪∃ x ∈ d, rd_entry0_sat_l(y,x,f)⟫

end

private theoremₛ separates_delta {n} (d χ f : Term n) : (separates_m d χ f).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)))))

private theoremₛ listsAll_delta {n} (d χ f : Term n) : (listsAll_m d χ f).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)))))

private theoremₛ hasInput_delta {n} (d y f : Term n) : (hasInput_m d y f).IsDelta0 :=
  .existsMem _ (rd_entry0_delta_l ..)

private theoremₛ hasValue_delta {n} (d y f : Term n) : (hasValue_m d y f).IsDelta0 :=
  .existsMem _ (rd_entry0_delta_l ..)

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {X Y j d e y f g : M.Domain} (m : Ra_delta_map_d k X Y j)
  (de : Rd_entry_d d e j) (yy : Rd_entry_d y y j) (fg : Rd_entry_d f g j)
include m de yy fg

theoremₛ input_iff :
    (∃ x, M.mem x d ∧ Rd_entry_d x y f) ↔ ∃ x, M.mem x e ∧ Rd_entry_d x y g := by
  change HasInput (M := M) d y f ↔ HasInput (M := M) e y g
  transferₛ via m.delta using [de,yy,fg,hasInput_delta]

theoremₛ value_iff :
    (∃ x, M.mem x d ∧ Rd_entry_d y x f) ↔ ∃ x, M.mem x e ∧ Rd_entry_d y x g := by
  change HasValue (M := M) d y f ↔ HasValue (M := M) e y g
  transferₛ via m.delta using [de,yy,fg,hasValue_delta]

end

/-- The critical point, its image and the single elementary map
witnessing the displacement. -/
structure Displacement (p : M.Models KP) (Y d e j : M.Domain) : Prop where
  map : Ra_delta_map_d p Y Y j
  moved : Rd_entry_d d e j
  up : M.mem d e
  fixed : ∀ x, M.mem x d → Rd_entry_d x x j

namespace Displacement
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z
variable {Y d e j χ b f : M.Domain} (h : Displacement k Y d e j)
include h

theoremₛ no_injection (od : M.IsOrdinal d) (cd : M.mem χ d)
    (db : M.MemberSubset d b) (fy : M.mem f Y) :
    ¬ M.IsSetInjectionFromTo I f b χ := by
  intro inj
  have sep : Separates (M := M) d χ f := by
    intro x xd
    obtain_dep ⟨y,yc,xy⟩ := inj.1.2.2 x (db x xd)
    exact ⟨y,yc,xy,fun z _ zy v => by rw [inj.2 z x y zy xy]⟩
  obtain_dep ⟨g,_,fg⟩ := h.map.inject.1.2.2 f fy
  have moved : Separates (M := M) e χ g := by
    transferₛ from sep via h.map.delta using [h.moved,h.fixed χ cd,fg,separates_delta]
  obtain_dep ⟨y,yc,dy,only⟩ := moved d h.up
  have yy := h.fixed y (od.transitive χ cd y yc)
  have reflect := input_iff Z h.map h.moved yy fg
  obtain_dep ⟨x,xd,xy⟩ := reflect.mpr ⟨d,h.up,dy⟩
  have xx := h.fixed x xd
  have xe : M.mem x e := by
    transferₛ from xd via h.map.delta using [xx,h.moved] reading Formula.satisfies_mem_iff
  have xg : Rd_entry_d x y g := by
    transferₛ from xy via h.map.delta using [xx,yy,fg,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact KP.mem_irrefl_d k d ((Z.1.eq_of_same_members x d (only x xe xg)) ▸ xd)

theoremₛ no_surjection (od : M.IsOrdinal d) (cd : M.mem χ d)
    (db : M.MemberSubset d b) (fy : M.mem f Y)
    (fn : M.IsSetFunctionFromTo I f χ b) : ¬ M.IsSetSurjectiveOnto I f χ b := by
  intro onto
  have all : ListsAll (M := M) d χ f := by
    intro x xd
    obtain_dep ⟨y,yc,yx⟩ := onto x (db x xd)
    exact ⟨y,yc,yx,fun z _ yz v => by rw [fn.1.2 y z x yz yx]⟩
  obtain_dep ⟨g,_,fg⟩ := h.map.inject.1.2.2 f fy
  have moved : ListsAll (M := M) e χ g := by
    transferₛ from all via h.map.delta using [h.moved,h.fixed χ cd,fg,listsAll_delta]
  obtain_dep ⟨y,yc,yd,only⟩ := moved d h.up
  have yy := h.fixed y (od.transitive χ cd y yc)
  have reflect := value_iff Z h.map h.moved yy fg
  obtain_dep ⟨x,xd,yx⟩ := reflect.mpr ⟨d,h.up,yd⟩
  have xx := h.fixed x xd
  have xe : M.mem x e := by
    transferₛ from xd via h.map.delta using [xx,h.moved] reading Formula.satisfies_mem_iff
  have xg : Rd_entry_d y x g := by
    transferₛ from yx via h.map.delta using [yy,xx,fg,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact KP.mem_irrefl_d k d ((Z.1.eq_of_same_members x d (only x xe xg)) ▸ xd)

end Displacement

end InfinitaryCombinatorics.DoddJensen.Guessing
