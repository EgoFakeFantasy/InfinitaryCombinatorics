import InfinitaryCombinatorics.Forcing.Boolean.IterationForcing
import DenseBounding

/-! Reverse the existing minimum conversions. Either a small splitting
number or a small bounding number fixes both 𝔭 and 𝔥. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration

variable {M : Structure.{1}} (Z : M.Models ZFC) {w k c P F : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z hw


open Characteristics

theoremₛ read_bound (num : BoundAt_d pairs w k) : UnbLeast_d pairs w k := by
  obtain_dep ⟨card,⟨A,size,good⟩,low⟩ := num
  refine (read_least pairs w k).2.1.mpr ⟨card,⟨A,size,(unbounded_iff Z hw A).mp good⟩,?_⟩
  intro μ lt X cap witness
  obtain ⟨fn,hit⟩ := (unbounded_iff Z hw X).mpr witness
  obtain_dep ⟨g,hg,bound⟩ := low μ lt X cap fn
  obtain_dep ⟨f,hf,no⟩ := hit g hg
  exact no (bound f hf)

theoremₛ read_dom (num : DomAt_d pairs w k) : DomLeast_d pairs w k := by
  obtain_dep ⟨card,⟨A,size,good⟩,low⟩ := num
  refine (read_least pairs w k).1.mpr ⟨card,⟨A,size,(dominating_iff Z hw A).mp good⟩,?_⟩
  intro μ lt X cap witness
  obtain ⟨fn,hit⟩ := (dominating_iff Z hw X).mpr witness
  obtain_dep ⟨f,hf,escape⟩ := low μ lt X cap fn
  obtain_dep ⟨g,hg,le⟩ := hit f hf
  exact escape g hg le

theoremₛ read_split (num : SplitAt_d pairs w k) : SplitLeast_d pairs w k := by
  obtain_dep ⟨card,⟨A,size,good⟩,low⟩ := num
  exact (read_least pairs w k).2.2.mpr ⟨card,⟨A,size,(Iteration.splitting_iff Z hw A).mp good⟩,
    fun μ lt X cap witness => low μ lt X cap ((Iteration.splitting_iff Z hw X).mpr witness)⟩

omit hw in
theoremₛ read_first (one : FirstUncountable_d pairs w k) : M.IsHartogsNumber pairs k w := by
  refine ⟨one.1.1,fun a ao => ⟨one.2.2 a,?_⟩⟩
  rintro ⟨i,hi⟩
  rcases KP.ordinal_trichotomy_l kp one.1.1 ao with eq | lt | gt
  · subst a
    exact (one.2.1 ⟨i,hi⟩).elim
  · obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs (ao.transitive.memberSubset lt)
    exact (one.2.1 (ZF.exists_compositionInjection zf pairs hj hi)).elim
  exact gt

theoremₛ ph_of_split (power : M.IsPowerSetOf P w) (one : FirstUncountable_d pairs w k)
    (num : SplitAt_d pairs w k) : PAt_d pairs w k ∧ HAt_d pairs w k :=
  ph_of_small_s Z hw power (read_first Z one) (read_split Z hw num)

/-- The other low side does not need a splitting witness. -/
theoremₛ ph_of_bound (power : M.IsPowerSetOf P w) (one : FirstUncountable_d pairs w k)
    (num : BoundAt_d pairs w k) : PAt_d pairs w k ∧ HAt_d pairs w k := by
  obtainₛ N, space := ⟪w ⟶ w⟫ using pairs
  obtain_dep ⟨p,h,_,_,pn,hn,_⟩ := existence Z hw power
  have eq {a} (ac : M.IsCardinal pairs a) (aw : M.mem w a) (le : a = k ∨ M.mem a k) : a = k := by
    rcases le with eq | lt
    · exact eq
    have card := ZF.omega_cardinal_l pairs zf hw
    rcases ac.eq_or_mem_of_cardinalLessOrEqual zf pairs card (one.2.2 a lt) with e | small
    · exact (KP.mem_irrefl_d kp w (e ▸ aw)).elim
    exact (KP.mem_irrefl_d kp w (card.1.transitive a small w aw)).elim
  have eh := eq hn.1 (h_large Z hw power hn) (h_le_b Z hw power space hn (read_bound Z hw num))
  subst h
  have ep := eq pn.1 (p_large Z hw power pn) (p_le_h Z hw power pn hn)
  subst p
  exact ⟨pn,hn⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
