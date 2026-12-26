import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PowerGrades

/-! # Comparison below a bounded row deadline

The copy can end exactly at the cut. If the deadline were reached, its
surjection would put ξ in the copy. Its image can be neither below nor
above β, and equality contradicts regularity in the original level.
坍塌层可以恰好止于截点。若已达到截止层，满射就迫使 ξ 成为层的元素。
其像只能是 β，从而与原层的正则性冲突。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


structure PowerCopy (k : M.Models KP) (X A β U N b j ξ : M.Domain) : Prop where
  ordinal : M.IsOrdinal b
  level : Ja_value_d A b N
  map : Ra_delta_map_d k N X j
  onto : M.IsSetBijectionFromTo (kp_pair_l k) j N U
  member : ∀ ⦃v y x z⦄, Rd_entry_d v y j → Rd_entry_d x z j → (M.mem v x ↔ M.mem y z)
  fixed : ∀ x, M.mem x ξ → Rd_entry_d x x j
  segment : ∀ x, M.mem x ξ ↔ M.mem x β ∧ M.mem x U
  anchor : M.mem β X → M.mem β U


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable {ν' η θ σ γ α τ ρ : M.Domain}
variable (site : PowerSite k w χ β s i A X)
include C site

variable (col : PowerCopy k X A β U N b j ξ)
include col

omit site in
theoremₛ PowerCopy.cut : ∀ ⦃x y⦄, Rd_entry_d x y j → (M.mem x ξ ↔ M.mem y β) := by
  intro x y xy
  have yu := col.onto.1.1.output_mem_of_pairMember xy
  constructor
  · intro xx
    exact col.onto.1.1.1.2 x x y (col.fixed x xx) xy ▸ ((col.segment x).mp xx).1
  intro yb
  have yy := (col.segment y).mpr ⟨yb,yu⟩
  exact col.onto.1.2 y x y (col.fixed y yy) xy ▸ yy

theoremₛ PowerCopy.below (ox : M.IsOrdinal ξ) (cx : M.mem χ ξ)
    (ot : M.IsOrdinal t) (lt : Ja_value_d A t T)
    (ft : M.mem f T) (fn : M.IsSetFunctionFromTo I f χ ξ)
    (onto : M.IsSetSurjectiveOnto I f χ ξ) : M.mem b t := by
  apply Classical.byContradiction
  intro no
  have tb : M.MemberSubset t b := by
    rcases KP.ordinal_trichotomy_l k ot col.ordinal with rfl | h | h
    · exact fun _ e => e
    · exact col.ordinal.transitive _ h
    exact (no h).elim
  haveₛ⟨D,dt,ran⟩ := (ja_value_closed_l K₀ ot lt).1.exists_l k .range ft ft ft
  have eq : D = ξ := by
    apply Z.1.eq_of_same_members
    intro y
    exact (ran y).trans ⟨fun ⟨_,h⟩ => fn.output_mem_of_pairMember h,
      fun h => (onto _ h).imp fun _ a => a.2⟩
  subst D
  have xn := ja_value_mono_l K₀ tb lt col.level _ dt
  haveₛ⟨y,yx,xy⟩ := col.map.inject.1.2.2 ξ xn
  have oy : M.IsOrdinal y := by
    transferₛ from ox via col.map.delta using [xy,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  rcases KP.ordinal_trichotomy_l k oy site.regular.1.1 with rfl | yb | by'
  · exact no (collapse_below Z col.ordinal col.level col.map site.regular site.cb
      (col.fixed _ cx) xy ot lt ft fn onto)
  · exact KP.mem_irrefl_d k ξ ((col.cut C xy).mpr yb)
  haveₛ⟨z,_,zb⟩ := col.onto.2 β (col.anchor (site.trans C _ yx _ by'))
  exact KP.mem_irrefl_d k β ((col.cut C zb).mp ((col.member zb xy).mpr by'))

end InfinitaryCombinatorics.DoddJensen.Guessing
