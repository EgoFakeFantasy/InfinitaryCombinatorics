import LocalizationRoom

/-! Internal filling of the new interval of a localization stem. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Stem
variable {ω n F G H : M.Domain}

variable {i a s m : M.Domain}

set_predicate Values_d / values_m (H i a) in M :=
  ⟪∀ x, x ∈ a ↔ ∃ f ∈ H, entry_sat_l(i,x,f)⟫

theoremₛ values_exist (i : M.Domain)
    (good : ∀ f, M.mem f H → M.IsSetFunctionFromTo pairs f ω ω) :
    ∃ a, Values_d (M := M) H i a := by
  obtainₛ a, read := ⟪x ∈ ω | ∃ f ∈ H, entry_sat_l(i,x,f)⟫
  refine ⟨a,fun x => (read x).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain_dep ⟨f,hf,fx⟩ := h
  exact (good f hf).output_mem_of_pairMember fx

theoremₛ values_bound (hw : M.IsOmega ω) (hi : M.mem i ω)
    (good : ∀ f, M.mem f H → M.IsSetFunctionFromTo pairs f ω ω)
    (size : M.CardinalLessOrEqual pairs H i) (val : Values_d (M := M) H i a) :
    M.CardinalLessOrEqual pairs a i := by
  obtainₛ g, fn, read := ⟪f ∈ H ↦ x ∈ a | entry_sat_l(i,x,f)⟫ using pairs
  case total => exact fun f hf => ((good f hf).2.1 i).mp hi
  case unique => exact fun f hf => (good f hf).1.2 i
  case bound => exact fun f x hf fx => (val x).mpr ⟨f,hf,fx⟩
  refine ZF.ordinal_image_bound_l pairs zf ((hw.isOrdinal kp).mem hi) size fn ?_
  intro x hx
  obtain_dep ⟨f,hf,fx⟩ := (val x).mp hx
  exact ⟨f,hf,(read f x).mpr ⟨hf,fx⟩⟩

theoremₛ fill (hw : M.IsOmega ω) (hn : M.mem n ω) (hm : M.mem m ω)
    (nm : M.MemberSubset n m) (old : Slalom_d pairs ω s n)
    (good : ∀ f, M.mem f H → M.IsSetFunctionFromTo pairs f ω ω)
    (size : M.CardinalLessOrEqual pairs H n) :
    ∃ t, Slalom_d pairs ω t m ∧ M.MemberSubset s t ∧
      ∀ p, M.mem p t → M.mem p s ∨ ∀ f, M.mem f H → Catch_d M ω p f := by
  obtain_dep ⟨Y,py,fn,width⟩ := old
  have ord := hw.isOrdinal kp
  have sub := ord.transitive.memberSubset hm
  obtainₛ t, tf, read := ⟪i ∈ m ↦ a ∈ Y |
    entry_sat_l(i,a,s) ∨ (i ∉ n ∧ values_sat_l(H,i,a))⟫ using pairs
  case total =>
    intro i hi
    by_cases h : M.mem i n
    · obtain_dep ⟨x,hx⟩ := (fn.2.1 i).mp h
      exact ⟨x,Or.inl hx⟩
    obtain_dep ⟨x,hx⟩ := values_exist Z i good
    exact ⟨x,Or.inr ⟨h,hx⟩⟩
  case unique =>
    rintro i _ a b (x | ⟨u,x⟩) (y | ⟨v,y⟩)
    · exact fn.1.2 i a b x y
    · exact (v (fn.input_mem_of_pairMember x)).elim
    · exact (u (fn.input_mem_of_pairMember y)).elim
    exact Z.1.eq_of_same_members a b (fun j => (x j).trans (y j).symm)
  case bound =>
    rintro i a _ (h | ⟨_,v⟩)
    · exact fn.output_mem_of_pairMember h
    apply (py a).mpr
    intro x hx
    obtain_dep ⟨f,hf,fx⟩ := (v x).mp hx
    exact (good f hf).output_mem_of_pairMember fx
  refine ⟨t,⟨Y,py,tf,?_⟩,?_,?_⟩
  · intro i a e
    obtain ⟨hi,h⟩ := (read i a).mp e
    rcases h with entry | ⟨out,v⟩
    · exact width i a entry
    have iw := sub i hi
    have ni : M.MemberSubset n i := by
      rcases KP.ordinal_trichotomy_l kp (ord.mem hn) (ord.mem iw) with eq | lt | gt
      · subst i
        exact fun _ h => h
      · exact (ord.mem iw).transitive.memberSubset lt
      exact (out gt).elim
    obtain_dep ⟨j,hj⟩ := size
    obtain_dep ⟨k,hk⟩ := ZF.exists_inclusionInjection zf pairs ni
    exact values_bound Z hw iw good (ZF.exists_compositionInjection zf pairs hj hk) v
  · intro p hp
    obtain_dep ⟨i,a,pa⟩ := fn.1.1 p hp
    have e : Entry_d M i a s := ⟨p,pa,hp⟩
    obtain_dep ⟨q,qa,hq⟩ := (read i a).mpr ⟨nm i (fn.input_mem_of_pairMember e),Or.inl e⟩
    exact kpair_unique_l M Z.1 qa pa ▸ hq
  intro p hp
  obtain_dep ⟨i,a,pa⟩ := tf.1.1 p hp
  rcases ((read i a).mp ⟨p,pa,hp⟩).2 with ⟨q,qa,hq⟩ | ⟨_,v⟩
  · exact Or.inl (kpair_unique_l M Z.1 qa pa ▸ hq)
  right
  intro f hf j _ x y px fy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa px
  exact (v y).mpr ⟨f,hf,fy⟩

end Stem
end InfinitaryCombinatorics.CountableSupport
