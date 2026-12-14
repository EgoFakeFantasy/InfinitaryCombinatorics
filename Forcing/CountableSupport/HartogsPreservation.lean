import PrefixChain

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω κ γ D V b : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- For a κ⁺-cc order the successor ordinal is still the Hartogs number
of the old κ, even before showing that κ itself is preserved. -/
theorem preserve_successor (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal pairs ω κ)
    (succ : M.IsHartogsNumber pairs γ κ)
    (O : Cond_order_d M D V D) (cc : Ccc_d M pairs κ D V D)
    (gen : Generic_d M D V D U) (hb : U b)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e) :
    (later).IsHartogsNumber (pairing ez) (e γ) (e κ) := by
  have ze := ZFC.models_zf_l ez
  have ke := ZF.modelsKP ze
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs κ κ
  obtain_dep ⟨id, bij⟩ := ZF.exists_identityBijection zf pairs κ
  have refl : M.CardinalLessOrEqual pairs κ κ := ⟨id, bij.1⟩
  have no : ¬ (later).CardinalLessOrEqual (pairing ez) (e γ) (e κ) := by
    rintro ⟨f, hf⟩
    obtain_dep ⟨g, hg⟩ := ccc_injection_bound_l O Z gen cc hb refl refl prod e inj full chk hf
    obtain_dep ⟨l, hl⟩ := ZF.infinite_product_l pairs zf hw inf refl refl prod
    exact KP.mem_irrefl_d kp γ ((succ.2 γ succ.1).mpr (ZF.exists_compositionInjection zf pairs hg hl))
  have ord := image_ordinal_l e inj full Z.1 (internal_foundation_l O zf gen) succ.1
  refine ⟨ord, ?_⟩
  intro a ha
  constructor
  · intro lt
    obtain ⟨α, hα, rfl⟩ := (full γ a).mp lt
    obtain_dep ⟨f, hf⟩ := (succ.2 α (succ.1.mem hα)).mp hα
    exact ⟨e f, image_injection_l e inj full hf⟩
  · intro size
    rcases ha.trichotomy ze.1 ord (KP.difference_exists_d ke)
        (KP.intersection_exists_d ke a (e γ)) with eq | lt | gt
    · exact (no ((ze.1.eq_of_same_members a (e γ) eq) ▸ size)).elim
    · exact lt
    · obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection ze (pairing ez) (ha.transitive.memberSubset gt)
      obtain_dep ⟨g, hg⟩ := size
      exact (no (ZF.exists_compositionInjection ze (pairing ez) hf hg)).elim

/-- Both successor cardinals are recognized in the same internal
extension. Properness preserves the first, the chain condition preserves
the second, and the upstream successor regularity theorem gives cf. -/
theorem preserve_two (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (two : M.IsHartogsNumber pairs γ κ)
    (O : Cond_order_d M D V D) (pr : Proper_d pairs ω D V D) (cc : Ccc_d M pairs κ D V D)
    (gen : Generic_d M D V D U) (hb : U b)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (nat : (later).IsOmega (e ω)) :
    (later).IsHartogsNumber (pairing ez) (e κ) (e ω) ∧
    (later).IsHartogsNumber (pairing ez) (e γ) (e κ) ∧
    (later).IsRegularCardinal (pairing ez) (e γ) := by
  obtain_dep ⟨id, bij⟩ := ZF.exists_identityBijection zf pairs ω
  have lt := (one.2 ω (hw.isOrdinal kp)).mpr ⟨id, bij.1⟩
  have inf : M.IsInfiniteCardinal pairs ω κ :=
    ⟨one.isCardinal zf pairs, ZF.exists_inclusionInjection zf pairs (one.1.transitive.memberSubset lt)⟩
  have he := proper_omega_one_l O Z gen hw pr hb e inj full chk one
  have ht := preserve_successor Z hw inf two O cc gen hb ez e chk full inj
  have ze := ZFC.models_zf_l ez
  exact ⟨he, ht, ZFC.hartogs_regular_l (pairing ez) ez nat
    ⟨he.isCardinal ze (pairing ez), ZF.exists_inclusionInjection ze (pairing ez)
      (he.1.transitive.memberSubset ((image_member_l e inj full).mpr lt))⟩ ht⟩

end InfinitaryCombinatorics.CountableSupport
