import LocalLiminf
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! A continuum lower bound for localization at any non-divergent width. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open YesMetaZFC.SetTheory.Combinatorics
variable {w h k A J E L i j f g s B X Y v R P N m t F H c a b D : M.Domain}

/-- A family of internally countable pieces covering an image
of the power set of ω needs at least continuum many members.
The ordinal bound b need not itself be a cardinal. -/
theoremₛ no_small_cover (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (cont : M.IsCardinalOf pairs c P) (lt : M.mem b c)
    (size : M.CardinalLessOrEqual pairs A b) (covered : M.IsUnionOf F A)
    (small : ∀ X, M.mem X A → M.CardinalLessOrEqual pairs X w)
    (big : M.CardinalLessOrEqual pairs P F) : False := by
  obtain_dep ⟨α,ac⟩ := ZFC.cardinal_rep_l pairs Z A
  obtain_dep ⟨e,he⟩ := ac.2.symm zf pairs
  obtain_dep ⟨u,hu⟩ := big
  have gt : M.mem w α := by
    suffices ¬ M.MemberSubset α w by
      rcases KP.ordinal_trichotomy_l kp ac.1.1 (hw.isOrdinal kp) with eq | lt' | gt
      · subst α
        exact (this (fun _ h => h)).elim
      · exact (this ((hw.isOrdinal kp).transitive.memberSubset lt')).elim
      exact gt
    intro sub
    obtain_dep ⟨a,ha⟩ := ZF.exists_inclusionInjection zf pairs sub
    obtain_dep ⟨g,hg⟩ := ZFC.countable_union_l pairs Z hw
      (ZF.exists_compositionInjection zf pairs he.1 ha) covered small
    have cant := ZF.cardinalLess_powerSet zf pairs power
    exact cant.2 (ZF.equinumerous_of_cardinalLessOrEqual zf pairs cant.1
      (ZF.exists_compositionInjection zf pairs hu hg))
  obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs (ac.1.1.transitive.memberSubset gt)
  obtain_dep ⟨z,hz⟩ := ZFC.infinite_union_l pairs Z hw ⟨ac.1,⟨j,hj⟩⟩ ⟨e,he.1⟩ covered (by
    intro X hx
    obtain_dep ⟨f,hf⟩ := small X hx
    exact ZF.exists_compositionInjection zf pairs hf hj)
  obtain_dep ⟨l,hl⟩ := cont.2
  obtain_dep ⟨d,hd⟩ := ac.2
  obtain_dep ⟨t,ht⟩ := size
  obtain_dep ⟨_,cp⟩ := ZF.exists_compositionInjection zf pairs hl.1 hu
  obtain_dep ⟨_,cf⟩ := ZF.exists_compositionInjection zf pairs cp hz
  obtain_dep ⟨_,ca⟩ := ZF.exists_compositionInjection zf pairs cf hd.1
  exact ZF.cardinal_not_le_member_l pairs zf cont.1 lt (ZF.exists_compositionInjection zf pairs ca ht)

section
variable (M : Structure.{u})
private set_predicate Held_d / held_m (w f s) in M :=
  ⟪∃ t ∈ w, ∀ i ∈ w, i ∉ t → ∀ x ∈ w, entry_sat_l(i,x,f) → entry_sat_l(i,x,s)⟫

private set_predicate HeldPart_d / heldPart_m (w F s B) in M :=
  ⟪∀ f, f ∈ B ↔ f ∈ F ∧ Held_d(w,f,s)⟫
end

/-- The traces on the eventually different family form a cover
by sets of size at most m. The contradiction uses all functions
in the family, not a countable list of them. -/
theoremₛ narrow_escape (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (cont : M.IsCardinalOf pairs c P) (lt : M.mem b c)
    (hm : M.mem m w) (thin : Narrow M w h m) (size : M.CardinalLessOrEqual pairs A b)
    (family : ∀ s, M.mem s A → Bounded pairs w h s) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ ∀ s, M.mem s A → ¬ Captures M w f s := by
  obtain_dep ⟨F,ed,big⟩ := difference_family Z hw power
  let ρ := ((Definable.nilEnv w).push w).push F
  let φ : BinarySchema 2 := {
    code := closedₛ heldPart_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel s B : φ.denote ρ s B ↔ HeldPart_d M w F s B :=
    readₛ heldPart_sat_l M Z.1 ((ρ.push s).push B)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,U,fn,law⟩ := ZFC.collect_choice_l pairs Z φ ρ A (by
    intro s _
    obtainₛ B, test := ⟪f ∈ F | Held_d(w,f,s)⟫
    exact ⟨B,(rel s B).mpr test⟩)
  obtainₛ G, ran := ⟪ranₛ(U)⟫
  have cap := small_range Z (cont.1.1.mem lt) size fn.1 fn.2.1 ran
  have read s B (sb : Entry_d M s B U) := (rel s B).mp (law s B sb)
  apply Classical.byContradiction
  intro no
  refine no_small_cover Z hw power cont lt cap ?_ ?_ big
  · intro f
    constructor
    · intro hf
      have hit : ∃ s, M.mem s A ∧ Captures M w f s := Classical.byContradiction fun miss =>
        no ⟨f,ed.1 f hf,fun s hs catches => miss ⟨s,hs,catches⟩⟩
      obtain_dep ⟨s,hs,caught⟩ := hit
      obtain_dep ⟨B,_,sb⟩ := fn.2.2 s hs
      exact ⟨B,(ran B).mpr ⟨s,sb⟩,(read s B sb f).mpr ⟨hf,caught⟩⟩
    rintro ⟨B,hb,fb⟩
    obtain_dep ⟨s,sb⟩ := (ran B).mp hb
    exact ((read s B sb f).mp fb).1
  intro B hb
  obtain_dep ⟨s,sb⟩ := (ran B).mp hb
  have sub : M.MemberSubset B F := fun f hf => ((read s B sb f).mp hf).1
  have bound := narrow_captured Z hw hm thin (family s (fn.input_mem_of_pairMember sb)) (F := B)
    ⟨fun f hf => ed.1 f (sub f hf),fun f g hf hg => ed.2 f g (sub f hf) (sub g hg)⟩
    (fun f hf => ((read s B sb f).mp hf).2)
  exact ZF.finite_countable_l pairs zf hw ⟨m,hm,bound⟩

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
