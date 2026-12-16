import InfinitaryCombinatorics.PCF.LowReaderFloor

/-!
# True cofinality reflected from extensions for almost progressive products
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X I : Type u} {D : Ideal X} {Z : X → ℕ}
  {τ : Cardinal.{u}} {a : X → Cardinal.{u}}

/-- Reflection only needs progressivity on a large set. The conclusion is
about the original factors, not a modification on exceptional sites. -/
theorem tcf_iff_on_extensions (hr : ∀ x, (a x).IsRegular)
    (hp : D.Eventually fun x => #X < a x) (hd : D.IsProper) :
    HasTrueCofinality (frame a D) (length τ) ↔
      ∀ V : Ideal X, V.IsUltrafilterDual → D.Le V →
        HasTrueCofinality (frame a V) (length τ) := by
  classical
  constructor
  · intro h V hv hle
    have hr' := true_length_regular hr hd h
    obtain ⟨s,hs,hco⟩ := (tcf_iff_strict_sequence hr hd hr').mp h
    apply (tcf_iff_strict_sequence hr hv.1 hr').mpr
    refine ⟨s,fun _ _ h' => hle _ (hs h'),fun f => ?_⟩
    obtain ⟨i,hi⟩ := hco f
    exact ⟨i,hle _ hi⟩
  intro h
  obtain ⟨x,hx⟩ : ∃ x, #X < a x := by
    by_contra! hh
    exact hd.not_eventually_false (D.eventually_mono hp fun x h' => h'.not_ge (hh x))
  let b (y : X) := if #X < a y then a y else a x
  have hb (y) : (b y).IsRegular := by
    dsimp [b]
    split
    · exact hr y
    exact hr x
  have hpb (y) : #X < b y := by
    dsimp [b]
    split
    · assumption
    exact hx
  have he : D.Eventually fun y => b y = a y :=
    D.eventually_mono hp fun _ hy => if_pos hy
  have ht : HasTrueCofinality (frame b D) (length τ) := by
    apply tcf_of_all_extensions hb hpb hd
    intro V hv hle
    have t := h V hv hle
    exact tcf_of_eventual_eq hr hb hv.1 (true_length_regular hr hv.1 t)
      (hle _ (D.eventually_mono he fun _ h' => h'.symm)) t
  exact tcf_of_eventual_eq hb hr hd (true_length_regular hb hd ht) he ht

end InfinitaryCombinatorics.PCF
