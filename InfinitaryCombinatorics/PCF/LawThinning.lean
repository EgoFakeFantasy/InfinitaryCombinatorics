import InfinitaryCombinatorics.PCF.BoundaryClub

/-!
# Thinning a set of site laws by actual cofinalities

A nonempty class of ultrafilters admits a further, nonempty
principal restriction on which one prescribed product has a fixed
true cofinality. Iterating over a countable list does not use any
countability of the list of possible cofinalities of a product.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {P : Ideal I → Prop} {S : Set I} {a : I → Cardinal.{u}}
  {K : Ideal I} {τ : Cardinal.{u}}

/-- True cofinality on a proper ideal from agreement of all of its
ultrafilter extensions. The original ideal is kept. -/
theorem tcf_of_all_extensions (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hk : K.IsProper)
    (hu : ∀ U : Ideal I, U.IsUltrafilterDual → K.Le U →
      HasTrueCofinality (frame a U) (length τ)) :
    HasTrueCofinality (frame a K) (length τ) := by
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  apply ((hB.generates τ).tcf_of_eventually hr hp hk _ _).2
  · intro A ha
    by_contra hn
    obtain ⟨V,hv,hl,he⟩ := (SetIdeal.positive_iff_ultra K {i | A i}).mp hn
    exact (lt_irrefl τ) ((cofBelow_iff a (hu V hv hl) τ).mp
      (ha V hv fun hs => (hv.small_iff_not_eventually _).mp hs he))
  by_contra hn
  obtain ⟨V,hv,hl,he⟩ := (SetIdeal.positive_iff_ultra K (B τ)ᶜ).mp hn
  exact ultra_generator hr hp (hB.generates _) hv (hu V hv hl)
    (V.subset_small he fun _ hb hh => hh hb)

/-- `S` survives if at least one of the allowed laws concentrates on it. -/
def LawPositive (P : Ideal I → Prop) (S : Set I) : Prop :=
  ∃ U : Ideal I, U.IsUltrafilterDual ∧ P U ∧ U.Eventually S

theorem LawPositive.refine_tcf (h : LawPositive P S)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ (T : Set I) (ν : Cardinal.{u}), T ⊆ S ∧ LawPositive P T ∧
      ∀ U : Ideal I, U.IsUltrafilterDual → P U → U.Eventually T →
        HasTrueCofinality (frame a U) (length ν) := by
  let A := {ν | ∃ U : Ideal I, U.IsUltrafilterDual ∧ P U ∧ U.Eventually S ∧
    HasTrueCofinality (frame a U) (length ν)}
  have hn : A.Nonempty := by
    obtain ⟨U,hu,hh,hs⟩ := h
    obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr hu
    exact ⟨ν,U,hu,hh,hs,ht⟩
  obtain ⟨ν,⟨U,hu,hP,hs,ht⟩,hmin⟩ := wellFounded_lt.has_min A hn
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  have hg := (hu.small_or_compl_small _).resolve_left
    (ultra_generator hr hp (hB.generates _) hu ht)
  refine ⟨S ∩ B ν,ν,inter_subset_left,⟨U,hu,hP,U.eventually_and hs hg⟩,?_⟩
  intro V hv hv' he
  obtain ⟨ρ,_,hr'⟩ := ultra_tcf_indexed hr hv
  have hl : ν ≤ ρ := le_of_not_gt (hmin ρ
    ⟨V,hv,hv',V.eventually_mono he fun _ hi => hi.1,hr'⟩)
  have hb : ρ ≤ ν := hB.tcf_le_of_mem hv hr' (V.eventually_mono he fun _ hi => hi.2)
  exact (le_antisymm hb hl) ▸ hr'

theorem LawPositive.refine_sequence (h : LawPositive P S)
    {a : ℕ → I → Cardinal.{u}}
    (hr : ∀ n i, (a n i).IsRegular) (hp : ∀ n i, #I < a n i) :
    ∃ (T : ℕ → Set I) (b : ℕ → Cardinal.{u}), Antitone T ∧
      (∀ n, T n ⊆ S ∧ LawPositive P (T n)) ∧
      ∀ n, ∀ U : Ideal I, U.IsUltrafilterDual → P U → U.Eventually (T n) →
        HasTrueCofinality (frame (a n) U) (length (b n)) := by
  classical
  let Z := {Y : Set I // LawPositive P Y}
  have hq (n) (z : Z) : ∃ (w : Z) (ν : Cardinal.{u}), w.val ⊆ z.val ∧
      ∀ U : Ideal I, U.IsUltrafilterDual → P U → U.Eventually w.val →
        HasTrueCofinality (frame (a n) U) (length ν) := by
    obtain ⟨T,ν,ht,hT,hw⟩ := z.property.refine_tcf (hr n) (hp n)
    exact ⟨⟨T,hT⟩,ν,ht,hw⟩
  choose step c hle hw using hq
  let D : ℕ → Z := Nat.rec ⟨S,h⟩ step
  have ha : Antitone fun n => (D n).val :=
    antitone_nat_of_succ_le (fun n => hle n (D n))
  exact ⟨fun n => (D (n+1)).val,fun n => c n (D n),
    fun _ _ h' => ha (Nat.succ_le_succ h'),
    fun n => ⟨ha (Nat.zero_le (n+1)),(D (n+1)).property⟩,
    fun n => hw n (D n)⟩

end InfinitaryCombinatorics.PCF
