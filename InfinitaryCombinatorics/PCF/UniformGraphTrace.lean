import InfinitaryCombinatorics.PCF.GeneratorLaw
import InfinitaryCombinatorics.PCF.FullGraphSpectrum
import InfinitaryCombinatorics.PCF.StationaryIdeal

/-!
# Reading full stable traces with uniform ultrafilters

Stability is a condition on all full-sized thinnings. It suffices for
the *same* uniform ultrafilter to read the stable label of every map
in a finite packet, even when the images have different sizes.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I J A : Type u} {κ τ : Cardinal.{u}} {W : Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : I → A}
  {T : Set I}

theorem full_size_ultra (hk : ℵ₀ ≤ κ) (ht : κ ≤ #T) :
    ∃ U : Ideal I, U.IsUltrafilterDual ∧ U.Eventually T ∧
      ∀ S : Set I, U.Eventually S → κ ≤ #S := by
  classical
  have hp := aleph0_pos.trans_le hk
  let J : Ideal I := {
    Small := fun P => #{i ∈ T | P i} < κ
    empty_small := by simpa using hp
    subset_small := fun {P Q} h he =>
      (mk_le_mk_of_subset (show {i ∈ T | Q i} ⊆ {i ∈ T | P i} from
        fun i h' => ⟨h'.1,he i h'.2⟩)).trans_lt h
    union_small := by
      intro P Q hP hQ
      have hs : {i ∈ T | P i ∨ Q i} ⊆ {i ∈ T | P i} ∪ {i ∈ T | Q i} := by
        rintro i ⟨hi,h|h⟩
        · exact Or.inl ⟨hi,h⟩
        · exact Or.inr ⟨hi,h⟩
      exact (mk_le_mk_of_subset hs).trans_lt
        ((mk_union_le _ _).trans_lt (add_lt_of_lt hk hP hQ)) }
  have hj : J.IsProper := by
    change ¬ #{i ∈ T | True} < κ
    simpa using ht.not_gt
  obtain ⟨U,hU,he⟩ := exists_ultrafilterDual_ideal_extending J hj
  refine ⟨U,hU,he _ ?_,fun S hS => le_of_not_gt fun h => ?_⟩
  · change #{i ∈ T | i ∉ T} < κ
    simpa using hp
  exact hU.not_small_and_compl_small _ ⟨he S ((mk_le_mk_of_subset
    (show {i ∈ T | i ∈ S} ⊆ S from fun _ hi => hi.2)).trans_lt h),hS⟩

theorem FullStableTrace.read_uniform (h : FullStableTrace a d κ T τ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i) (hB : JechSystem a B)
    (hw : W.IsUltrafilterDual) (he : W.Eventually T)
    (hm : ∀ S : Set I, W.Eventually S → κ ≤ #S) :
    HasTrueCofinality (frame a (W.pushforward d)) (length τ) := by
  have hu := hw.pushforward d
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr hu
  have hn : W.Eventually (d ⁻¹' B ν) := (hu.small_or_compl_small _).resolve_left
    (ultra_generator hr hp (hB.generates _) hu ht)
  have hlo : τ ≤ ν := by
    have ha := h.2 (T ∩ d ⁻¹' B ν) inter_subset_left (hm _ (W.eventually_and he hn))
    have hs : d '' (T ∩ d ⁻¹' B ν) ⊆ B ν := by
      rintro _ ⟨i,hi,rfl⟩
      exact hi.2
    exact Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp (hB.generates ν).small _
      (ha.mono hs))
  have hup : ν ≤ τ := by
    apply hB.tcf_le_of_mem hu ht
    apply (hu.small_or_compl_small _).resolve_left
    intro hs
    have hq : W.Eventually fun i => d i ∉ B τ :=
      W.subset_small hs (fun _ hi => not_not.mp hi)
    obtain ⟨V,hV,hpos,hc⟩ := h.2 {i ∈ T | d i ∉ B τ} (fun _ hi => hi.1)
      (hm _ (W.eventually_and he hq))
    apply ultra_generator hr hp (hB.generates τ) hV hc
    apply V.subset_small ((hV.small_or_compl_small _).resolve_left hpos)
    rintro _ hb ⟨i,hi,rfl⟩
    exact hi.2 hb
  exact le_antisymm hup hlo ▸ ht

theorem finite_full_traces (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (hk : 0 < κ) (ht : κ ≤ #T) (r : J → I → A) (F : Finset J) :
    ∃ S ⊆ T, κ ≤ #S ∧ ∀ j ∈ F, ∃ ν, FullStableTrace a (r j) κ S ν := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨T,Subset.rfl,ht,by simp⟩
  | @insert j F _ ih =>
    obtain ⟨S,hs,hkS,hS⟩ := ih
    obtain ⟨R,hR,ν,hν⟩ := full_stable_trace hr hp (r j) hk hkS
    refine ⟨R,hR.trans hs,hν.1,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨ν,hν⟩
    obtain ⟨ρ,hρ⟩ := hS i hi
    exact ⟨ρ,hν.1,fun Z hz => hρ.2 Z (hz.trans hR)⟩

end InfinitaryCombinatorics.PCF
