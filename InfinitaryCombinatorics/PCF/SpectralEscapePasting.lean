import InfinitaryCombinatorics.PCF.SpectralPasting
import InfinitaryCombinatorics.PCF.SpectralPairIdeal
import InfinitaryCombinatorics.PCF.NormalSpectrum
import InfinitaryCombinatorics.PCF.GammaContinuity

/-!
# Pasting full systems with finitely many escaping cofinalities

The pieces are the fibres of an arbitrary function. An escape is witnessed
by a single ultrafilter which omits every fibre. The hypothesis concerns
only this spectrum, not the cardinality of the entire spectrum or of the
index set of pieces.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v

variable {I : Type u} {J : Type v} {a : I → Cardinal.{u}} {ν : Cardinal.{u}}

/-- A true cofinality witnessed by one ultrafilter omitting every piece. -/
def EscapingPossible (a : I → Cardinal.{u}) (P : J → Set I) (ν : Cardinal.{u}) : Prop :=
  ∃ U : Ideal I, U.IsUltrafilterDual ∧ (∀ j, U.Small (· ∈ (P j))) ∧
    HasTrueCofinality (frame a U) (length ν)

/-- If the same label is possible outside each finite union of pieces,
there is one witness omitting all pieces. The label is held fixed by
localizing its threshold ideal to one of its generators. -/
theorem escapingPossible_iff_outside_finite (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (P : J → Set I) :
    EscapingPossible a P ν ↔
      ∀ F : Finset J, OnSupport a {i | ¬ finitePredicateUnion (fun j i => i ∈ P j) F i} ν := by
  classical
  constructor
  · rintro ⟨U,hu,hP,ht⟩ F
    refine ⟨U,hu,fun hn => hu.not_small_and_compl_small (finitePredicateUnion (fun j i => i ∈ P j) F) ⟨?_,hn⟩,ht⟩
    exact (U.finset_small_iff F (fun j i => i ∈ P j)).mpr (fun j _ => hP j)
  intro h
  obtain ⟨U,hu,_,ht⟩ := h ∅
  obtain ⟨κ,hκ,htt⟩ := ultra_tcf_indexed hr hu
  obtain rfl := unique_tcf _ ht htt
  obtain ⟨G,hG⟩ := progressive_generator hr hp (show Possible a ν from ⟨hκ,U,hu,ht⟩)
  let K := (belowIdeal a ν).localize (· ∈ G)
  have proper (F : Finset J) : (K.extendBy (finitePredicateUnion (fun j i => i ∈ P j) F)).IsProper := by
    obtain ⟨V,hv,hnot,hc⟩ := h F
    have hg := (hv.small_or_compl_small (· ∈ G)).resolve_left (ultra_generator hr hp hG hv hc)
    have hl : Ideal.Le K V := localize_le (fun S hs => positive_threshold a hv hc le_rfl S hs) hg
    apply (K.extendBy_isProper_iff_not_eventually _).mpr
    exact fun he => hnot (hl _ he)
  obtain ⟨V,hv,hle,hP⟩ := exists_ultrafilterDual_ideal_extending_family K (fun j i => i ∈ P j) proper
  have ev : V.Eventually (· ∈ G) := hle _ ((belowIdeal a ν).subset_small
    (belowIdeal a ν).empty_small (fun _ hi => hi.1 hi.2))
  exact ⟨V,hv,hP,(hG.tcf_of_eventually hr hp hv.isProper
    (Ideal.le_trans ((belowIdeal a ν).le_localize (· ∈ G)) hle) ev).2⟩

private theorem finite_cover_of_not_escaping (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) {P : J → Set I} (he : ¬ EscapingPossible a P ν) :
    ∃ F : Finset J, ∀ U : Ideal I, U.IsUltrafilterDual →
      HasTrueCofinality (frame a U) (length ν) → ∃ j ∈ F, ¬ U.Small (· ∈ (P j)) := by
  classical
  rw [escapingPossible_iff_outside_finite hr hp P] at he
  push Not at he
  obtain ⟨F,hF⟩ := he
  refine ⟨F,fun U hu ht => ?_⟩
  by_contra! hn
  exact hF ⟨U,hu,fun hs => hu.not_small_and_compl_small _ ⟨
    (U.finset_small_iff F (fun j i => i ∈ P j)).mpr hn,hs⟩,ht⟩

/-- The local systems may have any amount of spectral overlap. If an
escaping cofinality is unique, the two products compared over an
escaping ultrafilter have exactly that cofinality whenever a selector
only uses local rows. -/
theorem HasSpectralSystem.of_unique_escape (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (p : I → J)
    (hs : ∀ j, HasSpectralSystem (fun i : {i // p i = j} => a i.val))
    (he : ∀ μ ν, EscapingPossible a (fun j => {i | p i = j}) μ →
      EscapingPossible a (fun j => {i | p i = j}) ν → μ = ν) :
    HasSpectralSystem a := by
  classical
  let P (j : J) : Set I := {i | p i = j}
  let X := {x // Possible a x}
  let b (x : X) := x.val
  let E (x : X) := EscapingPossible a P (b x)
  choose G hG using fun x : X => progressive_generator hr hp x.property
  choose C hc hloc hcross using fun j => HasSpectralSystem.extend_rows
    (S := P j) hr hp (hs j)
  let L (j : J) (x : X) : Set I :=
    if OnSupport a (P j) (b x) then C j (b x) ∩ P j else ∅
  have loc (j : J) (x : X) {i : I} (hi : i ∈ L j x) :
      i ∈ C j (b x) ∧ i ∈ P j ∧ OnSupport a (P j) (b x) := by
    by_cases h : OnSupport a (P j) (b x)
    · have hk : i ∈ C j (b x) ∩ P j := by simpa [L,h] using hi
      exact ⟨hk.1,hk.2,h⟩
    · simp [L,h] at hi
  have localTransfer (j : J) : SpectralTransfer a b (L j) := by
    apply SpectralExpansionBound.transfer _ hr hp (fun x => x.property)
    intro ρ hρ
    obtain ⟨T,hT⟩ := progressive_generator hr hp hρ
    exact ⟨T,hT,(belowIdeal a _).subset_small (hcross j _ (· ∈ T) hT.small)
      (by rintro i ⟨x,hx,hi⟩; exact ⟨b x,hx,(loc j x hi).1⟩)⟩
  let F (x : X) : Finset J :=
    if hx : E x then ∅ else (finite_cover_of_not_escaping hr hp hx).choose
  have covers (x : X) (hx : ¬ E x) (U : Ideal I) (hu : U.IsUltrafilterDual)
      (ht : HasTrueCofinality (frame a U) (length (b x))) :
      ∃ j ∈ F x, ¬ U.Small (· ∈ (P j)) := by
    simpa [F,hx] using (finite_cover_of_not_escaping hr hp hx).choose_spec U hu ht
  let B (x : X) : Set I := {i | ∃ j ∈ F x, i ∈ L j x}
  let D (x : X) : Set I := if E x then G x else ∅
  have row (x : X) (hx : ¬ E x) : Generates a (b x) (B x) := by
    apply generator_of_ultra (S := B x) hr hp ((belowIdeal a _).finset_small_iff (F x) (fun j i => i ∈ L j x) |>.mpr
      (fun j _ => (belowIdeal a _).subset_small (hc j _) (fun _ hi => (loc j x hi).1)))
    intro U hu ht
    obtain ⟨j,hj,hP⟩ := covers x hx U hu ht
    have hxj : OnSupport a (P j) (b x) := ⟨U,hu,hP,ht⟩
    have hGP : U.Eventually (· ∈ (G x ∩ P j : Set I)) := U.eventually_and
      ((hu.small_or_compl_small _).resolve_left (ultra_generator hr hp (hG x) hu ht))
      ((hu.small_or_compl_small _).resolve_left hP)
    have small := positive_threshold a hu ht le_rfl _
      (hloc j _ (· ∈ (G x)) (hG x).small)
    have hit : U.Eventually (· ∈ (L j x)) := U.subset_small (U.union_small hGP small) (by
      intro i hi
      by_cases hh : i ∈ G x ∩ P j
      · exact Or.inr ⟨hh,fun hiC => hi (by simpa [L,hxj] using
          (show i ∈ C j (b x) ∩ P j from ⟨hiC,hh.2⟩))⟩
      · exact Or.inl hh)
    exact fun hn => hu.not_small_and_compl_small _ ⟨hn,
      U.eventually_mono hit (fun _ hi => ⟨j,hj,hi⟩)⟩
  have trB : SpectralTransfer a b B := by
    intro U q η ρ hu ht hs' he'
    by_cases hh : ∃ j, ¬ U.Small (· ∈ (P j))
    · obtain ⟨j,hj⟩ := hh
      apply localTransfer j U q η ρ hu ht hs'
      have uj := (hu.small_or_compl_small _).resolve_left hj
      apply U.eventually_mono (U.eventually_and he' uj)
      rintro i ⟨⟨k,_,hk⟩,hj'⟩
      have eq : k = j := (loc k (q i) hk).2.1.symm.trans hj'
      exact eq ▸ hk
    push Not at hh
    suffices hg : EscapingPossible a P ρ from (he _ _ ⟨U,hu,hh,ht⟩ hg).le
    apply (escapingPossible_iff_outside_finite hr hp P).mpr
    intro s
    let T : Set I := {i | ¬ finitePredicateUnion (fun j i => i ∈ P j) s i}
    have hsT : U.Eventually (· ∈ T) := U.subset_small ((U.finset_small_iff s (fun j i => i ∈ P j)).mpr
      (fun j _ => hh j)) (fun _ h => not_not.mp h)
    have step (i : I) : ∃ V : Ideal I, V.IsUltrafilterDual ∧
        HasTrueCofinality (frame a V) (length (b (q i))) ∧
        (i ∈ B (q i) ∧ i ∈ T → ¬ V.Small (· ∈ T)) := by
      by_cases h : i ∈ B (q i) ∧ i ∈ T
      · obtain ⟨j,_,hj⟩ := h.1
        have hh' := loc j (q i) hj
        have hj' : j ∉ s := fun hj' => h.2 ⟨j,hj',hh'.2.1⟩
        obtain ⟨V,hv,hn,hc⟩ := hh'.2.2.mono (T := T) (by
          intro k hk
          rintro ⟨l,hl,hkl⟩
          exact hj' ((hk.symm.trans hkl) ▸ hl))
        exact ⟨V,hv,hc,fun _ => hn⟩
      · obtain ⟨_,V,hv,hc⟩ := (q i).property
        exact ⟨V,hv,hc,fun h' => (h h').elim⟩
    choose V hv hc hT using step
    refine ⟨U.fubini V,hu.fubini V hv,fun hn => ?_,fubini_tcf hr hp V hv hc hu hs'⟩
    exact hu.not_small_and_compl_small _ ⟨U.subset_small hn (fun i hi => hT i hi),
      U.eventually_and he' hsT⟩
  have trD : SpectralTransfer a b D := by
    apply SpectralExpansionBound.transfer _ hr hp (fun x => x.property)
    intro τ hτ
    obtain ⟨T,hT⟩ := progressive_generator hr hp hτ
    by_cases h : ∃ x, OnSupport a T (b x) ∧ E x
    · obtain ⟨x,hx,hex⟩ := h
      have le : b x ≤ τ := Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hT.small _ hx)
      refine ⟨T,hT,(belowIdeal a _).subset_small
        (below_mono a (Order.succ_le_succ le) _ (hG x).small) ?_⟩
      rintro i ⟨y,hy,hi⟩
      by_cases hey : E y
      · have eq : y = x := Subtype.ext (he _ _ hey hex)
        subst y
        simpa [D,hex] using hi
      · simp [D,hey] at hi
    refine ⟨T,hT,(belowIdeal a _).subset_small (belowIdeal a _).empty_small ?_⟩
    rintro i ⟨x,hx,hi⟩
    have hex : ¬ E x := fun e => h ⟨x,hx,e⟩
    simp [D,hex] at hi
  refine (spectralSystem_iff_transfer hr hp (fun x : X => x.property)
    (fun τ h => ⟨⟨τ,h⟩,rfl⟩)).mpr ⟨fun x => B x ∪ D x,fun x => ?_,trB.union trD⟩
  by_cases hx : E x
  · have hzero : B x = ∅ := by
      ext i
      simp [B,F,hx]
    simpa [D,hx,hzero] using hG x
  · simpa [D,hx] using row x hx


/-- Restricting the same partition preserves the original ultrafilter
witness under pushforward and records the new support. -/
theorem EscapingPossible.push_support (hr : ∀ i, (a i).IsRegular)
    (p : I → J) (S : Set I)
    (h : EscapingPossible (fun i : S => a i.val)
      (fun j => {i : S | p i.val = j}) ν) :
    EscapingPossible a (fun j => {i | p i = j}) ν ∧ OnSupport a S ν := by
  obtain ⟨U,hu,hP,ht⟩ := h
  obtain ⟨κ,hκ,htt⟩ := ultra_tcf_indexed (fun i : S => hr i.val) hu
  obtain rfl := unique_tcf _ ht htt
  let f := (Subtype.val : S → I)
  have fib (i : I) : #{j // f j = i} < a i := by
    haveI : Subsingleton {j // f j = i} :=
      ⟨fun x y => Subtype.ext (Subtype.ext (x.property.trans y.property.symm))⟩
    exact (mk_lt_aleph0_iff.mpr inferInstance).trans_le (hr i).aleph0_le
  have hc := tcf_pushforward_of_small_fibres f (fun _ => rfl) hr fib hu.isProper hκ ht
  exact ⟨⟨U.pushforward f,hu.pushforward f,hP,hc⟩,
    ⟨U.pushforward f,hu.pushforward f,
      fun h => hu.isProper (U.subset_small h (fun i _ => i.property)),hc⟩⟩

private theorem finite_escape_aux (n : ℕ) :
    ∀ {I : Type u} {a : I → Cardinal.{u}}, (∀ i, (a i).IsRegular) →
      (∀ i, #I < a i) → ∀ p : I → J,
      (∀ j, HasSpectralSystem (fun i : {i // p i = j} => a i.val)) →
      ∀ F : Finset Cardinal.{u}, F.card ≤ n →
      (∀ ν, EscapingPossible a (fun j => {i | p i = j}) ν → ν ∈ F) →
      HasSpectralSystem a := by
  classical
  induction n with
  | zero =>
    intro I a hr hp p hs F hF he
    apply HasSpectralSystem.of_unique_escape hr hp p hs
    intro μ ν hμ _
    have hz : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    exact (by simpa [hz] using he μ hμ : False).elim
  | succ n ih =>
    intro I a hr hp p hs F hF he
    let E := {ν | EscapingPossible a (fun j => {i | p i = j}) ν}
    by_cases hn : E.Nonempty
    · obtain ⟨e,he',hm⟩ := Cardinal.lt_wf.has_min E hn
      have hh := he'
      obtain ⟨U,hu,_,ht⟩ := hh
      obtain ⟨κ,hκ,htt⟩ := ultra_tcf_indexed hr hu
      obtain rfl := unique_tcf _ ht htt
      obtain ⟨G,hG⟩ := progressive_generator hr hp (show Possible a e from ⟨hκ,U,hu,ht⟩)
      have sub (S : Set I) (j : J) : HasSpectralSystem
          (fun i : {i : S // p i.val = j} => a i.val.val) := by
        let f (i : {i : S // p i.val = j}) : {i // p i = j} := ⟨i.val.val,i.property⟩
        have hinj : Function.Injective f := by
          intro x y h
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : {i // p i = j} => z.val) h
        exact (hs j).comap (fun i => hr i.val) f (fun i =>
          (mk_le_of_injective hinj).trans_lt ((mk_subtype_le (fun i => p i = j)).trans_lt (hp i.val.val)))
      have inside : HasSpectralSystem (fun i : G => a i.val) := by
        apply HasSpectralSystem.of_unique_escape (fun i : G => hr i.val)
          (fun i => (mk_set_le G).trans_lt (hp i.val)) (fun i => p i.val) (sub G)
        intro ρ τ hρ hτ
        have same (θ) (hθ : EscapingPossible (fun i : G => a i.val)
            (fun j => {i : G | p i.val = j}) θ) : θ = e := by
          obtain ⟨h₁,h₂⟩ := hθ.push_support hr p G
          exact le_antisymm (Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hG.small θ h₂))
            (le_of_not_gt (hm θ h₁))
        exact (same ρ hρ).trans (same τ hτ).symm
      have outside : HasSpectralSystem (fun i : (Gᶜ : Set I) => a i.val) := by
        have hmem : e ∈ F := he e he'
        have hcard : (F.erase e).card ≤ n := by
          have eq := Finset.card_erase_add_one hmem
          omega
        apply ih (fun i : (Gᶜ : Set I) => hr i.val)
          (fun i => (mk_set_le (Gᶜ : Set I)).trans_lt (hp i.val)) (fun i => p i.val)
          (sub Gᶜ) (F.erase e) hcard
        intro θ hθ
        obtain ⟨h₁,h₂⟩ := hθ.push_support hr p Gᶜ
        exact Finset.mem_erase.mpr ⟨fun eq => hG.not_on_compl hr hp (eq ▸ h₂),he θ h₁⟩
      exact HasSpectralSystem.of_cover hr hp
        (fun i => Classical.em (i ∈ G)) inside outside
    · apply HasSpectralSystem.of_unique_escape hr hp p hs
      intro μ ν hμ _
      exact (hn ⟨μ,hμ⟩).elim

/-- Pasting across an arbitrary partition of the raw factors. Neither
the index family nor any of the local spectra needs to be countable.
Only the cofinalities realized by witnesses avoiding *all* pieces must
form a finite set. -/
theorem HasSpectralSystem.of_finite_escape (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (p : I → J)
    (hs : ∀ j, HasSpectralSystem (fun i : {i // p i = j} => a i.val))
    (he : {ν | EscapingPossible a (fun j => {i | p i = j}) ν}.Finite) :
    HasSpectralSystem a := by
  classical
  exact finite_escape_aux he.toFinset.card hr hp p hs he.toFinset le_rfl
    (fun ν hν => he.mem_toFinset.mpr hν)


variable {μ : Cardinal.{u}}

/-- If every bounded initial segment of the factors fits in finitely
many pieces, an escape retains all tails of μ. The original width is
retained in the strict Γ-representation. -/
theorem EscapingPossible.gamma_of_bounded_blocks (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (p : I → J) (hm : μ.IsSingular) (hbelow : ∀ i, a i < μ)
    (hcut : ∀ ξ < μ, ∃ F : Finset J, ∀ i, a i ≤ ξ → p i ∈ F)
    (h : EscapingPossible a (fun j => {i | p i = j}) ν) :
    GammaRepresentable μ (Order.succ #I) ℵ₀ ν := by
  obtain ⟨U,hu,hP,ht⟩ := h
  obtain ⟨κ,hκ,htt⟩ := ultra_tcf_indexed hr hu
  obtain rfl := unique_tcf _ ht htt
  have hi : #I < μ := by
    by_contra hn
    exact hu.isProper (U.subset_small U.empty_small (fun i _ =>
      (hn ((hp i).trans (hbelow i))).elim))
  apply GammaRepresentable.of_product hm (Order.succ_le_iff.mpr hi)
    (Order.lt_succ _) hr hbelow hu.isProper (complete_aleph0 U) _ hκ ht
  intro ξ hξ
  obtain ⟨F,hF⟩ := hcut ξ hξ
  exact U.subset_small ((U.finset_small_iff F (fun j => (· ∈ {i | p i = j}))).mpr
    (fun j _ => hP j)) (fun i hi => ⟨p i,hF i (le_of_not_gt hi),rfl⟩)

/-- A paper-facing instance: a bound only at μ, with no global SSH and
no bound on the possible cofinalities of the bounded pieces. -/
theorem HasSpectralSystem.of_local_tail_pp (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (p : I → J) (hm : μ.IsSingular) (hbelow : ∀ i, a i < μ)
    (hcut : ∀ ξ < μ, ∃ F : Finset J, ∀ i, a i ≤ ξ → p i ∈ F)
    (hs : ∀ j, HasSpectralSystem (fun i : {i // p i = j} => a i.val))
    (hpp : ppGammaStrict μ (Order.succ #I) ℵ₀ ≤ Order.succ μ) :
    HasSpectralSystem a := by
  apply HasSpectralSystem.of_unique_escape hr hp p hs
  intro η ν hη hν
  have eq (x) (hx : EscapingPossible a (fun j => {i | p i = j}) x) : x = Order.succ μ := by
    have hΓ := hx.gamma_of_bounded_blocks hr hp p hm hbelow hcut
    exact le_antisymm (hΓ.le_pp.trans hpp) (Order.succ_le_iff.mpr hΓ.2.1)
  exact (eq η hη).trans (eq ν hν).symm

end InfinitaryCombinatorics.PCF
