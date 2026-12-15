import InfinitaryCombinatorics.PCF.FrechetMinima

/-!
# A prescribed anchor and freely chosen companion values

Only the realized spectrum below the anchor needs to be countable.
One trace gives the anchor, divergence of a height, and *true*
Fréchet cofinalities for the countable list of companion products.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} [LinearOrder I] [WellFoundedLT I]
  {U : Ideal I} {E Z : Set I} {G : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {a : ℕ → I → Cardinal.{u}} {g : I → ℕ}

theorem anchored_frechet_minima
    (hr : ∀ i, (G i).IsRegular) (hp : ∀ i, #I < G i)
    (hu : U.IsUltrafilterDual) (he : U.Eventually E) (hz : U.Eventually Z)
    (ht : HasTrueCofinality (frame G U) (length τ))
    (hc : {ν | ν < τ ∧ OnSupport G E ν}.Countable) (hd : HeightDiverges U g)
    (har : ∀ n i, (a n i).IsRegular) (hap : ∀ n i, #I < a n i) :
    ∃ (e : ℕ → I) (b : ℕ → Cardinal.{u}), StrictMono e ∧ (∀ m, e m ∈ E ∩ Z) ∧
      let K := (Ideal.finiteSet ℕ).pushforward e
      HeightDiverges K g ∧ HasTrueCofinality (frame G K) (length τ) ∧
      (∀ n, HasTrueCofinality (frame (a n) K) (length (b n))) ∧
      ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
        HasTrueCofinality (frame G V) (length τ) ∧
        ∀ n, HasTrueCofinality (frame (a n) V) (length (b n)) := by
  classical
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  let R := {ν | ν < τ ∧ OnSupport G E ν}
  letI : Countable R := hc.to_subtype
  let X := ℕ ⊕ R
  let P : X → I → Prop := Sum.elim (fun n i => n < g i) (fun ν i => i ∉ B ν.val)
  have hP : ∀ x, U.Eventually (P x) := by
    rintro (n|⟨ν,hν,_⟩)
    · exact hd n
    · exact U.subset_small
        (positive_threshold G hu ht (Order.succ_le_of_lt hν) _ (hB.generates ν).small)
        fun _ hi => not_not.mp hi
  have hh : U.Eventually (B τ) :=
    (hu.small_or_compl_small _).resolve_left (ultra_generator hr hp (hB.generates τ) hu ht)
  let A := (E ∩ Z) ∩ B τ
  have hA : LawPositive (fun V => ∀ x, V.Eventually (P x)) A :=
    ⟨U,hu,hP,U.eventually_and (U.eventually_and he hz) hh⟩
  have hne (V : Ideal I) (_ : V.IsUltrafilterDual) (_ : V.Eventually A)
      (h : ∀ x, V.Eventually (P x)) (i) : V ≠ Ideal.excludePoint i := by
    rintro rfl
    exact (h (.inl (g i))) (lt_irrefl (g i))
  obtain ⟨e,b,hm,hz',hp',hb,hb'⟩ := simultaneous_frechet_minima hA hne har hap
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hk : K.IsProper := Ideal.finiteSet_isProper.pushforward _
  have hE : K.Eventually E := (Ideal.finiteSet ℕ).eventually_of_forall fun m => (hz' m).1.1
  have hG : K.Eventually (B τ) := (Ideal.finiteSet ℕ).eventually_of_forall fun m => (hz' m).2
  have hlow (ν) (hν : ν < τ) (hs : OnSupport G E ν) : K.Small (B ν) := by
    have ht' : K.Eventually (fun i => i ∉ B ν) := hp' (.inr ⟨ν,hν,hs⟩)
    exact K.subset_small ht' fun _ hi hn => hn hi
  have hspec := spectralTrace_of_tests hr hp hB.generates hk hE hG hlow
  refine ⟨e,b,hm,fun m => (hz' m).1,fun n => hp' (.inl n),hspec.2 rfl,hb,?_⟩
  intro V hv hl
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed hr hv
  obtain ⟨h₁,h₂⟩ := hspec.1 V hv hl ν hν
  exact ⟨(le_antisymm h₂ h₁) ▸ hν,hb' V hv hl⟩


end InfinitaryCombinatorics.PCF
