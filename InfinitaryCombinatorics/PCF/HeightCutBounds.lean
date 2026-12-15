import InfinitaryCombinatorics.PCF.HeightCutOrder

/-!
# Last hits on finite fibres of a height array

A bound on all hits must itself be a hit when one exists.
A mere external height bound would not work inside the cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I}

theorem last_height_hit {D : I → ℕ → Prop}
    (hh : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, ¬ D i n)
    {f : I → ℕ} (hf : U.Eventually fun i => D i (f i)) :
    ∃ g : I → ℕ, (U.Eventually fun i => D i (g i)) ∧
      ∀ h : I → ℕ, (U.Eventually fun i => D i (h i)) →
        U.Eventually fun i => h i ≤ g i := by
  classical
  let Q (i : I) := (∃ m : ℕ, ∀ n ≥ m, ¬ D i n) ∧ D i (f i)
  have h (i) : ∃ n, Q i → D i n ∧ ∀ k, D i k → k ≤ n := by
    by_cases hi : Q i
    · obtain ⟨m,hm⟩ := hi.1
      have he : f i ≤ m := (lt_of_not_ge fun h' => hm _ h' hi.2).le
      refine ⟨Nat.findGreatest (D i) m,fun _ => ⟨Nat.findGreatest_spec he hi.2,?_⟩⟩
      exact fun k hk => Nat.le_findGreatest (lt_of_not_ge (fun h' => hm k h' hk)).le hk
    exact ⟨0,fun h' => (hi h').elim⟩
  choose g hg using h
  have hq : U.Eventually Q := U.eventually_and hh hf
  exact ⟨g,U.eventually_mono hq fun i hi => (hg i hi).1,fun h' he =>
    U.eventually_mono (U.eventually_and hq he) fun i hi => (hg i hi.1).2 _ hi.2⟩

end InfinitaryCombinatorics.PCF

/-!
## The final bad graph, or bounds internal to the bad graphs

Good and bad refer to actual true cofinality at the specified
ultrafilter, not just membership of a single generator. Failure
to have a last bad graph puts a strict internal bound on every
uniformly forbidden set with finite fibres modulo U.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {r : I → ℕ → A}
  {τ : Cardinal.{u}} {U : Ideal I}

def MissingHeight (a : A → Cardinal.{u}) (r : I → ℕ → A)
    (U : Ideal I) (τ : Cardinal.{u}) (g : I → ℕ) : Prop :=
  ¬ HasTrueCofinality (frame a (heightLaw U r g)) (length τ)

def LastMissingHeight (a : A → Cardinal.{u}) (r : I → ℕ → A)
    (U : Ideal I) (τ : Cardinal.{u}) (g : I → ℕ) : Prop :=
  MissingHeight a r U τ g ∧ ∀ h, (U.Eventually fun i => g i < h i) →
    HasTrueCofinality (frame a (heightLaw U r h)) (length τ)

theorem higher_missing (hn : ¬ ∃ g, LastMissingHeight a r U τ g)
    {g : I → ℕ} (hg : MissingHeight a r U τ g) :
    ∃ h, MissingHeight a r U τ h ∧ U.Eventually fun i => g i < h i := by
  by_contra h
  exact hn ⟨g,hg,fun z hz => Classical.byContradiction fun h' => h ⟨z,h',hz⟩⟩

theorem internal_height_bound (hn : ¬ ∃ g, LastMissingHeight a r U τ g)
    (he : ∃ g, MissingHeight a r U τ g) {D : I → ℕ → Prop}
    (hfin : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, ¬ D i n)
    (hbad : ∀ f, (U.Eventually fun i => D i (f i)) → MissingHeight a r U τ f) :
    ∃ d, MissingHeight a r U τ d ∧
      ∀ g : I → ℕ, (U.Eventually fun i => D i (g i)) → U.Eventually fun i => g i < d i := by
  by_cases hs : ∃ f : I → ℕ, U.Eventually fun i => D i (f i)
  · obtain ⟨f,hf⟩ := hs
    obtain ⟨g,hg,hu⟩ := last_height_hit hfin hf
    obtain ⟨d,hd,h⟩ := higher_missing hn (hbad g hg)
    exact ⟨d,hd,fun z hz => U.eventually_mono (U.eventually_and (hu _ hz) h)
      fun _ p => p.1.trans_lt p.2⟩
  obtain ⟨z,hz⟩ := he
  exact ⟨z,hz,fun g hg => (hs ⟨g,hg⟩).elim⟩

end InfinitaryCombinatorics.PCF

/-!
## Internal bounds for the complement of the top generator
and for every lower generator

Outside the top generator actual labels can exceed the target. We
first remove this bounded part of the missing cut. All bounds in
the remaining argument are chosen at genuinely lower true values.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {r : I → ℕ → A}
  {B : Cardinal.{u} → Set A} {τ : Cardinal.{u}} {U : Ideal I}

/-- The statements on the vertical fibres hold for U-almost every
site, separately for each generator. -/
structure HeightTrap (a : A → Cardinal.{u}) (r : I → ℕ → A)
    (U : Ideal I) (B : Cardinal.{u} → Set A) (τ : Cardinal.{u}) : Prop where
  ultra : U.IsUltrafilterDual
  regular : ∀ x, (a x).IsRegular
  prog : ∀ x, #A < a x
  generates : JechSystem a B
  enter : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, r i n ∈ B τ
  avoid : ∀ ν < τ, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, r i n ∉ B ν

theorem HeightTrap.enter_bound (h : HeightTrap a r U B τ)
    (hn : ¬ ∃ g, LastMissingHeight a r U τ g)
    (he : ∃ g, MissingHeight a r U τ g) :
    ∃ d, MissingHeight a r U τ d ∧ ∀ g : I → ℕ, (U.Eventually fun i => d i < g i) →
      (heightLaw U r g).Eventually (B τ) := by
  obtain ⟨d,hd,hb⟩ := internal_height_bound hn he
    (D := fun i n => r i n ∉ B τ)
    (U.eventually_mono h.enter (by
      rintro i ⟨m,hm⟩
      exact ⟨m,fun n h' e => e (hm n h')⟩))
    (fun f hf ht => ultra_generator h.regular h.prog (h.generates.generates _)
      (h.ultra.pushforward _) ht (U.subset_small hf fun _ p q => q p))
  refine ⟨d,hd,fun g hg => ?_⟩
  apply (h.ultra.eventually_or_eventually_not (fun i => r i (g i) ∈ B τ)).resolve_right
  intro hx
  exact h.ultra.1.not_eventually_false (U.eventually_mono (U.eventually_and hg (hb _ hx))
    fun _ p => p.1.not_ge p.2.le)

theorem HeightTrap.avoid_bound (h : HeightTrap a r U B τ)
    (hn : ¬ ∃ g, LastMissingHeight a r U τ g)
    (he : ∃ g, MissingHeight a r U τ g) (ν : Cardinal.{u}) (hν : ν < τ) :
    ∃ d, MissingHeight a r U τ d ∧ ∀ g : I → ℕ, (U.Eventually fun i => d i < g i) →
      (heightLaw U r g).Small (B ν) := by
  obtain ⟨d,hd,hb⟩ := internal_height_bound hn he
    (D := fun i n => r i n ∈ B ν) (h.avoid _ hν)
    (fun _ hf ht => hν.not_ge (h.generates.tcf_le_of_mem
      (h.ultra.pushforward _) ht hf))
  refine ⟨d,hd,fun g hg => (h.ultra.small_iff_not_eventually _).mpr fun hx => ?_⟩
  exact h.ultra.1.not_eventually_false (U.eventually_mono (U.eventually_and hg (hb _ hx))
    fun _ p => p.1.not_ge p.2.le)

end InfinitaryCombinatorics.PCF
