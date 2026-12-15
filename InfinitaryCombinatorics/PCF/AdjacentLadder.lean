import InfinitaryCombinatorics.PCF.SiteLawJump

/-!
# A true adjacent jump on one and the same Fréchet ladder

The jump graph is selected before the ladder. An arbitrary
countable list of extra companion heights may be chosen after
the graph. The displayed adjacent inequalities concern true
cofinalities modulo the Fréchet trace, not just one ultrafilter.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ ν : Cardinal.{u}}
  {Z E : Set I} {U : Ideal I} {g : I → ℕ}

/-- A permanent jump, with as many further simultaneous exact
values as desired in a countable family. -/
def FrechetJump (k : I → Cardinal.{u}) (E : Set I) (τ : Cardinal.{u})
    [LinearOrder I] : Prop :=
  ∃ (U : Ideal I) (g : I → ℕ), SiteLaw k E τ U ∧ HeightDiverges U g ∧
  ∀ Z : Set I, U.Eventually Z → ∀ w : ℕ → I → ℕ,
    ∃ (e : ℕ → I) (ν ρ : Cardinal.{u}) (b : ℕ → Cardinal.{u}),
      StrictMono e ∧ (∀ m, e m ∈ E ∩ Z) ∧
      let K := (Ideal.finiteSet ℕ).pushforward e
      HeightDiverges K g ∧
      HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) K) (length τ) ∧
      HasTrueCofinality (frame (pairedRow k g) K) (length ν) ∧
      HasTrueCofinality (frame (pairedRow k (fun i => g i+1)) K) (length ρ) ∧
      ((ν < τ ∧ ν < ρ) ∨ (τ < ν ∧ ρ = τ)) ∧
      (∀ n, HasTrueCofinality (frame (pairedRow k (w n)) K) (length (b n))) ∧
      ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
        SiteLaw k E τ V ∧ HasTrueCofinality (frame (pairedRow k g) V) (length ν) ∧
        JumpAt k V g τ ν

theorem frechet_jump_of_failure [LinearOrder I] [WellFoundedLT I]
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hc : {ν | ν < τ ∧ OnSupport (fun i => Order.succ (omegaStep (k i))) E ν}.Countable)
    (hne : ∃ ν, DivergentValue k E τ ν ∧ ν ≠ τ) :
    FrechetJump k E τ := by
  obtain ⟨U,g,Y,hu,hy,hg,hjump⟩ := site_jump_of_failure hk hp hw hne
  refine ⟨U,g,hu,hg,?_⟩
  intro Z hz w
  let W : ℕ → I → ℕ
    | 0 => g
    | 1 => fun i => g i+1
    | n+2 => w n
  let a (n) := pairedRow k (W n)
  have hr (i) := isRegular_succ ((hk i).trans (lt_omegaStep _).le)
  have hp' (i) := (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
  have har (n i) : (a n i).IsRegular := rowArray_regular hk (i,W n i+1)
  have hap (n i) : #I < a n i := (hp i).trans (lt_finStep_succ _ (W n i))
  obtain ⟨e,b,hm,hz',hd,ht,hb,hv⟩ := anchored_frechet_minima hr hp' hu.ultra
    hu.sites (U.eventually_and hy hz) hu.terminal hc hg har hap
  let K := (Ideal.finiteSet ℕ).pushforward e
  have he : K.Eventually E := (Ideal.finiteSet ℕ).eventually_of_forall fun n => (hz' n).1
  have hY : K.Eventually Y := (Ideal.finiteSet ℕ).eventually_of_forall fun n => (hz' n).2.1
  have hs (V : Ideal I) (hV : V.IsUltrafilterDual) (hl : K.Le V) :
      SiteLaw k E τ V ∧ HasTrueCofinality (frame (pairedRow k g) V) (length (b 0)) ∧
        JumpAt k V g τ (b 0) := by
    have h' : SiteLaw k E τ V := ⟨hV,hl _ he,(hv V hV hl).1⟩
    have ht' := (hv V hV hl).2 0
    exact ⟨h',ht',hjump V h' (hl _ hY) (fun n => hl _ (hd n)) (b 0) ht'⟩
  refine ⟨e,b 0,b 1,fun n => b (n+2),hm,fun n => ⟨(hz' n).1,(hz' n).2.2⟩,
    hd,ht,hb 0,hb 1,?_,fun n => hb (n+2),hs⟩
  obtain ⟨V,hV,hl⟩ := exists_ultrafilterDual_ideal_extending K
    (Ideal.finiteSet_isProper.pushforward _)
  have h1 := (hv V hV hl).2 1
  have hlt : V.Eventually fun i => g i < g i+1 := V.eventually_of_forall (fun i => Nat.lt_succ_self (g i))
  rcases (hs V hV hl).2.2 with ⟨hl',hu'⟩|⟨hl',hu'⟩
  · exact Or.inl ⟨hl',hu' (fun i => g i+1) hlt _ h1⟩
  exact Or.inr ⟨hl',unique_tcf _ h1 (hu' (fun i => g i+1) hlt)⟩


end InfinitaryCombinatorics.PCF
