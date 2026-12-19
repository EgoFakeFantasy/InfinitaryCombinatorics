import InfinitaryCombinatorics.PCF.Sh805.BoundaryClub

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
    (hu : U.IsUltrafilterDual) (he : U.Eventually (· ∈ E)) (hz : U.Eventually (· ∈ Z))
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
  have hh : U.Eventually (· ∈ (B τ)) :=
    (hu.small_or_compl_small _).resolve_left (ultra_generator hr hp (hB.generates τ) hu ht)
  let A := (E ∩ Z) ∩ B τ
  have hA : LawPositive (fun V => ∀ x, V.Eventually (P x)) A :=
    ⟨U,hu,hP,U.eventually_and (U.eventually_and he hz) hh⟩
  have hne (V : Ideal I) (_ : V.IsUltrafilterDual) (_ : V.Eventually (· ∈ A))
      (h : ∀ x, V.Eventually (P x)) (i) : V ≠ Ideal.excludePoint i := by
    rintro rfl
    exact (h (.inl (g i))) (lt_irrefl (g i))
  obtain ⟨e,b,hm,hz',hp',hb,hb'⟩ := simultaneous_frechet_minima hA hne har hap
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hk : K.IsProper := Ideal.finiteSet_isProper.pushforward _
  have hE : K.Eventually (· ∈ E) := (Ideal.finiteSet ℕ).eventually_of_forall fun m => (hz' m).1.1
  have hG : K.Eventually (· ∈ (B τ)) := (Ideal.finiteSet ℕ).eventually_of_forall fun m => (hz' m).2
  have hlow (ν) (hν : ν < τ) (hs : OnSupport G E ν) : K.Small (· ∈ (B ν)) := by
    have ht' : K.Eventually (fun i => i ∉ B ν) := hp' (.inr ⟨ν,hν,hs⟩)
    exact K.subset_small ht' fun _ hi hn => hn hi
  have hspec := spectralTrace_of_tests hr hp hB.generates hk hE hG hlow
  refine ⟨e,b,hm,fun m => (hz' m).1,fun n => hp' (.inl n),hspec.2 rfl,hb,?_⟩
  intro V hv hl
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed hr hv
  obtain ⟨h₁,h₂⟩ := hspec.1 V hv hl ν hν
  exact ⟨(le_antisymm h₂ h₁) ▸ hν,hb' V hv hl⟩

end InfinitaryCombinatorics.PCF

/-!
# Last fibre envelopes in the actual array

The bad paired row and all heights above it are tested with the
same generator. The stronger pointwise form of the last hit is
needed because the law may be thinned afterwards.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I}
  {k : I → Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)} {h : I → ℕ}
  {ν ρ : Cardinal.{u}}

theorem pairedRow_ne_of_avoid (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (pairedRow k h) U) (length ν))
    (hm : U.Eventually fun i => (i,h i+1) ∉ B ρ) : ν ≠ ρ := by
  rintro rfl
  exact hu.1.not_eventually_of_forall_not (fun _ hi => hi.2 hi.1)
    (U.eventually_and (pairedRow_generator hk hp hB hu ht) hm)

end InfinitaryCombinatorics.PCF

/-!
# Adjacent height jumps selected by minimizing across site laws

The quantifier over all laws reading the same fixed terminal
value is essential. A minimum over a single law is not used as
a lower bound for other laws.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ ν : Cardinal.{u}}
  {Z E : Set I} {U : Ideal I} {g : I → ℕ}

/-- A genuine law realizing the specified terminal value. -/
structure SiteLaw (k : I → Cardinal.{u}) (E : Set I) (τ : Cardinal.{u}) (U : Ideal I) :
    Prop where
  ultra : U.IsUltrafilterDual
  sites : U.Eventually (· ∈ E)
  terminal : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)

/-- The spectrum of all divergent graphs over all such laws. -/
def DivergentValue (k : I → Cardinal.{u}) (E : Set I) (τ ν : Cardinal.{u}) : Prop :=
  ∃ (U : Ideal I) (g : I → ℕ), SiteLaw k E τ U ∧ HeightDiverges U g ∧
    HasTrueCofinality (frame (pairedRow k g) U) (length ν)

/-- A particular graph is a permanent strict jump point.
In the upward case even a single step puts the value strictly
above the selected one. In the downward case one further step
already gives the terminal value, as does every higher graph. -/
def JumpAt (k : I → Cardinal.{u}) (U : Ideal I) (g : I → ℕ)
    (τ ν : Cardinal.{u}) : Prop :=
  (ν < τ ∧ ∀ h : I → ℕ, (U.Eventually fun i => g i < h i) →
    ∀ ρ, HasTrueCofinality (frame (pairedRow k h) U) (length ρ) → ν < ρ) ∨
  (τ < ν ∧ ∀ h : I → ℕ, (U.Eventually fun i => g i < h i) →
    HasTrueCofinality (frame (pairedRow k h) U) (length τ))

theorem site_jump_of_failure (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hne : ∃ ν, DivergentValue k E τ ν ∧ ν ≠ τ) :
    ∃ (U : Ideal I) (g : I → ℕ) (Z : Set I), SiteLaw k E τ U ∧
      U.Eventually (· ∈ Z) ∧ HeightDiverges U g ∧
      ∀ V : Ideal I, SiteLaw k E τ V → V.Eventually (· ∈ Z) → HeightDiverges V g →
        ∀ ρ, HasTrueCofinality (frame (pairedRow k g) V) (length ρ) →
          JumpAt k V g τ ρ := by
  classical
  obtain ⟨B,hB⟩ := jech_9_5 (rowArray_regular hk) (rowArray_progressive hk hp)
  let R := {ν | DivergentValue k E τ ν ∧ ν ≠ τ}
  obtain ⟨ν,⟨⟨U,h,hu,hd,ht⟩,hne'⟩,hmin⟩ := wellFounded_lt.has_min R hne
  have hlow (V : Ideal I) (hv : SiteLaw k E τ V) (f) (hf : HeightDiverges V f)
      (ρ) (hr : HasTrueCofinality (frame (pairedRow k f) V) (length ρ)) :
      min ν τ ≤ ρ := by
    by_contra! h'
    exact hmin ρ ⟨⟨V,f,hv,hf,hr⟩,(h'.trans_le (min_le_right _ _)).ne⟩
      (h'.trans_le (min_le_left _ _))
  have htrap := raw_height_trap hk hp hw hB hu.ultra hu.terminal
  rcases lt_or_gt_of_ne hne' with hl|hl
  · obtain ⟨g,hg,hz⟩ := divergent_last_fibre (D := fun i n => (i,n+1) ∈ B ν)
      (htrap.avoid ν hl) (pairedRow_generator hk hp hB hu.ultra ht) hd
    refine ⟨U,g,{i | (i,g i+1) ∈ B ν ∧ ∀ n > g i, (i,n+1) ∉ B ν},hu,hz,hg,?_⟩
    intro V hv hvz hvg ρ hr
    have hb := pairedRow_le_of_generator hk hp hB hv.ultra hr
      (V.eventually_mono hvz fun _ hi => hi.1)
    have heq : ρ = ν := le_antisymm hb ((min_eq_left hl.le) ▸ hlow V hv g hvg ρ hr)
    subst ρ
    refine Or.inl ⟨hl,?_⟩
    intro f hf η hη
    have hd' := hvg.mono_eventually (h := f) (V.eventually_mono hf fun _ hi => hi.le)
    have hne'' := pairedRow_ne_of_avoid hk hp hB hv.ultra hη
      (V.eventually_mono (V.eventually_and hvz hf) fun _ hi => hi.1.2 _ hi.2)
    exact lt_of_le_of_ne ((min_eq_left hl.le) ▸ hlow V hv f hd' η hη) hne''.symm
  have hn : U.Eventually fun i => (i,h i+1) ∉ B τ :=
    (hu.ultra.eventually_or_eventually_not (fun i => (i,h i+1) ∈ B τ)).resolve_left
      (fun hm => hl.not_ge (pairedRow_le_of_generator hk hp hB hu.ultra ht hm))
  obtain ⟨g,hg,hz⟩ := divergent_last_fibre (D := fun i n => (i,n+1) ∉ B τ)
    (U.eventually_mono htrap.enter fun i hi => by
      obtain ⟨m,hm⟩ := hi
      exact ⟨m,fun n hn' hc => hc (hm n hn')⟩) hn hd
  refine ⟨U,g,{i | (i,g i+1) ∉ B τ ∧ ∀ n > g i, ¬ (i,n+1) ∉ B τ},hu,hz,hg,?_⟩
  intro V hv hvz hvg ρ hr
  have hne'' := pairedRow_ne_of_avoid hk hp hB hv.ultra hr
    (V.eventually_mono hvz fun _ hi => hi.1)
  refine Or.inr ⟨lt_of_le_of_ne ((min_eq_right hl.le) ▸ hlow V hv g hvg ρ hr)
    hne''.symm,?_⟩
  intro f hf
  have hd' := hvg.mono_eventually (h := f) (V.eventually_mono hf fun _ hi => hi.le)
  obtain ⟨η,_,hη⟩ := ultra_tcf_indexed (a := pairedRow k f)
    (fun i => rowArray_regular hk (i,f i+1)) hv.ultra
  have hb : η ≤ τ := pairedRow_le_of_generator hk hp hB hv.ultra hη
    (V.eventually_mono (V.eventually_and hvz hf) fun _ hi => not_not.mp (hi.1.2 _ hi.2))
  exact (le_antisymm hb ((min_eq_right hl.le) ▸ hlow V hv f hd' η hη)) ▸ hη

end InfinitaryCombinatorics.PCF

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
  ∀ Z : Set I, U.Eventually (· ∈ Z) → ∀ w : ℕ → I → ℕ,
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
  obtain ⟨e,b,hm,hz',hd,ht,hb,hv⟩ := anchored_frechet_minima (Z := Y ∩ Z) hr hp' hu.ultra
    hu.sites (U.eventually_and hy hz) hu.terminal hc hg har hap
  let K := (Ideal.finiteSet ℕ).pushforward e
  have he : K.Eventually (· ∈ E) := (Ideal.finiteSet ℕ).eventually_of_forall fun n => (hz' n).1
  have hY : K.Eventually (· ∈ Y) := (Ideal.finiteSet ℕ).eventually_of_forall fun n => (hz' n).2.1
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

/-!
# Testing a rectangular tail by graphs

The cutoff on the height is a single ordinary natural number;
in particular this is not the ideal with a varying bound per site.
The coordinate at height zero is immaterial to this ideal.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {K U : Ideal I} {W : Ideal (I × ℕ)}
  {Z : Set (I × ℕ)}

/-- The product of the site filter with the ordinary tail filter
on the positive heights, written on the dual ideal side. -/
def rowRectangle (K : Ideal I) : Ideal (I × ℕ) where
  Small S := ∃ n : ℕ, K.Eventually fun i => ∀ m > n, ¬ S (i,m)
  empty_small := ⟨0,K.eventually_of_forall fun _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨n,hn⟩ hs
    exact ⟨n,K.eventually_mono hn fun _ hi m hm h => hi m hm (hs _ h)⟩
  union_small := by
    rintro _ _ ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨max n m,K.eventually_mono (K.eventually_and hn hm) ?_⟩
    rintro _ hi l hl (h|h)
    · exact hi.1 l ((le_max_left _ _).trans_lt hl) h
    exact hi.2 l ((le_max_right _ _).trans_lt hl) h

theorem rowRectangle.proper (hk : K.IsProper) : (rowRectangle K).IsProper := by
  rintro ⟨n,hn⟩
  exact hk.not_eventually_of_forall_not (fun _ hi => hi _ (Nat.lt_succ_self n) trivial) hn

theorem rowRectangle.fst_le (h : (rowRectangle K).Le W) : K.Le (W.pushforward Prod.fst) :=
  fun S hs => h (fun p => S p.1) ⟨0,K.eventually_mono (P := fun i => ¬ S i)
    (K.subset_small hs fun _ hi => not_not.mp hi) fun _ hi _ _ hn => hi hn⟩

theorem rowRectangle.project_hit (h : (rowRectangle K).Le W) (hz : W.Eventually (· ∈ Z))
    (n : ℕ) : (W.pushforward Prod.fst).Eventually fun i =>
      ∃ m ≥ n, (i,m+1) ∈ Z := by
  have hhigh : W.Eventually fun p => n < p.2 := by
    apply h
    exact ⟨n,K.eventually_of_forall fun _ m hm hh => hh hm⟩
  apply W.eventually_mono (W.eventually_and hz hhigh)
  rintro ⟨i,m⟩ hi
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero n hi.2)
  | succ m => exact ⟨m,Nat.le_of_lt_succ hi.2,hi.1⟩

/-- If the fibres are finite almost everywhere, a set carrying
a law escaping every fixed height already carries a divergent
graph over that *same* projected site law. -/
theorem divergent_graph_of_rectangular_hit
    (he : ∀ n : ℕ, U.Eventually fun i => ∃ m ≥ n, (i,m+1) ∈ Z)
    (hf : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, (i,n+1) ∉ Z) :
    ∃ g : I → ℕ, HeightDiverges U g ∧ U.Eventually fun i => (i,g i+1) ∈ Z := by
  classical
  have hs (n : ℕ) (i : I) : ∃ m, (∃ t ≥ n, (i,t+1) ∈ Z) → n ≤ m ∧ (i,m+1) ∈ Z := by
    by_cases h : ∃ t ≥ n, (i,t+1) ∈ Z
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose w hw using hs
  have hw' n := U.eventually_mono (he n) (hw n)
  have hh (n) : U.Eventually fun i => (i,w n i+1) ∈ Z :=
    U.eventually_mono (hw' n) fun _ hi => hi.2
  obtain ⟨g,hg,hmax⟩ := last_height_hit (D := fun i n => (i,n+1) ∈ Z) (f := w 0) hf (hh 0)
  exact ⟨g,fun n => U.eventually_mono
    (U.eventually_and (hw' (n+1)) (hmax _ (hh (n+1)))) fun _ hi => hi.1.1.trans hi.2,hg⟩

end InfinitaryCombinatorics.PCF

/-!
# A true cofinality on the entire tail rectangle

Every offending law on the rectangle would have a divergent
offending graph on its own projected site law. Uniformity over
all site laws therefore yields a genuine scale on the original
rectangle.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ ν : Cardinal.{u}}
  {Z E : Set I} {U : Ideal I} {g : I → ℕ}

theorem rowRectangle.true_of_no_miss {K : Ideal I}
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hproper : K.IsProper)
    (hT : ∀ U : Ideal I, U.IsUltrafilterDual → K.Le U → SiteLaw k E τ U)
    (hd : ∀ U : Ideal I, U.IsUltrafilterDual → K.Le U →
      ∀ g, HeightDiverges U g →
        HasTrueCofinality (frame (pairedRow k g) U) (length τ)) :
    HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ) := by
  have hr := rowArray_regular hk
  have hs := rowArray_progressive hk hp
  obtain ⟨B,hB⟩ := jech_9_5 hr hs
  apply tcf_of_all_extensions hr hs (proper hproper)
  intro W hW hl
  let V := W.pushforward Prod.fst
  have hv : V.IsUltrafilterDual := hW.pushforward _
  have hv' : K.Le V := fst_le hl
  have h := raw_height_trap hk hp hw hB hv (hT V hv hv').terminal
  have hnot (Z : Set (I × ℕ)) (hf : V.Eventually fun i =>
      ∃ m : ℕ, ∀ n ≥ m, (i,n+1) ∉ Z)
      (he : ∀ f, V.Eventually (fun i => (i,f i+1) ∈ Z) →
        ¬ HasTrueCofinality (frame (pairedRow k f) V) (length τ)) :
      W.Small (· ∈ Z) := by
    apply (hW.small_iff_not_eventually _).mpr
    intro hz
    obtain ⟨g,hg,hm⟩ := divergent_graph_of_rectangular_hit (project_hit hl hz) hf
    exact he g hm (hd V hv hv' g hg)
  apply ((hB.generates τ).tcf_of_eventually hr hs hW.1 _ _).2
  · apply hB.below_of_avoids hr hs
    exact fun ν hν => hnot (B ν) (h.avoid ν hν) fun _ he ht =>
      hν.not_ge (pairedRow_le_of_generator hk hp hB hv ht he)
  refine hnot (B τ)ᶜ ?_ ?_
  · apply V.eventually_mono h.enter
    rintro i ⟨m,hm⟩
    exact ⟨m,fun n hn hh => hh (hm n hn)⟩
  exact fun _ he ht => pairedRow_ne_of_avoid hk hp hB hv ht he rfl

end InfinitaryCombinatorics.PCF

/-!
# From fixed site laws to a genuine Fréchet-by-tail rectangle

None of the divergent graphs over any law reading the specified
terminal value may miss it in this case. Thus an entire rectangle
works, including when the site filter is the Fréchet trace itself.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ ν : Cardinal.{u}}
  {Z E : Set I} {U : Ideal I} {g : I → ℕ}

/-- The original law admits both the ordinary horizontal transpose
and, in every large set, a ladder carrying the terminal product and
the entire two-dimensional tail product with exactly the same value. -/
def UniformRectangles (k : I → Cardinal.{u}) (E : Set I) (τ : Cardinal.{u})
    [LinearOrder I] : Prop :=
  (∀ U : Ideal I, SiteLaw k E τ U →
    FiniteRowTranspose k U τ ∧
      (∀ g, HeightDiverges U g → HasTrueCofinality (frame (pairedRow k g) U) (length τ)) ∧
      ∀ Z : Set I, U.Eventually (· ∈ Z) →
        ∃ e : ℕ → I, StrictMono e ∧ (∀ m, e m ∈ E ∩ Z) ∧
          let K := (Ideal.finiteSet ℕ).pushforward e
          HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) K) (length τ) ∧
          HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ)) ∧
  ∀ K : Ideal I, K.IsProper → (∀ U : Ideal I, U.IsUltrafilterDual → K.Le U →
    SiteLaw k E τ U) → HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ)

theorem uniform_rectangles_of_no_miss [LinearOrder I] [WellFoundedLT I]
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hc : {ν | ν < τ ∧ OnSupport (fun i => Order.succ (omegaStep (k i))) E ν}.Countable)
    (hne : τ ∉ range (fun i => Order.succ (omegaStep (k i))))
    (hb : ∀ U, SiteLaw k E τ U → BadHeightBoundary k U τ)
    (hm : ¬ ∃ ν, DivergentValue k E τ ν ∧ ν ≠ τ) :
    UniformRectangles k E τ := by
  have hd (U) (hu : SiteLaw k E τ U) (g) (hg : HeightDiverges U g) :
      HasTrueCofinality (frame (pairedRow k g) U) (length τ) := by
    obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k g)
      (fun i => rowArray_regular hk (i,g i+1)) hu.ultra
    have heq : ν = τ := Classical.byContradiction fun h => hm ⟨ν,⟨U,g,hu,hg,ht⟩,h⟩
    exact heq ▸ ht
  have hh (K : Ideal I) (hK : K.IsProper)
      (hs : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V → SiteLaw k E τ V) :=
    rowRectangle.true_of_no_miss hk hp hw hK hs (fun V hv hl => hd V (hs V hv hl))
  refine ⟨?_,hh⟩
  intro U hu
  refine ⟨?_,hd U hu,?_⟩
  · have hgood (g) (hg : HeightDiverges U g) :=
      (raw_height_iff hk hp hu.ultra g τ).mpr (hd _ hu g hg)
    rcases hb _ hu with ⟨g,hg,hg'⟩|⟨θ,_,f,_,hf,⟨x,hx⟩,_⟩|h
    · exact False.elim (hg'.1 (hgood g hg))
    · exact False.elim (hf.selected x (hgood (f x) (hx x le_rfl)))
    exact h.2
  intro Z hz
  let G (i) := Order.succ (omegaStep (k i))
  have hr (i) : (G i).IsRegular := isRegular_succ ((hk i).trans (lt_omegaStep _).le)
  have hp' (i) : #I < G i := (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
  have hnp (i) : U ≠ Ideal.excludePoint i := by
    rintro rfl
    exact hne ⟨i,unique_tcf _ (principal_tcf G hr i) hu.terminal⟩
  have hcs : {ν | ν < τ ∧ OnSupport G (E ∩ Z) ν}.Countable := by
    apply hc.mono
    rintro ν ⟨hν,hs⟩
    exact ⟨hν,hs.mono inter_subset_left⟩
  obtain ⟨B,hB⟩ := jech_9_5 hr hp'
  obtain ⟨e,he,hz',hs⟩ := synchronized_frechet_trace (X := Unit)
    (a := fun _ => G) (b := fun _ => τ) (l := fun _ => τ) (B := fun _ => B)
    (E := E ∩ Z) (fun _ => hr) (fun _ => hp') (fun _ => hB.generates) hu.ultra hnp
    (U.eventually_and hu.sites hz) (fun _ => hu.terminal) (fun _ => le_rfl) (fun _ => hcs)
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hE : K.Eventually (· ∈ E) := (Ideal.finiteSet ℕ).eventually_of_forall fun n => (hz' n).1
  refine ⟨e,he,hz',(hs ()).2 rfl,hh K (Ideal.finiteSet_isProper.pushforward _) ?_⟩
  intro V hv hl
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr hv
  obtain ⟨ha,hc'⟩ := (hs ()).1 V hv hl ν ht
  exact ⟨hv,hl _ hE,(le_antisymm hc' ha) ▸ ht⟩

end InfinitaryCombinatorics.PCF

/-!
# The countable initial-segment case of the remaining Sh:805 2.7 obstruction

Failure on cofinality ω₁ forces either a strict adjacent jump on
an increasing Fréchet ladder, or an exact transpose and a single
scale on an entire rectangular tail. Neither alternative by itself
is a contradiction.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.adjacent_of_failure (hf : FiniteRowClub k μ)
    (hδ : δ = Order.succ ℵ₀) (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < k i)
    (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (horizontalRow k 0) E τ ∧ τ ∉ range (horizontalRow k 0) ∧
      (∀ ν < τ, OnSupport (horizontalRow k 0) E ν → ν ∈ range (horizontalRow k 0)) ∧
        (FrechetJump k E τ ∨ UniformRectangles k E τ) := by
  obtain ⟨E,hs,hE,τ,ht,ha,hn,hmin,hb⟩ :=
    hf.boundary_of_failure hd hu hk hw hbad hA
  refine ⟨E,hs,hE,τ,ht,ha,hn,hmin,?_⟩
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨t,ht'⟩ := he τ ht
  have htc : (Iio t).Countable := le_aleph0_iff_set_countable.mp
    (Order.le_of_lt_succ ((initial_small t).trans_eq hδ))
  have hc : {ν | ν < τ ∧ OnSupport (horizontalRow k 0) E ν}.Countable := by
    apply (htc.image (horizontalRow k 0)).mono
    rintro ν ⟨hν,h⟩
    obtain ⟨i,rfl⟩ := hmin ν hν h
    exact ⟨i,hg.lt_iff_lt.mp ((base_lt_horizontalRow k 0 i).trans (hν.trans ht')),rfl⟩
  by_cases hm : ∃ ν, DivergentValue k E τ ν ∧ ν ≠ τ
  · exact Or.inl (frechet_jump_of_failure h0 hp hw hc hm)
  exact Or.inr (uniform_rectangles_of_no_miss h0 hp hw hc hn
    (fun U hu' => hb U hu'.ultra hu'.sites hu'.terminal) hm)

end InfinitaryCombinatorics.PCF
