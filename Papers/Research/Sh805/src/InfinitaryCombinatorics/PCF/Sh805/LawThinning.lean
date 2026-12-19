import InfinitaryCombinatorics.PCF.Sh805.LateRows

/-!
# Simultaneous minima on a cofinal ladder

This module separates preservation of given countable tests from any
claim that the resulting ladder belongs to the original ultrafilter.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v

section IncreasingTrace

variable {I : Type u} [LinearOrder I] [WellFoundedLT I]
  {U : Ideal I} {E : Set I}

/-- A free ultrafilter on a well-order is concentrated on points
whose strict final segments are large. -/
theorem large_strict_tails (hu : U.IsUltrafilterDual)
    (hne : ∀ i, U ≠ Ideal.excludePoint i) :
    U.Eventually fun i => U.Eventually fun j => i < j := by
  classical
  let A := {i | ¬ U.Eventually fun j => i < j}
  by_cases h : A.Nonempty
  · obtain ⟨i,hi,hmin⟩ := wellFounded_lt.has_min A h
    have hs := (hu.small_or_compl_small (fun j => i < j)).resolve_right hi
    apply U.subset_small (U.union_small hs (hu.singleton_small_of_ne_excludePoint (hne i)))
    intro j hj
    exact (le_of_not_gt (hmin j hj)).lt_or_eq.imp_right Eq.symm
  exact U.eventually_of_forall fun i => Classical.byContradiction fun hi => h ⟨i,hi⟩

/-- Simultaneous trace for a prescribed set and any countable
collection of large predicates. No selectivity is required. -/
theorem increasing_trace {X : Type v} [Countable X]
    (hu : U.IsUltrafilterDual) (hne : ∀ i, U ≠ Ideal.excludePoint i)
    (hE : U.Eventually (· ∈ E)) (P : X → I → Prop) (hP : ∀ x, U.Eventually (P x)) :
    ∃ e : ℕ → I, StrictMono e ∧ (∀ m, e m ∈ E) ∧
      ∀ x, ((Ideal.finiteSet ℕ).pushforward e).Eventually (P x) := by
  classical
  let T := {i ∈ E | U.Eventually fun j => i < j}
  have hT : U.Eventually (· ∈ T) := U.eventually_and hE (large_strict_tails hu hne)
  obtain ⟨r,hr⟩ := exists_surjective_nat (Option X)
  let Q (n : ℕ) : I → Prop := (r n).elim (fun _ => True) P
  have hQ (n) : U.Eventually (Q n) := by
    unfold Q
    cases r n with
    | none => exact U.eventually_of_forall fun _ => trivial
    | some x => exact hP x
  have hA (n : ℕ) : U.Eventually fun i => ∀ j ≤ n, Q j i := by
    induction n with
    | zero => exact U.eventually_mono (hQ 0) fun i hi j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ hi
    | succ n ih =>
      apply U.eventually_mono (U.eventually_and ih (hQ (n+1)))
      intro i h j hj
      obtain hj|rfl := Nat.lt_or_eq_of_le hj
      · exact h.1 _ (Nat.le_of_lt_succ hj)
      exact h.2
  have get (i : T) (n : ℕ) : ∃ j : T, i.val < j.val ∧ ∀ m ≤ n, Q m j.val := by
    by_contra hn
    apply hu.1.not_eventually_of_forall_not _ (U.eventually_and hT
      (U.eventually_and i.property.2 (hA n)))
    exact fun j hj => hn ⟨⟨j,hj.1⟩,hj.2⟩
  choose z hz ha using get
  have ht : T.Nonempty := by
    by_contra hn
    exact hu.1.not_eventually_of_forall_not (fun i hi => hn ⟨i,hi⟩) hT
  let d : ℕ → T := Nat.rec (z ⟨ht.some,ht.some_mem⟩ 0) (fun n i => z i (n+1))
  refine ⟨fun m => (d m).val,strictMono_nat_of_lt_succ (fun n => hz (d n) (n+1)),
    fun m => (d m).property.1,fun x => ?_⟩
  obtain ⟨m,hm⟩ := hr (some x)
  change (Ideal.finiteSet ℕ).Small (fun n => ¬ P x (d n).val)
  apply (finite_lt_nat m).subset
  intro n hn
  change n < m
  apply lt_of_not_ge
  intro hmn
  have hall (p) : ∀ j ≤ p, Q j (d p).val := by
    cases p with
    | zero => exact ha _ _
    | succ p => exact ha _ _
  have H := hall n m hmn
  unfold Q at H
  rw [hm] at H
  exact hn H

end IncreasingTrace

section RowTailTransfer

variable {I : Type u} {X : Type v} {a k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {U : Ideal I} {q : I → ℕ → X} {H : I → Set ℕ}
variable {B : Cardinal.{u} → Set (I × ℕ)} {r : I → ℕ → I × ℕ}

/-- Once the old coordinate lies in the replacement generator
eventually, the replacements avoid *each* lower generator eventually.
The finite starting height may depend on both site and generator. -/
theorem rowTail_avoids (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hr : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, (i,n+1) ∈ B (rowArray k (r i n)))
    {ρ : Cardinal.{u}} (hlt : ρ < τ) :
    U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, r i n ∉ B ρ := by
  classical
  have ha := rowArray_regular hk
  let g (i : I) := (i,0)
  have hsm : U.Small (· ∈ g ⁻¹' B ρ) :=
    positive_threshold (rowArray k ∘ g) hu ht (Order.succ_le_iff.mpr hlt) _
      ((hB.generates ρ).comap g ha (fun i =>
        (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _)))).small
  have he : U.Eventually (fun i => (i,0) ∉ B ρ) :=
    U.subset_small hsm fun _ hi => not_not.mp hi
  apply U.eventually_mono (U.eventually_and he hr)
  rintro i ⟨hi,m,hm⟩
  by_contra! h
  apply hi
  rw [← hB.closed ρ]
  apply omegaStep_support (hk i) ha (hw i) (r := fun n => (i,n+1)) (fun _ => rfl)
  intro t
  obtain ⟨n,hn,hmem⟩ := h (max t m)
  exact ⟨n,(le_max_left _ _).trans hn,
    hB.transitive _ _ hmem (hm _ ((le_max_right _ _).trans hn))⟩

end RowTailTransfer

section HeightCutBounds1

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

end HeightCutBounds1

section HeightCutBounds2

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

end HeightCutBounds2

section HeightTranspose

variable {I A : Type u} {a : A → Cardinal.{u}} {r : I → ℕ → A}
  {B : Cardinal.{u} → Set A} {τ : Cardinal.{u}} {U : Ideal I}

def HeightDiverges (U : Ideal I) (g : I → ℕ) : Prop :=
  ∀ n : ℕ, U.Eventually fun i => n < g i

end HeightTranspose

section RawHeightSwitch

variable {I : Type u} {k : I → Cardinal.{u}} {μ τ : Cardinal.{u}}
  {B : Cardinal.{u} → Set (I × ℕ)} {U : Ideal I} {E : Set I}

theorem raw_height_trap (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    HeightTrap (rowArray k) (fun i n => (i,n+1)) U B τ := by
  have ha := rowArray_regular hk
  have hs := rowArray_progressive hk hp
  refine ⟨hu,ha,hs,hB,?_,fun _ hl => rowTail_avoids (r := fun i n => (i,n+1))
    hk hp hw hB hu ht (U.eventually_of_forall fun _ => ⟨0,fun _ _ =>
      (hB.generates _).fiber ha hs rfl⟩) hl⟩
  let z (i : I) := (i,0)
  have hz : U.Eventually fun i => z i ∈ B τ :=
    (hu.small_or_compl_small (· ∈ z ⁻¹' B τ)).resolve_left
      (ultra_generator (a := rowArray k ∘ z) (fun i => ha (z i))
        (fun i => (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _)))
        ((hB.generates _).comap z ha
          (fun i => (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _)))) hu ht)
  apply U.eventually_mono hz
  intro i hi
  obtain ⟨n,hn⟩ := omegaStep_tail (r := fun n => (i,n+1))
    (hk i) ha hs (hw i) (fun _ => rfl) (hB.generates _)
  exact ⟨n,fun m hm => hB.transitive τ (z i) hi (hn m hm)⟩

end RawHeightSwitch

section LawThinning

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
  ∃ U : Ideal I, U.IsUltrafilterDual ∧ P U ∧ U.Eventually (· ∈ S)

theorem LawPositive.refine_tcf (h : LawPositive P S)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ (T : Set I) (ν : Cardinal.{u}), T ⊆ S ∧ LawPositive P T ∧
      ∀ U : Ideal I, U.IsUltrafilterDual → P U → U.Eventually (· ∈ T) →
        HasTrueCofinality (frame a U) (length ν) := by
  let A := {ν | ∃ U : Ideal I, U.IsUltrafilterDual ∧ P U ∧ U.Eventually (· ∈ S) ∧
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
      ∀ n, ∀ U : Ideal I, U.IsUltrafilterDual → P U → U.Eventually (· ∈ (T n)) →
        HasTrueCofinality (frame (a n) U) (length (b n)) := by
  classical
  let Z := {Y : Set I // LawPositive P Y}
  have hq (n) (z : Z) : ∃ (w : Z) (ν : Cardinal.{u}), w.val ⊆ z.val ∧
      ∀ U : Ideal I, U.IsUltrafilterDual → P U → U.Eventually (· ∈ w.val) →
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

end LawThinning

section FrechetMinima

variable {I : Type u} [LinearOrder I] [WellFoundedLT I]
  {X : Type v} [Countable X] {P : X → I → Prop}
  {E : Set I} {a : ℕ → I → Cardinal.{u}}

/-- Every added product has a true value on the ladder itself.
That common value also holds on every ultrafilter extending the
same Fréchet trace. -/
theorem simultaneous_frechet_minima
    (he : LawPositive (fun U => ∀ x, U.Eventually (P x)) E)
    (hne : ∀ U : Ideal I, U.IsUltrafilterDual → U.Eventually (· ∈ E) →
      (∀ x, U.Eventually (P x)) → ∀ i, U ≠ Ideal.excludePoint i)
    (hr : ∀ n i, (a n i).IsRegular) (hp : ∀ n i, #I < a n i) :
    ∃ (e : ℕ → I) (b : ℕ → Cardinal.{u}), StrictMono e ∧ (∀ m, e m ∈ E) ∧
      let K := (Ideal.finiteSet ℕ).pushforward e
      (∀ x, K.Eventually (P x)) ∧
      (∀ n, HasTrueCofinality (frame (a n) K) (length (b n))) ∧
      ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
        ∀ n, HasTrueCofinality (frame (a n) V) (length (b n)) := by
  classical
  obtain ⟨T,b,ht,hT,hval⟩ := he.refine_sequence hr hp
  choose U hu hP hU using fun n => (hT n).2
  obtain ⟨D,hd,hf⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper (I := ℕ))
  let W := D.fubini U
  have hw : W.IsUltrafilterDual := hd.fubini U hu
  have hwp (x) : W.Eventually (P x) := D.eventually_of_forall fun n => hP n x
  have hwt (n) : W.Eventually (· ∈ (T n)) := by
    have hle : D.Eventually fun m => n ≤ m := by
      apply hf
      apply (Ideal.finiteSet_small_iff _).mpr
      exact (Set.finite_lt_nat n).subset fun _ hm => lt_of_not_ge hm
    exact D.eventually_mono hle fun m hm =>
      (U m).eventually_mono (hU m) fun _ hi => ht hm hi
  have hwe : W.Eventually (· ∈ E) := W.eventually_mono (hwt 0) fun _ hi => (hT 0).1 hi
  let Q : X ⊕ ℕ → I → Prop := Sum.elim P (fun n i => i ∈ T n)
  have hq : ∀ y, W.Eventually (Q y) := by
    rintro (x|n)
    · exact hwp x
    exact hwt n
  obtain ⟨e,hinc,he',hq'⟩ := increasing_trace hw (hne _ hw hwe hwp) hwe Q hq
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hk : K.IsProper := Ideal.finiteSet_isProper.pushforward _
  have hv : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
      ∀ n, HasTrueCofinality (frame (a n) V) (length (b n)) :=
    fun V hv hl n => hval n V hv (fun x => hl _ (hq' (.inl x))) (hl _ (hq' (.inr n)))
  exact ⟨e,b,hinc,he',fun x => hq' (.inl x),
    fun n => tcf_of_all_extensions (hr n) (hp n) hk (fun _ h' hl => hv _ h' hl n),hv⟩

end FrechetMinima

section AdjacentEnvelope

variable {I : Type u} {U : Ideal I}
  {k : I → Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)} {h : I → ℕ}
  {ν ρ : Cardinal.{u}}

theorem HeightDiverges.mono_eventually {g : I → ℕ} (hd : HeightDiverges U g)
    (hle : U.Eventually fun i => g i ≤ h i) : HeightDiverges U h :=
  fun n => U.eventually_mono (U.eventually_and (hd n) hle) fun _ hi =>
    hi.1.trans_le hi.2

theorem divergent_last_fibre {D : I → ℕ → Prop}
    (he : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, ¬ D i n)
    (hh : U.Eventually fun i => D i (h i)) (hd : HeightDiverges U h) :
    ∃ g : I → ℕ, HeightDiverges U g ∧
      U.Eventually fun i => D i (g i) ∧ ∀ n > g i, ¬ D i n := by
  classical
  obtain ⟨g,hg,hhi⟩ := last_height_hit he hh
  have hs (i : I) : ∃ n, (∃ k > g i, D i k) → g i < n ∧ D i n := by
    by_cases h' : ∃ k > g i, D i k
    · exact ⟨h'.choose,fun _ => h'.choose_spec⟩
    exact ⟨0,fun he' => (h' he').elim⟩
  choose w hw using hs
  let f (i) := if ∃ k > g i, D i k then w i else g i
  have hf : U.Eventually fun i => D i (f i) := by
    apply U.eventually_mono hg
    intro i hi
    unfold f
    split
    · exact (hw i (by assumption)).2
    exact hi
  refine ⟨g,hd.mono_eventually (hhi h hh),
    U.eventually_mono (U.eventually_and hg (hhi f hf)) ?_⟩
  intro i hi
  refine ⟨hi.1,fun n hn hm => ?_⟩
  have h' : ∃ k > g i, D i k := ⟨n,hn,hm⟩
  have heq : f i = w i := if_pos h'
  exact ((hw i h').1).not_ge (heq ▸ hi.2)

end AdjacentEnvelope

section HeightSlab

variable {I A : Type u} {r : I → ℕ → A} {K U : Ideal I}
  {d g : I → ℕ} {P : I → Prop}

/-- Passing a statement down to the original filter is legitimate
when it holds on *all* of its ultrafilter extensions. -/
theorem heightSlab.descend (hp : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
    V.Eventually P) : K.Eventually P := by
  by_contra hn
  obtain ⟨V,hv,hl,he⟩ := (SetIdeal.positive_iff_ultra K {i | ¬ P i}).mp hn
  exact hv.1.not_eventually_false
    (V.eventually_mono (V.eventually_and he (hp V hv hl)) fun _ hi => hi.1 hi.2)

end HeightSlab

end InfinitaryCombinatorics.PCF
