import InfinitaryCombinatorics.PCF.MissingCofinal

/-!
# Approach the boundary of the bad graphs from either side

An ultra-limit of graphs strictly above every bad graph gives the target.
The approximating graphs need not already give the target. Only
cofinality in the bad cut, not in the whole height product, is needed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A X : Type u} {a : A → Cardinal.{u}} {r : I → ℕ → A}
  {B : Cardinal.{u} → Set A} {τ : Cardinal.{u}} {U : Ideal I}
  {V : Ideal X} {f : X → I → ℕ}

theorem HeightTrap.tcf_at_boundary (h : HeightTrap a r U B τ)
    (hv : V.IsUltrafilterDual)
    (hd : ∀ g, MissingHeight a r U τ g →
      V.Eventually fun x => U.Eventually fun i => g i < f x i) :
    HasTrueCofinality (frame a (V.fubini fun x => heightLaw U r (f x))) (length τ) := by
  let D := fun x => heightLaw U r (f x)
  let L := V.fubini D
  have hu (x) : (D x).IsUltrafilterDual := h.ultra.pushforward _
  have hl : L.IsUltrafilterDual := hv.fubini D hu
  have hs (Z : Set A)
      (hfin : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, r i n ∉ Z)
      (hbad : ∀ g, (heightLaw U r g).Eventually Z → MissingHeight a r U τ g) :
      L.Small Z := by
    apply (hl.small_iff_not_eventually _).mpr
    intro he
    have he' : V.Eventually fun x => (D x).Eventually Z :=
      (Ideal.fubini_eventually_iff V D Z).mp he
    obtain ⟨y,hy⟩ : ∃ y, (D y).Eventually Z := by
      by_contra! hn
      exact hv.1.not_eventually_false (V.eventually_mono he' hn)
    obtain ⟨g,hg,hmax⟩ := last_height_hit (D := fun i n => r i n ∈ Z)
      (f := f y) hfin hy
    apply hv.1.not_eventually_false
    exact V.eventually_mono (V.eventually_and he' (hd _ (hbad g hg))) fun x hx =>
      h.ultra.1.not_eventually_false (U.eventually_mono
        (U.eventually_and (hmax (f x) hx.1) hx.2) fun _ h' => h'.2.not_ge h'.1)
  apply ((h.generates.generates τ).tcf_of_eventually h.regular h.prog hl.1 _ _).2
  · apply h.generates.below_of_avoids h.regular h.prog
    exact fun ν hν => hs (B ν) (h.avoid ν hν) fun g hg ht =>
      hν.not_ge (h.generates.tcf_le_of_mem (h.ultra.pushforward _) ht hg)
  · exact hs (B τ)ᶜ (U.eventually_mono h.enter (by
      rintro i ⟨m,hm⟩
      exact ⟨m,fun n hn hn' => hn' (hm n hn)⟩))
      (fun g hg ht => ultra_generator h.regular h.prog (h.generates.generates _)
        (h.ultra.pushforward _) ht (U.subset_small hg fun _ p q => q p))

end InfinitaryCombinatorics.PCF

/-!
## A genuine transposed true cofinality at the missing cut

The width bound applies to the outer index only. No monotonicity of
the actual true cofinalities of the inner products is required.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A X : Type u} [LinearOrder X] [Nonempty X]
  {a : A → Cardinal.{u}} {r : I → ℕ → A}
  {B : Cardinal.{u} → Set A} {τ : Cardinal.{u}} {U : Ideal I}
  {b : X → Cardinal.{u}} {f : X → I → ℕ}

theorem HeightTrap.transpose (h : HeightTrap a r U B τ)
    (hw : ∀ y, #X < a y)
    (hd : ∀ g, MissingHeight a r U τ g →
      ∃ x, ∀ z ≥ x, U.Eventually fun i => g i < f z i)
    (ht : ∀ x, HasTrueCofinality (frame a (heightLaw U r (f x))) (length (b x))) :
    τ.IsRegular ∧ HasTrueCofinality (frame b (SetIdeal.ofFilter Filter.atTop)) (length τ) := by
  have hu x : (heightLaw U r (f x)).IsUltrafilterDual := h.ultra.pushforward _
  have hb x : (b x).IsRegular := by
    obtain ⟨ρ,hρ,he⟩ := ultra_tcf_indexed h.regular (hu x)
    exact unique_tcf _ he (ht x) ▸ hρ
  have hp x : #X < b x := by
    have hposs : Possible a (b x) := ⟨hb x,_,hu x,ht x⟩
    obtain ⟨y,hy⟩ := hposs.lower h.regular
    exact (hw y).trans_le hy
  apply tail_tcf_of_capture hb hp
  intro S hs
  let J := SetIdeal.ofFilter (Filter.atTop : Filter X)
  have hpos : ¬ J.Small S := by
    intro he
    obtain ⟨x,hx⟩ := tail_eventually_iff.mp
      (show J.Eventually fun i => i ∉ S from J.subset_small he fun _ hh => not_not.mp hh)
    obtain ⟨z,hz,hxz⟩ := hs x
    exact hx z hxz hz
  obtain ⟨V,hv,hle,hh⟩ := (SetIdeal.positive_iff_ultra J S).mp hpos
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed hb hv
  have he := h.tcf_at_boundary (f := f) hv fun g hg =>
    hle _ (show J.Eventually (fun z => U.Eventually fun i => g i < f z i)
      from tail_eventually_iff.mpr (hd g hg))
  have hf := fubini_tcf h.regular hw _ hu ht hv hν
  exact ⟨V,hv,fun hn => (hv.small_iff_not_eventually _).mp hn hh,
    unique_tcf _ hf he ▸ hν⟩

end InfinitaryCombinatorics.PCF

/-!
## The actual horizontal values when no divergent bad graph exists

The ordered list indexed by the original finite row numbers need
not be monotone. Its scale will be modulo the Fréchet ideal, not
just a fresh ultrafilter on the row numbers.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {r : I → ℕ → A}
  {B : Cardinal.{u} → Set A} {τ : Cardinal.{u}} {U : Ideal I}

def HeightDiverges (U : Ideal I) (g : I → ℕ) : Prop :=
  ∀ n : ℕ, U.Eventually fun i => n < g i

theorem HeightDiverges.of_last_bad
    (hs : ∃ m : ℕ, ∀ n ≥ m, MissingHeight a r U τ (fun _ => n))
    {g : I → ℕ} (hg : LastMissingHeight a r U τ g) (hu : U.IsUltrafilterDual) :
    HeightDiverges U g := by
  obtain ⟨m,hm⟩ := hs
  intro n
  let z := max m (n+1)
  have h := (hu.eventually_or_eventually_not (fun i => g i < z)).resolve_left
    (fun he => hm z (le_max_left _ _) (hg.2 (fun _ => z) he))
  exact U.eventually_mono h fun _ hi =>
    (Nat.lt_succ_self n).trans_le ((le_max_right _ _).trans (le_of_not_gt hi))

theorem HeightTrap.constants (h : HeightTrap a r U B τ)
    (hw : ∀ y, ℵ₀ < a y)
    (hs : ∃ m : ℕ, ∀ n ≥ m, MissingHeight a r U τ (fun _ => n))
    (hn : ¬ ∃ g, HeightDiverges U g ∧ MissingHeight a r U τ g)
    {b : ℕ → Cardinal.{u}}
    (ht : ∀ n, HasTrueCofinality (frame a (heightLaw U r (fun _ => n))) (length (b n))) :
    (∃ m : ℕ, ∀ n ≥ m, b n < τ) ∧ HasTrueCofinality
      (frame (fun n : ULift.{u} ℕ => b n.down) (SetIdeal.ofFilter Filter.atTop)) (length τ) := by
  have bound (g) (hg : MissingHeight a r U τ g) :
      ∃ m : ℕ, ∀ n ≥ m, U.Eventually fun i => g i < n := by
    have h' : ¬ HeightDiverges U g := fun h' => hn ⟨g,h',hg⟩
    obtain ⟨m,hm⟩ := not_forall.mp h'
    have he := (h.ultra.eventually_or_eventually_not _).resolve_left hm
    exact ⟨m+1,fun n hmn => U.eventually_mono he fun _ hi =>
      (le_of_not_gt hi).trans_lt (lt_of_lt_of_le (Nat.lt_succ_self m) hmn)⟩
  constructor
  · have hl : ¬ ∃ g, LastMissingHeight a r U τ g :=
      fun ⟨g,hg⟩ => hn ⟨g,HeightDiverges.of_last_bad hs hg h.ultra,hg.1⟩
    obtain ⟨m,hm⟩ := hs
    obtain ⟨g,hg,he⟩ := h.enter_bound hl ⟨_,hm m le_rfl⟩
    obtain ⟨d,hd⟩ := bound g hg
    refine ⟨max m d,fun n hn' => lt_of_le_of_ne ?_ ?_⟩
    · exact h.generates.tcf_le_of_mem (h.ultra.pushforward _) (ht n)
        (he _ (hd n ((le_max_right _ _).trans hn')))
    exact fun eq => hm n ((le_max_left _ _).trans hn') (eq ▸ ht n)
  · apply And.right (h.transpose (X := ULift.{u} ℕ) (b := fun n => b n.down)
      (f := fun n _ => n.down) (fun y => by simpa using hw y) _ (fun n => ht n.down))
    intro g hg
    obtain ⟨m,hm⟩ := bound g hg
    exact ⟨⟨m⟩,fun z hz => hm z.down hz⟩

/-- In the transposition case even the last visit to a fixed
lower generator is bounded by a standard natural number modulo U. -/
theorem HeightTrap.standard_avoid (h : HeightTrap a r U B τ)
    (hn : ¬ ∃ g, HeightDiverges U g ∧ MissingHeight a r U τ g)
    {ν} (hl : ν < τ) :
    ∃ m : ℕ, ∀ n ≥ m, (heightLaw U r (fun _ => n)).Small (B ν) := by
  by_cases he : ∃ n, U.Eventually fun i => r i n ∈ B ν
  · obtain ⟨n,hn'⟩ := he
    obtain ⟨g,hg,hmax⟩ := last_height_hit (D := fun i k => r i k ∈ B ν)
      (f := fun _ => n) (h.avoid ν hl) hn'
    have hb : MissingHeight a r U τ g :=
      fun ht => hl.not_ge (h.generates.tcf_le_of_mem (h.ultra.pushforward _) ht hg)
    obtain ⟨m,hm⟩ := not_forall.mp (show ¬ HeightDiverges U g from fun he' =>
      hn ⟨g,he',hb⟩)
    refine ⟨m+1,fun t hmt => ((h.ultra.pushforward _).small_iff_not_eventually _).mpr
      fun h' => hm ?_⟩
    exact U.eventually_mono (hmax (fun _ => t) h') fun _ h'' => lt_of_lt_of_le (show m < t from hmt) h''
  exact ⟨0,fun n _ => ((h.ultra.pushforward _).small_iff_not_eventually _).mpr
    fun h' => he ⟨n,h'⟩⟩

end InfinitaryCombinatorics.PCF
