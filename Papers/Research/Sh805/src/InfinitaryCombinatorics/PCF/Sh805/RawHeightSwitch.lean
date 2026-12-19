import InfinitaryCombinatorics.PCF.Sh805.PrescribedLawClub

/-!
# A cofinal increasing choice inside a prescribed cut of the height order

There is no assumption that the cut is cofinal in the entire height
order. The bound on any one value must be witnessed *inside* the
cut. This is what permits the least remaining values themselves to
be used as a well ordered index set.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I} {τ : Cardinal.{u}}

/-- A strictly increasing sequence cofinal in the specified family,
not necessarily in the full product. -/
structure HeightCutChain (U : Ideal I) (D : (I → ℕ) → Prop)
    (θ : Cardinal.{u}) (f : Point θ → I → ℕ) : Prop where
  selected : ∀ x, D (f x)
  strict : ∀ ⦃x y⦄, x < y → U.Eventually fun i => f x i < f y i
  exceeds : ∀ g, D g → ∃ x, U.Eventually fun i => g i < f x i

/-- Extract an increasing cofinal sequence of labels from a family
of minima, indexed by the true order of those minima. The argument
also works if the index of the minima is not a well ordered type. -/
theorem cofinal_minima {Y : Type u} [Nonempty Y] (m : Y → Cardinal.{u})
    (hb : ∀ y, m y < τ) (hs : ∀ y, ∃ z, m y < m z) :
    ∃ (θ : Cardinal.{u}) (_ : θ.IsRegular) (v : Point θ → Y),
      StrictMono (m ∘ v) ∧ ∀ y, ∃ x, m y < m (v x) := by
  classical
  let c (y) : Point τ := Ordinal.ToType.mk ⟨(m y).ord,ord_lt_ord.mpr (hb y)⟩
  have hlt (y z) : c y < c z ↔ m y < m z := by
    rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
    simp only [c,OrderIso.symm_apply_apply,Subtype.mk_lt_mk,ord_lt_ord]
  letI : Nonempty (range c) := (range_nonempty _).to_subtype
  letI : NoMaxOrder (range c) := by
    constructor
    rintro ⟨_,y,rfl⟩
    obtain ⟨z,hz⟩ := hs y
    exact ⟨⟨c z,mem_range_self z⟩,(hlt y z).mpr hz⟩
  have hr : (Order.cof (range c)).IsRegular := by
    rw [← Ordinal.cof_type]
    apply isRegular_cof
    rw [← Ordinal.one_lt_cof_iff,Ordinal.cof_type]
    exact Order.one_lt_cof
  obtain ⟨f,hf,hc⟩ := fundamental (T := range c) rfl
  choose v hv using fun i => (f i).property
  refine ⟨_,hr,v,fun i j hij => (hlt _ _).mp ?_,fun y => ?_⟩
  · rw [hv,hv]
    exact hf hij
  obtain ⟨z,hz⟩ := hs y
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hc ⟨_,mem_range_self z⟩
  refine ⟨i,(hlt _ _).mp ?_⟩
  rw [hv]
  exact ((hlt _ _).mpr hz).trans_le hi

end InfinitaryCombinatorics.PCF

/-!
## Simultaneous rise of graph heights and cofinality labels

The family of heights is specified by a relation with labels below
τ. If each fibre is strictly bounded inside the family, the local
minima are cofinal in the height order of that family. The resulting
index need not be the cofinality of the full product of naturals.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I} {τ : Cardinal.{u}}

theorem rising_on_height_cut (hu : U.IsUltrafilterDual)
    {R : (I → ℕ) → Cardinal.{u} → Prop} (hne : ∃ g ν, R g ν)
    (hr : ∀ g ν, R g ν → ν < τ)
    (havoid : ∀ ν, ∃ h, (∃ ρ, R h ρ) ∧ ∀ g, R g ν → U.Eventually fun i => g i < h i) :
    ∃ (θ : Cardinal.{u}) (_ : θ.IsRegular) (f : Point θ → I → ℕ)
      (b : Point θ → Cardinal.{u}),
      HeightCutChain U (fun g => ∃ ν, R g ν) θ f ∧ StrictMono b ∧ ∀ x, R (f x) (b x) := by
  classical
  let Y := {g // ∃ ν, R g ν}
  letI : Nonempty Y := ⟨⟨_,hne.choose_spec⟩⟩
  let T (y : Y) := {ν | ∃ g, R g ν ∧ U.Eventually fun i => y.val i ≤ g i}
  have hn (y) : (T y).Nonempty := by
    obtain ⟨ν,hν⟩ := y.property
    exact ⟨ν,y.val,hν,U.eventually_of_forall fun _ => le_rfl⟩
  let m (y : Y) := wellFounded_lt.min (T y) (hn y)
  choose g hg hge using fun y =>
    show ∃ g, R g (m y) ∧ U.Eventually fun i => y.val i ≤ g i from
      wellFounded_lt.min_mem (T y) (hn y)
  have hstep (y : Y) : ∃ z : Y, m y < m z := by
    obtain ⟨h,hh,hh'⟩ := havoid (m y)
    let z : Y := ⟨h,hh⟩
    have hlt := hh' _ (hg y)
    have hgt : U.Eventually fun i => g y i < g z i :=
      U.eventually_mono (U.eventually_and hlt (hge z)) fun _ p => p.1.trans_le p.2
    have he : m z ∈ T y := ⟨_,hg z,U.eventually_mono (U.eventually_and (hge y) hgt)
      fun _ p => p.1.trans p.2.le⟩
    refine ⟨z,lt_of_le_of_ne (wellFounded_lt.min_le he) ?_⟩
    intro e
    have eq : m y = m z := e
    have hw := hh' _ (eq.symm ▸ hg z : R (g z) (m y))
    exact hu.1.not_eventually_false (U.eventually_mono (U.eventually_and hw (hge z))
      fun _ p => p.1.not_ge p.2)
  obtain ⟨θ,hθ,v,hv,hc⟩ :=
    cofinal_minima m (fun y => hr _ _ (hg y)) hstep
  have hsep (y z : Y) (h : m y < m z) : U.Eventually fun i => g y i < z.val i := by
    apply U.eventually_mono ((hu.eventually_or_eventually_not
      (fun i => z.val i ≤ g y i)).resolve_left (fun hle => h.not_ge ?_))
    · exact fun _ p => lt_of_not_ge p
    exact wellFounded_lt.min_le (show m y ∈ T z from ⟨_,hg y,hle⟩)
  refine ⟨θ,hθ,g ∘ v,m ∘ v,⟨fun x => ⟨_,hg _⟩,fun i j hij => ?_,fun w hw => ?_⟩,hv,
    fun _ => hg _⟩
  · exact U.eventually_mono (U.eventually_and (hsep _ _ (hv hij)) (hge (v j)))
      fun _ p => p.1.trans_le p.2
  obtain ⟨x,hx⟩ := hc ⟨w,hw⟩
  have hh := U.eventually_mono (U.eventually_and (hge ⟨w,hw⟩) (hsep _ _ hx))
    fun _ p => p.1.trans_lt p.2
  exact ⟨x,U.eventually_mono (U.eventually_and hh (hge (v x))) fun _ p => p.1.trans_le p.2⟩

end InfinitaryCombinatorics.PCF

/-!
# Last hits on finite fibres of a height array

A bound on all hits must itself be a hit when one exists.
A mere external height bound would not work inside the cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I}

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

theorem HeightTrap.enter_bound (h : HeightTrap a r U B τ)
    (hn : ¬ ∃ g, LastMissingHeight a r U τ g)
    (he : ∃ g, MissingHeight a r U τ g) :
    ∃ d, MissingHeight a r U τ d ∧ ∀ g : I → ℕ, (U.Eventually fun i => d i < g i) →
      (heightLaw U r g).Eventually (· ∈ (B τ)) := by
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
      (heightLaw U r g).Small (· ∈ (B ν)) := by
  obtain ⟨d,hd,hb⟩ := internal_height_bound hn he
    (D := fun i n => r i n ∈ B ν) (h.avoid _ hν)
    (fun _ hf ht => hν.not_ge (h.generates.tcf_le_of_mem
      (h.ultra.pushforward _) ht hf))
  refine ⟨d,hd,fun g hg => (h.ultra.small_iff_not_eventually _).mpr fun hx => ?_⟩
  exact h.ultra.1.not_eventually_false (U.eventually_mono (U.eventually_and hg (hb _ hx))
    fun _ p => p.1.not_ge p.2.le)

end InfinitaryCombinatorics.PCF

/-!
# An actual cofinal chain inside the missing cut

The greatest value in the cut can be genuinely higher than the
target, so no global upper bound is built into the definition of
a bad graph. With no last bad graph, the cofinal chain may be
chosen entirely among lower values.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {r : I → ℕ → A}
  {B : Cardinal.{u} → Set A} {τ : Cardinal.{u}} {U : Ideal I}

theorem HeightTrap.missing_cofinal (h : HeightTrap a r U B τ)
    (hn : ¬ ∃ g, LastMissingHeight a r U τ g)
    (he : ∃ g, MissingHeight a r U τ g) :
    ∃ (θ : Cardinal.{u}) (_ : θ.IsRegular) (f : Point θ → I → ℕ)
      (b : Point θ → Cardinal.{u}), HeightCutChain U (MissingHeight a r U τ) θ f ∧
      StrictMono b ∧ ∀ x, b x < τ ∧ (b x).IsRegular ∧
        HasTrueCofinality (frame a (heightLaw U r (f x))) (length (b x)) := by
  let R (g : I → ℕ) (ν : Cardinal.{u}) := ν < τ ∧ ν.IsRegular ∧
    HasTrueCofinality (frame a (heightLaw U r g)) (length ν)
  have hv g : (heightLaw U r g).IsUltrafilterDual := h.ultra.pushforward _
  have hco (w) (hw : MissingHeight a r U τ w) : ∃ g, (∃ ρ, R g ρ) ∧
      U.Eventually fun i => w i < g i := by
    obtain ⟨d,hd,he'⟩ := h.enter_bound hn he
    have hb : ∃ g, MissingHeight a r U τ g ∧
        (U.Eventually fun i => w i < g i) ∧ U.Eventually fun i => d i < g i := by
      rcases h.ultra.eventually_or_eventually_not (fun i => w i ≤ d i) with hl|hl
      · obtain ⟨g,hg,hg'⟩ := higher_missing hn hd
        exact ⟨g,hg,U.eventually_mono (U.eventually_and hl hg') fun _ p =>
          p.1.trans_lt p.2,hg'⟩
      obtain ⟨g,hg,hg'⟩ := higher_missing hn hw
      exact ⟨g,hg,hg',U.eventually_mono (U.eventually_and hl hg') fun _ p =>
        (lt_of_not_ge p.1).trans p.2⟩
    obtain ⟨g,hg,hu,hl⟩ := hb
    obtain ⟨ρ,hρ,ht⟩ := ultra_tcf_indexed h.regular (hv g)
    have ht' : ρ < τ := lt_of_le_of_ne
      (h.generates.tcf_le_of_mem (hv g) ht (he' _ hl)) (fun eq => hg (eq ▸ ht))
    exact ⟨g,⟨_,ht',hρ,ht⟩,hu⟩
  obtain ⟨g,⟨ν,hν⟩,_⟩ := hco _ he.choose_spec
  have ha (ρ) : ∃ f, (∃ σ, R f σ) ∧ ∀ w, R w ρ → U.Eventually fun i => w i < f i := by
    by_cases hr : ρ < τ
    · obtain ⟨u,hu,hb⟩ := h.avoid_bound hn he ρ hr
      obtain ⟨f,hf,hf'⟩ := hco u hu
      refine ⟨f,hf,fun w hw => ?_⟩
      have hl := (h.ultra.eventually_or_eventually_not (fun i => u i < w i)).resolve_left
        fun hlt => ultra_generator h.regular h.prog (h.generates.generates _)
          (hv w) hw.2.2 (hb w hlt)
      exact U.eventually_mono (U.eventually_and hl hf') fun _ p =>
        (le_of_not_gt p.1).trans_lt p.2
    exact ⟨g,⟨ν,hν⟩,fun _ hw => (hr hw.1).elim⟩
  obtain ⟨θ,hθ,f,b,hf,hb,hr⟩ := rising_on_height_cut h.ultra (R := R)
    ⟨_,_,hν⟩ (fun _ _ hl => hl.1) ha
  refine ⟨θ,hθ,f,b,⟨fun x hx => (hr x).1.ne (unique_tcf _ (hr x).2.2 hx),
    hf.strict,fun w hw => ?_⟩,hb,hr⟩
  obtain ⟨z,hz,hz'⟩ := hco _ hw
  obtain ⟨x,hx⟩ := hf.exceeds z hz
  exact ⟨x,U.eventually_mono (U.eventually_and hz' hx) fun _ p => p.1.trans p.2⟩

end InfinitaryCombinatorics.PCF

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
      (hbad : ∀ g, (heightLaw U r g).Eventually (· ∈ Z) → MissingHeight a r U τ g) :
      L.Small (· ∈ Z) := by
    apply (hl.small_iff_not_eventually _).mpr
    intro he
    have he' : V.Eventually fun x => (D x).Eventually (· ∈ Z) :=
      (Ideal.fubini_eventually_iff V D (· ∈ Z)).mp he
    obtain ⟨y,hy⟩ : ∃ y, (D y).Eventually (· ∈ Z) := by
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
  have hpos : ¬ J.Small (· ∈ S) := by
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
    ∃ m : ℕ, ∀ n ≥ m, (heightLaw U r (fun _ => n)).Small (· ∈ (B ν)) := by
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

/-!
# A uniform bound independent of the starting base

For a fixed ξ, the height at which a finite row passes ξ can
be bounded simultaneously for every base whose ω-block ends
above ξ. This uses finite predecessor depth, not a cardinal
bound on the number of such bases.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

theorem uniform_finStep_cross (ξ : Cardinal.{u}) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ κ : Cardinal.{u}, ξ < omegaStep κ → ξ < finStep κ (n+1) := by
  obtain ⟨m,hm⟩ := bounded_finStep_height ξ
  refine ⟨m,fun n hn κ hκ => ?_⟩
  by_contra! h
  have hb : ∀ z ≥ n, finStep κ (z+1) ≤ ξ := by
    intro z hz
    induction z,hz using Nat.le_induction with
    | base => exact h
    | succ z hz ih =>
      rw [finStep_succ]
      exact Order.succ_le_iff.mpr (lt_of_le_of_ne ih (hm z (hn.trans hz) κ))
  obtain ⟨z,hz⟩ := below_omegaStep hκ
  exact hz.not_ge (((finStep_strictMono κ).monotone
    (Nat.succ_le_succ (le_max_left z n))).trans (hb _ (le_max_right _ _)))

end InfinitaryCombinatorics.PCF

/-!
## The actual finite rows satisfy the height hypotheses

There is no limit-product computation at an arbitrary initial
segment. The generator at the terminal value of an individual
site contains that site's high finite successors by minimal pp.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {μ τ : Cardinal.{u}}
  {B : Cardinal.{u} → Set (I × ℕ)} {U : Ideal I} {E : Set I}

theorem constants_missing (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hrow : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun i => finStep (k i) (n+1)) E ν →
      ν ∈ range (fun i => finStep (k i) (n+1)))
    (hu : U.IsUltrafilterDual) (he : U.Eventually (· ∈ E)) (hlt : τ < μ) :
    ∃ m : ℕ, ∀ n ≥ m, MissingHeight (rowArray k) (fun i j => (i,j+1)) U τ
      (fun _ => n) := by
  obtain ⟨m,hm⟩ := bounded_finStep_height τ
  refine ⟨m,fun n hn ht => ?_⟩
  obtain ⟨i,hi⟩ := hrow n τ hlt ⟨U,hu,fun hs =>
    (hu.small_iff_not_eventually (· ∈ E)).mp hs he,(raw_height_iff hk hp hu _ _).mp ht⟩
  exact hm n hn _ hi

end InfinitaryCombinatorics.PCF

/-!
## Failure of recurrence at any minimal-pp block

When all divergent graphs succeed on the given U, every fixed
ω-block of the original bases drops out of the actual horizontal
labels. This is a statement about the genuine U-values of the
unmodified rows, not an arbitrary finite cover by generators.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {χ τ : Cardinal.{u}}
  {B : Cardinal.{u} → Set (I × ℕ)} {U : Ideal I} {b : ℕ → Cardinal.{u}}

theorem HeightTrap.block_escape (h : HeightTrap (rowArray k) (fun i n => (i,n+1)) U B τ)
    (hn : ¬ ∃ g, HeightDiverges U g ∧
      MissingHeight (rowArray k) (fun i n => (i,n+1)) U τ g)
    (ht : ∀ n, HasTrueCofinality
      (frame (rowArray k) (heightLaw U (fun i m => (i,m+1)) (fun _ => n)))
      (length (b n)))
    (hb : ∃ m : ℕ, ∀ n ≥ m, b n < τ)
    (hs : χ.IsSingular) (hp : pseudopower χ = Order.succ χ)
    (hr : τ.IsRegular) (hne : Order.succ χ ≠ τ) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ j, finStep (k j) (n+1) = b n → omegaStep (k j) ≠ χ := by
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · obtain ⟨ξ,hξ,he⟩ := (h.generates.generates _).tail_of_minimal_pp hs h.regular h.prog hp
    obtain ⟨m,hm⟩ := uniform_finStep_cross ξ
    obtain ⟨d,hd⟩ := h.standard_avoid hn hlt
    refine ⟨max m d,fun n hmn j hj hx => ?_⟩
    have hmem : (j,n+1) ∈ B (Order.succ χ) := he (j,n+1)
      (hm n ((le_max_left _ _).trans hmn) _ (hξ.trans_eq hx.symm))
      ((finStep_lt_omegaStep _ _).trans_eq hx)
    have hsub : B (b n) ⊆ B (Order.succ χ) := by
      rw [← hj]
      exact h.generates.transitive _ _ hmem
    exact ultra_generator h.regular h.prog (h.generates.generates _)
      (h.ultra.pushforward _) (ht n) ((heightLaw U (fun i m => (i,m+1))
        (fun _ => n)).subset_small (hd n ((le_max_right _ _).trans hmn)) hsub)
  have ht' : τ < χ := lt_of_le_of_ne (Order.lt_succ_iff.mp hlt) fun h' => by
    exact hs.not_isRegular (h' ▸ hr)
  obtain ⟨d,hd⟩ := hb
  obtain ⟨m,hm⟩ := uniform_finStep_cross τ
  exact ⟨max m d,fun n hmn j hj hx =>
    (hd n ((le_max_right _ _).trans hmn)).not_ge
      ((hm n ((le_max_left _ _).trans hmn) _ (ht'.trans_eq hx.symm)).trans_eq hj).le⟩

end InfinitaryCombinatorics.PCF
