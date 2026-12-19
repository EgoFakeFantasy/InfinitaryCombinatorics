import InfinitaryCombinatorics.PCF.Localization
import InfinitaryCombinatorics.PCF.Sh805.PacketSiteClub

/-!
# Localization for an approximating family of ultrafilters

No bound on the size of the approximating family, nor progressivity
of the sequence of its labels, is needed. All its members have a
common small support. We hit a prescribed generator while avoiding
each lower generator eventually in a directed order. The same label
is attained by a small Fubini sum of members of the family.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {A X : Type u} {a : A → Cardinal.{u}} {b : X → Cardinal.{u}}
  {κ τ : Cardinal.{u}} {T : Set A} {V : X → Ideal A} {S : Set X}

/-- Keep the chosen inner ultrafilters, not just their possible cofinalities. -/
theorem SmallOn.fubini (h : SmallOn b κ S τ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hu : ∀ x, (V x).IsUltrafilterDual)
    (ht : ∀ x, HasTrueCofinality (frame a (V x)) (length (b x))) :
    ∃ Y ⊆ S, #Y ≤ κ ∧ ∃ D : Ideal Y, D.IsUltrafilterDual ∧
      HasTrueCofinality (frame (fun y : Y => b y.val) D) (length τ) ∧
      HasTrueCofinality (frame a (D.fubini fun y : Y => V y.val)) (length τ) := by
  obtain ⟨Y,hs,hy,ho⟩ := h
  have hb (x) : (b x).IsRegular := by
    obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed hr (hu x)
    exact unique_tcf _ hc (ht x) ▸ hν
  obtain ⟨_,D,hd,hc⟩ := (possible_restrict_iff hb Y).mpr ho
  exact ⟨Y,hs,hy,D,hd,hc,fubini_tcf hr (fun i => hy.trans_lt (hp i)) _
    (fun y : Y => hu y.val) (fun y => ht y.val) hd hc⟩

/-- Closure under small Fubini sums captures the limiting generator.
The common support, rather than the ambient type or the directed
order, controls the size of the sum. -/
theorem smallOn_of_generator_limit {B : Cardinal.{u} → Set A} {L : Type u}
    [Nonempty L] (S : L → Set X) (hne : ∀ l, (S l).Nonempty)
    (hd : ∀ l m, ∃ j, S j ⊆ S l ∩ S m)
    (hk : ℵ₀ ≤ κ) (hT : #T ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hprog : ∀ i, #A < a i) (hB : JechSystem a B)
    (hu : ∀ x, (V x).IsUltrafilterDual)
    (ht : ∀ x, HasTrueCofinality (frame a (V x)) (length (b x)))
    (hc : ∀ x, (V x).Eventually (· ∈ T)) (he : ∀ x, (V x).Eventually (· ∈ (B τ)))
    (hl : ∀ ν < τ, ∃ l, ∀ x ∈ S l, (V x).Small (· ∈ (B ν)))
    (l₀ : L) : SmallOn b κ (S l₀) τ := by
  classical
  have hs (x) : Possible (fun i : T => a i.val) (b x) :=
    (possible_restrict_iff hr T).mpr
      ⟨V x,hu x,fun h => (hu x).not_small_and_compl_small (· ∈ T) ⟨h,hc x⟩,ht x⟩
  choose c hmax using fun l => smallOn_maximum hk hT
    (fun i : T => hr i.val) (fun i => hp i.val) hs (hne l)
  obtain ⟨ν,⟨m,rfl⟩,hmin⟩ := Cardinal.lt_wf.has_min (range c)
    ⟨c l₀,mem_range_self _⟩
  have hup : c m ≤ τ := by
    obtain ⟨Y,_,_,D,hD,_,hct⟩ := SmallOn.fubini
      (show SmallOn b κ (S m) (c m) from (hmax m).1) hr hp hu ht
    have hj := hD.fubini _ (fun y : Y => hu y.val)
    have ho : OnSupport a (B τ) (c m) :=
      ⟨_,hj,fun h => hj.not_small_and_compl_small _ ⟨h,
        D.eventually_of_forall (fun y => he y.val)⟩,hct⟩
    exact Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp (hB.generates τ).small _ ho)
  have eq (l) (hsub : S l ⊆ S m) : c l = c m :=
    le_antisymm ((hmax m).2
      ((show SmallOn b κ (S l) (c l) from (hmax l).1).mono hsub))
      (le_of_not_gt (hmin _ (mem_range_self _)))
  have htop : c m = τ := by
    apply hup.eq_or_lt.resolve_right
    intro hlt
    obtain ⟨l,hl'⟩ := hl _ hlt
    obtain ⟨j,hj⟩ := hd m l
    have hx : SmallOn b κ (S j) (c m) := eq j (hj.trans inter_subset_left) ▸
      (show SmallOn b κ (S j) (c j) from (hmax j).1)
    obtain ⟨Y,hy,_,D,hD,_,hct⟩ := hx.fubini hr hp hu ht
    apply ultra_generator hr hprog (hB.generates (c m)) (hD.fubini _ (fun y : Y => hu y.val)) hct
    exact D.eventually_of_forall fun y => hl' y.val (hj (hy y.property)).2
  obtain ⟨j,hj⟩ := hd m l₀
  have hj' := (eq j (hj.trans inter_subset_left)).trans htop
  exact hj' ▸ (show SmallOn b κ (S j) (c j) from (hmax j).1).mono (hj.trans inter_subset_right)

end InfinitaryCombinatorics.PCF

/-!
# Turning an ideal limit into a small family of selectors

The height lower bound may depend on the site. The same inner
ultrafilter is used at every chosen graph. The outer ultrafilter
acts on a small index type; height and site quantifiers are not
assumed to commute.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {A I X : Type u} {a : A → Cardinal.{u}} {U : Ideal I}
  {κ τ : Cardinal.{u}} {T : Set A} {r : I → ℕ → A}
  {H : I → Set ℕ} {V : Ideal X} {g : I → ℕ} {f : X → I → ℕ}

/-- Take each selected height first as a function of the site. -/
def heightSum (U : Ideal I) (r : I → ℕ → A) (f : X → I → ℕ)
    (V : Ideal X) : Ideal A :=
  V.fubini fun x => U.pushforward (fun i => r i (f x i))

theorem heightSum_eventually {P : A → Prop} :
    (heightSum U r f V).Eventually P ↔
      V.Eventually fun x => U.Eventually fun i => P (r i (f x i)) := Iff.rfl

theorem heightSum_ultra (hu : U.IsUltrafilterDual) (hv : V.IsUltrafilterDual) :
    (heightSum U r f V).IsUltrafilterDual :=
  hv.fubini _ fun _ => hu.pushforward _

/-- On any prescribed cofinal traces, starting beyond an arbitrary
site-dependent threshold, a small family of choices already has
the correct iterated true cofinality. -/
theorem heightSum_of_generator_limit {B : Cardinal.{u} → Set A}
    (hk : ℵ₀ ≤ κ) (hT : #T ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hprog : ∀ i, #A < a i) (hB : JechSystem a B)
    (hu : U.IsUltrafilterDual)
    (hh : U.Eventually fun i => IsCofinal {n ∈ H i | r i n ∈ T ∩ B τ})
    (hl : ∀ ν < τ, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ H i → r i n ∉ B ν)
    (g : I → ℕ) :
    ∃ (X : Type u) (_ : #X ≤ κ) (f : X → I → ℕ) (V : Ideal X) (b : X → Cardinal.{u}),
      V.IsUltrafilterDual ∧
      (∀ x, g ≤ f x ∧ U.Eventually fun i => f x i ∈ H i ∧ r i (f x i) ∈ T ∩ B τ) ∧
      (∀ x, (b x).IsRegular ∧ HasTrueCofinality
        (frame a (U.pushforward fun i => r i (f x i))) (length (b x))) ∧
      HasTrueCofinality (frame b V) (length τ) ∧
      HasTrueCofinality (frame a (heightSum U r f V)) (length τ) := by
  classical
  let Z := {w : I → ℕ // U.Eventually fun i => w i ∈ H i ∧ r i (w i) ∈ T ∩ B τ}
  let S (l : I → ℕ) := {w : Z | l ≤ w.val}
  have hn (l) : (S l).Nonempty := by
    have he (i) : ∃ n ≥ l i, IsCofinal {m ∈ H i | r i m ∈ T ∩ B τ} →
        n ∈ H i ∧ r i n ∈ T ∩ B τ := by
      by_cases hi : IsCofinal {m ∈ H i | r i m ∈ T ∩ B τ}
      · obtain ⟨n,h,h'⟩ := hi (l i)
        exact ⟨n,h',fun _ => h⟩
      exact ⟨l i,le_rfl,fun hx => (hi hx).elim⟩
    choose w hw hw' using he
    exact ⟨⟨w,U.eventually_mono hh hw'⟩,hw⟩
  let D (w : Z) := U.pushforward (fun i => r i (w.val i))
  have hd (w) : (D w).IsUltrafilterDual := hu.pushforward _
  choose b hb ht using fun w => ultra_tcf_indexed hr (hd w)
  have he (w : Z) : (D w).Eventually (· ∈ T) :=
    U.eventually_mono w.property fun _ hi => hi.2.1
  have he' (w : Z) : (D w).Eventually (· ∈ (B τ)) :=
    U.eventually_mono w.property fun _ hi => hi.2.2
  have hx (ν) (hv : ν < τ) : ∃ l, ∀ w ∈ S l, (D w).Small (· ∈ (B ν)) := by
    let P (i) (m : ℕ) := ∀ n ≥ m, n ∈ H i → r i n ∉ B ν
    have hw (i) : ∃ m, (∃ z, P i z) → P i m := by
      by_cases hi : ∃ z, P i z
      · obtain ⟨z,hz⟩ := hi
        exact ⟨z,fun _ => hz⟩
      exact ⟨0,fun hz => (hi hz).elim⟩
    choose l hst using hw
    refine ⟨l,fun w hw => ?_⟩
    apply U.subset_small (U.eventually_and (hl ν hv) w.property)
    intro i hi h
    exact hst i h.1 _ (hw i) h.2.1 hi
  have hf := smallOn_of_generator_limit S hn
    (fun l m => ⟨l ⊔ m,fun w hw => sup_le_iff.mp (show l ⊔ m ≤ w.val from hw)⟩)
    hk hT hr hp hprog hB hd ht he he' hx g
  obtain ⟨Y,hy,hc,W,hW,h₁,h₂⟩ := hf.fubini hr hp hd ht
  exact ⟨Y,hc,fun w => w.val.val,W,fun w => b w.val,hW,
    fun w => ⟨hy w.property,w.val.property⟩,fun w => ⟨hb w.val,ht w.val⟩,h₁,h₂⟩

end InfinitaryCombinatorics.PCF

/-!
# Countably many graphs over the very same horizontal witness

The entries of a finite-row packet live on a countable support
regardless of the number of horizontal sites. Localization thus
gives countably many height functions; the ideal on the sites need
not be countably supported. Compare Sh:805, Theorem 2.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {H : I → Set ℕ} {g : I → ℕ} {f : X → I → ℕ} {V : Ideal X} {b : X → Cardinal.{u}}

/-- Countably many height graphs. Each graph is evaluated modulo
the given U; only the choice among the graphs uses V. -/
structure PacketGraphSum (k : I → Cardinal.{u}) (F : ℕ → Set I) (p : I → ℕ → I)
    (U : Ideal I) (H : I → Set ℕ) (g : I → ℕ) (τ : Cardinal.{u})
    (f : X → I → ℕ) (V : Ideal X) (b : X → Cardinal.{u}) : Prop where
  small : #X ≤ ℵ₀
  ultra : V.IsUltrafilterDual
  entry : ∀ x, g ≤ f x ∧ U.Eventually fun i =>
    f x i ∈ H i ∧ p i (f x i) ∈ F (f x i)
  graph : ∀ x, (b x).IsRegular ∧ HasTrueCofinality (frame (rowArray k)
    (U.pushforward fun i => packetCoord p i (f x i))) (length (b x))
  outer : HasTrueCofinality (frame b V) (length τ)
  total : HasTrueCofinality (frame (rowArray k) (heightSum U (packetCoord p) f V)) (length τ)

/-- The thinning and lower threshold are given after the choice of
the horizontal ultrafilter. The number of sites may be uncountable. -/
theorem FinitePacketMap.graph_sum (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hh : U.Eventually fun i => IsCofinal (H i)) (g : I → ℕ) :
    ∃ (X : Type u) (f : X → I → ℕ) (V : Ideal X) (b : X → Cardinal.{u}),
      PacketGraphSum k F p U H g τ f V b := by
  have hpr := rowArray_progressive hk hp
  have hhigh (z : I × ℕ) : ℵ₀ < rowArray k z := by
    rcases z with ⟨i,_|n⟩
    · exact (hk i).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hk i).trans_lt (lt_finStep_succ _ n)
  let J (i : I) := {n ∈ H i | p i n ∈ F n}
  have he := h.eventually hk hp hB hu hc ht
  have htail : U.Eventually fun i =>
      IsCofinal {n ∈ J i | packetCoord p i n ∈ packetIndex F univ ∩ B τ} := by
    apply U.eventually_mono (U.eventually_and hh he)
    rintro i ⟨hi,m,hm⟩ t
    obtain ⟨n,hn,ht'⟩ := hi (max t m)
    obtain ⟨h₁,h₂,_⟩ := hm n ((le_max_right _ _).trans ht')
    exact ⟨n,⟨⟨hn,h₁⟩,mem_iUnion₂.mpr ⟨n,mem_univ _,_,h₁,rfl⟩,h₂⟩,
      (le_max_left _ _).trans ht'⟩
  have hl (ν) (hv : ν < τ) : U.Eventually fun i =>
      ∃ m : ℕ, ∀ n ≥ m, n ∈ J i → packetCoord p i n ∉ B ν := by
    apply U.eventually_mono (rowTail_avoids (r := packetCoord p) hk hp hw hB hu ht
      (U.eventually_mono he (by
        rintro i ⟨m,hm⟩
        exact ⟨m,fun n hn => (hm n hn).2.2⟩)) hv)
    rintro i ⟨m,hm⟩
    exact ⟨m,fun n hn _ => hm n hn⟩
  obtain ⟨Y,hY,t,D,a,hd,hg,ha,hc',hf⟩ := heightSum_of_generator_limit le_rfl
    (le_aleph0_iff_set_countable.mpr (packetIndex_countable h.finite univ))
    (rowArray_regular hk) hhigh hpr hB hu htail hl g
  exact ⟨Y,t,D,a,hY,hd,fun y => ⟨(hg y).1,U.eventually_mono (hg y).2 fun _ hx => hx.1⟩,
    ha,hc',hf⟩

end InfinitaryCombinatorics.PCF

/-!
# When can every graph be kept in the same finite windows?

Divergence is modulo the horizontal ultrafilter, and is equivalent
to countable incompleteness. A common bound may vary by site.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {H : I → Set ℕ} {g : I → ℕ} {f : X → I → ℕ} {V : Ideal X} {b : X → Cardinal.{u}}

/-- Countable incompleteness expressed as an unbounded natural. -/
def HasHeightEscape (U : Ideal I) : Prop :=
  ∃ d : I → ℕ, ∀ m : ℕ, U.Eventually fun i => m ≤ d i

theorem HasHeightEscape.bound (h : HasHeightEscape U) (hs : #X ≤ ℵ₀) (f : X → I → ℕ) :
    ∃ G : I → ℕ, ∀ x, U.Eventually fun i => f x i ≤ G i := by
  classical
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨fun _ => 0,fun x => isEmptyElim x⟩
  | inr he =>
    letI := he
    letI := mk_le_aleph0_iff.mp hs
    obtain ⟨d,hd⟩ := h
    obtain ⟨e,he⟩ := exists_surjective_nat X
    choose G hG using fun i => ((finite_le_nat (d i)).image (fun n => f (e n) i)).exists_le
    refine ⟨G,fun x => ?_⟩
    obtain ⟨n,rfl⟩ := he x
    exact U.eventually_mono (hd n) fun i hi => hG i _ ⟨n,hi,rfl⟩

/-- A bounded family of graphs witnessing this packet forces
a divergent natural. No bound independent of the site is possible:
the union of finitely many levels contains only finitely many
coordinates and none has value τ. -/
theorem PacketGraphSum.window_iff (hs : PacketGraphSum k F p U H g τ f V b)
    (h : FinitePacketMap k C τ B F p) (hk : ∀ i, ℵ₀ ≤ k i)
    (hu : U.IsUltrafilterDual) :
    (∃ G : I → ℕ, ∀ x, U.Eventually fun i => f x i ≤ G i) ↔ HasHeightEscape U := by
  refine ⟨?_,fun he => he.bound hs.small f⟩
  rintro ⟨G,hG⟩
  refine ⟨G,fun m => ?_⟩
  by_contra hn
  have hl : U.Eventually fun i => G i < m := by
    have h' := (hu.small_or_compl_small (fun i => m ≤ G i)).resolve_right hn
    exact U.subset_small h' fun i hi => le_of_not_gt hi
  let T := packetIndex F (Iio m)
  have hfin : T.Finite :=
    (finite_lt_nat m).biUnion (fun n _ => (h.finite n).image (fun j => (j,n+1)))
  have hv := heightSum_ultra (r := packetCoord p) (f := f) hu hs.ultra
  have he : (heightSum U (packetCoord p) f V).Eventually (· ∈ T) := by
    apply heightSum_eventually.mpr
    apply V.eventually_of_forall
    intro x
    apply U.eventually_mono (U.eventually_and (hs.entry x).2 (U.eventually_and (hG x) hl))
    exact fun i hi => mem_iUnion₂.mpr
      ⟨f x i,hi.2.1.trans_lt hi.2.2,_,hi.1.2,rfl⟩
  have ho : OnSupport (rowArray k) T τ :=
    ⟨_,hv,fun hh => hv.not_small_and_compl_small (· ∈ T) ⟨hh,he⟩,hs.total⟩
  letI := hfin.to_subtype
  obtain ⟨⟨z,hz⟩,hz'⟩ := (finite_possible_iff _
    (fun z : T => rowArray_regular hk z.val) _).mp
    ((possible_restrict_iff (rowArray_regular hk) T).mpr ho)
  obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hz
  exact (h.label n j hj).2.1.ne hz'

end InfinitaryCombinatorics.PCF

/-!
# Countable graph sums at a missing ω+1 label

This is a consequence of failure in the setting of Sh:805, Theorem
2.7, not an assertion that failure is possible or ruled out.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {k a : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {H : I → Set ℕ} {g : I → ℕ} {f : X → I → ℕ} {V : Ideal X} {b : X → Cardinal.{u}}

/-- The inner values are actual true cofinalities over the initially
specified horizontal ultrafilter, not just numbers from a larger spectrum. -/
theorem PacketGraphSum.graph_product (hs : PacketGraphSum k F p U H g τ f V b)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hu : U.IsUltrafilterDual) (x : X) :
    HasTrueCofinality (frame (fun i => finStep (k (p i (f x i))) (f x i + 1)) U)
      (length (b x)) := by
  let r (i : I) := packetCoord p i (f x i)
  have hr := rowArray_regular hk
  obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed (fun i => hr (r i)) hu
  have hf (z) : #{i // r i = z} < rowArray k z := by
    apply (mk_subtype_le _).trans_lt
    rcases z with ⟨i,_|n⟩
    · exact (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp i).trans (lt_finStep_succ _ n)
  have h' := tcf_pushforward_of_small_fibres r (fun _ => rfl) hr hf hu.1 hν hc
  exact unique_tcf _ h' (hs.graph x).2 ▸ hc

/-- A countably supported witness of a non-coordinate label is
automatically countably incomplete. -/
theorem HasHeightEscape.of_countable {T : Set I} (hc : T.Countable)
    (he : U.Eventually (· ∈ T)) (hr : ∀ i, (a i).IsRegular) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame a U) (length τ)) (hτ : τ ∉ range a) :
    HasHeightEscape U := by
  classical
  letI := hc.to_subtype
  obtain ⟨e,hi⟩ := Countable.exists_injective_nat T
  let d (i : I) := if h : i ∈ T then e ⟨i,h⟩ else 0
  refine ⟨d,fun n => ?_⟩
  by_contra hn
  have hl : U.Eventually fun i => d i < n :=
    U.subset_small ((hu.small_or_compl_small (fun i => n ≤ d i)).resolve_right hn)
      fun i h => le_of_not_gt h
  let S := Subtype.val '' (e ⁻¹' Iio n)
  have hs : U.Eventually (· ∈ S) := by
    apply U.eventually_mono (U.eventually_and he hl)
    rintro i ⟨h,h'⟩
    have hi' : i ∈ T := h
    unfold d at h'
    rw [dif_pos hi'] at h'
    exact ⟨⟨i,hi'⟩,h',rfl⟩
  have ho : OnSupport a S τ :=
    ⟨U,hu,fun h => hu.not_small_and_compl_small _ ⟨h,hs⟩,ht⟩
  have hfin : S.Finite := ((finite_lt_nat n).preimage hi.injOn).image _
  letI := hfin.to_subtype
  obtain ⟨z,hz⟩ := (finite_possible_iff _ (fun x : S => hr x.val) _).mp
    ((possible_restrict_iff hr S).mpr ho)
  exact hτ ⟨z.val,hz⟩

variable {δ μ : Cardinal.{u}} {c : Point δ → Cardinal.{u}}

/-- The club, label and packet are common to every true witness and
every subsequent choice of the surviving heights and lower bound. -/
theorem FiniteRowClub.graph_sums_of_failure (hf : FiniteRowClub c μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < c i)
    (hg : StrictMono c) (hc : ContinuousBelow c)
    (he : ∀ ξ < μ, ∃ i, ξ < c i)
    (hw : ∀ i, pseudopower (omegaStep (c i)) = Order.succ (omegaStep (c i)))
    (hbad : ¬ OmegaOneClub c μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (c j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (c j))) ∧
      ∃ B F p, JechSystem (rowArray c) B ∧ FinitePacketMap c E τ B F p ∧
        ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually (· ∈ E) →
          HasTrueCofinality (frame (fun j => Order.succ (omegaStep (c j))) U) (length τ) →
          ∀ H : Point δ → Set ℕ, (U.Eventually fun i => IsCofinal (H i)) →
            ∀ g : Point δ → ℕ, ∃ (Y : Type u) (f : Y → Point δ → ℕ)
              (V : Ideal Y) (b : Y → Cardinal.{u}),
              PacketGraphSum c F p U H g τ f V b ∧
              ((∃ G : Point δ → ℕ, ∀ y, U.Eventually fun i => f y i ≤ G i) ↔
                HasHeightEscape U) ∧
              (δ = Order.succ ℵ₀ →
                ∃ G : Point δ → ℕ, ∀ y, U.Eventually fun i => f y i ≤ G i) := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,h⟩ :=
    hf.prescribed_packet_of_failure hd hu hk hg hc he hw hbad hA
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,fun U hU hC hτ H hH g => ?_⟩
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨Y,f,V,b,hs⟩ := hm.graph_sum h0 hp hw hB hU hC hτ hH g
  refine ⟨Y,f,V,b,hs,hs.window_iff hm h0 hU,fun hδ => ?_⟩
  obtain ⟨_,t,_,_,_,_,_,_,_,hl,_⟩ := h U hU hC hτ
  have ht' : (Iio t).Countable := le_aleph0_iff_set_countable.mp
    (Order.le_of_lt_succ ((initial_small t).trans_eq hδ))
  exact (hs.window_iff hm h0 hU).mpr (HasHeightEscape.of_countable ht' hl
    (fun i => isRegular_succ ((h0 i).trans (lt_omegaStep _).le)) hU hτ hmiss)

end InfinitaryCombinatorics.PCF
