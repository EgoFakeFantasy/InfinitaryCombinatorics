import InfinitaryCombinatorics.Invariants.Classical
import InfinitaryCombinatorics.PCF.Sh805.AdjacentClub

/-!
# Full vertical tails with site-dependent cutoffs

The same site law is used to test an entire slab of heights. This
is not a scale just along a graph or on a Fubini ultrafilter. The
threshold may be different at each site.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {r : I → ℕ → A} {K U : Ideal I}
  {d g : I → ℕ} {P : I → Prop}

/-- The final segment of each column above d, modulo K-small sets of sites. -/
def heightSlab (K : Ideal I) (r : I → ℕ → A) (d : I → ℕ) : Ideal A where
  Small S := K.Eventually fun i => ∀ n ≥ d i, ¬ S (r i n)
  empty_small := K.eventually_of_forall fun _ _ _ h => h
  subset_small := by
    intro _ _ ht hs
    exact K.eventually_mono ht fun _ hi n hn h => hi n hn (hs _ h)
  union_small := by
    intro _ _ hs ht
    refine K.eventually_mono (K.eventually_and hs ht) ?_
    rintro _ hi n hn (h|h)
    · exact hi.1 n hn h
    exact hi.2 n hn h

theorem heightSlab.proper (hk : K.IsProper) : (heightSlab K r d).IsProper :=
  fun h => hk.not_eventually_of_forall_not (fun _ hi => hi _ le_rfl trivial) h

theorem heightSlab.graph (hl : K.Le U) (hg : U.Eventually fun i => d i ≤ g i) :
    (heightSlab K r d).Le (heightLaw U r g) :=
  fun S hs => U.subset_small (U.eventually_mono
    (U.eventually_and (hl _ hs : U.Eventually fun i => ∀ n ≥ d i, ¬ S (r i n)) hg)
    fun _ h => h.1 _ h.2) fun _ hi hn => hn hi

theorem heightSlab.mono (hl : K.Eventually fun i => d i ≤ g i) :
    (heightSlab K r d).Le (heightSlab K r g) :=
  fun _ hs => K.eventually_mono (K.eventually_and hs hl)
    fun _ h n hn => h.1 n (h.2.trans hn)

theorem heightSlab.profile {Z : Set A}
    (hp : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
      V.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, r i n ∉ Z) :
    ∃ f, (heightSlab K r f).Small (· ∈ Z) := by
  classical
  have h (i : I) : ∃ m : ℕ, (∃ l : ℕ, ∀ n ≥ l, r i n ∉ Z) → ∀ n ≥ m, r i n ∉ Z := by
    by_cases he : ∃ l : ℕ, ∀ n ≥ l, r i n ∉ Z
    · exact ⟨he.choose,fun _ => he.choose_spec⟩
    exact ⟨0,fun he' => (he he').elim⟩
  choose f hf using h
  exact ⟨f,K.eventually_mono (descend hp) hf⟩

/-- If a set is positive on a full slab, one graph through it is
visible on some ultrafilter extending the original site law. -/
theorem heightSlab.select {Z : Set A} (he : ¬ (heightSlab K r d).Small (· ∈ Z)) :
    ∃ (V : Ideal I) (g : I → ℕ), V.IsUltrafilterDual ∧ K.Le V ∧
      (V.Eventually fun i => d i ≤ g i) ∧ (heightLaw V r g).Eventually (· ∈ Z) := by
  classical
  let H (i : I) := ∃ m ≥ d i, r i m ∈ Z
  have h (i : I) : ∃ m, H i → d i ≤ m ∧ r i m ∈ Z := by
    by_cases hh : H i
    · exact ⟨hh.choose,fun _ => hh.choose_spec⟩
    exact ⟨0,fun h' => (hh h').elim⟩
  choose g hg using h
  have hn : ¬ K.Small H := by
    intro h'
    apply he
    exact K.eventually_mono (P := fun i => ¬ H i)
      (K.subset_small h' fun _ hi => not_not.mp hi) fun _ hi n hn hb => hi ⟨n,hn,hb⟩
  obtain ⟨V,hv,hl,hH⟩ := (SetIdeal.positive_iff_ultra K {i | H i}).mp hn
  exact ⟨V,g,hv,hl,V.eventually_mono hH fun _ hi => (hg _ hi).1,
    V.eventually_mono hH fun _ hi => (hg _ hi).2⟩

end InfinitaryCombinatorics.PCF

/-!
# The least active label above any specified cutoff

Activity means that the entire slab sees a generator on a
positive set. It can be tested by an actual graph. In particular,
if there is no tail scale, every lower screen in the argument
is itself a true cofinality, not merely an upper estimate.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {r : I → ℕ → A} {K : Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {τ ν : Cardinal.{u}} {d g : I → ℕ}

structure SlabBasis (a : A → Cardinal.{u}) (r : I → ℕ → A)
    (K : Ideal I) (B : Cardinal.{u} → Set A) (τ : Cardinal.{u}) : Prop where
  proper : K.IsProper
  regular : ∀ x, (a x).IsRegular
  prog : ∀ x, #A < a x
  generates : JechSystem a B
  traps : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V → HeightTrap a r V B τ

structure SlabMinimum (K : Ideal I) (r : I → ℕ → A) (B : Cardinal.{u} → Set A)
    (d : I → ℕ) (ν : Cardinal.{u}) : Prop where
  active : ¬ (heightSlab K r d).Small (· ∈ (B ν))
  least : ∀ ρ < ν, (heightSlab K r d).Small (· ∈ (B ρ))

theorem SlabBasis.low (h : SlabBasis a r K B τ) (hν : ν < τ) :
    ∃ d, (heightSlab K r d).Small (· ∈ (B ν)) :=
  heightSlab.profile fun V hv hl => (h.traps V hv hl).avoid ν hν

theorem SlabBasis.minimum (h : SlabBasis a r K B τ)
    (hn : ¬ ∃ g, HasTrueCofinality (frame a (heightSlab K r g)) (length τ))
    (d : I → ℕ) :
    ∃ ν < τ, SlabMinimum K r B d ν := by
  classical
  let X := {ρ | ¬ (heightSlab K r d).Small (· ∈ (B ρ))}
  have he : ∃ ρ ∈ X, ρ < τ := by
    by_contra hh
    obtain ⟨g,hg⟩ := heightSlab.profile (r := r) (Z := (B τ)ᶜ) (K := K)
      (fun V hv hl => V.eventually_mono (h.traps V hv hl).enter (by
        rintro i ⟨m,hm⟩
        exact ⟨m,fun n hn' hi => hi (hm n hn')⟩))
    let K' := heightSlab K r (fun i => max (d i) (g i))
    have hd : (heightSlab K r d).Le K' :=
      heightSlab.mono (K.eventually_of_forall fun _ => le_max_left _ _)
    have hl : (heightSlab K r g).Le K' :=
      heightSlab.mono (K.eventually_of_forall fun _ => le_max_right _ _)
    apply hn
    refine ⟨_,((h.generates.generates τ).tcf_of_eventually
      h.regular h.prog (show K'.IsProper from heightSlab.proper h.proper) ?_ (hl _ hg)).2⟩
    apply h.generates.below_of_avoids h.regular h.prog
    exact fun ρ hρ => hd _ (not_not.mp fun h' => hh ⟨ρ,h',hρ⟩)
  obtain ⟨ρ,hρ,hρ'⟩ := he
  obtain ⟨ν,hν,hmin⟩ := wellFounded_lt.has_min X ⟨ρ,hρ⟩
  exact ⟨ν,(le_of_not_gt (hmin ρ hρ)).trans_lt hρ',hν,
    fun ξ hξ => not_not.mp fun h' => hmin ξ h' hξ⟩

theorem SlabMinimum.graph (h : SlabMinimum K r B d ν) (hb : SlabBasis a r K B τ) :
    ∃ (V : Ideal I) (g : I → ℕ), V.IsUltrafilterDual ∧ K.Le V ∧
      (V.Eventually fun i => d i ≤ g i) ∧
      HasTrueCofinality (frame a (heightLaw V r g)) (length ν) := by
  obtain ⟨V,g,hv,hl,hg,he⟩ := heightSlab.select h.active
  refine ⟨V,g,hv,hl,hg,((hb.generates.generates ν).tcf_of_eventually hb.regular hb.prog
    (hv.pushforward (fun i => r i (g i))).1 ?_ he).2⟩
  apply hb.generates.below_of_avoids hb.regular hb.prog
  exact fun ρ hρ => heightSlab.graph hl hg _ (h.least ρ hρ)

theorem SlabMinimum.mono {ρ : Cardinal.{u}} (h : SlabMinimum K r B d ν)
    (h' : SlabMinimum K r B g ρ) (hl : K.Eventually fun i => d i ≤ g i) : ν ≤ ρ :=
  le_of_not_gt fun hn => h'.active (heightSlab.mono hl _ (h.least ρ hn))

end InfinitaryCombinatorics.PCF

/-!
# A monotone system of genuine graph values below the missing slab scale

The lower end of the search is an arbitrary function on sites.
The extension V may depend on this function; the original site
ideal K and the ambient array a remain fixed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {r : I → ℕ → A} {K : Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {τ ν : Cardinal.{u}} {d g : I → ℕ}

/-- `b d` is the least active label on the entire slab above
`d ⊔ floor`. A graph with that cofinality is chosen on a legal
extension `V d` of the site ideal. -/
structure SlabAscent (a : A → Cardinal.{u}) (r : I → ℕ → A) (K : Ideal I)
    (B : Cardinal.{u} → Set A) (τ : Cardinal.{u}) (b : (I → ℕ) → Cardinal.{u})
    (V : (I → ℕ) → Ideal I) (f : (I → ℕ) → I → ℕ) : Prop where
  basis : SlabBasis a r K B τ
  lower : ∀ d, b d < τ
  minimum : ∃ floor : I → ℕ, ∀ d, SlabMinimum K r B (d ⊔ floor) (b d)
  ultra : ∀ d, (V d).IsUltrafilterDual
  extendsSite : ∀ d, K.Le (V d)
  high : ∀ d, (V d).Eventually fun i => d i ≤ f d i
  visible : ∀ d, (heightLaw (V d) r (f d)).Eventually (· ∈ (B τ))
  realises : ∀ d, HasTrueCofinality (frame a (heightLaw (V d) r (f d))) (length (b d))

theorem SlabBasis.alternatives (h : SlabBasis a r K B τ) :
    (∃ d, HasTrueCofinality (frame a (heightSlab K r d)) (length τ)) ∨
    ∃ b V f, SlabAscent a r K B τ b V f := by
  classical
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨z,hz⟩ := heightSlab.profile (r := r) (Z := (B τ)ᶜ) (K := K)
    (fun V hv hl => V.eventually_mono (h.traps V hv hl).enter (by
      rintro i ⟨m,hm⟩
      exact ⟨m,fun n hn' hi => hi (hm n hn')⟩))
  choose b hlo hm using fun d => h.minimum hn (d ⊔ z)
  choose V f hv hl hg ht using fun d => (hm d).graph h
  refine ⟨b,V,f,h,hlo,⟨z,hm⟩,hv,hl,?_,?_,ht⟩
  · exact fun d => (V d).eventually_mono (hg d) fun _ hi => (le_max_left _ _).trans hi
  intro d
  exact heightSlab.graph (r := r) (hl d)
    ((V d).eventually_mono (hg d) fun _ hi => (le_max_right _ _).trans hi) _ hz

variable {b : (I → ℕ) → Cardinal.{u}} {V : (I → ℕ) → Ideal I} {f : (I → ℕ) → I → ℕ}

theorem SlabAscent.monotone (h : SlabAscent a r K B τ b V f)
    (hle : K.Eventually fun i => d i ≤ g i) : b d ≤ b g := by
  obtain ⟨z,hz⟩ := h.minimum
  exact (hz d).mono (hz g) (K.eventually_mono hle fun _ hi => max_le_max hi le_rfl)

theorem SlabAscent.grows (h : SlabAscent a r K B τ b V f) (d : I → ℕ) :
    ∃ g, b d < b g := by
  obtain ⟨g,hg⟩ := h.basis.low (h.lower d)
  refine ⟨d ⊔ g,lt_of_le_of_ne (h.monotone (K.eventually_of_forall
    fun i => le_max_left (d i) (g i))) ?_⟩
  intro e
  obtain ⟨z,hz⟩ := h.minimum
  apply (hz (d ⊔ g)).active
  rw [← e]
  exact heightSlab.mono (K.eventually_of_forall fun i =>
    (le_max_right (d i) (g i)).trans (le_max_left _ (z i))) _ hg

theorem SlabAscent.regular (h : SlabAscent a r K B τ b V f) (d : I → ℕ) :
    (b d).IsRegular := by
  obtain ⟨ν,hν,ht⟩ := ultra_tcf_indexed h.basis.regular
    ((h.ultra d).pushforward (fun i => r i (f d i)))
  exact unique_tcf _ ht (h.realises d) ▸ hν

end InfinitaryCombinatorics.PCF

/-!
# Recovering the terminal value from every dominating subfamily

The quantifier is over cofinal sets for the original partial order
modulo K. A cofinal set of values alone is not assumed to dominate
in the order on functions.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {r : I → ℕ → A} {K : Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {τ ν : Cardinal.{u}} {d g : I → ℕ}

variable {b : (I → ℕ) → Cardinal.{u}} {V : (I → ℕ) → Ideal I} {f : (I → ℕ) → I → ℕ}
  {κ : Cardinal.{u}} {T : Set A}

theorem SlabAscent.captures (h : SlabAscent a r K B τ b V f)
    (hk : ℵ₀ ≤ κ) (hp : ∀ x, κ < a x) (hT : #T ≤ κ)
    (ht : K.Eventually fun i => ∀ n, r i n ∈ T)
    (S : Set (I → ℕ)) (hc : ∀ d : I → ℕ, ∃ g ∈ S, K.Eventually fun i => d i ≤ g i) :
    SmallOn b κ S τ := by
  let W (d : I → ℕ) := {g ∈ S | K.Eventually fun i => d i ≤ g i}
  let U (d) := heightLaw (V d) r (f d)
  have hw (d) : (W d).Nonempty := by
    obtain ⟨g,hg,hle⟩ := hc d
    exact ⟨g,hg,hle⟩
  have hd (x y) : ∃ z, W z ⊆ W x ∩ W y :=
    ⟨x ⊔ y,fun _ p => ⟨⟨p.1,K.eventually_mono p.2 fun _ hi => (le_max_left _ _).trans hi⟩,
      p.1,K.eventually_mono p.2 fun _ hi => (le_max_right _ _).trans hi⟩⟩
  have hl (ν) (hν : ν < τ) : ∃ d, ∀ g ∈ W d, (U g).Small (· ∈ (B ν)) := by
    obtain ⟨d,hd'⟩ := h.basis.low hν
    exact ⟨d,fun g hg => heightSlab.graph (h.extendsSite g) (h.high g) _
      (heightSlab.mono hg.2 _ hd')⟩
  have hu (d) : (U d).Eventually (· ∈ T) :=
    (V d).eventually_mono (P := fun i => ∀ n, r i n ∈ T)
      (h.extendsSite d _ ht) fun _ hi => hi _
  exact (smallOn_of_generator_limit W hw hd hk hT h.basis.regular hp h.basis.prog
    h.basis.generates (V := U) (fun d => (h.ultra d).pushforward _)
    h.realises hu h.visible hl (fun _ => 0)).mono fun _ hi => hi.1

end InfinitaryCombinatorics.PCF

/-!
# Cofinality of the slab minima

A monotone cofinal image of the order of thresholds modulo a
Fréchet ladder has regular cofinality in [𝔟,𝔡]. The two classical
invariants are lifted from the universe of the real numbers.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {e : ℕ → I} {θ : Cardinal.{u}}
  {b : (I → ℕ) → Cardinal.{u}} {v : Point θ → I → ℕ}

theorem ladder_height_le (he : Function.Injective e) (g : I → ℕ) (f : ℕ → ℕ)
    (hg : Invariants.EventuallyLE (g ∘ e) f) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun i => g i ≤ f (Function.invFun e i) := by
  obtain ⟨n,hn⟩ := hg
  apply (Ideal.finiteSet_small_iff _).mpr
  apply (finite_lt_nat n).subset
  intro m hm
  change m < n
  refine lt_of_not_ge fun h => hm ?_
  change g (e m) ≤ f (Function.invFun e (e m))
  rw [Function.leftInverse_invFun he m]
  exact hn m h

theorem ladder_width_bounds (he : Function.Injective e)
    (hm : ∀ d g, (((Ideal.finiteSet ℕ).pushforward e).Eventually fun i => d i ≤ g i) →
      b d ≤ b g)
    (hθ : θ.IsRegular) (hs : StrictMono (b ∘ v)) (hc : ∀ d, ∃ x, b d < b (v x)) :
    lift.{u} Invariants.boundingNumber ≤ θ ∧ θ ≤ lift.{u} Invariants.dominatingNumber := by
  classical
  constructor
  · let f (x) := v x ∘ e
    have hn : ¬ ∃ g, ∀ w ∈ range f, Invariants.EventuallyLE w g := by
      rintro ⟨g,hg⟩
      obtain ⟨x,hx⟩ := hc (g ∘ Function.invFun e)
      exact hx.not_ge (hm _ _ (ladder_height_le he (v x) g (hg _ (mem_range_self _))))
    have hb : Invariants.boundingNumber ≤ #(range f) :=
      csInf_le' ⟨range f,hn,rfl⟩
    have hl : lift.{u} #(range f) ≤ #(Point θ) := by simpa using mk_range_le_lift (f := f)
    exact (lift_le.mpr hb).trans (hl.trans_eq (mk_ord_toType _))
  obtain ⟨D,hd,hD⟩ := Invariants.exists_minimum_dominating
  choose x hx using fun f : D => hc (f.val ∘ Function.invFun e)
  have hco : IsCofinal (range x) := by
    intro y
    obtain ⟨f,hf,h⟩ := hd (v y ∘ e)
    refine ⟨x ⟨f,hf⟩,mem_range_self _,(hs.lt_iff_lt.mp ?_).le⟩
    exact (hm _ _ (ladder_height_le he (v y) f h)).trans_lt (hx _)
  have hl : #(range x) ≤ lift.{u} #D := by simpa using mk_range_le_lift (f := x)
  rw [← hD]
  exact ((Ordinal.cof_toType _).trans hθ.cof_ord).symm.trans_le ((Order.cof_le hco).trans hl)

end InfinitaryCombinatorics.PCF

/-!
# A cofinal family of lower true cofinalities

Every value is witnessed by an actual graph over a legal
extension of the same Fréchet trace. Only these extensions,
not the definition of the array, may vary along the sequence.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {r : I → ℕ → A} {K : Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {τ ν : Cardinal.{u}} {d g : I → ℕ}

variable {b : (I → ℕ) → Cardinal.{u}} {V : (I → ℕ) → Ideal I} {f : (I → ℕ) → I → ℕ}
  {e : ℕ → I}

theorem SlabAscent.cut
    (h : SlabAscent a r ((Ideal.finiteSet ℕ).pushforward e) B τ b V f)
    (he : Function.Injective e) :
    ∃ (θ χ : Cardinal.{u}) (_ : θ.IsRegular) (v : Point θ → I → ℕ),
      lift.{u} Invariants.boundingNumber ≤ θ ∧ θ ≤ lift.{u} Invariants.dominatingNumber ∧
      χ.ord.cof = θ ∧ χ ≤ τ ∧ StrictMono (b ∘ v) ∧ Factors (b ∘ v) χ ∧
      ∀ d, ∃ x, b d < b (v x) := by
  obtain ⟨θ,hθ,v,hs,hc⟩ := cofinal_minima b h.lower h.grows
  obtain ⟨hb,hd⟩ := ladder_width_bounds he (fun _ _ => h.monotone) hθ hs hc
  letI := point_nonempty hθ
  letI := Cardinal.noMaxOrder hθ.aleph0_le
  let χ := ⨆ x, (b ∘ v) x
  have hl (i) : (b ∘ v) i < χ := by
    obtain ⟨j,hj⟩ := exists_gt i
    exact (hs hj).trans_le (le_ciSup Cardinal.bddAbove_of_small j)
  have hu (ν) (hν : ν < χ) : ∃ i, ν < (b ∘ v) i := by
    by_contra! hn
    exact hν.not_ge (ciSup_le hn)
  have ht := (cof_ord_of_cardinal_sequence hs hl hu).trans
    ((Ordinal.cof_toType _).trans hθ.cof_ord)
  refine ⟨θ,χ,hθ,v,hb,hd,ht,ciSup_le (fun i => (h.lower (v i)).le),hs,
    ⟨fun i => h.regular (v i),hl,?_⟩,hc⟩
  intro ν hν
  obtain ⟨i,hi⟩ := hu ν hν
  exact ⟨i,fun j hj => hi.trans_le (hs.monotone hj)⟩

end InfinitaryCombinatorics.PCF

/-!
# The smaller countably cofinal cuts generated by a cofinal screen

The graph cofinalities are not assumed monotone on a list of sites,
and their total number can exceed the progressive width. Only a
countably supported subfamily is used for each local computation.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X : Type u} {c : X → Cardinal.{u}} {τ χ ξ : Cardinal.{u}} {S : Set X}

/-- Countably supported cofinality witnesses below a limit of
uncountable cofinality force an ordinary pp computation strictly
below that limit. -/
theorem SmallOn.countable_limit (h : SmallOn c ℵ₀ S τ)
    (hr : ∀ x, (c x).IsRegular) (hp : ∀ x, ℵ₀ < c x)
    (hc : ℵ₀ < χ.ord.cof) (ht : χ ≤ τ)
    (hb : ∀ x ∈ S, ξ < c x ∧ c x < χ) :
    ∃ ν, ξ < ν ∧ ν < χ ∧ ν.IsSingular ∧ ν.ord.cof = ℵ₀ ∧
      FactorLimit (fun y : S => c y.val) ν ∧ Represented ν ℵ₀ τ ∧ τ ≤ pseudopower ν := by
  obtain ⟨Y,hy,hY,ho⟩ := h
  let d (i : Y) := c i.val
  have hd (i) : (d i).IsRegular := hr _
  have hp' (i) : #Y < d i := hY.trans_lt (hp _)
  have ho' : Possible d τ := (possible_restrict_iff hr Y).mpr ho
  rcases ((completePossible_aleph0_iff hd).mpr ho').coordinate_or_limit hd hp' with
      ⟨i,hi⟩ | ⟨ν,hl,hg⟩
  · exact ((hb i.val (hy i.property)).2.trans_le ht).ne hi |>.elim
  obtain ⟨i,_,hi⟩ := hl.2 _ hl.1
  have hv : ν < χ := by
    have hm : (⨆ i, d i) < χ := iSup_lt_of_lt_cof_ord (hY.trans_lt hc)
      (fun i => (hb i.val (hy i.property)).2)
    by_contra! hh
    obtain ⟨j,hj,_⟩ := hl.2 _ (hm.trans_le hh)
    exact hj.not_ge (le_ciSup Cardinal.bddAbove_of_small j)
  have hn := hl.singular hd hp'
  have he : ν.ord.cof = ℵ₀ := le_antisymm (hl.cof_le.trans hY)
    (isRegular_cof (isSuccLimit_ord hn.aleph0_le)).aleph0_le
  have hw := (hg.mono (Order.succ_le_succ hY) le_rfl).represented
  refine ⟨ν,(hb i.val (hy i.property)).1.trans hi,hv,hn,he,⟨hl.1,?_⟩,hw,?_⟩
  · intro ζ hζ
    obtain ⟨j,hj,hj'⟩ := hl.2 _ hζ
    exact ⟨⟨j.val,hy j.property⟩,hj,hj'⟩
  rw [pseudopower,he]
  exact le_csSup (s := {ρ | Represented ν ℵ₀ ρ})
    ⟨ν ^ ℵ₀,fun _ hl' => (Represented.bounds hl').2⟩ hw

variable {I A : Type u} {r : I → ℕ → A} {K : Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {b : (I → ℕ) → Cardinal.{u}} {V : (I → ℕ) → Ideal I} {f : (I → ℕ) → I → ℕ}
  {θ : Cardinal.{u}} {v : Point θ → I → ℕ} {T : Set A}

theorem SlabAscent.singulars (h : SlabAscent a r K B τ b V f)
    (hp : ∀ x, ℵ₀ < a x) (hT : #T ≤ ℵ₀)
    (ht : K.Eventually fun i => ∀ n, r i n ∈ T)
    (hc : ℵ₀ < χ.ord.cof) (hχ : χ ≤ τ) (ha : Factors (b ∘ v) χ)
    (hs : ∀ d, ∃ x, b d < b (v x)) (hξ : ξ < χ)
    (S : Set (I → ℕ)) (hS : ∀ d : I → ℕ, ∃ g ∈ S, K.Eventually fun i => d i ≤ g i) :
    ∃ ν, ξ < ν ∧ ν < χ ∧ ν.IsSingular ∧ ν.ord.cof = ℵ₀ ∧
      FactorLimit (fun y : S => b y.val) ν ∧ Represented ν ℵ₀ τ ∧ τ ≤ pseudopower ν := by
  have hw (d) : ℵ₀ < b d := by
    have hv : Possible a (b d) := ⟨h.regular d,_,(h.ultra d).pushforward _,h.realises d⟩
    obtain ⟨x,hx⟩ := hv.lower h.basis.regular
    exact (hp x).trans_le hx
  obtain ⟨x,hx⟩ := ha.tend _ hξ
  let Y := {d ∈ S | ξ < b d}
  have hy : ∀ d : I → ℕ, ∃ g ∈ Y, K.Eventually fun i => d i ≤ g i := by
    intro d
    obtain ⟨g,hg,hg'⟩ := hS (d ⊔ v x)
    exact ⟨g,⟨hg,(hx x le_rfl).trans_le (h.monotone (K.eventually_mono hg'
      fun _ hi => (le_max_right _ _).trans hi))⟩,
      K.eventually_mono hg' fun _ hi => (le_max_left _ _).trans hi⟩
  obtain ⟨ν,hl,hu,hn,he,hlim,hrep,hpp⟩ :=
    (h.captures le_rfl hp hT ht Y hy).countable_limit h.regular hw hc hχ
      (ξ := ξ) (fun d hd => ⟨hd.2,by
        obtain ⟨y,hy'⟩ := hs d
        exact hy'.trans (ha.below y)⟩)
  refine ⟨ν,hl,hu,hn,he,⟨hlim.1,?_⟩,hrep,hpp⟩
  intro ζ hζ
  obtain ⟨d,hd,hd'⟩ := hlim.2 _ hζ
  exact ⟨⟨d.val,d.property.1⟩,hd,hd'⟩

end InfinitaryCombinatorics.PCF

/-!
# The whole-slab alternative on a synchronized terminal ladder

All rows here are genuine finite successors, not just formal
coordinates of a progressive array. Every dominating family
of cutoffs detects singulars with the actual terminal value in
their countable representation spectrum.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {e : ℕ → I} {B : Cardinal.{u} → Set (I × ℕ)}

/-- Either the whole slab has a τ-scale modulo finite sites, or
there is a cofinal family of genuine lower values, of cofinality
in [𝔟,𝔡], with large ordinary pp arbitrarily high below their supremum. -/
def RawSlabAlternative (k : I → Cardinal.{u}) (e : ℕ → I)
    (B : Cardinal.{u} → Set (I × ℕ)) (τ : Cardinal.{u}) : Prop :=
  let K := (Ideal.finiteSet ℕ).pushforward e
  let r := fun i : I => fun n : ℕ => (i,n+1)
  (∃ d, HasTrueCofinality (frame (rowArray k) (heightSlab K r d)) (length τ)) ∨
  ∃ b V f, SlabAscent (rowArray k) r K B τ b V f ∧
    (∀ d, HasTrueCofinality (frame (pairedRow k (f d)) (V d)) (length (b d))) ∧
    ∃ (θ χ : Cardinal.{u}) (_ : θ.IsRegular) (v : Point θ → I → ℕ),
      lift.{u} Invariants.boundingNumber ≤ θ ∧ θ ≤ lift.{u} Invariants.dominatingNumber ∧
      χ.ord.cof = θ ∧ χ ≤ τ ∧ StrictMono (b ∘ v) ∧ Factors (b ∘ v) χ ∧
      (∀ d, ∃ x, b d < b (v x)) ∧
      ∀ S : Set (I → ℕ), (∀ d : I → ℕ, ∃ g ∈ S, K.Eventually fun i => d i ≤ g i) →
        SmallOn b ℵ₀ S τ ∧ ∀ ξ < χ, ∃ ν, ξ < ν ∧ ν < χ ∧ ν.IsSingular ∧ ν.ord.cof = ℵ₀ ∧
          FactorLimit (fun y : S => b y.val) ν ∧ Represented ν ℵ₀ τ ∧ τ ≤ pseudopower ν

theorem rawSlab_of_trace (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (he : Function.Injective e)
    (hs : SpectralTrace (fun i => Order.succ (omegaStep (k i))) ((Ideal.finiteSet ℕ).pushforward e) τ τ) :
    RawSlabAlternative k e B τ := by
  let K := (Ideal.finiteSet ℕ).pushforward e
  let r := fun i : I => fun n : ℕ => (i,n+1)
  have hb : SlabBasis (rowArray k) r K B τ := by
    refine ⟨Ideal.finiteSet_isProper.pushforward _,rowArray_regular hk,
      rowArray_progressive hk hp,hB,?_⟩
    intro V hv hl
    obtain ⟨ρ,_,ht⟩ := ultra_tcf_indexed (a := fun i => Order.succ (omegaStep (k i)))
      (fun i => rowArray_regular hk (i,0)) hv
    obtain ⟨h1,h2⟩ := hs.1 _ hv hl ρ ht
    rw [le_antisymm h2 h1] at ht
    exact raw_height_trap hk hp hw hB hv ht
  rcases hb.alternatives with h|⟨b,V,f,h⟩
  · exact Or.inl h
  obtain ⟨θ,χ,hθ,v,hlo,hhi,hc,hχ,hm,hf,hco⟩ := h.cut he
  have hc' : ℵ₀ < χ.ord.cof := by
    rw [hc]
    exact lt_of_lt_of_le (by simpa using
      (lift_lt.mpr Invariants.aleph0_lt_boundingNumber :
        lift.{u} ℵ₀ < lift.{u} Invariants.boundingNumber)) hlo
  have hwide (x : I × ℕ) : ℵ₀ < rowArray k x := by
    rcases x with ⟨i,_|n⟩
    · exact (hk i).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hk i).trans_lt (lt_finStep_succ _ _)
  let T := range e ×ˢ (univ : Set ℕ)
  have hT : #T ≤ ℵ₀ :=
    le_aleph0_iff_set_countable.mpr ((countable_range e).prod countable_univ)
  have ht : K.Eventually fun i => ∀ n, r i n ∈ T :=
    (Ideal.finiteSet ℕ).eventually_of_forall fun m n => ⟨mem_range_self _,mem_univ _⟩
  exact Or.inr ⟨b,V,f,h,fun d => (raw_height_iff hk hp (h.ultra d) _ _).mp (h.realises d),
    θ,χ,hθ,v,hlo,hhi,hc,hχ,hm,hf,hco,fun S hS =>
      ⟨h.captures le_rfl hwide hT ht S hS,
        fun _ hξ => h.singulars hwide hT ht hc' hχ hf hco hξ S hS⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# Many genuinely mixed cofinalities on a countable grid

If no slab carries the target value, the obstruction occurs on
the *same* countable grid and cannot be explained by reading
other original rows at later stations of the presentation.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {e : ℕ → Point δ} {B : Cardinal.{u} → Set (Point δ × ℕ)}

/-- The local spectrum counts only positive finite rows over the
selected sites and discards every value of *any* original fixed
row, including the terminal one. -/
def mixedGridValues (k : Point δ → Cardinal.{u}) (e : ℕ → Point δ)
    (τ : Cardinal.{u}) : Set Cardinal.{u} :=
  {ν | ν < τ ∧ (∀ n, ν ∉ range (horizontalRow k n)) ∧
    OnSupport (rowArray k) (range e ×ˢ {n : ℕ | 0 < n}) ν}

theorem RawSlabAlternative.mixed (h : RawSlabAlternative k e B τ)
    (hδ : δ = Order.succ ℵ₀) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (ht : τ < μ)
    (hn : ¬ ∃ d, HasTrueCofinality (frame (rowArray k)
      (heightSlab ((Ideal.finiteSet ℕ).pushforward e) (fun i n => (i,n+1)) d)) (length τ)) :
    lift.{u+1} Invariants.boundingNumber ≤ #(mixedGridValues k e τ) := by
  obtain ⟨b,V,f,hs,_,θ,χ,hθ,v,hlo,_,hc,hχ,hm,hf,_,_⟩ := h.resolve_left hn
  have hc' : ℵ₀ < χ.ord.cof := by
    rw [hc]
    exact lt_of_lt_of_le (by simpa using
      (lift_lt.mpr Invariants.aleph0_lt_boundingNumber :
        lift.{u} ℵ₀ < lift.{u} Invariants.boundingNumber)) hlo
  obtain ⟨ξ,hξ,hgap⟩ := heightCut_last_gap hδ (hχ.trans_lt ht) hc' hg he
  obtain ⟨x,hx⟩ := hf.tend _ hξ
  have hmem (y) (hy : x ≤ y) : b (v y) ∈ mixedGridValues k e τ := by
    let d := v y
    have hu := hs.ultra d
    have h0 : (V d).Eventually (· ∈ (range e)) :=
      hs.extendsSite d _ ((Ideal.finiteSet ℕ).eventually_of_forall fun m => ⟨m,rfl⟩)
    refine ⟨hs.lower d,hgap _ (hx y hy) (hf.below y),_,hu.pushforward _,?_,hs.realises d⟩
    exact (hu.pushforward _).small_iff_not_eventually _ |>.not.mpr
      (not_not.mpr ((V d).eventually_mono h0 fun i hi => ⟨hi,Nat.zero_lt_succ _⟩))
  have hco : IsCofinal (Ici x) := fun y => ⟨max x y,le_max_left x y,le_max_right x y⟩
  have hw : θ ≤ #(Ici x) := ((Ordinal.cof_toType _).trans hθ.cof_ord).symm.trans_le
    (Order.cof_le hco)
  let j : Ici x ↪ mixedGridValues k e τ :=
    ⟨fun y => ⟨b (v y.val),hmem y.val y.property⟩,fun _ _ heq =>
      Subtype.ext (hm.injective (congrArg Subtype.val heq))⟩
  have hl : lift.{u+1} #(Ici x) ≤ lift.{u} #(mixedGridValues k e τ) :=
    Cardinal.lift_mk_le'.mpr ⟨j⟩
  rw [Cardinal.lift_id'.{u,u+1}] at hl
  simpa using (Cardinal.lift_le.mpr (hlo.trans hw)).trans hl

end InfinitaryCombinatorics.PCF

/-!
# Slabs or a large mixed spectrum at the same least terminal obstruction

The ladder is inside an arbitrary prescribed large set, and its
pure rows still satisfy the previous exact spectral traces. This
is a reduction of Sh:805 Theorem 2.7 at length ω₁, not a proof of
the desired club conclusion.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.slab_of_failure (hf : FiniteRowClub k μ)
    (hδ : δ = Order.succ ℵ₀) (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < k i)
    (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (horizontalRow k 0) E τ ∧ τ ∉ range (horizontalRow k 0) ∧
      (∀ ν < τ, OnSupport (horizontalRow k 0) E ν → ν ∈ range (horizontalRow k 0)) ∧
      ∃ B, JechSystem (rowArray k) B ∧
        ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually (· ∈ E) →
          HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) →
          ∃ b : ℕ → Cardinal.{u}, b 0 = τ ∧
            (∀ n, HasTrueCofinality (frame (horizontalRow k n) U) (length (b n))) ∧
            ∀ ρ < μ, ∀ Z : Set (Point δ), U.Eventually (· ∈ Z) →
              ∃ e : ℕ → Point δ, StrictMono e ∧ (∀ m, e m ∈ E ∩ Z) ∧
                (∀ n, SpectralTrace (horizontalRow k n) ((Ideal.finiteSet ℕ).pushforward e)
                  (horizontalFloor μ ρ (b n)) (b n)) ∧
                RawSlabAlternative k e B τ := by
  obtain ⟨E,hs,hE,τ,ht,ha,hn,hmin,B,_,_,hB,_,h⟩ :=
    hf.synchronized_ladder_of_failure hδ hd hu hk hg he hw hbad hA
  refine ⟨E,hs,hE,τ,ht,ha,hn,hmin,B,hB,?_⟩
  intro U hu' hE' hτ
  obtain ⟨b,hb,hbt,hseq⟩ := h U hu' hE' hτ
  refine ⟨b,hb,hbt,?_⟩
  intro ρ hρ Z hZ
  obtain ⟨e,hx,hz,hs',_⟩ := hseq ρ hρ Z hZ
  have h0 := hs' 0
  rw [hb,horizontalFloor,if_pos ht] at h0
  exact ⟨e,hx,hz,hs',rawSlab_of_trace (fun i => (hu.trans (hk i)).le)
    (fun i => (mk_ord_toType δ).trans_lt (hk i)) hw hB hx.injective h0⟩

end InfinitaryCombinatorics.PCF
