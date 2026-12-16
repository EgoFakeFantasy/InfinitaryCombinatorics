import InfinitaryCombinatorics.PCF.Sh805.FrechetPacketClub
import InfinitaryCombinatorics.PCF.Sh805.PacketReadouts

/-!
# The actual cofinality of heights over the given ultrafilter

Convert the indexed scale on the constant ℵ₀ product to natural
heights without changing the site type or the reduced order.
The escape condition supplies the strict uncountability statement.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
open scoped Ordinal
universe u
variable {I : Type u} {U : Ideal I} {θ : Cardinal.{u}}

/-- Height comparison is modulo U, including for strict inequalities. -/
structure HeightChain (U : Ideal I) (θ : Cardinal.{u}) (f : Point θ → I → ℕ) : Prop where
  strict : ∀ ⦃x y⦄, x < y → U.Eventually fun i => f x i < f y i
  reaches : ∀ g : I → ℕ, ∃ x, U.Eventually fun i => g i < f x i

/-- This parameter is the cofinality of the reduced order, not the
cofinality of the unrestricted pointwise order. -/
structure HeightCofinality (U : Ideal I) (θ : Cardinal.{u}) : Prop where
  regular : θ.IsRegular
  tcf : HasTrueCofinality (frame (fun _ : I => ℵ₀) U) (length θ)

theorem heightCofinality_exists (hu : U.IsUltrafilterDual) :
    ∃ θ, HeightCofinality U θ := by
  obtain ⟨θ,hθ,ht⟩ := ultra_tcf_indexed (fun _ : I => isRegular_aleph0) hu
  exact ⟨θ,hθ,ht⟩

theorem HeightCofinality.chain (ht : HeightCofinality U θ) (hu : U.IsUltrafilterDual) :
    ∃ f, HeightChain U θ f := by
  have eq : typeLT (ULift.{u} ℕ) = typeLT (Point (ℵ₀ : Cardinal.{u})) := by
    rw [Ordinal.type_lt_ulift,Ordinal.type_nat_lt,Ordinal.type_toType,
      Cardinal.ord_aleph0,Ordinal.lift_omega0]
  obtain ⟨e⟩ := Ordinal.type_eq.mp eq
  obtain ⟨s⟩ := ht.tcf.hasScaleWitness
  let f (x : Point θ) (i : I) := (e.symm (s.seq x i)).down
  refine ⟨f,fun x y h => ?_,fun g => ?_⟩
  · have hlt := ultra_strict hu (s.not_eventuallyLe_of_lt h)
    exact U.eventually_mono hlt fun i hi => e.symm.map_rel_iff.mpr
      (lt_of_not_ge hi.2)
  · obtain ⟨x,hx⟩ := s.cofinal (fun i => e (ULift.up (g i + 1)))
    refine ⟨x,U.eventually_mono hx fun i hi => ?_⟩
    by_contra! hn
    let y : Point (ℵ₀ : Cardinal.{u}) := s.seq x i
    have hle : e (ULift.up (g i + 1)) ≤ y := hi
    have hlt : e.symm y < ULift.up (g i + 1) := Nat.lt_succ_of_le hn
    have hz : y < e (ULift.up (g i + 1)) := by
      apply e.symm.map_rel_iff.mp
      rw [e.symm_apply_apply]
      exact hlt
    exact hz.not_ge hle

theorem HeightCofinality.uncountable (ht : HeightCofinality U θ) (hu : U.IsUltrafilterDual)
    (hd : HasHeightEscape U) : ℵ₀ < θ := by
  by_contra! he
  obtain ⟨f,hf⟩ := ht.chain hu
  obtain ⟨G,hG⟩ := hd.bound ((mk_ord_toType _).trans_le he) f
  obtain ⟨x,hx⟩ := hf.reaches G
  exact hu.1.not_eventually_false (U.eventually_mono (U.eventually_and hx (hG x))
    fun _ hi => hi.1.not_ge hi.2)

theorem HeightCofinality.bound {Y : Type u} (ht : HeightCofinality U θ)
    (hu : U.IsUltrafilterDual) (hy : #Y < θ) (F : Y → I → ℕ) :
    ∃ G : I → ℕ, ∀ y, U.Eventually fun i => F y i < G i := by
  obtain ⟨f,hf⟩ := ht.chain hu
  choose x hx using fun y => hf.reaches (F y)
  obtain ⟨t,h⟩ := strict_bound ht.regular hy x
  exact ⟨f t,fun y => U.eventually_mono (U.eventually_and (hx y) (hf.strict (h y)))
    fun _ p => p.1.trans p.2⟩

end InfinitaryCombinatorics.PCF

/-!
# Coherent height growth with strictly increasing values

Choose at a threshold the least still attainable value. The next
threshold beats both this particular choice and the bound on its
whole fibre. At limits use the actual cofinality modulo U. No
monotonicity of possible cofinalities in their factors is used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I} {θ : Cardinal.{u}}

/-- All targets are realized modulo the original site law. -/
theorem HeightCofinality.rising (ht : HeightCofinality U θ) (hu : U.IsUltrafilterDual)
    {R : (I → ℕ) → Cardinal.{u} → Prop}
    (hco : ∀ H : I → ℕ, ∃ g ν, R g ν ∧ U.Eventually fun i => H i < g i)
    (hskip : ∀ ν, ∃ d : I → ℕ, ∀ g, R g ν → ¬ U.Eventually fun i => d i < g i) :
    ∃ (f : Point θ → I → ℕ) (b : Point θ → Cardinal.{u}),
      HeightChain U θ f ∧ StrictMono b ∧ ∀ x, R (f x) (b x) := by
  classical
  obtain ⟨s,hs⟩ := ht.chain hu
  choose d hd using hskip
  let T (H : I → ℕ) := {ν | ∃ g, R g ν ∧ U.Eventually fun i => H i < g i}
  have hn (H) : (T H).Nonempty := by
    obtain ⟨g,ν,hg,h⟩ := hco H
    exact ⟨ν,g,hg,h⟩
  let m (H) := wellFounded_lt.min (T H) (hn H)
  choose g hg hgt using fun H =>
    show ∃ g, R g (m H) ∧ U.Eventually fun i => H i < g i from
      wellFounded_lt.min_mem (T H) (hn H)
  let bump (H : I → ℕ) (i : I) := max (g H i) (d (m H) i)
  have step (x : Point θ) (v : ∀ y, y < x → I → ℕ) :
      ∃ H : I → ℕ, s x ≤ H ∧ ∀ y h, U.Eventually fun i => bump (v y h) i < H i := by
    obtain ⟨G,hG⟩ := ht.bound hu (initial_small x) (fun y => bump (v y.val y.property))
    exact ⟨fun i => max (s x i) (G i),fun _ => le_max_left _ _,fun y h =>
      U.eventually_mono (hG ⟨y,h⟩) fun _ p => p.trans_le (le_max_right _ _)⟩
  let t : Point θ → I → ℕ := wellFounded_lt.fix fun x v => (step x v).choose
  have grow (x) : s x ≤ t x ∧ ∀ y < x, U.Eventually fun i => bump (t y) i < t x i := by
    have eq : t x = (step x (fun y _ => t y)).choose := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (step x (fun y _ => t y)).choose_spec
  have hb (x y : Point θ) (h : x < y) :
      U.Eventually (fun i => And (g (t x) i < g (t y) i)
        (d (m (t x)) i < g (t y) i)) := by
    apply U.eventually_mono (U.eventually_and ((grow y).2 x h) (hgt (t y)))
    exact fun _ p => max_lt_iff.mp (p.1.trans p.2)
  refine ⟨fun x => g (t x),fun x => m (t x),⟨fun x y h =>
    U.eventually_mono (hb x y h) fun _ p => p.1,?_⟩,?_,fun _ => hg _⟩
  · intro w
    obtain ⟨x,hx⟩ := hs.reaches w
    exact ⟨x,U.eventually_mono (U.eventually_and hx (hgt (t x))) fun i p =>
      (p.1.trans_le ((grow x).1 i)).trans p.2⟩
  intro x y h
  have hxy := hb x y h
  have hm : m (t y) ∈ T (t x) := ⟨_,hg (t y),
    U.eventually_mono (U.eventually_and (hgt (t x)) hxy) fun _ p => p.1.trans p.2.1⟩
  refine lt_of_le_of_ne (wellFounded_lt.min_le hm) ?_
  intro e
  have e' : m (t x) = m (t y) := e
  exact hd (m (t x)) _ (e'.symm ▸ hg (t y)) (U.eventually_mono hxy fun _ p => p.2)

end InfinitaryCombinatorics.PCF

/-!
# Height cones and small captures on every cofinal subsequence

The site law is fixed. The smallness hypothesis is on the support
inside the original progressive product, never on the number of
graphs or on the cofinality of the reduced height order.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ θ τ : Cardinal.{u}} {U : Ideal I} {P : (I → ℕ) → Prop}
  {r : I → ℕ → A} {T : Set A}

def HeightCone (U : Ideal I) (P Q : (I → ℕ) → Prop) : Prop :=
  ∃ d : I → ℕ, ∀ g, P g → (U.Eventually fun i => d i < g i) → Q g

/-- An increasing sequence of strict lower labels, read over the same
U. Every cofinal subsequence individually captures τ on a small set. -/
structure RisingSpectrum (a : A → Cardinal.{u}) (r : I → ℕ → A)
    (U : Ideal I) (P : (I → ℕ) → Prop) (κ θ τ : Cardinal.{u})
    (f : Point θ → I → ℕ) (b : Point θ → Cardinal.{u}) : Prop where
  order : HeightChain U θ f
  allowed : ∀ x, P (f x)
  strict : StrictMono b
  lower : ∀ x, b x < τ
  regular : ∀ x, (b x).IsRegular
  wide : ∀ x, κ < b x
  graph : ∀ x, HasTrueCofinality (frame a (heightLaw U r (f x))) (length (b x))
  captures : ∀ S, IsCofinal S → SmallOn b κ S τ

theorem HeightChain.captures {f : Point θ → I → ℕ} {b : Point θ → Cardinal.{u}}
    (hf : HeightChain U θ f) (hθ : θ.IsRegular)
    (hu : U.IsUltrafilterDual) (hk : ℵ₀ ≤ κ) (hT : #T ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i) (ha : ∀ i, #A < a i)
    (hB : JechSystem a B) (had : ∀ x, P (f x))
    (hbig : ∀ x, (heightLaw U r (f x)).Eventually (· ∈ (T ∩ B τ : Set A)))
    (hlo : ∀ ν < τ, HeightCone U P (fun g => (heightLaw U r g).Small (· ∈ (B ν))))
    (hgraph : ∀ x, HasTrueCofinality (frame a (heightLaw U r (f x))) (length (b x)))
    (S : Set (Point θ)) (hc : IsCofinal S) : SmallOn b κ S τ := by
  letI := point_nonempty hθ
  let V (x) := heightLaw U r (f x)
  let W (x : Point θ) := S ∩ Ici x
  have hw (x) : (W x).Nonempty := by
    obtain ⟨y,hy,h⟩ := hc x
    exact ⟨y,hy,h⟩
  have hd (x y) : ∃ z, W z ⊆ W x ∩ W y :=
    ⟨max x y,fun _ h => ⟨⟨h.1,(le_max_left x y).trans h.2⟩,
      h.1,(le_max_right x y).trans h.2⟩⟩
  have hl (ν) (hν : ν < τ) : ∃ x, ∀ y ∈ W x, (V y).Small (· ∈ (B ν)) := by
    obtain ⟨d,h⟩ := hlo ν hν
    obtain ⟨x,hx⟩ := hf.reaches d
    refine ⟨x,fun y hy => h _ (had y) ?_⟩
    rcases (show x ≤ y from hy.2).eq_or_lt with rfl | hxy
    · exact hx
    exact U.eventually_mono (U.eventually_and hx (hf.strict hxy)) fun _ p => p.1.trans p.2
  obtain ⟨x⟩ := point_nonempty hθ
  exact (smallOn_of_generator_limit W hw hd hk hT hr hp ha hB
    (V := V) (fun _ => hu.pushforward _) hgraph
    (fun x => (V x).eventually_mono (hbig x) fun _ h => h.1)
    (fun x => (V x).eventually_mono (hbig x) fun _ h => h.2) hl x).mono inter_subset_left

end InfinitaryCombinatorics.PCF

/-!
# Either a full cone on U, or a long increasing family on U

The height threshold depends on the site. The first branch works
for every admissible graph above it. In the second branch a lower
label can never be repeated cofinally, even for very sparse sets of
allowed heights.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ θ τ : Cardinal.{u}} {U : Ideal I} {P : (I → ℕ) → Prop}
  {r : I → ℕ → A} {T : Set A}

theorem height_dichotomy (ht : HeightCofinality U θ)
    (hu : U.IsUltrafilterDual) (hk : ℵ₀ ≤ κ) (hT : #T ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i) (ha : ∀ i, #A < a i)
    (hB : JechSystem a B)
    (hbig : HeightCone U P (fun g => (heightLaw U r g).Eventually (· ∈ (T ∩ B τ : Set A))))
    (hlo : ∀ ν < τ, HeightCone U P (fun g => (heightLaw U r g).Small (· ∈ (B ν)))) :
    HeightCone U P (fun g => HasTrueCofinality (frame a (heightLaw U r g)) (length τ)) ∨
    ∃ f b, RisingSpectrum a r U P κ θ τ f b := by
  classical
  refine or_iff_not_imp_left.mpr fun hn => ?_
  let R (g : I → ℕ) (ν : Cardinal.{u}) :=
    P g ∧ (heightLaw U r g).Eventually (· ∈ (T ∩ B τ : Set A)) ∧ ν < τ ∧ ν.IsRegular ∧
      HasTrueCofinality (frame a (heightLaw U r g)) (length ν)
  have hv (g) : (heightLaw U r g).IsUltrafilterDual := hu.pushforward _
  obtain ⟨d,hd⟩ := hbig
  have hco (H : I → ℕ) : ∃ g ν, R g ν ∧ U.Eventually fun i => H i < g i := by
    by_contra h
    apply hn
    refine ⟨fun i => max (d i) (H i),fun g hg he => ?_⟩
    have hmem := hd g hg (U.eventually_mono he fun _ p => (le_max_left _ _).trans_lt p)
    obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed hr (hv g)
    have hle := hB.tcf_le_of_mem (hv g) hc
      ((heightLaw U r g).eventually_mono hmem (Q := (· ∈ B τ)) fun _ t => t.2)
    rcases hle.eq_or_lt with rfl | hlt
    · exact hc
    exact (h ⟨g,ν,⟨hg,hmem,hlt,hν,hc⟩,U.eventually_mono he fun _ p =>
      (le_max_right _ _).trans_lt p⟩).elim
  have hskip (ν) : ∃ t : I → ℕ, ∀ g, R g ν → ¬ U.Eventually fun i => t i < g i := by
    by_cases h : ν < τ
    · obtain ⟨t,ht'⟩ := hlo ν h
      exact ⟨t,fun g hg hgt => ultra_generator hr ha (hB.generates ν) (hv g) hg.2.2.2.2
        (ht' g hg.1 hgt)⟩
    exact ⟨fun _ => 0,fun _ hg => (h hg.2.2.1).elim⟩
  obtain ⟨f,b,hf,hb,hs⟩ := ht.rising hu hco hskip
  have hgraph (x) := (hs x).2.2.2.2
  have wide (x) : κ < b x := by
    have h : Possible a (b x) := ⟨(hs x).2.2.2.1,_,hv _,hgraph x⟩
    obtain ⟨i,hi⟩ := h.lower hr
    exact (hp i).trans_le hi
  exact ⟨f,b,hf,fun x => (hs x).1,hb,fun x => (hs x).2.2.1,fun x => (hs x).2.2.2.1,
    wide,hgraph,hf.captures ht.regular hu hk hT hr hp ha hB (fun x => (hs x).1)
      (fun x => (hs x).2.1) hlo hgraph⟩

end InfinitaryCombinatorics.PCF

/-!
# From cofinal captures to a true scale on the same list of labels

For a progressive list, appearance of τ on every cofinal set says
exactly that lower generators are bounded and the τ-generator
contains a tail. A bounded initial part below the width is allowed.
No flattening of a sum indexed by the entire list is invoked.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} [LinearOrder I] [Nonempty I] {a : I → Cardinal.{u}}
  {τ : Cardinal.{u}}

theorem tail_tcf_of_capture (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hc : ∀ S : Set I, IsCofinal S → OnSupport a S τ) :
    τ.IsRegular ∧ HasTrueCofinality (frame a (SetIdeal.ofFilter Filter.atTop)) (length τ) := by
  let J := SetIdeal.ofFilter (Filter.atTop : Filter I)
  have hj : J.IsProper := by
    unfold J
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  apply (hB.generates τ).tcf_of_eventually hr hp hj
  · intro Z hZ
    by_contra hl
    have hco : IsCofinal {i | Z i} := by
      intro i
      by_contra hn
      exact hl (J.subset_small (tail_eventually_iff.mpr
        ⟨i,fun j hj' => show ¬ Z j from fun h => hn ⟨j,h,hj'⟩⟩) fun _ p h => h p)
    obtain ⟨V,hv,hn,ht⟩ := hc _ hco
    exact (lt_irrefl τ) ((cofBelow_iff a ht τ).mp (hZ V hv hn))
  by_contra hn
  have hco : IsCofinal (B τ)ᶜ := by
    intro i
    by_contra hh
    exact hn (tail_eventually_iff.mpr ⟨i,fun j hj' => by
      by_contra h
      exact hh ⟨j,h,hj'⟩⟩)
  obtain ⟨V,hv,he,ht⟩ := hc _ hco
  exact he ((hv.small_or_compl_small (· ∈ (B τ))).resolve_left
    (ultra_generator hr hp (hB.generates _) hv ht))

/-- Eventual progressivity suffices. The conclusion is about the
original list, including its original bounded initial segment. -/
theorem tail_tcf_of_eventual_capture (hr : ∀ i, (a i).IsRegular)
    (hp : ∃ i, ∀ j ≥ i, #I < a j)
    (hc : ∀ S : Set I, IsCofinal S → OnSupport a S τ) :
    τ.IsRegular ∧ HasTrueCofinality (frame a (SetIdeal.ofFilter Filter.atTop)) (length τ) := by
  obtain ⟨x,hx⟩ := hp
  let b (i) := a (max x i)
  have hb (i) : (b i).IsRegular := hr _
  have he (i) (hi : x ≤ i) : b i = a i := congrArg a (max_eq_right hi)
  have hcap (S : Set I) (hs : IsCofinal S) : OnSupport b S τ := by
    have ht : IsCofinal (S ∩ Ici x) := by
      intro y
      obtain ⟨z,hz,h⟩ := hs (max x y)
      exact ⟨z,⟨hz,(le_max_left _ _).trans h⟩,(le_max_right _ _).trans h⟩
    obtain ⟨V,hv,hn,h⟩ := hc _ ht
    obtain ⟨ν,hν,hv'⟩ := ultra_tcf_indexed hr hv
    have hr' : τ.IsRegular := unique_tcf _ hv' h ▸ hν
    have hw := (hv.small_or_compl_small _).resolve_left hn
    exact ⟨V,hv,fun h' => hn (V.subset_small h' inter_subset_left),
      tcf_of_eventual_eq hr hb hv.1 hr' (V.eventually_mono hw fun i hi => (he i hi.2).symm) h⟩
  have hj : (SetIdeal.ofFilter (Filter.atTop : Filter I)).IsProper := by
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  obtain ⟨hτ,ht⟩ := tail_tcf_of_capture hb (fun i => hx _ (le_max_left _ i)) hcap
  exact ⟨hτ,tcf_of_eventual_eq hb hr hj hτ (tail_eventually_iff.mpr ⟨x,he⟩) ht⟩

end InfinitaryCombinatorics.PCF

/-!
# The new cut and its exact cofinality

When the new limit is above its own cofinality it is singular and
the original list itself carries τ modulo bounded. A regular limit
is recorded separately: in that case the width may equal the limit.
Neither a bound for interval spectra nor a transitivity theorem at
non-progressive width is used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {κ θ τ : Cardinal.{u}}
  {U : Ideal I} {P : (I → ℕ) → Prop} {r : I → ℕ → A}
  {f : Point θ → I → ℕ} {b : Point θ → Cardinal.{u}}

/-- The limit records a genuine uncountable cut when U is countably
incomplete. At a singular cut the outer scale is on the original
increasing factors b, with the unmodified order-tail ideal. -/
theorem RisingSpectrum.limit (h : RisingSpectrum a r U P κ θ τ f b) (hθ : θ.IsRegular) :
    ∃ χ, χ.ord.cof = θ ∧ χ ≤ τ ∧ Factors b χ ∧
      ((χ = θ ∧ Order.IsSuccLimit χ) ∨
        (θ < χ ∧ χ.IsSingular ∧ χ < τ ∧
          HasTrueCofinality (frame b (SetIdeal.ofFilter Filter.atTop)) (length τ))) := by
  letI := point_nonempty hθ
  letI := Cardinal.noMaxOrder hθ.aleph0_le
  let χ := ⨆ i, b i
  have hb (i) : b i < χ := by
    obtain ⟨j,hj⟩ := exists_gt i
    exact (h.strict hj).trans_le (le_ciSup Cardinal.bddAbove_of_small j)
  have he (ν) (hν : ν < χ) : ∃ i, ν < b i := by
    by_contra! hn
    exact hν.not_ge (ciSup_le hn)
  have hs : Factors b χ := by
    refine ⟨h.regular,hb,fun ν hν => ?_⟩
    obtain ⟨i,hi⟩ := he ν hν
    exact ⟨i,fun j hj => hi.trans_le (h.strict.monotone hj)⟩
  have hc := (cof_ord_of_cardinal_sequence h.strict hb he).trans
    ((Ordinal.cof_toType _).trans hθ.cof_ord)
  refine ⟨χ,hc,ciSup_le (fun i => (h.lower i).le),hs,?_⟩
  have hle : θ ≤ χ := hc.symm.trans_le ((Ordinal.cof_le_card χ.ord).trans_eq (card_ord χ))
  rcases hle.eq_or_lt with eq|lt
  · left
    refine ⟨eq.symm, (isLUB_ciSup (f := b) Cardinal.bddAbove_of_small).isSuccLimit_of_notMem (range_nonempty _) ?_⟩
    rintro ⟨i,hi⟩
    exact (hb i).ne hi
  right
  have hw : #(Point θ) < χ := (mk_ord_toType _).trans_lt lt
  obtain ⟨_,ht⟩ := tail_tcf_of_eventual_capture h.regular (hs.tend _ hw)
    (fun S hS => (h.captures S hS).onSupport)
  have hj : (SetIdeal.ofFilter (Filter.atTop : Filter (Point θ))).IsProper := by
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  exact ⟨lt,⟨hθ.aleph0_le.trans lt.le,(hc.trans_lt lt).ne⟩,
    hs.tail_lower hw hj (fun i => tail_eventually_iff.mpr ⟨i,fun _ h => h⟩) ht,ht⟩

end InfinitaryCombinatorics.PCF

/-!
# Countably supported captures force a whole gap of large pp

The witnessing singulars below χ arise from actual countable
subsets of the *original* increasing labels, one above every
prescribed bound. No interval theorem for pcf is used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {θ τ χ : Cardinal.{u}}
  {U : Ideal I} {P : (I → ℕ) → Prop} {r : I → ℕ → A}
  {f : Point θ → I → ℕ} {b : Point θ → Cardinal.{u}}

/-- Countable width and the actual escape cofinality give ordinary
pp, not just a representation in a larger width. -/
theorem RisingSpectrum.countable_cuts (h : RisingSpectrum a r U P ℵ₀ θ τ f b)
    (hc : ℵ₀ < χ.ord.cof) (hs : Factors b χ)
    {S : Set (Point θ)} (hS : IsCofinal S) (ξ : Cardinal.{u}) (hξ : ξ < χ) :
    ∃ ν, ξ < ν ∧ ν < χ ∧ ν.IsSingular ∧ ν.ord.cof = ℵ₀ ∧
      FactorLimit (fun y : S => b y.val) ν ∧ Represented ν ℵ₀ τ ∧ τ ≤ pseudopower ν := by
  obtain ⟨x,hx⟩ := hs.tend _ hξ
  have ht : IsCofinal (S ∩ Ici x) := by
    intro i
    obtain ⟨j,hj,h⟩ := hS (max x i)
    exact ⟨j,⟨hj,(le_max_left x i).trans h⟩,(le_max_right x i).trans h⟩
  obtain ⟨Y,hy,hY,ho⟩ := h.captures _ ht
  let d (i : Y) := b i.val
  have hr (i) : (d i).IsRegular := h.regular _
  have hp (i) : #Y < d i := hY.trans_lt (h.wide _)
  have hd : Possible d τ := (possible_restrict_iff h.regular Y).mpr ho
  rcases ((completePossible_aleph0_iff hr).mpr hd).coordinate_or_limit hr hp with
      ⟨i,hi⟩ | ⟨ν,hl,hg⟩
  · exact ((h.lower i.val).ne hi).elim
  obtain ⟨i,_,hi⟩ := hl.2 _ hl.1
  have hv : ν < χ := by
    have hm : (⨆ i, d i) < χ := iSup_lt_of_lt_cof_ord (hY.trans_lt hc)
      (fun i => hs.below i.val)
    by_contra! hh
    obtain ⟨j,hj,_⟩ := hl.2 _ (hm.trans_le hh)
    exact hj.not_ge (le_ciSup Cardinal.bddAbove_of_small j)
  have hn := hl.singular hr hp
  have he : ν.ord.cof = ℵ₀ := le_antisymm (hl.cof_le.trans hY)
    (isRegular_cof (isSuccLimit_ord hn.aleph0_le)).aleph0_le
  have hw := (hg.mono (Order.succ_le_succ hY) le_rfl).represented
  refine ⟨ν,(hx i.val (hy i.property).2).trans hi,hv,hn,he,⟨hl.1,?_⟩,hw,?_⟩
  · intro ζ hζ
    obtain ⟨j,hj,hj'⟩ := hl.2 _ hζ
    exact ⟨⟨j.val,(hy j.property).1⟩,hj,hj'⟩
  rw [pseudopower,he]
  exact le_csSup (s := {ρ | Represented ν ℵ₀ ρ})
    ⟨ν ^ ℵ₀,fun _ hl' => (Represented.bounds hl').2⟩ hw

/-- No new labels near this cut can be explained just by reading
a different positive finite row or the terminal row at a later
point of the original continuous presentation. -/
theorem heightCut_last_gap {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
    (hδ : δ = Order.succ ℵ₀) (hm : χ < μ) (hc : ℵ₀ < χ.ord.cof)
    (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i) :
    ∃ ξ < χ, ∀ ν, ξ < ν → ν < χ → ∀ n, ν ∉ range (horizontalRow k n) := by
  obtain ⟨t,ht⟩ := he χ hm
  have htc : (Iio t).Countable := le_aleph0_iff_set_countable.mp
    (Order.le_of_lt_succ ((initial_small t).trans_eq hδ))
  let S := {p : Point δ × ℕ | rowArray k p < χ}
  have hS : S.Countable := by
    apply (htc.prod (countable_univ : (univ : Set ℕ).Countable)).mono
    rintro ⟨i,n⟩ hi
    exact ⟨hg.lt_iff_lt.mp ((base_lt_horizontalRow k n i).trans
      ((show horizontalRow k n i < χ from hi).trans ht)),mem_univ n⟩
  let z (p : S) := rowArray k p.val
  refine ⟨⨆ p, z p,iSup_lt_of_lt_cof_ord
    ((le_aleph0_iff_set_countable.mpr hS).trans_lt hc) (fun p => p.property),?_⟩
  rintro ν hlo hhi n ⟨i,rfl⟩
  exact hlo.not_ge (le_ciSup (Cardinal.bddAbove_of_small (s := range z)) ⟨(i,n),hhi⟩)

end InfinitaryCombinatorics.PCF

/-!
# Convert simultaneous pointwise tails to cones at a fixed site law

All thresholds can depend on the site. A single height above the
threshold in the reduced order suffices to read out the given tail.
For finite packets the terminal law is never thinned or replaced.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}

theorem heightCone_of_eventual_tail {D : I → ℕ → Prop}
    (he : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, D i n) :
    ∃ d : I → ℕ, ∀ g : I → ℕ, (U.Eventually fun i => d i < g i) →
      U.Eventually fun i => D i (g i) := by
  classical
  have hex (i) : ∃ m, (∃ m : ℕ, ∀ n ≥ m, D i n) → ∀ n ≥ m, D i n := by
    by_cases hi : ∃ m : ℕ, ∀ n ≥ m, D i n
    · obtain ⟨m,hm⟩ := hi
      exact ⟨m,fun _ => hm⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose d hd using hex
  exact ⟨d,fun g hg => U.eventually_mono (U.eventually_and he hg) fun i hi =>
    hd i hi.1 _ hi.2.le⟩

/-- Fixed-law success reads both the source and its actual
same-height replacement on exactly the given site ultrafilter. -/
def JointHeightValue (k : I → Cardinal.{u}) (F : ℕ → Set I) (p : I → ℕ → I)
    (U : Ideal I) (τ : Cardinal.{u}) (g : I → ℕ) : Prop :=
  (U.Eventually fun i => p i (g i) ∈ F (g i)) ∧
    HasTrueCofinality (frame (fun i => finStep (k i) (g i+1)) U) (length τ) ∧
    HasTrueCofinality (frame (fun i => finStep (k (p i (g i))) (g i+1)) U) (length τ)

/-- Below τ, every generator is eventually avoided by *all*
sufficiently high raw graphs modulo U. -/
theorem raw_height_lower_cone (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (P : (I → ℕ) → Prop) (ν : Cardinal.{u}) (hlt : ν < τ) :
    HeightCone U P (fun g => (heightLaw U (fun i n => (i,n+1)) g).Small (· ∈ (B ν))) := by
  have hs : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, (i,n+1) ∈ B (rowArray k (i,n+1)) :=
    U.eventually_of_forall fun _ => ⟨0,fun _ _ =>
      (hB.generates _).fiber (rowArray_regular hk) (rowArray_progressive hk hp) rfl⟩
  obtain ⟨d,hd⟩ := heightCone_of_eventual_tail (D := fun i n => (i,n+1) ∉ B ν)
    (rowTail_avoids (r := fun i n => (i,n+1)) hk hp hw hB hu ht hs hlt)
  exact ⟨d,fun g _ h => U.subset_small (hd g h) fun _ hi hh => hh hi⟩

end InfinitaryCombinatorics.PCF

/-!
# A fixed-law dichotomy for finite packets

The decision is made after both the law and the admissibility
constraint are specified. Success gives every sufficiently high
admissible graph on that law. Failure yields a cofinal increasing
sequence whose *actual* source cofinalities strictly increase.
The packet map need not be readjusted in either case.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ θ κ : Cardinal.{u}}
  {C T : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}

/-- The width is that of the prescribed support, not the
cofinality of the height order. -/
theorem FinitePacketMap.prescribed_law (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hθ : HeightCofinality U θ) (hk' : ℵ₀ ≤ κ) (hT : U.Eventually (· ∈ T))
    (hw' : #T ≤ κ) (hi' : ∀ i, κ ≤ k i) (P : (I → ℕ) → Prop) :
    HeightCone U P (JointHeightValue k F p U τ) ∨
    ∃ f b, RisingSpectrum (rowArray k) (fun i n => (i,n+1)) U P κ θ τ f b := by
  let r (i : I) (n : ℕ) := (i,n+1)
  let e (x : T × ℕ) := (x.1.val,x.2)
  have hr := rowArray_regular hk
  have ha := rowArray_progressive hk hp
  have hload : #(range e) ≤ κ := by
    apply (mk_range_le (f := e)).trans
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' hw' hk').trans_eq (mul_eq_self hk')
  have hi (x : I × ℕ) : #I < rowArray k x := by
    rcases x with ⟨i,_|n⟩
    · exact (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp i).trans (lt_finStep_succ _ n)
  have hwid (x : I × ℕ) : κ < rowArray k x := by
    rcases x with ⟨i,_|n⟩
    · exact (hi' i).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hi' i).trans_lt (lt_finStep_succ _ n)
  have hev := h.eventually hk hp hB hu hc ht
  obtain ⟨d,hd⟩ := heightCone_of_eventual_tail (D := fun i n =>
    p i n ∈ F n ∧ packetCoord p i n ∈ B τ ∧
      r i n ∈ B (rowArray k (packetCoord p i n))) hev
  have hbig : HeightCone U P (fun g =>
      (heightLaw U r g).Eventually (· ∈ (range e ∩ B τ : Set (I × ℕ)))) := by
    refine ⟨d,fun g _ hg => U.eventually_mono (U.eventually_and hT (hd g hg)) ?_⟩
    intro i hi
    exact ⟨⟨⟨⟨i,hi.1⟩,g i+1⟩,rfl⟩,hB.transitive τ _ hi.2.2.1 hi.2.2.2⟩
  rcases height_dichotomy hθ hu hk' hload hr hwid ha hB hbig
      (raw_height_lower_cone hk hp hw hB hu ht P) with ⟨d',hd'⟩ | hbad
  · left
    refine ⟨fun i => max (d i) (d' i),fun g hg he => ?_⟩
    have h₁ := hd g (U.eventually_mono he fun _ p => (le_max_left _ _).trans_lt p)
    have h₂ := hd' g hg (U.eventually_mono he fun _ p => (le_max_right _ _).trans_lt p)
    have h₃ := (readout_tcf_iff (fun i => r i (g i)) hr hi hu τ).mp h₂
    exact ⟨U.eventually_mono h₁ fun _ p => p.1,h₃,
      hB.tcf_sandwich (y := fun i => packetCoord p i (g i)) hr hi hu h₃
        (U.eventually_mono h₁ fun _ p => ⟨p.2.2,p.2.1⟩)⟩
  exact Or.inr hbad

end InfinitaryCombinatorics.PCF

/-!
# The height escape at the first uncountable length

Under failure in Gitik–Schindler–Shelah, Theorem 2.7, specify an
actual site ultrafilter U reading the bad terminal label, *then*
choose any rule P for admissible graphs. Either high admissible
graphs all succeed on U, or an entire cut, with repeated ordinary
pp representations, opens between the original labels. This is
an obstruction and not a proof of the unconditional club conclusion.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {c : Point δ → Cardinal.{u}}

/-- The cut χ in the obstruction need not be an original site.
If χ is singular, the scale at τ is for the bounded ideal on the
very same increasing list of true graph values. If χ is regular
we retain all its countable captures, not an asserted scale. -/
theorem FiniteRowClub.law_escape_of_failure (hf : FiniteRowClub c μ)
    (hδ : δ = Order.succ ℵ₀) (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < c i)
    (hg : StrictMono c) (hc : ContinuousBelow c)
    (he : ∀ ξ < μ, ∃ i, ξ < c i)
    (hw : ∀ i, pseudopower (omegaStep (c i)) = Order.succ (omegaStep (c i)))
    (hbad : ¬ OmegaOneClub c μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (c j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (c j))) ∧
      ∃ B F p, JechSystem (rowArray c) B ∧ FinitePacketMap c E τ B F p ∧
        ∃ T : Set (Point δ), T.Countable ∧
          ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually (· ∈ E) →
            HasTrueCofinality (frame (fun j => Order.succ (omegaStep (c j))) U) (length τ) →
            U.Eventually (· ∈ T) ∧ ∃ θ, ℵ₀ < θ ∧ HeightCofinality U θ ∧
              ∀ P : (Point δ → ℕ) → Prop, HeightCone U P (JointHeightValue c F p U τ) ∨
                ∃ f b, RisingSpectrum (rowArray c) (fun i n => (i,n+1)) U P ℵ₀ θ τ f b ∧
                  ∃ χ, χ.ord.cof = θ ∧ χ ≤ τ ∧ Factors b χ ∧
                    ((χ = θ ∧ Order.IsSuccLimit χ) ∨
                      (θ < χ ∧ χ.IsSingular ∧ χ < τ ∧ HasTrueCofinality
                        (frame b (SetIdeal.ofFilter Filter.atTop)) (length τ))) ∧
                    ∃ ξ < χ, (∀ ν, ξ < ν → ν < χ → ∀ n, ν ∉ range (horizontalRow c n)) ∧
                      ∀ S : Set (Point θ), IsCofinal S →
                        ∀ ζ < χ, ∃ ν, max ξ ζ < ν ∧ ν < χ ∧ ν.IsSingular ∧ ν.ord.cof = ℵ₀ ∧
                          FactorLimit (fun y : S => b y.val) ν ∧
                            Represented ν ℵ₀ τ ∧ τ ≤ pseudopower ν := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,T,hT,hh⟩ :=
    hf.strict_graph_of_failure hδ hd hu hk hg hc he hw hbad hA
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,T,hT,fun U hU hC hτ => ?_⟩
  have hz := (hh U hU hC hτ).1
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨θ,hθ⟩ := heightCofinality_exists hU
  have ht' := hθ.uncountable hU (HasHeightEscape.of_countable hT hz
    (fun i => isRegular_succ ((h0 i).trans (lt_omegaStep _).le)) hU hτ hmiss)
  refine ⟨hz,θ,ht',hθ,fun P => ?_⟩
  rcases hm.prescribed_law h0 hp hw hB hU hC hτ hθ le_rfl hz
      (le_aleph0_iff_set_countable.mpr hT) h0 P with ok | ⟨f,b,h⟩
  · exact Or.inl ok
  obtain ⟨χ,hc',hle,hs,hl⟩ := h.limit hθ.regular
  have hu' := ht'.trans_eq hc'.symm
  obtain ⟨ξ,hξ,hg'⟩ := heightCut_last_gap hδ (hle.trans_lt ht) hu' hg he
  exact Or.inr ⟨f,b,h,χ,hc',hle,hs,hl,ξ,hξ,hg',fun _ hS _ hζ =>
    h.countable_cuts hu' hs hS _ (max_lt hξ hζ)⟩

end InfinitaryCombinatorics.PCF
