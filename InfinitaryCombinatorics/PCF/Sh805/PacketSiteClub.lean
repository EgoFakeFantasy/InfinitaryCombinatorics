import InfinitaryCombinatorics.PCF.ExactGluing
import InfinitaryCombinatorics.PCF.Sh805.CountableRowClub
import InfinitaryCombinatorics.PCF.Sh805.LawThinning

/-!
# Transporting a prescribed horizontal true cofinality

For the finite-row problem (Gitik–Schindler–Shelah, Sh:805, Theorem 2.7)
the chosen horizontal ultrafilter can be kept throughout compression.
At each horizontal site we may keep *different* cofinal sets of heights.
The conclusion concerns a specific proper ideal before any ultrafilter
extension. No value of a bounded-ideal row product is assumed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {X : Type v} {a k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {U : Ideal I} {q : I → ℕ → X} {H : I → Set ℕ}

/-- Fréchet along the surviving levels at each site, then the given
outer ideal; the coordinates are the *values* of the prescribed map. -/
def rowTailIdeal (U : Ideal I) (q : I → ℕ → X) (H : I → Set ℕ) : Ideal X :=
  U.fubini fun i => (OrdinalProduct.onSet (H i)).pushforward (q i)

theorem rowTailIdeal_eventually {P : X → Prop} :
    (rowTailIdeal U q H).Eventually P ↔
      U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ H i → P (q i n) := by
  simp only [rowTailIdeal,Ideal.fubini_eventually_iff,Ideal.pushforward_eventually_iff,
    OrdinalProduct.onSet_eventually_iff]

theorem rowTailIdeal_proper (hu : U.IsProper)
    (hh : U.Eventually fun i => IsCofinal (H i)) : (rowTailIdeal U q H).IsProper := by
  intro h
  have he : (rowTailIdeal U q H).Eventually (fun _ => False) :=
    (rowTailIdeal U q H).subset_small h (fun _ _ => trivial)
  apply hu.not_eventually_false
  apply U.eventually_mono (U.eventually_and hh (rowTailIdeal_eventually.mp he))
  rintro i ⟨hi,m,hm⟩
  obtain ⟨n,hn,hl⟩ := hi m
  exact hm n hl hn

/-- To contain the entire lower threshold ideal it is enough to
kill its individual generators. The index of generators can be large. -/
theorem JechSystem.below_of_avoids {B : Cardinal.{u} → Set I}
    (hB : JechSystem a B) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (he : ∀ ρ < τ, U.Small (· ∈ (B ρ))) : Ideal.Le (belowIdeal a τ) U := by
  intro Z hZ
  by_contra hn
  obtain ⟨V,hv,hl,hc⟩ := (SetIdeal.positive_iff_ultra U {i | Z i}).mp hn
  obtain ⟨ρ,_,ht⟩ := ultra_tcf_indexed hr hv
  have hlt := (cofBelow_iff a ht τ).mp (hZ V hv (fun h =>
    (hv.small_iff_not_eventually Z).mp h hc))
  exact ultra_generator hr hp (hB.generates _) hv ht (hl _ (he _ hlt))

variable {B : Cardinal.{u} → Set (I × ℕ)} {r : I → ℕ → I × ℕ}

/-- Compression by actual labels retains the given cofinality for
the full iterated ideal, even after a site-dependent thinning. -/
theorem rowTail_tcf (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hr : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m,
      r i n ∈ B τ ∧ (i,n+1) ∈ B (rowArray k (r i n)))
    (hh : U.Eventually fun i => IsCofinal (H i)) :
    τ.IsRegular ∧ HasTrueCofinality (frame (rowArray k) (rowTailIdeal U r H)) (length τ) := by
  have ha := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  apply (hB.generates τ).tcf_of_eventually ha hpr (rowTailIdeal_proper hu.1 hh)
  · apply hB.below_of_avoids ha hpr
    intro ρ hρ
    have hv := rowTail_avoids (r := r) hk hp hw hB hu ht
      (U.eventually_mono hr (by
        rintro i ⟨m,hm⟩
        exact ⟨m,fun n hn => (hm n hn).2⟩)) hρ
    have he : (rowTailIdeal U r H).Eventually (fun p => p ∉ B ρ) :=
      rowTailIdeal_eventually.mpr (U.eventually_mono hv (by
        rintro i ⟨m,hm⟩
        exact ⟨m,fun n hn _ => hm n hn⟩))
    exact (rowTailIdeal U r H).subset_small he (fun _ hi h => h hi)
  apply rowTailIdeal_eventually.mpr
  apply U.eventually_mono hr
  rintro i ⟨m,hm⟩
  exact ⟨m,fun n hn _ => (hm n hn).1⟩

end InfinitaryCombinatorics.PCF

/-!
# One finite list per level, all horizontal ultrafilters

The choice of replacement columns depends only on the prescribed club,
top label and generator system, not on the horizontal ultrafilter or on
the thinning at each site.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ μ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}

/-- Every replacement is taken at the very same finite successor
height as its source. -/
def packetCoord (p : I → ℕ → I) (i : I) (n : ℕ) : I × ℕ := (p i n,n+1)

/-- Each packet is finite, while its width need not be bounded.
Only sites in the given trace of the top generator carry an obligation. -/
structure FinitePacketMap (k : I → Cardinal.{u}) (C : Set I) (τ : Cardinal.{u})
    (B : Cardinal.{u} → Set (I × ℕ)) (F : ℕ → Set I) (p : I → ℕ → I) : Prop where
  finite : ∀ n, (F n).Finite
  label : ∀ n, ∀ j ∈ F n, (j,n+1) ∈ B τ ∧ finStep (k j) (n+1) < τ ∧
    OnSupport (fun i => finStep (k i) (n+1)) C (finStep (k j) (n+1))
  trace : ∀ i ∈ C, (i,0) ∈ B τ → ∃ m : ℕ, ∀ n ≥ m, p i n ∈ F n ∧
    (i,n+1) ∈ B (finStep (k (p i n)) (n+1))

/-- The finite choices are made before quantifying over horizontal
ultrafilters. Neither an initial-segment closure nor a local bounded
product computation is used. -/
theorem finitePacketMap_exists [Nonempty I] (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (ht : τ < μ)
    (hrow : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun i => finStep (k i) (n+1)) C ν →
      ν ∈ range (fun i => finStep (k i) (n+1))) :
    ∃ F p, FinitePacketMap k C τ B F p := by
  classical
  choose F hf hl hc using fun n => rowTrace_cover hk hp hB ht n (hrow n)
  have ex (i : I) (n : ℕ) : ∃ j : I, i ∈ C → (i,n+1) ∈ B τ →
      j ∈ F n ∧ (i,n+1) ∈ B (finStep (k j) (n+1)) := by
    by_cases h : i ∈ C ∧ (i,n+1) ∈ B τ
    · obtain ⟨j,hj⟩ := hc n i h.1 h.2
      exact ⟨j,fun _ _ => hj⟩
    exact ⟨i,fun hi hmem => (h ⟨hi,hmem⟩).elim⟩
  choose p hq using ex
  obtain ⟨s,hs⟩ := bounded_finStep_height τ
  refine ⟨fun n => {j ∈ F n | s ≤ n},p,
    fun n => (hf n).subset (show {j ∈ F n | s ≤ n} ⊆ F n from fun _ h => h.1),?_,
    fun i hi hmem => ?_⟩
  · intro n j hj
    have hm := (hl n j hj.1).1
    have ho : OnSupport (rowArray k) (B τ) (finStep (k j) (n+1)) :=
      subset_pcfClosure (rowArray_regular hk) _ hm
    exact ⟨hm,lt_of_le_of_ne (Order.lt_succ_iff.mp
      ((below_iff_onSupport (rowArray_regular hk)).mp (hB.generates _).small _ ho))
      (hs n hj.2 _),(hl n j hj.1).2⟩
  obtain ⟨m,hm⟩ := omegaStep_tail (hk i) (rowArray_regular hk)
    (rowArray_progressive hk hp) (hw i) (r := fun n => (i,n+1))
    (fun _ => rfl) (hB.generates _)
  refine ⟨max s m,fun n hn => ?_⟩
  obtain ⟨hj,hj'⟩ := hq i n hi (hB.transitive _ _ hmem (hm _ (max_le_iff.mp hn).2))
  exact ⟨⟨hj,(max_le_iff.mp hn).1⟩,hj'⟩

/-- The top trace of *this* ultrafilter supplies all the sites
required by a fixed packet map. -/
theorem FinitePacketMap.eventually (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, p i n ∈ F n ∧
      packetCoord p i n ∈ B τ ∧ (i,n+1) ∈ B (rowArray k (packetCoord p i n)) := by
  let g (i : I) := (i,0)
  have ha := rowArray_regular hk
  have hg (i) : #I < rowArray k (g i) :=
    (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
  have hev := (hu.small_or_compl_small (· ∈ (g ⁻¹' B τ))).resolve_left
    (ultra_generator (a := rowArray k ∘ g) (fun i => ha (g i)) hg
      ((hB.generates _).comap g ha hg) hu ht)
  apply U.eventually_mono (U.eventually_and hc hev)
  intro i hi
  obtain ⟨m,hm⟩ := h.trace i hi.1 hi.2
  exact ⟨m,fun n hn => ⟨(hm n hn).1,(h.label n _ (hm n hn).1).1,(hm n hn).2⟩⟩

/-- All cofinal thinnings, even ones chosen separately at each
site, give the prescribed tcf on one common countable support. -/
theorem FinitePacketMap.tcf (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    {H : I → Set ℕ} (hh : U.Eventually fun i => IsCofinal (H i)) :
    let J := rowTailIdeal U (packetCoord p) H
    J.IsProper ∧ J.Eventually (· ∈ (packetIndex F univ)) ∧
      τ.IsRegular ∧ HasTrueCofinality (frame (rowArray k) J) (length τ) := by
  have he := h.eventually hk hp hB hu hc ht
  refine ⟨rowTailIdeal_proper hu.1 hh,rowTailIdeal_eventually.mpr ?_,
    rowTail_tcf hk hp hw hB hu ht (U.eventually_mono he ?_) hh⟩
  · apply U.eventually_mono he
    rintro i ⟨m,hm⟩
    exact ⟨m,fun n hn _ => mem_iUnion₂.mpr
      ⟨n,mem_univ _,p i n,(hm n hn).1,rfl⟩⟩
  rintro i ⟨m,hm⟩
  exact ⟨m,fun n hn => (hm n hn).2⟩

end InfinitaryCombinatorics.PCF

/-!
# Recovering the original horizontal cofinality after column choices

The ideal at a site can vary with the site. No reversal of the order
of the two ideal quantifiers is made here.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}

/-- Choose any free ultrafilter separately at every site. Compute the
true cofinality of the selected vertical product (in its original
ambient array), then take the product of the resulting labels modulo
the *original* horizontal ultrafilter. The result is still τ. -/
theorem FinitePacketMap.interchange (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (D : I → Ideal ℕ) (hd : ∀ i, (D i).IsUltrafilterDual)
    (he : ∀ i m, (D i).Eventually fun n => m ≤ n) :
    ∃ b : I → Cardinal.{u}, (∀ i, (b i).IsRegular) ∧
      (∀ i, HasTrueCofinality (frame (rowArray k)
        ((D i).pushforward (packetCoord p i))) (length (b i))) ∧
      (U.Eventually fun i => Order.succ (omegaStep (k i)) ≤ b i ∧ b i ≤ τ) ∧
      HasTrueCofinality (frame b U) (length τ) := by
  classical
  let V (i) := (D i).pushforward (packetCoord p i)
  have hv (i) : (V i).IsUltrafilterDual := (hd i).pushforward _
  have hr := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  choose b hb hs using fun i => ultra_tcf_indexed hr (hv i)
  refine ⟨b,hb,hs,?_,?_⟩
  · apply U.eventually_mono (h.eventually hk hp hB hu hc ht)
    rintro i ⟨m,hm⟩
    have hg := ((hv i).small_or_compl_small (· ∈ (B (b i)))).resolve_left
      (ultra_generator hr hpr (hB.generates _) (hv i) (hs i))
    have hmem : OnSupport (rowArray k) (B (b i)) (Order.succ (omegaStep (k i))) := by
      apply omegaStep_support (hk i) hr (hw i) (r := fun n => (i,n+1)) (fun _ => rfl)
      intro t
      by_contra hn
      have he' : (D i).Eventually (fun n => packetCoord p i n ∈ B (b i)) := hg
      apply (hd i).1.not_eventually_of_forall_not _ ((D i).eventually_and (he i (max m t)) he')
      rintro n ⟨hl,hv'⟩
      exact hn ⟨n,(le_max_right _ _).trans hl,
        hB.transitive _ _ hv' (hm _ ((le_max_left _ _).trans hl)).2.2⟩
    have he' : (V i).Eventually (· ∈ (B τ)) :=
      (D i).eventually_mono (he i m) fun n hn => (hm n hn).2.1
    exact ⟨Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp
      (hB.generates _).small _ hmem),Order.lt_succ_iff.mp
      ((cofBelow_iff _ (hs i) _).mp ((hB.generates τ).small _ (hv i)
        (fun hn => ((hv i).small_iff_not_eventually _).mp hn he')))⟩
  let H : I → Set ℕ := fun _ => univ
  have hh : U.Eventually (fun i => IsCofinal (H i)) :=
    U.eventually_of_forall fun _ n => ⟨n,mem_univ _,le_rfl⟩
  obtain ⟨_,_,ht',hs'⟩ := h.tcf hk hp hw hB hu hc ht hh
  have hle : (rowTailIdeal U (packetCoord p) H).Le (U.fubini V) := by
    intro Z hZ
    change U.Eventually (fun i => ((OrdinalProduct.onSet (H i)).pushforward
      (packetCoord p i)).Small Z) at hZ
    apply U.eventually_mono hZ
    intro i hi
    have hh' : (OrdinalProduct.onSet (H i)).Eventually
        (fun n => ¬ Z (packetCoord p i n)) :=
      (OrdinalProduct.onSet (H i)).subset_small hi fun _ hn => not_not.mp hn
    obtain ⟨m,hm⟩ := OrdinalProduct.onSet_eventually_iff.mp hh'
    exact (D i).subset_small (he i m) fun n hn hl => hm n hl (mem_univ _) hn
  obtain ⟨s⟩ := strict_scale_of_tcf hr hs' ht'
  have hf := tcf_of_scale _ ht' ((s.withLargerIdeal _ hle).toScale (hu.fubini V hv).1)
  obtain ⟨ν,_,htν⟩ := ultra_tcf_indexed hb hu
  have hi (x) : #I < rowArray k x := by
    have hle' : #I ≤ #(I × ℕ) := mk_le_of_injective
      (show Function.Injective (fun i : I => (i,(0 : ℕ))) from fun _ _ e => congrArg Prod.fst e)
    exact hle'.trans_lt (hpr x)
  have hx : ν = τ := unique_tcf _ (fubini_tcf hr hi V hv hs hu htν) hf
  exact hx ▸ htν

end InfinitaryCombinatorics.PCF

/-!
# A cut robust under common thinnings of the heights

First minimise the bound for which *every* cofinal thinning of one
set of levels returns cofinally often below the bound at almost all
sites. Quantification over the thinnings precedes the horizontal
ultrafilter quantifier. Reversing these two would require a new argument.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)} {F : ℕ → Set I}
  {p : I → ℕ → I} {U : Ideal I} {R : Set ℕ}

/-- A fixed upper cut which almost every site revisits cofinally
inside any prescribed cofinal subset. -/
def RecurrentPacket (k : I → Cardinal.{u}) (p : I → ℕ → I)
    (U : Ideal I) (R : Set ℕ) (χ : Cardinal.{u}) : Prop :=
  IsCofinal R ∧ ∀ S ⊆ R, IsCofinal S →
    U.Eventually fun i => IsCofinal {n ∈ S | rowArray k (packetCoord p i n) < χ}

/-- A true cofinality on the packet for every set of heights and
coordinate predicate which is seen cofinally at almost all sites. -/
theorem FinitePacketMap.support (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    {T : Set (I × ℕ)}
    (he : U.Eventually fun i => IsCofinal {n ∈ R | packetCoord p i n ∈ T}) :
    OnSupport (rowArray k) (packetIndex F R ∩ T) τ := by
  let H (i) := {n ∈ R | packetCoord p i n ∈ T}
  let J := rowTailIdeal U (packetCoord p) H
  obtain ⟨hj,_,ht',hs⟩ := h.tcf hk hp hw hB hu hc ht (H := H) he
  have hev : J.Eventually (· ∈ (packetIndex F R ∩ T : Set (I × ℕ))) := by
    apply rowTailIdeal_eventually.mpr
    apply U.eventually_mono (h.eventually hk hp hB hu hc ht)
    rintro i ⟨m,hm⟩
    exact ⟨m,fun n hn hv => ⟨mem_iUnion₂.mpr ⟨n,hv.1,p i n,(hm n hn).1,rfl⟩,hv.2⟩⟩
  obtain ⟨V,hv,hle⟩ := exists_ultrafilterDual_ideal_extending J hj
  obtain ⟨s⟩ := strict_scale_of_tcf (rowArray_regular hk) hs ht'
  exact ⟨V,hv,fun hsmall => (hv.small_iff_not_eventually _).mp hsmall (hle _ hev),
    tcf_of_scale _ ht' ((s.withLargerIdeal V hle).toScale hv.1)⟩

/-- The *same* packet map recovers a finite-row packet on every
horizontal support of the requested kind. -/
theorem FinitePacketMap.packet (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    FiniteRowPacket k C τ F := by
  refine ⟨h.finite,fun n j hj => (h.label n j hj).2,?_,fun S hs => ?_⟩
  · apply (belowIdeal _ _).subset_small (hB.generates τ).small
    intro x hx
    obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hx
    exact (h.label n _ hj).1
  refine (h.support hk hp hw hB hu hc ht (R := S) (T := univ) ?_).mono inter_subset_left
  apply U.eventually_of_forall
  intro i m
  obtain ⟨n,hn,hln⟩ := hs m
  exact ⟨n,⟨hn,trivial⟩,hln⟩

/-- The chosen recurrent cut makes lower thresholds avoidable on
a further thinning of any common cofinal set. No completeness of U
beyond finite intersections is needed. -/
theorem recurrentPacket_min (k : I → Cardinal.{u}) (p : I → ℕ → I)
    (hu : U.IsUltrafilterDual) :
    ∃ R χ, RecurrentPacket k p U R χ ∧
      ∀ ξ < χ, ∀ S ⊆ R, IsCofinal S → ∃ T ⊆ S, IsCofinal T ∧
        U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ T → ξ < rowArray k (packetCoord p i n) := by
  classical
  let A := {η : Cardinal.{u} | ∃ R, RecurrentPacket k p U R η}
  obtain ⟨L,hL⟩ := Cardinal.bddAbove_of_small (s := range (rowArray k))
  have hb : Order.succ L ∈ A := by
    refine ⟨univ,fun n => ⟨n,trivial,le_rfl⟩,fun S _ hs => U.eventually_of_forall ?_⟩
    intro i m
    obtain ⟨n,hn,hln⟩ := hs m
    exact ⟨n,⟨hn,Order.lt_succ_iff.mpr (hL (mem_range_self _))⟩,hln⟩
  obtain ⟨χ,⟨R,hr⟩,hmin⟩ := Cardinal.lt_wf.has_min A ⟨_,hb⟩
  refine ⟨R,χ,hr,fun ξ hξ S _ hs => ?_⟩
  have hn : ¬ RecurrentPacket k p U S ξ := fun hv => hmin ξ ⟨S,hv⟩ hξ
  unfold RecurrentPacket at hn
  have hx := not_and.mp hn hs
  push Not at hx
  obtain ⟨T,ht,ht',hne⟩ := hx
  have hsmall := (hu.small_or_compl_small _).resolve_right hne
  obtain ⟨z,hz⟩ := bounded_finStep_height ξ
  refine ⟨T,ht,ht',U.subset_small hsmall fun i hi m => ?_⟩
  by_contra hno
  apply hi
  refine ⟨max z m,fun n hn hT => ?_⟩
  exact lt_of_le_of_ne (le_of_not_gt fun h => hno ⟨n,⟨hT,h⟩,(max_le_iff.mp hn).2⟩)
    (hz n (max_le_iff.mp hn).1 (k (p i n))).symm

/-- The recurrent cut for the *given* U is a persistent pcf cut on
the same finite packets. -/
theorem FinitePacketMap.recurrent (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    ∃ R χ, PersistentPacket k F R χ τ ∧ RecurrentPacket k p U R χ ∧
      ∀ ξ < χ, ∀ S ⊆ R, IsCofinal S → ∃ T ⊆ S, IsCofinal T ∧
        U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ T → ξ < rowArray k (packetCoord p i n) := by
  obtain ⟨R,χ,hr,hl⟩ := recurrentPacket_min k p hu
  refine ⟨R,χ,⟨hr.1,?_,?_⟩,hr,hl⟩
  · by_contra! hn
    apply hu.1.not_eventually_of_forall_not _ (hr.2 R Subset.rfl hr.1)
    intro i hi
    obtain ⟨n,⟨_,hn'⟩,_⟩ := hi 0
    exact hn'.not_ge (hn.trans zero_le)
  intro S hS hs ξ hξ
  obtain ⟨T,hT,ht',he⟩ := hl _ hξ S hS hs
  apply h.support hk hp hw hB hu hc ht
  apply U.eventually_mono (U.eventually_and (hr.2 T (hT.trans hS) ht') he)
  rintro i ⟨hi,m,hm⟩ z
  obtain ⟨n,⟨hn,hlo⟩,hln⟩ := hi (max m z)
  exact ⟨n,⟨hT hn,hm _ (max_le_iff.mp hln).1 hn,hlo⟩,(max_le_iff.mp hln).2⟩

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous lower cuts on a single sequence of levels

The diagonal thinning uses only the countability of the actual packet
support. The horizontal ideal is unchanged and is not assumed to be
countably complete.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)} {F : ℕ → Set I}
  {p : I → ℕ → I} {U : Ideal I} {R : Set ℕ}

/-- Simultaneously meet countably many dense demands modulo bounded
sets of levels. No closure of a demand under thinning is required. -/
theorem packet_fusion (hr : IsCofinal R) (P : ℕ → Set ℕ → Prop)
    (hd : ∀ m, ∀ S ⊆ R, IsCofinal S → ∃ T ⊆ S, IsCofinal T ∧ P m T) :
    ∃ S ⊆ R, IsCofinal S ∧ ∀ m, ∃ T, P m T ∧ ∃ l : ℕ, ∀ n ≥ l, n ∈ S → n ∈ T := by
  classical
  let X := {S : Set ℕ // S ⊆ R ∧ IsCofinal S}
  have step (m : ℕ) (S : X) : ∃ T : X, T.val ⊆ S.val ∧ P m T.val := by
    obtain ⟨T,hT,ht,hp⟩ := hd m S.val S.property.1 S.property.2
    exact ⟨⟨T,hT.trans S.property.1,ht⟩,hT,hp⟩
  choose f hf hg using step
  let A : ℕ → X := Nat.rec (motive := fun _ => X) ⟨R,Subset.rfl,hr⟩ f
  have ha : Antitone fun m => (A m).val := antitone_nat_of_succ_le fun m => hf m (A m)
  choose z hz hl using fun m => (A m).property.2 m
  refine ⟨range z,?_,fun m => ⟨z m,mem_range_self _,hl m⟩,fun m => ?_⟩
  · rintro _ ⟨m,rfl⟩
    exact (A m).property.1 (hz m)
  obtain ⟨t,ht⟩ := ((finite_lt_nat (m+1)).image z).exists_le
  refine ⟨(A (m+1)).val,hg m (A m),t+1,?_⟩
  rintro _ hle ⟨l,rfl⟩
  have hb : m+1 ≤ l := le_of_not_gt fun hn =>
    hle.not_gt (Nat.lt_succ_of_le (ht _ ⟨l,hn,rfl⟩))
  exact ha hb (hz l)

/-- One set of levels now works for every lower bound. As before,
the finite time at a site may depend on the lower bound. -/
def UniformPacketCut (k : I → Cardinal.{u}) (p : I → ℕ → I)
    (U : Ideal I) (R : Set ℕ) (χ : Cardinal.{u}) : Prop :=
  RecurrentPacket k p U R χ ∧ ∀ ξ < χ, U.Eventually fun i =>
    ∃ m : ℕ, ∀ n ≥ m, n ∈ R → ξ < rowArray k (packetCoord p i n)

theorem FinitePacketMap.uniform (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    ∃ R χ, PersistentPacket k F R χ τ ∧ UniformPacketCut k p U R χ := by
  classical
  obtain ⟨R,χ,hR,hr,hd⟩ := h.recurrent hk hp hw hB hu hc ht
  let A := {x ∈ packetIndex F R | rowArray k x < χ}
  have hlim := hR.factorLimit hk
  have ha (ξ) (hξ : ξ < χ) : ∃ x ∈ A, ξ < rowArray k x := by
    obtain ⟨x,hx,hl⟩ := hlim.2 ξ hξ
    exact ⟨x.val,⟨x.property,hl⟩,hx⟩
  obtain ⟨x,hx,_⟩ := ha 0 hR.2.1
  letI : Nonempty A := ⟨⟨x,hx⟩⟩
  have hct : A.Countable := (packetIndex_countable h.finite R).mono
    (show A ⊆ packetIndex F R from fun _ h => h.1)
  letI := hct.to_subtype
  obtain ⟨e,he⟩ := exists_surjective_nat A
  let P (l : ℕ) (T : Set ℕ) := U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ T →
    rowArray k (e l).val < rowArray k (packetCoord p i n)
  obtain ⟨S,hs,hS,hsel⟩ := packet_fusion hr.1 P (fun l => hd _ (e l).property.2)
  refine ⟨S,χ,⟨hS,hR.2.1,fun T hT => hR.2.2 T (hT.trans hs)⟩,
    ⟨hS,fun T hT => hr.2 T (hT.trans hs)⟩,fun ξ hξ => ?_⟩
  obtain ⟨y,hy,hxy⟩ := ha ξ hξ
  obtain ⟨l,hl⟩ := he ⟨y,hy⟩
  obtain ⟨T,hT,t,ht'⟩ := hsel l
  unfold P at hT
  rw [hl] at hT
  apply U.eventually_mono hT
  rintro i ⟨m,hm⟩
  exact ⟨max t m,fun n hn hmem => hxy.trans
    (hm n (max_le_iff.mp hn).2 (ht' n (max_le_iff.mp hn).1 hmem))⟩

/-- Every common cofinal thinning gives a proper, preassigned
two-stage ideal converging to the same cut. -/
theorem UniformPacketCut.limit (h : UniformPacketCut k p U R χ)
    (hu : U.IsProper) {S : Set ℕ} (hs : S ⊆ R) (hS : IsCofinal S) :
    let H := fun i => {n ∈ S | rowArray k (packetCoord p i n) < χ}
    let J := rowTailIdeal U (packetCoord p) H
    J.IsProper ∧ J.Eventually (fun x => rowArray k x < χ) ∧
      ∀ ξ < χ, J.Eventually fun x => ξ < rowArray k x := by
  refine ⟨rowTailIdeal_proper hu (h.1.2 S hs hS),rowTailIdeal_eventually.mpr
    (U.eventually_of_forall fun _ => ⟨0,fun _ _ hmem => hmem.2⟩),fun ξ hξ => ?_⟩
  apply rowTailIdeal_eventually.mpr
  apply U.eventually_mono (h.2 _ hξ)
  rintro i ⟨m,hm⟩
  exact ⟨m,fun n hn hv => hm n hn (hs hv.1)⟩

end InfinitaryCombinatorics.PCF

/-!
# A countable cut seen by the prescribed horizontal ultrafilter

We obtain a statement in the order of the *original base indices*.
The single packet map is fixed even before choosing that ultrafilter.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} [LinearOrder I] {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)} {F : ℕ → Set I}
  {p : I → ℕ → I} {U : Ideal I} {R : Set ℕ} {t : I}

/-- The cut simultaneously bounds the original sites, is approached
by their finite replacements from below, and is revisited after every
common unbounded thinning. -/
theorem UniformPacketCut.sites (h : UniformPacketCut k p U R (k t))
    (hm : FinitePacketMap k C τ B F p)
    (hr : PersistentPacket k F R (k t) τ)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (hg : StrictMono k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hbad : τ ∉ range (fun i => Order.succ (omegaStep (k i)))) :
    U.Eventually (· ∈ (Iio t)) ∧
      (∀ j < t, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ R → j < p i n) ∧
      ∀ S ⊆ R, IsCofinal S → U.Eventually fun i => IsCofinal {n ∈ S | p i n < t} := by
  have hf := hm.packet hk hp hw hB hu hc ht
  have hh (S : Set ℕ) (hS : S ⊆ R) (hs : IsCofinal S) :
      U.Eventually fun i => IsCofinal {n ∈ S | p i n < t} := by
    apply U.eventually_mono (h.1.2 S hS hs)
    intro i hi m
    obtain ⟨n,⟨hn,hl⟩,hln⟩ := hi m
    exact ⟨n,⟨hn,hg.lt_iff_lt.mp ((lt_finStep_succ (k (p i n)) n).trans hl)⟩,hln⟩
  refine ⟨?_,fun j hj => ?_,hh⟩
  · apply U.eventually_mono (U.eventually_and
      (hm.eventually hk hp hB hu hc ht) (hh R Subset.rfl hr.1))
    rintro i ⟨⟨m,hmi⟩,hhi⟩
    obtain ⟨n,⟨_,hn⟩,hl⟩ := hhi m
    have ho : OnSupport (rowArray k) (B (rowArray k (packetCoord p i n))) (finStep (k i) (n+1)) :=
      subset_pcfClosure (rowArray_regular hk) _ (hmi n hl).2.2
    have hi : finStep (k i) (n+1) ≤ finStep (k (p i n)) (n+1) :=
      Order.lt_succ_iff.mp ((below_iff_onSupport (rowArray_regular hk)).mp
        (hB.generates _).small _ ho)
    exact lt_of_le_of_lt (hg.le_iff_le.mp ((finStep_strictMono_base _).le_iff_le.mp hi)) hn
  obtain ⟨_,_,l,_,hjl,hlt⟩ :=
    hr.base_hits hf hk hp hw hbad Subset.rfl hr.1 _ (hg hj)
  apply U.eventually_mono (h.2 _ hlt)
  rintro i ⟨m,hmi⟩
  refine ⟨m,fun n hn hmem => hg.lt_iff_lt.mp ?_⟩
  by_contra! hle
  exact (finStep_lt ((hle.trans_lt hjl).trans (lt_omegaStep _)) (omegaStep_singular (hk l)) (n+1)).not_ge
    (hmi n hn hmem).le

variable {δ μ : Cardinal.{u}} {b : Point δ → Cardinal.{u}}

/-- Conditional on failure of the global ω+1 conclusion, the choices
of club, missing label, generators and finite replacements precede
the quantifier over all witnessing horizontal ultrafilters. -/
theorem FiniteRowClub.prescribed_packet_of_failure (hf : FiniteRowClub b μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < b i)
    (hg : StrictMono b) (hc : ContinuousBelow b)
    (he : ∀ ξ < μ, ∃ i, ξ < b i)
    (hw : ∀ i, pseudopower (omegaStep (b i)) = Order.succ (omegaStep (b i)))
    (hbad : ¬ OmegaOneClub b μ) {D : Set (Point δ)} (hD : IsClub D) :
    ∃ E ⊆ D, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (b j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (b j))) ∧
      ∃ B F p, JechSystem (rowArray b) B ∧ FinitePacketMap b E τ B F p ∧
        ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually (· ∈ E) →
          HasTrueCofinality (frame (fun j => Order.succ (omegaStep (b j))) U) (length τ) →
          ∃ R t, PersistentPacket b F R (b t) τ ∧ UniformPacketCut b p U R (b t) ∧
            Order.IsSuccLimit t ∧ Order.cof (Iio t) = ℵ₀ ∧ (b t).IsSingular ∧
            b t < τ ∧ τ ≤ pseudopower (b t) ∧ U.Eventually (· ∈ (Iio t)) ∧
            (∀ j < t, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ R → j < p i n) ∧
            ∀ S ⊆ R, IsCofinal S → U.Eventually fun i => IsCofinal {n ∈ S | p i n < t} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose C hC hrow using hf
  let E := D ∩ ⋂ n, C n
  have hE : IsClub E := hD.inter hcf (IsClub.iInter hcf hω hC)
  have hn : ¬ ∀ τ < μ, OnSupport (fun j => Order.succ (omegaStep (b j))) E τ →
      τ ∈ range (fun j => Order.succ (omegaStep (b j))) := fun h => hbad ⟨E,hE,h⟩
  push Not at hn
  obtain ⟨τ,ht,hs,hb⟩ := hn
  have h0 (i) := (hu.trans (hk i)).le
  have hp' (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨B,hB⟩ := jech_9_5 (rowArray_regular h0) (rowArray_progressive h0 hp')
  obtain ⟨F,p,hm⟩ := finitePacketMap_exists h0 hp' hw hB ht (C := E)
    (fun n ν hν ho => hrow n ν hν (ho.mono fun _ hi => mem_iInter.mp hi.2 n))
  refine ⟨E,inter_subset_left,hE,τ,ht,hs,hb,B,F,p,hB,hm,fun U hu' hE' ht' => ?_⟩
  have hF := hm.packet h0 hp' hw hB hu' hE' ht'
  obtain ⟨R,χ,hR,hcut⟩ := hm.uniform h0 hp' hw hB hu' hE' ht'
  obtain ⟨t,htlim,rfl,_⟩ := hR.location hF h0 hp' hg hc he hw ht hb
  have hrep := hR.representable hF h0 hp'
  exact ⟨R,t,hR,hcut,htlim,(hc.cof_eq_at hg htlim).symm.trans (hR.cof hm.finite h0 hp').2,
    hrep.1,hrep.2.1,hrep.le_pp.trans_eq (ppGammaStrict_cof hrep.1),
    hcut.sites hm hR h0 hp' hg hw hB hu' hE' ht' hb⟩

end InfinitaryCombinatorics.PCF
