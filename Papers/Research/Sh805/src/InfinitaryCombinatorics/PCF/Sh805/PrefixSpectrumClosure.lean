import InfinitaryCombinatorics.PCF.Sh805.RepeatedCutDichotomy

/-!
# Principal or limit, at the very same cofinality law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
/-- Here the support can be arbitrary and the law is fixed in advance.
No continuity of the regular labels is required. -/
theorem RecurrentPrefixTower.law_cut (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : Monotone k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hS : S ⊆ T) (hu : U.IsUltrafilterDual) (hs : U.Eventually (· ∈ S))
    (ht : HasTrueCofinality (frame b U) (length τ)) (hl : τ < μ) :
    (∃ i ∈ S, U = Ideal.excludePoint i ∧ b i = τ) ∨
      ∃ i ∈ StrictLimitPoints S, CutLaw S i U := by
  have hr (i) := (h.table.progressive hk hp i).1
  let F := {i | U.Eventually (· ∈ (Iic i : Set (Point δ)))}
  obtain ⟨j,hj⟩ := he τ hl
  have hj' : j ∈ F := by
    apply (hu.eventually_or_eventually_not (· ∈ (Iic j : Set (Point δ)))).resolve_right
    intro hn
    have hx : OnSupport b (S ∩ (Iic j)ᶜ) τ :=
      ⟨U,hu,fun hh => (hu.small_iff_not_eventually _).mp hh (U.eventually_and hs hn),ht⟩
    obtain ⟨l,hl',hb⟩ := hx.lower hr
    exact hj.not_ge ((hg (lt_of_not_ge (show ¬l ≤ j from hl'.2)).le).trans ((h.over l (hS hl'.1)).le.trans hb))
  obtain ⟨i,hi,hm⟩ := wellFounded_lt.has_min F ⟨j,hj'⟩
  by_cases hx : U = Ideal.excludePoint i
  · subst U
    exact Or.inl ⟨i,(Ideal.excludePoint_eventually_iff i _).mp hs,rfl,
      unique_tcf _ (principal_tcf b hr i) ht⟩
  have hh : U.Eventually (fun l => l ≠ i) := by
    exact (hu.eventually_or_eventually_not (fun l => l = i)).resolve_left
      fun heq => hx ((hu.pushforward_eq_excludePoint_iff_eventually_eq id i).mpr heq)
  have hc : CutLaw S i U := by
    refine ⟨hu, U.eventually_mono (U.eventually_and hs (U.eventually_and hi hh))
      (fun _ p => ⟨p.1,lt_of_le_of_ne p.2.1 p.2.2⟩),?_⟩
    intro l hl'
    apply (hu.eventually_or_eventually_not (fun t => l < t)).resolve_right
    exact fun hn => hm l (U.eventually_mono hn fun _ p => le_of_not_gt p) hl'
  exact Or.inr ⟨i,hc.strict_limit,hc⟩

end InfinitaryCombinatorics.PCF

/-!
# The bounded spectrum on an arbitrary subfamily is exactly its order closure
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
theorem RecurrentPrefixTower.tail (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hS : S ⊆ T) (hc : CutLaw S i U) :
    HasTrueCofinality (frame b U) (length (b i)) := by
  have hi := strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed
    (strictLimitPoints_mono hS hc.strict_limit)
  exact h.table.every_tail hk hp hG hq (h.active hi) (hc.enlarge (hS.trans h.active))

/-- Every below-μ law is classified on its original support; conversely
even the non-principal labels are realised on the prescribed support. -/
theorem RecurrentPrefixTower.spectrum (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hg : Monotone k) (he : ∀ ξ < μ, ∃ i, ξ < k i) (hS : S ⊆ T) (hl : τ < μ) :
    OnSupport b S τ ↔ τ ∈ b '' (S ∪ StrictLimitPoints S) := by
  constructor
  · rintro ⟨U,hu,hs,ht⟩
    rcases h.law_cut hk hp hg he hS hu ((hu.small_or_compl_small _).resolve_left hs)
      ht hl with ⟨i,hi,_,heq⟩|⟨i,hi,hc⟩
    · exact ⟨i,Or.inl hi,heq⟩
    exact ⟨i,Or.inr hi,unique_tcf _ (h.tail hk hp hG hq hS hc) ht⟩
  rintro ⟨i,hi,rfl⟩
  rcases hi with hi|hi
  · exact ⟨_,Ideal.excludePoint_isUltrafilterDual i,fun hs => hs hi,
      principal_tcf b (fun j => (h.table.progressive hk hp j).1) i⟩
  obtain ⟨U,hc⟩ := prefix_cut_exists hi
  exact ⟨U,hc.ultra,fun hs => (hc.ultra.small_iff_not_eventually _).mp hs
    (U.eventually_mono hc.sites fun _ hj => hj.1),h.tail hk hp hG hq hS hc⟩

/-- A below-μ value at a specified level leaves no freedom for the
location of its witnessing law. -/
theorem RecurrentPrefixTower.resolve_law (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hg : Monotone k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hS : S ⊆ T) (hi : i ∈ T) (hu : U.IsUltrafilterDual) (hs : U.Eventually (· ∈ S)) :
    HasTrueCofinality (frame b U) (length (b i)) ↔
      U = Ideal.excludePoint i ∨ CutLaw S i U := by
  constructor
  · intro ht
    rcases h.law_cut hk hp hg he hS hu hs ht (h.table.active i (h.active hi)).below with
        ⟨j,hj,heq,hb⟩|⟨j,hj,hc⟩
    · exact Or.inl ((h.strict.injOn (hS hj) hi hb) ▸ heq)
    have hj' := strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed
      (strictLimitPoints_mono hS hj)
    have heq := h.strict.injOn hj' hi (unique_tcf _ (h.tail hk hp hG hq hS hc) ht)
    exact Or.inr (heq ▸ hc)
  rintro (rfl|hc)
  · exact principal_tcf b (fun j => (h.table.progressive hk hp j).1) i
  exact h.tail hk hp hG hq hS hc

end InfinitaryCombinatorics.PCF

/-!
# Legal tower labels and the locations of their original addresses
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
/-- Only the original terminal row is used. At a tower limit the
address cannot precede its level. -/
theorem RecurrentPrefixTower.address_le (h : RecurrentPrefixTower k μ G E Q T V b)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ StrictLimitPoints T) (he : horizontalRow k 0 j = b i) :
    i ≤ j := by
  have hi' := strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed hi
  by_contra! hlt
  obtain ⟨l,hl,hjl,hli⟩ := hi.2 j hlt
  have hs := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) (h.accumulates hl))
  have hm := omegaStep_le (hg hjl) (hc.singular hg hs hu (hk l))
  have hle : horizontalRow k 0 j ≤ k i := Order.succ_le_of_lt (hm.trans_lt (hg hli))
  exact (h.over i hi').not_ge (he ▸ hle : b i ≤ k i)

theorem RecurrentPrefixTower.address_lt (h : RecurrentPrefixTower k μ G E Q T V b)
    (hg : StrictMono k) (hi : i ∈ T) (hj : j ∈ T) (hij : i < j)
    {l : Point δ} (he : horizontalRow k 0 l = b i) : l < j := by
  exact hg.lt_iff_lt.mp ((base_lt_horizontalRow k 0 l).trans
    (he.trans_lt (h.interleaved i hi j hj hij)))

/-- A faithful readout on a set S. The inequalities refer to the
original indices, not just to the cardinal values they encode. -/
structure TowerAddresses (k b : Point δ → Cardinal.{u})
    (T S : Set (Point δ)) (g : Point δ → Point δ) : Prop where
  sub : S ⊆ T
  value : ∀ j ∈ S, horizontalRow k 0 (g j) = b j
  lower : ∀ j ∈ S, j ≤ g j
  upper : ∀ j ∈ S, ∀ i ∈ T, j < i → g j < i

theorem TowerAddresses.strict (p : TowerAddresses k b T S g) :
    StrictMonoOn g S :=
  fun i hi j hj hij => (p.upper i hi j (p.sub hj) hij).trans_le (p.lower j hj)

theorem RecurrentPrefixTower.addresses (h : RecurrentPrefixTower k μ G E Q T V b)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hs : S ⊆ StrictLimitPoints T)
    (he : ∀ j ∈ S, b j ∈ range (horizontalRow k 0)) :
    ∃ g, TowerAddresses k b T S g := by
  have hx (j) : ∃ l, j ∈ S → horizontalRow k 0 l = b j := by
    by_cases hj : j ∈ S
    · obtain ⟨l,hl⟩ := he j hj
      exact ⟨l,fun _ => hl⟩
    exact ⟨j,fun h' => (hj h').elim⟩
  choose g hv using hx
  have hst := hs.trans (strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed)
  exact ⟨g,hst,hv,fun j hj => h.address_le hu hk hg hc (hs hj) (hv _ hj),
    fun _ hj _ hi ht => h.address_lt hg (hst hj) hi ht (hv _ hj)⟩

end InfinitaryCombinatorics.PCF

/-!
# Order closure and the pullback of the actual terminal law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
theorem TowerAddresses.restrict (p : TowerAddresses k b T S g) (hs : A ⊆ S) :
    TowerAddresses k b T A g :=
  ⟨hs.trans p.sub,fun _ hj => p.value _ (hs hj),fun _ hj => p.lower _ (hs hj),
    fun _ hj => p.upper _ (hs hj)⟩

theorem TowerAddresses.inverse (p : TowerAddresses k b T S g) :
    ∃ w : Point δ → Point δ, ∀ j ∈ S, w (g j) = j := by
  have hx (j) : ∃ t, ∀ l ∈ S, g l = j → t = l := by
    by_cases hj : j ∈ g '' S
    · obtain ⟨t,ht,rfl⟩ := hj
      exact ⟨t,fun _ hl heq => p.strict.injOn ht hl heq.symm⟩
    exact ⟨j,fun _ hl heq => (hj ⟨_,hl,heq⟩).elim⟩
  choose w hw using hx
  exact ⟨w,fun j hj => hw _ j hj rfl⟩

/-- Moving a point into its gap does not move any accumulation cut,
even after an arbitrary further restriction of the domain. -/
theorem TowerAddresses.limits (p : TowerAddresses k b T S g) (hT : IsClub T) :
    StrictLimitPoints (g '' S) = StrictLimitPoints S := by
  ext i
  constructor
  · intro hi
    refine ⟨hi.1,fun t ht => ?_⟩
    obtain ⟨_,⟨r,hr,rfl⟩,htr,hri⟩ := hi.2 _ ht
    obtain ⟨_,⟨s,hs,rfl⟩,hrs,hsi⟩ := hi.2 _ hri
    have hlt : r < s := lt_of_not_ge fun hsr =>
      hrs.not_ge (p.strict.monotoneOn hs hr hsr)
    exact ⟨s,hs,htr.trans (p.upper r hr s (p.sub hs) hlt),(p.lower s hs).trans_lt hsi⟩
  intro hi
  have hi' := strictLimitPoints_subset_of_dirSupClosed hT.dirSupClosed
    (strictLimitPoints_mono p.sub hi)
  refine ⟨hi.1,fun t ht => ?_⟩
  obtain ⟨j,hj,htj,hji⟩ := hi.2 _ ht
  exact ⟨g j,⟨j,hj,rfl⟩,htj.trans_le (p.lower j hj),p.upper j hj i hi' hji⟩

theorem TowerAddresses.pull (p : TowerAddresses k b T S g)
    {w : Point δ → Point δ} (hw : ∀ j ∈ S, w (g j) = j)
    (hU : CutLaw (g '' S) i U) :
    CutLaw S i (U.pushforward w) := by
  refine ⟨hU.ultra.pushforward _,?_,?_⟩
  · apply (Ideal.pushforward_eventually_iff _ _ _).mpr
    apply U.eventually_mono hU.sites
    rintro _ ⟨⟨j,hj,rfl⟩,hji⟩
    rw [hw _ hj]
    exact ⟨hj,(p.lower j hj).trans_lt hji⟩
  intro t ht
  obtain ⟨_,⟨r,hr,rfl⟩,htr,hri⟩ := hU.strict_limit.2 t ht
  apply (Ideal.pushforward_eventually_iff _ _ _).mpr
  apply U.eventually_mono (U.eventually_and hU.sites (hU.finalSeg _ hri))
  rintro _ ⟨⟨⟨s,hs,rfl⟩,_⟩,hrs⟩
  rw [hw _ hs]
  have hlt : r < s := lt_of_not_ge fun hsr =>
    hrs.not_ge (p.strict.monotoneOn hs hr hsr)
  exact htr.trans (p.upper r hr s (p.sub hs) hlt)

end InfinitaryCombinatorics.PCF

/-!
# Exact transfer to original terminal coordinates, including all tail laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
theorem TowerAddresses.support (p : TowerAddresses k b T S g)
    (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) :
    OnSupport (horizontalRow k 0) (g '' S) τ ↔ OnSupport b S τ := by
  have hr (i) : (horizontalRow k 0 i).IsRegular := rowArray_regular hk (i,0)
  have heq : (fun j : S => (horizontalRow k 0 ∘ g) j.val) = fun j : S => b j.val :=
    funext fun j => p.value j j.property
  rw [onSupport_image_local g hr S (fun i _ => (mk_set_le S).trans_lt
    ((hp _).trans (base_lt_horizontalRow k 0 (g i)))),
    ← possible_restrict_iff (a := horizontalRow k 0 ∘ g) (fun i => hr (g i)) S,
    ← possible_restrict_iff (fun i => (h.table.progressive hk hp i).1) S,heq]

/-- The product here is on the actual original terminal sites, not
an outer product of double readings. The law there is arbitrary. -/
theorem TowerAddresses.terminal (p : TowerAddresses k b T S g)
    (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hU : CutLaw (g '' S) i U) :
    HasTrueCofinality (frame (horizontalRow k 0) U) (length (b i)) := by
  obtain ⟨w,hw⟩ := p.inverse
  have hb (j) := (h.table.progressive hk hp j).1
  have ht := (readout_tcf_iff (a := b) w hb (fun j => (h.table.progressive hk hp j).2)
    hU.ultra (b i)).mp (h.tail hk hp hG hq p.sub (p.pull hw hU))
  refine tcf_of_eventual_eq (fun j => hb (w j)) (fun j => rowArray_regular hk (j,0))
    hU.ultra.1 (hb i) (U.eventually_mono hU.sites ?_) ht
  rintro _ ⟨⟨j,hj,rfl⟩,_⟩
  exact (congrArg b (hw j hj)).trans (p.value _ hj).symm

theorem TowerAddresses.bounded (p : TowerAddresses k b T S g)
    (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hi : i ∈ StrictLimitPoints S) :
    HasTrueCofinality
      (frame (horizontalRow k 0) (cutWindow (g '' S ∩ Iio i) i hi.1)) (length (b i)) := by
  obtain ⟨W,hW⟩ := prefix_cut_exists (show i ∈ StrictLimitPoints (g '' S) from
    (p.limits h.club).symm ▸ hi)
  apply tcf_of_all_extensions (fun j => rowArray_regular hk (j,0))
    (fun j => (hp j).trans (base_lt_horizontalRow k 0 j)) (cutWindow.positive hW hW.sites)
  intro Z hZ hz
  exact p.terminal h hk hp hG hq (cutWindow.law hZ hz Subset.rfl).1

end InfinitaryCombinatorics.PCF

/-!
# Unavoidable original terminal failures under every cofinal thinning of an address family
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
theorem TowerAddresses.spectrum (p : TowerAddresses k b T S g)
    (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hg : Monotone k) (he : ∀ ξ < μ, ∃ i, ξ < k i) (hl : τ < μ) :
    OnSupport (horizontalRow k 0) (g '' S) τ ↔ τ ∈ b '' (S ∪ StrictLimitPoints S) :=
  (p.support h hk hp).trans (h.spectrum hk hp hG hq hg he p.sub hl)

/-- Stationarily many failures of the original labels, all realised
modulo bounded sets and not just by a prescribed ultrafilter. -/
theorem TowerAddresses.unavoidable (p : TowerAddresses k b T S g)
    (h : RecurrentPrefixTower k μ G E Q T V b)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (ha : A ⊆ S) (hac : IsCofinal A) :
    PcfProject.Stationary {i ∈ T | b i < μ ∧ b i ∉ range (horizontalRow k 0) ∧
      omegaSquareStep (k i) < b i ∧ i ∈ StrictLimitPoints (g '' A) ∧
      ∃ hi : ∃ j, j < i, HasTrueCofinality
        (frame (horizontalRow k 0) (cutWindow (g '' A ∩ Iio i) i hi)) (length (b i))} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  refine stationary_mono ?_ (stationary_inter_isClub hcf h.missed
    (strictLimitPoints_isClub hcf hac))
  rintro i ⟨⟨hi,hb⟩,ha'⟩
  have p' := p.restrict ha
  exact ⟨hi,(h.table.active _ (h.active hi)).below,hb,h.sharp _ hi hb,
    (p'.limits h.club).symm ▸ ha',ha'.1,p'.bounded h hk hp hG hq ha'⟩

theorem TowerAddresses.off_club (p : TowerAddresses k b T S g)
    (hmove : ∀ j ∈ S, j < g j) : Disjoint (g '' S) T := by
  rw [Set.disjoint_left]
  rintro _ ⟨j,hj,rfl⟩ ht
  exact (lt_irrefl _ (p.upper j hj _ ht (hmove j hj)))

end InfinitaryCombinatorics.PCF

/-!
# A club-sized omitted spectrum or a stationary terminal realization
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
/-- The first option is an interleaved sequence on a club all of whose
bounded spectra miss the original terminal range. In the other option
the original addresses are either fixed on a stationary set or sit
strictly in its gaps. In particular the shifted image is not confused
with a stationary set of original sites. -/
theorem RecurrentPrefixTower.address_alternative (h : RecurrentPrefixTower k μ G E Q T V b)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hg : StrictMono k) (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ i, ξ < k i) :
    (∃ A ⊆ T, IsClub A ∧ (∀ i ∈ A, omegaSquareStep (k i) < b i) ∧
      ∀ τ < μ, OnSupport b A τ → τ ∉ range (horizontalRow k 0)) ∨
    ∃ S g, PcfProject.Stationary S ∧ TowerAddresses k b T S g ∧
      (g = id ∨ ((∀ j ∈ S, j < g j) ∧ Disjoint (g '' S) T)) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  let L := {j ∈ StrictLimitPoints T | b j ∈ range (horizontalRow k 0)}
  by_cases hL : PcfProject.Stationary L
  · right
    obtain ⟨g,hg'⟩ := h.addresses hu hk hg hc (S := L) (fun _ hj => hj.1) (fun _ hj => hj.2)
    let R := {j ∈ L | j = g j}
    let H := {j ∈ L | j < g j}
    have heither : PcfProject.Stationary (R ∪ H) := by
      refine stationary_mono ?_ hL
      intro j hj
      rcases (hg'.lower _ hj).eq_or_lt with h'|h'
      · exact Or.inl ⟨hj,h'⟩
      exact Or.inr ⟨hj,h'⟩
    rcases (stationary_union_iff hcf).mp heither with hr|hh
    · refine ⟨R,id,hr,⟨fun _ hj => hg'.sub hj.1,?_,fun _ _ => le_rfl,fun _ _ _ _ h => h⟩,
        Or.inl rfl⟩
      intro j hj
      exact (congrArg (horizontalRow k 0) hj.2).trans (hg'.value _ hj.1)
    have hp' := hg'.restrict (show H ⊆ L from fun _ hj => hj.1)
    exact ⟨H,g,hh,hp',Or.inr ⟨fun _ hj => hj.2,hp'.off_club fun _ hj => hj.2⟩⟩
  left
  obtain ⟨D,hD,havoid⟩ := (not_stationary_iff_exists_club_avoids L).mp hL
  let A := StrictLimitPoints T ∩ D
  have ha : IsClub A := (strictLimitPoints_isClub hcf h.club.isCofinal).inter hcf hD
  have hs : A ⊆ T := inter_subset_left.trans
    (strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed)
  have hbad (i) (hi : i ∈ A) : b i ∉ range (horizontalRow k 0) :=
    fun h' => havoid i hi.2 ⟨hi.1,h'⟩
  refine ⟨A,hs,ha,fun i hi => h.sharp i (hs hi) (hbad _ hi),?_⟩
  intro τ ht hw
  obtain ⟨i,hi,rfl⟩ := (h.spectrum (fun j => hu.le.trans (hk j).le) hp hG hq
    hg.monotone he hs ht).mp hw
  exact hbad i (hi.elim id (fun hx => strictLimitPoints_subset_of_dirSupClosed ha.dirSupClosed hx))

end InfinitaryCombinatorics.PCF
