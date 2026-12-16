import InfinitaryCombinatorics.PCF.Sh805.PrefixSpectrumClosure

/-!
# Finite height readings over a stationary self-address set
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- Both heights use the convention that zero is the first positive
successor. Realization uses a genuine tail law on S below i. -/
def TailRowLevel (k : Point δ → Cardinal.{u}) (S : Set (Point δ))
    (i : Point δ) (n m : ℕ) : Prop :=
  ∃ U, CutLaw S i U ∧ HasTrueCofinality (frame (pairedRow k (fun _ => n)) U)
    (length (finStep (k i) (m+1)))

/-- On a stationary family of fixed addresses, the prefix is covered
by its own terminal generator. There are no fixed finite row product
assumptions in this hypothesis. -/
structure SelfRowCap (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (S : Set (Point δ)) (d : ℕ) : Prop where
  plateau : TracePlateau k μ G S d
  system : JechSystem (rowArray k) G
  limit : ∀ i ∈ S, Order.IsSuccLimit i
  below : ∀ i ∈ S, horizontalRow k 0 i < μ
  cover : ∀ i ∈ S, ∀ j ∈ S, j < i → (j,0) ∈ G (horizontalRow k 0 i)

/-- Includes non-tail laws on the entire original prefix. -/
theorem SelfRowCap.bound (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hi : i ∈ S) (hn : d ≤ n)
    (ht : OnSupport (pairedRow k (fun _ => n)) (S ∩ Iio i) τ) :
    τ ≤ horizontalRow k 0 i := by
  obtain ⟨U,hu,hs,hv⟩ := ht
  have he := (hu.small_or_compl_small _).resolve_left hs
  exact pairedRow_le_of_generator hk hp h.system hu hv (U.eventually_mono he fun j hj =>
    h.system.transitive _ (j,0) (h.cover i hi j hj.1 hj.2) (h.plateau.tail j hj.1 n hn))

theorem SelfRowCap.finite_height (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hi : i ∈ S) (hn : d < n)
    (ht : OnSupport (pairedRow k (fun _ => n)) (S ∩ Iio i) τ)
    (hl : k i < τ) : ∃ m ≥ n, τ = finStep (k i) (m+1) := by
  have hu := h.bound hk hp hi hn.le ht
  have he : horizontalRow k 0 i < finStep (omegaStep (k i)) (n+1) :=
    finStep_strictMono _ (Nat.succ_lt_succ (Nat.zero_le d |>.trans_lt hn))
  exact finite_level_of_row (h.plateau.singular _ hi) hl (hu.trans_lt he)
    (h.plateau.rows n _ (hu.trans_lt (h.below _ hi)) (ht.mono inter_subset_left))

theorem SelfRowCap.law_height (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hn : d < n) (hu : CutLaw S i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length τ)) :
    ∃ m ≥ n, τ = finStep (k i) (m+1) := by
  refine h.finite_height hk hp hi hn
    ⟨U,hu.ultra,fun hh => (hu.ultra.small_iff_not_eventually _).mp hh hu.sites,ht⟩ ?_
  exact hu.lower hc hg (h.limit _ hi) (h.plateau.singular _ hi)
    (fun t => finStep_regular (hk t) n) (fun _ => lt_finStep_succ _ n) ht

end InfinitaryCombinatorics.PCF

/-!
# A finite upper bound on all realized heights, including at countable cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
theorem SelfRowCap.exists_height (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hl : i ∈ StrictLimitPoints S) (hn : d < n) :
    ∃ m ≥ n, TailRowLevel k S i n m := by
  obtain ⟨U,hu⟩ := prefix_cut_exists hl
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun j => finStep_regular (hk j) n) hu.ultra
  obtain ⟨m,hm,rfl⟩ := h.law_height hk hp hg hc hi hn hu ht
  exact ⟨m,hm,U,hu,ht⟩

/-- The maximum below is taken on the *whole* prefix. We only need
a bound on the heights; no tail witness for this maximum is asserted. -/
theorem SelfRowCap.height_ceiling (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hl : i ∈ StrictLimitPoints S) (hn : d < n) :
    ∃ r : ℕ, ∀ m, TailRowLevel k S i n m → m ≤ r := by
  obtain ⟨j,hj⟩ := hl.1
  obtain ⟨t,ht,_,hti⟩ := hl.2 j hj
  obtain ⟨τ,hτ,hmax,_⟩ := support_maximum (a := pairedRow k (fun _ => n))
    (fun j => finStep_regular (hk j) n) (fun j => (hp j).trans (lt_finStep_succ _ n))
    (show (S ∩ Iio i).Nonempty from ⟨t,ht,hti⟩)
  have bound (m) (hm : TailRowLevel k S i n m) : finStep (k i) (m+1) ≤ τ := by
    obtain ⟨U,hu,ht⟩ := hm
    exact hmax _ ⟨U,hu.ultra,fun hs => (hu.ultra.small_iff_not_eventually _).mp hs
      hu.sites,ht⟩
  obtain ⟨m,_,hm⟩ := h.exists_height hk hp hg hc hi hl hn
  obtain ⟨r,_,he⟩ := h.finite_height hk hp hi hn hτ ((lt_finStep_succ _ m).trans_le (bound m hm))
  exact ⟨r,fun s hs => Nat.le_of_succ_le_succ
    ((finStep_strictMono _).le_iff_le.mp ((bound s hs).trans_eq he))⟩

end InfinitaryCombinatorics.PCF

/-!
# Same-law substitution at a prescribed finite row height
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- Compose one genuine inner witness per supporting point, keeping the
outer law exactly as given. The input support at each inner point is S,
not the potentially much smaller outer support A. -/
theorem CutLaw.substitute_height (hU : CutLaw A i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (ha : ∀ j ∈ A, TailRowLevel k S j n m)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length τ)) :
    ∃ W, CutLaw S i W ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length τ) := by
  let a := pairedRow k (fun _ => n)
  have hr (j) : (a j).IsRegular := finStep_regular (hk j) n
  have hx (j) : ∃ W : Ideal (Point δ), ∃ ρ, W.IsUltrafilterDual ∧
      HasTrueCofinality (frame a W) (length ρ) ∧
      (j ∈ A → CutLaw S j W ∧ ρ = finStep (k j) (m+1)) := by
    by_cases hj : j ∈ A
    · obtain ⟨W,hW,hw⟩ := ha j hj
      exact ⟨W,_,hW.ultra,hw,fun _ => ⟨hW,rfl⟩⟩
    exact ⟨_,_,Ideal.excludePoint_isUltrafilterDual j,principal_tcf a hr j,
      fun hh => (hj hh).elim⟩
  choose V b hV hv hb using hx
  have hb' (j) : (b j).IsRegular := by
    obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed hr (hV j)
    exact unique_tcf _ hρ' (hv j) ▸ hρ
  have hm (j) : (pairedRow k (fun _ => m) j).IsRegular := finStep_regular (hk j) m
  obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed hm hU.ultra
  have hτ : τ.IsRegular := unique_tcf _ hν' ht ▸ hν
  have ht' := tcf_of_eventual_eq hm hb' hU.ultra.1 hτ
    (U.eventually_mono hU.sites fun j hj => (hb j hj.1).2.symm) ht
  refine ⟨U.fubini V,⟨hU.ultra.fubini _ hV,?_,?_⟩,
    fubini_tcf hr (fun j => (hp j).trans (lt_finStep_succ _ n)) V hV hv hU.ultra ht'⟩
  · exact U.eventually_mono hU.sites fun j hj =>
      (V j).eventually_mono (hb j hj.1).1.sites
        fun t ht => ⟨ht.1,(show t < j from ht.2).trans (show j < i from hj.2)⟩
  intro t hti
  exact U.eventually_mono (U.eventually_and hU.sites (hU.finalSeg t hti)) fun j hj =>
    (hb j hj.1.1).1.finalSeg t hj.2

end InfinitaryCombinatorics.PCF

/-!
# Reflection on a single club for countably many realized row heights
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- On a single club, every retained label is accumulated at every
point. Only clubs are intersected; the stationary fibres are not. -/
theorem recurrent_height_club (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary S) (Z : ℕ → Set (Point δ)) :
    ∃ D : Set (Point δ), IsClub D ∧ D ⊆ StrictLimitPoints S ∧
      ∀ m, (Z m ∩ D).Nonempty → D ⊆ StrictLimitPoints (Z m) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have hx (m) : ∃ A : Set (Point δ), IsClub A ∧
      ((Z m ∩ A).Nonempty → A ⊆ StrictLimitPoints (Z m)) := by
    by_cases hz : PcfProject.Stationary (Z m)
    · exact ⟨_,strictLimitPoints_isClub hcf (stationary_isCofinal hz),fun _ => Subset.rfl⟩
    obtain ⟨A,hA,havoid⟩ := (not_stationary_iff_exists_club_avoids _).mp hz
    exact ⟨A,hA,fun ⟨i,hi⟩ => (havoid i hi.2 hi.1).elim⟩
  choose F hF hf using hx
  refine ⟨StrictLimitPoints S ∩ ⋂ m, F m,(strictLimitPoints_isClub hcf
    (stationary_isCofinal hs)).inter hcf (IsClub.iInter hcf hω hF),inter_subset_left,?_⟩
  rintro m ⟨i,hi⟩ j hj
  exact hf m ⟨i,hi.1,mem_iInter.mp hi.2.2 m⟩ (mem_iInter.mp hj.2 m)

theorem SelfRowCap.propagate (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hn : d < n)
    (hm : n ≤ m) (hsub : A ⊆ S) (ha : ∀ j ∈ A, TailRowLevel k S j n m) (hU : CutLaw A i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length τ)) :
    ∃ r ≥ m, τ = finStep (k i) (r+1) ∧ TailRowLevel k S i n r := by
  obtain ⟨W,hW,hv⟩ := hU.substitute_height hk hp ha ht
  obtain ⟨r,hmr,hr⟩ := h.law_height hk hp hg hc hi (hn.trans_le hm) (hU.enlarge hsub) ht
  exact ⟨r,hmr,hr,W,hW,hr ▸ hv⟩

end InfinitaryCombinatorics.PCF

/-!
# The peak height is attained throughout one stationary trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- m is the actual maximum of the realized tail heights, not an
externally imposed height bound. -/
def RowPeak (k : Point δ → Cardinal.{u}) (S : Set (Point δ))
    (i : Point δ) (n m : ℕ) : Prop :=
  TailRowLevel k S i n m ∧ ∀ r ≥ n, TailRowLevel k S i n r → r ≤ m

theorem SelfRowCap.lift_height (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hn : d < n) (hm : n ≤ m)
    (hl : i ∈ StrictLimitPoints {j ∈ S | TailRowLevel k S j n m}) :
    ∃ r ≥ m, TailRowLevel k S i n r := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hl
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (hk j) m) hU.ultra
  obtain ⟨r,hr,_,hv⟩ := h.propagate (A := {j ∈ S | TailRowLevel k S j n m})
    hk hp hg hc hi hn hm (fun _ hj => hj.1)
    (fun _ hj => hj.2) hU ht
  exact ⟨r,hr,hv⟩

theorem SelfRowCap.peak (h : SelfRowCap k μ G S d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hn : d < n) :
    ∃ m ≥ n, ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ S ∩ D, RowPeak k S i n m := by
  let Z (r) := {j ∈ S | TailRowLevel k S j n r}
  obtain ⟨D,hD,hl,ha⟩ := recurrent_height_club hd hu h.plateau.stationary Z
  let R := {r | n ≤ r ∧ (Z r ∩ D).Nonempty}
  obtain ⟨i,hi,hi'⟩ := stationary_meets_club h.plateau.stationary hD
  obtain ⟨l,hl',hl''⟩ := h.exists_height hk hp hg hc hi (hl hi') hn
  have hr : R.Nonempty := ⟨l,hl',i,⟨hi,hl''⟩,hi'⟩
  obtain ⟨t,ht⟩ := h.height_ceiling hk hp hg hc hi (hl hi') hn
  have hfin : R.Finite := by
    refine (finite_Iic t).subset ?_
    intro r hr'
    obtain ⟨p,hp',hp''⟩ := h.lift_height hk hp hg hc hi hn hr'.1 (ha r hr'.2 hi')
    exact hp'.trans (ht p hp'')
  obtain ⟨m,hm,hmax⟩ := Set.exists_max_image R id hfin hr
  refine ⟨m,hm.1,D,hD,?_⟩
  rintro j ⟨hj,hj'⟩
  have hle (r) (hr' : n ≤ r) (he : TailRowLevel k S j n r) : r ≤ m :=
    hmax r ⟨hr',j,⟨hj,he⟩,hj'⟩
  obtain ⟨r,hmr,he⟩ := h.lift_height hk hp hg hc hj hn hm.1 (ha m hm.2 hj')
  exact ⟨le_antisymm (hle _ (hm.1.trans hmr) he) hmr ▸ he,hle⟩

end InfinitaryCombinatorics.PCF

/-!
# Any tail law must fix a common peak
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- At the maximal height, composing with earlier peak witnesses cannot
increase the height and the original finite-row hypothesis prevents a
decrease. This holds on a common thinning for arbitrary preassigned U. -/
theorem SelfRowCap.fixed_peak (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hn : d < n) (hm : n ≤ m) (hj : RowPeak k S i n m)
    (ha : A ⊆ S) (hpeak : ∀ j ∈ A, TailRowLevel k S j n m) (hU : CutLaw A i U) :
    HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length (finStep (k i) (m+1))) := by
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (hk j) m) hU.ultra
  obtain ⟨r,hmr,he,hr⟩ := h.propagate hk hp hg hc hi hn hm ha hpeak hU ht
  have hre : r = m := le_antisymm (hj.2 _ (hm.trans hmr) hr) hmr
  subst r
  exact he ▸ ht

theorem SelfRowCap.bounded_peak (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hn : d < n) (hm : n ≤ m) (hj : RowPeak k S i n m)
    (ha : A ⊆ S) (hpeak : ∀ j ∈ A, TailRowLevel k S j n m)
    (hl : i ∈ StrictLimitPoints A) :
    HasTrueCofinality (frame (pairedRow k (fun _ => m)) (cutWindow (A ∩ Iio i) i hl.1))
      (length (finStep (k i) (m+1))) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hl
  apply tcf_of_all_extensions (fun j => finStep_regular (hk j) m)
    (fun j => (hp j).trans (lt_finStep_succ _ m)) (cutWindow.positive hU hU.sites)
  intro W hW hw
  exact h.fixed_peak hk hp hg hc hi hn hm hj ha hpeak (cutWindow.law hW hw Subset.rfl).1

end InfinitaryCombinatorics.PCF

/-!
# One stationary trace fixes unboundedly many row heights simultaneously
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- The input height is d+n+1, so every positive index beyond d is
tested. The output p n need not equal that input. -/
structure CommonPeakRows (k : Point δ → Cardinal.{u}) (S A : Set (Point δ))
    (d : ℕ) (p : ℕ → ℕ) : Prop where
  sub : A ⊆ S
  stationary : PcfProject.Stationary A
  lower : ∀ n, d+n+1 ≤ p n
  peak : ∀ i ∈ A, ∀ n, RowPeak k S i (d+n+1) (p n)
  fixed : ∀ i ∈ A, ∀ n, ∀ U, CutLaw A i U →
    HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U) (length (finStep (k i) (p n + 1)))
  bounded : ∀ i ∈ A, ∀ n, ∀ X ⊆ A, ∀ hi : i ∈ StrictLimitPoints X,
    HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (cutWindow (X ∩ Iio i) i hi.1))
      (length (finStep (k i) (p n + 1)))

theorem SelfRowCap.common_peaks (h : SelfRowCap k μ G S d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) :
    ∃ p D, IsClub D ∧ CommonPeakRows k S (S ∩ D) d p := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have hl (n : ℕ) : d < d+n+1 := Nat.lt_succ_of_le (Nat.le_add_right d n)
  choose p hpn F hF hf using fun n => h.peak hd hu hk hp hg hc (hl n)
  let D := ⋂ n, F n
  have hD : IsClub D := IsClub.iInter hcf hω hF
  have hmix (i) (hi : i ∈ S ∩ D) (n) : RowPeak k S i (d+n+1) (p n) :=
    hf n i ⟨hi.1,mem_iInter.mp hi.2 n⟩
  refine ⟨p,D,hD,inter_subset_left,stationary_inter_isClub hcf h.plateau.stationary hD,
    hpn,hmix,?_,?_⟩
  · intro i hi n U hU
    exact h.fixed_peak hk hp hg hc hi.1 (hl n) (hpn n) (hmix _ hi n)
      inter_subset_left (fun _ hj => (hmix _ hj n).1) hU
  intro i hi n X hx hX
  exact h.bounded_peak hk hp hg hc hi.1 (hl n) (hpn n) (hmix _ hi n)
    (hx.trans inter_subset_left) (fun _ hj => (hmix _ (hx hj) n).1) hX

end InfinitaryCombinatorics.PCF

/-!
# A uniform platform cut from the unshifted terminal addresses
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- Fixed terminal addresses are needed here. A right-shifted address
need not have a finite height over its source coordinate. -/
theorem RecurrentPrefixTower.self_cap (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (hA : PcfProject.Stationary A) (ha : TowerAddresses k b T A id) :
    ∃ S ⊆ A, ∃ d, SelfRowCap k μ G S d := by
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have hAE := ha.sub.trans (h.sub.trans hq)
  have hst : PcfProject.Stationary (⋃ n, A ∩ P n) := by
    refine stationary_mono ?_ hA
    intro j hj
    obtain ⟨n,hn⟩ := hR.levels.cover _ (hR.sub (he (hAE hj)))
    exact mem_iUnion.mpr ⟨n,hj,hn⟩
  obtain ⟨n,hn⟩ := exists_stationary_of_stationary_iUnion_of_small hcf hω hst
  have hP := hR.levels.level n
  have hcap : TracePlateau k μ G (A ∩ P n) (r n) :=
    ⟨hn,fun _ hj => hP.singular _ hj.2,
      fun l τ ht hs => hP.rows l τ ht (hs.mono inter_subset_right),
      fun _ hj => hP.tail _ hj.2⟩
  refine ⟨A ∩ P n,inter_subset_left,r n,hcap,hR.system,
    fun _ hj => hR.limits _ (he (hAE hj.1)),?_,?_⟩
  · intro i hi
    have heq : horizontalRow k 0 i = b i := ha.value _ hi.1
    exact heq.trans_lt (h.table.active i (h.active (ha.sub hi.1))).below
  intro i hi j hj hji
  have heq : horizontalRow k 0 i = b i := ha.value _ hi.1
  rw [heq]
  exact (h.table.active i (h.active (ha.sub hi.1))).cover _ (hAE hj.1) hji

end InfinitaryCombinatorics.PCF

/-!
# Genuine canonical finite rows with unbounded heights on the same stationary family
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- Simultaneous exact products at self sites and genuine terminal
failure at stationary many external limits. The two sets of receiving
cuts are deliberately not identified. -/
theorem RecurrentPrefixTower.canonical_self_rows (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (hA : PcfProject.Stationary A) (ha : TowerAddresses k b T A id) :
    ∃ S ⊆ A, ∃ d p L, IsClub L ∧ SelfRowCap k μ G S d ∧ CommonPeakRows k S (S ∩ L) d p ∧
      ∀ X ⊆ S ∩ L, IsCofinal X →
      PcfProject.Stationary {i ∈ T | b i < μ ∧ b i ∉ range (horizontalRow k 0) ∧
        omegaSquareStep (k i) < b i ∧ i ∈ StrictLimitPoints X ∧
        ∃ hi : ∃ j, j < i, HasTrueCofinality
          (frame (horizontalRow k 0) (cutWindow (X ∩ Iio i) i hi)) (length (b i))} := by
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨S,hS,d,hs⟩ := h.self_cap hd hu hR hq he hA ha
  obtain ⟨p,L,hL,hl⟩ := hs.common_peaks hd hu h0 hp hg hc
  refine ⟨S,hS,d,p,L,hL,hs,hl,?_⟩
  intro X hx hco
  simpa only [Set.image_id] using ha.unavoidable h hd hu h0 hp hR.system hq
    (hx.trans (inter_subset_left.trans hS)) hco

end InfinitaryCombinatorics.PCF
