import InfinitaryCombinatorics.PCF.MinimalPpTails
import InfinitaryCombinatorics.PCF.Sh805.LawThinning

/-!
# Finite windows and cuts of uncountable cofinality

The transfer across a finite window uses one and the same cut law.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section TerminalCutLaw

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}

theorem CutLaw.pure (h : CutLaw C i U) (hm : μ.IsSingular)
    (hk : ∀ j, ℵ₀ ≤ k j) (hb : ∀ j, k j < μ)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (n : ℕ) (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν)) :
    finStep (k i) (n+1) ≤ ν := by
  by_cases hv : ν < μ
  · obtain ⟨j,hj⟩ := hr n ν hv ⟨U,h.ultra,fun hn =>
      (h.ultra.small_iff_not_eventually _).mp hn
        (U.eventually_mono h.sites fun _ ht' => ht'.1),ht⟩
    have hl := h.lower hc hg hi hs (fun j => finStep_regular (hk j) n)
      (fun _ => lt_finStep_succ _ n) ht
    have hij : i ≤ j := le_of_not_gt fun hji =>
      (finStep_lt (hg hji) hs (n+1)).not_ge (hl.le.trans_eq hj.symm)
    exact ((finStep_strictMono_base _).monotone (hg.monotone hij)).trans_eq hj
  exact (finStep_lt (hb i) hm _).le.trans (le_of_not_gt hv)

end TerminalCutLaw

section FiniteBandTest

variable {I : Type u} {a : I → Cardinal.{u}} {B : Cardinal.{u} → Set I}
  {χ ν : Cardinal.{u}} {U : Ideal I}

/-- No generator from the first m positive successors of χ hits x. -/
def aboveFiniteBand (B : Cardinal.{u} → Set I) (χ : Cardinal.{u}) (m : ℕ) (x : I) : Prop :=
  ∀ n < m, x ∉ B (finStep χ (n+1))

theorem aboveFiniteBand.eventually_iff (hr : ∀ x, (a x).IsRegular) (hp : ∀ x, #I < a x)
    (hB : JechSystem a B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame a U) (length ν)) (hl : χ < ν) (m : ℕ) :
    U.Eventually (aboveFiniteBand B χ m) ↔ finStep χ m < ν := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨j,hj⟩ := mem_finStep_interval hl hn
    apply ultra_generator hr hp (hB.generates ν) hu ht
    exact U.subset_small h fun i hi hv => hv j.val j.isLt (hj ▸ hi)
  induction m with
  | zero => exact fun _ => U.eventually_of_forall fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    intro hm
    have he := ih (((finStep_strictMono _) (Nat.lt_succ_self m)).trans hm)
    have hn : U.Eventually fun i => i ∉ B (finStep χ (m+1)) :=
      (hu.eventually_or_eventually_not (· ∈ B (finStep χ (m+1)))).resolve_left
        fun h => hm.not_ge (hB.tcf_le_of_mem hu ht h)
    apply U.eventually_mono (U.eventually_and he hn)
    intro i hi n h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | ht'
    · exact hi.2
    exact hi.1 n ht'

end FiniteBandTest

section CutWindow

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}

theorem cutWindow.positive {hi : ∃ t, t < i} (hu : CutLaw C i U) (hx : U.Eventually (· ∈ X)) :
    (cutWindow X i hi).IsProper := by
  rintro ⟨t,ht,h⟩
  exact hu.ultra.1.not_eventually_false
    (U.eventually_mono (U.eventually_and hx (hu.finalSeg t ht))
      fun j hj => h j hj.1 hj.2 trivial)

theorem CutLaw.window (h : CutLaw C i U) (hk : ∀ j, ℵ₀ ≤ k j)
    (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hi' : ∃ t, t < i) (hs : (k i).IsSingular)
    {m : ℕ}
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length (finStep (k i) (m+1)))) :
    ∃ X ⊆ C ∩ Iio i, U.Eventually (· ∈ X) ∧
      ∀ V : Ideal (Point δ), V.IsUltrafilterDual → (cutWindow X i hi').Le V →
        HasTrueCofinality (frame (horizontalRow k 0) V) (length (finStep (k i) (m+1))) := by
  let a := horizontalRow k 0
  have hr (j) : (a j).IsRegular := rowArray_regular hk (j,0)
  have hp' (j) : #(Point δ) < a j := (hp j).trans (base_lt_horizontalRow k 0 j)
  obtain ⟨B,hB⟩ := jech_9_5 hr hp'
  let τ := finStep (k i) (m+1)
  have ho := (aboveFiniteBand.eventually_iff hr hp' hB h.ultra ht
    (lt_finStep_succ _ _) m).mpr (finStep_strictMono _ (Nat.lt_succ_self _))
  have hb := (h.ultra.small_or_compl_small (· ∈ B τ)).resolve_left
    (ultra_generator hr hp' (hB.generates τ) h.ultra ht)
  let X := {j ∈ C ∩ Iio i | j ∈ B τ ∧ aboveFiniteBand B (k i) m j}
  have hx : X ⊆ C ∩ Iio i := fun _ hj => hj.1
  refine ⟨X,hx,U.eventually_and h.sites (U.eventually_and hb ho),?_⟩
  intro V hv hl
  obtain ⟨hV,he⟩ := cutWindow.law hv hl hx
  obtain ⟨ρ,_,ht'⟩ := ultra_tcf_indexed hr hv
  have hρ := hV.lower hc hg hi hs hr (base_lt_horizontalRow k 0) ht'
  have hlo := (aboveFiniteBand.eventually_iff hr hp' hB hv ht' hρ m).mp
    (V.eventually_mono he fun _ hj => hj.2.2)
  have hhi : ρ ≤ τ := hB.tcf_le_of_mem hv ht' (V.eventually_mono he fun _ hj => hj.2.1)
  have heq : ρ = τ := le_antisymm hhi (by
    unfold τ
    rw [finStep_succ]
    exact Order.succ_le_iff.mpr hlo)
  rw [heq] at ht'
  exact ht'

end CutWindow

section UpperBarrier

variable {I : Type u} {κ ν : Cardinal.{u}} {k : I → Cardinal.{u}}
  {K U : Ideal I} {N m : ℕ} {g : I → ℕ}

structure FiniteWindow (k : I → Cardinal.{u}) (K : Ideal I)
    (κ : Cardinal.{u}) (m : ℕ) : Prop where
  proper : K.IsProper
  base : ∀ j, ℵ₀ ≤ k j
  width : ∀ j, #I < k j
  next : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j))
  target : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
    HasTrueCofinality (frame (fun j => Order.succ (omegaStep (k j))) V)
      (length (finStep κ (m+1)))
  lower : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V → ∀ g ν,
    HasTrueCofinality (frame (pairedRow k g) V) (length ν) → κ < ν
  pure : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V → ∀ n ν,
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν) →
      finStep κ (n+1) ≤ ν

/-- The endpoint itself reads above the band; every graph
strictly higher modulo a legal law reads inside that band. -/
structure UpperBarrier (k : I → Cardinal.{u}) (K : Ideal I)
    (κ : Cardinal.{u}) (N : ℕ) (g : I → ℕ) : Prop where
  diverges : HeightDiverges K g
  high : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V → ∀ ν,
    HasTrueCofinality (frame (pairedRow k g) V) (length ν) → finStep κ N < ν
  last : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V → ∀ f : I → ℕ,
    (V.Eventually fun j => g j < f j) → ∀ ν,
      HasTrueCofinality (frame (pairedRow k f) V) (length ν) → ν ≤ finStep κ N

theorem FiniteWindow.barrier (h : FiniteWindow k K κ m) (hN : m < N) :
    ∃ g, UpperBarrier k K κ N g := by
  classical
  have hr := rowArray_regular h.base
  have hp := rowArray_progressive h.base h.width
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  let D (j : I) (n : ℕ) := aboveFiniteBand B κ N (j,n+1)
  have hiff (V : Ideal I) (hv : V.IsUltrafilterDual) (hl : K.Le V) (f : I → ℕ)
      (ν) (ht : HasTrueCofinality (frame (pairedRow k f) V) (length ν)) :
      (V.Eventually fun j => D j (f j)) ↔ finStep κ N < ν :=
    aboveFiniteBand.eventually_iff hr hp hB (hv.pushforward _)
      ((raw_height_iff h.base h.width hv _ _).mpr ht) (h.lower V hv hl f ν ht) N
  have ha (n : ℕ) (hn : N ≤ n) : K.Eventually fun j => D j n := by
    apply heightSlab.descend
    intro V hv hl
    obtain ⟨ρ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
      (fun j => finStep_regular (h.base j) n) hv
    exact (hiff V hv hl _ _ ht).mpr (((finStep_strictMono _) (Nat.lt_succ_of_le hn)).trans_le
      (h.pure _ hv hl n ρ ht))
  have hb : K.Eventually fun j => ∃ n : ℕ, ∀ t ≥ n, ¬ D j t := by
    apply heightSlab.descend
    intro V hv hl
    refine V.eventually_mono
      (raw_height_trap h.base h.width h.next hB hv (h.target V hv hl)).enter ?_
    rintro j ⟨n,hn⟩
    exact ⟨n,fun t ht hD => hD m hN (hn t ht)⟩
  obtain ⟨f,hf,hmax⟩ := last_height_hit (D := D) (f := fun _ => N) hb (ha N le_rfl)
  have hd : HeightDiverges K f := by
    intro n
    exact K.eventually_mono (hmax (fun _ => max N (n+1)) (ha _ (le_max_left _ _)))
      fun _ hi => (le_max_right N (n+1)).trans hi
  obtain ⟨g,hg,hh⟩ := divergent_last_fibre hb hf hd
  refine ⟨g,hg,fun V hv hl ν ht => (hiff _ hv hl _ ν ht).mp
    (hl _ (K.eventually_mono hh fun _ hi => hi.1)),?_⟩
  intro V hv hl f' hgt ν ht
  refine le_of_not_gt fun hlo => hv.1.not_eventually_false ?_
  exact V.eventually_mono
    (V.eventually_and (hl _ hh : V.Eventually fun j => D j (g j) ∧ ∀ l > g j, ¬ D j l)
      (V.eventually_and hgt ((hiff V hv hl f' ν ht).mpr hlo)))
    fun _ hi => hi.1.2 _ hi.2.1 hi.2.2

end UpperBarrier

section CutHeightLaw

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)} {m n : ℕ}
variable {hi : ∃ t, t < i}

theorem CutLaw.finiteWindow (h : CutLaw C i U) (hm : μ.IsSingular)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hb : ∀ j, k j < μ)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hlim : Order.IsSuccLimit i) (hi' : ∃ t, t < i) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length (finStep (k i) (m+1)))) :
    ∃ X ⊆ C ∩ Iio i, U.Eventually (· ∈ X) ∧
      FiniteWindow k (cutWindow X i hi') (k i) m := by
  obtain ⟨Y,hy,hy',hV⟩ := h.window hk hp hc hg hlim hi' hs ht
  refine ⟨Y,hy,hy',cutWindow.positive h hy',hk,hp,hw,hV,?_,?_⟩
  · exact fun _ hv hl f _ ht' => (cutWindow.law hv hl hy).1.lower hc hg hlim hs
      (fun j => finStep_regular (hk j) (f j)) (fun _ => lt_finStep_succ _ _) ht'
  exact fun _ hv hl n _ ht' => (cutWindow.law hv hl hy).1.pure
    hm hk hb hc hg hlim hs hr n ht'

theorem cutWindow.countable (hp : (cutWindow X i hi).IsProper)
    {g : Point δ → ℕ} (hd : HeightDiverges (cutWindow X i hi) g) :
    ∃ t : ℕ → Point δ, (∀ n, t n < i) ∧ ∀ j < i, ∃ n, j < t n := by
  have hb (n : ℕ) : ∃ x < i, ∀ j ∈ X, x < j → n < g j := by
    obtain ⟨x,hx,ht⟩ := hd n
    exact ⟨x,hx,fun j hj h => not_not.mp (ht j hj h)⟩
  choose t ht h using hb
  refine ⟨t,ht,?_⟩
  intro j hj
  by_contra! hn
  apply hp
  refine ⟨j,hj,fun y hy he _ => ?_⟩
  exact (lt_irrefl (g y)) (h (g y) y hy ((hn _).trans_lt he))

theorem cutWindow.countable_presentation (hp : (cutWindow X i hi).IsProper)
    {g : Point δ → ℕ} (hd : HeightDiverges (cutWindow X i hi) g) :
    ∃ P : ℕ → Point δ → Prop,
      ∀ V : Ideal (Point δ), (cutWindow X i hi).Le V ↔ ∀ n, V.Eventually (P n) := by
  obtain ⟨t,ht,h⟩ := countable hp hd
  refine ⟨fun n j => j ∈ X ∧ t n < j,fun V => ⟨?_,?_⟩⟩
  · exact fun hl n => hl _ ⟨t n,ht n,fun _ hj he hn => hn ⟨hj,he⟩⟩
  rintro he S ⟨x,hx,hs⟩
  obtain ⟨n,hn⟩ := h x hx
  exact V.subset_small (he n) fun j hj h' => hs j h'.1 (hn.trans h'.2) hj

end CutHeightLaw

section BarrierLadder

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)} {m n : ℕ}
variable {hi : ∃ t, t < i}

theorem cutWindow.cof (hp : (cutWindow X i hi).IsProper) (hx : i ∈ StrictLimitPoints C)
    {g : Point δ → ℕ} (hd : HeightDiverges (cutWindow X i hi) g) :
    Order.cof (Iio i) = ℵ₀ := by
  letI : Nonempty (Iio i) := ⟨⟨hi.choose,hi.choose_spec⟩⟩
  letI : NoMaxOrder (Iio i) := ⟨fun y => by
    obtain ⟨z,_,hy,hz⟩ := hx.2 _ y.property
    exact ⟨⟨z,hz⟩,hy⟩⟩
  obtain ⟨t,ht,hh⟩ := countable hp hd
  let s (l : ℕ) : Iio i := ⟨t l,ht l⟩
  have hc : IsCofinal (range s) := by
    intro y
    obtain ⟨l,hl⟩ := hh y.val y.property
    exact ⟨s l,mem_range_self _,hl.le⟩
  exact le_antisymm ((Order.cof_le hc).trans
    (le_aleph0_iff_set_countable.mpr (countable_range _))) Order.aleph0_le_cof

theorem cutWindow.read_many (hp : (cutWindow X i hi).IsProper)
    {g : Point δ → ℕ} (hd : HeightDiverges (cutWindow X i hi) g)
    {Y : Type} [Countable Y] [Nonempty Y] (a : Y → Point δ → Cardinal.{u})
    (hr : ∀ y j, (a y j).IsRegular) (hw : ∀ y j, #(Point δ) < a y j) :
    ∃ (e : ℕ → Point δ) (b : Y → Cardinal.{u}), StrictMono e ∧ (∀ n, e n ∈ X) ∧
      let K := (Ideal.finiteSet ℕ).pushforward e
      (cutWindow X i hi).Le K ∧
      (∀ y, HasTrueCofinality (frame (a y) K) (length (b y))) ∧
      ∀ V : Ideal (Point δ), V.IsUltrafilterDual → K.Le V →
        ∀ y, HasTrueCofinality (frame (a y) V) (length (b y)) := by
  classical
  obtain ⟨P,hP⟩ := countable_presentation hp hd
  obtain ⟨V,hv,hl⟩ := exists_ultrafilterDual_ideal_extending _ hp
  have he : LawPositive (fun U => ∀ n, U.Eventually (P n)) X :=
    ⟨V,hv,(hP _).mp hl,hl _ ⟨hi.choose,hi.choose_spec,fun _ hj _ hn => hn hj⟩⟩
  have hn (U : Ideal (Point δ)) (_ : U.IsUltrafilterDual) (_ : U.Eventually (· ∈ X))
      (h : ∀ n, U.Eventually (P n)) : ∀ j, U ≠ Ideal.excludePoint j := by
    rintro j rfl
    exact (lt_irrefl _) ((Ideal.excludePoint_eventually_iff j (fun t => g j < g t)).mp
      ((hP _).mpr h _ (hd (g j))))
  obtain ⟨q,hq⟩ := exists_surjective_nat Y
  obtain ⟨e,b,hinc,hE,hp',ht,hv'⟩ :=
    simultaneous_frechet_minima he hn (a := a ∘ q) (fun n => hr (q n)) (fun n => hw (q n))
  choose z hz using hq
  refine ⟨e,b ∘ z,hinc,hE,(hP _).mpr hp',?_,?_⟩
  · intro y
    simpa only [Function.comp_apply,hz] using ht (z y)
  intro W hW hL y
  simpa only [Function.comp_apply,hz] using hv' W hW hL (z y)

theorem cutWindow.cofinal_ladder {e : ℕ → Point δ}
    (hl : (cutWindow X i hi).Le ((Ideal.finiteSet ℕ).pushforward e)) :
    ∀ j < i, ∃ n, j < e n := by
  intro j hj
  by_contra! hn
  have he : ((Ideal.finiteSet ℕ).pushforward e).Eventually fun t => j < t :=
    hl _ ⟨j,hj,fun _ _ ht he => he ht⟩
  exact Ideal.finiteSet_isProper.not_eventually_false
    ((Ideal.finiteSet ℕ).eventually_mono (P := fun n => j < e n) he
      fun n h => (hn n).not_gt h)

end BarrierLadder

section BarrierValues

variable {I : Type u} {κ ν : Cardinal.{u}} {k : I → Cardinal.{u}}
  {K U : Ideal I} {N m : ℕ} {g : I → ℕ}
variable {W : Ideal I} {b c : ℕ → Cardinal.{u}} {p : ℕ → I → ℕ}

/-- Actual values at the barriers and at their immediate successors,
over W and every further ultrafilter. -/
structure BarrierValues (k : I → Cardinal.{u}) (K W : Ideal I) (κ : Cardinal.{u})
    (m : ℕ) (p : ℕ → I → ℕ) (b c : ℕ → Cardinal.{u}) : Prop where
  window : FiniteWindow k K κ m
  proper : W.IsProper
  refines : K.Le W
  wall : ∀ n, UpperBarrier k K κ (m + 1 + n) (p n)
  here : ∀ n, HasTrueCofinality (frame (pairedRow k (p n)) W) (length (b n))
  after : ∀ n, HasTrueCofinality (frame (pairedRow k (fun i => p n i+1)) W) (length (c n))
  lifted : ∀ V : Ideal I, V.IsUltrafilterDual → W.Le V → ∀ n,
    HasTrueCofinality (frame (pairedRow k (p n)) V) (length (b n)) ∧
    HasTrueCofinality (frame (pairedRow k (fun i => p n i+1)) V) (length (c n))

theorem BarrierValues.labels (h : BarrierValues k K W κ m p b c) (n : ℕ) :
    (b n).IsRegular ∧ κ < c n ∧ c n ≤ finStep κ (m + 1 + n) ∧
      finStep κ (m + 1 + n) < b n := by
  obtain ⟨V,hv,hl⟩ := exists_ultrafilterDual_ideal_extending _ h.proper
  have hl' : K.Le V := fun S hs => hl _ (h.refines S hs)
  obtain ⟨hb,hc⟩ := h.lifted V hv hl n
  obtain ⟨ρ,hρ,ht⟩ := ultra_tcf_indexed (a := pairedRow k (p n))
    (fun j => finStep_regular (h.window.base j) _) hv
  have hr : (b n).IsRegular := unique_tcf _ ht hb ▸ hρ
  exact ⟨hr,h.window.lower _ hv hl' _ _ hc,(h.wall n).last _ hv hl' _
    (V.eventually_of_forall fun _ => Nat.lt_succ_self _) _ hc,
    (h.wall n).high _ hv hl' _ hb⟩

theorem BarrierValues.separated (h : BarrierValues k K W κ m p b c)
    {l n : ℕ} (hb : b l ≤ finStep κ (m+1+n)) :
    W.Eventually fun i => p n i < p l i := by
  apply heightSlab.descend
  intro V hv hl
  have hl' : K.Le V := fun S hs => hl _ (h.refines S hs)
  have ha := (h.lifted _ hv hl l).1
  have hd := (h.lifted _ hv hl n).1
  have hx := (h.wall n).high _ hv hl' _ hd
  have hn : ¬ V.Eventually (fun i => p l i < p n i) := by
    intro he
    exact ((h.labels l).2.2.2.trans_le (hb.trans hx.le)).not_ge
      ((h.wall l).last _ hv hl' _ he _ hd)
  apply (hv.eventually_or_eventually_not (fun i => p n i < p l i)).resolve_right
  intro h'
  have hz := (hv.eventually_or_eventually_not (fun i => p l i < p n i)).resolve_left hn
  have heq := V.eventually_mono (V.eventually_and hz h')
    (Q := fun i => pairedRow k (p l) i = pairedRow k (p n) i)
    (fun i hi => congrArg (fun z => finStep (k i) (z + 1))
      (le_antisymm (le_of_not_gt hi.2) (le_of_not_gt hi.1)))
  have hv' := tcf_of_eventual_eq (a := pairedRow k (p l)) (b := pairedRow k (p n))
    (fun j => finStep_regular (h.window.base j) _) (fun j => finStep_regular (h.window.base j) _)
    hv.1 (h.labels l).1 heq ha
  exact (hb.trans_lt hx).ne (unique_tcf _ hv' hd)

end BarrierValues

section BarrierTurn

variable {I : Type u} {κ ν : Cardinal.{u}} {k : I → Cardinal.{u}}
  {K U : Ideal I} {N m : ℕ} {g : I → ℕ}
variable {W : Ideal I} {b c : ℕ → Cardinal.{u}} {p : ℕ → I → ℕ}

theorem BarrierValues.turn (h : BarrierValues k K W κ m p b c) (hk : ℵ₀ ≤ κ)
    (hw : pseudopower (omegaStep κ) = Order.succ (omegaStep κ)) :
    (∃ n, c n < omegaStep κ ∧ Order.succ (omegaStep κ) ≤ b n) ∨
    ((∀ n, b n < omegaStep κ) ∧
      (∀ n, ∃ l, ∀ j ≥ l, b n < b j ∧ W.Eventually fun i => p j i < p n i) ∧
      HasTrueCofinality (frame (fun l : ULift.{u} ℕ => b l.down)
        (SetIdeal.ofFilter Filter.atTop)) (length (Order.succ (omegaStep κ)))) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have hb (n) : b n < omegaStep κ := by
    have he : b n ≠ omegaStep κ := fun hx =>
      (omegaStep_singular hk).2 (hx ▸ (h.labels n).1).cof_ord
    exact lt_of_le_of_ne (le_of_not_gt fun hh => hn ⟨n,
      (h.labels n).2.2.1.trans_lt (finStep_lt_omegaStep _ _),Order.succ_le_iff.mpr hh⟩) he
  have hl (n) : finStep κ (n+1) < b n :=
    ((finStep_strictMono κ).monotone
      (show n+1 ≤ m+1+n by omega)).trans_lt (h.labels n).2.2.2
  refine ⟨hb,?_,?_⟩
  · intro n
    obtain ⟨l,hh⟩ := below_omegaStep (hb n)
    refine ⟨l,fun j hj => ?_⟩
    have hx := hh.trans_le ((finStep_strictMono κ).monotone
      (show l+1 ≤ m+1+j by omega))
    exact ⟨hx.trans (h.labels j).2.2.2,h.separated hx.le⟩
  apply progressive_tcf_of_minimal_pp (a := fun l : ULift.{u} ℕ => b l.down)
    (omegaStep_singular hk) hw (fun i => (h.labels i.down).1)
    (fun i => by simpa only [mk_uLift,mk_nat,lift_aleph0] using
      hk.trans_lt ((lt_finStep_succ κ i.down).trans (hl i.down))) (fun i => hb i.down)
  · rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  intro ξ hξ
  obtain ⟨n,hn⟩ := below_omegaStep hξ
  exact tail_eventually_iff.mpr ⟨⟨n⟩,fun j hj =>
    (hn.trans_le ((finStep_strictMono κ).monotone (Nat.succ_le_succ hj))).trans (hl j.down)⟩

end BarrierTurn

section BarrierTrace

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)} {m n : ℕ}
variable {hi : ∃ t, t < i}

theorem FiniteWindow.trace (h : FiniteWindow k (cutWindow X i hi) (k i) m)
    (hx : i ∈ StrictLimitPoints C) :
    Order.cof (Iio i) = ℵ₀ ∧
      ∃ (e : ℕ → Point δ) (p : ℕ → Point δ → ℕ) (b c : ℕ → Cardinal.{u}),
        StrictMono e ∧ (∀ n, e n ∈ X) ∧ (∀ j < i, ∃ n, j < e n) ∧
        let W := (Ideal.finiteSet ℕ).pushforward e
        HasTrueCofinality (frame (horizontalRow k 0) W) (length (finStep (k i) (m+1))) ∧
        BarrierValues k (cutWindow X i hi) W (k i) m p b c := by
  classical
  choose p hp using fun n => h.barrier (N := m+1+n) (by omega)
  let q (x : Bool × ℕ) (j : Point δ) := if x.1 then p x.2 j + 1 else p x.2 j
  let a (x) := pairedRow k (q x)
  have hr (x j) : (a x j).IsRegular := finStep_regular (h.base _) _
  have hw (x j) : #(Point δ) < a x j := (h.width j).trans (lt_finStep_succ _ _)
  obtain ⟨e,d,hinc,he,hl,ht,hv⟩ :=
    cutWindow.read_many h.proper (hp 0).diverges a hr hw
  let W := (Ideal.finiteSet ℕ).pushforward e
  have hwp : W.IsProper := Ideal.finiteSet_isProper.pushforward _
  have hterm : HasTrueCofinality (frame (horizontalRow k 0) W)
      (length (finStep (k i) (m+1))) :=
    tcf_of_all_extensions (fun j => rowArray_regular h.base (j,0))
      (fun j => (h.width j).trans (base_lt_horizontalRow k 0 j))
      hwp (fun V hv' hl' => h.target V hv' (fun S hs => hl' _ (hl S hs)))
  exact ⟨cutWindow.cof h.proper hx (hp 0).diverges,
    e,p,(fun n => d (false,n)),(fun n => d (true,n)),hinc,he,
    cutWindow.cofinal_ladder hl,hterm,h,hwp,hl,hp,
    (fun n => ht (false,n)),(fun n => ht (true,n)),
    fun V hV hL n => ⟨hv V hV hL (false,n),hv V hV hL (true,n)⟩⟩

end BarrierTrace

section TerminalStair

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)} {m n : ℕ}

def TerminalStair (k : Point δ → Cardinal.{u}) (C : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (m : ℕ) : Prop :=
  Order.cof (Iio i) = ℵ₀ ∧ ∃ (hi : ∃ t, t < i) (X : Set (Point δ)),
    X ⊆ C ∩ Iio i ∧ U.Eventually (· ∈ X) ∧
    ∃ (e : ℕ → Point δ) (p : ℕ → Point δ → ℕ) (b c : ℕ → Cardinal.{u}),
      StrictMono e ∧ (∀ n, e n ∈ X) ∧ (∀ j < i, ∃ n, j < e n) ∧
      let W := (Ideal.finiteSet ℕ).pushforward e
      HasTrueCofinality (frame (horizontalRow k 0) W) (length (finStep (k i) (m+1))) ∧
      BarrierValues k (cutWindow X i hi) W (k i) m p b c ∧
      ((∃ n, c n < omegaStep (k i) ∧ Order.succ (omegaStep (k i)) ≤ b n) ∨
      ((∀ n, b n < omegaStep (k i)) ∧
        (∀ n, ∃ l, ∀ j ≥ l, b n < b j ∧ W.Eventually fun x => p j x < p n x) ∧
        HasTrueCofinality (frame (fun l : ULift.{u} ℕ => b l.down)
          (SetIdeal.ofFilter Filter.atTop)) (length (Order.succ (omegaStep (k i))))))

theorem CutLaw.stair (h : CutLaw C i U) (hm : μ.IsSingular)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hb : ∀ j, k j < μ)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U)
      (length (finStep (k i) (m+1)))) : TerminalStair k C i U m := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  obtain ⟨Y,hy,hY,hF⟩ := h.finiteWindow hm hk hp hb hc hg hl hx.1 hs hw hr ht
  obtain ⟨hω,e,p,b,c,he,hey,hco,hτ,hv⟩ := hF.trace hx
  exact ⟨hω,hx.1,Y,hy,hY,e,p,b,c,he,hey,hco,hτ,hv,hv.turn (hk i) (hw i)⟩

end TerminalStair

section TerminalStairClub

variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- At a cut of uncountable cofinality, the terminal value cannot
undershoot its prescribed successor. No absence of upward escapes
is assumed or inferred. -/
theorem CutLaw.lower_terminal_of_uncountable
    {C : Set (Point δ)} {i : Point δ} {U : Ideal (Point δ)} {τ : Cardinal.{u}}
    (h : CutLaw C i U) (hm : μ.IsSingular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hi : Order.cof (Iio i) ≠ ℵ₀)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    Order.succ (omegaStep (k i)) ≤ τ := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  have hs := hc.singular hg hl hu (hk i)
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hlo := h.lower hc hg hl hs (fun j => rowArray_regular h0 (j,0))
    (base_lt_horizontalRow k 0) ht
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular h0 (j,0)) h.ultra
  have hreg : τ.IsRegular := unique_tcf _ hv ht ▸ hν
  apply Order.succ_le_of_lt
  apply lt_of_le_of_ne _ fun e => (omegaStep_singular (h0 i)).2 (e.symm ▸ hreg).cof_ord
  by_contra! hsmall
  obtain ⟨_,hh⟩ := below_omegaStep hsmall
  obtain ⟨m,hm'⟩ := mem_finStep_interval hlo hh.le
  exact hi (h.stair (m := m.val) hm h0 hp hb hc hg hx hs hw hr (hm' ▸ ht)).1

end TerminalStairClub

end InfinitaryCombinatorics.PCF
