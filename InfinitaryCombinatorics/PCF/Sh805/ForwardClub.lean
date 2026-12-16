import InfinitaryCombinatorics.PCF.Sh805.ColumnSpectra
import InfinitaryCombinatorics.PCF.Sh805.TerminalStairClub

/-!
# Labels obtained by genuine cut laws

A label in this image need not have its named site in the source
club. It has to be read on that same club by an actual tail law.
Composing such laws does not change the original cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem AtTail.mono (h : AtTail a C i ν) (hs : C ⊆ X) : AtTail a X i ν := by
  obtain ⟨V,hv,ht⟩ := h
  exact ⟨V,⟨hv.ultra,V.eventually_mono hv.sites fun _ hi =>
    ⟨hs hi.1,hi.2⟩,hv.finalSeg⟩,ht⟩

/-- Keep the original coordinates, including repetitions of labels. -/
def tailImage (a : Point δ → Cardinal.{u}) (C : Set (Point δ)) (i : Point δ) :
    Set (Point δ) := {t | AtTail a C i (a t)}

/-- PCF on the named image lifts back to a genuine tail law.
Only the original progressivity hypothesis is used. -/
theorem OnSupport.tailImage_lift (h : OnSupport a (tailImage a C i) ν)
    (hr : ∀ j, (a j).IsRegular) (hp : ∀ j, #(Point δ) < a j) :
    AtTail a C i ν := by
  classical
  let T := tailImage a C i
  obtain ⟨V,hv,hn,ht⟩ := h
  have he : V.Eventually (· ∈ T) := (hv.small_or_compl_small _).resolve_left hn
  obtain ⟨z,hz,_⟩ := OnSupport.lower (S := T) ⟨V,hv,hn,ht⟩ hr
  let r (t : Point δ) := if t ∈ T then t else z
  have hb (t) : AtTail a C i (a (r t)) := by
    change r t ∈ T
    unfold r
    split <;> assumption
  choose W hw hW using hb
  obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed hr hv
  have hν : ν.IsRegular := unique_tcf _ hρ' ht ▸ hρ
  have h' := tcf_of_eventual_eq hr (fun j => hr (r j)) hv.1 hν
    (V.eventually_mono he fun j hj => by
      change j ∈ T at hj
      simp only [r,if_pos hj]) ht
  refine ⟨V.fubini W,⟨hv.fubini W (fun j => (hw j).ultra),?_,?_⟩,
    fubini_tcf hr hp W (fun j => (hw j).ultra) hW hv h'⟩
  · exact (Ideal.fubini_eventually_iff V W _).mpr
      (V.eventually_of_forall fun j => (hw j).sites)
  · intro j hj
    exact (Ideal.fubini_eventually_iff V W _).mpr
      (V.eventually_of_forall fun l => (hw l).finalSeg j hj)

end InfinitaryCombinatorics.PCF

/-!
# Delete all generators over an inactive tail in one step

Compactness is used in the original product. Simply taking
the intersection of arbitrarily many large sets would not work.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

/-- Keep away from every higher-address generator, and also from
the one possible terminal value of an earlier address just above
the cut base. -/
def pruneSites (B : Cardinal.{u} → Set (Point δ)) (T : Set (Point δ))
    (ρ₀ τ : Cardinal.{u}) (a : Point δ → Cardinal.{u}) : Set (Point δ) :=
  {x | (∀ t ∈ T, x ∉ B (a t)) ∧ (ρ₀ < τ → x ∉ B ρ₀)}

theorem JechSystem.prune (hB : JechSystem a B) (hr : ∀ j, (a j).IsRegular)
    (hp : ∀ j, #(Point δ) < a j) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame a U) (length τ)) (hT : T ⊆ B τ)
    (hno : ¬ OnSupport a T τ) (ρ₀ : Cardinal.{u}) :
    U.Eventually (· ∈ (pruneSites B T ρ₀ τ a)) := by
  classical
  have h1 : U.Eventually fun x => ∀ t ∈ T, x ∉ B (a t) := by
    by_contra hn
    apply hno
    apply hB.compress hr hp (S := {x | ¬ ∀ t ∈ T, x ∉ B (a t)})
      ⟨U,hu,hn,ht⟩ hT
    intro j hj
    by_contra! h
    exact hj h
  apply U.eventually_and h1
  by_cases hl : ρ₀ < τ
  · have hn := (hu.eventually_or_eventually_not (· ∈ (B ρ₀))).resolve_left
      (fun h => hl.not_ge (hB.tcf_le_of_mem hu ht h))
    exact U.eventually_mono hn fun _ hx _ => hx
  exact U.eventually_of_forall fun _ h => (hl h).elim

theorem pruneSites.excludes (hr : ∀ j, (a j).IsRegular)
    (hp : ∀ j, #(Point δ) < a j) (hB : JechSystem a B)
    {ρ₀ : Cardinal.{u}} (hu : U.IsUltrafilterDual)
    (he : U.Eventually (· ∈ (pruneSites B T ρ₀ τ a)))
    (ht : HasTrueCofinality (frame a U) (length ν)) (hlt : ν < τ) :
    ν ≠ ρ₀ ∧ ∀ t ∈ T, a t ≠ ν := by
  have hn := ultra_generator hr hp (hB.generates ν) hu ht
  constructor
  · rintro rfl
    exact hn (U.subset_small he fun j hj hm => hm.2 hlt hj)
  intro t ht' hν
  exact hn (U.subset_small he fun j hj hm => hm.1 t ht' (hν.symm ▸ hj))

end InfinitaryCombinatorics.PCF

/-!
# The actual cut, its kernel, and the forward terminal spectrum

Start with an actual least illegal label on the trace C and one
realizing tail law. The kernel X is a large subset of C below
the cut. Every possible value in its tail image is still realized
on X. This also keeps the original μ-bound.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

structure TailKernel (a : Point δ → Cardinal.{u}) (C X : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ)) : Prop where
  regular : ∀ j, (a j).IsRegular
  prog : ∀ j, #(Point δ) < a j
  system : JechSystem a B
  law : CutLaw C i U
  value : HasTrueCofinality (frame a U) (length τ)
  newLabel : τ ∉ range a
  least : ∀ ρ < τ, OnSupport a C ρ → ρ ∈ range a
  inside : X ⊆ C ∩ Iio i
  large : U.Eventually (· ∈ X)
  top : X ⊆ B τ

theorem CutLaw.kernel (h : CutLaw C i U) (hr : ∀ j, (a j).IsRegular)
    (hp : ∀ j, #(Point δ) < a j) (ht : HasTrueCofinality (frame a U) (length τ))
    (hn : τ ∉ range a) (hl : ∀ ρ < τ, OnSupport a C ρ → ρ ∈ range a) :
    ∃ B X, TailKernel a C X i U τ B := by
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  have hb := (h.ultra.small_or_compl_small (· ∈ (B τ))).resolve_left
    (ultra_generator hr hp (hB.generates τ) h.ultra ht)
  exact ⟨B,(C ∩ Iio i) ∩ B τ,hr,hp,hB,h,ht,hn,hl,
    inter_subset_left,U.eventually_and h.sites hb,inter_subset_right⟩

theorem TailKernel.sub_top (h : TailKernel a C X i U τ B) :
    tailImage a X i ⊆ B τ := by
  intro j hj
  rw [← h.system.closed τ]
  exact AtTail.onSupport (show AtTail a X i (a j) from hj) |>.mono h.top

theorem TailKernel.status (h : TailKernel a C X i U τ B)
    (hν : AtTail a X i ν) :
    ν ≤ τ ∧ (ν < τ → ν ∈ range a) := by
  have ht := hν.onSupport
  exact ⟨Order.lt_succ_iff.mp ((below_iff_onSupport h.regular).mp
    (h.system.generates τ).small _ (ht.mono h.top)),
    fun hv => h.least ν hv (ht.mono (h.inside.trans inter_subset_left))⟩

theorem TailKernel.strict (h : TailKernel a C X i U τ B)
    {j} (hj : j ∈ tailImage a X i) : a j < τ :=
  lt_of_le_of_ne (h.status hj).1 (fun he => h.newLabel ⟨j,he⟩)

end InfinitaryCombinatorics.PCF

/-!
# A rightmost cut for a missing value

Take the least site whose final segment can no longer read τ.
Every strict interval up to it still reads τ. Neither a choice of
a normal filter nor a cardinal bound on all of PCF is needed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

structure RightmostCut (a : Point δ → Cardinal.{u}) (T : Set (Point δ))
    (τ : Cardinal.{u}) (q : Point δ) : Prop where
  inactive : ¬ OnSupport a (T ∩ Ici q) τ
  active : ∀ j < q, OnSupport a ((T ∩ Iio q) ∩ Ioi j) τ

theorem OnSupport.rightmost (ht : OnSupport a (T ∩ Ici i) τ)
    (hn : τ ∉ range a) (hr : ∀ j, (a j).IsRegular)
    (hb : ∃ t, ∀ j ≥ t, τ < a j) : ∃ q > i, RightmostCut a T τ q := by
  let A := {t | ¬ OnSupport a (T ∩ Ici t) τ}
  have ha : A.Nonempty := by
    obtain ⟨t,ha⟩ := hb
    refine ⟨t,?_⟩
    intro hx
    obtain ⟨j,hj,hle⟩ := hx.lower hr
    exact hle.not_gt (ha _ hj.2)
  obtain ⟨q,hq,hmin⟩ := wellFounded_lt.has_min A ha
  have hi : i < q := lt_of_not_ge fun h =>
    hq (ht.mono fun _ hj => ⟨hj.1,h.trans hj.2⟩)
  refine ⟨q,hi,hq,?_⟩
  intro j hj
  have h : OnSupport a (T ∩ Ici j) τ :=
    Classical.byContradiction fun hc => hmin _ hc hj
  have h' := (h.point_or_erase hr j).resolve_left fun h => hn ⟨j,h.2⟩
  rcases h'.split (Ici q) with h''|h''
  · exact (hq (h''.mono fun _ hx => ⟨hx.1.1.1,hx.2⟩)).elim
  apply h''.mono
  intro t hx
  exact ⟨⟨hx.1.1.1,show t < q from lt_of_not_ge (show ¬q ≤ t from hx.2)⟩,
    show j < t from lt_of_le_of_ne (show j ≤ t from hx.1.1.2)
    (fun e => hx.1.2 (e.symm : t = j))⟩

theorem RightmostCut.unbounded (h : RightmostCut a T τ q)
    (hr : ∀ j, (a j).IsRegular) (hi : i < q) :
    q ∈ StrictLimitPoints T := by
  refine ⟨⟨i,hi⟩,?_⟩
  intro j hj
  obtain ⟨s,hs,_⟩ := (h.active _ hj).lower hr
  exact ⟨s,hs.1.1,hs.2,hs.1.2⟩

end InfinitaryCombinatorics.PCF

/-!
# A true terminal scale on a cofinal support below a specified cut

The underlying sites are unchanged. In particular the scale is for
the entire bounded ideal on that support, not just an ultrafilter.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

def StableTerminal (k : Point δ → Cardinal.{u}) (Y : Set (Point δ))
    (q : Point δ) (τ : Cardinal.{u}) : Prop :=
  Y ⊆ Iio q ∧ q ∈ StrictLimitPoints Y ∧ ∃ hq : ∃ t, t < q,
    (cutWindow Y q hq).IsProper ∧
    HasTrueCofinality (frame (horizontalRow k 0) (cutWindow Y q hq)) (length τ) ∧
    ∀ V : Ideal (Point δ), V.IsUltrafilterDual → (cutWindow Y q hq).Le V →
      HasTrueCofinality (frame (horizontalRow k 0) V) (length τ)

theorem StableTerminal.make (hr : ∀ j, (horizontalRow k 0 j).IsRegular)
    (hp : ∀ j, #(Point δ) < horizontalRow k 0 j)
    (hs : Y ⊆ Iio q) (h : q ∈ StrictLimitPoints Y)
    (ht : ∀ V, CutLaw Y q V →
      HasTrueCofinality (frame (horizontalRow k 0) V) (length τ)) :
    StableTerminal k Y q τ := by
  have hp' := strict_cut_proper h
  have hv (V : Ideal (Point δ)) (hu : V.IsUltrafilterDual)
      (hl : (cutWindow Y q h.1).Le V) :=
    ht V (cutWindow.law hu hl (show Y ⊆ Y ∩ Iio q from fun _ hy => ⟨hy,hs hy⟩)).1
  exact ⟨hs,h,h.1,hp',tcf_of_all_extensions hr hp hp' hv,hv⟩

end InfinitaryCombinatorics.PCF

/-!
# Value on the pruned cut

All earlier addresses have terminal label at most the immediate
successor of the cut. Purging just this one exceptional label
is necessary: the base singular can itself be an ω-limit.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem TailKernel.on_pruned
    (h : TailKernel (horizontalRow k 0) C X i U τ B)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit q) (hs : (k q).IsSingular)
    {V : Ideal (Point δ)} (hv : CutLaw Y q V)
    (hx : ∀ ρ, HasTrueCofinality (frame (horizontalRow k 0) V) (length ρ) →
      AtTail (horizontalRow k 0) X i ρ)
    (hy : Y ⊆ pruneSites B (tailImage (horizontalRow k 0) X i ∩ Ici q)
      (Order.succ (k q)) τ (horizontalRow k 0)) :
    HasTrueCofinality (frame (horizontalRow k 0) V) (length τ) := by
  obtain ⟨ρ,_,ht⟩ := ultra_tcf_indexed h.regular hv.ultra
  have hρ := hx _ ht
  rcases (h.status hρ).1.eq_or_lt with rfl|hlt
  · exact ht
  obtain ⟨x,hx'⟩ := (h.status hρ).2 hlt
  have hl := hv.lower hc hg hi hs h.regular (base_lt_horizontalRow k 0) ht
  have hp := pruneSites.excludes h.regular h.prog h.system hv.ultra
    (V.eventually_mono hv.sites (fun _ hm => hy hm.1)) ht hlt
  by_cases he : q ≤ x
  · have hmem : x ∈ tailImage (horizontalRow k 0) X i := by
      change AtTail (horizontalRow k 0) X i (horizontalRow k 0 x)
      rw [hx']
      exact hρ
    exact (hp.2 x ⟨hmem,he⟩ hx').elim
  apply (hp.1 _).elim
  apply le_antisymm _ (Order.succ_le_of_lt hl)
  rw [← hx']
  exact Order.succ_le_succ (omegaStep_le (hg (lt_of_not_ge he)) hs)

theorem TailKernel.isolate
    (h : TailKernel (horizontalRow k 0) C X i U τ B)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hl : ∃ j, j < i)
    (hn : ¬ OnSupport (horizontalRow k 0) (tailImage (horizontalRow k 0) X i ∩ Ici i) τ) :
    ∃ Y ⊆ X, U.Eventually (· ∈ Y) ∧ StableTerminal k Y i τ := by
  let P := pruneSites B (tailImage (horizontalRow k 0) X i ∩ Ici i)
    (Order.succ (k i)) τ (horizontalRow k 0)
  have hp : U.Eventually (· ∈ P) := h.system.prune h.regular h.prog h.law.ultra h.value
    (inter_subset_left.trans h.sub_top) hn _
  have hy := U.eventually_and h.large hp
  refine ⟨X ∩ P,inter_subset_left,hy,StableTerminal.make h.regular h.prog
    (inter_subset_left.trans (h.inside.trans inter_subset_right))
    (h.law.accumulates hl hy) ?_⟩
  intro V hv
  exact h.on_pruned hc hg hi hs hv (fun _ ht =>
    AtTail.mono ⟨V,hv,ht⟩ inter_subset_left) inter_subset_right

end InfinitaryCombinatorics.PCF

/-!
# Prune on the actual rightmost terminal cut

If no original large set isolates the value, the later support
is made of actual terminal cofinalities from the first cut.
The name and the realizing law are not interchangeable.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem TailKernel.advance
    (h : TailKernel (horizontalRow k 0) C X i U τ B)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit q) (hs : (k q).IsSingular) (hlt : i < q)
    (hr : RightmostCut (horizontalRow k 0) (tailImage (horizontalRow k 0) X i) τ q) :
    ∃ Y ⊆ tailImage (horizontalRow k 0) X i ∩ Ioo i q, StableTerminal k Y q τ := by
  let a := horizontalRow k 0
  let T := tailImage a X i
  let P := pruneSites B (T ∩ Ici q) (Order.succ (k q)) τ a
  let Y := (T ∩ Ioo i q) ∩ P
  have hy : q ∈ StrictLimitPoints Y := by
    refine ⟨⟨i,hlt⟩,?_⟩
    intro j hj
    obtain ⟨V,hv,hv',ht⟩ := hr.active (max i j) (max_lt hlt hj)
    have hp : V.Eventually (· ∈ P) := h.system.prune h.regular h.prog hv ht
      (inter_subset_left.trans h.sub_top) hr.inactive _
    have he := (hv.small_or_compl_small _).resolve_left hv'
    by_contra hn
    apply hv.1.not_eventually_false
    refine V.eventually_mono (V.eventually_and he hp) (fun t hx => ?_)
    have hu := max_lt_iff.mp (show max i j < t from hx.1.2)
    exact hn ⟨t,⟨⟨hx.1.1.1,hu.1,hx.1.1.2⟩,hx.2⟩,hu.2,hx.1.1.2⟩
  refine ⟨Y,inter_subset_left,StableTerminal.make h.regular h.prog
    (fun _ hj => hj.1.2.2) hy ?_⟩
  intro V hv
  apply h.on_pruned hc hg hi hs hv _ inter_subset_right
  intro ν hν
  have ha : AtTail a Y q ν := ⟨V,hv,hν⟩
  exact (ha.onSupport.mono (show Y ⊆ T from fun _ hj => hj.1.1)).tailImage_lift
    h.regular h.prog

structure ForwardRealization (k : Point δ → Cardinal.{u}) (C : Set (Point δ))
    (i q : Point δ) (τ : Cardinal.{u}) (Y : Set (Point δ)) : Prop where
  further : i < q
  singular : (k q).IsSingular
  scale : StableTerminal k Y q τ
  between : Y ⊆ Ioo i q
  terms : ∀ j ∈ Y, horizontalRow k 0 j < τ ∧ AtTail (horizontalRow k 0) C i
    (horizontalRow k 0 j)
  returns : ∀ ρ, OnSupport (horizontalRow k 0) Y ρ →
    ρ ≤ τ ∧ AtTail (horizontalRow k 0) C i ρ ∧ (ρ < τ → ρ ∈ range (horizontalRow k 0))
  rightmost : ¬ OnSupport (horizontalRow k 0) (tailImage (horizontalRow k 0) C i ∩ Ici q) τ

end InfinitaryCombinatorics.PCF

/-!
# An original-law or later-support dichotomy

For a least illegal terminal value, obtained at a true cut, we
retain the law on its own large set whenever possible. Otherwise
there is an exact scale for that same value on a later interval
of actual lower labels, all read cofinally on the original cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem CutLaw.terminal_forward (h : CutLaw C i U)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C)
    (hb : ∃ t, τ < k t)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    (hl : ∀ ρ < τ, OnSupport (horizontalRow k 0) C ρ → ρ ∈ range (horizontalRow k 0)) :
    (∃ Y ⊆ C, U.Eventually (· ∈ Y) ∧ StableTerminal k Y i τ) ∨
    (∃ X ⊆ C ∩ Iio i, U.Eventually (· ∈ X) ∧ ∃ q Y, ForwardRealization k X i q τ Y) := by
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := ((mk_ord_toType δ).trans_lt (hk j)).trans (base_lt_horizontalRow k 0 j)
  obtain ⟨B,X,hX⟩ := h.kernel (fun j => rowArray_regular h0 (j,0)) hp ht hn hl
  let T := tailImage (horizontalRow k 0) X i
  by_cases hT : OnSupport (horizontalRow k 0) (T ∩ Ici i) τ
  · obtain ⟨t,ht'⟩ := hb
    obtain ⟨q,hq,hr⟩ := hT.rightmost hn hX.regular
      ⟨t,fun j hj => (ht'.trans_le (hg.monotone hj)).trans (base_lt_horizontalRow k 0 j)⟩
    have ha := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ T) (hr.unbounded hX.regular hq))
    have hs := hc.singular hg ha hu (hk q)
    obtain ⟨Y,hY,hv⟩ := hX.advance hc hg ha hs hq hr
    right
    refine ⟨X,hX.inside,hX.large,q,Y,hq,hs,hv,hY.trans inter_subset_right,
      fun j hj => ⟨hX.strict (hY hj).1,(hY hj).1⟩,?_,hr.inactive⟩
    intro ρ he
    have hh := (he.mono (hY.trans inter_subset_left)).tailImage_lift hX.regular hX.prog
    exact ⟨(hX.status hh).1,hh,(hX.status hh).2⟩
  have ha := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  obtain ⟨Y,hY,he,hs⟩ := hX.isolate hc hg ha (hc.singular hg ha hu (hk i)) hx.1 hT
  exact Or.inl ⟨Y,hY.trans (hX.inside.trans inter_subset_left),he,hs⟩

end InfinitaryCombinatorics.PCF

/-!
# No preceding ω-block reaches a stable illegal cut

If one did, the terminal row would be eventually constant there.
This point matters even when the terminal values at distinct sites
have repetitions.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem StableTerminal.gap (h : StableTerminal k Y q τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hs : (k q).IsSingular)
    (hn : τ ∉ range (horizontalRow k 0)) : ∀ j < q, omegaStep (k j) < k q := by
  obtain ⟨hy,_,hi,hp,ht,_⟩ := h
  intro j hj
  apply lt_of_le_of_ne (omegaStep_le (hg hj) hs)
  intro he
  have h0 (l) := (hu.trans (hk l)).le
  let a := horizontalRow k 0
  have hr (l) : (a l).IsRegular := rowArray_regular h0 (l,0)
  have hco : HasTrueCofinality (frame (fun _ => a j) (cutWindow Y q hi)) (length (a j)) :=
    constant_tcf (hr j) (((mk_ord_toType δ).trans_lt (hk j)).trans
      (base_lt_horizontalRow k 0 j)) hp
  have heq : (cutWindow Y q hi).Eventually fun l => a j = a l := by
    refine ⟨j,hj,fun l hl hjl hne => hne ?_⟩
    change Order.succ (omegaStep (k j)) = Order.succ (omegaStep (k l))
    exact congrArg Order.succ (le_antisymm (omegaStep_monotone (hg hjl).le)
      ((omegaStep_le (hg (hy hl)) hs).trans_eq he.symm))
  exact hn ⟨j,unique_tcf a
    (tcf_of_eventual_eq (fun _ => hr j) hr hp (hr j) heq hco) ht⟩

theorem StableTerminal.iterate (h : StableTerminal k Y q τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hs : (k q).IsSingular) (hn : τ ∉ range (horizontalRow k 0)) (hi : i < q)
    (n : ℕ) : omegaStep^[n] (k i) < k q := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ Y) h.2.1)
  induction n with
  | zero => exact hg hi
  | succ n ih =>
    obtain ⟨j,hj,hlt⟩ := hc q hl _ ih
    rw [Function.iterate_succ_apply']
    exact (omegaStep_monotone hlt.le).trans_lt (h.gap hu hk hg hs hn j hj)

end InfinitaryCombinatorics.PCF

/-!
# Ordinary pseudopower at the final stable cut

Sample exactly the cofinality of the base cardinal. The original
stable scale identifies the value sampled, while the product
calculation proves representability before taking the supremum.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem StableTerminal.representable (h : StableTerminal k Y q τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hs : (k q).IsSingular) (hn : τ ∉ range (horizontalRow k 0)) :
    GammaRepresentable (k q) (Order.succ (k q).ord.cof) ℵ₀ τ := by
  have hgap := h.gap hu hk hg hs hn
  obtain ⟨hy,hx,hi,_,_,hv⟩ := h
  let a := horizontalRow k 0
  have hr (j) : (a j).IsRegular := rowArray_regular (fun j => (hu.trans (hk j)).le) (j,0)
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ Y) hx)
  obtain ⟨T,b,hT,hb,hp⟩ := singular_factors hs
  have hc' (t : T) : ∃ j ∈ Y, b t < k j := by
    obtain ⟨l,hlt,hlt'⟩ := hc q hl _ (hb.below t)
    obtain ⟨j,hj,hjl,_⟩ := hx.2 l hlt
    exact ⟨j,hj,hlt'.trans (hg hjl)⟩
  choose p hmem hlt using hc'
  have hf : Factors (a ∘ p) (k q) := by
    refine ⟨fun t => hr _,fun t => ?_,fun ξ hξ => ?_⟩
    · exact finStep_lt (hgap _ (hy (hmem t))) hs 1
    obtain ⟨t,ht⟩ := hb.tend _ hξ
    exact ⟨t,fun s hts => (ht s hts).trans
      ((hlt s).trans (base_lt_horizontalRow k 0 _))⟩
  obtain ⟨ν,V,ht,hu',he,hv'⟩ := hf.tail_tcf (hT.trans_lt hs.cof_ord_lt)
  have hpush := tcf_pushforward_of_small_fibres (b := a) p (fun _ => rfl) hr
    (fun j => by
      by_cases h : ∃ t, p t = j
      · obtain ⟨t,rfl⟩ := h
        exact (mk_subtype_le (fun z => p z = p t)).trans_lt ((hp t).trans
          ((hlt t).trans (base_lt_horizontalRow k 0 _)))
      have hm : #{t // p t = j} ≤ #(Point δ) :=
        mk_le_of_injective (f := fun _ => j) (fun x _ _ => (h ⟨x.val,x.property⟩).elim)
      exact (hm.trans_lt ((mk_ord_toType δ).trans_lt (hk j))).trans
        (base_lt_horizontalRow k 0 _)) hu'.isProper ht hv'
  have hle : (cutWindow Y q hi).Le (V.pushforward p) := by
    rintro Z ⟨j,hj,hz⟩
    obtain ⟨t,ht'⟩ := hb.tend _ (hg hj)
    exact V.subset_small (he t) fun s hs' hts =>
      hz (p s) (hmem s) (hg.lt_iff_lt.mp ((ht' _ hts).trans (hlt s))) hs'
  have hτ := unique_tcf a hpush (hv _ (hu'.pushforward p) hle)
  rw [← hτ]
  refine GammaRepresentable.of_product hs (Order.succ_le_iff.mpr hs.cof_ord_lt)
    (Order.lt_succ_iff.mpr hT.le) hf.regular hf.below hu'.isProper (complete_aleph0 _) ?_ ht hv'
  intro ξ hξ
  obtain ⟨t,ht'⟩ := hf.tend _ hξ
  exact V.eventually_mono (he t) ht'

end InfinitaryCombinatorics.PCF

/-!
# Quantitative forward gap for terminal laws

The alternative at the original cut really respects the given law.
Otherwise the same value is represented at a strictly later cut,
above every finite iterate of the ω-block operation on the original
base. The later cut may lie outside the common club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

def ExactTerminalAt (k : Point δ → Cardinal.{u}) (Y : Set (Point δ))
    (q : Point δ) (τ : Cardinal.{u}) : Prop :=
  StableTerminal k Y q τ ∧ (∀ j < q, omegaStep (k j) < k q) ∧
    GammaRepresentable (k q) (Order.succ (k q).ord.cof) ℵ₀ τ ∧
    k q < τ ∧ τ ≤ pseudopower (k q)

theorem StableTerminal.exact_at (h : StableTerminal k Y q τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hs : (k q).IsSingular) (hn : τ ∉ range (horizontalRow k 0)) :
    ExactTerminalAt k Y q τ := by
  have ht := h.representable hu hk hg hc hs hn
  exact ⟨h,h.gap hu hk hg hs hn,ht,ht.2.1,ht.le_pp.trans_eq (ppGammaStrict_cof hs)⟩

def TerminalAlternative (k : Point δ → Cardinal.{u}) (C : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop :=
  (∃ Y ⊆ C, U.Eventually (· ∈ Y) ∧ ExactTerminalAt k Y i τ) ∨
    (∃ X ⊆ C ∩ Iio i, U.Eventually (· ∈ X) ∧ ∃ q Y, ForwardRealization k X i q τ Y ∧
      ExactTerminalAt k Y q τ ∧ ∀ n : ℕ, omegaStep^[n] (k i) < k q)

theorem CutLaw.terminal_alternative (h : CutLaw C i U)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hb : ∃ t, τ < k t)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    (hl : ∀ ρ < τ, OnSupport (horizontalRow k 0) C ρ → ρ ∈ range (horizontalRow k 0)) :
    TerminalAlternative k C i U τ := by
  rcases h.terminal_forward hu hk hc hg hx hb ht hn hl with ⟨Y,hy,he,hs⟩|⟨X,hx',he,q,Y,hf⟩
  · have hi := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ C) hx)
    exact Or.inl ⟨Y,hy,he,hs.exact_at hu hk hg hc (hc.singular hg hi hu (hk i)) hn⟩
  exact Or.inr ⟨X,hx',he,q,Y,hf,hf.scale.exact_at hu hk hg hc hf.singular hn,
    hf.scale.iterate hu hk hg hc hf.singular hn hf.further⟩

theorem TerminalAlternative.near (h : TerminalAlternative k C i U τ)
    {n : ℕ} (hle : τ ≤ omegaStep^[n] (k i)) :
    ∃ Y ⊆ C, U.Eventually (· ∈ Y) ∧ ExactTerminalAt k Y i τ := by
  rcases h with h|⟨_,_,_,_,_,_,he,hg⟩
  · exact h
  exact (hle.not_gt ((hg n).trans he.2.2.2.1)).elim

end InfinitaryCombinatorics.PCF

/-!
# Forward realization at stationarily many genuine cuts

The original trace and its positive finite rows are preserved.
For the new, later sites we assert transfer of the terminal
spectrum only, not transfer of the pure finite-row bounds.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.stationary_forward_of_failure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧
      (∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) E ρ →
        ρ ∈ range (fun j => finStep (k j) (n+1))) ∧
      PcfProject.Stationary {i | i ∈ StrictLimitPoints E ∧ (k i).IsSingular ∧
        ∃ S ⊆ E, IsClub S ∧ i ∈ StrictLimitPoints S ∧
        ∃ τ < μ, τ ∉ range (horizontalRow k 0) ∧ k i < τ ∧
        (∀ ν < τ, OnSupport (horizontalRow k 0) S ν → ν ∈ range (horizontalRow k 0)) ∧
        ∃ U, CutLaw S i U ∧
          HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
          TerminalAlternative k S i U τ ∧
          (Order.succ (omegaStep (k i)) < τ ∨
            ∃ m, τ = finStep (k i) (m+1) ∧ TerminalStair k S i U m)} := by
  obtain ⟨E,heA,hE,hr,hstat⟩ :=
    hf.stationary_terminal_cuts hm hd hu hk hb hg hc he hw hbad hA
  refine ⟨E,heA,hE,hr,PcfProject.stationary_mono ?_ hstat⟩
  rintro i ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,hcase⟩
  exact ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,
    hU.terminal_alternative hu hk hc hg hx (he _ ht) hτ hn hmin,hcase⟩

end InfinitaryCombinatorics.PCF
