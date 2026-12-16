import InfinitaryCombinatorics.PCF.Sh805.EdgeClub
import InfinitaryCombinatorics.PCF.Sh805.RowFloors
import InfinitaryCombinatorics.PCF.Sh805.SlabClub

/-!
# Graph tests are exact on a slab

The graphs must be tested on every ultrafilter extension of the
site ideal. Failure at a generator or its complement supplies an
actual graph, without any assumption that an arbitrary ultrafilter
on the slab is itself supported by a graph.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {a : A → Cardinal.{u}} {r : I → ℕ → A}
  {K : Ideal I} {B : Cardinal.{u} → Set A} {d : I → ℕ} {τ : Cardinal.{u}}

theorem heightSlab.tcf_of_graphs (hr : ∀ x, (a x).IsRegular) (hp : ∀ x, #A < a x)
    (hk : K.IsProper) (hB : JechSystem a B)
    (ht : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
      ∀ g, (V.Eventually fun i => d i ≤ g i) →
        HasTrueCofinality (frame a (heightLaw V r g)) (length τ)) :
    HasTrueCofinality (frame a (heightSlab K r d)) (length τ) := by
  apply ((hB.generates τ).tcf_of_eventually hr hp (heightSlab.proper hk) _ _).2
  · apply hB.below_of_avoids hr hp
    intro ν hn
    by_contra h
    obtain ⟨V,g,hv,hl,hg,he⟩ := heightSlab.select h
    exact hn.not_ge (hB.tcf_le_of_mem (hv.pushforward (fun i => r i (g i)))
      (ht V hv hl g hg) he)
  by_contra h
  obtain ⟨V,g,hv,hl,hg,he⟩ := heightSlab.select (Z := (B τ)ᶜ) h
  exact ultra_generator hr hp (hB.generates _) (hv.pushforward (fun i => r i (g i)))
    (ht V hv hl g hg) ((heightLaw V r g).subset_small he fun _ hb hh => hh hb)

end InfinitaryCombinatorics.PCF

/-!
# From all height graphs to a pointwise screen

For a given law the test quantifies over all functions, so that a
single failing coordinate in each fibre of a positive set would
already give a failing graph. This step does not require an
intersection of countably many large sets.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {U : Ideal I} {g : I → ℕ} {χ τ : Cardinal.{u}}
  {B : Cardinal.{u} → Set A} {P : I → Cardinal.{u} → Prop}

theorem above_graphs_eventually {D : I → ℕ → Prop}
    (h : ∀ f : I → ℕ, (U.Eventually fun j => g j < f j) →
      U.Eventually fun j => D j (f j)) :
    U.Eventually fun j => ∀ n > g j, D j n := by
  classical
  have hs (j) : ∃ n > g j, D j n → ∀ m > g j, D j m := by
    by_cases h' : ∀ n > g j, D j n
    · exact ⟨_,Nat.lt_succ_self _,fun _ => h'⟩
    push Not at h'
    obtain ⟨n,hn,hd⟩ := h'
    exact ⟨n,hn,fun hh => (hd hh).elim⟩
  choose f hf hd using hs
  exact U.eventually_mono (h f (U.eventually_of_forall hf)) hd

/-- The pointwise test only pays for values strictly above the cut.
Strictness of the lower bound comes from a separate argument on the
actual cofinal support, not from the definition of the screen. -/
def LabelScreen (B : Cardinal.{u} → Set A) (χ τ : Cardinal.{u}) (x : A) : Prop :=
  x ∈ B τ ∧ ∀ ν, χ < ν → ν < τ → x ∉ B ν

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous rejection of all lower labels in two blocks

A single higher generator covers all but finitely many first-block
labels. The remaining tests are finite, even though the available
law need not be countably complete.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {K U V : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {g : Point δ → ℕ}

variable {T : Type u} {J : Ideal T} {x : T → Point δ × ℕ}

theorem eventually_lower_finStep {P : T → Cardinal.{u} → Prop}
    (h : ∀ ν < τ, J.Eventually fun j => P j ν) (hτ : τ < omegaStep χ) :
    J.Eventually fun j => ∀ ν, χ < ν → ν < τ → P j ν := by
  obtain ⟨m,hm⟩ := below_omegaStep hτ
  refine J.eventually_mono (eventually_below_finStep (χ := χ) h (m+1)) ?_
  intro j hj ν hl hu
  obtain ⟨r,hr⟩ := mem_finStep_interval hl (hu.trans hm).le
  rw [hr] at hu ⊢
  exact hj r.val r.isLt hu

theorem JechSystem.double_screen (hB : JechSystem (rowArray k) B)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hτ : τ.IsRegular) (hn : Order.succ (omegaStep (k i)) ≠ τ)
    (hm : τ ≤ omegaStep (omegaStep (k i)))
    (he : J.Eventually fun j => x j ∈ B τ)
    (ha : ∀ ν < τ, J.Eventually fun j => x j ∉ B ν) :
    J.Eventually fun j => LabelScreen B (k i) τ (x j) := by
  have hs := omegaStep_singular (hk i)
  rcases lt_or_gt_of_ne hn with hlow|hhigh
  · have hτ' : τ < omegaStep (omegaStep (k i)) :=
      lt_of_le_of_ne hm fun eq => (omegaStep_singular hs.aleph0_le).not_isRegular (eq ▸ hτ)
    obtain ⟨ξ,hξ,ht⟩ := (hB.generates _).tail_of_minimal_pp hs
      (rowArray_regular hk) (rowArray_progressive hk hp) hw
    obtain ⟨m,hm'⟩ := below_omegaStep hξ
    have hlo := Order.lt_succ _ |>.trans hlow
    refine J.eventually_mono (J.eventually_and he (J.eventually_and
      (eventually_lower_finStep (P := fun j ν => x j ∉ B ν) ha hτ')
      (J.eventually_and (ha _ hlo) (J.eventually_and (ha _ hlow)
        (eventually_below_finStep (χ := k i) (P := fun j ν => x j ∉ B ν) ha m))))) ?_
    rintro j ⟨hj,hsecond,hmiddle,hterminal,hfirst⟩
    refine ⟨hj,?_⟩
    intro ν hl hu
    rcases lt_trichotomy (omegaStep (k i)) ν with hg|rfl|hg
    · exact hsecond _ hg hu
    · exact hmiddle
    obtain ⟨n,hn'⟩ := below_omegaStep hg
    obtain ⟨r,hr⟩ := mem_finStep_interval hl hn'.le
    rw [hr] at hu ⊢
    rcases lt_or_ge r.val m with hlt|hle
    · exact hfirst _ hlt hu
    have hmem : (i,r.val+1) ∈ B (Order.succ (omegaStep (k i))) :=
      ht (i,r.val+1) (hm'.trans_le ((finStep_strictMono _).monotone
        (Nat.succ_le_succ hle))) (finStep_lt_omegaStep _ _)
    exact fun hh => hterminal (hB.transitive _ _ hmem hh)
  have hτ' := lt_of_le_of_ne (Order.lt_succ_iff.mp hhigh) fun eq =>
    hs.not_isRegular (eq ▸ hτ)
  exact J.eventually_and he
    (eventually_lower_finStep (P := fun j ν => x j ∉ B ν) ha hτ')

end InfinitaryCombinatorics.PCF

/-!
# One screen for terminal sites and variable finite heights

The same test works for every tail law; its evaluation depends on
the label and on the original site, but not on the law. The
realized label of a failing graph is not assumed below the cap.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {K U V : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {g : Point δ → ℕ}

theorem CutLaw.screen_iff (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hτ : τ.IsRegular)
    (hn : Order.succ (omegaStep (k i)) ≠ τ)
    (hm : τ ≤ omegaStep (omegaStep (k i)))
    (f : Point δ → ℕ) :
    (U.Eventually fun j => LabelScreen B (k i) τ (j,f j)) ↔
    HasTrueCofinality (frame (fun j => rowArray k (j,f j)) U) (length τ) := by
  let z (j : Point δ) := (j,f j)
  let a := rowArray k ∘ z
  have hb (j) : k j < a j := by
    unfold a Function.comp z
    cases f j with
    | zero => exact (lt_omegaStep _).trans (Order.lt_succ _)
    | succ n => exact lt_finStep_succ _ n
  have hp' (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨j,_|n⟩
    · exact (hp j).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp j).trans (lt_finStep_succ _ n)
  have read := readout_tcf_iff z (rowArray_regular hk) hp' h.ultra
  constructor
  · intro he
    obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := a)
      (fun j => rowArray_regular hk (z j)) h.ultra
    have hlo := h.lower hc hg hi hs (fun j => rowArray_regular hk (z j)) hb ht
    have hs' := (read ν).mpr ht
    have hv := h.ultra.pushforward z
    have hle : ν ≤ τ := hB.tcf_le_of_mem hv hs' (U.eventually_mono he fun _ hj => hj.1)
    have hne : ¬ ν < τ := by
      intro hl
      apply ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
        (hB.generates _) hv hs'
      exact U.subset_small he fun _ hx h' => (h'.2 ν hlo hl) hx
    exact (le_antisymm hle (le_of_not_gt hne)) ▸ ht
  intro ht
  have ht' := (read τ).mpr ht
  have hv := h.ultra.pushforward z
  refine hB.double_screen (x := z) hk hp hw hτ hn hm ?_ ?_
  · exact (h.ultra.small_or_compl_small (· ∈ (z ⁻¹' B τ))).resolve_left
      (ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
        (hB.generates _) hv ht')
  intro ν hl
  exact (h.ultra.eventually_or_eventually_not (fun j => z j ∈ B ν)).resolve_left
    fun he => hl.not_ge (hB.tcf_le_of_mem hv ht' he)

end InfinitaryCombinatorics.PCF

/-!
# A common large set on which the last failure is pointwise

All heights strictly above g pass the screen simultaneously.
The set is chosen once, before quantifying over other tail laws.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {K U V : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {g : Point δ → ℕ}

def EdgeSites (B : Cardinal.{u} → Set (Point δ × ℕ))
    (χ τ : Cardinal.{u}) (g : Point δ → ℕ) (j : Point δ) : Prop :=
  LabelScreen B χ τ (j,0) ∧ ¬ LabelScreen B χ τ (j,g j+1) ∧
    ∀ n > g j, LabelScreen B χ τ (j,n+1)

theorem CutLaw.edge_sites (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hτ : τ.IsRegular)
    (hn : Order.succ (omegaStep (k i)) ≠ τ)
    (hm : τ ≤ omegaStep (omegaStep (k i)))
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hl : SameLawLast k U (k i) τ) :
    ∃ g, U.Eventually (EdgeSites B (k i) τ g) := by
  obtain ⟨g,_,ν,_,hne,hν,hh⟩ := hl
  have hr := h.screen_iff hk hp hc hg hi hs hw hB hτ hn hm
  refine ⟨g,U.eventually_and ((hr (fun _ => 0)).mpr ht) (U.eventually_and ?_ ?_)⟩
  · exact (h.ultra.eventually_or_eventually_not
      (fun j => LabelScreen B (k i) τ (j,g j+1))).resolve_left
        (fun he => hne (unique_tcf _ hν ((hr (fun j => g j+1)).mp he)))
  exact above_graphs_eventually (D := fun j n => LabelScreen B (k i) τ (j,n+1))
    (fun f hf => (hr (fun j => f j+1)).mpr (hh f hf))

theorem CutLaw.of_edge_sites (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hτ : τ.IsRegular)
    (hn : Order.succ (omegaStep (k i)) ≠ τ)
    (hm : τ ≤ omegaStep (omegaStep (k i)))
    (he : U.Eventually (EdgeSites B (k i) τ g)) :
    HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
    LastMissingHeight (rowArray k) (fun j n => (j,n+1)) U τ g := by
  have hr := h.screen_iff hk hp hc hg hi hs hw hB hτ hn hm
  refine ⟨(hr (fun _ => 0)).mp (U.eventually_mono he fun _ hj => hj.1),?_,?_⟩
  · intro ht
    have hem := (hr (fun j => g j+1)).mpr ((raw_height_iff hk hp h.ultra _ _).mp ht)
    exact h.ultra.1.not_eventually_false
      (U.eventually_mono (U.eventually_and he hem) fun _ hj => hj.1.2.1 hj.2)
  intro f hf
  exact (raw_height_iff hk hp h.ultra _ _).mpr ((hr (fun j => f j+1)).mp
    (U.eventually_mono (U.eventually_and he hf) fun _ hj => hj.1.2.2 _ hj.2))

end InfinitaryCombinatorics.PCF

/-!
# One cofinal support for all tail laws and all higher graphs

The ideal in the slab includes all points of each vertical tail
at all but boundedly many sites of the selected support. Neither a
filter on one graph nor a product of two ultrafilters suffices.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {K U V : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {g : Point δ → ℕ}

/-- One and the same g diverges modulo the bounded ideal on X and
is the last miss on every extension. The whole region strictly above
it carries a scale before passing to any ultrafilter. -/
def UniformEdgeAt (k : Point δ → Cardinal.{u}) (X : Set (Point δ))
    (i : Point δ) (g : Point δ → ℕ) (τ : Cardinal.{u}) : Prop :=
  StableTerminal k X i τ ∧ ∃ h : ∃ j, j < i,
    HeightDiverges (cutWindow X i h) g ∧
    HasTrueCofinality (frame (rowArray k)
      (heightSlab (cutWindow X i h) (fun j n => (j,n+1)) (fun j => g j+1))) (length τ) ∧
    ∀ V : Ideal (Point δ), V.IsUltrafilterDual → (cutWindow X i h).Le V →
      (∃ ν, k i < ν ∧ ν ≠ τ ∧
        HasTrueCofinality (frame (pairedRow k g) V) (length ν)) ∧
      ∀ f : Point δ → ℕ, (V.Eventually fun j => g j < f j) →
        HasTrueCofinality (frame (pairedRow k f) V) (length τ)

theorem uniform_edge_of_sites
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hτ : τ.IsRegular)
    (hn : Order.succ (omegaStep (k i)) ≠ τ)
    (hm : τ ≤ omegaStep (omegaStep (k i)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hlt : τ < μ) (hX : X ⊆ C ∩ Iio i) (hx : i ∈ StrictLimitPoints X)
    (he : ∀ j ∈ X, EdgeSites B (k i) τ g j) :
    UniformEdgeAt k X i g τ := by
  let K := cutWindow X i hx.1
  have hk' : K.IsProper := strict_cut_proper hx
  have hz (V : Ideal (Point δ)) (hv : V.IsUltrafilterDual) (hl : K.Le V) :=
    cutWindow.law hv hl hX
  have hy (V : Ideal (Point δ)) (hv : V.IsUltrafilterDual) (hl : K.Le V) :=
    (hz V hv hl).1.of_edge_sites hk hp hc hg hi hs hw hB hτ hn hm
      (V.eventually_mono (hz V hv hl).2 he)
  have ht (V : Ideal (Point δ)) (hv : V.IsUltrafilterDual) (hl : K.Le V) :=
    (hy V hv hl).1
  have htrue := tcf_of_all_extensions (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0))
    (fun j => (hp j).trans (base_lt_horizontalRow k 0 j)) hk' ht
  refine ⟨⟨fun _ hj => (hX hj).2,hx,hx.1,hk',htrue,ht⟩,hx.1,?_,?_,?_⟩
  · intro n
    apply heightSlab.descend
    intro V hv hl
    have hsite := V.eventually_mono (hz V hv hl).1.sites (fun _ hj => hj.1)
    exact HeightDiverges.of_last_bad (constants_missing hk hp hr hv hsite hlt)
      (hy V hv hl).2 hv n
  · apply heightSlab.tcf_of_graphs (rowArray_regular hk) (rowArray_progressive hk hp) hk' hB
    exact fun V hv hl f hf => (hy V hv hl).2.2 f hf
  intro V hv hl
  have hmiss := (hy V hv hl).2
  refine ⟨?_,fun f hf => (raw_height_iff hk hp hv _ _).mp (hmiss.2 f hf)⟩
  obtain ⟨ν,_,ht'⟩ := ultra_tcf_indexed (a := pairedRow k g)
    (fun j => finStep_regular (hk j) (g j)) hv
  have hlo := (hz V hv hl).1.lower hc hg hi hs
    (fun j => finStep_regular (hk j) (g j)) (fun j => lt_finStep_succ _ (g j)) ht'
  exact ⟨ν,hlo,fun heq => hmiss.1 ((raw_height_iff hk hp hv _ _).mpr (heq ▸ ht')),ht'⟩

end InfinitaryCombinatorics.PCF

/-!
# A maximal support and a common last height

Choose the support and heights once, before ranging over every tail
law at the same cut. The support classifies all laws that read the
specified terminal value. No minimality of the failure is needed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {K U V : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {g : Point δ → ℕ}

/-- A pointwise local witness determines the same last height at a
site, regardless of the original law that may have supplied it. -/
theorem edge_sites_select :
    ∃ f : Point δ → ℕ, ∀ j, (∃ g, EdgeSites B χ τ g j) → EdgeSites B χ τ f j := by
  classical
  let f (j : Point δ) := if h : ∃ g, EdgeSites B χ τ g j then h.choose j else 0
  refine ⟨f,?_⟩
  intro j hj
  have he : f j = hj.choose j := dif_pos hj
  unfold EdgeSites
  rw [he]
  exact hj.choose_spec

/-- A single support classifies the given value among all legal tail
laws over C at i, and the slab is for the bounded ideal on that support. -/
def MaximalEdgeAt (k : Point δ → Cardinal.{u}) (C X : Set (Point δ))
    (i : Point δ) (g : Point δ → ℕ) (τ : Cardinal.{u}) : Prop :=
  X ⊆ C ∩ Iio i ∧ UniformEdgeAt k X i g τ ∧
    ∀ V : Ideal (Point δ), CutLaw C i V →
      (V.Eventually (· ∈ X) ↔ HasTrueCofinality (frame (horizontalRow k 0) V) (length τ))

theorem CutLaw.maximal_edge (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    (hm : τ ≤ omegaStep (omegaStep (k i))) :
    ∃ X g, MaximalEdgeAt k C X i g τ := by
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  obtain ⟨B,hB⟩ := jech_9_5 (rowArray_regular hk) (rowArray_progressive hk hp)
  obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) h.ultra
  have hτ : τ.IsRegular := unique_tcf _ hρ' ht ▸ hρ
  have hne : Order.succ (omegaStep (k i)) ≠ τ := fun e => hn ⟨i,e⟩
  obtain ⟨g,hg'⟩ := edge_sites_select (B := B) (χ := k i) (τ := τ)
  let Y := {j | j ∈ C ∩ Iio i ∧ EdgeSites B (k i) τ g j}
  have hY : Y ⊆ C ∩ Iio i := fun _ hj => hj.1
  have he (V : Ideal (Point δ)) (hv : CutLaw C i V) :
      V.Eventually (· ∈ Y) ↔ HasTrueCofinality (frame (horizontalRow k 0) V) (length τ) := by
    constructor
    · intro h'
      exact (hv.of_edge_sites hk hp hc hg hi hs (hw i) hB hτ hne hm
        (g := g) (V.eventually_mono h' fun _ hj => hj.2)).1
    intro ht'
    obtain ⟨f,hf⟩ := hv.edge_sites hk hp hc hg hi hs (hw i) hB hτ hne hm ht'
      (hv.last_of_double hk hp hc hg hx hs hw hr hlt ht' hn hm)
    exact V.eventually_and hv.sites (V.eventually_mono hf fun j hj => hg' j ⟨f,hj⟩)
  have ha := h.accumulates hx.1 ((he U h).mpr ht)
  exact ⟨Y,g,hY,uniform_edge_of_sites hk hp hc hg hi hs (hw i) hB hτ hne hm
    hr hlt hY ha (fun _ hj => hj.2),he⟩

end InfinitaryCombinatorics.PCF

/-!
# The exact slab threshold and uniqueness of the support

A true scale of the specified length on another cutoff forces that
cutoff to lie strictly above the common last miss, modulo the
bounded ideal. Conversely that inequality is sufficient.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {K U V : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {g : Point δ → ℕ}

theorem UniformEdgeAt.slab_iff (h : UniformEdgeAt k X i g τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hτ : τ.IsRegular) {hi : ∃ j, j < i} (d : Point δ → ℕ) :
    HasTrueCofinality (frame (rowArray k)
      (heightSlab (cutWindow X i hi) (fun j n => (j,n+1)) d)) (length τ) ↔
      (cutWindow X i hi).Eventually fun j => g j < d j := by
  obtain ⟨hst,_,_,ht,hf⟩ := h
  let K := cutWindow X i hi
  let r (j : Point δ) (n : ℕ) := (j,n+1)
  have hpos : K.IsProper := strict_cut_proper hst.2.1
  have hr := rowArray_regular hk
  constructor
  · intro hd
    apply heightSlab.descend
    intro V hv hl
    by_contra hn
    have he : V.Eventually fun j => d j ≤ g j :=
      V.eventually_mono ((hv.eventually_or_eventually_not _).resolve_left hn)
        fun _ hj => le_of_not_gt hj
    obtain ⟨ν,_,hne,hν⟩ := (hf V hv hl).1
    obtain ⟨s⟩ := strict_scale_of_tcf hr hd hτ
    have hle := heightSlab.graph (r := r) hl he
    have hc := tcf_of_scale _ hτ ((s.withLargerIdeal _ hle).toScale
      (hv.pushforward (fun j => r j (g j))).1)
    exact hne (unique_tcf _ ((raw_height_iff hk hp hv _ _).mpr hν) hc)
  intro he
  obtain ⟨s⟩ := strict_scale_of_tcf hr ht hτ
  have hle : (heightSlab K r (fun j => g j + 1)).Le (heightSlab K r d) :=
    heightSlab.mono he
  exact tcf_of_scale _ hτ ((s.withLargerIdeal _ hle).toScale (heightSlab.proper hpos))

theorem MaximalEdgeAt.support_le {Y : Set (Point δ)} {f : Point δ → ℕ}
    (h : MaximalEdgeAt k C X i g τ) (h' : MaximalEdgeAt k C Y i f τ)
    {hi : ∃ j, j < i} :
    (cutWindow X i hi).Eventually (· ∈ Y) := by
  apply heightSlab.descend
  intro V hv hl
  obtain ⟨hz,hx⟩ := cutWindow.law hv hl h.1
  exact (h'.2.2 V hz).mpr ((h.2.2 V hz).mp hx)

theorem MaximalEdgeAt.edge_le {Y : Set (Point δ)} {f : Point δ → ℕ}
    (h : MaximalEdgeAt k C X i g τ) (h' : MaximalEdgeAt k C Y i f τ)
    {hi : ∃ j, j < i} :
    (cutWindow X i hi).Eventually fun j => g j ≤ f j := by
  apply heightSlab.descend
  intro V hv hl
  obtain ⟨hz,hx⟩ := cutWindow.law hv hl h.1
  have hy := (h'.2.2 V hz).mpr ((h.2.2 V hz).mp hx)
  have hle : (cutWindow Y i hi).Le V := by
    rintro S ⟨t,ht,hs⟩
    exact V.subset_small (V.eventually_and hy (hz.finalSeg t ht))
      fun j hj h' => hs j h'.1 h'.2 hj
  obtain ⟨_,_,_,_,hX⟩ := h.2.1
  obtain ⟨_,_,_,_,hY⟩ := h'.2.1
  obtain ⟨ν,_,hne,ht⟩ := (hX V hv hl).1
  exact (hv.eventually_or_eventually_not (fun j => g j ≤ f j)).resolve_right
    fun he => hne (unique_tcf _ ht ((hY V hv hle).2 g
      (V.eventually_mono he fun _ hj => lt_of_not_ge hj)))

end InfinitaryCombinatorics.PCF

/-!
# Maximal last-height supports at stationary sources

The support and last height in the two-block branch work for the
whole class of tail laws with the offending value on the chosen
subclub. The conclusion does not rule out that branch.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.stationary_slab_edge_of_failure (hf : FiniteRowClub k μ)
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
          (τ ≤ omegaStep (omegaStep (k i)) → ∃ X g, MaximalEdgeAt k S X i g τ ∧
            U.Eventually (· ∈ X) ∧ ExactTerminalAt k X i τ) ∧
          (τ ≤ omegaSquareStep (k i) → Order.cof (Iio i) = ℵ₀ ∧
            (∃ Y ⊆ S, U.Eventually (· ∈ Y) ∧ ExactTerminalAt k Y i τ) ∧
            (SameLawLast k U (k i) τ ∨ ∃ m, τ ≤ omegaStep^[m] (k i) ∧
              UnnamedHeightEdge k U (k i) τ m)) ∧
          (Order.cof (Iio i) ≠ ℵ₀ → omegaSquareStep (k i) < τ ∧
            ∀ m : ℕ, PureEscapeWindow k S i τ m) ∧
          (Order.succ (omegaStep (k i)) < τ ∨
            ∃ m, τ = finStep (k i) (m+1) ∧ TerminalStair k S i U m)} := by
  obtain ⟨E,heA,hE,hr,hstat⟩ :=
    hf.stationary_edge_of_failure hm hd hu hk hb hg hc he hw hbad hA
  refine ⟨E,heA,hE,hr,PcfProject.stationary_mono ?_ hstat⟩
  rintro i ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,ha,_,hcase⟩
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hr' (n : ℕ) (ρ) (hl : ρ < μ)
      (hsup : OnSupport (fun j => finStep (k j) (n+1)) S ρ) :=
    hr n ρ hl (hsup.mono hsub)
  refine ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,ha,?_,hcase⟩
  intro hdouble
  obtain ⟨X,g,hX⟩ := hU.maximal_edge h0 hp hc hg hx hs hw hr' ht hτ hn hdouble
  exact ⟨X,g,hX,(hX.2.2 U hU).mpr hτ,hX.2.1.1.exact_at hu hk hg hc hs hn⟩

end InfinitaryCombinatorics.PCF
