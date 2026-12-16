import InfinitaryCombinatorics.PCF.Sh805.DominantTerminalPanel

/-!
# Threshold floors for the terminal input row

Membership is an actual vertical tail of generator hits, not
a restriction on the cofinality of the outer law.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
def terminalFloor (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (d : ℕ) : Set (Point δ) :=
  {x ∈ R | ∀ n ≥ d, (x,n+1) ∈ B (horizontalRow k 0 x)}

theorem terminalFloor_mono (h : d ≤ n) : terminalFloor k B R d ⊆ terminalFloor k B R n :=
  fun _ hx => ⟨hx.1,fun a ha => hx.2 a (h.trans ha)⟩

theorem TracePlateau.sub_floor (h : TracePlateau k μ B C d) (hC : C ⊆ R) :
    C ⊆ terminalFloor k B R d :=
  fun _ hx => ⟨hC hx,h.tail _ hx⟩

def OnOneFloor (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  ∃ d, AtTail (horizontalRow k 0) (terminalFloor k B R d) i τ

theorem OnOneFloor.bounded (h : OnOneFloor k B R i τ)
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t)
    (hB : JechSystem (rowArray k) B) :
    ∃ d W, CutLaw (terminalFloor k B R d) i W ∧
      HasTrueCofinality (frame (horizontalRow k 0) W) (length τ) ∧
      ∀ n ≥ d, ∀ ν, HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ν) → ν ≤ τ := by
  obtain ⟨a,W,hw,hv⟩ := h
  refine ⟨a,W,hw,hv,fun n hn ν hν => ?_⟩
  have he := terminal_generator_large hk hp hB hw.ultra hv
  exact pairedRow_le_of_generator hk hp hB hw.ultra hν
    (W.eventually_mono (W.eventually_and hw.sites he)
      fun t ht => hB.transitive _ (t,0) ht.2 (ht.1.1.2 _ hn))

end InfinitaryCombinatorics.PCF

/-!
# Compress one whole terminal tail space to finitely many of its own labels

All witnesses must concentrate on the stated trace and contain
every strict tail below i. A finite cover from arbitrary earlier
support is insufficient.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
def TerminalTest (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (s t : Point δ) : Prop :=
  (t,0) ∈ B (horizontalRow k 0 s)

structure FloorCover (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (C : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (Y : Set (Point δ)) : Prop where
  finite : Y.Finite
  label : ∀ s ∈ Y, horizontalRow k 0 s < τ ∧ AtTail (horizontalRow k 0) C i (horizontalRow k 0 s)
  covers : ∀ W, CutLaw C i W → ∃ s ∈ Y, W.Eventually (TerminalTest k B s)

theorem compact_terminal_cover (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hi : ∃ j, j < i)
    (hr : ∀ ν, AtTail (horizontalRow k 0) C i ν → ν < τ ∧ ν ∈ range (horizontalRow k 0)) :
    ∃ Y, FloorCover k B C i τ Y := by
  classical
  let J := cutWindow (C ∩ Iio i) i hi
  let K := {s : Point δ // horizontalRow k 0 s < τ ∧
    AtTail (horizontalRow k 0) C i (horizontalRow k 0 s)}
  let Q (s : K) := TerminalTest k B s.val
  have hex : ∃ A : Finset K, J.Eventually (finitePredicateUnion Q A) := by
    by_contra hn
    have hA (A : Finset K) : (J.extendBy (finitePredicateUnion Q A)).IsProper := by
      rw [Ideal.extendBy_isProper_iff_not_eventually]
      exact fun h => hn ⟨A,h⟩
    obtain ⟨W,hw,hle,hsm⟩ := exists_ultrafilterDual_ideal_extending_family J Q hA
    have hl := (cutWindow.law hw hle (C := C) Subset.rfl).1
    obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
      (fun x => rowArray_regular hk (x,0)) hw
    obtain ⟨hlt,s,rfl⟩ := hr ν ⟨W,hl,hν⟩
    exact (hw.small_iff_not_eventually _).mp (hsm ⟨s,hlt,W,hl,hν⟩)
      (terminal_generator_large hk hp hB hw hν)
  obtain ⟨A,t,hti,hcover⟩ := hex
  refine ⟨Subtype.val '' (A : Set K),A.finite_toSet.image _,?_,?_⟩
  · rintro _ ⟨s,_,rfl⟩
    exact s.property
  intro W hW
  have hcov : W.Eventually (finitePredicateUnion Q A) :=
    W.eventually_mono (W.eventually_and hW.sites (hW.finalSeg t hti))
      fun _ h => not_not.mp (hcover _ h.1 h.2)
  obtain ⟨s,hs,hs'⟩ := hW.ultra.exists_eventually_of_finset_cover (P := Q) A hcov
  exact ⟨s.val,⟨s,hs,rfl⟩,hs'⟩

end InfinitaryCombinatorics.PCF

/-!
# Order the finite covers by genuine terminal generator membership
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
theorem FloorCover.refine (h : FloorCover k B C i τ Y)
    (h' : FloorCover k B X i τ A)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hs : C ⊆ X) (hj : j ∈ Y) :
    ∃ t ∈ A, TerminalTest k B t j := by
  obtain ⟨W,hW,hw⟩ := (h.label _ hj).2
  obtain ⟨s,hsl,hsev⟩ := h'.covers _ (hW.enlarge hs)
  refine ⟨s,hsl,?_⟩
  unfold TerminalTest
  rw [← hB.closed _]
  change OnSupport (rowArray k) (B _) (rowArray k (j,0))
  let r (x : Point δ) := (x,(0 : ℕ))
  have hf (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨j,_|n⟩
    · exact (hp j).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp j).trans (lt_finStep_succ _ n)
  have hu := hW.ultra.pushforward r
  exact ⟨_,hu,fun hn => (hu.small_iff_not_eventually _).mp hn hsev,
    (readout_tcf_iff r (rowArray_regular hk) hf hW.ultra _).mpr hw⟩

theorem DominantTrace.on_cut (h : DominantTrace k μ B E R) (hr : R ⊆ E)
    (ht : PrefixTop k E i τ) (hlt : τ < μ)
    (ha : AtTail (horizontalRow k 0) R i ν) :
    ν ≤ τ ∧ (ν < τ → ν ∈ range (horizontalRow k 0)) := by
  obtain ⟨W,hW,hw⟩ := ha
  refine ⟨ht.2 _ ((hW.enlarge hr).on_prefix hw),fun hν => ?_⟩
  by_contra hn
  have hd : TerminalDefect k μ W ν := ⟨hν.trans hlt,hn,hw⟩
  exact hν.ne ((h _ _ _ hW hd).2.1.unique ht)

theorem DominantTrace.floors (h : DominantTrace k μ B E R)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hi : ∃ j, j < i)
    (hr : R ⊆ E) (ht : PrefixTop k E i τ) (hlt : τ < μ)
    (hn : ¬ OnOneFloor k B R i τ) :
    ∃ F : ℕ → Set (Point δ), ∀ d, FloorCover k B (terminalFloor k B R d) i τ (F d) := by
  apply Classical.axiomOfChoice
  intro d
  apply compact_terminal_cover hk hp hB hi
  intro ν hv
  have hh := h.on_cut hr ht hlt (hv.mono (show terminalFloor k B R d ⊆ R from fun _ h => h.1))
  have hne : ν ≠ τ := by
    intro he
    exact hn ⟨d,he ▸ hv⟩
  exact ⟨lt_of_le_of_ne hh.1 hne,hh.2 (lt_of_le_of_ne hh.1 hne)⟩

end InfinitaryCombinatorics.PCF

/-!
# A countable atlas above the entire reflected prefix

No ultrafilter is fixed when covering the sites of T below i.
At each station the resulting test can be passed at every
sufficiently high floor, not merely on infinitely many floors.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
structure FloorAtlas (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R T : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (F : ℕ → Set (Point δ)) : Prop where
  cover : ∀ d, FloorCover k B (terminalFloor k B R d) i τ (F d)
  anchored : ∀ j ∈ T ∩ Iio i, ∃ a : ℕ, ∀ d ≥ a, ∃ s ∈ F d, TerminalTest k B s j

theorem TerraceReflection.atlas (h : TerraceReflection k μ B R T)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hi : i ∈ T)
    (hd : DominantTrace k μ B E R) (hr : R ⊆ E)
    (ht : PrefixTop k E i τ) (hlt : τ < μ) (hlo : ∃ j, j < i)
    (hn : ¬ OnOneFloor k B R i τ) : ∃ F, FloorAtlas k B R T i τ F := by
  obtain ⟨F,hF⟩ := hd.floors hk hp hB hlo hr ht hlt hn
  refine ⟨F,hF,?_⟩
  rintro j ⟨hj,hji⟩
  obtain ⟨Y,hY,a,hp',W,hW,ha⟩ := h _ hi _ hj hji
  refine ⟨a,fun d hle => ?_⟩
  obtain ⟨s,hs,hev⟩ := (hF d).covers W
    (hW.enlarge ((hp'.sub_floor hY).trans (terminalFloor_mono hle)))
  exact ⟨s,hs,ha.terminal hk hw hB hp' hW (((hF d).label _ hs).1.trans hlt) hev⟩

theorem FloorAtlas.nested (h : FloorAtlas k B R T i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hn : d ≤ n) (hj : j ∈ F d) :
    ∃ t ∈ F n, TerminalTest k B t j :=
  (h.cover _).refine (h.cover _) hk hp hB (terminalFloor_mono hn) hj

end InfinitaryCombinatorics.PCF

/-!
# Choose once on the whole prefix, independently of the law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
def AtlasMap (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (T : Set (Point δ)) (i : Point δ) (F : ℕ → Set (Point δ))
    (g : Point δ → Point δ) : Prop :=
  ∀ j ∈ T ∩ Iio i, (g j ∈ ⋃ n, F n) ∧ TerminalTest k B (g j) j

theorem FloorAtlas.select (h : FloorAtlas k B R T i τ F) :
    ∃ a : Point δ → ℕ, ∀ w : Point δ → ℕ, (∀ j ∈ T ∩ Iio i, a j ≤ w j) →
      ∃ g : Point δ → Point δ, AtlasMap k B T i F g ∧
        ∀ j ∈ T ∩ Iio i, g j ∈ F (w j) := by
  classical
  choose! a ha using h.anchored
  refine ⟨a,fun w hw => ?_⟩
  letI : Nonempty (Point δ) := ⟨i⟩
  choose! g hg hv using fun j hj => ha j hj (w j) (hw j hj)
  exact ⟨g,fun j hj => ⟨mem_iUnion.mpr ⟨w j,hg _ hj⟩,hv j hj⟩,hg⟩

theorem FloorAtlas.countable (h : FloorAtlas k B R T i τ F) :
    (⋃ n, F n).Countable :=
  countable_iUnion (fun d => (h.cover d).finite.countable)

theorem FloorAtlas.true_value (h : FloorAtlas k B R T i τ F) (ht : j ∈ ⋃ n, F n) :
    horizontalRow k 0 j < τ ∧ AtTail (horizontalRow k 0) R i (horizontalRow k 0 j) := by
  obtain ⟨d,hd⟩ := mem_iUnion.mp ht
  obtain ⟨hl,ha⟩ := (h.cover d).label _ hd
  exact ⟨hl,ha.mono (show terminalFloor k B R d ⊆ R from fun _ h => h.1)⟩

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous spectral comparison on every original tail law

The comparison comes from actual generator membership. No
general monotonicity of true cofinality under pointwise
increase of the regular factors would be valid here.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
theorem AtlasMap.large (h : AtlasMap k B T i F g) (hu : CutLaw T i U) :
    (U.pushforward g).Eventually (· ∈ (⋃ n, F n : Set (Point δ))) :=
  U.eventually_mono hu.sites fun j hj => (h j hj).1

theorem AtlasMap.compare (h : AtlasMap k B T i F g)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : CutLaw T i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length ν))
    (hv : HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward g)) (length γ)) :
    ν ≤ γ := by
  have he : U.Eventually fun j => (g j,0) ∈ B γ :=
    terminal_generator_large hk hp hB (hu.ultra.pushforward g) hv
  exact terminal_le_of_mem hk hp hB hu.ultra ht
    (U.eventually_mono (U.eventually_and hu.sites he) fun j hj =>
      hB.transitive _ (g j,0) hj.2 (h j hj.1).2)

theorem FloorAtlas.read (h : FloorAtlas k B R T i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hr : R ⊆ E) (ht : PrefixTop k E i τ)
    (hy : OnSupport (horizontalRow k 0) (⋃ n, F n) ν) :
    ν ≤ τ ∧ AtTail (horizontalRow k 0) R i ν := by
  have he := (hy.mono (show (⋃ n, F n) ⊆ tailImage (horizontalRow k 0) R i from
    fun _ hx => (h.true_value hx).2)).tailImage_lift (fun j => rowArray_regular hk (j,0))
      (fun j => (hp j).trans (base_lt_horizontalRow k 0 j))
  refine ⟨?_,he⟩
  obtain ⟨W,hW,hv⟩ := he
  exact ht.2 _ ((hW.enlarge hr).on_prefix hv)

end InfinitaryCombinatorics.PCF

/-!
# Every allowed projection preserves the original terminal defect
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
theorem FloorAtlas.preserve (h : FloorAtlas k B R T i τ F) (hs : AtlasMap k B T i F g)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hr : R ⊆ E) (ht : PrefixTop k E i τ)
    (hu : CutLaw T i U) (hv : TerminalDefect k μ U τ) :
    TerminalDefect k μ (U.pushforward g) τ := by
  have hx := hu.ultra.pushforward g
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hx
  have hle := (h.read hk hp hr ht ⟨_,hx,fun hn =>
    (hx.small_iff_not_eventually _).mp hn (hs.large hu),hν⟩).1
  exact ⟨hv.below,hv.missing,le_antisymm hle (hs.compare hk hp hB hu hv.value hν) ▸ hν⟩

theorem FloorAtlas.beyond (h : FloorAtlas k B R T i τ F)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hr : ∀ j ∈ R, (k j).IsSingular) (hj : j ∈ ⋃ n, F n) : i ≤ j := by
  obtain ⟨W,hW,hv⟩ := (h.true_value hj).2
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ R) hW.strict_limit)
  have hlt := hW.lower hc hg hi (hc.singular hg hi hu (hk i))
    (fun t => rowArray_regular (fun v => (hu.trans (hk v)).le) (t,0))
    (base_lt_horizontalRow k 0) hv
  by_contra! hn
  obtain ⟨t,ht,hjt,hti⟩ := hW.strict_limit.2 _ hn
  exact hlt.not_ge (Order.succ_le_iff.mpr ((omegaStep_le (hg hjt) (hr _ ht)).trans_lt (hg hti)))

end InfinitaryCombinatorics.PCF

/-!
# A terminal law concentrated on a countable list has a countable cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
theorem CutLaw.countable_trace (h : CutLaw C i U) (hS : Y.Countable)
    (hy : U.Eventually (· ∈ Y)) : Order.cof (Iio i) = ℵ₀ := by
  have hx := h.accumulates h.strict_limit.1 hy
  letI : Nonempty (Iio i) := ⟨⟨hx.1.choose,hx.1.choose_spec⟩⟩
  letI : NoMaxOrder (Iio i) := ⟨fun y => by
    obtain ⟨z,_,hy',hz⟩ := hx.2 _ y.property
    exact ⟨⟨z,hz⟩,hy'⟩⟩
  have hc : IsCofinal {s : Iio i | s.val ∈ Y} := by
    intro y
    obtain ⟨z,hz,hy',hz'⟩ := hx.2 _ y.property
    exact ⟨⟨z,hz'⟩,hz,hy'.le⟩
  have ha : {s : Iio i | s.val ∈ Y}.Countable :=
    hS.preimage Subtype.val_injective
  exact le_antisymm ((Order.cof_le hc).trans (le_aleph0_iff_set_countable.mpr ha))
    Order.aleph0_le_cof

theorem CutLaw.terminal_gap (h : CutLaw C l U)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hs : (k l).IsSingular)
    (ht : TerminalDefect k μ U τ) (hj : j < l) : omegaStep (k j) < k l := by
  refine lt_of_le_of_ne (omegaStep_le (hg hj) hs) fun he => ?_
  let a := horizontalRow k 0
  have hr (x) : (a x).IsRegular := rowArray_regular (fun t => (hu.trans (hk t)).le) (x,0)
  have hconst : HasTrueCofinality (frame (fun _ => a j) U) (length (a j)) :=
    constant_tcf (hr j) (((mk_ord_toType δ).trans_lt (hk j)).trans
      (base_lt_horizontalRow k 0 j)) h.ultra.1
  have heq : U.Eventually fun t => a j = a t := by
    apply U.eventually_mono (U.eventually_and (h.finalSeg _ hj) h.sites)
    rintro t ⟨hjt,_,htl⟩
    exact congrArg Order.succ (le_antisymm (omegaStep_monotone (hg hjt).le)
      ((omegaStep_le (hg htl) hs).trans_eq he.symm))
  exact ht.missing ⟨j,unique_tcf a
    (tcf_of_eventual_eq (fun _ => hr j) hr h.ultra.1 (hr j) heq hconst) ht.value⟩

theorem CutLaw.terminal_bands (h : CutLaw C l U)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k)
    (hg : StrictMono k) (hs : (k l).IsSingular) (ht : TerminalDefect k μ U τ)
    (hi : i < l) (m : ℕ) : omegaStep^[m] (k i) < k l := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) h.strict_limit)
  induction m with
  | zero => exact hg hi
  | succ m ih =>
    obtain ⟨j,hj,hlt⟩ := hc l hl _ ih
    rw [Function.iterate_succ_apply']
    exact (omegaStep_monotone hlt.le).trans_lt (h.terminal_gap hu hk hg hs ht hj)

end InfinitaryCombinatorics.PCF

/-!
# Apply a single preselected map to any law realizing the defect
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
def CountableProjection (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u})
    (g : Point δ → Point δ) : Prop :=
  ∃ l, i < l ∧ Order.cof (Iio l) = ℵ₀ ∧ CutLaw univ l (U.pushforward g) ∧
    TerminalDefect k μ (U.pushforward g) τ ∧ omegaSquareStep (k i) ≤ k l ∧ k l < τ

theorem FloorAtlas.project (h : FloorAtlas k B R T i τ F) (hs : AtlasMap k B T i F g)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) (hB : JechSystem (rowArray k) B)
    (hr : R ⊆ E) (ht : PrefixTop k E i τ) (hR : ∀ t ∈ R, (k t).IsSingular)
    (hU : CutLaw T i U) (hv : TerminalDefect k μ U τ) :
    CountableProjection k μ i U τ g := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hd := h.preserve hs h0 hp hB hr ht hU hv
  have hV := hU.ultra.pushforward g
  have hH := hs.large hU
  obtain ⟨x,hx⟩ := terminal_fixed_cut hV h0 hg he hd
    ((U.pushforward g).eventually_mono hH fun _ hy => (h.true_value hy).1)
  have hlo : i < x := by
    by_contra hn
    exact hV.1.not_eventually_false
      ((U.pushforward g).eventually_mono ((U.pushforward g).eventually_and hx.sites hH)
        fun _ hj => hn ((h.beyond hu hk hc hg hR hj.2).trans_lt hj.1.2))
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ hx.strict_limit
  have hsing := hc.singular hg hl hu (hk x)
  exact ⟨x,hlo,hx.countable_trace h.countable hH,hx,hd,
    ciSup_le (fun m => (hx.terminal_bands hu hk hc hg hsing hd hlo m).le),
    hx.lower hc hg hl hsing (fun t => rowArray_regular h0 (t,0))
      (base_lt_horizontalRow k 0) hd.value⟩

end InfinitaryCombinatorics.PCF

/-!
# Either one floor realizes the value or a whole countable atlas works

At a cut of the refined club choose the finite covers and the
thresholds before quantifying over the original terminal laws.
The latter may still have different target cuts.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
def UniformAtlas (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R T : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  ∃ F, FloorAtlas k B R T i τ F ∧
    (∀ ν, OnSupport (horizontalRow k 0) (⋃ n, F n) ν →
      AtTail (horizontalRow k 0) R i ν ∧ ν ≤ τ ∧ (ν < τ → ν ∈ range (horizontalRow k 0))) ∧
    ∀ g, AtlasMap k B T i F g → ∀ U, CutLaw T i U → TerminalDefect k μ U τ →
      CountableProjection k μ i U τ g

theorem ReceiverData.uniform_atlas (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    ∃ T ⊆ R, IsClub T ∧ ∀ i ∈ T, ∀ τ < μ, PrefixTop k E i τ →
      (∃ j, j < i) → OnOneFloor k B R i τ ∨ UniformAtlas k μ B R T i τ := by
  obtain ⟨T,ht,hT,ha⟩ := h.reflect_subclub hd hu hk hg hc hw hR (hRE.trans hED)
  refine ⟨T,ht,hT,fun i hi τ hτ htop hlo => ?_⟩
  by_cases hx : OnOneFloor k B R i τ
  · exact Or.inl hx
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  obtain ⟨F,hF⟩ := ha.atlas h0 hp hw h.system hi hdm hRE htop hτ hlo hx
  refine Or.inr ⟨F,hF,?_,fun g hs U hU hv =>
    hF.project hs hu hk hc hg he h.system hRE htop
      (fun t hy => hc.singular hg (h.limits t (hED (hRE hy))) hu (hk t)) hU hv⟩
  intro ν hv
  have hl := (hF.read h0 hp hRE htop hv).2
  exact ⟨hl,hdm.on_cut hRE htop hτ hl⟩

end InfinitaryCombinatorics.PCF
