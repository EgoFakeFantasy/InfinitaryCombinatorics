import InfinitaryCombinatorics.PCF.Sh805.NarrowPanelTrace

/-!
# Cofinal traces of one height profile and their exact values
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
def HeightHit (a : ULift.{u} ℕ → Cardinal.{u}) (Z : Set ℕ) (ν : Cardinal.{u}) : Prop :=
  ∃ L : Ideal (ULift.{u} ℕ), L.IsUltrafilterDual ∧ (heightFr Z).Le L ∧
    HasTrueCofinality (frame a L) (length ν)

theorem heightFr_le_of_tail (h : ∃ d, ∀ n ≥ d, n ∈ Y → n ∈ Z) :
    (heightFr.{u} Z).Le (heightFr Y) := by
  obtain ⟨d,hd⟩ := h
  rintro _ ⟨m,hm⟩
  refine ⟨max d m,?_⟩
  intro n hn hy
  exact hm n (le_of_max_le_right hn) (hd n (le_of_max_le_left hn) hy)

theorem HeightHit.lift (h : HeightHit a Y ν)
    (ht : ∃ d, ∀ n ≥ d, n ∈ Y → n ∈ Z) : HeightHit a Z ν := by
  obtain ⟨L,hL,hl,hv⟩ := h
  exact ⟨L,hL,fun _ hx => hl _ (heightFr_le_of_tail ht _ hx),hv⟩

theorem HeightHit.sub (h : HeightHit a Y ν) (hs : Y ⊆ Z) : HeightHit a Z ν :=
  h.lift ⟨0,fun _ _ h' => hs h'⟩

theorem heightTrace_of_unique (hr : ∀ t, (a t).IsRegular)
    (hp : ∀ t, #(ULift.{u} ℕ) < a t) (hz : IsCofinal Z)
    (h : ∀ γ, HeightHit a Z γ → γ = ν) :
    SpectralTrace a (heightFr Z) ν ν := by
  refine ⟨fun W hw hl γ ht => ⟨(h _ ⟨W,hw,hl,ht⟩).ge,(h _ ⟨W,hw,hl,ht⟩).le⟩,?_⟩
  intro _
  apply tcf_of_all_extensions hr hp (heightFr_proper hz)
  intro W hw hl
  obtain ⟨ρ,_,hv⟩ := ultra_tcf_indexed hr hw
  exact (h ρ ⟨W,hw,hl,hv⟩) ▸ hv

theorem HeightHit.eq_of_trace (h : HeightHit a Z γ) (ht : SpectralTrace a (heightFr Z) ν ν) :
    γ = ν := by
  obtain ⟨L,hL,hl,he⟩ := h
  obtain ⟨h₁,h₂⟩ := ht.1 L hL hl _ he
  exact le_antisymm h₂ h₁

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous upper bounds for all free heights at each selected anchor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
theorem TerminalPanel.all_bounds (h : TerminalPanel k μ B R i U V b)
    (hs : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) :
    U.Eventually fun j => ∀ Z ν, HeightHit (s j) Z ν → ν ≤ b j := by
  apply U.eventually_mono h.anchored
  rintro j ⟨Y,_,w,hp',hv,_⟩ Z ν ⟨L,hL,hl,ht⟩
  have hfree := freeHeights_of_extends hL hl
  have hval := hs.heights hk hp hv.ultra hfree ht
  apply hB.tcf_le_of_mem (hfree.left hv.ultra) hval
  apply (Ideal.fubini_eventually_iff L (heightSlice (V j)) _).mpr
  apply L.eventually_mono (hfree.tail w)
  intro n hn
  have hb := terminal_generator_large hk hp hB hv.ultra (h.value j)
  change (V j).Eventually fun t => (t,n.down+1) ∈ B (b j)
  exact (V j).eventually_mono ((V j).eventually_and hv.sites hb)
    fun t h' => hB.transitive _ (t,0) h'.2 (hp'.tail t h'.1.1 _ hn)

theorem PureProfile.above_block (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hv : ∀ t, (V t).IsUltrafilterDual)
    (he : BlockRowsBelow k i τ n (V j)) (hh : HeightHit (s j) Z ν) :
    omegaStep^[n] (k i) < ν := by
  obtain ⟨_,_,_,d,hd⟩ := he
  obtain ⟨L,hL,hl,ht⟩ := hh
  have hp := (freeHeights_of_extends hL hl).tail d
  have hon : OnSupport (s j) {m | d ≤ m.down} ν :=
    ⟨L,hL,fun h' => (hL.small_iff_not_eventually _).mp h' hp,ht⟩
  obtain ⟨m,hm,hm'⟩ := hon.lower (hs.regular hk hv j)
  obtain ⟨x,hx,_,_,he'⟩ := hd m.down hm
  exact ((hx.trans_lt (lt_finStep_succ _ _)).trans_le
    ((unique_tcf _ he' (hs j m)).le.trans hm'))

end InfinitaryCombinatorics.PCF

/-!
# Every fixed low value is absent on a large set of anchors for all height laws at once
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
theorem ExactPanel.reject_value (h : ExactPanel k μ B R i U τ V b)
    (hs : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : TerminalDefect k μ U τ) (hν : ν < τ) :
    U.Eventually fun j => ∀ Z, ¬ HeightHit (s j) Z ν := by
  have hm := (hu.eventually_or_eventually_not (fun j => (j,0) ∈ B ν)).resolve_left
    (fun he => hν.not_ge (terminal_le_of_mem hk hp hB hu ht.value he))
  apply U.eventually_mono (U.eventually_and hm h.anchored)
  rintro j ⟨hj,_,_,_,_,_,ha⟩ Z ⟨L,hL,hl,hv⟩
  have hfree := freeHeights_of_extends hL hl
  have hV := (h.law j).ultra
  have hU := hfree.left hV
  apply hj
  apply hfree.row hk hw hB (hν.trans ht.below) ha
  exact (hU.small_or_compl_small _).resolve_left
    (ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
      (hB.generates ν) hU (hs.heights hk hp hV hfree hv))

end InfinitaryCombinatorics.PCF

/-!
# One recorded value somewhere in each large rectangle, or one clean rectangle
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
def RectangleHit (s : Point δ → ULift.{u} ℕ → Cardinal.{u})
    (A : Set (Point δ)) (Z : Set ℕ) (ν : Cardinal.{u}) : Prop :=
  ∃ j ∈ A, HeightHit (s j) Z ν

/-- On no cofinal thinning is there a large family of anchors simultaneously
free of all lower values. No uniformity of witnesses inside the rectangle. -/
def PersistentLows (s : Point δ → ULift.{u} ℕ → Cardinal.{u})
    (U : Ideal (Point δ)) (τ : Cardinal.{u}) (Z : Set ℕ) : Prop :=
  ∀ Y ⊆ Z, IsCofinal Y → ∀ A, U.Eventually A → ∃ ν < τ, RectangleHit s (setOf A) Y ν

def StableInner (k : Point δ → Cardinal.{u}) (τ : Cardinal.{u}) (Z : Set ℕ)
    (W : Ideal (Point δ)) (a : ULift.{u} ℕ → Cardinal.{u}) : Prop :=
  HasTrueCofinality (frame (horizontalRow k 0) W) (length τ) ∧
  SpectralTrace a (heightFr Z) τ τ ∧
  ∀ L : Ideal (ULift.{u} ℕ), L.IsUltrafilterDual → (heightFr Z).Le L →
    SameInnerOrder k τ W L a

theorem StableInner.rigid (h : StableInner k τ Z W a)
    (hy : Y ⊆ Z) (hv : HeightHit a Y ν) : ν = τ :=
  (hv.sub hy).eq_of_trace h.2.1

end InfinitaryCombinatorics.PCF

/-!
# A common all-filter block unless every rectangle has a lower hit
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
theorem ExactPanel.stable_or_low (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (Z : Set ℕ) :
    (∃ Y ⊆ Z, IsCofinal Y ∧ U.Eventually fun j => StableInner k τ Y (V j) (s j)) ∨
      PersistentLows s U τ Z := by
  classical
  by_cases hn : PersistentLows s U τ Z
  · exact Or.inr hn
  unfold PersistentLows at hn
  push Not at hn
  obtain ⟨Y,hy,hY,A,hA,hν⟩ := hn
  refine Or.inl ⟨Y,hy,hY,?_⟩
  have hV (j) := (h.law j).ultra
  apply U.eventually_mono (U.eventually_and hA (h.all_bounds hs hk hp hB))
  rintro j ⟨hj,hj'⟩
  have hrig (γ) (hg : HeightHit (s j) Y γ) : γ = τ :=
    le_antisymm ((hj' Y γ hg).trans (h.cap j))
      (le_of_not_gt fun hlt => hν γ hlt ⟨j,hj,hg⟩)
  have ht := heightTrace_of_unique (hs.regular hk hV j)
    (hs.countable_lt hk (hV j)) hY hrig
  have hval (L : Ideal (ULift.{u} ℕ)) (hL : L.IsUltrafilterDual) (hle : (heightFr Y).Le L) :
      HasTrueCofinality (frame (s j) L) (length τ) := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (hs.regular hk hV j) hL
    exact hrig ν ⟨L,hL,hle,hv⟩ ▸ hv
  obtain ⟨W,hW,hl⟩ := exists_ultrafilterDual_ideal_extending _ (heightFr_proper.{u} hY)
  have hτ : b j = τ := le_antisymm (h.cap j) (hj' Y τ ⟨W,hW,hl,hval W hW hl⟩)
  have hb : HasTrueCofinality (frame (horizontalRow k 0) (V j)) (length τ) := hτ ▸ h.value j
  refine ⟨hb,ht,?_⟩
  intro L hL hle
  have hL' := freeHeights_of_extends hL hle
  exact ⟨hb,hval L hL hle,hL'.sites hk hp hw hB (hV j) hb,
    hs.heights hk hp (hV j) hL' (hval L hL hle)⟩

end InfinitaryCombinatorics.PCF

/-!
# Realize the minimum on an entire cofinal height set
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
structure HeightRectangle (U : Ideal (Point δ)) (Z : Set ℕ) where
  sites : Set (Point δ)
  large : U.Eventually (· ∈ sites)
  heights : Set ℕ
  sub : heights ⊆ Z
  cofinal : IsCofinal heights

theorem PersistentLows.minimum (h : PersistentLows s U τ Z)
    (hr : ∀ j n, (s j n).IsRegular) (hp : ∀ j n, #(ULift.{u} ℕ) < s j n)
    (hy : Y ⊆ Z) (hcof : IsCofinal Y) (hA : U.Eventually (· ∈ A)) :
    ∃ j ∈ A, ∃ ν < τ, HeightHit (s j) Y ν ∧
      (∃ W ⊆ Y, IsCofinal W ∧ SpectralTrace (s j) (heightFr W) ν ν) ∧
      ∀ γ, RectangleHit s A Y γ → ν ≤ γ := by
  obtain ⟨γ,hγ,hg⟩ := h Y hy hcof (· ∈ A) hA
  obtain ⟨ν,⟨j,hj,L,hL,hl,ht⟩,hmin⟩ :=
    wellFounded_lt.has_min {v | RectangleHit s A Y v} ⟨γ,hg⟩
  have hm (ρ) (hh : RectangleHit s A Y ρ) : ν ≤ ρ := le_of_not_gt (hmin _ hh)
  refine ⟨j,hj,ν,(hm γ hg).trans_lt hγ,⟨L,hL,hl,ht⟩,?_,hm⟩
  obtain ⟨G,hG⟩ := jech_9_5 (hr j) (hp j)
  have he : L.Eventually (· ∈ (G ν)) := (hL.small_or_compl_small _).resolve_left
    (ultra_generator (hr j) (hp j) (hG.generates ν) hL ht)
  let W : Set ℕ := {m ∈ Y | (ULift.up m : ULift.{u} ℕ) ∈ G ν}
  have hw : W ⊆ Y := fun _ h' => h'.1
  have hc : IsCofinal W := by
    intro d
    by_contra hn
    have hY : L.Eventually fun n => n.down ∈ Y := hl _ ⟨0,fun _ _ hy h' => h' hy⟩
    exact hL.1.not_eventually_of_forall_not
      (fun n h' => hn ⟨n.down,⟨h'.1,h'.2.1⟩,h'.2.2⟩)
      (L.eventually_and hY (L.eventually_and he ((freeHeights_of_extends hL hl).tail d)))
  refine ⟨W,hw,hc,heightTrace_of_unique (hr j) (hp j) hc ?_⟩
  intro ρ hh
  refine le_antisymm ?_ (hm _ ⟨j,hj,hh.sub hw⟩)
  obtain ⟨M,hM,hm',hv⟩ := hh
  exact hG.tcf_le_of_mem hM hv (hm' _ ⟨0,fun _ _ hx h' => h' hx.2⟩)

end InfinitaryCombinatorics.PCF

/-!
# One rising step with point and entire old label excluded
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
structure RisingStep (k : Point δ → Cardinal.{u}) (s : Point δ → ULift.{u} ℕ → Cardinal.{u})
    (T : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (P : ℕ → Set (Point δ))
    (n : ℕ) (A A' : HeightRectangle U Z) (j : Point δ) (ν : Cardinal.{u}) : Prop where
  mem : j ∈ A.sites
  mark : j ∈ P n
  site : j ∈ T ∩ Iio i
  lower : omegaStep^[n] (k i) < ν
  upper : ν < τ
  occurs : HeightHit (s j) A.heights ν
  actual : SpectralTrace (s j) (heightFr A'.heights) ν ν
  sub : A'.heights ⊆ A.heights
  beyond : ∀ y ∈ A'.sites, j < y
  jump : ∀ γ, RectangleHit s A'.sites A'.heights γ → ν < γ

theorem ExactPanel.rising_step (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (hl : PersistentLows s U τ Z)
    (hP : ∀ n, U.Eventually (· ∈ (P n)))
    (n : ℕ) (D : HeightRectangle U Z) :
    ∃ D' j ν, RisingStep k s T i τ P n D D' j ν := by
  have hV (j) := (h.law j).ultra
  let X := {x ∈ D.sites | x ∈ P n ∧ x ∈ T ∩ Iio i ∧ BlockRowsBelow k i τ n (V x)}
  have hX : U.Eventually (· ∈ X) := U.eventually_and D.large
    (U.eventually_and (hP n) (U.eventually_and hU.sites (h.exits n)))
  obtain ⟨j,hj,ν,hν,hit,⟨W,hw',hc,hc'⟩,hmin⟩ := hl.minimum
    (hs.regular hk hV) (fun x => hs.countable_lt hk (hV x)) D.sub D.cofinal hX
  let X' := {x ∈ X | j < x ∧ ∀ Y, ¬ HeightHit (s x) Y ν}
  have hX' : U.Eventually (· ∈ X') := U.eventually_and hX (U.eventually_and
    (hU.finalSeg j hj.2.2.1.2) (h.reject_value hs hk hp hw hB hU.ultra ht hν))
  refine ⟨⟨X',hX',W,hw'.trans D.sub,hc⟩,j,ν,hj.1,hj.2.1,hj.2.2.1,
    hs.above_block hk hV hj.2.2.2 hit,hν,hit,hc',hw',fun _ h' => h'.2.1,?_⟩
  rintro γ ⟨x,hx,hg⟩
  exact lt_of_le_of_ne (hmin γ ⟨x,hx.1,hg.sub hw'⟩) (fun he => hx.2.2 W (he ▸ hg))

end InfinitaryCombinatorics.PCF

/-!
# Simultaneously increasing original anchors and lower cofinalities
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
def MarkedGrowth (k : Point δ → Cardinal.{u}) (T : Set (Point δ)) (i : Point δ)
    (τ : Cardinal.{u}) (P : ℕ → Set (Point δ)) (x : ℕ → Point δ)
    (q : ℕ → Cardinal.{u}) : Prop :=
  StrictMono x ∧ StrictMono q ∧
  ∀ n, x n ∈ P n ∧ x n ∈ T ∩ Iio i ∧ omegaStep^[n] (k i) < q n ∧ q n < τ

theorem ExactPanel.rising_sequence (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (hl : PersistentLows s U τ Z)
    (hP : ∀ n, U.Eventually (· ∈ (P n)))
    (hy : Y ⊆ Z) (hc : IsCofinal Y) :
    ∃ x q, ∃ z : ℕ → Set ℕ, MarkedGrowth k T i τ P x q ∧ Antitone z ∧
      ∀ n, z n ⊆ Y ∧ IsCofinal (z n) ∧ SpectralTrace (s (x n)) (heightFr (z n)) (q n) (q n) := by
  classical
  choose step p v hwit using h.rising_step hs hk hp hw hB hU ht hl hP
  let D : ℕ → HeightRectangle U Z := Nat.rec ⟨univ,U.eventually_of_forall (fun _ => trivial),Y,hy,hc⟩ step
  let x : ℕ → Point δ := fun n => p n (D n)
  let q : ℕ → Cardinal.{u} := fun n => v n (D n)
  have he (n) : RisingStep k s T i τ P n (D n) (D (n+1)) (x n) (q n) := hwit n (D n)
  have ha : Antitone fun n => (D n).heights := antitone_nat_of_succ_le (fun n => (he n).sub)
  have hx : StrictMono x := strictMono_nat_of_lt_succ
    (fun n => (he n).beyond _ (he (n+1)).mem)
  have hq : StrictMono q := strictMono_nat_of_lt_succ
    (fun n => (he n).jump _ ⟨_,(he (n+1)).mem,(he (n+1)).occurs⟩)
  exact ⟨x,q,fun n => (D (n+1)).heights,⟨hx,hq,
    fun n => ⟨(he n).mark,(he n).site,(he n).lower,(he n).upper⟩⟩,
    fun _ _ h' => ha (Nat.succ_le_succ h'),fun n =>
      ⟨ha (Nat.zero_le (n+1)),(D (n+1)).cofinal,(he n).actual⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# A single cofinal thinning supporting all the selected true traces
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
theorem diagonal_height_set (ha : Antitone z)
    (hz : ∀ n, z n ⊆ Y ∧ IsCofinal (z n)) :
    ∃ W ⊆ Y, IsCofinal W ∧ ∀ n, ∃ d, ∀ m ≥ d, m ∈ W → m ∈ z n := by
  choose g hg hg' using fun n => (hz n).2 n
  refine ⟨range g,?_,fun n => ⟨g n,mem_range_self _,hg' n⟩,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (hz n).1 (hg n)
  intro n
  obtain ⟨a,ha'⟩ := ((Set.finite_lt_nat n).image g).bddAbove
  refine ⟨a+1,?_⟩
  rintro _ hm ⟨t,rfl⟩
  have hnt : n ≤ t := le_of_not_gt fun hlt =>
    (Nat.not_succ_le_self a) (hm.trans (ha' ⟨t,hlt,rfl⟩))
  exact ha hnt (hg t)

theorem ExactPanel.common_lows (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (hl : PersistentLows s U τ Z)
    (hP : ∀ n, U.Eventually (· ∈ (P n)))
    (hy : Y ⊆ Z) (hc : IsCofinal Y) :
    ∃ X ⊆ Y, IsCofinal X ∧ ∃ x q, MarkedGrowth k T i τ P x q ∧
      ∀ n, SpectralTrace (s (x n)) (heightFr X) (q n) (q n) := by
  obtain ⟨x,q,z,hm,ha,hz⟩ := h.rising_sequence hs hk hp hw hB hU ht hl hP hy hc
  obtain ⟨X,hx,hc',hX⟩ := diagonal_height_set ha (fun n => ⟨(hz n).1,(hz n).2.1⟩)
  refine ⟨X,hx,hc',x,q,hm,?_⟩
  have hV (j) := (h.law j).ultra
  intro n
  exact heightTrace_of_unique (hs.regular hk hV (x n))
    (hs.countable_lt hk (hV (x n))) hc'
    (fun _ h' => (h'.lift (hX n)).eq_of_trace (hz n).2.2)

end InfinitaryCombinatorics.PCF

/-!
# Increasing true height traces force eventually injective finite rows
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
theorem height_separation {a' : ULift.{u} ℕ → Cardinal.{u}}
    (hr : ∀ m, (a m).IsRegular) (hr' : ∀ m, (a' m).IsRegular)
    (ha : SpectralTrace a (heightFr Y) ν ν)
    (hb : SpectralTrace a' (heightFr Y) γ γ) (hne : ν ≠ γ) :
    ∃ d, ∀ m ≥ d, m ∈ Y → a ⟨m⟩ ≠ a' ⟨m⟩ := by
  classical
  by_contra hn
  push Not at hn
  let W := {m ∈ Y | a ⟨m⟩ = a' ⟨m⟩}
  have hw : IsCofinal W := by
    intro n
    obtain ⟨m,hm,hY,he⟩ := hn n
    exact ⟨m,⟨hY,he⟩,hm⟩
  obtain ⟨L,hL,hl⟩ := exists_ultrafilterDual_ideal_extending _ (heightFr_proper.{u} hw)
  have hy : (heightFr Y).Le L :=
    fun _ h' => hl _ (heightFr_le_of_tail (Y := W) (Z := Y) ⟨0,fun _ _ h => h.1⟩ _ h')
  obtain ⟨ρ,hρ,hv⟩ := ultra_tcf_indexed hr hL
  have he : L.Eventually fun m => a m = a' m := hl _ ⟨0,fun _ _ h h' => h' h.2⟩
  have hv' := tcf_of_eventual_eq hr hr' hL.1 hρ he hv
  exact hne ((HeightHit.eq_of_trace ⟨L,hL,hy,hv⟩ ha).symm.trans
    (HeightHit.eq_of_trace ⟨L,hL,hy,hv'⟩ hb))

theorem height_trace_injective (hr : ∀ j n, (s j n).IsRegular)
    (hm : StrictMono q)
    (h : ∀ n, SpectralTrace (s (x n)) (heightFr Y) (q n) (q n)) (N : ℕ) :
    ∃ d, ∀ m ≥ d, m ∈ Y → Function.Injective (fun p : Fin N => s (x p.val) ⟨m⟩) := by
  classical
  choose! e he using fun p r : Fin N => fun hne : p ≠ r =>
    height_separation (hr (x p.val)) (hr (x r.val)) (h p.val) (h r.val)
      (fun heq => hne (Fin.ext (hm.injective heq)))
  obtain ⟨d,hd⟩ := (Set.finite_range fun z : Fin N × Fin N => e z.1 z.2).bddAbove
  refine ⟨d,?_⟩
  intro m hm' hy p r heq
  exact Classical.byContradiction fun hne => he p r hne m ((hd ⟨(p,r),rfl⟩).trans hm') hy heq

end InfinitaryCombinatorics.PCF

/-!
# Common-order stability or a marked ladder on every cofinal trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
/-- Both branches use the same anchored family V and its actual height labels.
In the second branch the marks and the input trace can be specified afresh.
All selected sites share one output trace, chosen before the free laws. -/
theorem ExactPanel.inner_order_alternative (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (Z : Set ℕ) :
    (∃ Y ⊆ Z, IsCofinal Y ∧ U.Eventually fun j => StableInner k τ Y (V j) (s j)) ∨
    (∀ Y ⊆ Z, IsCofinal Y → ∀ P : ℕ → Set (Point δ), (∀ n, U.Eventually (· ∈ (P n))) →
      ∃ W ⊆ Y, IsCofinal W ∧ ∃ x q, MarkedGrowth k T i τ P x q ∧
        (∀ n, SpectralTrace (s (x n)) (heightFr W) (q n) (q n)) ∧
        ∀ N : ℕ, ∃ d, ∀ m ≥ d, m ∈ W →
          Function.Injective (fun p : Fin N => s (x p.val) ⟨m⟩)) := by
  rcases h.stable_or_low hs hk hp hw hB Z with he|hl
  · exact .inl he
  right
  intro Y hy hc P hP
  obtain ⟨W,hW,hc',x,q,hm,hq⟩ := h.common_lows hs hk hp hw hB hU ht hl hP hy hc
  exact ⟨W,hW,hc',x,q,hm,hq,height_trace_injective
    (hs.regular hk (fun j => (h.law j).ultra)) hm.2.1 hq⟩

end InfinitaryCombinatorics.PCF
