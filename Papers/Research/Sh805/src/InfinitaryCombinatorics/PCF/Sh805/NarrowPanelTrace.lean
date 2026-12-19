import InfinitaryCombinatorics.PCF.Sh805.PanelFubiniExchange
import InfinitaryCombinatorics.PCF.Sh805.UniformFloorEscape

/-!
# Live pure addresses after deletion of finitely many low generators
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
/-- Actual labels, retaining the original address and the original cut law. -/
def cleanLayer (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u})
    (F : Set Cardinal.{u}) (n : ℕ) : Set (Point δ) :=
  {x | (x,n+1) ∈ B τ ∧ (∀ ν ∈ F, (x,n+1) ∉ B ν) ∧
    finStep (k x) (n+1) < τ ∧
    AtTail (pairedRow k (fun _ => n)) R i (finStep (k x) (n+1))}

def LayerWidth (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u})
    (F : Set Cardinal.{u}) (Z : Set ℕ) (N : ℕ) : Prop :=
  ∀ n ∈ Z, ∃ z : Fin N → Cardinal.{u},
    ∀ x ∈ cleanLayer k B R i τ F n, finStep (k x) (n+1) ∈ range z

theorem ThinPureRows.bound_layers (h : ThinPureRows k R i τ)
    (B : Cardinal.{u} → Set (Point δ × ℕ)) :
    ∃ N Z, IsCofinal Z ∧ LayerWidth k B R i τ ∅ Z N := by
  obtain ⟨N,Z,hZ,hz⟩ := h
  refine ⟨N,Z,hZ,?_⟩
  intro n hn
  obtain ⟨z,hz⟩ := hz n hn
  exact ⟨z,fun _ hx => hz _ hx.2.2.1 hx.2.2.2⟩

end InfinitaryCombinatorics.PCF

/-!
# One low cap hitting a live layer removes a genuine slot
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
def struckLayers (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (F : Set Cardinal.{u})
    (Z : Set ℕ) (ν : Cardinal.{u}) : Set ℕ :=
  {n | n ∈ Z ∧ ∃ x ∈ cleanLayer k B R i τ F n, (x,n+1) ∈ B ν}

theorem LayerWidth.drop (h : LayerWidth k B R i τ F Z (N+1))
    (hg : StrictMono k) (ν : Cardinal.{u}) :
    LayerWidth k B R i τ (insert ν F) (struckLayers k B R i τ F Z ν) N := by
  rintro n ⟨hn,x,hx,hx'⟩
  obtain ⟨z,hz⟩ := h n hn
  obtain ⟨e,he⟩ := hz x hx
  refine ⟨z ∘ e.succAbove,?_⟩
  intro y hy
  have hm : y ∈ cleanLayer k B R i τ F n :=
    ⟨hy.1,fun _ h' => hy.2.1 _ (mem_insert_of_mem _ h'),hy.2.2⟩
  obtain ⟨d,hd⟩ := hz y hm
  have hne : d ≠ e := by
    rintro rfl
    have hxy : x = y := hg.injective
      ((finStep_strictMono_base _).injective (he.symm.trans hd))
    exact hy.2.1 ν (mem_insert _ _) (hxy ▸ hx')
  obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hne
  exact ⟨t,(congrArg z ht).trans hd⟩

end InfinitaryCombinatorics.PCF

/-!
# Purification of a cofinal set of narrow heights by finite descent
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
structure PurifiedBand (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u})
    (F : Set Cardinal.{u}) (Z : Set ℕ) : Prop where
  finite : F.Finite
  small : ∀ ν ∈ F, ν < τ
  cofinal : IsCofinal Z
  disjoint : ∀ ν < τ, ∃ a, ∀ n ≥ a, n ∈ Z →
    ∀ x ∈ cleanLayer k B R i τ F n, (x,n+1) ∉ B ν

theorem LayerWidth.purify (h : LayerWidth k B R i τ F Z N) (hg : StrictMono k)
    (hf : F.Finite) (hl : ∀ ν ∈ F, ν < τ) (hz : IsCofinal Z) :
    ∃ G Y, F ⊆ G ∧ Y ⊆ Z ∧ PurifiedBand k B R i τ G Y := by
  induction N generalizing F Z with
  | zero =>
    refine ⟨F,Z,Subset.rfl,Subset.rfl,hf,hl,hz,fun _ _ => ⟨0,?_⟩⟩
    intro n _ hn x hx
    obtain ⟨z,hz'⟩ := h n hn
    obtain ⟨e,_⟩ := hz' x hx
    exact Fin.elim0 e
  | succ N ih =>
    by_cases hhit : ∃ ν < τ, IsCofinal (struckLayers k B R i τ F Z ν)
    · obtain ⟨ν,hν,hn⟩ := hhit
      have hs : ∀ γ ∈ insert ν F, γ < τ := by
        rintro γ (rfl|hγ)
        · exact hν
        exact hl γ hγ
      obtain ⟨G,Y,hG,hY,hclean⟩ := ih (h.drop hg ν) (hf.insert _) hs hn
      exact ⟨G,Y,(subset_insert _ _).trans hG,fun _ hy => (hY hy).1,hclean⟩
    refine ⟨F,Z,Subset.rfl,Subset.rfl,hf,hl,hz,?_⟩
    intro ν hν
    by_contra h'
    apply hhit
    refine ⟨ν,hν,?_⟩
    intro a
    push Not at h'
    obtain ⟨n,ha,hn,x,hx,hx'⟩ := h' a
    exact ⟨n,⟨hn,x,hx,hx'⟩,ha⟩

end InfinitaryCombinatorics.PCF

/-!
# The true product over the entire surviving band, modulo bounded heights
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
/-- Ignore everything off the chosen band and every bounded set of heights.
Do not choose a single address per height. -/
def bandIdeal (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u})
    (F : Set Cardinal.{u}) (Z : Set ℕ) : Ideal (Point δ × ℕ) where
  Small A := ∃ a, ∀ n ≥ a, n ∈ Z → ∀ x ∈ cleanLayer k B R i τ F n, ¬ A (x,n+1)
  empty_small := ⟨0,fun _ _ _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨a,ha⟩ hs
    exact ⟨a,fun n hn hz x hx h => ha n hn hz x hx (hs _ h)⟩
  union_small := by
    rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,?_⟩
    rintro n hn hz x hx (h|h)
    · exact ha n (le_of_max_le_left hn) hz x hx h
    exact hb n (le_of_max_le_right hn) hz x hx h

theorem PurifiedBand.trace (h : PurifiedBand k B R i τ F Z)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (he : (bandIdeal k B R i τ F Z).IsProper) :
    SpectralTrace (rowArray k) (bandIdeal k B R i τ F Z) τ τ := by
  apply spectralTrace_of_tests (rowArray_regular hk) (rowArray_progressive hk hp)
    hB.generates he (E := univ)
  · exact Ideal.eventually_of_forall _ (fun _ => trivial)
  · exact ⟨0,fun _ _ _ _ hx hn => hn hx.1⟩
  exact fun ν hν _ => h.disjoint ν hν

end InfinitaryCombinatorics.PCF

/-!
# Avoid finitely many low caps with one anchor, and avoid them along its whole late column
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
def AvoidBand (B : Cardinal.{u} → Set (Point δ × ℕ)) (F : Set Cardinal.{u})
    (x : Point δ) : Prop :=
  ∃ d, ∀ n ≥ d, ∀ ν ∈ F, (x,n+1) ∉ B ν

theorem TerminalDefect.avoid_band (h : TerminalDefect k μ U τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (hf : F.Finite) (hl : ∀ ν ∈ F, ν < τ) :
    U.Eventually (AvoidBand B F) := by
  classical
  have hmiss : U.Eventually fun j => ∀ ν ∈ F, (j,0) ∉ B ν := by
    refine (hu.eventually_or_eventually_not _).resolve_right ?_
    intro hn
    obtain ⟨ν,hν,he⟩ := hu.exists_eventually_of_finset_cover
      (P := fun ν j => (j,0) ∈ B ν) hf.toFinset
      (U.eventually_mono hn (by
        intro j hj
        push Not at hj
        obtain ⟨ν,hν,hv⟩ := hj
        exact ⟨ν,hf.mem_toFinset.mpr hν,hv⟩))
    exact (hl ν (hf.mem_toFinset.mp hν)).not_ge
      (terminal_le_of_mem hk hp hB hu h.value he)
  apply U.eventually_mono hmiss
  intro j hj
  choose! a ha using fun ν hν => missing_pure_tail hk hw hB (hj ν hν)
  obtain ⟨m,hm⟩ := (hf.image a).bddAbove
  exact ⟨m,fun n hn ν hν => ha ν hν n ((hm (mem_image_of_mem a hν)).trans hn)⟩

theorem RowAnchor.low_omitted (h : RowAnchor μ B j U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    {x : Point δ} (hv : HasTrueCofinality
      (frame (pairedRow k (fun _ => n)) U) (length (finStep (k x) (n+1))))
    (hl : ν < μ) (hn : (j,n+1) ∉ B ν) : (x,n+1) ∉ B ν := by
  intro hx
  have hU := hu.pushforward (fun t => (t,n+1))
  have ht := (raw_height_iff hk hp hu (fun _ => n) _).mpr hv
  have he := (hU.small_or_compl_small _).resolve_left
    (ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
      (hB.generates _) hU ht)
  exact hn (h n ν hl (U.eventually_mono he
    (fun _ hz => hB.transitive ν _ hx hz)))

end InfinitaryCombinatorics.PCF

/-!
# The original panel still lands in every sufficiently high clean layer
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
def SurvivesBand (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (F : Set Cardinal.{u})
    (a : ULift.{u} ℕ → Cardinal.{u}) : Prop :=
  ∃ d, ∀ n ≥ d, ∃ x ∈ cleanLayer k B R i τ F n, a ⟨n⟩ = finStep (k x) (n+1)

theorem ExactPanel.survives (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (ht : TerminalDefect k μ U τ)
    (hf : F.Finite) (hl : ∀ ν ∈ F, ν < τ) :
    U.Eventually fun j => SurvivesBand k B R i τ F (s j) := by
  have hmem := terminal_generator_large hk hp hB
    (hu.fubini V (fun j => (h.law j).ultra)) h.joint_value
  have hj := (Ideal.fubini_eventually_iff U V _).mp hmem
  apply U.eventually_mono (U.eventually_and (U.eventually_and h.anchored hj)
    (U.eventually_and (h.exits 0) (ht.avoid_band hk hp hw hB hu hf hl)))
  rintro j ⟨⟨⟨Y,_,w,hp',hy,ha⟩,hj⟩,⟨_,_,_,d,hd⟩,a,hm⟩
  refine ⟨max w (max d a),?_⟩
  intro n hn
  obtain ⟨x,_,hx,_,hv⟩ := hd n (le_of_max_le_left (le_of_max_le_right hn))
  have hV := (h.law j).ultra
  refine ⟨x,⟨?_,?_,hx,⟨V j,h.law j,hv⟩⟩,unique_tcf _ (hs j ⟨n⟩) hv⟩
  · have hW := hV.pushforward (fun t => (t,n+1))
    have he : ((V j).pushforward (fun t => (t,n+1))).Eventually (· ∈ (B τ)) :=
      (V j).eventually_mono ((V j).eventually_and hy.sites hj) fun t h' =>
        hB.transitive _ (t,0) h'.2 (hp'.tail t h'.1.1 n (le_of_max_le_left hn))
    exact (hB.closed τ).subset ⟨_,hW,fun hh => (hW.small_iff_not_eventually _).mp hh he,
      (raw_height_iff hk hp hV (fun _ => n) _).mpr hv⟩
  exact fun ν hν => ha.low_omitted hk hp hB hV hv ((hl ν hν).trans ht.below)
    (hm n (le_of_max_le_right (le_of_max_le_right hn)) ν hν)

end InfinitaryCombinatorics.PCF

/-!
# Free heights on a single trace, without choosing another subsequence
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
def heightFr (Z : Set ℕ) : Ideal (ULift.{u} ℕ) where
  Small A := ∃ d, ∀ n ≥ d, n ∈ Z → ¬ A ⟨n⟩
  empty_small := ⟨0,fun _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨d,hd⟩ hs
    exact ⟨d,fun n hn hz h => hd n hn hz (hs _ h)⟩
  union_small := by
    rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,?_⟩
    rintro n hn hz (h|h)
    · exact ha n (le_of_max_le_left hn) hz h
    exact hb n (le_of_max_le_right hn) hz h

theorem heightFr_proper (h : IsCofinal Z) : (heightFr.{u} Z).IsProper := by
  rintro ⟨d,hd⟩
  obtain ⟨n,hn,he⟩ := h d
  exact hd n he hn trivial

theorem freeHeights_of_extends (h : L.IsUltrafilterDual) (he : (heightFr Z).Le L) :
    FreeHeights L :=
  ⟨h,fun d => he _ ⟨d,fun _ hn _ h' => h' hn⟩⟩

theorem SurvivesBand.proper {a : ULift.{u} ℕ → Cardinal.{u}}
    (h : SurvivesBand k B R i τ F a) (hz : IsCofinal Z) :
    (bandIdeal k B R i τ F Z).IsProper := by
  rintro ⟨d,hd⟩
  obtain ⟨t,ht⟩ := h
  obtain ⟨n,hn,he⟩ := hz (max t d)
  obtain ⟨x,hx,_⟩ := ht n (le_of_max_le_left he)
  exact hd n (le_of_max_le_right he) hn x hx trivial

end InfinitaryCombinatorics.PCF

/-!
# Every surviving pure profile on the same cofinal trace has true cofinality modulo finite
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
theorem PureProfile.countable_lt (h : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j)
    (hv : (V j).IsUltrafilterDual) (n : ULift.{u} ℕ) :
    #(ULift.{u} ℕ) < s j n := by
  simp only [mk_uLift,mk_nat,lift_aleph0]
  have hon : OnSupport (pairedRow k (fun _ => n.down)) univ (s j n) :=
    ⟨V j,hv,hv.1,h j n⟩
  obtain ⟨x,_,hx⟩ := hon.lower (fun t => rowArray_regular hk (t,n.down+1))
  exact ((hk x).trans_lt (lt_finStep_succ _ _)).trans_le hx

theorem SurvivesBand.value (h : SurvivesBand k B R i τ F (s j))
    (hs : PureProfile k V s) (hv : ∀ t, (V t).IsUltrafilterDual)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hc : PurifiedBand k B R i τ F Z) :
    SpectralTrace (s j) (heightFr Z) τ τ := by
  classical
  haveI : Nonempty (Point δ) := ⟨j⟩
  have tr := hc.trace hk hp hB (h.proper hc.cofinal)
  obtain ⟨d,hd⟩ := h
  choose! z hz he using hd
  let p (n : ULift.{u} ℕ) := (z n.down,n.down+1)
  have hr (x) : #(ULift.{u} ℕ) < rowArray k x := by
    simp only [mk_uLift,mk_nat,lift_aleph0]
    rcases x with ⟨t,_|n⟩
    · exact (hk t).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hk t).trans_lt (lt_finStep_succ _ _)
  have ht (L : Ideal (ULift.{u} ℕ)) (hu : L.IsUltrafilterDual) (hl : (heightFr Z).Le L) :
      HasTrueCofinality (frame (s j) L) (length τ) := by
    have hW := hu.pushforward p
    have hle : (bandIdeal k B R i τ F Z).Le (L.pushforward p) := by
      rintro _ ⟨a,ha⟩
      refine hl _ ⟨max a d,?_⟩
      intro n hn hzn
      exact ha n (le_of_max_le_left hn) hzn _ (hz n (le_of_max_le_right hn))
    obtain ⟨γ,hγ,he'⟩ := ultra_tcf_indexed (rowArray_regular hk) hW
    have hlh := tr.1 _ hW hle _ he'
    have hγτ : γ = τ := le_antisymm hlh.2 hlh.1
    have hq := (readout_tcf_iff p (rowArray_regular hk) hr hu _).mp he'
    have hEq : L.Eventually fun n => (rowArray k ∘ p) n = s j n :=
      L.eventually_mono ((freeHeights_of_extends hu hl).tail d) fun n hn => (he _ hn).symm
    exact hγτ ▸ tcf_of_eventual_eq (fun n => rowArray_regular hk (p n))
      (hs.regular hk hv j) hu.1 hγ hEq hq
  refine ⟨?_,fun _ => tcf_of_all_extensions (hs.regular hk hv j)
    (hs.countable_lt hk (hv j)) (heightFr_proper hc.cofinal) ht⟩
  intro L hu hl γ hγ
  exact ⟨(unique_tcf _ (ht L hu hl) hγ).le,(unique_tcf _ hγ (ht L hu hl)).le⟩

end InfinitaryCombinatorics.PCF

/-!
# One outer large set of inner laws works for every free height law on the band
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
def CommonCleanTrace (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (F : Set Cardinal.{u}) (Z : Set ℕ)
    (W : Ideal (Point δ)) (a : ULift.{u} ℕ → Cardinal.{u}) : Prop :=
  SurvivesBand k B R i τ F a ∧
  HasTrueCofinality (frame (horizontalRow k 0) W) (length τ) ∧
  SpectralTrace a (heightFr Z) τ τ ∧
  ∀ L : Ideal (ULift.{u} ℕ), L.IsUltrafilterDual → (heightFr Z).Le L →
    SameInnerOrder k τ W L a

theorem ExactPanel.clean_orders (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (ht : TerminalDefect k μ U τ)
    (hc : PurifiedBand k B R i τ F Z) :
    U.Eventually fun j => CommonCleanTrace k B R i τ F Z (V j) (s j) := by
  have he := h.survives hs hk hp hw hB hu ht hc.finite hc.small
  have hV (j) := (h.law j).ultra
  obtain ⟨W,hW,hl⟩ := exists_ultrafilterDual_ideal_extending _ (heightFr_proper.{u} hc.cofinal)
  have hw' := freeHeights_of_extends hW hl
  obtain ⟨c,hc'⟩ := h.exchange hs hk hp hw hB hu ht (J := fun _ => W) (fun _ => hw')
  apply U.eventually_mono (U.eventually_and he hc'.bound)
  rintro j ⟨hj,hj'⟩
  have ht' := hj.value hs hV hk hp hB hc
  have hval (L : Ideal (ULift.{u} ℕ)) (hL : L.IsUltrafilterDual) (hle : (heightFr Z).Le L) :
      HasTrueCofinality (frame (s j) L) (length τ) := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (hs.regular hk hV j) hL
    obtain ⟨h1,h2⟩ := ht'.1 L hL hle ν hv
    exact (le_antisymm h2 h1) ▸ hv
  have hτ : b j = τ := le_antisymm (h.cap j)
    ((unique_tcf _ (hval W hW hl) (hc'.pure j)).le.trans hj')
  have hb : HasTrueCofinality (frame (horizontalRow k 0) (V j)) (length τ) := hτ ▸ h.value j
  refine ⟨hj,hb,ht',?_⟩
  intro L hL hle
  have hL' := freeHeights_of_extends hL hle
  exact ⟨hb,hval L hL hle,hL'.sites hk hp hw hB (hV j) hb,
    hs.heights hk hp (hV j) hL' (hval L hL hle)⟩

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous true cofinality for the entire band and for all selected anchors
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
theorem ExactPanel.narrow_trace (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (ht : TerminalDefect k μ U τ)
    (hn : ThinPureRows k R i τ) :
    ∃ F Z, PurifiedBand k B R i τ F Z ∧ (bandIdeal k B R i τ F Z).IsProper ∧
      SpectralTrace (rowArray k) (bandIdeal k B R i τ F Z) τ τ ∧
      U.Eventually fun j => CommonCleanTrace k B R i τ F Z (V j) (s j) := by
  obtain ⟨_,_,hz,hz'⟩ := hn.bound_layers B
  obtain ⟨G,Y,_,_,hc⟩ := hz'.purify hg finite_empty (fun _ h' => h'.elim) hz
  have he := h.clean_orders hs hk hp hw hB hu ht hc
  have hq : (bandIdeal k B R i τ G Y).IsProper := by
    by_contra h'
    exact hu.1.not_eventually_of_forall_not
      (P := fun j => CommonCleanTrace k B R i τ G Y (V j) (s j))
      (fun _ hj => h' (hj.1.proper hc.cofinal)) he
  exact ⟨G,Y,hc,hq,hc.trace hk hp hB hq,he⟩

end InfinitaryCombinatorics.PCF
